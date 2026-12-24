// Admin authentication and the admin API.
//
// Covers: logging in and out, the session cookie, the 401 wall around every admin route,
// session expiry, the login rate limit, a server without an admin password, a changed
// admin password, the two protected pages, and listing / editing / deleting appointments
// plus the booking history - including legacy rows that predate validation, the nights the
// clocks change, a history that cannot be written and a database that is down.
//
// How it is laid out (everything is local and thrown away afterwards): every suite is a
// function that receives a "rig" - an app with a database, a mail sink and helpers of its
// own. Suites on different rigs cannot disturb each other, so they run at the same time;
// suites on one rig run one after the other. Which suite runs where is decided at the very
// bottom of the file. One test has to see a one-minute login lock really pass, so the file
// takes a little over a minute; everything else runs while it waits.
import { test, describe, before, after, beforeEach } from 'node:test';
import assert from 'node:assert/strict';
import crypto from 'node:crypto';
import http from 'node:http';
import net from 'node:net';
import path from 'node:path';
import { readFile } from 'node:fs/promises';
import mongoose from 'mongoose';
import { MongoMemoryServer } from 'mongodb-memory-server-core';
import {
  startMongo, startMailSink, startApp, client, dateInDays, sleep, ROOT, TEST_ADMIN_PASSWORD, TEST_TIMEZONE,
} from './helpers/harness.js';

const PW = TEST_ADMIN_PASSWORD;
const COOKIE = 'admin_session';
const HEX64 = /^[0-9a-f]{64}$/;
const HEX24 = /^[0-9a-f]{24}$/;
const APPOINTMENT_KEYS = ['createdAt', 'date', 'email', 'id', 'name', 'reminderError', 'reminderSentAt', 'service', 'time', 'updatedAt'];
const LOG_KEYS = ['action', 'appointmentId', 'details', 'id', 'timestamp'];
// Things an error answer must never contain: stack frames, file paths, driver error names.
const LEAK = /node_modules|\bat [^\n]*\(?[^\n]*:\d+:\d+\)?|[A-Za-z]:\\|\/Users\/|\/home\/|\.js:\d+|Mongo\w*Error|ValidationError|CastError/;

const armed = {}; // what the one-minute login-window servers answered when the file started
const dashboard = { title: '', chunk: '' };
const suiteStartedAt = Date.now();

// ---------------------------------------------------------------------------
// Dates
// ---------------------------------------------------------------------------
function addDays(dateStr, n) {
  const [y, m, d] = dateStr.split('-').map(Number);
  return new Date(Date.UTC(y, m - 1, d + n)).toISOString().slice(0, 10);
}

// "Today" at the business, and calendar days counted from it.
const TODAY = dateInDays(0);
const day = (n) => addDays(TODAY, n);

// The next dates on which daylight saving starts and ends at the business, within a year.
function findClockChanges() {
  const hourAtNoonUtc = (date) => Number(new Intl.DateTimeFormat('en-US', { timeZone: TEST_TIMEZONE, hour: '2-digit', hourCycle: 'h23' })
    .format(new Date(`${date}T17:00:00Z`)));
  const out = { spring: null, fall: null };
  for (let n = 2; n <= 364; n += 1) {
    const change = hourAtNoonUtc(day(n)) - hourAtNoonUtc(day(n - 1));
    if (change > 0) out.spring ??= day(n);
    if (change < 0) out.fall ??= day(n);
  }
  return out;
}

// ---------------------------------------------------------------------------
// Helpers
// ---------------------------------------------------------------------------
const sha256 = (value) => crypto.createHash('sha256').update(value).digest('hex');
const randomToken = () => crypto.randomBytes(32).toString('hex');
const randomId = () => new mongoose.Types.ObjectId().toString();
const oid = (id) => new mongoose.Types.ObjectId(id);
// Every Set-Cookie header of a response, parsed: { name, value, attrs: Map(lower-case name -> value | true) }.
function setCookies(res) {
  return (res.headers.getSetCookie?.() || []).map((line) => {
    const [pair, ...rest] = line.split(';');
    const eq = pair.indexOf('=');
    const attrs = new Map();
    for (const part of rest) {
      const i = part.indexOf('=');
      const key = (i === -1 ? part : part.slice(0, i)).trim().toLowerCase();
      attrs.set(key, i === -1 ? true : part.slice(i + 1).trim());
    }
    return { name: pair.slice(0, eq).trim(), value: pair.slice(eq + 1).trim(), attrs, raw: line };
  });
}

function assertJsonError(res, status, label = 'response') {
  assert.equal(res.status, status, `${label}: status (body: ${String(res.text).slice(0, 200)})`);
  assert.match(res.headers.get('content-type') || '', /application\/json/, `${label}: answers with JSON`);
  assert.ok(res.data && typeof res.data === 'object' && !Array.isArray(res.data), `${label}: body is a JSON object`);
  assert.equal(typeof res.data.error, 'string', `${label}: has an "error" string`);
  assert.ok(res.data.error.length > 0, `${label}: the error message is not empty`);
  assert.doesNotMatch(res.text, LEAK, `${label}: leaks no internal details`);
}

async function loginTo(baseUrl) {
  const c = client(baseUrl);
  const res = await c.login();
  assert.equal(res.status, 200, `login failed: ${res.text}`);
  return c;
}

// Logs in and finds the session row this login created, without assuming how it is keyed.
async function loginTracked(baseUrl, sessions, headers = {}) {
  const known = new Set((await sessions.find({}).toArray()).map((d) => String(d._id)));
  const c = client(baseUrl);
  const res = await c.request('POST', '/api/login', { json: { password: PW }, headers });
  assert.equal(res.status, 200, `login failed: ${res.text}`);
  const created = (await sessions.find({}).toArray()).filter((d) => !known.has(String(d._id)));
  assert.equal(created.length, 1, 'one login stores exactly one session row');
  return { client: c, res, token: c.jar.get(COOKIE), doc: created[0] };
}

const cookieHeader = (token) => ({ cookie: `${COOKIE}=${token}` });

async function listAppointments(admin) {
  const res = await admin.get('/api/appointments');
  assert.equal(res.status, 200, `GET /api/appointments: ${res.text}`);
  assert.ok(Array.isArray(res.data), 'the list is an array');
  return res.data;
}

async function getOne(admin, id) {
  const found = (await listAppointments(admin)).find((a) => a.id === id);
  assert.ok(found, `appointment ${id} is in the list`);
  return found;
}

const core = (a) => ({ name: a.name, email: a.email, service: a.service, date: a.date, time: a.time });

// The requests that only an admin may make. Some would be 400 or 404 for an admin:
// without a session they must all be 401 all the same.
function adminRequests(id) {
  return [
    ['GET', '/api/appointments'],
    ['GET', '/api/logs'],
    ['PUT', `/api/appointments/${id}`, { name: 'Changed Without Permission' }],
    ['PUT', `/api/appointments/${id}`, { date: day(40), time: '13:00' }],
    ['PUT', `/api/appointments/${id}`, {}],
    ['DELETE', `/api/appointments/${id}`],
    ['PUT', `/api/appointments/${randomId()}`, { name: 'Nobody' }],
    ['DELETE', `/api/appointments/${randomId()}`],
    ['PUT', '/api/appointments/not-an-id', { name: 'Nobody' }],
    ['DELETE', '/api/appointments/not-an-id'],
  ];
}

async function assertAllUnauthorized(baseUrl, headers, id, label) {
  for (const [method, urlPath, json] of adminRequests(id)) {
    const res = await client(baseUrl).request(method, urlPath, { json, headers });
    assertJsonError(res, 401, `${label}: ${method} ${urlPath}`);
  }
}

// A GET whose path is sent exactly as written (fetch would tidy it up first).
function rawGet(baseUrl, rawPath, headers = {}) {
  const u = new URL(baseUrl);
  return new Promise((resolve) => {
    let req;
    try {
      req = http.request({ host: u.hostname, port: u.port, method: 'GET', path: rawPath, headers, agent: false }, (res) => {
        const chunks = [];
        res.on('data', (c) => chunks.push(c));
        res.on('end', () => resolve({ status: res.statusCode, headers: res.headers, text: Buffer.concat(chunks).toString('utf8') }));
      });
    } catch (err) {
      resolve({ status: 0, headers: {}, text: '', error: err.message });
      return;
    }
    req.on('error', (err) => resolve({ status: 0, headers: {}, text: '', error: err.message }));
    req.setTimeout(10000, () => req.destroy(new Error('timeout')));
    req.end();
  });
}

const isDashboard = (text) => text.includes(dashboard.title) || text.includes(dashboard.chunk);

function assertRedirectsToLogin(res, label) {
  assert.equal(res.status, 302, `${label}: redirects`);
  const location = res.headers.get ? res.headers.get('location') : res.headers.location;
  assert.equal(new URL(location, 'http://site.test').pathname, '/login.html', `${label}: goes to the login page`);
  assert.ok(!isDashboard(res.text), `${label}: the dashboard is not in the redirect body`);
}

// Waits for a promise, but not for ever: { value, ms } or { timedOut: true }. Leaves no timer behind.
async function within(promise, ms) {
  const startedAt = Date.now();
  let timer;
  const timeout = new Promise((resolve) => { timer = setTimeout(() => resolve({ timedOut: true, ms }), ms); });
  try {
    return await Promise.race([promise.then((value) => ({ value, ms: Date.now() - startedAt })), timeout]);
  } finally {
    clearTimeout(timer);
  }
}

// ---------------------------------------------------------------------------
// The servers under test
// ---------------------------------------------------------------------------
const cleanups = []; // everything that was started, to be stopped again at the end
async function stopEverything() {
  // Apps first, then what they talk to.
  for (const kind of ['app', 'service', 'mongo']) {
    await Promise.allSettled(cleanups.filter((c) => c.kind === kind).map((c) => c.stop()));
  }
}
after(stopEverything);

const canListen = (port) => new Promise((resolve) => {
  const probe = net.createServer();
  probe.once('error', () => resolve(false));
  probe.listen(port, '127.0.0.1', () => probe.close(() => resolve(true)));
});

// Many servers start at once here, and other test files start theirs at the same time. Ports
// from below the range the system hands out by itself cannot be taken by any of those between
// "this one is free" and "the app listens on it".
async function appPort() {
  for (;;) {
    const port = 20000 + Math.floor(Math.random() * 25000);
    if (await canListen(port)) return port;
  }
}

async function runApp(options) {
  const app = await startApp({ ...options, port: await appPort() });
  cleanups.push({ kind: 'app', stop: () => app.stop() });
  return app;
}

let mongo; // the MongoDB all rigs share, each with a database of its own

// An app, a mail sink and a database, plus helpers bound to them. The login limit is out of
// reach unless a rig sets its own.
async function startRig(name, { env = {}, mongoUri = mongo.uri(`admin_${name}`) } = {}) {
  const settings = { LOGIN_MAX_ATTEMPTS: '100000', ...env };
  const mail = await startMailSink();
  cleanups.push({ kind: 'service', stop: () => mail.stop() });
  const db = await mongoose.createConnection(mongoUri).asPromise();
  cleanups.push({ kind: 'service', stop: () => db.close() });
  const run = (extra = {}) => runApp({ mongoUri, smtpPort: mail.port, env: { ...settings, ...extra } });
  const stack = {
    mail, db, app: await run(),
    get baseUrl() { return this.app.baseUrl; },
    collection: (n) => db.collection(n),
    async restartApp(extra) {
      await this.app.stop();
      this.app = await run(extra);
    },
  };

  const appointmentsCol = () => stack.collection('appointments');
  const logsCol = () => stack.collection('logs');
  const sessionsCol = () => stack.collection('sessions');
  const loggedIn = () => loginTo(stack.baseUrl);

  let bookingSeq = 0;
  // Books through the public form, the way a real appointment comes into existence.
  async function book(overrides = {}) {
    bookingSeq += 1;
    const booking = {
      name: `Customer ${bookingSeq}`,
      email: `customer${bookingSeq}@example.test`,
      service: 'Web Design',
      date: day(5),
      time: '10:00',
      ...overrides,
    };
    const res = await client(stack.baseUrl).post('/api/appointments', booking);
    assert.equal(res.status, 201, `fixture booking failed: ${res.text}`);
    return { ...booking, id: res.data.appointmentId };
  }

  async function resetData() {
    await appointmentsCol().deleteMany({});
    await logsCol().deleteMany({});
  }

  const rawAppointment = (id) => appointmentsCol().findOne({ _id: oid(id) });
  const rawAll = () => appointmentsCol().find({}).sort({ _id: 1 }).toArray();
  const logCount = () => logsCol().countDocuments();

  return { stack, appointmentsCol, logsCol, sessionsCol, loggedIn, book, resetData, rawAppointment, rawAll, logCount };
}

// A MongoDB of its own that can be stopped and started again with its data, on the same port.
async function startOutageRig() {
  const probe = await mongoose.createConnection(mongo.uri('admin')).asPromise();
  const { version } = await probe.db.admin().serverInfo(); // the version the rig already uses
  await probe.close();
  const server = await MongoMemoryServer.create({ binary: { version } });
  cleanups.push({ kind: 'mongo', stop: () => server.stop() });
  const rig = await startRig('outage', { mongoUri: server.getUri('admin_outage'), env: { LOGIN_MAX_ATTEMPTS: '2' } });
  rig.stopMongo = async () => {
    await rig.stack.db.db.admin().command({ fsync: 1 }); // everything answered so far is on disk
    await server.stop({ doCleanup: false });
  };
  rig.startMongoAgain = () => server.start(true);
  return rig;
}

// ---------------------------------------------------------------------------
// Login
// ---------------------------------------------------------------------------
const login = ({ stack, sessionsCol, loggedIn }) => describe('login: POST /api/login', () => {
  test('the right password answers 200 with JSON and one session cookie', async () => {
    const c = client(stack.baseUrl);
    const res = await c.login();
    assert.equal(res.status, 200);
    assert.match(res.headers.get('content-type') || '', /application\/json/);
    const cookies = setCookies(res);
    assert.equal(cookies.length, 1, 'exactly one cookie is set');
    assert.equal(cookies[0].name, COOKIE);
    assert.match(cookies[0].value, HEX64, 'the token is 64 hex characters');
    assert.ok(!res.text.includes(cookies[0].value), 'the token is not repeated in the response body');
    assert.equal((await c.get('/api/appointments')).status, 200, 'the cookie opens the admin API');
  });

  test('extra fields next to the right password do not matter', async () => {
    const c = client(stack.baseUrl);
    const res = await c.post('/api/login', { password: PW, remember: true, username: 'admin' });
    assert.equal(res.status, 200);
    assert.match(c.jar.get(COOKIE) || '', HEX64);
  });

  test('every login gets its own token, and earlier sessions keep working', async () => {
    const a = await loggedIn();
    const b = await loggedIn();
    assert.notEqual(a.jar.get(COOKIE), b.jar.get(COOKIE));
    assert.equal((await a.get('/api/appointments')).status, 200);
    assert.equal((await b.get('/api/appointments')).status, 200);
  });

  const WRONG = [
    ['a wrong password', { password: 'not-the-password' }],
    ['a missing password', {}],
    ['a null password', { password: null }],
    ['a number', { password: 12345 }],
    ['zero', { password: 0 }],
    ['true', { password: true }],
    ['an object', { password: { $ne: null } }],
    ['an object holding the right password', { password: { value: PW } }],
    ['an array holding the right password', { password: [PW] }],
    ['an empty array', { password: [] }],
    ['an empty string', { password: '' }],
    ['a very long password (9000 characters)', { password: 'x'.repeat(9000) }],
    ['the right password repeated until it is very long', { password: PW.repeat(200) }],
    ['the right password with a trailing space', { password: `${PW} ` }],
    ['the right password with a leading space', { password: ` ${PW}` }],
    ['the right password with a trailing newline', { password: `${PW}\n` }],
    ['the right password in upper case', { password: PW.toUpperCase() }],
    ['the right password without its last character', { password: PW.slice(0, -1) }],
    ['the right password with one more character', { password: `${PW}x` }],
    ['the right password under another field name', { Password: PW, pass: PW, pwd: PW }],
    ['a JSON array as the body', [PW]],
  ];
  for (const [label, body] of WRONG) {
    test(`${label} is refused with 401 and no cookie`, async () => {
      const sessionsBefore = await sessionsCol().countDocuments();
      const c = client(stack.baseUrl);
      const res = await c.post('/api/login', body);
      assertJsonError(res, 401, label);
      assert.deepEqual(setCookies(res), [], 'no cookie is set');
      assert.equal(c.jar.size, 0);
      assert.equal((await c.get('/api/appointments')).status, 401, 'the admin API stays closed');
      assert.deepEqual((await c.get('/api/session')).data, { authenticated: false });
      assert.equal(await sessionsCol().countDocuments(), sessionsBefore, 'no session row was created');
    });
  }

  test('a request without any body is refused with 401', async () => {
    const res = await client(stack.baseUrl).request('POST', '/api/login');
    assertJsonError(res, 401, 'no body');
    assert.deepEqual(setCookies(res), []);
  });

  test('the right password sent as a form or as plain text is not accepted', async () => {
    const form = await client(stack.baseUrl).request('POST', '/api/login', {
      body: `password=${encodeURIComponent(PW)}`,
      headers: { 'content-type': 'application/x-www-form-urlencoded' },
    });
    assertJsonError(form, 401, 'form-encoded');
    assert.deepEqual(setCookies(form), []);
    const text = await client(stack.baseUrl).request('POST', '/api/login', {
      body: JSON.stringify({ password: PW }),
      headers: { 'content-type': 'text/plain' },
    });
    assertJsonError(text, 401, 'text/plain');
    assert.deepEqual(setCookies(text), []);
  });

  test('the right password in the query string is not accepted', async () => {
    const res = await client(stack.baseUrl).request('POST', `/api/login?password=${encodeURIComponent(PW)}`);
    assertJsonError(res, 401, 'query string');
    assert.deepEqual(setCookies(res), []);
  });

  test('malformed JSON is a 400 and a body over 10kb is a 413, both without a cookie', async () => {
    const broken = await client(stack.baseUrl).request('POST', '/api/login', {
      body: '{"password": "', headers: { 'content-type': 'application/json' },
    });
    assertJsonError(broken, 400, 'malformed JSON');
    assert.deepEqual(setCookies(broken), []);
    const huge = await client(stack.baseUrl).post('/api/login', { password: 'x'.repeat(20000) });
    assertJsonError(huge, 413, 'oversized body');
    assert.deepEqual(setCookies(huge), []);
  });

  test('GET /api/login is not a way to log in', async () => {
    const res = await client(stack.baseUrl).get(`/api/login?password=${encodeURIComponent(PW)}`);
    assertJsonError(res, 404, 'GET /api/login');
    assert.deepEqual(setCookies(res), []);
  });
});

// ---------------------------------------------------------------------------
// The session cookie and what is stored for it
// ---------------------------------------------------------------------------
const sessionCookie = ({ stack, sessionsCol }) => describe('the session cookie', () => {
  test('is HttpOnly, SameSite=Strict, Path=/, Max-Age = 8 hours, and not Secure over plain HTTP', async () => {
    const res = await client(stack.baseUrl).login();
    const [cookie] = setCookies(res);
    assert.equal(cookie.name, COOKIE);
    assert.match(cookie.value, HEX64);
    assert.equal(cookie.attrs.get('httponly'), true, `HttpOnly (${cookie.raw})`);
    assert.equal(String(cookie.attrs.get('samesite')).toLowerCase(), 'strict', `SameSite=Strict (${cookie.raw})`);
    assert.equal(cookie.attrs.get('path'), '/', `Path=/ (${cookie.raw})`);
    assert.equal(cookie.attrs.get('max-age'), String(8 * 3600), `Max-Age (${cookie.raw})`);
    assert.equal(cookie.attrs.has('secure'), false, 'not Secure on plain HTTP');
    assert.equal(cookie.attrs.has('domain'), false, 'host-only: no Domain attribute');
  });

  const PROTO = [
    ['https', true],
    ['https, http', true], // first hop is what the visitor used
    ['http', false],
    ['', false],
    ['ftp', false],
  ];
  for (const [proto, secure] of PROTO) {
    test(`is ${secure ? '' : 'not '}Secure when X-Forwarded-Proto is "${proto}"`, async () => {
      const c = client(stack.baseUrl);
      const res = await c.request('POST', '/api/login', { json: { password: PW }, headers: proto ? { 'x-forwarded-proto': proto } : {} });
      assert.equal(res.status, 200);
      const [cookie] = setCookies(res);
      assert.equal(cookie.attrs.has('secure'), secure, cookie.raw);
      assert.equal(cookie.attrs.get('httponly'), true);
      assert.equal(String(cookie.attrs.get('samesite')).toLowerCase(), 'strict');
      assert.equal((await c.get('/api/appointments')).status, 200);
    });
  }

  test('the session row expires SESSION_HOURS (8) from now', async () => {
    const t0 = Date.now();
    const { doc } = await loginTracked(stack.baseUrl, sessionsCol());
    assert.ok(doc.expiresAt instanceof Date);
    const lifetime = doc.expiresAt.getTime() - t0;
    assert.ok(Math.abs(lifetime - 8 * 3600000) < 60000, `expires 8 hours from now (got ${lifetime} ms)`);
  });

  test('only a hash of the token is stored, never the token itself', async () => {
    const { token, doc } = await loginTracked(stack.baseUrl, sessionsCol());
    assert.match(token, HEX64);
    const everything = JSON.stringify(await sessionsCol().find({}).toArray());
    assert.ok(!everything.includes(token), 'the raw token appears nowhere in the sessions collection');
    assert.ok(!everything.toLowerCase().includes(token.split('').reverse().join('')), 'nor reversed');
    const stored = Object.values(doc).filter((v) => typeof v === 'string');
    assert.ok(stored.some((v) => v.length >= 32 && v !== token), 'something derived from the token is stored instead');
  });

  test('what is stored in the database cannot be used as a token', async () => {
    const { doc, client: admin } = await loginTracked(stack.baseUrl, sessionsCol());
    for (const value of Object.values(doc)) {
      if (typeof value !== 'string') continue;
      const res = await client(stack.baseUrl).get('/api/appointments', { headers: cookieHeader(value) });
      assertJsonError(res, 401, `stored value "${value.slice(0, 12)}..." as cookie`);
    }
    const byId = await client(stack.baseUrl).get('/api/appointments', { headers: cookieHeader(String(doc._id)) });
    assertJsonError(byId, 401, 'session row id as cookie');
    assert.equal((await admin.get('/api/appointments')).status, 200, 'the real token still works');
  });
});

// ---------------------------------------------------------------------------
// GET /api/session
// ---------------------------------------------------------------------------
const sessionStatus = ({ stack }) => describe('GET /api/session', () => {
  test('false before login, true after login, false after logout', async () => {
    const c = client(stack.baseUrl);
    const before1 = await c.get('/api/session');
    assert.equal(before1.status, 200);
    assert.deepEqual(before1.data, { authenticated: false });

    assert.equal((await c.login()).status, 200);
    const during = await c.get('/api/session');
    assert.equal(during.status, 200);
    assert.deepEqual(during.data, { authenticated: true });

    assert.equal((await c.post('/api/logout')).status, 200);
    const after1 = await c.get('/api/session');
    assert.equal(after1.status, 200);
    assert.deepEqual(after1.data, { authenticated: false });
  });

  test('a failed login leaves it false', async () => {
    const c = client(stack.baseUrl);
    await c.login('wrong');
    assert.deepEqual((await c.get('/api/session')).data, { authenticated: false });
  });

  const NOT_A_SESSION = [
    ['a garbage cookie', { cookie: `${COOKIE}=garbage` }],
    ['an empty cookie', { cookie: `${COOKIE}=` }],
    ['a well-formed but unknown token', () => cookieHeader(randomToken())],
    ['the old x-logged-in header', { 'x-logged-in': 'true' }],
  ];
  for (const [label, headers] of NOT_A_SESSION) {
    test(`${label} is not a session`, async () => {
      const res = await client(stack.baseUrl).get('/api/session', { headers: typeof headers === 'function' ? headers() : headers });
      assert.equal(res.status, 200);
      assert.deepEqual(res.data, { authenticated: false });
    });
  }
});

// ---------------------------------------------------------------------------
// Every admin route is closed without a valid session
// ---------------------------------------------------------------------------
const closedRoutes = ({ stack, sessionsCol, book, resetData, rawAppointment, logCount }) => describe('admin routes without a valid session', () => {
  let target;
  let admin;
  let token;
  let tokenRow;

  before(async () => {
    await resetData();
    target = await book({ name: 'Protected Person', email: 'protected@example.test', date: day(8), time: '09:00' });
    const tracked = await loginTracked(stack.baseUrl, sessionsCol());
    admin = tracked.client;
    token = tracked.token;
    tokenRow = tracked.doc;
  });

  async function assertTargetUntouched() {
    const doc = await rawAppointment(target.id);
    assert.ok(doc, 'the appointment still exists');
    assert.deepEqual(core(doc), core(target), 'the appointment is unchanged');
    assert.equal(await logCount(), 1, 'nothing but the original booking is in the history');
  }

  const CREDENTIALS = [
    ['no cookie', () => ({})],
    ['a garbage cookie', () => ({ cookie: `${COOKIE}=garbage` })],
    ['an empty cookie', () => ({ cookie: `${COOKIE}=` })],
    ['a cookie that says true', () => ({ cookie: `${COOKIE}=true` })],
    ['a well-formed but unknown token', () => cookieHeader(randomToken())],
    ['the old "x-logged-in: true" header', () => ({ 'x-logged-in': 'true' })],
    ['"x-logged-in: true" together with a garbage cookie', () => ({ 'x-logged-in': 'true', cookie: `${COOKIE}=garbage; logged_in=true` })],
    ['"x-logged-in: true" together with an unknown token', () => ({ 'x-logged-in': 'true', ...cookieHeader(randomToken()) })],
    ['a valid token under another cookie name', () => ({ cookie: `session=${token}; token=${token}; Admin_Session=${token}` })],
    ['a valid token in upper case', () => cookieHeader(token.toUpperCase())],
    ['a valid token with one more character', () => cookieHeader(`${token}0`)],
    ['a valid token without its last character', () => cookieHeader(token.slice(0, -1))],
    ['a valid token with its last character changed', () => cookieHeader(token.slice(0, -1) + (token.endsWith('0') ? '1' : '0'))],
    ['the SHA-256 of a valid token', () => cookieHeader(sha256(token))],
    ['a valid token in an Authorization header', () => ({ authorization: `Bearer ${token}` })],
    ['a valid token in an x-admin-session header', () => ({ 'x-admin-session': token, 'x-session-token': token })],
    ['the admin password as the cookie', () => cookieHeader(PW)],
  ];
  for (const [label, headers] of CREDENTIALS) {
    test(`${label} -> 401 on every admin route, and nothing changes`, async () => {
      await assertAllUnauthorized(stack.baseUrl, headers(), target.id, label);
      await assertTargetUntouched();
    });
  }

  test('a valid token in the query string -> 401', async () => {
    for (const urlPath of [`/api/appointments?${COOKIE}=${token}`, `/api/logs?token=${token}`]) {
      assertJsonError(await client(stack.baseUrl).get(urlPath), 401, urlPath);
    }
  });

  test('HEAD requests are closed too', async () => {
    for (const urlPath of ['/api/appointments', '/api/logs']) {
      const res = await client(stack.baseUrl).request('HEAD', urlPath);
      assert.equal(res.status, 401, `HEAD ${urlPath}`);
    }
  });

  test('other methods on the admin URLs do nothing', async () => {
    for (const [method, urlPath] of [
      ['PATCH', `/api/appointments/${target.id}`],
      ['POST', `/api/appointments/${target.id}`],
      ['DELETE', '/api/appointments'],
      ['PUT', '/api/appointments'],
      ['DELETE', '/api/logs'],
      ['POST', '/api/logs'],
    ]) {
      const res = await client(stack.baseUrl).request(method, urlPath, { json: { name: 'Nope' } });
      assert.ok([401, 404].includes(res.status), `${method} ${urlPath} -> ${res.status}`);
      assert.equal(typeof res.data?.error, 'string', `${method} ${urlPath} answers JSON { error }`);
    }
    await assertTargetUntouched();
  });

  test('the 401 answers carry no appointment data', async () => {
    for (const [method, urlPath, json] of adminRequests(target.id)) {
      const res = await client(stack.baseUrl).request(method, urlPath, { json });
      assert.ok(!res.text.includes('Protected Person'), `${method} ${urlPath} leaks no name`);
      assert.ok(!res.text.includes('protected@example.test'), `${method} ${urlPath} leaks no email`);
    }
  });

  test('control: the real cookie works, also among other cookies', async () => {
    assert.equal((await admin.get('/api/appointments')).status, 200);
    assert.equal((await admin.get('/api/logs')).status, 200);
    const mixed = await client(stack.baseUrl).get('/api/appointments', { headers: { cookie: `theme=dark; ${COOKIE}=${token}; other=1` } });
    assert.equal(mixed.status, 200);
    assert.equal(mixed.data.length, 1);
    assert.ok(tokenRow, 'and its session row exists');
  });
});

// ---------------------------------------------------------------------------
// Logout
// ---------------------------------------------------------------------------
const logout = ({ stack, sessionsCol, loggedIn, book, resetData, rawAppointment }) => describe('logout: POST /api/logout', () => {
  let target;
  before(async () => {
    await resetData();
    target = await book({ name: 'Logout Fixture', date: day(9), time: '11:00' });
  });

  test('ends the session on the server: the old cookie stops working everywhere', async () => {
    const { client: admin, token, doc } = await loginTracked(stack.baseUrl, sessionsCol());
    assert.equal((await admin.get('/api/appointments')).status, 200);

    const out = await admin.post('/api/logout');
    assert.equal(out.status, 200);
    assert.equal(out.data?.success, true);

    await assertAllUnauthorized(stack.baseUrl, cookieHeader(token), target.id, 'replayed cookie');
    assert.deepEqual((await client(stack.baseUrl).get('/api/session', { headers: cookieHeader(token) })).data, { authenticated: false });
    assertRedirectsToLogin(await client(stack.baseUrl).get('/admin.html', { headers: cookieHeader(token) }), 'replayed cookie on /admin.html');
    assert.equal(await sessionsCol().findOne({ _id: doc._id }), null, 'the session row is gone');
    assert.ok(await rawAppointment(target.id), 'and the replayed cookie changed nothing');
  });

  test('tells the browser to drop the cookie', async () => {
    const admin = await loggedIn();
    const out = await admin.post('/api/logout');
    const cleared = setCookies(out).find((c) => c.name === COOKIE);
    assert.ok(cleared, 'logout sends a Set-Cookie for the session cookie');
    const gone = cleared.value === '' || cleared.attrs.get('max-age') === '0'
      || (cleared.attrs.has('expires') && Date.parse(cleared.attrs.get('expires')) < Date.now());
    assert.ok(gone, `the cookie is expired (${cleared.raw})`);
    assert.equal(cleared.attrs.get('path'), '/', 'same path as the login cookie, or the browser keeps it');
    assert.equal(admin.jar.size, 0);
  });

  test('a second logout is harmless', async () => {
    const admin = await loggedIn();
    const token = admin.jar.get(COOKIE);
    assert.equal((await admin.post('/api/logout')).status, 200);
    const again = await admin.post('/api/logout');
    assert.equal(again.status, 200);
    assert.equal(again.data?.success, true);
    const replay = await client(stack.baseUrl).request('POST', '/api/logout', { headers: cookieHeader(token) });
    assert.equal(replay.status, 200, 'even when the dead cookie is sent again');
    assert.equal((await client(stack.baseUrl).get('/api/appointments', { headers: cookieHeader(token) })).status, 401);
  });

  const HARMLESS = [
    ['no cookie at all', () => ({})],
    ['a garbage cookie', () => ({ cookie: `${COOKIE}=garbage` })],
    ['an empty cookie', () => ({ cookie: `${COOKIE}=` })],
    ['an unknown token', () => cookieHeader(randomToken())],
    ['a very long cookie', () => ({ cookie: `${COOKIE}=${'a'.repeat(4000)}` })],
  ];
  for (const [label, headers] of HARMLESS) {
    test(`logout with ${label} is harmless`, async () => {
      const bystander = await loggedIn();
      const res = await client(stack.baseUrl).request('POST', '/api/logout', { headers: headers() });
      assert.equal(res.status, 200, res.text);
      assert.equal(res.data?.success, true);
      assert.equal((await bystander.get('/api/appointments')).status, 200, 'other sessions are untouched');
    });
  }

  test('only the session that logged out ends', async () => {
    const a = await loggedIn();
    const b = await loggedIn();
    assert.equal((await a.post('/api/logout')).status, 200);
    assert.equal((await a.get('/api/appointments')).status, 401);
    assert.equal((await b.get('/api/appointments')).status, 200);
    assert.deepEqual((await b.get('/api/session')).data, { authenticated: true });
  });

  test('GET /api/logout does not log anyone out', async () => {
    const admin = await loggedIn();
    const res = await admin.get('/api/logout');
    assertJsonError(res, 404, 'GET /api/logout');
    assert.equal((await admin.get('/api/appointments')).status, 200, 'still logged in');
  });

  test('logging in again after logout gives a new working session', async () => {
    const admin = await loggedIn();
    const first = admin.jar.get(COOKIE);
    await admin.post('/api/logout');
    assert.equal((await admin.login()).status, 200);
    const second = admin.jar.get(COOKIE);
    assert.match(second, HEX64);
    assert.notEqual(second, first);
    assert.equal((await admin.get('/api/appointments')).status, 200);
    assert.equal((await client(stack.baseUrl).get('/api/appointments', { headers: cookieHeader(first) })).status, 401);
  });
});

// ---------------------------------------------------------------------------
// Session expiry
// ---------------------------------------------------------------------------
const sessionExpiry = ({ stack, sessionsCol, loggedIn, book, resetData, rawAppointment }) => describe('session expiry', () => {
  let target;
  before(async () => {
    await resetData();
    target = await book({ name: 'Expiry Fixture', date: day(10), time: '14:00' });
  });

  test('a session whose expiresAt is in the past is refused everywhere', async () => {
    const { client: admin, token, doc } = await loginTracked(stack.baseUrl, sessionsCol());
    const other = await loggedIn();
    assert.equal((await admin.get('/api/appointments')).status, 200);

    const changed = await sessionsCol().updateOne({ _id: doc._id }, { $set: { expiresAt: new Date(Date.now() - 1000) } });
    assert.equal(changed.modifiedCount, 1);

    await assertAllUnauthorized(stack.baseUrl, cookieHeader(token), target.id, 'expired session');
    assert.deepEqual((await admin.get('/api/session')).data, { authenticated: false });
    assertRedirectsToLogin(await admin.get('/admin.html'), 'expired session on /admin.html');
    assertRedirectsToLogin(await admin.get('/admin'), 'expired session on /admin');
    assert.equal((await admin.get('/login.html')).status, 200, 'the login page is shown again');
    assert.ok(await rawAppointment(target.id), 'the expired session changed nothing');

    assert.equal((await other.get('/api/appointments')).status, 200, 'another session is not affected');
  });

  test('a session that expired long ago is refused', async () => {
    const { client: admin, doc } = await loginTracked(stack.baseUrl, sessionsCol());
    await sessionsCol().updateOne({ _id: doc._id }, { $set: { expiresAt: new Date('2020-01-01T00:00:00Z') } });
    assertJsonError(await admin.get('/api/appointments'), 401, 'long expired');
    assertJsonError(await admin.get('/api/logs'), 401, 'long expired');
  });

  test('a session that expires a minute from now still works', async () => {
    const { client: admin, doc } = await loginTracked(stack.baseUrl, sessionsCol());
    await sessionsCol().updateOne({ _id: doc._id }, { $set: { expiresAt: new Date(Date.now() + 60000) } });
    assert.equal((await admin.get('/api/appointments')).status, 200);
    assert.deepEqual((await admin.get('/api/session')).data, { authenticated: true });
  });

  test('a session stops working the moment its stored expiry passes', async () => {
    const { client: admin, doc } = await loginTracked(stack.baseUrl, sessionsCol());
    await sessionsCol().updateOne({ _id: doc._id }, { $set: { expiresAt: new Date(Date.now() + 1500) } });
    assert.equal((await admin.get('/api/appointments')).status, 200);
    await sleep(1700);
    assertJsonError(await admin.get('/api/appointments'), 401, 'after the stored expiry');
  });

  test('an expired session can simply log in again', async () => {
    const { client: admin, doc } = await loginTracked(stack.baseUrl, sessionsCol());
    await sessionsCol().updateOne({ _id: doc._id }, { $set: { expiresAt: new Date(Date.now() - 1000) } });
    assert.equal((await admin.get('/api/appointments')).status, 401);
    assert.equal((await admin.login()).status, 200);
    assert.equal((await admin.get('/api/appointments')).status, 200);
  });
});

// ---------------------------------------------------------------------------
// Login rate limit
// ---------------------------------------------------------------------------
const fiveAttempts = ({ stack, sessionsCol, loggedIn }) => describe('login rate limit (LOGIN_MAX_ATTEMPTS=5, the default)', () => {
  const fail = (c, password = 'wrong-password') => c.login(password);

  test('up to four failures in a row never lock, and a success resets the count', async () => {
    const base = stack.baseUrl;
    for (let round = 1; round <= 3; round += 1) {
      for (let i = 1; i <= 4; i += 1) {
        assertJsonError(await fail(client(base)), 401, `round ${round}, failure ${i}`);
      }
      const ok = await client(base).login();
      assert.equal(ok.status, 200, `round ${round}: the right password still works after 4 failures (${ok.text})`);
    }
  });

  test('five failures lock the address: 429 with Retry-After, even for the right password', async () => {
    const base = stack.baseUrl;
    const sessions = sessionsCol();
    const existing = await loggedIn(); // also resets the count
    const sessionsBefore = await sessions.countDocuments();

    for (let i = 1; i <= 5; i += 1) {
      const res = await fail(client(base));
      assertJsonError(res, 401, `failure ${i} of 5`);
      assert.equal(res.headers.get('retry-after'), null, `failure ${i} is a plain 401`);
    }

    const right = await client(base).login();
    assertJsonError(right, 429, 'right password while locked');
    const retryAfter = right.headers.get('retry-after');
    assert.match(retryAfter || '', /^\d+$/, 'Retry-After is a whole number of seconds');
    assert.ok(Number(retryAfter) >= 1 && Number(retryAfter) <= 15 * 60, `Retry-After within the 15 minute window (got ${retryAfter})`);
    assert.ok(Number(retryAfter) > 14 * 60, `Retry-After reflects the 15 minute window (got ${retryAfter})`);
    assert.deepEqual(setCookies(right), [], 'no cookie while locked');

    for (const [label, body] of [['wrong password', { password: 'wrong' }], ['missing password', {}], ['null password', { password: null }]]) {
      const res = await client(base).post('/api/login', body);
      assertJsonError(res, 429, `${label} while locked`);
      assert.match(res.headers.get('retry-after') || '', /^\d+$/);
    }
    assert.equal(await sessions.countDocuments(), sessionsBefore, 'no session was created while locked');

    // The lock is about logging in. Everything else keeps working.
    assert.equal((await existing.get('/api/appointments')).status, 200, 'an existing session keeps working');
    assert.deepEqual((await existing.get('/api/session')).data, { authenticated: true });
    assert.equal((await client(base).get('/api/health')).status, 200);
    assert.deepEqual((await client(base).get('/api/session')).data, { authenticated: false });
    assert.equal((await existing.post('/api/logout')).status, 200, 'logging out still works');

    const stillLocked = await client(base).login();
    assert.equal(stillLocked.status, 429, 'and the lock is still in place afterwards');
  });
});

const threeAttempts = ({ stack, loggedIn }) => describe('login rate limit (LOGIN_MAX_ATTEMPTS=3)', () => {
  test('failures of every kind count, a success resets, the third failure in a row locks', async () => {
    const base = stack.baseUrl;
    const KINDS = [{ password: 'wrong' }, {}, { password: 12345 }, { password: null }, { password: '' }, { password: [PW] }];

    // Two failures, success, two failures, success: never locked.
    let k = 0;
    for (let round = 1; round <= 3; round += 1) {
      for (let i = 1; i <= 2; i += 1) {
        const res = await client(base).post('/api/login', KINDS[k % KINDS.length]);
        k += 1;
        assertJsonError(res, 401, `round ${round}, failure ${i}`);
      }
      assert.equal((await client(base).login()).status, 200, `round ${round}: success after two failures`);
    }

    const existing = await loggedIn();
    for (const body of [{ password: 'wrong' }, {}, { password: 12345 }]) {
      assertJsonError(await client(base).post('/api/login', body), 401, `failure with ${JSON.stringify(body)}`);
    }
    const locked = await client(base).login();
    assertJsonError(locked, 429, 'right password after three failures');
    const retryAfter = Number(locked.headers.get('retry-after'));
    assert.ok(Number.isInteger(retryAfter) && retryAfter >= 1 && retryAfter <= 900, `Retry-After (got ${locked.headers.get('retry-after')})`);
    assert.deepEqual(setCookies(locked), []);

    // Pretending to be someone else does not help when no proxy is trusted.
    for (const headers of [
      { 'x-forwarded-for': '203.0.113.7' },
      { 'x-forwarded-for': '203.0.113.8, 198.51.100.1' },
      { 'x-real-ip': '203.0.113.9' },
      { forwarded: 'for=203.0.113.10' },
      { 'x-client-ip': '203.0.113.11', 'cf-connecting-ip': '203.0.113.12' },
    ]) {
      const res = await client(base).request('POST', '/api/login', { json: { password: PW }, headers });
      assertJsonError(res, 429, `locked despite ${JSON.stringify(headers)}`);
      assert.deepEqual(setCookies(res), []);
    }

    assert.equal((await existing.get('/api/appointments')).status, 200, 'an existing session keeps working');
  });
});

// ---------------------------------------------------------------------------
// No admin password configured
// ---------------------------------------------------------------------------
const attemptsAtOnce = ({ stack, sessionsCol, loggedIn }) => describe('login attempts that arrive at the same instant (LOGIN_MAX_ATTEMPTS=5)', () => {
  test('of 12 wrong passwords at once exactly five are looked at, and the address is locked', async () => {
    const existing = await loggedIn();
    const results = await Promise.all(Array.from({ length: 12 }, (_, i) => client(stack.baseUrl).login(`guess-${i}`)));
    assert.deepEqual(results.map((r) => r.status).sort(), [...Array(5).fill(401), ...Array(7).fill(429)]);
    for (const res of results) {
      assertJsonError(res, res.status, 'a simultaneous guess');
      assert.equal(/^\d+$/.test(res.headers.get('retry-after') || ''), res.status === 429, 'Retry-After comes with the 429 answers');
      assert.deepEqual(setCookies(res), []);
    }
    assertJsonError(await client(stack.baseUrl).login(), 429, 'the right password while locked');
    assert.equal(await sessionsCol().countDocuments(), 1, 'only the session from before exists');
    assert.equal((await existing.get('/api/appointments')).status, 200, 'and it keeps working');
  });
});

const noPassword = ({ stack, sessionsCol }) => describe('ADMIN_PASSWORD not set', () => {
  const base = () => stack.baseUrl;
  const sessions = sessionsCol;

  const ATTEMPTS = [
    ['the usual test password', { password: PW }],
    ['an empty string', { password: '' }],
    ['a missing password', {}],
    ['null', { password: null }],
    ['the word undefined', { password: 'undefined' }],
    ['a space', { password: ' ' }],
    ['false', { password: false }],
  ];
  for (const [label, body] of ATTEMPTS) {
    test(`login with ${label} -> 503 and no cookie`, async () => {
      const c = client(base());
      const res = await c.post('/api/login', body);
      assertJsonError(res, 503, label);
      assert.deepEqual(setCookies(res), []);
      assert.equal(c.jar.size, 0);
      assert.deepEqual((await c.get('/api/session')).data, { authenticated: false });
    });
  }

  test('login without a body -> 503', async () => {
    assertJsonError(await client(base()).request('POST', '/api/login'), 503, 'no body');
  });

  test('repeated attempts stay 503 and never create a session', async () => {
    for (let i = 0; i < 8; i += 1) {
      assert.equal((await client(base()).login('')).status, 503, `attempt ${i + 1}`);
    }
    assert.equal(await sessions().countDocuments(), 0);
  });

  test('every admin route answers 401', async () => {
    const id = randomId();
    await assertAllUnauthorized(base(), {}, id, 'no password, no cookie');
    await assertAllUnauthorized(base(), { 'x-logged-in': 'true' }, id, 'no password, x-logged-in');
    await assertAllUnauthorized(base(), cookieHeader(randomToken()), id, 'no password, unknown token');
    await assertAllUnauthorized(base(), { cookie: `${COOKIE}=` }, id, 'no password, empty cookie');
  });

  test('a session row planted in the database does not open the door', async () => {
    const future = new Date(Date.now() + 3600000);
    const planted = [];
    // Fingerprints the app could plausibly compare against when the password is empty.
    for (const fingerprint of [
      sha256('session:').slice(0, 32),
      sha256('session:undefined').slice(0, 32),
      sha256(`session:${PW}`).slice(0, 32),
      sha256('').slice(0, 32),
      '',
    ]) {
      const token = randomToken();
      await sessions().insertOne({ tokenHash: sha256(token), passwordFingerprint: fingerprint, expiresAt: future });
      planted.push(token);
    }
    try {
      for (const token of planted) {
        await assertAllUnauthorized(base(), cookieHeader(token), randomId(), 'planted session');
        assert.deepEqual((await client(base()).get('/api/session', { headers: cookieHeader(token) })).data, { authenticated: false });
        assertRedirectsToLogin(await client(base()).get('/admin.html', { headers: cookieHeader(token) }), 'planted session on /admin.html');
      }
    } finally {
      await sessions().deleteMany({});
    }
  });

  test('the pages behave as logged out and the public site still works', async () => {
    assertRedirectsToLogin(await client(base()).get('/admin.html'), '/admin.html');
    assertRedirectsToLogin(await client(base()).get('/admin'), '/admin');
    const login = await client(base()).get('/login.html');
    assert.equal(login.status, 200);
    assert.match(login.headers.get('content-type') || '', /text\/html/);
    assert.deepEqual((await client(base()).get('/api/health')).data, { status: 'ok' });
    assert.equal((await client(base()).get('/api/public-appointments')).status, 200);
  });
});

// ---------------------------------------------------------------------------
// Restarts and password changes (own stack: these tests restart the server)
// ---------------------------------------------------------------------------
const restarts = ({ stack, sessionsCol, loggedIn }) => describe('sessions across restarts and password changes', () => {
  const CHANGED = 'a-different-test-password';

  test('Max-Age follows SESSION_HOURS (2 hours -> 7200) and so does the stored expiry', async () => {
    const sessions = sessionsCol();
    const t0 = Date.now();
    const { res, doc } = await loginTracked(stack.baseUrl, sessions);
    const [cookie] = setCookies(res);
    assert.equal(cookie.attrs.get('max-age'), '7200', cookie.raw);
    assert.ok(doc.expiresAt instanceof Date, 'the session row has an expiresAt date');
    const lifetime = doc.expiresAt.getTime() - t0;
    assert.ok(Math.abs(lifetime - 2 * 3600000) < 60000, `expires 2 hours from now (got ${lifetime} ms)`);
  });

  test('a session survives a restart with the same password', async () => {
    const admin = await loggedIn();
    const token = admin.jar.get(COOKIE);
    await stack.restartApp();
    const res = await client(stack.baseUrl).get('/api/appointments', { headers: cookieHeader(token) });
    assert.equal(res.status, 200, 'sessions live in the database, not in the process');
    assert.deepEqual((await client(stack.baseUrl).get('/api/session', { headers: cookieHeader(token) })).data, { authenticated: true });
  });

  test('a session stops working after ADMIN_PASSWORD changes', async () => {
    const admin = await loggedIn();
    const token = admin.jar.get(COOKIE);
    assert.equal((await admin.get('/api/appointments')).status, 200);

    await stack.restartApp({ ADMIN_PASSWORD: CHANGED });
    try {
      const base = stack.baseUrl;
      await assertAllUnauthorized(base, cookieHeader(token), randomId(), 'session from the old password');
      assert.deepEqual((await client(base).get('/api/session', { headers: cookieHeader(token) })).data, { authenticated: false });
      assertRedirectsToLogin(await client(base).get('/admin.html', { headers: cookieHeader(token) }), 'old session on /admin.html');
      assertRedirectsToLogin(await client(base).get('/admin', { headers: cookieHeader(token) }), 'old session on /admin');
      assert.equal((await client(base).get('/login.html', { headers: cookieHeader(token) })).status, 200, 'the login page is shown, not skipped');

      assertJsonError(await client(base).login(PW), 401, 'the old password');
      const fresh = client(base);
      assert.equal((await fresh.login(CHANGED)).status, 200, 'the new password logs in');
      assert.equal((await fresh.get('/api/appointments')).status, 200);
      assert.notEqual(fresh.jar.get(COOKIE), token);

      // Logging in with the new password must not revive the old session.
      assertJsonError(await client(base).get('/api/appointments', { headers: cookieHeader(token) }), 401, 'old session after a new login');
    } finally {
      await stack.restartApp();
    }
    assert.equal((await client(stack.baseUrl).login(PW)).status, 200, 'back on the original password');
    assertJsonError(await client(stack.baseUrl).login(CHANGED), 401, 'the other password no longer works');
  });

  test('a session stops working when ADMIN_PASSWORD is removed', async () => {
    const admin = await loggedIn();
    const token = admin.jar.get(COOKIE);

    await stack.restartApp({ ADMIN_PASSWORD: '' });
    try {
      const base = stack.baseUrl;
      await assertAllUnauthorized(base, cookieHeader(token), randomId(), 'session after the password was removed');
      assert.deepEqual((await client(base).get('/api/session', { headers: cookieHeader(token) })).data, { authenticated: false });
      assertRedirectsToLogin(await client(base).get('/admin.html', { headers: cookieHeader(token) }), 'old session on /admin.html');
      assertJsonError(await client(base).login(PW), 503, 'login without a configured password');
      assertJsonError(await client(base).login(''), 503, 'empty password without a configured password');
    } finally {
      await stack.restartApp();
    }
  });
});

// ---------------------------------------------------------------------------
// The protected pages
// ---------------------------------------------------------------------------
const pages = ({ stack, loggedIn }) => describe('pages: /admin.html, /admin and /login.html', () => {
  test('logged out: /admin.html and /admin redirect (302) to /login.html', async () => {
    for (const urlPath of ['/admin.html', '/admin', '/admin.html?tab=logs', '/admin?next=/admin.html']) {
      assertRedirectsToLogin(await client(stack.baseUrl).get(urlPath), urlPath);
    }
  });

  test('logged out: /login.html is served', async () => {
    const res = await client(stack.baseUrl).get('/login.html');
    assert.equal(res.status, 200);
    assert.match(res.headers.get('content-type') || '', /text\/html/);
    assert.match(res.text, /<form/i);
    assert.match(res.text, /type="password"/i);
    assert.ok(!isDashboard(res.text));
  });

  const NOT_LOGGED_IN = [
    ['a garbage cookie', () => ({ cookie: `${COOKIE}=garbage` })],
    ['an empty cookie', () => ({ cookie: `${COOKIE}=` })],
    ['a well-formed but unknown token', () => cookieHeader(randomToken())],
    ['the old "x-logged-in: true" header', () => ({ 'x-logged-in': 'true' })],
    ['a cookie called logged_in', () => ({ cookie: 'logged_in=true; admin=true' })],
  ];
  for (const [label, headers] of NOT_LOGGED_IN) {
    test(`${label} does not open /admin.html or /admin`, async () => {
      for (const urlPath of ['/admin.html', '/admin']) {
        assertRedirectsToLogin(await client(stack.baseUrl).get(urlPath, { headers: headers() }), `${label} on ${urlPath}`);
      }
      const login = await client(stack.baseUrl).get('/login.html', { headers: headers() });
      assert.equal(login.status, 200, 'and the login page is shown');
    });
  }

  test('logged in: /admin.html is served', async () => {
    const admin = await loggedIn();
    const res = await admin.get('/admin.html');
    assert.equal(res.status, 200);
    assert.match(res.headers.get('content-type') || '', /text\/html/);
    assert.ok(res.text.includes(dashboard.title), 'the dashboard page is what comes back');
    assert.ok(res.text.includes(dashboard.chunk));
  });

  test('logged in: /admin leads to the dashboard', async () => {
    const admin = await loggedIn();
    let res = await admin.get('/admin');
    if (res.status >= 300 && res.status < 400) {
      const location = res.headers.get('location');
      assert.equal(new URL(location, 'http://site.test').pathname, '/admin.html', 'a redirect may only lead to the dashboard');
      res = await admin.get(new URL(location, 'http://site.test').pathname);
    }
    assert.equal(res.status, 200);
    assert.ok(isDashboard(res.text));
  });

  test('logged in: /login.html redirects to /admin.html', async () => {
    const admin = await loggedIn();
    const res = await admin.get('/login.html');
    assert.ok(res.status >= 300 && res.status < 400, `a redirect (got ${res.status})`);
    assert.equal(new URL(res.headers.get('location'), 'http://site.test').pathname, '/admin.html');
  });

  test('after logout the pages are closed again', async () => {
    const admin = await loggedIn();
    assert.equal((await admin.get('/admin.html')).status, 200);
    const token = admin.jar.get(COOKIE);
    await admin.post('/api/logout');
    assertRedirectsToLogin(await admin.get('/admin.html'), 'after logout');
    assertRedirectsToLogin(await client(stack.baseUrl).get('/admin.html', { headers: cookieHeader(token) }), 'old cookie after logout');
    assert.equal((await admin.get('/login.html')).status, 200);
  });

  // The page has one address. A query or fragment does not change which page is asked for;
  // everything else in this list is another spelling, and gets a redirect or a 404.
  const SAME_ADDRESS = ['/admin.html', '/admin.html?x=1', '/admin.html#top'];
  const SPELLINGS = [
    '/ADMIN.HTML', '/Admin.html', '/admin.HTML', '/admin', '/ADMIN', '/Admin',
    '/admin.html/', '/admin/', '//admin.html', '///admin.html', '//admin',
    '/./admin.html', '/x/../admin.html', '/login.html/../admin.html', '/admin.html/.', '/admin.html/x', '/admin.html;x',
    '/%61dmin.html', '/admin%2ehtml', '/admin%2Ehtml', '/admin.htm%6c', '/%61%64%6d%69%6e%2e%68%74%6d%6c',
    '/%2e/admin.html', '/%2fadmin.html', '/\\admin.html', '/.%2fadmin.html',
    '/admin.html%20', '/admin.html.', '/admin.html%00', '/admin.html::$DATA', '/ADMIN~1.HTM', '/admin%',
    // where the file really is
    '/views/admin.html', '/../views/admin.html', '/..%2fviews%2fadmin.html', '/%2e%2e/views/admin.html', '/..%5cviews%5cadmin.html', '/public/admin.html',
  ];

  async function checkSpellings(paths, headers, redirectTo) {
    const wrong = [];
    for (const spelling of paths) {
      const res = await rawGet(stack.baseUrl, spelling, headers);
      const redirect = res.status >= 300 && res.status < 400;
      if (isDashboard(res.text)) wrong.push(`${spelling} -> ${res.status} with the dashboard page`);
      else if (redirect && res.headers.location !== redirectTo) wrong.push(`${spelling} -> ${res.status} to ${res.headers.location}`);
      else if (!redirect && res.status !== 404) wrong.push(`${spelling} -> ${res.status} ${res.error || ''}`);
    }
    assert.deepEqual(wrong, []);
  }

  test('logged out: every spelling of the address is a redirect to the login page or a 404, never the dashboard', async () => {
    await checkSpellings([...SAME_ADDRESS, ...SPELLINGS], {}, '/login.html');
  });

  test('logged in: only /admin.html itself serves the dashboard; every other spelling is a redirect to it or a 404', async () => {
    const admin = await loggedIn();
    const headers = cookieHeader(admin.jar.get(COOKIE));
    for (const urlPath of SAME_ADDRESS) {
      const res = await rawGet(stack.baseUrl, urlPath, headers);
      assert.equal(res.status, 200, urlPath);
      assert.ok(isDashboard(res.text), urlPath);
    }
    await checkSpellings(SPELLINGS, headers, '/admin.html');
  });
});

// ---------------------------------------------------------------------------
// GET /api/appointments
// ---------------------------------------------------------------------------
const listing = ({ appointmentsCol, loggedIn, book, resetData }) => describe('GET /api/appointments', () => {
  let admin;
  before(async () => { admin = await loggedIn(); });
  beforeEach(resetData);

  test('an empty schedule is an empty array', async () => {
    const res = await admin.get('/api/appointments');
    assert.equal(res.status, 200);
    assert.match(res.headers.get('content-type') || '', /application\/json/);
    assert.deepEqual(res.data, []);
  });

  test('each row has exactly the documented keys, with a string id and never _id or __v', async () => {
    const booked = await book({ name: 'Ada Lovelace', email: 'ada@example.test', service: 'SEO', date: day(6), time: '09:30' });
    const res = await admin.get('/api/appointments');
    assert.equal(res.data.length, 1);
    const row = res.data[0];
    assert.deepEqual(Object.keys(row).sort(), APPOINTMENT_KEYS);
    assert.equal(typeof row.id, 'string');
    assert.match(row.id, HEX24);
    assert.equal(row.id, booked.id, 'the id is the one the booking returned');
    assert.equal('_id' in row, false);
    assert.equal('__v' in row, false);
    assert.ok(!res.text.includes('"_id"') && !res.text.includes('"__v"'), 'no internal field anywhere in the answer');
    assert.deepEqual(core(row), { name: 'Ada Lovelace', email: 'ada@example.test', service: 'SEO', date: day(6), time: '09:30' });
    for (const key of ['createdAt', 'updatedAt']) {
      assert.equal(typeof row[key], 'string', `${key} is a date string`);
      const at = Date.parse(row[key]);
      assert.ok(!Number.isNaN(at), `${key} parses as a date`);
      assert.ok(at >= suiteStartedAt - 5000 && at <= Date.now() + 5000, `${key} is the time of the booking`);
    }
    assert.equal(row.reminderSentAt, null);
    assert.equal(row.reminderError, null);
    for (const internal of ['reminderClaimedAt', 'reminderRetryAt', 'reminderAttempts', 'tokenHash']) {
      assert.equal(internal in row, false, `${internal} is not exposed`);
    }
  });

  test('rows are sorted by start, whatever order they were booked in', async () => {
    const plan = [
      [day(9), '09:00', 'SEO'],
      [day(4), '16:30', 'Web Design'],
      [day(4), '08:15', 'Development'],
      [day(30), '00:00', 'Web Design'],
      [day(4), '08:15', 'SEO'], // same start as another, different service
      [day(3), '23:59', 'Web Design'],
      [day(200), '12:00', 'Development'],
      [day(4), '12:00', 'Web Design'],
      [day(9), '07:45', 'SEO'],
      [day(60), '18:00', 'SEO'],
    ];
    for (const [date, time, service] of plan) await book({ date, time, service });
    const rows = await listAppointments(admin);
    assert.equal(rows.length, plan.length);
    const starts = rows.map((r) => `${r.date} ${r.time}`);
    assert.deepEqual(starts, [...starts].sort(), 'ascending by date then time');
    assert.deepEqual([...starts].sort(), plan.map(([d, t]) => `${d} ${t}`).sort(), 'and every booking is there');
    assert.equal(new Set(rows.map((r) => r.id)).size, plan.length, 'ids are unique');
  });

  test('an appointment moved by the admin is re-sorted', async () => {
    const a = await book({ date: day(5), time: '10:00', service: 'SEO' });
    const b = await book({ date: day(6), time: '10:00', service: 'SEO' });
    const c = await book({ date: day(7), time: '10:00', service: 'SEO' });
    assert.deepEqual((await listAppointments(admin)).map((r) => r.id), [a.id, b.id, c.id]);
    assert.equal((await admin.put(`/api/appointments/${a.id}`, { date: day(8) })).status, 200);
    assert.deepEqual((await listAppointments(admin)).map((r) => r.id), [b.id, c.id, a.id]);
    assert.equal((await admin.put(`/api/appointments/${c.id}`, { date: day(-2) })).status, 200);
    assert.deepEqual((await listAppointments(admin)).map((r) => r.id), [c.id, b.id, a.id]);
  });

  test('reminder state is reported: a sent reminder and a failed one', async () => {
    const sent = await book({ time: '09:00' });
    const failed = await book({ time: '11:00' });
    const sentAt = new Date(Date.now() - 3600000);
    await appointmentsCol().updateOne({ _id: oid(sent.id) }, { $set: { reminderSentAt: sentAt } });
    await appointmentsCol().updateOne({ _id: oid(failed.id) }, { $set: { reminderError: 'Mailbox unavailable (simulated)' } });
    const rows = await listAppointments(admin);
    const sentRow = rows.find((r) => r.id === sent.id);
    const failedRow = rows.find((r) => r.id === failed.id);
    assert.equal(sentRow.reminderSentAt, sentAt.toISOString());
    assert.equal(sentRow.reminderError, null);
    assert.equal(failedRow.reminderSentAt, null);
    assert.equal(failedRow.reminderError, 'Mailbox unavailable (simulated)');
  });
});

// ---------------------------------------------------------------------------
// PUT /api/appointments/:id
// ---------------------------------------------------------------------------
const editing = ({ stack, appointmentsCol, loggedIn, book, resetData, rawAppointment, rawAll, logCount }) => describe('PUT /api/appointments/:id', () => {
  let admin;
  before(async () => { admin = await loggedIn(); });
  beforeEach(resetData);

  const put = (id, body, options) => admin.put(`/api/appointments/${id}`, body, options);

  async function assertRefused(res, status, id, docBefore, label) {
    assertJsonError(res, status, label);
    assert.deepEqual(await rawAppointment(id), docBefore, `${label}: the appointment is unchanged`);
  }

  test('a full edit changes every field and nothing else', async () => {
    const a = await book({ name: 'Ada Lovelace', email: 'ada@example.test', service: 'Web Design', date: day(5), time: '10:00' });
    const original = await getOne(admin, a.id);
    const changes = { name: 'Grace Hopper', email: 'grace@example.test', service: 'SEO', date: day(7), time: '15:30' };

    const res = await put(a.id, changes);
    assert.equal(res.status, 200, res.text);
    assert.deepEqual(Object.keys(res.data).sort(), ['appointment', 'success']);
    assert.equal(res.data.success, true);
    assert.deepEqual(Object.keys(res.data.appointment).sort(), APPOINTMENT_KEYS);
    assert.deepEqual(core(res.data.appointment), changes);
    assert.equal(res.data.appointment.id, a.id, 'the id never changes');
    assert.equal(res.data.appointment.createdAt, original.createdAt, 'createdAt never changes');
    assert.ok(Date.parse(res.data.appointment.updatedAt) >= Date.parse(original.updatedAt), 'updatedAt moves forward');
    assert.equal('_id' in res.data.appointment, false);
    assert.equal('__v' in res.data.appointment, false);

    const rows = await listAppointments(admin);
    assert.equal(rows.length, 1, 'no second row appeared');
    assert.deepEqual(rows[0], res.data.appointment, 'the list shows what the edit returned');
    assert.deepEqual(core(await rawAppointment(a.id)), changes, 'and that is what is stored');

    const slots = await client(stack.baseUrl).get('/api/public-appointments');
    assert.deepEqual(slots.data, [{ service: 'SEO', date: day(7), time: '15:30' }], 'the public calendar shows the new slot only');
  });

  const SINGLE = [
    ['name', () => 'Margaret Hamilton'],
    ['email', () => 'margaret@example.test'],
    ['service', () => 'Development'],
    ['date', () => day(12)],
    ['time', () => '16:45'],
  ];
  for (const [field, value] of SINGLE) {
    test(`a partial edit of only "${field}" leaves the other fields untouched`, async () => {
      const a = await book({ name: 'Ada Lovelace', email: 'ada@example.test', service: 'Web Design', date: day(5), time: '10:00' });
      const original = await getOne(admin, a.id);
      const res = await put(a.id, { [field]: value() });
      assert.equal(res.status, 200, res.text);
      assert.equal(res.data.success, true);
      const expected = { ...core(original), [field]: value() };
      assert.deepEqual(core(res.data.appointment), expected);
      assert.equal(res.data.appointment.id, a.id);
      assert.equal(res.data.appointment.createdAt, original.createdAt);
      assert.deepEqual(core(await getOne(admin, a.id)), expected);
      assert.deepEqual(core(await rawAppointment(a.id)), expected);
    });
  }

  test('an edit changes what it names and "updatedAt", and nothing else of the stored record', async () => {
    const a = await book({ name: 'Ada Lovelace', email: 'ada@example.test', service: 'Web Design', date: day(5), time: '10:00' });
    // Booked long ago, and with a field that today's app does not know.
    const longAgo = new Date('2026-01-02T03:04:05.678Z');
    await appointmentsCol().updateOne({ _id: oid(a.id) }, { $set: { createdAt: longAgo, updatedAt: longAgo, note: 'from an older version' } });
    let doc = await rawAppointment(a.id);
    for (const changes of [
      { name: 'Margaret Hamilton' }, { email: 'margaret@example.test' }, { service: 'SEO' }, { date: day(12) }, { time: '16:45' }, { date: day(13), time: '08:30' },
      { name: 'Margaret Hamilton' }, // nothing new, but saved all the same
    ]) {
      const label = JSON.stringify(changes);
      const sentAt = Date.now();
      const res = await put(a.id, changes);
      assert.equal(res.status, 200, `${label}: ${res.text}`);
      const { updatedAt, ...stored } = await rawAppointment(a.id);
      assert.deepEqual({ ...stored, updatedAt: null }, { ...doc, ...changes, updatedAt: null }, label);
      assert.ok(updatedAt instanceof Date && updatedAt >= sentAt && updatedAt <= Date.now(), `${label}: updatedAt is the moment of the edit`);
      assert.equal(res.data.appointment.updatedAt, updatedAt.toISOString());
      assert.equal(res.data.appointment.createdAt, longAgo.toISOString());
      doc = { ...stored, updatedAt };
    }
  });

  test('a record without timestamps gets an "updatedAt", but no made-up "createdAt"', async () => {
    const { insertedId } = await appointmentsCol().insertOne({ name: 'Old Row', email: 'old@example.test', service: 'SEO', date: day(5), time: '10:00' });
    const res = await put(String(insertedId), { name: 'Old Row Renamed' });
    assert.equal(res.status, 200, res.text);
    const doc = await rawAppointment(insertedId);
    assert.ok(doc.updatedAt instanceof Date);
    assert.equal('createdAt' in doc, false);
  });

  test('pairs of fields can be edited together (date + time, as drag-and-drop sends)', async () => {
    const a = await book({ name: 'Drag Me', email: 'drag@example.test', service: 'SEO', date: day(5), time: '10:00' });
    const res = await put(a.id, { date: day(6), time: '13:15' });
    assert.equal(res.status, 200, res.text);
    assert.deepEqual(core(res.data.appointment), { name: 'Drag Me', email: 'drag@example.test', service: 'SEO', date: day(6), time: '13:15' });
  });

  const TIMES = [
    ['9:05', '09:05'],
    ['09:05', '09:05'],
    ['09:05:00', '09:05'],
    ['9:05:00', '09:05'],
    ['0:00', '00:00'],
    ['00:00:00', '00:00'],
    ['23:59', '23:59'],
    ['7:30:59', '07:30'],
    ['12:00', '12:00'],
  ];
  test('times are normalised to HH:MM in the answer, the list and the database', async () => {
    const a = await book({ service: 'Development', date: day(5), time: '18:00' });
    for (const [sent, stored] of TIMES) {
      const res = await put(a.id, { time: sent });
      assert.equal(res.status, 200, `time "${sent}": ${res.text}`);
      assert.equal(res.data.appointment.time, stored, `"${sent}" is answered as "${stored}"`);
      assert.equal((await rawAppointment(a.id)).time, stored, `"${sent}" is stored as "${stored}"`);
      assert.equal((await getOne(admin, a.id)).time, stored, `"${sent}" is listed as "${stored}"`);
    }
  });

  test('names are trimmed and inner whitespace is collapsed; 1 and 100 characters are accepted', async () => {
    const a = await book();
    const spaced = await put(a.id, { name: '   Ada    Lovelace \t King  ' });
    assert.equal(spaced.status, 200, spaced.text);
    assert.equal(spaced.data.appointment.name, 'Ada Lovelace King');
    assert.equal((await rawAppointment(a.id)).name, 'Ada Lovelace King');

    const one = await put(a.id, { name: 'X' });
    assert.equal(one.status, 200, one.text);
    assert.equal(one.data.appointment.name, 'X');

    const hundred = 'n'.repeat(100);
    const max = await put(a.id, { name: `  ${hundred}  ` });
    assert.equal(max.status, 200, max.text);
    assert.equal(max.data.appointment.name, hundred);

    const unicode = await put(a.id, { name: 'Zoë Müller-O\'Brien 山田' });
    assert.equal(unicode.status, 200, unicode.text);
    assert.equal(unicode.data.appointment.name, 'Zoë Müller-O\'Brien 山田');
  });

  test('text that looks like markup, a query or a database expression is stored as plain text, unchanged', async () => {
    const a = await book();
    for (const name of ['<script>alert(1)</script> {"$gt":""}', '$email', '$$NOW', '$$REMOVE', '$$ROOT.name', '{"$set":{"service":"SEO"}}', 'a.b.$[].c', "$& $1 $$ $`"]) {
      const res = await put(a.id, { name });
      assert.equal(res.status, 200, `${name}: ${res.text}`);
      assert.equal(res.data.appointment.name, name);
      assert.equal((await rawAppointment(a.id)).name, name);
      assert.equal((await getOne(admin, a.id)).name, name);
      assert.ok((await admin.get('/api/logs')).data[0].details.startsWith(`${name} – `), `${name}: in the history`);
    }
    const res = await put(a.id, { email: '$$NOW.{$name}@example.test' });
    assert.equal(res.status, 200, res.text);
    assert.equal((await rawAppointment(a.id)).email, '$$NOW.{$name}@example.test');
    assert.deepEqual(core(await rawAppointment(a.id)), { ...core(a), name: "$& $1 $$ $`", email: '$$NOW.{$name}@example.test' }, 'no other field was touched');
  });

  test('an email domain with letters of another language is stored in the form mail servers use', async () => {
    const a = await book();
    for (const [email, stored] of [['info@müller.test', 'info@xn--mller-kva.test'], ['info@例え.テスト', 'info@xn--r8jz45g.xn--zckzah']]) {
      const res = await put(a.id, { email });
      assert.equal(res.status, 200, res.text);
      assert.equal(res.data.appointment.email, stored);
      assert.equal((await rawAppointment(a.id)).email, stored);
    }
  });

  test('an email of exactly 254 characters is accepted', async () => {
    const a = await book();
    const email = `${'a'.repeat(64)}@${'b'.repeat(63)}.${'c'.repeat(63)}.${'d'.repeat(56)}.test`;
    assert.equal(email.length, 254);
    const res = await put(a.id, { email });
    assert.equal(res.status, 200, res.text);
    assert.equal(res.data.appointment.email, email);
  });

  const INVALID_IDS = [
    'abc', '123', '0', '-1', 'undefined', 'null', 'true', 'NaN',
    'a'.repeat(23), 'a'.repeat(25), 'a'.repeat(12), 'g'.repeat(24), 'z'.repeat(24),
    '507f1f77bcf86cd79943901', '507f1f77bcf86cd7994390111', '507f1f77bcf86cd79943901g',
    '507f1f77-bcf8-6cd7-9943-9011', '507f1f77bcf86cd799439011.json', ' 507f1f77bcf86cd799439011',
    '507f1f77bcf86cd799439011 ', '507f1f77bcf8 6cd799439011', '{"$ne":null}', '[object Object]',
    '../appointments', '507f1f77bcf86cd799439011/extra', '1e23', '５０７f1f77bcf86cd799439011', '*', '%',
  ];
  test('ids that are not appointment ids -> 400', async () => {
    const a = await book();
    const before1 = await rawAll();
    for (const id of INVALID_IDS) {
      const res = await put(encodeURIComponent(id), { name: 'Nobody' });
      assertJsonError(res, 400, `PUT with id ${JSON.stringify(id)}`);
    }
    const broken = await put('%E0%A4%A', { name: 'Nobody' });
    assertJsonError(broken, 400, 'PUT with a broken percent-escape as id');
    assert.deepEqual(await rawAll(), before1, 'nothing changed');
    assert.equal(await logCount(), 1);
    assert.ok(a.id);
  });

  test('an unknown id -> 404', async () => {
    await book();
    const before1 = await rawAll();
    for (const id of [randomId(), '000000000000000000000000', 'ffffffffffffffffffffffff', 'FFFFFFFFFFFFFFFFFFFFFFFF']) {
      const res = await put(id, { name: 'Nobody', email: 'nobody@example.test', service: 'SEO', date: day(5), time: '09:00' });
      assertJsonError(res, 404, `PUT with unknown id ${id}`);
    }
    assert.deepEqual(await rawAll(), before1, 'nothing changed and nothing was created');
    assert.equal(await logCount(), 1);
  });

  test('an invalid body for an unknown id is still not a 5xx', async () => {
    const res = await put(randomId(), { name: '' });
    assert.ok([400, 404].includes(res.status), `got ${res.status}`);
    assert.equal(typeof res.data?.error, 'string');
  });

  test('an empty body -> 400 and nothing changes', async () => {
    const a = await book();
    const docBefore = await rawAppointment(a.id);
    await assertRefused(await put(a.id, {}), 400, a.id, docBefore, 'empty object');
    await assertRefused(await admin.request('PUT', `/api/appointments/${a.id}`), 400, a.id, docBefore, 'no body at all');
    await assertRefused(await put(a.id, []), 400, a.id, docBefore, 'empty array');
    await assertRefused(await put(a.id, ['Grace Hopper']), 400, a.id, docBefore, 'array body');
    await assertRefused(await admin.request('PUT', `/api/appointments/${a.id}`, {
      body: 'name=Grace', headers: { 'content-type': 'application/x-www-form-urlencoded' },
    }), 400, a.id, docBefore, 'form-encoded body');
    await assertRefused(await admin.request('PUT', `/api/appointments/${a.id}`, {
      body: 'null', headers: { 'content-type': 'application/json' },
    }), 400, a.id, docBefore, 'JSON null');
    await assertRefused(await admin.request('PUT', `/api/appointments/${a.id}`, {
      body: '"Grace"', headers: { 'content-type': 'application/json' },
    }), 400, a.id, docBefore, 'JSON string');
    assert.equal(await logCount(), 1, 'no history entry for refused edits');
  });

  test('a body with only unknown fields counts as empty -> 400', async () => {
    const a = await book();
    const docBefore = await rawAppointment(a.id);
    const res = await put(a.id, { id: randomId(), _id: randomId(), createdAt: '2000-01-01T00:00:00.000Z', reminderSentAt: '2020-01-01T00:00:00.000Z', role: 'admin' });
    await assertRefused(res, 400, a.id, docBefore, 'unknown fields only');
    assert.equal(await logCount(), 1);
  });

  test('unknown extra fields are ignored', async () => {
    const a = await book({ name: 'Extra Fields', email: 'extra@example.test', service: 'SEO', date: day(5), time: '10:00' });
    const docBefore = await rawAppointment(a.id);
    const otherId = randomId();
    const res = await put(a.id, {
      name: 'Extra Fields Renamed',
      id: otherId,
      _id: otherId,
      __v: 99,
      createdAt: '2000-01-01T00:00:00.000Z',
      updatedAt: '2000-01-01T00:00:00.000Z',
      reminderSentAt: '2020-01-01T00:00:00.000Z',
      reminderError: 'injected',
      reminderAttempts: 99,
      reminderClaimedAt: '2020-01-01T00:00:00.000Z',
      reminderRetryAt: '2099-01-01T00:00:00.000Z',
      isAdmin: true,
      notes: 'not a real field',
      $set: { email: 'evil@example.test' },
      'email.$ne': 'x',
      constructor: { prototype: { polluted: true } },
    });
    assert.equal(res.status, 200, res.text);
    assert.deepEqual(Object.keys(res.data.appointment).sort(), APPOINTMENT_KEYS, 'no extra key in the answer');
    assert.deepEqual(core(res.data.appointment), { name: 'Extra Fields Renamed', email: 'extra@example.test', service: 'SEO', date: day(5), time: '10:00' });
    assert.equal(res.data.appointment.id, a.id);
    assert.equal(res.data.appointment.reminderSentAt, null);
    assert.equal(res.data.appointment.reminderError, null);

    const docAfter = await rawAppointment(a.id);
    assert.ok(docAfter, 'the row kept its id');
    assert.equal(await rawAppointment(otherId), null, 'no row with the injected id');
    assert.deepEqual(Object.keys(docAfter).sort(), Object.keys(docBefore).sort(), 'no new field was stored');
    assert.deepEqual(docAfter.createdAt, docBefore.createdAt);
    assert.equal(docAfter.reminderSentAt, null);
    assert.equal(docAfter.reminderError, null);
    assert.equal(docAfter.reminderAttempts, docBefore.reminderAttempts);
    assert.equal(docAfter.reminderRetryAt, null);
    assert.equal(docAfter.reminderClaimedAt, null);
    assert.equal(docAfter.email, 'extra@example.test');
    assert.equal({}.polluted, undefined);
    assert.equal((await rawAll()).length, 1);
  });

  const INVALID = {
    name: [
      '', '   ', '\t\n', 'n'.repeat(101), 'n'.repeat(5000), 123, 0, null, true, ['Ada'], { first: 'Ada' },
      'Bad\u0000Name', 'Bad\u0007Name', 'Bad\u001bName', 'Bad\u001fName', 'Bad\u007fName',
      'Bad\u200bName', 'Bad\u202eName', 'Bad\u061cName', 'Bad\u2060Name', '\u3164', '\u2800',
    ],
    email: [
      '', '   ', 'not-an-email', 'a@b', 'a@@example.test', 'a b@example.test', '@example.test', 'a@', 'a@.test', 'a@example..test',
      'a@example.test.', 'a@-example.test', 'Ada <ada@example.test>', 'ada@example.test, eve@example.test',
      'ada@example.test\r\nBcc: eve@example.test', `${'a'.repeat(65)}@example.test`,
      `${'a'.repeat(64)}@${'b'.repeat(63)}.${'c'.repeat(63)}.${'d'.repeat(57)}.test`, // 255 characters
      'a\u200bb@example.test', 'a\ufe0fb@example.test', 'a\u2800b@example.test', 'a@müller', 'a@mü ller.test', 'a@müller..test',
      123, null, false, ['ada@example.test'], { $ne: null },
    ],
    service: [
      '', 'Hacking', 'seo', 'SEO & Analytics', 'web design', 'WEB DESIGN', ' SEO', 'SEO ', 'Web Design, SEO', 'Other',
      null, 3, true, ['SEO'], { value: 'SEO' },
    ],
    date: [
      '', 'tomorrow', 'today', '2027-02-30', '2027-13-01', '2027-00-10', '2027-01-00', '2027-01-32', '2027-02-29',
      '2027-1-5', '27-01-05', '2027/01/05', '05-01-2027', '2027-01-05T10:00', '2027-01-05 ', ' 2027-01-05', '20270105',
      20270105, null, true, ['2027-01-05'], { $gt: '' },
    ],
    time: [
      '', 'noon', '24:00', '25:00', '12:60', '9', '12', '12:5', '1200', '9:05 PM', '9:05pm', '-1:00', '12:00:60', '12:00:00:00',
      '12-00', '12.00', 900, 0, null, false, ['10:00'], { $gt: '' },
    ],
  };
  for (const [field, values] of Object.entries(INVALID)) {
    test(`invalid "${field}" values -> 400 and nothing changes`, async () => {
      const a = await book({ name: 'Stays The Same', email: 'same@example.test', service: 'Web Design', date: day(5), time: '10:00' });
      const docBefore = await rawAppointment(a.id);
      for (const value of values) {
        const label = `${field} = ${JSON.stringify(value)?.slice(0, 60)}`;
        const res = await put(a.id, { [field]: value });
        await assertRefused(res, 400, a.id, docBefore, label);
        if (res.data.fields !== undefined) {
          assert.equal(typeof res.data.fields[field], 'string', `${label}: "fields" names the bad field`);
          assert.deepEqual(Object.keys(res.data.fields), [field], `${label}: and only that field`);
        }
      }
      assert.equal(await logCount(), 1, 'refused edits leave no history entry');
    });
  }

  test('one invalid field refuses the whole edit: the valid fields are not applied', async () => {
    const a = await book({ name: 'All Or Nothing', email: 'all@example.test', service: 'Web Design', date: day(5), time: '10:00' });
    const docBefore = await rawAppointment(a.id);
    const CASES = [
      { name: 'Valid New Name', email: 'not-an-email' },
      { name: '', email: 'valid@example.test' },
      { date: day(6), time: '25:00' },
      { date: '2027-02-30', time: '11:00' },
      { name: 'Valid New Name', email: 'valid@example.test', service: 'Hacking', date: day(6), time: '11:00' },
      { name: 'Valid New Name', email: 'valid@example.test', service: 'SEO', date: day(6), time: null },
    ];
    for (const body of CASES) {
      await assertRefused(await put(a.id, body), 400, a.id, docBefore, JSON.stringify(body));
    }
    const several = await put(a.id, { name: '', email: 'nope', service: 'Hacking', date: 'tomorrow', time: 'noon' });
    await assertRefused(several, 400, a.id, docBefore, 'five invalid fields');
    if (several.data.fields !== undefined) {
      assert.deepEqual(Object.keys(several.data.fields).sort(), ['date', 'email', 'name', 'service', 'time'], 'every bad field is named');
    }
    assert.equal(await logCount(), 1);
  });

  test('malformed JSON -> 400 and a body over 10kb -> 413, nothing changes', async () => {
    const a = await book();
    const docBefore = await rawAppointment(a.id);
    const broken = await admin.request('PUT', `/api/appointments/${a.id}`, { body: '{"name": "Grace', headers: { 'content-type': 'application/json' } });
    await assertRefused(broken, 400, a.id, docBefore, 'malformed JSON');
    const huge = await put(a.id, { name: 'Grace', padding: 'x'.repeat(20000) });
    await assertRefused(huge, 413, a.id, docBefore, 'oversized body');
  });

  test('editing into the past is allowed', async () => {
    const a = await book({ service: 'SEO', date: day(5), time: '10:00' });
    for (const [date, time] of [[day(-1), '10:00'], [day(-30), '23:59'], [day(-400), '08:00'], ['2024-02-29', '12:00'], ['2001-01-01', '00:00']]) {
      const res = await put(a.id, { date, time });
      assert.equal(res.status, 200, `${date} ${time}: ${res.text}`);
      assert.equal(res.data.appointment.date, date);
      assert.equal(res.data.appointment.time, time);
      assert.deepEqual(core(await getOne(admin, a.id)), { ...core(a), date, time });
    }
    // A past appointment can still be edited and brought back to the future.
    assert.equal((await put(a.id, { name: 'Still Editable' })).status, 200);
    const back = await put(a.id, { date: day(3), time: '09:00' });
    assert.equal(back.status, 200, back.text);
    assert.equal(back.data.appointment.date, day(3));
  });

  test('a time earlier today is allowed for the admin', async () => {
    const a = await book({ service: 'Development', date: day(5), time: '10:00' });
    const res = await put(a.id, { date: day(0), time: '00:00' });
    assert.equal(res.status, 200, res.text);
    assert.equal(res.data.appointment.date, day(0));
  });

  test('moving next to another appointment of the same service: under 60 minutes -> 409, exactly 60 is fine', async () => {
    const D = day(6);
    const fixed = await book({ name: 'Fixed', service: 'Web Design', date: D, time: '10:00' });
    const mover = await book({ name: 'Mover', service: 'Web Design', date: D, time: '15:00' });
    const fixedBefore = await rawAppointment(fixed.id);
    const STEPS = [
      ['10:00', 409], ['10:01', 409], ['10:30', 409], ['10:59', 409], ['9:01', 409], ['09:30', 409], ['09:59', 409], ['10:00:00', 409],
      ['11:00', 200], ['10:45', 409], ['09:00', 200], ['09:15', 409], ['11:01', 200], ['08:59', 200], ['10:59:59', 409],
    ];
    for (const [time, expected] of STEPS) {
      const docBefore = await rawAppointment(mover.id);
      const logsBefore = await logCount();
      const res = await put(mover.id, { time });
      if (expected === 409) {
        await assertRefused(res, 409, mover.id, docBefore, `move to ${time}`);
        assert.equal(await logCount(), logsBefore, `move to ${time}: no history entry`);
      } else {
        assert.equal(res.status, 200, `move to ${time}: ${res.text}`);
        assert.equal(await logCount(), logsBefore + 1);
      }
      assert.deepEqual(await rawAppointment(fixed.id), fixedBefore, 'the other appointment is never touched');
    }
  });

  test('a clash is also found across midnight, in both directions', async () => {
    const D = day(6);
    const next = addDays(D, 1);
    const late = await book({ name: 'Late', service: 'SEO', date: D, time: '23:30' });
    const mover = await book({ name: 'Mover', service: 'SEO', date: next, time: '12:00' });
    for (const [date, time, expected] of [
      [next, '00:15', 409], [next, '00:00', 409], [next, '00:29', 409], [next, '00:30', 200],
      [D, '22:31', 409], [D, '22:30', 200],
    ]) {
      const docBefore = await rawAppointment(mover.id);
      const res = await put(mover.id, { date, time });
      if (expected === 409) await assertRefused(res, 409, mover.id, docBefore, `move to ${date} ${time}`);
      else assert.equal(res.status, 200, `move to ${date} ${time}: ${res.text}`);
    }

    const early = await book({ name: 'Early', service: 'Development', date: next, time: '00:20' });
    const other = await book({ name: 'Other', service: 'Development', date: D, time: '12:00' });
    for (const [date, time, expected] of [[D, '23:30', 409], [D, '23:21', 409], [D, '23:59', 409], [D, '23:20', 200]]) {
      const docBefore = await rawAppointment(other.id);
      const res = await put(other.id, { date, time });
      if (expected === 409) await assertRefused(res, 409, other.id, docBefore, `move to ${date} ${time}`);
      else assert.equal(res.status, 200, `move to ${date} ${time}: ${res.text}`);
    }
    assert.ok(late.id && early.id);
  });

  test('a clash by date change, and by date + time together', async () => {
    const taken = await book({ service: 'Development', date: day(8), time: '14:00' });
    const mover = await book({ service: 'Development', date: day(9), time: '14:30' });
    const docBefore = await rawAppointment(mover.id);
    await assertRefused(await put(mover.id, { date: day(8) }), 409, mover.id, docBefore, 'date only, lands 30 minutes after');
    await assertRefused(await put(mover.id, { date: day(8), time: '13:15' }), 409, mover.id, docBefore, 'date + time, 45 minutes before');
    await assertRefused(await put(mover.id, { date: day(8), time: '14:00', name: 'Renamed Too' }), 409, mover.id, docBefore, 'with a rename in the same edit');
    assert.equal((await rawAppointment(mover.id)).name, mover.name, 'the rename was not applied either');
    const ok = await put(mover.id, { date: day(8), time: '15:00' });
    assert.equal(ok.status, 200, ok.text);
    assert.ok(taken.id);
  });

  test('an appointment never clashes with itself', async () => {
    const a = await book({ name: 'Solo', email: 'solo@example.test', service: 'Web Design', date: day(6), time: '14:00' });
    for (const body of [
      { time: '14:00' },
      { date: day(6), time: '14:00' },
      { time: '14:30' }, // overlaps its own old slot
      { time: '14:00' }, // and back
      { time: '13:01' },
      { time: '13:59:00' },
      { name: 'Solo', email: 'solo@example.test', service: 'Web Design', date: day(6), time: '13:59' }, // identical values
      { service: 'Web Design' },
    ]) {
      const res = await put(a.id, body);
      assert.equal(res.status, 200, `${JSON.stringify(body)}: ${res.text}`);
    }
    assert.equal((await rawAll()).length, 1);
  });

  test('different services may share a time; changing the service into a taken time -> 409', async () => {
    const D = day(6);
    const web = await book({ name: 'Web', service: 'Web Design', date: D, time: '10:00' });
    const dev = await book({ name: 'Dev', service: 'Development', date: D, time: '10:00' });
    const docBefore = await rawAppointment(dev.id);

    await assertRefused(await put(dev.id, { service: 'Web Design' }), 409, dev.id, docBefore, 'service change into a taken time');
    await assertRefused(await put(dev.id, { service: 'Web Design', time: '10:30' }), 409, dev.id, docBefore, 'service + time, 30 minutes after');
    await assertRefused(await put(dev.id, { service: 'Web Design', name: 'Dev Renamed' }), 409, dev.id, docBefore, 'service change with a rename');

    const seo = await put(dev.id, { service: 'SEO' });
    assert.equal(seo.status, 200, seo.text);
    assert.equal(seo.data.appointment.service, 'SEO');
    assert.equal(seo.data.appointment.time, '10:00');

    const moved = await put(dev.id, { service: 'Web Design', time: '11:00' });
    assert.equal(moved.status, 200, `service change to exactly 60 minutes after: ${moved.text}`);

    // Moving another service's appointment onto the same time is fine.
    const third = await book({ name: 'Third', service: 'Development', date: D, time: '16:00' });
    const shared = await put(third.id, { time: '10:00' });
    assert.equal(shared.status, 200, shared.text);
    assert.deepEqual(core(await rawAppointment(web.id)), core(web), 'the first appointment was never touched');
  });

  test('renaming is possible even when two old rows already overlap', async () => {
    const D = day(6);
    const base = { email: 'overlap@example.test', service: 'SEO', date: D, createdAt: new Date(), updatedAt: new Date(), reminderSentAt: null, reminderError: null };
    const inserted = await appointmentsCol().insertMany([
      { ...base, name: 'Overlap One', time: '10:00' },
      { ...base, name: 'Overlap Two', time: '10:20' },
    ]);
    const [one, two] = Object.values(inserted.insertedIds).map(String);
    const renamed = await put(one, { name: 'Overlap One Renamed' });
    assert.equal(renamed.status, 200, renamed.text);
    const email = await put(two, { email: 'overlap2@example.test' });
    assert.equal(email.status, 200, email.text);
    // Moving one of them clear of the other resolves the overlap.
    const moved = await put(two, { time: '11:00' });
    assert.equal(moved.status, 200, moved.text);
  });

  test('an edit sends no email to anyone', async () => {
    const a = await book({ email: 'quiet@example.test' });
    await stack.mail.waitFor((m) => m.to.includes('quiet@example.test'));
    stack.mail.clear();
    assert.equal((await put(a.id, { time: '12:00' })).status, 200);
    assert.equal((await put(a.id, { email: 'quiet2@example.test' })).status, 200);
    await sleep(300);
    assert.deepEqual(stack.mail.messages.map((m) => m.subject), []);
  });

  test('upper-case hex in the id refers to the same appointment', async () => {
    const a = await book();
    const res = await put(a.id.toUpperCase(), { name: 'Upper Case Id' });
    assert.ok(res.status < 500, `not a server error (got ${res.status})`);
    if (res.status === 200) {
      assert.equal(res.data.appointment.id, a.id);
      assert.equal((await rawAppointment(a.id)).name, 'Upper Case Id');
    } else {
      assert.equal((await rawAppointment(a.id)).name, a.name);
    }
    assert.equal((await rawAll()).length, 1);
  });
});

// ---------------------------------------------------------------------------
// Reminder state on edit
// ---------------------------------------------------------------------------
const reminderState = ({ appointmentsCol, loggedIn, book, resetData, rawAppointment }) => describe('PUT and the reminder state', () => {
  let admin;
  before(async () => { admin = await loggedIn(); });
  beforeEach(resetData);

  const put = (id, body) => admin.put(`/api/appointments/${id}`, body);

  async function withSentReminder(overrides = {}) {
    const a = await book({ name: 'Reminded', email: 'reminded@example.test', service: 'SEO', date: day(5), time: '09:00', ...overrides });
    const sentAt = new Date(Date.now() - 2 * 3600000);
    await appointmentsCol().updateOne({ _id: oid(a.id) }, { $set: { reminderSentAt: sentAt, reminderAttempts: 1 } });
    assert.equal((await getOne(admin, a.id)).reminderSentAt, sentAt.toISOString(), 'fixture: the list shows the reminder as sent');
    return { a, sentAt };
  }

  async function assertCleared(id, label) {
    const row = await getOne(admin, id);
    assert.equal(row.reminderSentAt, null, `${label}: reminderSentAt is cleared in the list`);
    assert.equal(row.reminderError, null, `${label}: reminderError is cleared in the list`);
    const doc = await rawAppointment(id);
    assert.equal(doc.reminderSentAt, null, `${label}: reminderSentAt is cleared in the database`);
    assert.equal(doc.reminderError ?? null, null, `${label}: reminderError is cleared in the database`);
    assert.equal(doc.reminderRetryAt ?? null, null, `${label}: no retry is pending`);
    assert.equal(doc.reminderClaimedAt ?? null, null, `${label}: no claim is pending`);
    assert.equal(doc.reminderAttempts ?? 0, 0, `${label}: attempts start again from zero`);
  }

  async function assertKept(id, sentAt, label) {
    assert.equal((await getOne(admin, id)).reminderSentAt, sentAt.toISOString(), `${label}: reminderSentAt is kept in the list`);
    assert.deepEqual((await rawAppointment(id)).reminderSentAt, sentAt, `${label}: reminderSentAt is kept in the database`);
  }

  const RESETS = [
    ['a new time', () => ({ time: '13:00' })],
    ['a new date', () => ({ date: day(7) })],
    ['a new date and time', () => ({ date: day(8), time: '16:30' })],
    ['a new email', () => ({ email: 'corrected@example.test' })],
    ['a new service', () => ({ service: 'Development' })],
    ['a new time together with a rename', () => ({ name: 'Reminded Renamed', time: '13:00' })],
    ['a move into the past', () => ({ date: day(-2) })],
    ['a full edit that moves it', () => ({ name: 'Reminded', email: 'reminded@example.test', service: 'SEO', date: day(5), time: '9:30' })],
  ];
  for (const [label, body] of RESETS) {
    test(`${label} clears a sent reminder`, async () => {
      const { a } = await withSentReminder();
      const res = await put(a.id, body());
      assert.equal(res.status, 200, res.text);
      assert.equal(res.data.appointment.reminderSentAt, null, 'the answer already shows it cleared');
      await assertCleared(a.id, label);
    });
  }

  const KEEPS = [
    ['a rename only', () => ({ name: 'Reminded Renamed' })],
    ['the same email again', () => ({ email: 'reminded@example.test' })],
    ['the same date and time again', () => ({ date: day(5), time: '09:00' })],
    ['the same time written differently', () => ({ time: '9:00' })],
    ['the same time with seconds', () => ({ time: '09:00:00' })],
    ['a full edit that only renames', () => ({ name: 'Reminded Renamed', email: 'reminded@example.test', service: 'SEO', date: day(5), time: '09:00' })],
  ];
  for (const [label, body] of KEEPS) {
    test(`${label} keeps a sent reminder`, async () => {
      const { a, sentAt } = await withSentReminder();
      const res = await put(a.id, body());
      assert.equal(res.status, 200, res.text);
      assert.equal(res.data.appointment.reminderSentAt, sentAt.toISOString(), 'the answer shows it kept');
      await assertKept(a.id, sentAt, label);
    });
  }

  test('the same address with its domain written in another language is not a new address', async () => {
    const { a, sentAt } = await withSentReminder({ email: 'info@müller.test' });
    assert.equal((await put(a.id, { email: 'info@MÜLLER.test' })).status, 200);
    await assertKept(a.id, sentAt, 'info@müller.test again');
  });

  test('a failed reminder is given a fresh start when the email is corrected, and kept on a rename', async () => {
    const a = await book({ name: 'Bounced', email: 'bounced@bounce.test', service: 'Development', date: day(5), time: '09:00' });
    const failure = {
      reminderSentAt: null,
      reminderError: 'Mailbox unavailable (simulated)',
      reminderAttempts: 3,
      reminderRetryAt: new Date(Date.now() + 5 * 86400000),
      reminderClaimedAt: null,
    };
    await appointmentsCol().updateOne({ _id: oid(a.id) }, { $set: failure });

    assert.equal((await put(a.id, { name: 'Bounced Renamed' })).status, 200);
    const kept = await getOne(admin, a.id);
    assert.equal(kept.reminderError, failure.reminderError, 'a rename keeps the failure visible');
    assert.deepEqual((await rawAppointment(a.id)).reminderRetryAt, failure.reminderRetryAt, 'and the retry time untouched');

    const res = await put(a.id, { email: 'works@example.test' });
    assert.equal(res.status, 200, res.text);
    assert.equal(res.data.appointment.reminderError, null);
    await assertCleared(a.id, 'corrected email');
  });

  test('a refused edit (409, 400) does not touch the reminder state', async () => {
    const blocker = await book({ service: 'SEO', date: day(5), time: '12:00' });
    const { a, sentAt } = await withSentReminder();
    assertJsonError(await put(a.id, { time: '12:30' }), 409, 'clashing move');
    await assertKept(a.id, sentAt, 'after a 409');
    assertJsonError(await put(a.id, { email: 'not-an-email' }), 400, 'invalid email');
    await assertKept(a.id, sentAt, 'after a 400');
    assertJsonError(await put(a.id, { time: '14:00', email: 'not-an-email' }), 400, 'valid move with an invalid email');
    await assertKept(a.id, sentAt, 'after a mixed 400');
    assert.ok(blocker.id);
  });

  test('editing one appointment never changes the reminder state of another', async () => {
    const { a, sentAt } = await withSentReminder();
    const other = await book({ service: 'SEO', date: day(6), time: '09:00' });
    assert.equal((await put(other.id, { time: '15:00', email: 'other@example.test' })).status, 200);
    await assertKept(a.id, sentAt, 'the untouched appointment');
  });
});

// ---------------------------------------------------------------------------
// DELETE /api/appointments/:id
// ---------------------------------------------------------------------------
const deleting = ({ stack, logsCol, loggedIn, book, resetData, rawAppointment, rawAll, logCount }) => describe('DELETE /api/appointments/:id', () => {
  let admin;
  before(async () => { admin = await loggedIn(); });
  beforeEach(resetData);

  const del = (id) => admin.del(`/api/appointments/${id}`);

  test('deletes exactly that appointment', async () => {
    const a = await book({ name: 'Goes Away', service: 'SEO', date: day(5), time: '10:00' });
    const b = await book({ name: 'Stays', service: 'SEO', date: day(5), time: '12:00' });
    const stays = await rawAppointment(b.id);

    const res = await del(a.id);
    assert.equal(res.status, 200, res.text);
    assert.deepEqual(res.data, { success: true });

    assert.equal(await rawAppointment(a.id), null, 'gone from the database');
    assert.deepEqual((await listAppointments(admin)).map((r) => r.id), [b.id], 'gone from the admin list');
    assert.deepEqual(await rawAppointment(b.id), stays, 'the other appointment is untouched');
    const slots = await client(stack.baseUrl).get('/api/public-appointments');
    assert.deepEqual(slots.data, [{ service: 'SEO', date: day(5), time: '12:00' }], 'gone from the public calendar');
  });

  test('deleting twice: the second time is a 404', async () => {
    const a = await book();
    assert.equal((await del(a.id)).status, 200);
    assertJsonError(await del(a.id), 404, 'second delete');
    assertJsonError(await del(a.id), 404, 'third delete');
    assert.equal(await logsCol().countDocuments({ action: 'delete' }), 1, 'only the real delete is in the history');
  });

  test('an unknown id -> 404 and nothing is deleted', async () => {
    const a = await book();
    for (const id of [randomId(), '000000000000000000000000', 'ffffffffffffffffffffffff']) {
      assertJsonError(await del(id), 404, `DELETE ${id}`);
    }
    assert.ok(await rawAppointment(a.id));
    assert.equal(await logCount(), 1);
  });

  test('ids that are not appointment ids -> 400 and nothing is deleted', async () => {
    const a = await book();
    const b = await book({ time: '13:00' });
    for (const id of [
      'abc', '123', '0', 'undefined', 'null', 'all', '*', 'a'.repeat(23), 'a'.repeat(25), 'a'.repeat(12), 'g'.repeat(24),
      '507f1f77bcf86cd79943901g', '{"$ne":null}', '{"$gt":""}', ' ', `${a.id} `, `${a.id},${b.id}`, `${a.id}.json`, '../appointments',
    ]) {
      assertJsonError(await del(encodeURIComponent(id)), 400, `DELETE with id ${JSON.stringify(id)}`);
    }
    assertJsonError(await del('%E0%A4%A'), 400, 'DELETE with a broken percent-escape');
    assert.equal((await rawAll()).length, 2, 'both appointments are still there');
    assert.equal(await logCount(), 2);
  });

  test('DELETE on the collection itself deletes nothing', async () => {
    await book();
    await book({ time: '13:00' });
    for (const urlPath of ['/api/appointments', '/api/appointments/', '/api/appointments?id=all']) {
      const res = await admin.del(urlPath);
      assert.ok(res.status >= 400 && res.status < 500, `${urlPath} -> ${res.status}`);
      assert.equal(typeof res.data?.error, 'string');
    }
    assert.equal((await rawAll()).length, 2);
  });

  test('a body sent with DELETE is ignored', async () => {
    const a = await book();
    const b = await book({ time: '13:00' });
    const res = await admin.request('DELETE', `/api/appointments/${a.id}`, { json: { id: b.id, ids: [a.id, b.id], all: true } });
    assert.equal(res.status, 200, res.text);
    assert.equal(await rawAppointment(a.id), null);
    assert.ok(await rawAppointment(b.id), 'the id in the body was not deleted');
  });

  test('a deleted appointment cannot be edited, and its slot can be booked again', async () => {
    const a = await book({ service: 'Development', date: day(5), time: '10:00' });
    assert.equal((await del(a.id)).status, 200);
    assertJsonError(await admin.put(`/api/appointments/${a.id}`, { name: 'Ghost' }), 404, 'PUT after delete');
    assert.equal((await rawAll()).length, 0, 'the edit did not bring it back');
    const again = await book({ service: 'Development', date: day(5), time: '10:00' });
    assert.notEqual(again.id, a.id);
  });

  test('a deleted appointment no longer blocks a move into its slot', async () => {
    const blocker = await book({ service: 'SEO', date: day(5), time: '10:00' });
    const mover = await book({ service: 'SEO', date: day(5), time: '15:00' });
    assertJsonError(await admin.put(`/api/appointments/${mover.id}`, { time: '10:30' }), 409, 'before the delete');
    assert.equal((await del(blocker.id)).status, 200);
    const res = await admin.put(`/api/appointments/${mover.id}`, { time: '10:30' });
    assert.equal(res.status, 200, res.text);
  });

  test('a past appointment can be deleted', async () => {
    const a = await book({ service: 'SEO' });
    assert.equal((await admin.put(`/api/appointments/${a.id}`, { date: day(-20) })).status, 200);
    assert.equal((await del(a.id)).status, 200);
    assert.equal((await rawAll()).length, 0);
  });

  test('deleting sends no email', async () => {
    const a = await book({ email: 'silent@example.test' });
    await stack.mail.waitFor((m) => m.to.includes('silent@example.test'));
    stack.mail.clear();
    assert.equal((await del(a.id)).status, 200);
    await sleep(300);
    assert.deepEqual(stack.mail.messages.map((m) => m.subject), []);
  });
});

// ---------------------------------------------------------------------------
// GET /api/logs
// ---------------------------------------------------------------------------
const history = ({ stack, loggedIn, book, resetData, logCount }) => describe('GET /api/logs', () => {
  let admin;
  before(async () => { admin = await loggedIn(); });
  beforeEach(resetData);

  async function logs() {
    const res = await admin.get('/api/logs');
    assert.equal(res.status, 200, res.text);
    assert.ok(Array.isArray(res.data));
    return res;
  }

  test('an empty history is an empty array', async () => {
    const res = await logs();
    assert.match(res.headers.get('content-type') || '', /application\/json/);
    assert.deepEqual(res.data, []);
  });

  test('one entry per successful create, edit and delete, newest first, none for failed attempts', async () => {
    const t0 = Date.now();
    const visitor = client(stack.baseUrl);
    const a = await book({ name: 'Log Alpha', service: 'SEO', date: day(5), time: '09:00' });
    const b = await book({ name: 'Log Beta', service: 'SEO', date: day(5), time: '11:00' });

    // Failed attempts of every kind: none of them may show up.
    const failures = [
      [await visitor.post('/api/appointments', { name: '', email: 'x@example.test', service: 'SEO', date: day(5), time: '15:00' }), 400],
      [await visitor.post('/api/appointments', { name: 'Clash', email: 'x@example.test', service: 'SEO', date: day(5), time: '09:30' }), 409],
      [await visitor.post('/api/appointments', { name: 'Past', email: 'x@example.test', service: 'SEO', date: day(-1), time: '09:00' }), 400],
      [await visitor.put(`/api/appointments/${a.id}`, { name: 'Anonymous Edit' }), 401],
      [await visitor.del(`/api/appointments/${a.id}`), 401],
      [await admin.put(`/api/appointments/${a.id}`, { email: 'nope' }), 400],
      [await admin.put(`/api/appointments/${a.id}`, {}), 400],
      [await admin.put('/api/appointments/not-an-id', { name: 'X' }), 400],
      [await admin.put(`/api/appointments/${randomId()}`, { name: 'X' }), 404],
      [await admin.put(`/api/appointments/${a.id}`, { time: '11:30' }), 409],
      [await admin.del('/api/appointments/not-an-id'), 400],
      [await admin.del(`/api/appointments/${randomId()}`), 404],
    ];
    for (const [res, expected] of failures) assert.equal(res.status, expected, res.text);

    const edited = await admin.put(`/api/appointments/${a.id}`, { name: 'Log Alpha Renamed' });
    assert.equal(edited.status, 200);
    const deleted = await admin.del(`/api/appointments/${b.id}`);
    assert.equal(deleted.status, 200);
    assert.equal((await admin.del(`/api/appointments/${b.id}`)).status, 404);
    assert.equal((await admin.put(`/api/appointments/${b.id}`, { name: 'Gone' })).status, 404);

    const res = await logs();
    assert.deepEqual(
      res.data.map((l) => [l.action, l.appointmentId]),
      [['delete', b.id], ['edit', a.id], ['create', b.id], ['create', a.id]],
      'exactly the four successful actions, newest first',
    );
    for (const entry of res.data) {
      assert.deepEqual(Object.keys(entry).sort(), LOG_KEYS);
      assert.match(entry.id, HEX24);
      assert.match(entry.appointmentId, HEX24);
      assert.equal(typeof entry.details, 'string');
      assert.ok(entry.details.trim().length > 0, 'details is not empty');
      assert.equal(typeof entry.timestamp, 'string');
      const at = Date.parse(entry.timestamp);
      assert.ok(!Number.isNaN(at), `timestamp parses as a date (${entry.timestamp})`);
      assert.ok(at >= t0 - 5000 && at <= Date.now() + 5000, 'timestamp is when it happened');
    }
    assert.equal(new Set(res.data.map((l) => l.id)).size, 4, 'log ids are unique');
    const times = res.data.map((l) => Date.parse(l.timestamp));
    assert.deepEqual(times, [...times].sort((x, y) => y - x), 'timestamps never increase down the list');
    assert.ok(!res.text.includes('"_id"') && !res.text.includes('"__v"'), 'no internal field in the answer');
  });

  test('every successful edit adds one entry, also when nothing really changed', async () => {
    const a = await book({ service: 'Development', date: day(5), time: '10:00' });
    const bodies = [{ name: 'One' }, { time: '11:00' }, { time: '11:00' }, { email: 'two@example.test', date: day(6) }, { service: 'SEO' }];
    for (const body of bodies) assert.equal((await admin.put(`/api/appointments/${a.id}`, body)).status, 200);
    const res = await logs();
    assert.deepEqual(res.data.map((l) => l.action), ['edit', 'edit', 'edit', 'edit', 'edit', 'create']);
    assert.ok(res.data.every((l) => l.appointmentId === a.id));
  });

  test('the history of a deleted appointment stays', async () => {
    const a = await book();
    await admin.put(`/api/appointments/${a.id}`, { name: 'Before Delete' });
    await admin.del(`/api/appointments/${a.id}`);
    assert.deepEqual((await listAppointments(admin)), []);
    const res = await logs();
    assert.deepEqual(res.data.map((l) => [l.action, l.appointmentId]), [['delete', a.id], ['edit', a.id], ['create', a.id]]);
  });

  test('entries of different appointments interleave in the order things happened', async () => {
    const a = await book({ time: '09:00' });
    const b = await book({ time: '11:00' });
    await admin.put(`/api/appointments/${b.id}`, { name: 'B1' });
    await admin.put(`/api/appointments/${a.id}`, { name: 'A1' });
    const c = await book({ time: '13:00' });
    await admin.del(`/api/appointments/${a.id}`);
    await admin.put(`/api/appointments/${c.id}`, { name: 'C1' });
    const res = await logs();
    assert.deepEqual(res.data.map((l) => [l.action, l.appointmentId]), [
      ['edit', c.id], ['delete', a.id], ['create', c.id], ['edit', a.id], ['edit', b.id], ['create', b.id], ['create', a.id],
    ]);
  });

  test('the history cannot be written or cleared through the API', async () => {
    await book();
    for (const [method, urlPath] of [['POST', '/api/logs'], ['DELETE', '/api/logs'], ['PUT', '/api/logs'], ['DELETE', `/api/logs/${randomId()}`]]) {
      const res = await admin.request(method, urlPath, { json: { action: 'create', details: 'forged' } });
      assertJsonError(res, 404, `${method} ${urlPath}`);
    }
    assert.equal(await logCount(), 1);
  });
});

// ---------------------------------------------------------------------------
// Legacy rows that predate validation
// ---------------------------------------------------------------------------
const legacyRows = ({ stack, appointmentsCol, loggedIn, book, resetData, rawAppointment, rawAll, logCount }) => describe('legacy rows inserted directly into the database', () => {
  let admin;
  let ids;
  let D;
  const VALID = () => ({ name: 'Repaired Row', email: 'repaired@example.test', service: 'Development', date: day(20), time: '10:00' });

  before(async () => { admin = await loggedIn(); });
  beforeEach(async () => {
    await resetData();
    D = day(5);
    const rows = {
      noEmail: { name: 'Legacy NoEmail', service: 'Web Design', date: D, time: '10:00' },
      noName: { email: 'noname@example.test', service: 'Development', date: D, time: '12:00' },
      noService: { name: 'Legacy NoService', email: 'noservice@example.test', date: D, time: '13:00' },
      noDate: { name: 'Legacy NoDate', email: 'nodate@example.test', service: 'SEO', time: '14:00' },
      noTime: { name: 'Legacy NoTime', email: 'notime@example.test', service: 'SEO', date: D },
      empty: {},
      hacking: { name: 'Legacy Hacker', email: 'hacker@example.test', service: 'Hacking', date: D, time: '11:00' },
      nine: { name: 'Legacy Nine', email: 'nine@example.test', service: 'SEO', date: D, time: '9:00' },
      tomorrow: { name: 'Legacy Tomorrow', email: 'tomorrow@example.test', service: 'Development', date: 'tomorrow', time: '10:00' },
      wrongTypes: { name: 123, email: null, service: ['Web Design'], date: 20270105, time: 900 },
    };
    ids = {};
    for (const [key, row] of Object.entries(rows)) {
      ids[key] = String((await appointmentsCol().insertOne({ ...row })).insertedId);
    }
  });

  const INCOMPLETE = ['noEmail', 'noName', 'noService', 'noDate', 'noTime', 'empty'];

  test('the list still loads and shows every row with a string id', async () => {
    const normal = await book({ name: 'Normal Row', service: 'Web Design', date: D, time: '16:00' });
    const res = await admin.get('/api/appointments');
    assert.equal(res.status, 200, res.text);
    assert.equal(res.data.length, Object.keys(ids).length + 1);
    assert.deepEqual(res.data.map((r) => r.id).sort(), [...Object.values(ids), normal.id].sort());
    for (const row of res.data) {
      assert.equal(typeof row.id, 'string');
      assert.equal('_id' in row, false);
      assert.equal('__v' in row, false);
    }
    assert.ok(!res.text.includes('"_id"') && !res.text.includes('"__v"'));
    assert.deepEqual(Object.keys(res.data.find((r) => r.id === normal.id)).sort(), APPOINTMENT_KEYS, 'a normal row is still complete');

    // The usable rows keep their order by start: 9:00 comes before 10:00, not after it.
    const position = (key) => res.data.findIndex((r) => r.id === ids[key]);
    const order = ['nine', 'noEmail', 'hacking', 'noName', 'noService'];
    assert.deepEqual([...order].sort((x, y) => position(x) - position(y)), order, 'legacy rows with a usable date and time are sorted by start');
    assert.ok(position('noService') < res.data.findIndex((r) => r.id === normal.id), 'and so is the normal row after them');

    const byKey = (key) => res.data.find((r) => r.id === ids[key]);
    assert.equal(byKey('hacking').service, 'Hacking', 'the admin sees the stored service');
    assert.equal(byKey('tomorrow').date, 'tomorrow', 'and the stored date');
    assert.equal(byKey('noEmail').name, 'Legacy NoEmail');
  });

  test('the history and the public calendar still load', async () => {
    assert.equal((await admin.get('/api/logs')).status, 200);
    const slots = await client(stack.baseUrl).get('/api/public-appointments');
    assert.equal(slots.status, 200, slots.text);
    assert.ok(Array.isArray(slots.data));
    for (const slot of slots.data) assert.deepEqual(Object.keys(slot).sort(), ['date', 'service', 'time']);
  });

  test('every legacy row can be deleted', async () => {
    for (const [key, id] of Object.entries(ids)) {
      const res = await admin.del(`/api/appointments/${id}`);
      assert.equal(res.status, 200, `delete ${key}: ${res.text}`);
      assert.deepEqual(res.data, { success: true });
      assert.equal(await rawAppointment(id), null, `${key} is gone`);
    }
    assert.deepEqual(await listAppointments(admin), []);
    const logs = await admin.get('/api/logs');
    assert.equal(logs.status, 200, logs.text);
    assert.equal(logs.data.length, Object.keys(ids).length, 'one history entry per delete');
    for (const entry of logs.data) {
      assert.equal(entry.action, 'delete');
      assert.equal(typeof entry.details, 'string');
    }
    assert.deepEqual(logs.data.map((l) => l.appointmentId).sort(), Object.values(ids).sort());
  });

  test('a partial PUT on a row with missing required fields -> 400, not 500, and the row is unchanged', async () => {
    for (const key of INCOMPLETE) {
      const id = ids[key];
      const docBefore = await rawAppointment(id);
      // Supply a field that is NOT the missing one, so the row stays incomplete.
      const bodies = key === 'noName'
        ? [{ email: 'still@example.test' }, { time: '15:00' }]
        : key === 'noTime'
          ? [{ name: 'Still Incomplete' }, { date: day(9) }]
          : [{ name: 'Still Incomplete' }, { time: '15:00' }];
      if (key === 'noEmail') bodies.push({ service: 'SEO' }, { date: day(9), time: '08:00' });
      for (const body of bodies) {
        const res = await admin.put(`/api/appointments/${id}`, body);
        assertJsonError(res, 400, `partial PUT ${JSON.stringify(body)} on ${key}`);
        assert.deepEqual(res.data, { error: 'This appointment has missing details. Open it and fill in every field.' });
        assert.deepEqual(await rawAppointment(id), docBefore, `${key} is unchanged`);
      }
    }
    assert.equal(await logCount(), 0, 'refused edits leave no history entry');
  });

  test('partial PUTs on odd rows never cause a server error', async () => {
    for (const key of ['hacking', 'nine', 'tomorrow', 'wrongTypes']) {
      for (const body of [{ name: 'Odd Row Renamed' }, { time: '15:00' }, { date: day(11) }, { email: 'odd@example.test' }, { service: 'SEO' }]) {
        const res = await admin.put(`/api/appointments/${ids[key]}`, body);
        assert.ok([200, 400, 409].includes(res.status), `PUT ${JSON.stringify(body)} on ${key} -> ${res.status} ${res.text}`);
        if (res.status !== 200) assertJsonError(res, res.status, `PUT ${JSON.stringify(body)} on ${key}`);
      }
    }
    assert.equal((await admin.get('/api/appointments')).status, 200, 'and the list still loads afterwards');
  });

  test('a row with an unusable date or time still accepts a new name or email, and keeps the rest as it is', async () => {
    for (const odd of [{ date: 'tomorrow', time: '10:00' }, { date: '2027-02-30', time: '10:00' }, { date: '26/12/2026', time: '10:00' }, { date: D, time: '25:61' }, { date: D, time: 'noon' }]) {
      const row = { name: 'Odd Row', email: 'odd@example.test', service: 'SEO', ...odd };
      const { insertedId } = await appointmentsCol().insertOne({ ...row });
      for (const body of [{ name: 'Odd Row Renamed' }, { email: 'odd.new@example.test' }]) {
        const label = `${JSON.stringify(body)} on ${odd.date} ${odd.time}`;
        const res = await admin.put(`/api/appointments/${insertedId}`, body);
        assert.equal(res.status, 200, `${label}: ${res.text}`);
        Object.assign(row, body);
        assert.deepEqual(core(res.data.appointment), row, label);
        assert.deepEqual(core(await rawAppointment(insertedId)), row, `${label}: is stored`);
      }
    }
  });

  test('a row whose only oddity is the time "9:00" can be renamed like any other', async () => {
    const res = await admin.put(`/api/appointments/${ids.nine}`, { name: 'Nine Renamed' });
    assert.equal(res.status, 200, res.text);
    assert.equal(res.data.appointment.name, 'Nine Renamed');
    assert.equal(res.data.appointment.email, 'nine@example.test');
    assert.equal(res.data.appointment.service, 'SEO');
    assert.equal(res.data.appointment.date, D);
  });

  test('a full valid PUT repairs every kind of legacy row', async () => {
    let hour = 8;
    for (const [key, id] of Object.entries(ids)) {
      hour += 1;
      const body = { ...VALID(), name: `Repaired ${key}`, time: `${String(hour).padStart(2, '0')}:00` };
      const res = await admin.put(`/api/appointments/${id}`, body);
      assert.equal(res.status, 200, `repair ${key}: ${res.text}`);
      assert.equal(res.data.success, true);
      assert.equal(res.data.appointment.id, id);
      assert.deepEqual(core(res.data.appointment), body, `repair ${key}`);
      assert.deepEqual(core(await rawAppointment(id)), body, `repair ${key} is stored`);

      // Once repaired it behaves like any other appointment.
      const partial = await admin.put(`/api/appointments/${id}`, { name: `Repaired ${key} again` });
      assert.equal(partial.status, 200, `partial edit after repairing ${key}: ${partial.text}`);
      assert.equal(partial.data.appointment.time, body.time);
    }
    const rows = await listAppointments(admin);
    assert.equal(rows.length, Object.keys(ids).length);
    const starts = rows.map((r) => `${r.date} ${r.time}`);
    assert.deepEqual(starts, [...starts].sort());
    const slots = await client(stack.baseUrl).get('/api/public-appointments');
    assert.equal(slots.data.length, Object.keys(ids).length, 'all repaired rows are on the public calendar');
    assert.ok(slots.data.every((s) => s.service === 'Development'));
  });

  test('a PUT that supplies exactly the missing fields does not cause a server error', async () => {
    const res = await admin.put(`/api/appointments/${ids.noEmail}`, { email: 'found@example.test' });
    assert.ok([200, 400].includes(res.status), `got ${res.status} ${res.text}`);
    if (res.status === 200) assert.equal((await rawAppointment(ids.noEmail)).email, 'found@example.test');
  });

  test('a legacy "9:00" row still holds its slot against a move', async () => {
    const mover = await book({ name: 'Mover', service: 'SEO', date: D, time: '17:00' });
    const docBefore = await rawAppointment(mover.id);
    for (const time of ['09:00', '09:30', '9:59', '08:01']) {
      const res = await admin.put(`/api/appointments/${mover.id}`, { time });
      assertJsonError(res, 409, `move to ${time} next to the legacy 9:00 row`);
      assert.deepEqual(await rawAppointment(mover.id), docBefore);
    }
    const ok = await admin.put(`/api/appointments/${mover.id}`, { time: '10:00' });
    assert.equal(ok.status, 200, ok.text);
  });

  test('legacy rows do not get in the way of normal work', async () => {
    const a = await book({ name: 'Normal', service: 'Web Design', date: day(8), time: '10:00' });
    assert.equal((await admin.put(`/api/appointments/${a.id}`, { time: '11:00' })).status, 200);
    assert.equal((await admin.del(`/api/appointments/${a.id}`)).status, 200);
    assert.equal((await rawAll()).length, Object.keys(ids).length, 'the legacy rows are all still there');
  });
});

// ---------------------------------------------------------------------------
// Concurrency
// ---------------------------------------------------------------------------
const concurrentEdits = ({ stack, logsCol, loggedIn, book, resetData, rawAppointment, rawAll }) => describe('admin edits under concurrency', () => {
  let admin;
  before(async () => { admin = await loggedIn(); });
  beforeEach(resetData);

  test('many appointments moved into one slot at once: exactly one move wins', async () => {
    const D = day(6);
    const target = { date: addDays(D, 1), time: '12:00' };
    const movers = [];
    for (let i = 0; i < 8; i += 1) {
      movers.push(await book({ service: 'Web Design', date: D, time: `${String(8 + i).padStart(2, '0')}:00` }));
    }
    const results = await Promise.all(movers.map((m) => admin.put(`/api/appointments/${m.id}`, target)));
    const statuses = results.map((r) => r.status).sort();
    assert.deepEqual(statuses, [200, 409, 409, 409, 409, 409, 409, 409], `statuses: ${statuses}`);
    const atTarget = (await rawAll()).filter((d) => d.date === target.date && d.time === target.time);
    assert.equal(atTarget.length, 1, 'exactly one appointment sits in the slot');
    assert.equal((await rawAll()).length, 8, 'nothing was lost');
    assert.equal(await logsCol().countDocuments({ action: 'edit' }), 1, 'one history entry for the one move');
  });

  test('moves into overlapping (not identical) times at once: no two end up less than 60 minutes apart', async () => {
    const D = day(6);
    const next = addDays(D, 1);
    const movers = [];
    for (let i = 0; i < 6; i += 1) {
      movers.push(await book({ service: 'Development', date: D, time: `${String(8 + i * 2).padStart(2, '0')}:00` }));
    }
    const times = ['12:00', '12:20', '12:40', '13:00', '13:20', '13:40'];
    const results = await Promise.all(movers.map((m, i) => admin.put(`/api/appointments/${m.id}`, { date: next, time: times[i] })));
    for (const r of results) assert.ok([200, 409].includes(r.status), `unexpected status ${r.status}: ${r.text}`);
    const landed = (await rawAll()).filter((d) => d.date === next).map((d) => Number(d.time.slice(0, 2)) * 60 + Number(d.time.slice(3))).sort((x, y) => x - y);
    assert.equal(landed.length, results.filter((r) => r.status === 200).length);
    assert.ok(landed.length >= 1);
    for (let i = 1; i < landed.length; i += 1) {
      assert.ok(landed[i] - landed[i - 1] >= 60, `two appointments ${landed[i] - landed[i - 1]} minutes apart`);
    }
  });

  test('an admin move and a public booking racing for one slot: exactly one wins', async () => {
    for (let round = 0; round < 5; round += 1) {
      await resetData();
      const D = day(6 + round);
      const a = await book({ service: 'SEO', date: D, time: '09:00' });
      const [moved, booked] = await Promise.all([
        admin.put(`/api/appointments/${a.id}`, { time: '15:00' }),
        client(stack.baseUrl).post('/api/appointments', { name: 'Racer', email: 'racer@example.test', service: 'SEO', date: D, time: '15:20' }),
      ]);
      const wins = [moved.status === 200, booked.status === 201].filter(Boolean).length;
      assert.equal(wins, 1, `round ${round}: move ${moved.status}, booking ${booked.status}`);
      assert.ok(moved.status === 200 || moved.status === 409);
      assert.ok(booked.status === 201 || booked.status === 409);
      const docs = await rawAll();
      const minutes = docs.filter((d) => d.date === D).map((d) => Number(d.time.slice(0, 2)) * 60 + Number(d.time.slice(3))).sort((x, y) => x - y);
      for (let i = 1; i < minutes.length; i += 1) assert.ok(minutes[i] - minutes[i - 1] >= 60, `round ${round}: overlap in ${minutes}`);
    }
  });

  test('two edits of different fields at once are both kept', async () => {
    const a = await book({ name: 'Both', email: 'both@example.test', service: 'SEO', date: day(5), time: '10:00' });
    const [r1, r2, r3] = await Promise.all([
      admin.put(`/api/appointments/${a.id}`, { name: 'Both Renamed' }),
      admin.put(`/api/appointments/${a.id}`, { email: 'both-new@example.test' }),
      admin.put(`/api/appointments/${a.id}`, { time: '11:15' }),
    ]);
    assert.deepEqual([r1.status, r2.status, r3.status], [200, 200, 200]);
    assert.deepEqual(core(await rawAppointment(a.id)), { name: 'Both Renamed', email: 'both-new@example.test', service: 'SEO', date: day(5), time: '11:15' });
  });

  test('the same appointment deleted five times at once: one 200, four 404, one history entry', async () => {
    const a = await book();
    const keep = await book({ time: '13:00' });
    const results = await Promise.all(Array.from({ length: 5 }, () => admin.del(`/api/appointments/${a.id}`)));
    assert.deepEqual(results.map((r) => r.status).sort(), [200, 404, 404, 404, 404]);
    assert.equal(await rawAppointment(a.id), null);
    assert.ok(await rawAppointment(keep.id));
    assert.equal(await logsCol().countDocuments({ action: 'delete' }), 1);
  });

  test('an edit and a delete of the same appointment at once leave a consistent result', async () => {
    for (let round = 0; round < 5; round += 1) {
      await resetData();
      const a = await book();
      const [edited, deleted] = await Promise.all([
        admin.put(`/api/appointments/${a.id}`, { name: 'Edited While Deleting' }),
        admin.del(`/api/appointments/${a.id}`),
      ]);
      assert.equal(deleted.status, 200, `round ${round}: delete ${deleted.status}`);
      assert.ok([200, 404].includes(edited.status), `round ${round}: edit ${edited.status} ${edited.text}`);
      assert.equal(await rawAppointment(a.id), null, `round ${round}: the appointment is gone, not resurrected by the edit`);
      assert.equal((await rawAll()).length, 0);
    }
  });
});

// ---------------------------------------------------------------------------
// Cross-site requests against the admin API
// ---------------------------------------------------------------------------
const crossSite = ({ stack, loggedIn, book, resetData, rawAppointment, logCount }) => describe('cross-site requests with an admin session', () => {
  let admin;
  before(async () => { admin = await loggedIn(); });
  beforeEach(resetData);

  const EVIL = [
    { origin: 'https://evil.example' },
    { origin: 'http://evil.example:3000' },
    { origin: 'null' },
    { origin: 'http://127.0.0.1:1' }, // same host name, another port
    { origin: 'https://evil.example', 'x-forwarded-host': 'www.stellar.test' }, // not the proxy's host either
    { origin: 'https://evil.example', 'sec-fetch-site': 'cross-site' },
    { 'sec-fetch-site': 'cross-site' }, // no Origin at all
    { origin: stack.baseUrl, 'sec-fetch-site': 'cross-site' }, // the Origin looks right, the browser says otherwise
    { origin: 'https://blog.stellar.test', 'sec-fetch-site': 'same-site' },
    { origin: stack.baseUrl, 'sec-fetch-site': 'same-site' },
    { origin: stack.baseUrl, 'sec-fetch-site': 'something-else' },
  ];
  const describeHeaders = (headers) => Object.entries(headers).map(([k, v]) => `${k}: ${v}`).join(', ');

  test('PUT and DELETE from another origin -> 403 and nothing changes', async () => {
    const a = await book();
    const docBefore = await rawAppointment(a.id);
    for (const headers of EVIL) {
      const label = describeHeaders(headers);
      assertJsonError(await admin.put(`/api/appointments/${a.id}`, { name: 'Cross Site' }, { headers }), 403, `PUT, ${label}`);
      assertJsonError(await admin.request('DELETE', `/api/appointments/${a.id}`, { headers }), 403, `DELETE, ${label}`);
    }
    assert.deepEqual(await rawAppointment(a.id), docBefore);
    assert.equal(await logCount(), 1);
  });

  test('logout from another origin -> 403 and the session stays', async () => {
    const victim = await loggedIn();
    for (const headers of EVIL) {
      assertJsonError(await victim.request('POST', '/api/logout', { headers }), 403, `logout, ${describeHeaders(headers)}`);
    }
    assert.equal((await victim.get('/api/appointments')).status, 200, 'still logged in');
  });

  test('login from another origin -> 403 and no cookie', async () => {
    for (const headers of EVIL) {
      const res = await client(stack.baseUrl).request('POST', '/api/login', { json: { password: PW }, headers });
      assertJsonError(res, 403, `login, ${describeHeaders(headers)}`);
      assert.deepEqual(setCookies(res), []);
    }
  });

  const OWN = [
    ['Origin equal to Host', () => ({ origin: stack.baseUrl })],
    ['Origin equal to X-Forwarded-Host', () => ({ origin: 'https://www.stellar.test', 'x-forwarded-host': 'www.stellar.test' })],
    ['Sec-Fetch-Site: same-origin', () => ({ origin: stack.baseUrl, 'sec-fetch-site': 'same-origin' })],
    ['Sec-Fetch-Site: same-origin behind a proxy that rewrites Host', () => ({ origin: 'https://www.stellar.test', 'sec-fetch-site': 'same-origin' })],
    ['Sec-Fetch-Site: none', () => ({ 'sec-fetch-site': 'none' })],
  ];
  for (const [label, makeHeaders] of OWN) {
    test(`the same requests from the site itself work (${label})`, async () => {
      const a = await book();
      const headers = makeHeaders();
      const session = client(stack.baseUrl);
      assert.equal((await session.request('POST', '/api/login', { json: { password: PW }, headers })).status, 200);
      const res = await session.put(`/api/appointments/${a.id}`, { name: 'Same Origin' }, { headers });
      assert.equal(res.status, 200, res.text);
      assert.equal((await session.request('DELETE', `/api/appointments/${a.id}`, { headers })).status, 200);
      assert.equal((await session.request('POST', '/api/logout', { headers })).status, 200);
      assertJsonError(await session.get('/api/appointments'), 401, 'after logging out');
    });
  }

  test('admin answers never allow another origin to read them', async () => {
    await book();
    for (const urlPath of ['/api/appointments', '/api/logs', '/api/session']) {
      const res = await admin.get(urlPath, { headers: { origin: 'https://evil.example' } });
      assert.equal(res.headers.get('access-control-allow-origin'), null, `${urlPath}: no Access-Control-Allow-Origin`);
      assert.equal(res.headers.get('access-control-allow-credentials'), null, `${urlPath}: no Access-Control-Allow-Credentials`);
    }
    const preflight = await client(stack.baseUrl).request('OPTIONS', '/api/appointments', {
      headers: { origin: 'https://evil.example', 'access-control-request-method': 'PUT', 'access-control-request-headers': 'content-type' },
    });
    assert.equal(preflight.headers.get('access-control-allow-origin'), null, 'preflight is not approved');
  });
});

// ---------------------------------------------------------------------------
// The login window really passes. The failures were made when the file started; these tests
// wait for them to age out.
// ---------------------------------------------------------------------------
const loginWindow = () => describe('login rate limit: the window passes (LOGIN_WINDOW_MINUTES=1)', { concurrency: true }, () => {
  test('two failures locked the address, with a Retry-After inside the one minute window', () => {
    assert.deepEqual(armed.lockFailures, [401, 401]);
    assert.equal(armed.lock.status, 429);
    assert.ok(Number.isInteger(armed.lock.retryAfter), `Retry-After is a whole number (got ${armed.lock.retryAfter})`);
    assert.ok(armed.lock.retryAfter >= 1 && armed.lock.retryAfter <= 60, `Retry-After within one minute (got ${armed.lock.retryAfter})`);
    assert.equal(armed.age.status, 401);
  });

  test('once the window has passed the right password works again', { timeout: 150000 }, async () => {
    const waitSeconds = Number.isInteger(armed.lock.retryAfter) ? Math.min(Math.max(armed.lock.retryAfter, 1), 60) : 60;
    const readyAt = armed.lock.at + waitSeconds * 1000 + 100;
    await sleep(Math.max(0, readyAt - Date.now()));
    const c = client(rigs.windowLock.stack.baseUrl);
    const res = await c.login();
    assert.equal(res.status, 200, `still refused after waiting out Retry-After: ${res.status} ${res.text}`);
    assert.equal((await c.get('/api/appointments')).status, 200);
  });

  test('a failure older than the window no longer counts', { timeout: 150000 }, async () => {
    const readyAt = armed.age.at + 60100;
    await sleep(Math.max(0, readyAt - Date.now()));
    const base = rigs.windowAge.stack.baseUrl;
    // The limit is 2. One failure was made over a minute ago; one more now. If the old one
    // still counted, the address would be locked and the right password refused.
    assertJsonError(await client(base).login('wrong-2'), 401, 'a fresh failure');
    const res = await client(base).login();
    assert.equal(res.status, 200, `the old failure still counted: ${res.status} ${res.text}`);
  });
});

// ---------------------------------------------------------------------------
// The nights the clocks change
// ---------------------------------------------------------------------------
const clockChanges = ({ appointmentsCol, loggedIn, book, resetData, rawAppointment, logCount }) => describe('moving appointments on the nights the clocks change', () => {
  const { spring, fall } = findClockChanges();
  let admin;
  before(async () => { admin = await loggedIn(); });
  beforeEach(resetData);
  const put = (id, body) => admin.put(`/api/appointments/${id}`, body);

  // Tries one move and checks that a refusal changed nothing and an accepted move is stored.
  // A 400 stands for a time that the clocks skip: reported on "time", in words a person understands.
  async function move(id, body, expected, label) {
    const docBefore = await rawAppointment(id);
    const logsBefore = await logCount();
    const res = await put(id, body);
    if (expected !== 200) {
      assertJsonError(res, expected, label);
      if (expected === 400) {
        assert.deepEqual(Object.keys(res.data.fields), ['time'], label);
        assert.match(res.data.fields.time, /clocks change/, label);
        assert.equal(res.data.error, res.data.fields.time, `${label}: the same message for the dashboard to show`);
      }
      assert.deepEqual(await rawAppointment(id), docBefore, `${label}: the appointment is unchanged`);
      assert.equal(await logCount(), logsBefore, `${label}: no history entry`);
    } else {
      assert.equal(res.status, 200, `${label}: ${res.text}`);
      assert.deepEqual(core(await rawAppointment(id)), { ...core(docBefore), ...body }, `${label}: is stored`);
    }
  }

  // On the clock 01:30 and 03:00 are 90 minutes apart; when daylight saving starts only 30
  // minutes pass between them, because the clock jumps from 02:00 to 03:00.
  test(`${spring}: a move that overlaps in real time -> 409, although the clock says 60 minutes or more`, async (t) => {
    if (!spring) return t.skip('daylight saving does not start inside the booking window today');
    await book({ name: 'Early Bird', service: 'SEO', date: spring, time: '01:30' });
    const later = await book({ name: 'Mover', service: 'SEO', date: addDays(spring, 3), time: '12:00' });
    for (const [time, expected] of [['03:00', 409], ['03:01', 409], ['03:29', 409], ['03:30', 200], ['03:00', 409], ['00:30', 200], ['00:31', 409]]) {
      await move(later.id, { date: spring, time }, expected, `01:30 is taken, move to ${time}`);
    }
  });

  test(`${spring}: the same the other way round, moving before a taken 03:00`, async (t) => {
    if (!spring) return t.skip('daylight saving does not start inside the booking window today');
    await book({ name: 'Late Bird', service: 'Development', date: spring, time: '03:00' });
    const earlier = await book({ name: 'Mover', service: 'Development', date: addDays(spring, -1), time: '12:00' });
    for (const [time, expected] of [['01:30', 409], ['01:59', 409], ['01:01', 409], ['01:00', 200], ['01:30', 409], ['04:00', 200]]) {
      await move(earlier.id, { date: spring, time }, expected, `03:00 is taken, move to ${time}`);
    }
  });

  test(`${spring}: found as well when only the date, only the time or only the service changes`, async (t) => {
    if (!spring) return t.skip('daylight saving does not start inside the booking window today');
    await book({ name: 'Fixed', service: 'SEO', date: spring, time: '01:30' });
    const byDate = await book({ service: 'SEO', date: addDays(spring, 1), time: '03:00' });
    await move(byDate.id, { date: spring }, 409, 'date only');
    const byTime = await book({ service: 'SEO', date: spring, time: '05:00' });
    await move(byTime.id, { time: '03:15' }, 409, 'time only');
    const byService = await book({ service: 'Web Design', date: spring, time: '03:00' });
    await move(byService.id, { service: 'SEO' }, 409, 'service only');
    await move(byService.id, { service: 'Development' }, 200, 'another service is never in the way');
  });

  test(`${spring}: an appointment does not clash with its own old time, and a rename is not a move`, async (t) => {
    if (!spring) return t.skip('daylight saving does not start inside the booking window today');
    const a = await book({ name: 'Solo', service: 'SEO', date: spring, time: '01:30' });
    await move(a.id, { time: '03:00' }, 200, 'from 01:30 to 03:00');
    await move(a.id, { time: '01:45' }, 200, 'and back');
    await move(a.id, { name: 'Solo Renamed' }, 200, 'rename');
  });

  test(`${spring}: a move into the skipped hour (02:00-02:59) -> 400 on "time", by date, by time and by both`, async (t) => {
    if (!spring) return t.skip('daylight saving does not start inside the booking window today');
    const byDate = await book({ service: 'SEO', date: addDays(spring, 7), time: '02:30' }); // a week later that time exists
    await move(byDate.id, { date: spring }, 400, 'date only');
    const byTime = await book({ service: 'Development', date: spring, time: '05:00' });
    for (const time of ['02:00', '02:30', '02:59', '2:30', '02:30:00']) await move(byTime.id, { time }, 400, `time only, ${time}`);
    const byBoth = await book({ service: 'Web Design', date: addDays(spring, 3), time: '12:00' });
    await move(byBoth.id, { date: spring, time: '02:15' }, 400, 'date and time');
    await move(byBoth.id, { name: 'New Name', email: 'new.address@example.test', date: spring, time: '02:15' }, 400, 'together with other changes');

    // The minutes around that hour, and the same hour on the nights before and after, are fine.
    for (const [date, time] of [[spring, '01:59'], [spring, '03:00'], [addDays(spring, -1), '02:30'], [addDays(spring, 1), '02:30']]) {
      await move(byBoth.id, { date, time }, 200, `${date} ${time}`);
    }
  });

  test(`${spring}: a record that was stored in the skipped hour can be edited as long as date, time and service stay`, async (t) => {
    if (!spring) return t.skip('daylight saving does not start inside the booking window today');
    for (const time of ['02:30', '2:30']) {
      const { insertedId } = await appointmentsCol().insertOne({ name: 'Night Owl', email: 'owl@example.test', service: 'SEO', date: spring, time });
      const id = String(insertedId);
      await move(id, { name: 'Night Owl Renamed' }, 200, `stored at ${time}, a new name`);
      await move(id, { email: 'new.owl@example.test' }, 200, `stored at ${time}, a new email`);
      await move(id, { name: 'Night Owl', date: spring, time: '02:30' }, 200, `stored at ${time}, the same date and time sent along`);
      await move(id, { time: '02:45' }, 400, `stored at ${time}, another time that does not exist`);
      await move(id, { service: 'Development' }, 400, `stored at ${time}, another service`);
      await move(id, { time: '03:30' }, 200, `stored at ${time}, moved to a time that exists`);
      await appointmentsCol().deleteOne({ _id: insertedId });
    }
  });

  test(`${spring}: two moves to 01:30 and 03:00 at the same instant: exactly one wins`, async (t) => {
    if (!spring) return t.skip('daylight saving does not start inside the booking window today');
    const movers = [];
    for (const time of ['09:00', '11:00', '13:00', '15:00']) movers.push(await book({ service: 'Web Design', date: addDays(spring, 2), time }));
    const results = await Promise.all(movers.map((m, i) => put(m.id, { date: spring, time: i % 2 ? '01:30' : '03:00' })));
    assert.deepEqual(results.map((r) => r.status).sort(), [200, 409, 409, 409]);
    assert.equal(await appointmentsCol().countDocuments({ date: spring }), 1);
  });

  test(`${fall}: when daylight saving ends, less than 60 minutes on the clock is still a clash`, async (t) => {
    if (!fall) return t.skip('daylight saving does not end inside the booking window today');
    await book({ service: 'SEO', date: fall, time: '01:30' });
    const mover = await book({ service: 'SEO', date: addDays(fall, 3), time: '12:00' });
    for (const [time, expected] of [['02:29', 409], ['01:30', 409], ['00:31', 409], ['02:30', 200], ['00:30', 200]]) {
      await move(mover.id, { date: fall, time }, expected, `01:30 is taken, move to ${time}`);
    }
  });
});

// ---------------------------------------------------------------------------
// The booking history cannot be written
// ---------------------------------------------------------------------------
const brokenHistory = ({ stack, appointmentsCol, logsCol, loggedIn, book, resetData, rawAppointment, logCount }) => describe('a booking history that cannot be written does not make an edit or a delete look failed', () => {
  let admin;
  // MongoDB itself refuses every new history entry while this rule is in place.
  const refuseHistory = (on) => stack.db.db.command({
    collMod: 'logs', validator: on ? { neverPresent: { $exists: true } } : {}, validationLevel: on ? 'strict' : 'off', validationAction: 'error',
  });
  before(async () => {
    admin = await loggedIn();
    await resetData();
  });
  after(() => refuseHistory(false));

  test('edit and delete are applied, answered with 200 and shown everywhere; only the history entry is missing', async () => {
    const a = await book({ name: 'Keeps Working', email: 'keeps@example.test', service: 'SEO', date: day(5), time: '10:00' });
    const blocker = await book({ service: 'SEO', date: day(5), time: '14:00' });
    await appointmentsCol().updateOne({ _id: oid(a.id) }, { $set: { reminderSentAt: new Date(), reminderAttempts: 1 } });
    assert.equal(await logCount(), 2);

    await refuseHistory(true);
    await assert.rejects(logsCol().insertOne({ action: 'edit', details: 'x', timestamp: new Date().toISOString() }), /validation/i, 'the rig really makes history entries fail');

    // A rename, then a move together with a new address, then a refused move.
    const renamed = await admin.put(`/api/appointments/${a.id}`, { name: 'Still Works' });
    assert.equal(renamed.status, 200, renamed.text);
    assert.equal(renamed.data.success, true);
    assert.equal(renamed.data.appointment.name, 'Still Works');
    const moved = await admin.put(`/api/appointments/${a.id}`, { date: day(6), time: '11:30', email: 'new@example.test' });
    assert.equal(moved.status, 200, moved.text);
    const expected = { name: 'Still Works', email: 'new@example.test', service: 'SEO', date: day(6), time: '11:30' };
    assert.deepEqual(core(moved.data.appointment), expected);
    assert.deepEqual(core(await rawAppointment(a.id)), expected, 'stored');
    assert.equal((await rawAppointment(a.id)).reminderSentAt, null, 'and due for a new reminder');
    assert.deepEqual(core(await getOne(admin, a.id)), expected, 'listed');
    assertJsonError(await admin.put(`/api/appointments/${a.id}`, { date: day(5), time: '14:30' }), 409, 'a clash is still a clash');
    const slots = await client(stack.baseUrl).get('/api/public-appointments');
    assert.deepEqual(slots.data, [{ service: 'SEO', date: day(5), time: '14:00' }, { service: 'SEO', date: day(6), time: '11:30' }], 'on the public calendar');

    const deleted = await admin.del(`/api/appointments/${blocker.id}`);
    assert.equal(deleted.status, 200, deleted.text);
    assert.deepEqual(deleted.data, { success: true });
    assert.equal(await rawAppointment(blocker.id), null, 'gone from the database');
    assertJsonError(await admin.del(`/api/appointments/${blocker.id}`), 404, 'deleting it again');

    const history = await admin.get('/api/logs');
    assert.equal(history.status, 200, 'the history page still loads');
    assert.deepEqual(history.data.map((l) => l.action), ['create', 'create'], 'the entries that could not be written are what is missing');

    // The schedule is not left locked: a burst of edits is answered at once.
    const burst = await within(Promise.all(Array.from({ length: 6 }, (_, i) => admin.put(`/api/appointments/${a.id}`, { name: `Burst ${i}` }))), 5000);
    assert.ok(!burst.timedOut, 'six edits were still waiting after 5 seconds');
    assert.deepEqual(burst.value.map((r) => r.status), Array(6).fill(200));

    await refuseHistory(false);
    assert.equal((await admin.put(`/api/appointments/${a.id}`, { name: 'Recorded Again' })).status, 200);
    assert.equal((await admin.del(`/api/appointments/${a.id}`)).status, 200);
    assert.deepEqual((await admin.get('/api/logs')).data.map((l) => l.action), ['delete', 'edit', 'create', 'create'], 'the history works again');
  });
});

// ---------------------------------------------------------------------------
// The database is down
// ---------------------------------------------------------------------------
// These tests build on each other: running, stopped, running again. LOGIN_MAX_ATTEMPTS is 2.
const databaseDown = ({ stack, loggedIn, book, rawAppointment, stopMongo, startMongoAgain }) => describe('the admin area while MongoDB is stopped', () => {
  const QUICK_MS = 3000; // "quickly": answered at once, with room for a busy computer
  let admin;
  let token;
  let a;
  let docBefore;

  test('before the outage: a session, an appointment, a history entry', async () => {
    a = await book({ name: 'Survivor', email: 'survivor@example.test', service: 'SEO', date: day(9), time: '10:00' });
    admin = await loggedIn();
    token = admin.jar.get(COOKIE);
    docBefore = await rawAppointment(a.id);
    assert.equal((await admin.get('/api/logs')).data.length, 1);
    await stopMongo();
  });

  test('every admin route answers 503 { error } quickly - not 401, which would send the admin back to the login page', async () => {
    const requests = [
      ...adminRequests(a.id).map(([method, urlPath, json]) => [`${method} ${urlPath}`, () => admin.request(method, urlPath, { json })]),
      ['GET /api/session', () => admin.get('/api/session')],
      ['the right password', () => client(stack.baseUrl).login()],
      ['a wrong password', () => client(stack.baseUrl).login('wrong-1')],
      ['another wrong password', () => client(stack.baseUrl).login('wrong-2')],
      ['a third wrong password', () => client(stack.baseUrl).login('wrong-3')],
      ['logging out', () => client(stack.baseUrl).request('POST', '/api/logout', { headers: cookieHeader(token) })],
      ['without a session', () => client(stack.baseUrl).get('/api/appointments')],
    ];
    for (const round of ['right after the stop', 'a second later']) {
      for (const [label, send] of requests) {
        const { value: res, ms, timedOut } = await within(send(), 15000);
        assert.ok(!timedOut, `${label} (${round}) was still hanging after 15 seconds`);
        assertJsonError(res, 503, `${label} (${round})`);
        assert.deepEqual(setCookies(res), [], `${label}: no session is handed out or ended`);
        assert.ok(ms < QUICK_MS, `${label} (${round}) took ${ms} ms`);
      }
      await sleep(1000);
    }
  });

  test('the dashboard page is not served, with or without the session cookie; the login page still is', async () => {
    for (const urlPath of ['/admin.html', '/admin']) {
      for (const headers of [{}, cookieHeader(token)]) {
        const { value: res, timedOut } = await within(client(stack.baseUrl).get(urlPath, { headers }), 15000);
        assert.ok(!timedOut, `${urlPath} was still hanging after 15 seconds`);
        assert.ok(!isDashboard(res.text), `${urlPath}: nobody can be recognised, so nobody gets the page`);
        assert.equal(res.status, 503, urlPath);
      }
    }
    assert.equal((await client(stack.baseUrl).get('/login.html', { headers: cookieHeader(token) })).status, 200);
    assert.equal(stack.app.exited(), null, 'the server process is still running');
  });

  test('when MongoDB is back the same session works again and nothing was changed, lost or counted against anyone', async () => {
    await startMongoAgain();
    const deadline = Date.now() + 40000;
    while ((await client(stack.baseUrl).get('/api/health')).status !== 200) {
      assert.ok(Date.now() < deadline, 'the app had not found the database again after 40 seconds');
      await sleep(100);
    }
    assert.equal(stack.app.exited(), null, 'it is still the same process');
    assert.deepEqual((await admin.get('/api/session')).data, { authenticated: true }, 'the session from before the outage');
    assert.deepEqual(await rawAppointment(a.id), docBefore, 'the refused edits and deletes did nothing');
    assert.deepEqual((await admin.get('/api/logs')).data.map((l) => l.action), ['create'], 'and are not in the history');

    // Six wrong passwords were tried during the outage. Had they counted, this would be a 429.
    assertJsonError(await client(stack.baseUrl).login('wrong-again'), 401, 'one wrong password after the outage');
    assert.equal((await client(stack.baseUrl).login()).status, 200, 'the right password works');

    const edited = await admin.put(`/api/appointments/${a.id}`, { time: '11:00' });
    assert.equal(edited.status, 200, edited.text);
    assert.equal((await admin.del(`/api/appointments/${a.id}`)).status, 200);
    assert.deepEqual((await admin.get('/api/logs')).data.map((l) => l.action), ['delete', 'edit', 'create']);
  });
});

// ---------------------------------------------------------------------------
// Starting everything, and which suite runs where
// ---------------------------------------------------------------------------
let rigs;
try {
  const html = await readFile(path.join(ROOT, 'views', 'admin.html'), 'utf8');
  dashboard.title = /<title>[^<]*<\/title>/.exec(html)[0];
  dashboard.chunk = html.slice(Math.floor(html.length / 2), Math.floor(html.length / 2) + 200);

  mongo = await startMongo();
  cleanups.push({ kind: 'mongo', stop: () => mongo.stop() });

  const start = async (list) => {
    const results = await Promise.allSettled(Object.entries(list).map(async ([key, begin]) => [key, await begin()]));
    const failed = results.find((r) => r.status === 'rejected');
    if (failed) throw failed.reason;
    rigs = { ...rigs, ...Object.fromEntries(results.map((r) => r.value)) };
  };

  // The shortest login window the app accepts is one minute. To see one really pass, the
  // failures are made first of all and checked a minute later, while everything else runs.
  const ONE_MINUTE = { env: { LOGIN_MAX_ATTEMPTS: '2', LOGIN_WINDOW_MINUTES: '1' } };
  await start({ windowLock: () => startRig('window_lock', ONE_MINUTE), windowAge: () => startRig('window_age', ONE_MINUTE) });
  const lock = client(rigs.windowLock.stack.baseUrl);
  armed.lockFailures = [(await lock.login('wrong-1')).status, (await lock.login('wrong-2')).status];
  const locked = await lock.login();
  armed.lock = { status: locked.status, retryAfter: Number(locked.headers.get('retry-after')), at: Date.now() };
  armed.age = { status: (await client(rigs.windowAge.stack.baseUrl).login('wrong-1')).status, at: Date.now() };

  await start({
    access: () => startRig('access'),
    edits: () => startRig('edits'),
    upkeep: () => startRig('upkeep'),
    trouble: () => startRig('trouble'),
    lifecycle: () => startRig('lifecycle', { env: { SESSION_HOURS: '2' } }), // for the tests that restart the server
    limit5: () => startRig('limit5', { env: { LOGIN_MAX_ATTEMPTS: '5' } }),
    limit3: () => startRig('limit3', { env: { LOGIN_MAX_ATTEMPTS: '3' } }),
    limitBurst: () => startRig('limit_burst', { env: { LOGIN_MAX_ATTEMPTS: '5' } }),
    noPassword: () => startRig('no_password', { env: { ADMIN_PASSWORD: '' } }),
    outage: () => startOutageRig(),
  });
} catch (err) {
  await stopEverything();
  throw err;
}

describe('admin', { concurrency: true }, () => {
  // Suites on one rig, one after the other.
  const group = (name, rig, ...suites) => describe(name, { concurrency: 1 }, () => { for (const suite of suites) suite(rig); });

  group('getting in and out', rigs.access, login, sessionCookie, sessionStatus, closedRoutes, logout, sessionExpiry, pages, crossSite);
  group('listing and editing', rigs.edits, listing, editing);
  group('reminders, deleting, history and old rows', rigs.upkeep, reminderState, deleting, history, legacyRows, concurrentEdits);
  group('clock changes and a broken history', rigs.trouble, clockChanges, brokenHistory);
  group('restarts and password changes', rigs.lifecycle, restarts);
  group('five attempts', rigs.limit5, fiveAttempts);
  group('three attempts', rigs.limit3, threeAttempts);
  group('many attempts at once', rigs.limitBurst, attemptsAtOnce);
  group('no password', rigs.noPassword, noPassword);
  group('a database outage', rigs.outage, databaseDown);
  loginWindow(); // on rigs.windowLock and rigs.windowAge
});
