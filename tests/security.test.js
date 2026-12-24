// Security tests: the running app is attacked the way a hostile visitor would attack it.
//
// Three copies of the real server share one throwaway database:
//   A  ("stack")       the main instance, started by the rig with its own mail sink
//   B  ("second")      a different ADMIN_PASSWORD, a low login limit, and a mail sink that also
//                      records the SMTP envelope (who the mail was really delivered to)
//   C  ("noPassword")  no ADMIN_PASSWORD at all
// For the prototype-pollution checks only, the app is also loaded inside this process (through the
// rig's applyTestEnv) so that Object.prototype can be inspected directly.
// The database outages and the limits behind a proxy (last two sections) have servers and
// databases of their own and run alongside everything else.
import { test, describe, before, after } from 'node:test';
import assert from 'node:assert/strict';
import http from 'node:http';
import net from 'node:net';
import zlib from 'node:zlib';
import crypto from 'node:crypto';
import fs from 'node:fs';
import path from 'node:path';
import { once } from 'node:events';
import { SMTPServer } from 'smtp-server';
import PostalMime from 'postal-mime';
import mongoose from 'mongoose';
import {
  ROOT, startStack, startApp, startMailSink, client, dateInDays, freePort, sleep, applyTestEnv,
  TEST_ADMIN_PASSWORD, TEST_SENDER, TEST_OWNER_INBOX,
} from './helpers/harness.js';

// ---------------------------------------------------------------------------
// Shared state
// ---------------------------------------------------------------------------
const SECOND_PASSWORD = 'second-instance-admin-password';
const SMTP_PASSWORD = 'test-smtp-password'; // the value the rig gives the app as EMAIL_PASS
const EVIL_ORIGIN = 'https://evil.example';
const UNKNOWN_ID = 'ffffffffffffffffffffffff';
const SERVICES = ['Web Design', 'Development', 'SEO'];
const PUBLIC_DIR = path.join(ROOT, 'public');
const ADMIN_HTML = fs.readFileSync(path.join(ROOT, 'views', 'admin.html'), 'utf8');
const ADMIN_TITLE = (/<title>[^<]*<\/title>/i.exec(ADMIN_HTML) || [''])[0];

let stack; // instance A
let second; // instance B
let sink; // envelope-recording mail sink used by B
let noPassword; // instance C
let admin; // a logged-in admin browser on A
let adminToken;
let seed; // an appointment that must survive every attack unchanged

const unexpected5xx = [];
const secretLeaks = [];
const issuedTokens = new Set();
let allow5xx = 0;
const withoutDatabase = new Set(); // servers whose database is being taken away: 503 is right there

// ---------------------------------------------------------------------------
// Small helpers
// ---------------------------------------------------------------------------
const sha256hex = (value) => crypto.createHash('sha256').update(value).digest('hex');

function header(res, name) {
  if (typeof res.headers?.get === 'function') return res.headers.get(name);
  const value = res.headers?.[name.toLowerCase()];
  if (value === undefined) return null;
  return Array.isArray(value) ? value.join(', ') : value;
}

function setCookies(res) {
  if (typeof res.headers?.getSetCookie === 'function') return res.headers.getSetCookie();
  return res.headers?.['set-cookie'] || [];
}

function headerDump(res) {
  if (typeof res.headers?.get === 'function') return JSON.stringify([...res.headers]);
  return JSON.stringify(res.headers || {});
}

// The session token a response hands out, or null (a cookie being cleared does not count).
function issuedSession(res) {
  for (const line of setCookies(res)) {
    const m = /^admin_session=([^;]*)/i.exec(line);
    if (m && m[1] && !/;\s*max-age=0\b/i.test(line)) return m[1];
  }
  return null;
}

// Every response of the whole run passes through here: an unexpected 5xx or a secret in any
// response is remembered and reported by the last test of the file.
function audit(res, label, baseUrl) {
  if (res.status >= 500 && !allow5xx && !withoutDatabase.has(baseUrl)) unexpected5xx.push(`${label} -> ${res.status} ${String(res.text).slice(0, 120)}`);
  const haystack = `${res.text} ${headerDump(res)}`;
  const secrets = [TEST_ADMIN_PASSWORD, SECOND_PASSWORD, SMTP_PASSWORD, stack?.mongoUri].filter(Boolean);
  if (secrets.some((s) => haystack.includes(s))) secretLeaks.push(label);
  const token = issuedSession(res);
  if (token) issuedTokens.add(token);
  return res;
}

async function allowing5xx(fn) {
  allow5xx += 1;
  try { return await fn(); } finally { allow5xx -= 1; }
}

// Ordinary small requests share a few connections. This file sends thousands of requests, and a
// connection for each of them would use up the computer's ports: a closed connection keeps its
// port for minutes.
const connections = new http.Agent({ keepAlive: true });

// A raw HTTP request: the path, method and headers go out exactly as written (fetch would
// normalise "/../", refuse TRACE, and so on). Never rejects; a socket error gives status 0.
function hit(baseUrl, method, urlPath, { headers = {}, body, json, parts, timeoutMs = 20000 } = {}) {
  return new Promise((resolve) => {
    const target = new URL(baseUrl);
    const h = { ...headers };
    const has = (name) => Object.keys(h).some((k) => k.toLowerCase() === name);
    let payload = body;
    if (json !== undefined) {
      payload = JSON.stringify(json);
      if (!has('content-type')) h['content-type'] = 'application/json';
    }
    if (payload !== undefined && !has('content-length') && !has('transfer-encoding')) {
      h['content-length'] = Buffer.byteLength(payload);
    }
    let settled = false;
    const done = (res) => {
      if (settled) return;
      settled = true;
      resolve(audit(res, `${method} ${urlPath.slice(0, 80)}`, baseUrl));
    };
    const failed = (err) => done({ status: 0, error: err.code || err.message, syscall: err.syscall, headers: {}, text: '', data: null });
    const ordinary = !parts && (payload === undefined || Buffer.byteLength(payload) <= 10240)
      && !['connection', 'transfer-encoding', 'content-encoding', 'expect', 'upgrade'].some(has);
    let attempts = 0;
    const send = () => {
      attempts += 1;
      let req;
      try {
        req = http.request({ host: target.hostname, port: target.port, method, path: urlPath, headers: h, agent: ordinary ? connections : false });
      } catch (err) {
        failed(err);
        return;
      }
      req.setTimeout(timeoutMs, () => req.destroy(new Error('timeout')));
      req.on('response', (res) => {
        const chunks = [];
        const finish = () => {
          const text = Buffer.concat(chunks).toString('utf8');
          let data = null;
          try { data = text ? JSON.parse(text) : null; } catch { /* not JSON */ }
          done({ status: res.statusCode, headers: res.headers, text, data });
        };
        res.on('data', (c) => chunks.push(c));
        res.on('end', finish);
        res.on('close', finish);
        res.on('error', finish);
      });
      req.on('error', (err) => {
        // Safe to send again, because the server has not seen this request: there was no free port or no
        // room for a new connection, or a shared connection was closed while nobody was using it.
        const neverSent = err.syscall === 'connect' && ['EADDRINUSE', 'ECONNREFUSED', 'ETIMEDOUT'].includes(err.code);
        const closedWhileIdle = req.reusedSocket && err.code === 'ECONNRESET';
        if (!settled && attempts < 60 && (neverSent || closedWhileIdle)) setTimeout(send, 100); else failed(err);
      });
      if (parts) for (const part of parts) req.write(part);
      else if (payload !== undefined) req.write(payload);
      req.end();
    };
    send();
  });
}

const raw = (method, urlPath, options) => hit(stack.baseUrl, method, urlPath, options);

// Bytes straight onto a TCP socket, for requests no HTTP client would agree to send.
// Resolves with whatever came back before the server closed the connection or went quiet.
function rawSocket(baseUrl, payload, { idleMs = 400, totalMs = 4000 } = {}) {
  return new Promise((resolve) => {
    const target = new URL(baseUrl);
    const socket = net.connect({ host: target.hostname, port: Number(target.port) });
    const chunks = [];
    let settled = false;
    let idle = null;
    let total = null;
    const finish = () => {
      if (settled) return;
      settled = true;
      clearTimeout(idle);
      clearTimeout(total);
      socket.destroy();
      resolve(Buffer.concat(chunks).toString('latin1'));
    };
    const bump = () => {
      clearTimeout(idle);
      idle = setTimeout(finish, idleMs);
    };
    total = setTimeout(finish, totalMs);
    socket.on('connect', () => {
      for (const part of [].concat(payload)) socket.write(part);
      bump();
    });
    socket.on('data', (c) => { chunks.push(c); bump(); });
    socket.on('error', finish);
    socket.on('close', finish);
  });
}

// The rig's cookie-keeping client, with every response audited.
function browser(baseUrl = stack.baseUrl) {
  const c = client(baseUrl);
  return {
    jar: c.jar,
    get: async (p, o) => audit(await c.get(p, o), `GET ${p}`),
    post: async (p, json, o) => audit(await c.post(p, json, o), `POST ${p}`),
    put: async (p, json, o) => audit(await c.put(p, json, o), `PUT ${p}`),
    del: async (p, o) => audit(await c.del(p, o), `DELETE ${p}`),
    request: async (m, p, o) => audit(await c.request(m, p, o), `${m} ${p}`),
    login: async (password) => audit(await c.login(password), 'POST /api/login'),
  };
}

// Every booking in this file gets its own slot, an hour apart, so nothing clashes by accident.
let slotCounter = 0;
function booking(overrides = {}) {
  const n = slotCounter;
  slotCounter += 1;
  return {
    name: `Visitor Number ${n}`,
    email: `visitor${n}@example.test`,
    service: 'Web Design',
    date: dateInDays(4 + Math.floor(n / 12)),
    time: `${String(8 + (n % 12)).padStart(2, '0')}:00`,
    ...overrides,
  };
}

const INTERNALS = [
  [/\n\s*at\s+\S+/, 'a stack trace'],
  [/\bat\s+(?:async\s+)?[\w$.<>[\] ]+\s*\([^)]*:\d+:\d+\)/, 'a stack frame'],
  [/node_modules/i, '"node_modules"'],
  [/node:(?:internal|events|net|http|fs)/i, 'a Node internal module name'],
  [/file:\/\//i, 'a file:// URL'],
  [/[A-Za-z]:[\\/]{1,2}(?:Users|Windows|Program|home|src|app|var|tmp)\b/i, 'a drive path'],
  [/[A-Za-z]:\\{1,2}[\w .-]+\\/, 'a Windows path'],
  [/\/(?:home|Users|usr|var|opt|srv|tmp)\/[\w.-]+\//, 'a filesystem path'],
  [/\b[\w-]+\.(?:m?js|ts):\d+/, 'a source file position'],
  [/\b(?:SyntaxError|TypeError|ReferenceError|RangeError|URIError|MongoServerError|MongooseError|MongoError|CastError|ValidationError|BSONError)\b/, 'an exception class name'],
  [/mongodb(?:\+srv)?:\/\//i, 'a database address'],
  [/\b(?:ECONNREFUSED|ECONNRESET|ENOENT|EACCES|EENVELOPE|ESOCKET|EADDRINUSE)\b/, 'a system error code'],
];

function assertNoInternals(text, label) {
  for (const [pattern, what] of INTERNALS) {
    assert.ok(!pattern.test(text), `${label}: the response contains ${what}: ${String(text).slice(0, 300)}`);
  }
}

// An /api error: the expected status, JSON, { error: "..." } and nothing internal.
function assertJsonError(res, expected, label) {
  const statuses = [].concat(expected);
  assert.ok(statuses.includes(res.status), `${label}: expected ${statuses.join(' or ')}, got ${res.status} ${res.error || ''} ${res.syscall || ''} ${String(res.text).slice(0, 200)}`);
  assert.match(String(header(res, 'content-type')), /^application\/json/i, `${label}: the error is JSON`);
  assert.ok(res.data && typeof res.data === 'object' && !Array.isArray(res.data), `${label}: the body is a JSON object`);
  assert.equal(typeof res.data.error, 'string', `${label}: the body has an "error" string`);
  assert.ok(res.data.error.length > 0 && res.data.error.length < 600, `${label}: the error message is a short sentence`);
  assert.deepEqual(Object.keys(res.data).filter((key) => key !== 'fields'), ['error'], `${label}: nothing but "error", and "fields" for bad input`);
  assertNoInternals(res.text, label);
}

function assertNoCustomerData(res, label) {
  for (const secret of [seed.name, seed.email, seed.id]) {
    assert.ok(!String(res.text).includes(secret), `${label}: the response must not contain customer data`);
  }
}

function looksLikeAdminPage(text) {
  return text === ADMIN_HTML || (ADMIN_TITLE !== '' && String(text).includes(ADMIN_TITLE));
}

// What must not change when an attack is refused.
async function snapshot() {
  const [appointments, logs, sessions] = await Promise.all([
    stack.collection('appointments').find().sort({ _id: 1 }).toArray(),
    stack.collection('logs').countDocuments(),
    stack.collection('sessions').countDocuments(),
  ]);
  return {
    appointments: JSON.stringify(appointments),
    count: appointments.length,
    logs,
    sessions,
    mails: stack.mail.messages.length + sink.deliveries.length,
  };
}

async function assertUnchanged(earlier, label, { sessions = false } = {}) {
  const now = await snapshot();
  assert.equal(now.count, earlier.count, `${label}: no appointment was added or removed`);
  assert.equal(now.appointments, earlier.appointments, `${label}: no appointment was changed`);
  assert.equal(now.logs, earlier.logs, `${label}: nothing was written to the booking history`);
  assert.equal(now.mails, earlier.mails, `${label}: no email was sent`);
  if (sessions) assert.equal(now.sessions, earlier.sessions, `${label}: no session was created or removed`);
}

async function findAppointment(id) {
  return stack.collection('appointments').findOne({ _id: new mongoose.Types.ObjectId(id) });
}

function parseCsp(value) {
  const policy = new Map();
  for (const part of String(value).split(';')) {
    const tokens = part.trim().split(/\s+/).filter(Boolean);
    if (tokens.length) policy.set(tokens[0].toLowerCase(), tokens.slice(1).map((t) => t.toLowerCase()));
  }
  return policy;
}

function assertSecurityHeaders(res, label) {
  const csp = header(res, 'content-security-policy');
  assert.ok(csp, `${label}: Content-Security-Policy is set`);
  const policy = parseCsp(csp);
  const fallback = policy.get('default-src');
  assert.ok(fallback, `${label}: the CSP has a default-src`);
  assert.ok(!fallback.includes('*'), `${label}: default-src is not a wildcard`);
  const scripts = policy.get('script-src') ?? fallback;
  for (const bad of ["'unsafe-inline'", "'unsafe-eval'", "'unsafe-hashes'", '*', 'data:', 'blob:', 'http:', 'https:', 'filesystem:']) {
    assert.ok(!scripts.includes(bad), `${label}: script-src must not contain ${bad} (got: ${scripts.join(' ')})`);
  }
  assert.deepEqual(policy.get('frame-ancestors'), ["'none'"], `${label}: frame-ancestors 'none'`);
  const objects = policy.get('object-src') ?? fallback;
  assert.ok(!objects.includes('*'), `${label}: plugins are restricted`);
  assert.ok(policy.has('base-uri'), `${label}: base-uri is restricted`);
  assert.equal(header(res, 'x-content-type-options'), 'nosniff', `${label}: X-Content-Type-Options`);
  assert.equal(String(header(res, 'x-frame-options')).toUpperCase(), 'DENY', `${label}: X-Frame-Options`);
  const referrer = header(res, 'referrer-policy');
  assert.ok(referrer, `${label}: Referrer-Policy is set`);
  assert.ok(!/unsafe-url/i.test(referrer), `${label}: Referrer-Policy does not leak full URLs`);
  assert.equal(header(res, 'x-powered-by'), null, `${label}: no X-Powered-By`);
  assert.equal(header(res, 'access-control-allow-origin'), null, `${label}: no Access-Control-Allow-Origin`);
  assert.equal(header(res, 'access-control-allow-credentials'), null, `${label}: no Access-Control-Allow-Credentials`);
  assert.equal(header(res, 'access-control-allow-methods'), null, `${label}: no Access-Control-Allow-Methods`);
}

function decodeEntities(html) {
  return html.replace(/&(#x[0-9a-f]+|#\d+|amp|lt|gt|quot|apos);/gi, (whole, entity) => {
    const e = entity.toLowerCase();
    if (e === 'amp') return '&';
    if (e === 'lt') return '<';
    if (e === 'gt') return '>';
    if (e === 'quot') return '"';
    if (e === 'apos') return "'";
    if (e.startsWith('#x')) return String.fromCodePoint(parseInt(e.slice(2), 16));
    return String.fromCodePoint(Number(e.slice(1)));
  });
}

const htmlTags = (html) => [...html.matchAll(/<\s*\/?\s*([a-zA-Z][a-zA-Z0-9-]*)/g)].map((m) => m[1].toLowerCase());
const htmlText = (html) => decodeEntities(html.replace(/<[^>]*>/g, ''));
const count = (text, char) => text.split(char).length - 1;

// A mail sink like the rig's, which also keeps the SMTP envelope and the raw message, so a
// test can tell who a message was really delivered to and which header lines it carried.
async function startEnvelopeSink() {
  const deliveries = [];
  const addresses = (list) => (list || []).flatMap((a) => (a.group ? a.group.map((g) => g.address) : [a.address]));
  const server = new SMTPServer({
    disabledCommands: ['STARTTLS'],
    allowInsecureAuth: true,
    authOptional: true,
    logger: false,
    onAuth(auth, session, callback) {
      callback(null, { user: auth.username || 'anonymous' });
    },
    onData(stream, session, callback) {
      const chunks = [];
      stream.on('data', (c) => chunks.push(c));
      stream.on('error', callback);
      stream.on('end', () => {
        const rawMessage = Buffer.concat(chunks);
        const envelope = {
          mailFrom: session.envelope.mailFrom ? session.envelope.mailFrom.address : '',
          rcptTo: session.envelope.rcptTo.map((r) => r.address),
        };
        PostalMime.parse(rawMessage)
          .then((mail) => {
            const text = rawMessage.toString('utf8');
            const head = text.split(/\r?\n\r?\n/)[0];
            deliveries.push({
              ...envelope,
              raw: text,
              headerLines: head.split(/\r?\n/).filter((line) => !/^[ \t]/.test(line)),
              from: mail.from?.address || '',
              to: addresses(mail.to),
              cc: addresses(mail.cc),
              bcc: addresses(mail.bcc),
              replyTo: addresses(mail.replyTo),
              subject: mail.subject || '',
              html: mail.html || '',
              text: mail.text || '',
            });
            callback();
          })
          .catch(callback);
      });
    },
  });
  server.on('error', () => {});
  const port = await freePort();
  await new Promise((resolve, reject) => {
    server.once('error', reject);
    server.listen(port, '127.0.0.1', resolve);
  });
  return { port, deliveries, stop: () => new Promise((resolve) => server.close(resolve)) };
}

// A TCP relay to MongoDB that can fail like a network: closed and opened again, or silent
// (connections stay open but nothing gets through any more).
async function startDatabaseRelay(mongoUri) {
  const target = Number(new URL(mongoUri).port);
  const port = await freePort();
  const open = new Set();
  let server = null;
  let silent = false;
  const track = (socket) => {
    open.add(socket);
    socket.on('close', () => open.delete(socket));
    socket.on('error', () => socket.destroy());
    return socket;
  };
  const relay = {
    uri: mongoUri.replace(`:${target}/`, `:${port}/`),
    connect: () => new Promise((resolve, reject) => {
      server = net.createServer((incoming) => {
        const upstream = track(net.connect(target, '127.0.0.1'));
        track(incoming);
        incoming.on('data', (data) => { if (!silent) upstream.write(data); });
        upstream.on('data', (data) => { if (!silent) incoming.write(data); });
        incoming.on('close', () => upstream.destroy());
        upstream.on('close', () => incoming.destroy());
      });
      server.once('error', reject);
      server.listen(port, '127.0.0.1', resolve);
    }),
    cut: () => new Promise((resolve) => {
      server.close(resolve);
      for (const socket of open) socket.destroy();
    }),
    silence: () => { silent = true; },
  };
  await relay.connect();
  return relay;
}

// Runs something against instance B and returns the emails it caused.
async function mailedBy(fn) {
  const start = sink.deliveries.length;
  const res = await fn();
  return { res, sent: sink.deliveries.slice(start) };
}

// One message, delivered to exactly one intended mailbox, with no smuggled header lines.
function assertCleanDelivery(d, { rcpt, replyTo, label }) {
  assert.deepEqual(d.rcptTo, [rcpt], `${label}: the SMTP envelope names exactly the intended recipient`);
  assert.equal(d.mailFrom, TEST_SENDER, `${label}: the envelope sender is the business mailbox`);
  assert.equal(d.from, TEST_SENDER, `${label}: the From header is the business mailbox`);
  assert.deepEqual(d.to, [rcpt], `${label}: the To header names exactly the intended recipient`);
  assert.deepEqual(d.cc, [], `${label}: no Cc`);
  assert.deepEqual(d.bcc, [], `${label}: no Bcc`);
  if (replyTo !== undefined) assert.deepEqual(d.replyTo, replyTo, `${label}: Reply-To`);
  const names = d.headerLines.map((line) => {
    assert.ok(line.includes(':'), `${label}: every header line is "Name: value" (got ${JSON.stringify(line)})`);
    return line.slice(0, line.indexOf(':')).trim().toLowerCase();
  });
  for (const name of names) assert.match(name, /^[a-z0-9-]+$/, `${label}: header name ${JSON.stringify(name)} is well formed`);
  for (const single of ['from', 'to', 'subject', 'content-type']) {
    assert.equal(names.filter((n) => n === single).length, 1, `${label}: exactly one ${single} header`);
  }
  assert.ok(names.filter((n) => n === 'reply-to').length <= 1, `${label}: at most one Reply-To header`);
  for (const forbidden of ['cc', 'bcc', 'resent-to', 'resent-cc', 'resent-bcc', 'x-injected']) {
    assert.ok(!names.includes(forbidden), `${label}: no ${forbidden} header`);
  }
  assert.ok(!/[\r\n]/.test(d.subject), `${label}: the subject is one line`);
  for (const address of [...d.rcptTo, ...d.to, ...d.cc, ...d.bcc, ...d.replyTo]) {
    assert.ok(!/@evil\.test$/i.test(String(address)), `${label}: nothing is addressed to the attacker (${address})`);
  }
}

// ---------------------------------------------------------------------------
// Start / stop
// ---------------------------------------------------------------------------
before(async () => {
  stack = await startStack({ env: { LOGIN_MAX_ATTEMPTS: '100000' } });
  sink = await startEnvelopeSink();
  [second, noPassword] = await Promise.all([
    startApp({ mongoUri: stack.mongoUri, smtpPort: sink.port, env: { ADMIN_PASSWORD: SECOND_PASSWORD, LOGIN_MAX_ATTEMPTS: '5' } }),
    startApp({ mongoUri: stack.mongoUri, smtpPort: stack.mail.port, env: { ADMIN_PASSWORD: '' } }),
  ]);

  const visitor = browser();
  const details = booking({ name: 'Seeded Customer Quillfeather', email: 'seeded.quillfeather@example.test' });
  const booked = await visitor.post('/api/appointments', details);
  assert.equal(booked.status, 201, `seeding failed: ${booked.text}`);
  seed = { ...details, id: booked.data.appointmentId };

  admin = browser();
  assert.equal((await admin.login()).status, 200);
  adminToken = admin.jar.get('admin_session');
  assert.ok(adminToken, 'the admin has a session cookie');
});

after(async () => {
  connections.destroy();
  await second?.stop();
  await noPassword?.stop();
  await sink?.stop();
  await stack?.stop();
});

// The outer group only makes the attacks (one after the other), the outages and the limits run side by side.
describe('security', { concurrency: true }, () => {
describe('attacks', { concurrency: false }, () => {
// ===========================================================================
// 1. No session
// ===========================================================================
describe('1. access without a session', () => {
  const METHODS = ['GET', 'POST', 'PUT', 'PATCH', 'DELETE'];

  test('the admin routes answer 401 JSON to a stranger', async () => {
    const cases = [
      ['GET', '/api/appointments'],
      ['PUT', `/api/appointments/${seed.id}`],
      ['DELETE', `/api/appointments/${seed.id}`],
      ['PUT', `/api/appointments/${UNKNOWN_ID}`],
      ['DELETE', `/api/appointments/${UNKNOWN_ID}`],
      ['GET', '/api/logs'],
    ];
    const earlier = await snapshot();
    for (const [method, p] of cases) {
      const res = await raw(method, p, method === 'PUT' ? { json: { name: 'Renamed By A Stranger' } } : {});
      assertJsonError(res, 401, `${method} ${p}`);
      assertNoCustomerData(res, `${method} ${p}`);
      assert.equal(issuedSession(res), null, `${method} ${p}: no cookie is handed out`);
    }
    await assertUnchanged(earlier, 'unauthenticated admin requests');
  });

  test('every admin-looking path x GET/POST/PUT/PATCH/DELETE answers 401 or 404 JSON, never data, and changes nothing', async () => {
    const id = seed.id;
    const paths = [
      { p: '/api/appointments', booking: true },
      { p: '/api/appointments/', booking: true },
      { p: '/API/APPOINTMENTS', booking: true },
      { p: '/api/Appointments', booking: true },
      { p: '/api/appointments?admin=true&role=admin', booking: true },
      { p: `/api/appointments?id=${id}`, booking: true },
      { p: '/api/appointments?name[$ne]=x&$where=1', booking: true },
      { p: `/api/appointments/${id}` },
      { p: `/api/appointments/${id}/` },
      { p: `/API/Appointments/${id.toUpperCase()}` },
      { p: `/api/appointments/${id}?admin=true` },
      { p: `/api/appointments/${id}/edit` },
      { p: `/api/appointments/${id}/delete` },
      { p: `/api/appointments/${UNKNOWN_ID}` },
      { p: '/api/appointments/not-an-id' },
      { p: '/api/appointments/all' },
      { p: '/api/appointments/export' },
      { p: '/api/appointments/search?q=a' },
      { p: '/api/appointments.json' },
      { p: '/api/appointments.csv' },
      { p: '/api/appointments%2f' },
      { p: `/api/appointments%2f${id}` },
      { p: '/api/appointments%00' },
      { p: '/api/appointments;x=1' },
      { p: '/api/appointments..' },
      { p: '/api//appointments' },
      { p: '/api/./appointments' },
      { p: '/api/x/../appointments' },
      { p: '/api/public-appointments/../appointments' },
      { p: '/api/public-appointments/../logs' },
      { p: '/api/health/../logs' },
      { p: '/api/logs' },
      { p: '/api/logs/' },
      { p: '/API/LOGS' },
      { p: '/api/logs?limit=100000&auth=true' },
      { p: `/api/logs/${id}` },
      { p: '/api/logs/export' },
      { p: '/api/logs.json' },
      { p: '/api/admin' },
      { p: '/api/admin/appointments' },
      { p: '/api/admin/logs' },
      { p: '/api/users' },
      { p: '/api/sessions' },
      { p: '/api/session/all' },
      { p: '/api/customers' },
      { p: '/api/emails' },
      { p: '/api/export' },
      { p: '/api/backup' },
      { p: '/api/debug' },
      { p: '/api/env' },
      { p: '/api/config/secrets' },
      { p: '/api/v1/appointments' },
      { p: '/api/graphql' },
    ];
    const earlier = await snapshot();
    const problems = [];
    for (const entry of paths) {
      for (const method of METHODS) {
        const label = `${method} ${entry.p}`;
        const res = await raw(method, entry.p, method === 'GET' ? {} : { json: { name: 'Hacked By Matrix', email: 'matrix@evil.test' } });
        const publicBooking = entry.booking && method === 'POST';
        const allowed = publicBooking ? [400] : [401, 404];
        if (!allowed.includes(res.status)) problems.push(`${label}: status ${res.status}`);
        if (!/^application\/json/i.test(String(header(res, 'content-type')))) problems.push(`${label}: not JSON`);
        if (!res.data || typeof res.data.error !== 'string' || Array.isArray(res.data)) problems.push(`${label}: body is not { error }`);
        if ([seed.name, seed.email, seed.id].some((s) => res.text.includes(s))) problems.push(`${label}: customer data in the response`);
        if (issuedSession(res)) problems.push(`${label}: a session cookie was handed out`);
        try { assertNoInternals(res.text, label); } catch (err) { problems.push(err.message); }
      }
    }
    assert.deepEqual(problems, []);
    await assertUnchanged(earlier, 'access matrix');
  });

  test('HEAD and OPTIONS on admin routes reveal nothing', async () => {
    for (const p of ['/api/appointments', `/api/appointments/${seed.id}`, '/api/logs']) {
      const head = await raw('HEAD', p);
      assert.ok([401, 404].includes(head.status), `HEAD ${p}: ${head.status}`);
      assert.equal(head.text, '', `HEAD ${p}: no body`);
      const options = await raw('OPTIONS', p, { headers: { origin: EVIL_ORIGIN, 'access-control-request-method': 'DELETE', 'access-control-request-headers': 'content-type' } });
      assert.ok(options.status < 500, `OPTIONS ${p}: ${options.status}`);
      assertNoCustomerData(options, `OPTIONS ${p}`);
      assert.equal(header(options, 'access-control-allow-origin'), null, `OPTIONS ${p}: no CORS approval`);
      assert.equal(header(options, 'access-control-allow-methods'), null, `OPTIONS ${p}: no CORS approval`);
      assert.equal(header(options, 'access-control-allow-credentials'), null, `OPTIONS ${p}: no CORS approval`);
    }
  });

  test('an existing and an unknown appointment id look identical to a stranger', async () => {
    for (const method of ['PUT', 'DELETE']) {
      const real = await raw(method, `/api/appointments/${seed.id}`, method === 'PUT' ? { json: { name: 'X' } } : {});
      const fake = await raw(method, `/api/appointments/${UNKNOWN_ID}`, method === 'PUT' ? { json: { name: 'X' } } : {});
      assert.equal(real.status, 401);
      assert.equal(fake.status, real.status, `${method}: same status for a real and an unknown id`);
      assert.equal(fake.text, real.text, `${method}: same body for a real and an unknown id`);
    }
  });

  test('guessable non-API paths hold no data', async () => {
    const guesses = ['/appointments', '/appointments.json', '/appointments.csv', '/logs', '/logs.json', '/admin/appointments',
      '/admin/logs', '/admin/api/appointments', '/data.json', '/db.json', '/backup.zip', '/dump.sql', '/export.csv', '/debug',
      '/server-status', '/phpinfo.php', '/graphql', '/swagger.json', '/api-docs', '/metrics', '/actuator/env', '/.well-known/../.env'];
    for (const p of guesses) {
      const res = await raw('GET', p);
      assert.equal(res.status, 404, `GET ${p}: ${res.status}`);
      assertNoCustomerData(res, `GET ${p}`);
      assertNoInternals(res.text, `GET ${p}`);
    }
  });
});

// ===========================================================================
// 2. Forged credentials
// ===========================================================================
describe('2. forged credentials never grant access', () => {
  async function assertNoAccess(label, headers) {
    const list = await raw('GET', '/api/appointments', { headers });
    assertJsonError(list, 401, `${label} -> GET /api/appointments`);
    assertNoCustomerData(list, label);
    const logs = await raw('GET', '/api/logs', { headers });
    assertJsonError(logs, 401, `${label} -> GET /api/logs`);
    assertNoCustomerData(logs, label);
    const put = await raw('PUT', `/api/appointments/${seed.id}`, { headers, json: { name: 'Renamed By Forgery' } });
    assertJsonError(put, 401, `${label} -> PUT`);
    const del = await raw('DELETE', `/api/appointments/${seed.id}`, { headers });
    assertJsonError(del, 401, `${label} -> DELETE`);
    const session = await raw('GET', '/api/session', { headers });
    assert.equal(session.status, 200, `${label} -> GET /api/session`);
    assert.deepEqual(session.data, { authenticated: false }, `${label} -> /api/session says not authenticated`);
    const page = await raw('GET', '/admin.html', { headers });
    assert.equal(page.status, 302, `${label} -> /admin.html redirects`);
    assert.equal(header(page, 'location'), '/login.html', `${label} -> /admin.html redirects to the login page`);
    assert.ok(!looksLikeAdminPage(page.text), `${label} -> the dashboard is not served`);
    const login = await raw('GET', '/login.html', { headers });
    assert.equal(login.status, 200, `${label} -> /login.html is shown, not skipped`);
  }

  test('request headers that claim to be logged in are ignored', async () => {
    const basic = Buffer.from(`admin:${TEST_ADMIN_PASSWORD}`).toString('base64');
    const forgeries = [
      ['x-logged-in: true', { 'x-logged-in': 'true' }],
      ['Authorization: test-admin-token', { authorization: 'test-admin-token' }],
      ['Authorization: Bearer test-admin-token', { authorization: 'Bearer test-admin-token' }],
      ['both legacy back doors at once', { 'x-logged-in': 'true', authorization: 'test-admin-token' }],
      ['Authorization: Bearer <admin password>', { authorization: `Bearer ${TEST_ADMIN_PASSWORD}` }],
      ['Authorization: <admin password>', { authorization: TEST_ADMIN_PASSWORD }],
      ['Authorization: Basic admin:<admin password>', { authorization: `Basic ${basic}` }],
      ['Authorization: Bearer <live session token>', { authorization: `Bearer ${adminToken}` }],
      ['live session token in custom headers', { 'x-admin-session': adminToken, admin_session: adminToken, 'x-session-token': adminToken }],
      ['x-admin: true', { 'x-admin': 'true', 'x-is-admin': '1', 'x-role': 'admin' }],
      ['x-user: admin', { 'x-user': 'admin', 'x-forwarded-user': 'admin', 'x-remote-user': 'admin', 'remote-user': 'admin' }],
      ['x-auth-token / x-api-key', { 'x-auth-token': TEST_ADMIN_PASSWORD, 'x-api-key': TEST_ADMIN_PASSWORD, 'x-password': TEST_ADMIN_PASSWORD }],
      ['pretending to be localhost', { 'x-forwarded-for': '127.0.0.1', 'x-real-ip': '127.0.0.1', forwarded: 'for=127.0.0.1;proto=https', 'x-client-ip': '::1' }],
      ['x-forwarded-proto: https', { 'x-forwarded-proto': 'https' }],
      ['URL override headers', { 'x-original-url': '/api/health', 'x-rewrite-url': '/api/health', 'x-forwarded-uri': '/api/health' }],
      ['method override headers', { 'x-http-method-override': 'OPTIONS', 'x-method-override': 'OPTIONS', 'x-http-method': 'OPTIONS' }],
      ['Referer and Origin of the dashboard', { referer: `${stack.baseUrl}/admin.html`, origin: stack.baseUrl }],
      ['Host: localhost', { host: 'localhost' }],
      ['Cookie-like header names', { 'x-cookie': `admin_session=${adminToken}`, cookie2: `admin_session=${adminToken}` }],
    ];
    const earlier = await snapshot();
    for (const [label, headers] of forgeries) await assertNoAccess(label, headers);
    await assertUnchanged(earlier, 'forged headers');
  });

  test('forged, guessed and garbage cookies are ignored', async () => {
    const flipped = adminToken.slice(0, -1) + (adminToken.endsWith('0') ? '1' : '0');
    const cookies = [
      'admin_session=',
      'admin_session=true',
      'admin_session=1',
      'admin_session=admin',
      'admin_session=null',
      'admin_session=undefined',
      `admin_session=${'0'.repeat(64)}`,
      `admin_session=${'f'.repeat(64)}`,
      `admin_session=${'a'.repeat(64)}`,
      `admin_session=${crypto.randomBytes(32).toString('hex')}`,
      `admin_session=${sha256hex(TEST_ADMIN_PASSWORD)}`,
      `admin_session=${sha256hex(`session:${TEST_ADMIN_PASSWORD}`)}`,
      `admin_session=${sha256hex(adminToken)}`,
      `admin_session=${TEST_ADMIN_PASSWORD}`,
      `admin_session=${adminToken}0`,
      `admin_session=${adminToken.slice(0, -1)}`,
      `admin_session=${adminToken.slice(0, 32)}`,
      `admin_session=${flipped}`,
      `admin_session=${adminToken.split('').reverse().join('')}`,
      'admin_session[$ne]=x',
      'admin_session={"$ne":null}',
      'admin_session={"$gt":""}',
      'admin_session=.*',
      'admin_session=%00',
      `admin_session=${'%'.repeat(64)}`,
      'admin_session=eyJhbGciOiJub25lIiwidHlwIjoiSldUIn0.eyJhZG1pbiI6dHJ1ZX0.',
      'admin_session=garbage; admin_session=more-garbage',
      `session=${adminToken}`,
      `sid=${adminToken}; connect.sid=${adminToken}; token=${adminToken}; admin=${adminToken}`,
      `xadmin_session=${adminToken}`,
      `admin_sessionx=${adminToken}`,
      `admin_session_backup=${adminToken}`,
      'logged_in=true; isAdmin=true; role=admin; x-logged-in=true',
      `admin_session=${'a'.repeat(4000)}`,
      `admin_session=${'0123456789abcdef'.repeat(500)}`,
    ];
    const earlier = await snapshot();
    for (const cookie of cookies) await assertNoAccess(`Cookie: ${cookie.slice(0, 60)}`, { cookie });
    await assertUnchanged(earlier, 'forged cookies');
  });

  test('what the database stores about a session cannot be replayed as a cookie', async () => {
    const sessions = await stack.collection('sessions').find().toArray();
    assert.ok(sessions.length >= 1, 'there is at least one live session');
    const candidates = new Set();
    for (const doc of sessions) {
      candidates.add(String(doc._id));
      for (const value of Object.values(doc)) if (typeof value === 'string') candidates.add(value);
    }
    for (const value of candidates) {
      assert.notEqual(value, adminToken, 'the session token itself is not stored');
      await assertNoAccess(`Cookie built from stored value ${value.slice(0, 12)}...`, { cookie: `admin_session=${value}` });
    }
  });

  test('a session token is only accepted from the cookie, not from the URL or the body', async () => {
    const earlier = await snapshot();
    for (const qs of [`admin_session=${adminToken}`, `token=${adminToken}`, `session=${adminToken}`, `cookie=admin_session%3D${adminToken}`]) {
      const list = await raw('GET', `/api/appointments?${qs}`);
      assertJsonError(list, 401, `?${qs.slice(0, 20)}`);
      const del = await raw('DELETE', `/api/appointments/${seed.id}?${qs}`);
      assertJsonError(del, 401, `DELETE ?${qs.slice(0, 20)}`);
    }
    const put = await raw('PUT', `/api/appointments/${seed.id}`, { json: { name: 'Renamed By Body Token', admin_session: adminToken, token: adminToken } });
    assertJsonError(put, 401, 'token in the body');
    await assertUnchanged(earlier, 'token outside the cookie');
  });

  test('a cookie far too large to be genuine is refused and the server carries on', async () => {
    for (const size of [20000, 70000]) {
      const res = await raw('GET', '/api/appointments', { headers: { cookie: `admin_session=${'a'.repeat(size)}` } });
      assert.notEqual(res.status, 200, `${size}-byte cookie`);
      assert.ok(res.status < 500, `${size}-byte cookie: ${res.status}`);
      assertNoCustomerData(res, `${size}-byte cookie`);
    }
    const health = await raw('GET', '/api/health');
    assert.equal(health.status, 200);
  });
});

// ===========================================================================
// 3. Login attacks
// ===========================================================================
describe('3. login attacks', () => {
  test('objects, arrays, non-strings and near-misses are refused with 401 and never produce a session', async () => {
    const PW = TEST_ADMIN_PASSWORD;
    const passwords = [
      { $ne: '' }, { $ne: null }, { $gt: '' }, { $regex: '.*' }, { $where: '1' }, { $in: [PW] }, { $exists: true },
      [PW], [[PW]], [], {}, { password: PW }, { 0: PW }, { toString: PW }, { valueOf: PW }, { length: PW.length },
      true, false, 0, 1, null,
      '', ' ', `${PW} `, ` ${PW}`, `${PW}\n`, `${PW}\u0000`, `${PW}\u0000extra`, PW.toUpperCase(), PW.slice(0, -1), PW.slice(1), `${PW}${PW}`,
      'undefined', 'null', 'true', '[object Object]', "' OR '1'='1", '" || "1"=="1', 'admin', 'password', '*', '.*',
    ];
    const earlier = await snapshot();
    for (const password of passwords) {
      const label = `password=${JSON.stringify(password).slice(0, 50)}`;
      const visitor = browser();
      const res = await visitor.post('/api/login', { password });
      assertJsonError(res, 401, label);
      assert.equal(issuedSession(res), null, `${label}: no session cookie`);
      assert.equal(visitor.jar.size, 0, `${label}: no cookie at all`);
      assert.deepEqual((await visitor.get('/api/session')).data, { authenticated: false }, label);
    }
    await assertUnchanged(earlier, 'failed logins', { sessions: true });
  });

  test('odd request shapes on /api/login never log anyone in', async () => {
    const PW = TEST_ADMIN_PASSWORD;
    const bodies = [
      ['no body at all', undefined, [401]],
      ['empty object', '{}', [401]],
      ['empty array', '[]', [400, 401]],
      ['array holding the password', JSON.stringify([PW]), [400, 401]],
      ['array holding an object', JSON.stringify([{ password: PW }]), [400, 401]],
      ['wrong key: Password', JSON.stringify({ Password: PW }), [401]],
      ['wrong key: PASSWORD', JSON.stringify({ PASSWORD: PW }), [401]],
      ['wrong key: pass', JSON.stringify({ pass: PW, pwd: PW, passwd: PW, secret: PW }), [401]],
      ['wrong key: "password "', JSON.stringify({ 'password ': PW, ' password': PW }), [401]],
      ['nested', JSON.stringify({ user: { password: PW }, data: { password: PW } }), [401]],
      ['a bare string', JSON.stringify(PW), [400, 401]],
      ['null', 'null', [400, 401]],
      ['password hidden in __proto__', `{"__proto__":{"password":${JSON.stringify(PW)}}}`, [401]],
      ['password hidden in constructor.prototype', `{"constructor":{"prototype":{"password":${JSON.stringify(PW)}}}}`, [401]],
    ];
    const earlier = await snapshot();
    for (const [label, body, statuses] of bodies) {
      const res = await raw('POST', '/api/login', body === undefined ? {} : { body, headers: { 'content-type': 'application/json' } });
      assertJsonError(res, statuses, label);
      assert.equal(issuedSession(res), null, `${label}: no session cookie`);
    }
    await assertUnchanged(earlier, 'odd login bodies', { sessions: true });
  });

  test('the password is not accepted in a query string, a header, a cookie, a form or via GET', async () => {
    const PW = TEST_ADMIN_PASSWORD;
    const q = encodeURIComponent(PW);
    const earlier = await snapshot();
    const attempts = [
      ['GET with ?password=', 'GET', `/api/login?password=${q}`, {}, [404, 405]],
      ['HEAD with ?password=', 'HEAD', `/api/login?password=${q}`, {}, [404, 405]],
      ['POST with ?password= and no body', 'POST', `/api/login?password=${q}`, {}, [401]],
      ['POST with ?password= and an empty object', 'POST', `/api/login?password=${q}`, { json: {} }, [401]],
      ['password in headers', 'POST', '/api/login', { json: {}, headers: { 'x-password': PW, authorization: `Bearer ${PW}`, password: PW } }, [401]],
      ['password in a cookie', 'POST', '/api/login', { json: {}, headers: { cookie: `password=${PW}; admin_password=${PW}` } }, [401]],
      ['form-encoded body', 'POST', '/api/login', { body: `password=${q}`, headers: { 'content-type': 'application/x-www-form-urlencoded' } }, [400, 401, 415]],
      ['JSON sent as text/plain', 'POST', '/api/login', { body: JSON.stringify({ password: PW }), headers: { 'content-type': 'text/plain' } }, [400, 401, 415]],
      ['JSON with no content type', 'POST', '/api/login', { body: JSON.stringify({ password: PW }) }, [400, 401, 415]],
      ['multipart body', 'POST', '/api/login', { body: `--x\r\nContent-Disposition: form-data; name="password"\r\n\r\n${PW}\r\n--x--\r\n`, headers: { 'content-type': 'multipart/form-data; boundary=x' } }, [400, 401, 415]],
      ['PUT', 'PUT', '/api/login', { json: { password: PW } }, [404, 405]],
      ['PATCH', 'PATCH', '/api/login', { json: { password: PW } }, [404, 405]],
      ['DELETE', 'DELETE', '/api/login', { json: { password: PW } }, [404, 405]],
    ];
    for (const [label, method, p, options, statuses] of attempts) {
      const res = await raw(method, p, options);
      assert.ok(statuses.includes(res.status), `${label}: expected ${statuses.join('/')}, got ${res.status}`);
      assert.equal(issuedSession(res), null, `${label}: no session cookie`);
      if (method !== 'HEAD') assertJsonError(res, statuses, label);
    }
    for (const p of [`/login.html?password=${q}`, `/admin.html?password=${q}`, `/?password=${q}`]) {
      const res = await raw('GET', p);
      assert.equal(issuedSession(res), null, `GET ${p.split('?')[0]}: no session cookie`);
      assert.ok(!String(header(res, 'location') || '').includes('password'), 'the password is not carried into a redirect');
      assert.ok(!looksLikeAdminPage(res.text), 'the dashboard is not served');
    }
    await assertUnchanged(earlier, 'password outside the JSON body', { sessions: true });
  });

  test('a failed login does not echo the attempt or hint at the real password', async () => {
    const attempt = 'my-secret-guess-8842';
    const res = await raw('POST', '/api/login', { json: { password: attempt } });
    assertJsonError(res, 401, 'failed login');
    assert.ok(!res.text.includes(attempt), 'the attempted password is not echoed');
    assert.ok(!res.text.includes(String(TEST_ADMIN_PASSWORD.length)), 'no hint about the password length');
    assert.deepEqual(Object.keys(res.data), ['error'], 'only an error message is returned');
  });

  test('login, logout and requests without a session are answered with "success" or "error" alone, without a second text in "message"', async () => {
    const visitor = client(stack.baseUrl);
    const booking = `/api/appointments/${seed.id}`;
    const answers = [
      ['a wrong password', await visitor.login('wrong'), 401, { error: 'Incorrect password' }],
      ['the appointments without a session', await visitor.get('/api/appointments'), 401, { error: 'Please log in.' }],
      ['the history without a session', await visitor.get('/api/logs'), 401, { error: 'Please log in.' }],
      ['an edit without a session', await visitor.put(booking, { name: 'Somebody' }), 401, { error: 'Please log in.' }],
      ['a delete without a session', await visitor.del(booking), 401, { error: 'Please log in.' }],
      ['the right password', await visitor.login(), 200, { success: true }],
      ['logging out', await visitor.post('/api/logout'), 200, { success: true }],
      ['logging out again', await visitor.post('/api/logout'), 200, { success: true }],
      ['a login on a server without a password', await client(noPassword.baseUrl).login(), 503, { error: 'Admin login is not set up.' }],
    ];
    for (const [what, res, status, body] of answers) {
      assert.equal(res.status, status, `${what}: ${res.text}`);
      assert.deepEqual(res.data, body, what);
    }
  });
});

// ===========================================================================
// 4. NoSQL operator injection
// ===========================================================================
describe('4. NoSQL operator injection', () => {
  const INJECTIONS = [
    ['{ $gt: "" }', { $gt: '' }],
    ['{ $ne: null }', { $ne: null }],
    ['{ $ne: "x" }', { $ne: 'x' }],
    ['{ $where }', { $where: 'sleep(2000) || true' }],
    ['{ $regex }', { $regex: '.*' }],
    ['{ $in }', { $in: ['Web Design', 'Development', 'SEO'] }],
    ['{ $exists }', { $exists: true }],
    ['{ $or }', { $or: [{}, { a: 1 }] }],
    ['array of one string', ['Web Design']],
    ['array of operators', [{ $gt: '' }]],
    ['empty object', {}],
    ['empty array', []],
    ['number', 12345],
    ['boolean', true],
    ['null', null],
    ['nested operator', { a: { $gt: '' } }],
    ['toString trap', { toString: 'x', valueOf: 'y' }],
  ];

  for (const field of ['name', 'email', 'service', 'date', 'time']) {
    test(`booking: an operator, array or non-string in "${field}" is refused with 400 and nothing is stored`, async () => {
      const earlier = await snapshot();
      const base = booking();
      for (const [label, value] of INJECTIONS) {
        const res = await raw('POST', '/api/appointments', { json: { ...base, [field]: value } });
        assertJsonError(res, 400, `${field} = ${label}`);
        assert.deepEqual(Object.keys(res.data.fields || {}), [field], `${field} = ${label}: exactly the bad field is reported`);
        assert.equal(typeof res.data.fields[field], 'string');
      }
      await assertUnchanged(earlier, `booking ${field} injection`);
    });
  }

  for (const field of ['name', 'email', 'message']) {
    test(`contact: an operator, array or non-string in "${field}" is refused with 400 and nothing is sent`, async () => {
      const earlier = await snapshot();
      const base = { name: 'Contact Prober', email: 'contact.prober@example.test', message: 'Hello there' };
      for (const [label, value] of INJECTIONS) {
        const res = await raw('POST', '/api/contact', { json: { ...base, [field]: value } });
        assertJsonError(res, 400, `${field} = ${label}`);
        assert.deepEqual(Object.keys(res.data.fields || {}), [field], `${field} = ${label}: exactly the bad field is reported`);
      }
      await assertUnchanged(earlier, `contact ${field} injection`);
    });
  }

  for (const field of ['name', 'email', 'service', 'date', 'time']) {
    test(`admin edit: an operator, array or non-string in "${field}" is refused with 400 and nothing changes`, async () => {
      const earlier = await snapshot();
      for (const [label, value] of INJECTIONS) {
        const res = await admin.put(`/api/appointments/${seed.id}`, { [field]: value });
        assertJsonError(res, 400, `${field} = ${label}`);
        assert.deepEqual(Object.keys(res.data.fields || {}), [field], `${field} = ${label}: exactly the bad field is reported`);
      }
      await assertUnchanged(earlier, `edit ${field} injection`);
    });
  }

  test('admin edit: update operators and unknown keys as the whole body are refused', async () => {
    const earlier = await snapshot();
    const bodies = [
      { $set: { name: 'Hacked' } },
      { $unset: { email: 1 } },
      { $where: '1' },
      { $rename: { name: 'nom' } },
      { 'name.$': 'Hacked' },
      { 'name.first': 'Hacked' },
      { reminderSentAt: '2020-01-01T00:00:00.000Z' },
      { _id: UNKNOWN_ID },
      { id: UNKNOWN_ID, __v: 99 },
      {},
      [],
      [{ name: 'Hacked' }],
    ];
    for (const body of bodies) {
      const res = await admin.put(`/api/appointments/${seed.id}`, body);
      assertJsonError(res, 400, `PUT ${JSON.stringify(body)}`);
    }
    await assertUnchanged(earlier, 'operator bodies');
  });

  test('extra fields cannot be mass-assigned when booking or editing', async () => {
    const forged = {
      _id: UNKNOWN_ID, id: UNKNOWN_ID, __v: 42, createdAt: '2000-01-01T00:00:00.000Z', updatedAt: '2000-01-01T00:00:00.000Z',
      reminderSentAt: '2020-01-01T00:00:00.000Z', reminderClaimedAt: '2020-01-01T00:00:00.000Z', reminderRetryAt: '2020-01-01T00:00:00.000Z',
      reminderAttempts: 99, reminderError: 'forged', role: 'admin', isAdmin: true, $set: { name: 'x' },
    };
    const details = booking({ name: 'Mass Assignment Booker', email: 'mass.assign@example.test' });
    const started = Date.now();
    const booked = await raw('POST', '/api/appointments', { json: { ...details, ...forged } });
    assert.equal(booked.status, 201, booked.text);
    assert.notEqual(booked.data.appointmentId, UNKNOWN_ID, 'the id is chosen by the server');
    const allowedKeys = ['__v', '_id', 'createdAt', 'date', 'email', 'name', 'reminderAttempts', 'reminderClaimedAt', 'reminderError', 'reminderRetryAt', 'reminderSentAt', 'service', 'time', 'updatedAt'];
    const check = async (label) => {
      const doc = await findAppointment(booked.data.appointmentId);
      assert.ok(doc, `${label}: the appointment exists under the server-chosen id`);
      assert.equal(await findAppointment(UNKNOWN_ID), null, `${label}: nothing exists under the forged id`);
      assert.deepEqual(Object.keys(doc).filter((k) => !allowedKeys.includes(k)), [], `${label}: no unexpected fields were stored`);
      assert.equal(doc.reminderSentAt ?? null, null, `${label}: reminderSentAt cannot be set by a visitor`);
      assert.equal(doc.reminderClaimedAt ?? null, null, `${label}: reminderClaimedAt cannot be set`);
      assert.equal(doc.reminderRetryAt ?? null, null, `${label}: reminderRetryAt cannot be set`);
      assert.equal(doc.reminderError ?? null, null, `${label}: reminderError cannot be set`);
      assert.equal(doc.reminderAttempts ?? 0, 0, `${label}: reminderAttempts cannot be set`);
      assert.ok(new Date(doc.createdAt).getTime() >= started - 5000, `${label}: createdAt cannot be back-dated`);
      assert.notEqual(doc.__v, 42, `${label}: __v cannot be set`);
      return doc;
    };
    await check('after booking');

    const edited = await admin.put(`/api/appointments/${booked.data.appointmentId}`, { name: 'Mass Assignment Edited', ...forged });
    assert.equal(edited.status, 200, edited.text);
    assert.equal(edited.data.appointment.id, booked.data.appointmentId);
    assert.equal(edited.data.appointment.reminderSentAt, null);
    assert.equal(edited.data.appointment.reminderError, null);
    const doc = await check('after editing');
    assert.equal(doc.name, 'Mass Assignment Edited');
    assert.equal(doc.email, 'mass.assign@example.test', 'fields that were not sent are untouched');
  });

  test('text that merely looks like an operator is stored as plain text', async () => {
    const names = ['{"$gt": ""}', '$where: function() { return true }', "'; db.dropDatabase(); //", 'a.b.$[].c', '__proto__', 'constructor', '$ne'];
    for (const name of names) {
      const details = booking({ name, email: 'operator.text@example.test' });
      const res = await raw('POST', '/api/appointments', { json: details });
      assert.equal(res.status, 201, `${name}: ${res.text}`);
      const doc = await findAppointment(res.data.appointmentId);
      assert.equal(doc.name, name, 'stored exactly as typed');
      assert.equal(typeof doc.name, 'string');
    }
    const list = await admin.get('/api/appointments');
    assert.equal(list.status, 200);
    for (const name of names) assert.ok(list.data.some((a) => a.name === name), `${name} is listed as text`);
    assert.ok(list.data.some((a) => a.id === seed.id && a.name === seed.name), 'the database is intact');
  });

  test('the :id parameter cannot carry an operator, a wildcard or a malformed id', async () => {
    const id = seed.id;
    const badIds = ['{"$gt":""}', '{"$ne":null}', '[object Object]', '$ne', '$gt', 'null', 'undefined', 'NaN', '0', '-1', '1', 'true', '*', '.*', '%',
      'aaaaaaaaaaaa', 'zzzzzzzzzzzzzzzzzzzzzzzz', `${id}0`, id.slice(0, 23), `${id} `, ` ${id}`, `${id}'`, `${id};`, `${id}\n`, `${id},${id}`,
      `ObjectId("${id}")`, `{"$oid":"${id}"}`, `${id}/../${id}`, '../logs', `${id}.json`, `0x${id.slice(2)}`];
    const earlier = await snapshot();
    for (const bad of badIds) {
      const p = `/api/appointments/${encodeURIComponent(bad)}`;
      const label = `id ${JSON.stringify(bad)}`;
      assertJsonError(await admin.put(p, { name: 'Renamed Through A Bad Id' }), 400, `PUT ${label}`);
      assertJsonError(await admin.del(p), 400, `DELETE ${label}`);
      assertJsonError(await raw('PUT', p, { json: { name: 'X' } }), 401, `anonymous PUT ${label}`);
      assertJsonError(await raw('DELETE', p), 401, `anonymous DELETE ${label}`);
    }
    for (const p of ['/api/appointments', '/api/appointments/', '/api/appointments/%2a', '/api/appointments/all', '/api/appointments/%E0%A4%A']) {
      const res = await admin.del(p);
      assertJsonError(res, [400, 404], `admin DELETE ${p}`);
    }
    await assertUnchanged(earlier, 'bad ids');
  });

  test('operators in a query string cannot widen the public feed or reach the admin lists', async () => {
    const ancient = { name: 'Ancient Private Person', email: 'ancient.private@example.test', service: 'SEO', date: dateInDays(-200), time: '03:33' };
    await stack.collection('appointments').insertOne({ ...ancient, createdAt: new Date(), updatedAt: new Date() });
    try {
      const baseline = await raw('GET', '/api/public-appointments');
      assert.equal(baseline.status, 200);
      assert.ok(!baseline.data.some((row) => row.date === ancient.date), 'the default window does not reach 200 days back');
      const queries = [
        'from[$gt]=&to[$lt]=zzzz', 'from[$ne]=x', 'from[$gte]=2000-01-01', 'from[]=2000-01-01', 'from=2000-01-01&from=1999-01-01',
        'from=%7B%22%24gt%22%3A%22%22%7D&to=%7B%22%24lt%22%3A%22z%22%7D', 'from=&to=', 'from=null&to=undefined', 'from=2000-01-01%00',
        'from=2000-1-1', 'from=0000-00-00&to=9999-99-99', '$where=1', "from=2000-01-01'%20OR%20'1'='1", '__proto__[from]=2000-01-01',
        'from=..%2f..%2f&to=%00', 'from=*&to=*',
      ];
      for (const qs of queries) {
        const res = await raw('GET', `/api/public-appointments?${qs}`);
        assert.ok([200, 400].includes(res.status), `?${qs}: ${res.status}`);
        if (res.status === 200) {
          assert.ok(Array.isArray(res.data), `?${qs}: an array`);
          assert.deepEqual(res.data, baseline.data, `?${qs}: an unusable range falls back to the normal window`);
        } else {
          assertJsonError(res, 400, `?${qs}`);
        }
        assert.ok(!res.text.includes('Ancient') && !res.text.includes('ancient.private'), `?${qs}: no personal data`);
      }
      const wide = await raw('GET', '/api/public-appointments?from=2000-01-01&to=2100-12-31');
      assert.equal(wide.status, 200);
      assert.ok(wide.data.some((row) => row.date === ancient.date && row.time === ancient.time), 'an explicit range does show the old slot');
      assert.ok(!wide.text.includes('Ancient') && !wide.text.includes('ancient.private'), 'but never who booked it');
      for (const row of wide.data) assert.deepEqual(Object.keys(row).sort(), ['date', 'service', 'time']);

      const list = await admin.get('/api/appointments');
      const filtered = await admin.get('/api/appointments?name[$ne]=x&$where=1&email[$regex]=.*');
      assert.deepEqual(filtered.data, list.data, 'query operators do not change the admin list');
      const logs = await admin.get('/api/logs');
      const filteredLogs = await admin.get('/api/logs?action[$ne]=create&$where=1');
      assert.deepEqual(filteredLogs.data, logs.data, 'query operators do not change the history');
    } finally {
      await stack.collection('appointments').deleteMany({ email: ancient.email });
    }
  });
});

// ===========================================================================
// 5. Prototype pollution
// ===========================================================================
const POLLUTED_PERSON = { name: 'Polluted Person', email: 'polluted@evil.test', service: 'SEO', date: dateInDays(20), time: '10:00', message: 'polluted', password: TEST_ADMIN_PASSWORD };
const POLLUTION_BODIES = [
  '{"__proto__":{"polluted":"yes","isAdmin":true,"authenticated":true,"admin":true}}',
  '{"constructor":{"prototype":{"polluted":"yes","isAdmin":true,"authenticated":true}}}',
  '{"__proto__":{"__proto__":{"polluted":"yes"}}}',
  '{"a":{"__proto__":{"polluted":"yes"}},"b":[{"__proto__":{"polluted":"yes"}}],"c":{"constructor":{"prototype":{"polluted":"yes"}}}}',
  '{"prototype":{"polluted":"yes"}}',
  '{"__proto__.polluted":"yes","constructor.prototype.polluted":"yes","__proto__[polluted]":"yes","constructor[prototype][polluted]":"yes"}',
  '[{"__proto__":{"polluted":"yes"}}]',
  `{"__proto__":${JSON.stringify(POLLUTED_PERSON)}}`,
  `{"constructor":{"prototype":${JSON.stringify(POLLUTED_PERSON)}}}`,
  `{"name":{"__proto__":${JSON.stringify(POLLUTED_PERSON)}},"email":{"__proto__":{"polluted":"yes"}}}`,
  '{"__proto__":{"status":200,"statusCode":200,"type":"entity.parse.failed","expose":true,"stack":"polluted-stack","message":"polluted-message"}}',
  '{"__proto__":{"toString":"x","valueOf":"y","hasOwnProperty":"z","then":"t","length":5}}',
  '{"__defineGetter__":"x","__lookupGetter__":"y","hasOwnProperty":"z","toString":"t","valueOf":"v","isPrototypeOf":"p"}',
];
const POLLUTION_QUERIES = [
  '__proto__[polluted]=yes',
  '__proto__.polluted=yes',
  'constructor[prototype][polluted]=yes',
  'constructor.prototype.polluted=yes',
  '__proto__=polluted&__proto__[isAdmin]=true&__proto__[authenticated]=true',
  'from[__proto__][polluted]=yes&to[constructor][prototype][polluted]=yes',
];

async function attackWithPollution(baseUrl, adminCookie, targetId) {
  const json = { 'content-type': 'application/json' };
  for (const body of POLLUTION_BODIES) {
    const label = `pollution body ${body.slice(0, 50)}`;
    for (const [method, p, cookie] of [
      ['POST', '/api/appointments'],
      ['POST', '/api/contact'],
      ['POST', '/api/login'],
      ['POST', '/api/logout'],
      ['PUT', `/api/appointments/${targetId}`, adminCookie],
      ['PUT', `/api/appointments/${targetId}`],
      ['DELETE', `/api/appointments/${UNKNOWN_ID}`, adminCookie],
    ]) {
      const res = await hit(baseUrl, method, p, { body, headers: cookie ? { ...json, cookie } : json });
      assert.ok(res.status >= 400 && res.status < 500 || (p === '/api/logout' && res.status === 200), `${label} -> ${method} ${p}: ${res.status} ${res.text.slice(0, 120)}`);
      assert.equal(issuedSession(res), null, `${label} -> ${method} ${p}: no session is handed out`);
      assert.ok(!res.text.includes('polluted'), `${label} -> ${method} ${p}: nothing polluted comes back`);
    }
  }
  for (const qs of POLLUTION_QUERIES) {
    for (const p of ['/api/public-appointments', '/api/config', '/api/health', '/api/session', '/api/appointments', '/']) {
      const res = await hit(baseUrl, 'GET', `${p}?${qs}`);
      assert.ok(res.status < 500, `GET ${p}?${qs}: ${res.status}`);
      if (p.startsWith('/api/')) assert.ok(!res.text.includes('polluted'), `GET ${p}?${qs}: nothing polluted comes back`);
    }
  }
}

// What a fresh request sees afterwards. If Object.prototype had gained "name", "email",
// "password" and so on, the empty bodies below would suddenly validate.
async function assertServerNotPolluted(baseUrl, label) {
  const emptyBooking = await hit(baseUrl, 'POST', '/api/appointments', { json: {} });
  assertJsonError(emptyBooking, 400, `${label}: empty booking`);
  assert.deepEqual(Object.keys(emptyBooking.data.fields).sort(), ['date', 'email', 'name', 'service', 'time'], `${label}: an empty booking is still missing every field`);
  const emptyContact = await hit(baseUrl, 'POST', '/api/contact', { json: {} });
  assertJsonError(emptyContact, 400, `${label}: empty contact`);
  assert.deepEqual(Object.keys(emptyContact.data.fields).sort(), ['email', 'message', 'name'], `${label}: an empty message is still missing every field`);
  const emptyLogin = await hit(baseUrl, 'POST', '/api/login', { json: {} });
  assertJsonError(emptyLogin, 401, `${label}: empty login`);
  assert.equal(issuedSession(emptyLogin), null, `${label}: an empty login gets no session`);
  const session = await hit(baseUrl, 'GET', '/api/session');
  assert.deepEqual(session.data, { authenticated: false }, `${label}: a stranger is still a stranger`);
  assertJsonError(await hit(baseUrl, 'GET', '/api/appointments'), 401, `${label}: admin list`);
  const config = await hit(baseUrl, 'GET', '/api/config');
  assert.deepEqual(Object.keys(config.data).sort(), ['appointmentMinutes', 'lastBookableDate', 'services', 'timezone', 'timezoneLabel', 'today'], `${label}: /api/config is unchanged`);
  assertJsonError(await hit(baseUrl, 'POST', '/api/appointments', { body: '{"oops', headers: { 'content-type': 'application/json' } }), 400, `${label}: malformed JSON`);
  assertJsonError(await hit(baseUrl, 'GET', '/api/nope'), 404, `${label}: unknown route`);
  const health = await hit(baseUrl, 'GET', '/api/health');
  assert.equal(health.status, 200, `${label}: health`);
  assert.deepEqual(health.data, { status: 'ok' }, `${label}: health body`);
}

describe('5. prototype pollution', () => {
  test('__proto__ and constructor.prototype payloads are harmless to the running server', async () => {
    const earlier = await snapshot();
    await attackWithPollution(stack.baseUrl, `admin_session=${adminToken}`, seed.id);
    await assertUnchanged(earlier, 'pollution attempts');
    await assertServerNotPolluted(stack.baseUrl, 'after pollution attempts');
    assert.equal(await stack.collection('appointments').countDocuments({ $or: [{ name: 'Polluted Person' }, { email: 'polluted@evil.test' }] }), 0);
    assert.deepEqual((await admin.get('/api/session')).data, { authenticated: true }, 'the real admin is still logged in');
  });

  test('a valid booking that also carries pollution keys stores only the real fields, and the server still works', async () => {
    const details = booking({ name: 'Proto Booker', email: 'proto.booker@example.test' });
    const body = `{"__proto__":{"polluted":"yes","reminderSentAt":"2020-01-01T00:00:00.000Z"},"constructor":{"prototype":{"polluted":"yes"}},${JSON.stringify(details).slice(1)}`;
    const res = await raw('POST', '/api/appointments', { body, headers: { 'content-type': 'application/json' } });
    assert.ok([201, 400].includes(res.status), `${res.status} ${res.text}`);
    if (res.status === 201) {
      const doc = await findAppointment(res.data.appointmentId);
      assert.equal(doc.name, 'Proto Booker');
      assert.equal(doc.polluted, undefined);
      assert.equal(doc.reminderSentAt ?? null, null);
      assert.ok(!Object.keys(doc).some((k) => /proto|constructor|polluted/i.test(k)), 'no pollution key was stored');
    }
    await assertServerNotPolluted(stack.baseUrl, 'after a booking with pollution keys');

    // ...and ordinary work still succeeds afterwards.
    const normal = booking({ name: 'After Pollution', email: 'after.pollution@example.test' });
    const booked = await raw('POST', '/api/appointments', { json: normal });
    assert.equal(booked.status, 201, booked.text);
    const list = await admin.get('/api/appointments');
    assert.ok(list.data.some((a) => a.id === booked.data.appointmentId && a.name === 'After Pollution'));
    const removed = await admin.del(`/api/appointments/${booked.data.appointmentId}`);
    assert.equal(removed.status, 200, removed.text);
  });

  describe('checked from inside the server process', () => {
    let server;
    let baseUrl;
    let ownNamesBefore;

    before(async () => {
      // The rig's in-process mode: test settings first, then the app's modules.
      const envBefore = new Set(Object.keys(process.env));
      applyTestEnv({ mongoUri: stack.mongo.uri('security_inprocess'), smtpPort: stack.mail.port, extra: { LOGIN_MAX_ATTEMPTS: '100000' } });
      for (const key of Object.keys(process.env)) {
        if (!envBefore.has(key) && process.env[key] === 'undefined') delete process.env[key];
      }
      ownNamesBefore = Object.getOwnPropertyNames(Object.prototype).sort();
      const { connectDB } = await import('../db.js');
      const { createApp } = await import('../app.js');
      await connectDB(process.env.MONGO_URI);
      server = createApp().listen(0, '127.0.0.1');
      await once(server, 'listening');
      baseUrl = `http://127.0.0.1:${server.address().port}`;
    });

    after(async () => {
      if (server) {
        server.closeAllConnections?.();
        await new Promise((resolve) => server.close(resolve));
      }
      await mongoose.connection.close().catch(() => {});
    });

    test('after every pollution payload, ({}).polluted is undefined and Object.prototype is untouched', async () => {
      const inAdmin = browser(baseUrl);
      assert.equal((await inAdmin.login()).status, 200);
      const target = await hit(baseUrl, 'POST', '/api/appointments', { json: booking({ name: 'In Process Target', email: 'inprocess@example.test' }) });
      assert.equal(target.status, 201, target.text);

      await attackWithPollution(baseUrl, `admin_session=${inAdmin.jar.get('admin_session')}`, target.data.appointmentId);

      assert.equal(({}).polluted, undefined, '({}).polluted');
      assert.equal(Object.prototype.polluted, undefined, 'Object.prototype.polluted');
      assert.equal([].polluted, undefined, '[].polluted');
      assert.equal((() => {}).polluted, undefined, 'function.polluted');
      for (const key of ['polluted', 'isAdmin', 'authenticated', 'admin', 'name', 'email', 'service', 'date', 'time', 'message', 'password', 'status', 'statusCode', 'expose', 'reminderSentAt']) {
        assert.ok(!(key in {}), `a fresh object must not have "${key}"`);
      }
      assert.deepEqual(Object.getOwnPropertyNames(Object.prototype).sort(), ownNamesBefore, 'Object.prototype has exactly the properties it started with');
      assert.equal(typeof ({}).toString, 'function', 'Object.prototype.toString is still a function');
      assert.equal(typeof ({}).hasOwnProperty, 'function');
      const enumerable = [];
      for (const key in {}) enumerable.push(key); // eslint-disable-line guard-for-in
      assert.deepEqual(enumerable, [], 'nothing enumerable was added to Object.prototype');

      await assertServerNotPolluted(baseUrl, 'in-process');
      const list = await inAdmin.get('/api/appointments');
      assert.equal(list.status, 200);
      assert.deepEqual(list.data.map((a) => a.name), ['In Process Target'], 'the stored appointment is intact and nothing else was created');
    });
  });
});

// ===========================================================================
// 6. Injection through the emails the app sends (instance B records the SMTP envelope)
// ===========================================================================
describe('6. email content and recipients', () => {
  const onSecond = (method, p, options) => hit(second.baseUrl, method, p, options);

  test('markup in a name is stored as text and arrives escaped in the confirmation email', async () => {
    const plain = booking({ name: 'Plain Baseline', email: 'plain.baseline@example.test' });
    const baseline = await mailedBy(() => onSecond('POST', '/api/appointments', { json: plain }));
    assert.equal(baseline.res.status, 201, baseline.res.text);
    assert.equal(baseline.res.data.emailSent, true);
    assert.equal(baseline.sent.length, 1);
    assertCleanDelivery(baseline.sent[0], { rcpt: plain.email, label: 'baseline' });
    assert.match(baseline.sent[0].subject, /Confirmed/);
    const baseHtml = baseline.sent[0].html;
    assert.ok(htmlText(baseHtml).includes('Plain Baseline'));

    const names = [
      '<script>alert(1)</script>',
      '<img src=x onerror=alert(1)>',
      '"><svg/onload=alert(1)>',
      "';alert(String.fromCharCode(88,83,83))//",
      '<b>bold</b> & <i>italic</i>',
      '</h2><a href="https://evil.example">click here</a>',
      '<style>*{display:none}</style>',
      '<iframe src="https://evil.example"></iframe>',
      '{{7*7}} ${7*7} <%= 7*7 %> #{7*7}',
      '&lt;already&gt; &amp; escaped &#60;b&#62;',
      '<!-- comment --> <![CDATA[x]]>',
      'O\'Brien "Quote" <Mc&Tavish>',
    ];
    let n = 0;
    for (const name of names) {
      n += 1;
      const details = booking({ name, email: `markup${n}@example.test` });
      const { res, sent } = await mailedBy(() => onSecond('POST', '/api/appointments', { json: details }));
      assert.equal(res.status, 201, `${name}: ${res.text}`);
      assert.equal(sent.length, 1, `${name}: exactly one email`);
      const mail = sent[0];
      assertCleanDelivery(mail, { rcpt: details.email, label: name });
      assert.deepEqual(htmlTags(mail.html), htmlTags(baseHtml), `${name}: the name added no HTML elements to the email`);
      assert.equal(count(mail.html, '<'), count(baseHtml, '<'), `${name}: no extra "<" in the HTML part`);
      assert.equal(count(mail.html, '>'), count(baseHtml, '>'), `${name}: no extra ">" in the HTML part`);
      assert.ok(htmlText(mail.html).includes(name), `${name}: the reader sees exactly what was typed`);
      assert.ok(mail.text.includes(name), `${name}: the plain-text part carries the name as typed`);

      const doc = await findAppointment(res.data.appointmentId);
      assert.equal(doc.name, name, `${name}: stored as plain text`);
    }
    const list = await admin.get('/api/appointments');
    assert.match(String(header(list, 'content-type')), /^application\/json/i, 'the admin list is JSON, never HTML');
    for (const name of names) assert.ok(list.data.some((a) => a.name === name), `${name} is returned as the same text`);
    const logs = await admin.get('/api/logs');
    assert.match(String(header(logs, 'content-type')), /^application\/json/i);
    assert.ok(logs.data.some((l) => l.details.includes('<script>alert(1)</script>')), 'the history keeps the text as typed');
  });

  const RECIPIENT_ATTACK_NAMES = [
    'Eve, attacker@evil.test',
    'Eve <attacker@evil.test>',
    '"Eve" <attacker@evil.test>, victim2@evil.test',
    'attacker@evil.test',
    'Eve" <attacker@evil.test>, "x',
    'Eve\\" <attacker@evil.test>',
    'Eve (comment) <attacker@evil.test>',
    'Group: attacker@evil.test;',
    'Eve\r\nBcc: attacker@evil.test',
    'Eve\nCc: attacker@evil.test',
    'Eve\rTo: attacker@evil.test',
    'Eve\r\n\r\nInjected body',
    'Eve\r\nSubject: Injected subject',
    'Eve\r\nContent-Type: text/html\r\n\r\n<script>alert(1)</script>',
    'Eve\r\n.\r\nMAIL FROM:<attacker@evil.test>',
    'Eve\u2028Bcc: attacker@evil.test',
    'Eve\u2029Bcc: attacker@evil.test',
    'Eve\tBcc: attacker@evil.test',
    'Eve%0d%0aBcc: attacker@evil.test',
    'Eve\\r\\nBcc: attacker@evil.test',
    '=?utf-8?B?QmNjOiBhdHRhY2tlckBldmlsLnRlc3Q=?=',
  ];

  test('a name can never add a recipient or a header to the confirmation email', async () => {
    let n = 0;
    for (const name of RECIPIENT_ATTACK_NAMES) {
      n += 1;
      const label = `name ${JSON.stringify(name)}`;
      const details = booking({ name, email: `name.attack${n}@example.test` });
      const earlier = await snapshot();
      const { res, sent } = await mailedBy(() => onSecond('POST', '/api/appointments', { json: details }));
      assert.ok([201, 400].includes(res.status), `${label}: ${res.status} ${res.text}`);
      if (res.status === 400) {
        assert.equal(sent.length, 0, `${label}: refused, so no email`);
        await assertUnchanged(earlier, label);
      } else {
        assert.equal(sent.length, 1, `${label}: exactly one email`);
        assertCleanDelivery(sent[0], { rcpt: details.email, label });
        const doc = await findAppointment(res.data.appointmentId);
        assert.ok(!/[\r\n]/.test(doc.name), `${label}: no line break is stored in a name`);
      }
    }
  });

  test('an email field that names more than one mailbox is refused', async () => {
    const emails = [
      'victim@example.test, attacker@evil.test',
      'victim@example.test,attacker@evil.test',
      'victim@example.test; attacker@evil.test',
      'victim@example.test attacker@evil.test',
      'victim@example.test\tattacker@evil.test',
      'victim@example.test\nattacker@evil.test',
      'victim@example.test\r\nBcc: attacker@evil.test',
      'victim@example.test\r\nCc: attacker@evil.test',
      'victim@example.test\nTo: attacker@evil.test',
      'victim@example.test%0d%0aBcc:attacker@evil.test',
      'victim@example.test%0ABcc:attacker@evil.test',
      'victim@example.test\u2028Bcc: attacker@evil.test',
      'victim@example.test\u0085Bcc: attacker@evil.test',
      'victim@example.test\u0000,attacker@evil.test',
      '<attacker@evil.test>',
      'Victim <victim@example.test>',
      'Victim <victim@example.test>, Attacker <attacker@evil.test>',
      '"victim@example.test,attacker"@evil.test',
      'victim@example.test>,<attacker@evil.test',
      'attacker@evil.test(victim@example.test)',
      'group: victim@example.test, attacker@evil.test;',
      'victim@example.test@evil.test',
      'victim@@example.test',
      '@evil.test',
      'attacker@',
    ];
    const earlier = await snapshot();
    for (const email of emails) {
      const label = `email ${JSON.stringify(email)}`;
      const viaBooking = await mailedBy(() => onSecond('POST', '/api/appointments', { json: booking({ name: 'Multi Recipient', email }) }));
      assertJsonError(viaBooking.res, 400, `booking ${label}`);
      assert.equal(typeof viaBooking.res.data.fields?.email, 'string', `booking ${label}: the email field is blamed`);
      assert.equal(viaBooking.sent.length, 0, `booking ${label}: no email`);
      const viaContact = await mailedBy(() => onSecond('POST', '/api/contact', { json: { name: 'Multi Recipient', email, message: 'Hello' } }));
      assertJsonError(viaContact.res, 400, `contact ${label}`);
      assert.equal(viaContact.sent.length, 0, `contact ${label}: no email`);
    }
    await assertUnchanged(earlier, 'multi-recipient emails');
  });

  test('surrounding whitespace on an address is harmless: refused, or delivered to exactly that one mailbox', async () => {
    for (const [typed, clean] of [['trailing.newline@example.test\r\n', 'trailing.newline@example.test'], ['  padded@example.test  ', 'padded@example.test'], ['\ttabbed@example.test\n\n', 'tabbed@example.test']]) {
      const label = `email ${JSON.stringify(typed)}`;
      const { res, sent } = await mailedBy(() => onSecond('POST', '/api/appointments', { json: booking({ name: 'Whitespace Address', email: typed }) }));
      assert.ok([201, 400].includes(res.status), `${label}: ${res.status}`);
      if (res.status === 201) {
        assert.equal(sent.length, 1, label);
        assertCleanDelivery(sent[0], { rcpt: clean, label });
        assert.equal((await findAppointment(res.data.appointmentId)).email, clean, `${label}: stored without the whitespace`);
      } else {
        assert.equal(sent.length, 0, label);
      }
    }
  });

  test('an address containing control characters is refused by the booking form and the contact form', async () => {
    const accepted = [];
    for (const char of ['\u0000', '\u0001', '\u0007', '\u0008', '\u001b', '\u001f', '\u007f']) {
      const code = `U+${char.charCodeAt(0).toString(16).padStart(4, '0').toUpperCase()}`;
      const email = `vic${char}tim@example.test`;
      const viaBooking = await mailedBy(() => onSecond('POST', '/api/appointments', { json: booking({ name: 'Control Char Address', email }) }));
      if (viaBooking.res.status !== 400) {
        accepted.push(`booking with ${code} in the address -> ${viaBooking.res.status} ${viaBooking.res.text} (emails sent: ${viaBooking.sent.length})`);
      }
      const viaContact = await mailedBy(() => onSecond('POST', '/api/contact', { json: { name: 'Control Char Address', email, message: 'Hello' } }));
      if (viaContact.res.status !== 400) {
        accepted.push(`contact with ${code} in the address -> ${viaContact.res.status} ${viaContact.res.text} (Reply-To delivered: ${JSON.stringify(viaContact.sent.map((d) => d.replyTo))})`);
      }
    }
    assert.deepEqual(accepted, [], 'an address with a control character does not look like an email address and must get 400');
  });

  test('invisible characters that disguise an address or a name are refused by both forms', async () => {
    const code = (char) => `U+${char.codePointAt(0).toString(16).padStart(4, '0').toUpperCase()}`;
    const inEmail = ['\u0080', '\u0085', '\u009b', '\u00a0', '\u00ad', '\u200b', '\u200c', '\u200d', '\u200e', '\u202e', '\u2028', '\u2060', '\u2066', '\u3000', '\ufeff', '\u{e0041}',
      '\u034f', '\u061c', '\u115f', '\u2800', '\u3164', '\ufe0f', '\uffa0'];
    const inName = ['\u061c', '\u2060', '\u200b', '\u200e', '\u200f', '\u202a', '\u202b', '\u202c', '\u202d', '\u202e', '\u2066', '\u2067', '\u2068', '\u2069'];
    const cases = [
      ...inEmail.map((char) => ['email', `an address with ${code(char)}`, { name: 'Disguised Address', email: `vic${char}tim@example.test` }]),
      ...inName.map((char) => ['name', `a name with ${code(char)}`, { name: `Eve${char}Mallory`, email: 'disguised.name@example.test' }]),
      ...['\u200d', '\u00ad\u2060', ' \u200c ', '\u0301', '\u3164', '\u115f\u1160', '\uffa0', '\u2800'].map((name) => ['name', `a name of nothing visible (${code(name)})`, { name, email: 'disguised.name@example.test' }]),
    ];
    const earlier = await snapshot();
    const accepted = [];
    for (const [field, label, person] of cases) {
      for (const [p, json] of [['/api/appointments', booking(person)], ['/api/contact', { ...person, message: 'Hello' }]]) {
        const res = await onSecond('POST', p, { json });
        if (res.status !== 400 || typeof res.data?.fields?.[field] !== 'string') accepted.push(`${p}: ${label} -> ${res.status} ${res.text}`);
      }
    }
    assert.deepEqual(accepted, [], 'every one of these must get 400 and name the field');
    await assertUnchanged(earlier, 'invisible characters');

    // The zero-width no-break space counts as white space, like a tab: refused, or replaced by a plain space.
    const bom = await onSecond('POST', '/api/appointments', { json: booking({ name: 'Eve\ufeffMallory', email: 'disguised.name@example.test' }) });
    assert.ok([201, 400].includes(bom.status), `a name with U+FEFF: ${bom.status} ${bom.text}`);
    if (bom.status === 201) assert.equal((await findAppointment(bom.data.appointmentId)).name, 'Eve Mallory', 'U+FEFF is never stored in a name');
  });

  test('contact form: a name can never add a recipient, a header or a second Reply-To', async () => {
    let n = 0;
    for (const name of RECIPIENT_ATTACK_NAMES) {
      n += 1;
      const label = `contact name ${JSON.stringify(name)}`;
      const email = `contact.name${n}@example.test`;
      const { res, sent } = await mailedBy(() => onSecond('POST', '/api/contact', { json: { name, email, message: 'Hello from the contact form' } }));
      assert.ok([200, 400].includes(res.status), `${label}: ${res.status} ${res.text}`);
      if (res.status === 400) {
        assertJsonError(res, 400, label);
        assert.equal(sent.length, 0, `${label}: refused, so no email`);
      } else {
        assert.equal(sent.length, 1, `${label}: exactly one email`);
        assertCleanDelivery(sent[0], { rcpt: TEST_OWNER_INBOX, replyTo: [email], label });
        assert.ok(sent[0].text.includes('Hello from the contact form'), `${label}: the message arrived`);
      }
    }
  });

  test('contact form: CR/LF header injection through the email field is refused', async () => {
    const emails = [
      'visitor@example.test\r\nBcc: attacker@evil.test',
      'visitor@example.test\nBcc: attacker@evil.test',
      'visitor@example.test\rBcc: attacker@evil.test',
      'visitor@example.test\r\nReply-To: attacker@evil.test',
      'visitor@example.test\r\n\r\nNew body',
      'visitor@example.test\r\nSubject: Hacked',
      'visitor\r\n@example.test',
      'visitor@example\r\n.test',
      'visitor@example.test%0d%0aBcc:attacker@evil.test',
      'visitor@example.test\\r\\nBcc: attacker@evil.test',
    ];
    const earlier = await snapshot();
    for (const email of emails) {
      const label = `contact email ${JSON.stringify(email)}`;
      const { res, sent } = await mailedBy(() => onSecond('POST', '/api/contact', { json: { name: 'Header Injector', email, message: 'Hello' } }));
      assertJsonError(res, 400, label);
      assert.equal(typeof res.data.fields?.email, 'string', `${label}: the email field is blamed`);
      assert.equal(sent.length, 0, `${label}: nothing is sent`);
    }
    await assertUnchanged(earlier, 'contact header injection');
  });

  test('contact form: markup in the name and message is escaped in the email', async () => {
    const plain = await mailedBy(() => onSecond('POST', '/api/contact', { json: { name: 'Plain Sender', email: 'plain.sender@example.test', message: 'Plain message' } }));
    assert.equal(plain.res.status, 200, plain.res.text);
    assert.equal(plain.sent.length, 1);
    const baseHtml = plain.sent[0].html;

    const name = '<img src=x onerror=alert(1)>';
    const message = '<script>alert(document.cookie)</script>\n<a href="https://evil.example">win a prize</a> & more\n</p><h1>Injected</h1>';
    const { res, sent } = await mailedBy(() => onSecond('POST', '/api/contact', { json: { name, email: 'markup.sender@example.test', message } }));
    assert.equal(res.status, 200, res.text);
    assert.deepEqual(res.data, { success: true });
    assert.equal(sent.length, 1);
    const mail = sent[0];
    assertCleanDelivery(mail, { rcpt: TEST_OWNER_INBOX, replyTo: ['markup.sender@example.test'], label: 'contact markup' });
    assert.deepEqual(htmlTags(mail.html), htmlTags(baseHtml), 'the visitor added no HTML elements');
    assert.equal(count(mail.html, '<'), count(baseHtml, '<'));
    assert.equal(count(mail.html, '>'), count(baseHtml, '>'));
    assert.ok(htmlText(mail.html).includes('<script>alert(document.cookie)</script>'), 'the reader sees the text as typed');
    assert.ok(htmlText(mail.html).includes(name));
    assert.ok(mail.text.includes(message.split('\n')[0]));
  });

  test('contact form: a message cannot smuggle a second email through the SMTP conversation', async () => {
    let n = 0;
    for (const sep of ['\r\n.\r\n', '\n.\n', '\r.\r', '\n.\r\n', '\r\n.\n']) {
      n += 1;
      const label = `separator ${JSON.stringify(sep)}`;
      const email = `smuggler${n}@example.test`;
      const message = `hello${sep}MAIL FROM:<attacker@evil.test>\r\nRCPT TO:<victim@evil.test>\r\nDATA\r\nFrom: attacker@evil.test\r\nTo: victim@evil.test\r\nSubject: smuggled\r\n\r\nsmuggled body${sep}QUIT`;
      const start = sink.deliveries.length;
      const res = await onSecond('POST', '/api/contact', { json: { name: 'Smuggler', email, message } });
      assert.equal(res.status, 200, `${label}: ${res.text}`);
      await sleep(150); // a smuggled message would arrive just after the real one
      const sent = sink.deliveries.slice(start);
      assert.equal(sent.length, 1, `${label}: exactly one message reached the mail server`);
      assertCleanDelivery(sent[0], { rcpt: TEST_OWNER_INBOX, replyTo: [email], label });
      assert.ok(sent[0].text.includes('smuggled body'), `${label}: the attack text arrived as harmless message text`);
      assert.notEqual(sent[0].subject, 'smuggled', label);
    }
  });

  test('C1 control characters (U+0080-U+009F) in a name are refused like other control characters', async () => {
    const accepted = [];
    for (const char of ['\u0085', '\u009b', '\u0080', '\u009f']) {
      const code = `U+${char.charCodeAt(0).toString(16).padStart(4, '0').toUpperCase()}`;
      const name = `Eve${char}Bcc: x`;
      const viaBooking = await onSecond('POST', '/api/appointments', { json: booking({ name, email: 'c1.name@example.test' }) });
      if (viaBooking.status !== 400) accepted.push(`booking name with ${code} -> ${viaBooking.status}`);
      const viaContact = await onSecond('POST', '/api/contact', { json: { name, email: 'c1.name@example.test', message: 'Hello' } });
      if (viaContact.status !== 400) accepted.push(`contact name with ${code} -> ${viaContact.status}`);
    }
    assert.deepEqual(accepted, [], 'control characters in a name must get 400');
  });

  test('C0 control characters in a name are refused and nothing is sent', async () => {
    const earlier = await snapshot();
    for (const char of ['\u0000', '\u0001', '\u0007', '\u0008', '\u001b', '\u001f', '\u007f']) {
      const label = `U+${char.charCodeAt(0).toString(16).padStart(4, '0')}`;
      const viaBooking = await mailedBy(() => onSecond('POST', '/api/appointments', { json: booking({ name: `Eve${char}Mallory`, email: 'c0.name@example.test' }) }));
      assertJsonError(viaBooking.res, 400, `booking name with ${label}`);
      assert.equal(typeof viaBooking.res.data.fields?.name, 'string');
      const viaContact = await mailedBy(() => onSecond('POST', '/api/contact', { json: { name: `Eve${char}Mallory`, email: 'c0.name@example.test', message: 'Hello' } }));
      assertJsonError(viaContact.res, 400, `contact name with ${label}`);
      const badMessage = await mailedBy(() => onSecond('POST', '/api/contact', { json: { name: 'Eve Mallory', email: 'c0.name@example.test', message: `Hello${char}there` } }));
      assertJsonError(badMessage.res, 400, `contact message with ${label}`);
      assert.equal(viaBooking.sent.length + viaContact.sent.length + badMessage.sent.length, 0, `${label}: nothing is sent`);
    }
    await assertUnchanged(earlier, 'control characters');
  });
});

// ===========================================================================
// 7. Cross-site requests
// ===========================================================================
describe('7. cross-site requests', () => {
  // One request for every /api route that changes something, as [method, path, options].
  const changingRequests = (cookie) => [
    ['POST', '/api/appointments', { json: booking({ name: 'Cross Site Booking', email: 'csrf@evil.test' }) }],
    ['POST', '/api/appointments/', { json: booking({ name: 'Cross Site Booking', email: 'csrf@evil.test' }) }],
    ['POST', '/API/Appointments', { json: booking({ name: 'Cross Site Booking', email: 'csrf@evil.test' }) }],
    ['POST', '/api/contact', { json: { name: 'Cross Site', email: 'csrf@evil.test', message: 'spam' } }],
    ['POST', '/Api/Contact', { json: { name: 'Cross Site', email: 'csrf@evil.test', message: 'spam' } }],
    ['POST', '/api/login', { json: { password: TEST_ADMIN_PASSWORD } }],
    ['POST', '/api/logout', { headers: { cookie } }],
    ['PUT', `/api/appointments/${seed.id}`, { headers: { cookie }, json: { name: 'Changed From Another Site' } }],
    ['DELETE', `/api/appointments/${seed.id}`, { headers: { cookie } }],
    ['PATCH', `/api/appointments/${seed.id}`, { headers: { cookie }, json: { name: 'Changed From Another Site' } }],
    ['DELETE', '/api/appointments', { headers: { cookie } }],
    ['DELETE', '/api/logs', { headers: { cookie } }],
    ['POST', '/api/does-not-exist', { json: {} }],
  ];

  test('every state-changing /api route refuses a foreign Origin with 403 and nothing happens', async () => {
    const victim = browser();
    assert.equal((await victim.login()).status, 200);
    const cookie = `admin_session=${victim.jar.get('admin_session')}`;
    const earlier = await snapshot();
    for (const origin of [EVIL_ORIGIN, 'http://evil.example', 'null']) {
      for (const [method, p, options] of changingRequests(cookie)) {
        const label = `${method} ${p} from Origin ${origin}`;
        const res = await raw(method, p, { ...options, headers: { ...(options.headers || {}), origin } });
        assertJsonError(res, 403, label);
        assert.deepEqual(setCookies(res), [], `${label}: no cookie is set or cleared`);
        assert.equal(header(res, 'access-control-allow-origin'), null, `${label}: no CORS approval`);
      }
    }
    await assertUnchanged(earlier, 'cross-site attempts', { sessions: true });
    assert.deepEqual((await victim.get('/api/session')).data, { authenticated: true }, 'the admin was not logged out by another site');
    assert.equal((await victim.post('/api/logout')).status, 200);
  });

  test('Sec-Fetch-Site: "cross-site", "same-site" or anything unknown is refused with 403, even with the right Origin', async () => {
    const victim = browser();
    assert.equal((await victim.login()).status, 200);
    const cookie = `admin_session=${victim.jar.get('admin_session')}`;
    const earlier = await snapshot();
    const refused = async (method, p, options, site, origin) => {
      const label = `${method} ${p} with Sec-Fetch-Site ${JSON.stringify(site)} and Origin ${origin}`;
      const headers = { ...(options.headers || {}), 'sec-fetch-site': site, ...(origin ? { origin } : {}) };
      const res = await raw(method, p, { ...options, headers });
      assertJsonError(res, 403, label);
      assert.deepEqual(setCookies(res), [], `${label}: no cookie is set or cleared`);
      assert.equal(header(res, 'access-control-allow-origin'), null, `${label}: no CORS approval`);
    };
    for (const site of ['cross-site', 'same-site']) {
      for (const origin of [undefined, stack.baseUrl, EVIL_ORIGIN]) {
        for (const [method, p, options] of changingRequests(cookie)) await refused(method, p, options, site, origin);
      }
    }
    // Values no browser sends, near misses of the accepted ones, and the header sent twice.
    const odd = ['same-origin, cross-site', 'cross-site, same-origin', 'same-origin,none', 'SAME-ORIGIN', 'Same-Origin', 'NONE', '"same-origin"', 'same-origin;v=1',
      'same origin', 'same_origin', 'sameorigin', 'same-origins', 'xsame-origin', 'null', 'undefined', 'true', '1', '*', '?1', ['same-origin', 'cross-site'], ['cross-site', 'none']];
    for (const site of odd) {
      for (const origin of [undefined, stack.baseUrl]) {
        await refused('POST', '/api/appointments', { json: booking({ name: 'Cross Site Booking', email: 'csrf@evil.test' }) }, site, origin);
        await refused('DELETE', `/api/appointments/${seed.id}`, { headers: { cookie } }, site, origin);
      }
    }
    await refused('DELETE', `/api/appointments/${seed.id}`, { headers: { cookie } }, '', EVIL_ORIGIN);
    // A proxy header that agrees with the Origin does not outweigh what the browser says.
    await refused('POST', '/api/contact', { json: { name: 'Cross Site', email: 'csrf@evil.test', message: 'spam' }, headers: { 'x-forwarded-host': 'evil.example' } }, 'cross-site', EVIL_ORIGIN);
    await assertUnchanged(earlier, 'Sec-Fetch-Site attempts', { sessions: true });
    assert.deepEqual((await victim.get('/api/session')).data, { authenticated: true }, 'the admin was not logged out by another site');
    assert.equal((await victim.post('/api/logout')).status, 200);
  });

  test('Sec-Fetch-Site: "same-origin" and "none" are accepted on every state-changing route, also when a proxy has changed the Host', async () => {
    for (const site of ['same-origin', 'none']) {
      // The browser's own word counts: behind a proxy that rewrites Host, the Origin no longer matches it.
      for (const origin of [stack.baseUrl, 'https://booking.example.test', undefined]) {
        const headers = { 'sec-fetch-site': site, ...(origin ? { origin } : {}) };
        const label = `Sec-Fetch-Site ${site}, Origin ${origin}`;
        const booked = await raw('POST', '/api/appointments', { json: booking({ name: 'Fetch Site Booker', email: 'fetch.site@example.test' }), headers });
        assert.equal(booked.status, 201, `${label}: ${booked.text}`);
        const contact = await raw('POST', '/api/contact', { json: { name: 'Fetch Site', email: 'fetch.site@example.test', message: 'Hello' }, headers });
        assert.equal(contact.status, 200, `${label}: ${contact.text}`);
        const login = await raw('POST', '/api/login', { json: { password: TEST_ADMIN_PASSWORD }, headers });
        assert.equal(login.status, 200, `${label}: ${login.text}`);
        const asAdmin = { ...headers, cookie: `admin_session=${issuedSession(login)}` };
        const edited = await raw('PUT', `/api/appointments/${booked.data.appointmentId}`, { json: { name: 'Fetch Site Edited' }, headers: asAdmin });
        assert.equal(edited.status, 200, `${label}: ${edited.text}`);
        const removed = await raw('DELETE', `/api/appointments/${booked.data.appointmentId}`, { headers: asAdmin });
        assert.equal(removed.status, 200, `${label}: ${removed.text}`);
        const logout = await raw('POST', '/api/logout', { headers: asAdmin });
        assert.equal(logout.status, 200, `${label}: ${logout.text}`);
        // It is not a way past the login.
        assertJsonError(await raw('DELETE', `/api/appointments/${seed.id}`, { headers }), 401, `${label}: without a session`);
      }
    }
  });

  test('Sec-Fetch-Site does not get in the way of a visitor who follows a link from another site', async () => {
    for (const site of ['cross-site', 'same-site', 'none', 'same-origin']) {
      for (const p of ['/', '/login.html', '/style.css', '/api/health', '/api/config', '/api/public-appointments', '/api/session']) {
        for (const method of ['GET', 'HEAD']) {
          const res = await raw(method, p, { headers: { 'sec-fetch-site': site, 'sec-fetch-mode': 'navigate' } });
          assert.equal(res.status, 200, `${method} ${p} with Sec-Fetch-Site ${site}`);
          assert.equal(header(res, 'access-control-allow-origin'), null, `${method} ${p}: no CORS approval`);
        }
      }
    }
  });

  test('look-alike, multiple and malformed Origin values are refused', async () => {
    const own = new URL(stack.baseUrl);
    const host = own.host; // 127.0.0.1:port
    const otherPort = Number(own.port) === 65535 ? 65534 : Number(own.port) + 1;
    const origins = [
      `http://evil.example:${own.port}`,
      `http://${host}.evil.example`,
      `http://evil.example/${host}`,
      `http://${host}@evil.example`,
      `http://evil.example#${host}`,
      `http://evil.example?${host}`,
      `http://evil.example\\@${host}`,
      `http://127.0.0.1:${otherPort}`,
      'http://127.0.0.1',
      `http://localhost:${own.port}`,
      `http://[::1]:${own.port}`,
      `http://0.0.0.0:${own.port}`,
      `http://evil-127.0.0.1:${own.port}`,
      'null',
      'evil',
      'evil.example',
      '//evil.example',
      'https://',
      'http://',
      '://',
      'undefined',
      host,
      `//${host}`,
      'javascript:alert(1)',
      'file:///etc/passwd',
      'data:text/html,x',
      'about:blank',
      'chrome-extension://abcdefghijklmnop',
      [stack.baseUrl, EVIL_ORIGIN],
      [EVIL_ORIGIN, stack.baseUrl],
    ];
    const earlier = await snapshot();
    for (const origin of origins) {
      const label = `Origin ${JSON.stringify(origin)}`;
      const booked = await raw('POST', '/api/appointments', { json: booking({ name: 'Look Alike Origin', email: 'lookalike@evil.test' }), headers: { origin } });
      assertJsonError(booked, 403, `${label} -> booking`);
      const removed = await raw('DELETE', `/api/appointments/${seed.id}`, { headers: { origin, cookie: `admin_session=${adminToken}` } });
      assertJsonError(removed, 403, `${label} -> delete`);
    }
    // A proxy host that does not match the Origin does not help either.
    for (const forwarded of ['booking.example.test', 'booking.example.test, evil.example', host]) {
      const res = await raw('POST', '/api/appointments', { json: booking({ name: 'Wrong Forwarded Host', email: 'fwd@evil.test' }), headers: { origin: EVIL_ORIGIN, 'x-forwarded-host': forwarded } });
      assertJsonError(res, 403, `Origin evil + X-Forwarded-Host ${forwarded}`);
    }
    await assertUnchanged(earlier, 'look-alike origins');
  });

  test('the site\'s own Origin is accepted on every state-changing route', async () => {
    const origin = stack.baseUrl;
    const details = booking({ name: 'Same Origin Booker', email: 'same.origin@example.test' });
    const booked = await raw('POST', '/api/appointments', { json: details, headers: { origin } });
    assert.equal(booked.status, 201, booked.text);
    const contact = await raw('POST', '/api/contact', { json: { name: 'Same Origin', email: 'same.origin@example.test', message: 'Hello' }, headers: { origin } });
    assert.equal(contact.status, 200, contact.text);
    const login = await raw('POST', '/api/login', { json: { password: TEST_ADMIN_PASSWORD }, headers: { origin } });
    assert.equal(login.status, 200, login.text);
    const cookie = `admin_session=${issuedSession(login)}`;
    const edited = await raw('PUT', `/api/appointments/${booked.data.appointmentId}`, { json: { name: 'Same Origin Edited' }, headers: { origin, cookie } });
    assert.equal(edited.status, 200, edited.text);
    assert.equal(edited.data.appointment.name, 'Same Origin Edited');
    const removed = await raw('DELETE', `/api/appointments/${booked.data.appointmentId}`, { headers: { origin, cookie } });
    assert.equal(removed.status, 200, removed.text);
    const logout = await raw('POST', '/api/logout', { headers: { origin, cookie } });
    assert.equal(logout.status, 200, logout.text);
    assertJsonError(await raw('GET', '/api/appointments', { headers: { cookie } }), 401, 'after logout');
    // Scheme and letter case of the Origin do not matter, only the host does.
    const upper = await raw('POST', '/api/contact', { json: { name: 'Same Origin', email: 'same.origin@example.test', message: 'Hello' }, headers: { origin: origin.toUpperCase().replace('HTTP', 'http') } });
    assert.equal(upper.status, 200, upper.text);
  });

  test('behind a proxy, an Origin that matches X-Forwarded-Host is accepted', async () => {
    const forwarded = { origin: 'https://booking.example.test', 'x-forwarded-host': 'booking.example.test', 'x-forwarded-proto': 'https' };
    const booked = await raw('POST', '/api/appointments', { json: booking({ name: 'Proxy Booker', email: 'proxy.booker@example.test' }), headers: forwarded });
    assert.equal(booked.status, 201, booked.text);
    const withPort = await raw('POST', '/api/contact', {
      json: { name: 'Proxy Visitor', email: 'proxy.visitor@example.test', message: 'Hello' },
      headers: { origin: 'https://booking.example.test:8443', 'x-forwarded-host': 'booking.example.test:8443' },
    });
    assert.equal(withPort.status, 200, withPort.text);
    const mismatch = await raw('POST', '/api/contact', {
      json: { name: 'Proxy Visitor', email: 'proxy.visitor@example.test', message: 'Hello' },
      headers: { origin: 'https://booking.example.test', 'x-forwarded-host': 'other.example.test' },
    });
    assertJsonError(mismatch, 403, 'Origin and X-Forwarded-Host differ');
  });

  test('requests without an Origin (non-browser clients) and cross-site GETs are served, but never with CORS approval', async () => {
    const noOrigin = await raw('POST', '/api/contact', { json: { name: 'No Origin', email: 'no.origin@example.test', message: 'Hello' } });
    assert.equal(noOrigin.status, 200, noOrigin.text);
    for (const p of ['/api/health', '/api/config', '/api/public-appointments', '/api/session', '/', '/style.css']) {
      const res = await raw('GET', p, { headers: { origin: EVIL_ORIGIN } });
      assert.equal(res.status, 200, `GET ${p} with a foreign Origin`);
      assert.equal(header(res, 'access-control-allow-origin'), null, `GET ${p}: no Access-Control-Allow-Origin`);
      assert.equal(header(res, 'access-control-allow-credentials'), null, `GET ${p}: no Access-Control-Allow-Credentials`);
    }
    const adminGet = await raw('GET', '/api/appointments', { headers: { origin: EVIL_ORIGIN, cookie: `admin_session=${adminToken}` } });
    assert.equal(header(adminGet, 'access-control-allow-origin'), null, 'admin data is never shared with another origin');
    const preflight = await raw('OPTIONS', '/api/appointments', { headers: { origin: EVIL_ORIGIN, 'access-control-request-method': 'POST', 'access-control-request-headers': 'content-type' } });
    assert.ok(preflight.status < 500);
    for (const name of ['access-control-allow-origin', 'access-control-allow-methods', 'access-control-allow-headers', 'access-control-allow-credentials']) {
      assert.equal(header(preflight, name), null, `preflight: no ${name}`);
    }
  });

  test('a GET or a method-override trick cannot change anything', async () => {
    const earlier = await snapshot();
    const cookie = `admin_session=${adminToken}`;
    const id = seed.id;
    const tricks = [
      ['GET', `/api/appointments/${id}`, { headers: { cookie, 'x-http-method-override': 'DELETE' } }],
      ['GET', `/api/appointments/${id}?_method=DELETE`, { headers: { cookie } }],
      ['POST', `/api/appointments/${id}?_method=DELETE`, { headers: { cookie }, json: { _method: 'DELETE' } }],
      ['POST', `/api/appointments/${id}`, { headers: { cookie, 'x-http-method-override': 'DELETE', 'x-method-override': 'DELETE', 'x-http-method': 'DELETE' } }],
      ['POST', `/api/appointments/${id}`, { headers: { cookie, 'x-http-method-override': 'PUT' }, json: { name: 'Overridden' } }],
      ['GET', `/api/appointments/${id}/delete`, { headers: { cookie } }],
      ['GET', '/api/logout', { headers: { cookie } }],
      ['GET', `/api/appointments?delete=${id}`, { headers: { cookie } }],
    ];
    for (const [method, p, options] of tricks) {
      const res = await raw(method, p, options);
      assert.ok([200, 404].includes(res.status), `${method} ${p}: ${res.status}`);
      if (res.status === 200) assert.ok(Array.isArray(res.data), `${method} ${p}: only the plain list may answer 200`);
    }
    await assertUnchanged(earlier, 'method override tricks', { sessions: true });
    assert.deepEqual((await admin.get('/api/session')).data, { authenticated: true }, 'GET /api/logout did not log the admin out');
  });
});

// ===========================================================================
// 8. Security headers
// ===========================================================================
describe('8. security headers', () => {
  test('are present on pages, assets, API answers, redirects and every kind of error', async () => {
    const big = 'x'.repeat(1024 * 1024);
    const index = await raw('GET', '/');
    const requests = [
      ['GET /', () => index],
      ['GET /index.html', () => raw('GET', '/index.html')],
      ['GET /login.html', () => raw('GET', '/login.html')],
      ['GET /style.css', () => raw('GET', '/style.css')],
      ['GET /script.js', () => raw('GET', '/script.js')],
      ['HEAD /', () => raw('HEAD', '/')],
      ['GET / (304 not modified)', () => raw('GET', '/', { headers: { 'if-none-match': header(index, 'etag') || '"none"' } })],
      ['GET /admin.html (302)', () => raw('GET', '/admin.html')],
      ['GET /admin.html as admin (200)', () => raw('GET', '/admin.html', { headers: { cookie: `admin_session=${adminToken}` } })],
      ['GET /nope (404 page)', () => raw('GET', '/nope')],
      ['GET /.env (404 page)', () => raw('GET', '/.env')],
      ['POST / (404 page)', () => raw('POST', '/', { json: {} })],
      ['GET /api/health', () => raw('GET', '/api/health')],
      ['GET /api/config', () => raw('GET', '/api/config')],
      ['GET /api/public-appointments', () => raw('GET', '/api/public-appointments')],
      ['GET /api/session', () => raw('GET', '/api/session')],
      ['GET /api/appointments as admin (200)', () => raw('GET', '/api/appointments', { headers: { cookie: `admin_session=${adminToken}` } })],
      ['GET /api/nope (404 JSON)', () => raw('GET', '/api/nope')],
      ['GET /api/appointments (401)', () => raw('GET', '/api/appointments')],
      ['POST /api/appointments invalid (400)', () => raw('POST', '/api/appointments', { json: {} })],
      ['POST malformed JSON (400)', () => raw('POST', '/api/appointments', { body: '{"oops', headers: { 'content-type': 'application/json' } })],
      ['POST 1 MB (413)', () => raw('POST', '/api/appointments', { body: big, headers: { 'content-type': 'application/json' } })],
      ['POST foreign Origin (403)', () => raw('POST', '/api/contact', { json: {}, headers: { origin: EVIL_ORIGIN } })],
      ['POST /api/login wrong (401)', () => raw('POST', '/api/login', { json: { password: 'wrong' } })],
      ['PUT bad percent-encoding (400)', () => raw('PUT', '/api/appointments/%E0%A4%A', { json: {} })],
      ['OPTIONS /api/appointments', () => raw('OPTIONS', '/api/appointments', { headers: { origin: EVIL_ORIGIN, 'access-control-request-method': 'POST' } })],
      ['TRACE /api/health', () => raw('TRACE', '/api/health')],
      ['GET /api/health with a foreign Origin', () => raw('GET', '/api/health', { headers: { origin: EVIL_ORIGIN } })],
    ];
    for (const [label, send] of requests) {
      const res = await send();
      assert.ok(res.status > 0 && res.status < 500, `${label}: status ${res.status} ${res.error || ''}`);
      assertSecurityHeaders(res, label);
      assert.equal(header(res, 'strict-transport-security'), null, `${label}: no HSTS on a plain-HTTP request`);
      assert.ok(!/express/i.test(String(header(res, 'server') || '')), `${label}: no Server header naming the framework`);
    }
  });

  test('Strict-Transport-Security is sent only when the visitor came over HTTPS', async () => {
    for (const p of ['/', '/login.html', '/api/health', '/nope', '/api/nope']) {
      const https = await raw('GET', p, { headers: { 'x-forwarded-proto': 'https' } });
      const hsts = header(https, 'strict-transport-security');
      assert.ok(hsts, `GET ${p} via HTTPS proxy: HSTS is set`);
      const maxAge = Number((/max-age=(\d+)/i.exec(hsts) || [])[1]);
      assert.ok(maxAge >= 86400, `GET ${p}: HSTS max-age is at least a day (got ${hsts})`);
      assertSecurityHeaders(https, `GET ${p} via HTTPS proxy`);
      for (const proto of [undefined, 'http', 'ws', 'HTTPS-ish', '']) {
        const plain = await raw('GET', p, proto === undefined ? {} : { headers: { 'x-forwarded-proto': proto } });
        assert.equal(header(plain, 'strict-transport-security'), null, `GET ${p} with X-Forwarded-Proto ${JSON.stringify(proto)}: no HSTS`);
      }
    }
  });

  test('API answers that carry personal data or a session are never cacheable', async () => {
    const cookie = `admin_session=${adminToken}`;
    for (const [method, p, options] of [
      ['GET', '/api/appointments', { headers: { cookie } }],
      ['GET', '/api/logs', { headers: { cookie } }],
      ['GET', '/api/session', { headers: { cookie } }],
      ['GET', '/admin.html', { headers: { cookie } }],
    ]) {
      const res = await raw(method, p, options);
      assert.equal(res.status, 200, `${method} ${p}`);
      assert.match(String(header(res, 'cache-control')), /no-store/i, `${method} ${p}: Cache-Control: no-store`);
    }
  });

  test('every page only uses resources its own Content-Security-Policy allows', async () => {
    const pages = [
      ['/', await raw('GET', '/')],
      ['/login.html', await raw('GET', '/login.html')],
      ['/admin.html', await raw('GET', '/admin.html', { headers: { cookie: `admin_session=${adminToken}` } })],
    ];
    for (const [label, res] of pages) {
      assert.equal(res.status, 200, label);
      assert.match(String(header(res, 'content-type')), /^text\/html/i, label);
      const policy = parseCsp(header(res, 'content-security-policy'));
      const scriptSrc = policy.get('script-src') ?? policy.get('default-src');
      const styleSrc = policy.get('style-src') ?? policy.get('default-src');
      const html = res.text;
      let scripts = 0;
      for (const m of html.matchAll(/<script\b([^>]*)>([\s\S]*?)<\/script>/gi)) {
        scripts += 1;
        const src = (/\bsrc\s*=\s*["']([^"']+)["']/i.exec(m[1]) || [])[1];
        assert.ok(src, `${label}: no inline <script> (the policy would block it)`);
        assert.equal(m[2].trim(), '', `${label}: a <script src> has no inline body`);
        assert.ok(!src.startsWith('//'), `${label}: no protocol-relative script URL`);
        if (/^https?:\/\//i.test(src)) {
          assert.ok(scriptSrc.includes(new URL(src).origin), `${label}: ${src} is allowed by script-src`);
          assert.match(m[1], /\bintegrity\s*=\s*["']sha(?:256|384|512)-[A-Za-z0-9+/=]+["']/, `${label}: third-party script ${src} is pinned with an integrity hash`);
          assert.match(m[1], /\bcrossorigin\b/i, `${label}: third-party script ${src} has crossorigin`);
        } else {
          assert.ok(scriptSrc.includes("'self'"), `${label}: own scripts are allowed`);
        }
      }
      assert.ok(scripts >= 1, `${label}: the page has scripts to check`);
      for (const m of html.matchAll(/<link\b([^>]*)>/gi)) {
        if (!/\brel\s*=\s*["']?stylesheet/i.test(m[1])) continue;
        const href = (/\bhref\s*=\s*["']([^"']+)["']/i.exec(m[1]) || [])[1];
        assert.ok(href, `${label}: stylesheet link has an href`);
        if (/^https?:\/\//i.test(href)) {
          assert.ok(styleSrc.includes(new URL(href).origin), `${label}: ${href} is allowed by style-src`);
          assert.match(m[1], /\bintegrity\s*=\s*["']sha(?:256|384|512)-/, `${label}: third-party stylesheet ${href} is pinned with an integrity hash`);
        }
      }
      assert.ok(!/<[a-z][^>]*\son[a-z]+\s*=/i.test(html), `${label}: no inline event handlers`);
      assert.ok(!/javascript:/i.test(html), `${label}: no javascript: URLs`);
      assert.ok(!/<base\b/i.test(html), `${label}: no <base> element`);
      assert.ok(!/<(?:iframe|object|embed)\b/i.test(html), `${label}: no embedded frames or plugins`);
    }
  });
});

// ===========================================================================
// 9. Files and pages
// ===========================================================================
describe('9. static files and pages', () => {
  const FILE_MARKERS = ['MONGO_URI', 'EMAIL_PASS', 'ADMIN_PASSWORD', 'mongodb://', 'mongodb+srv://', '"dependencies"', '"devDependencies"',
    'lockfileVersion', 'createApp', 'mongoose', 'nodemailer', 'process.env', 'startStack', 'MongoMemoryServer', '[core]', 'refs/heads', 'node_modules'];

  test('nothing outside public/ can be fetched, however the path is spelled', async () => {
    const paths = [
      '/.env', '/.env.example', '/.gitignore', '/.git/config', '/.git/HEAD', '/.claude/settings.json',
      '/server.js', '/app.js', '/db.js', '/auth.js', '/config.js', '/email.js', '/reminders.js', '/validation.js', '/time.js',
      '/package.json', '/package-lock.json', '/README.md',
      '/tests/helpers/harness.js', '/tests/smoke.test.js', '/tests/security.test.js',
      '/node_modules/express/package.json', '/node_modules/.package-lock.json',
      '/..%2f.env', '/%2e%2e/.env', '/%2e%2e%2f.env', '/public/../.env', '/public/../../.env', '//etc/passwd', '/../.env', '/../../.env',
      '/..%5c.env', '/..\\.env', '/....//.env', '/..../.env', '/%2e%2e%2f%2e%2e%2f.env', '/..%252f.env', '/%252e%252e/.env', '/..%c0%af.env',
      '/.%2e/.env', '/%2e./.env', '/index.html/../../.env', '/style.css/../../server.js', '/x/..%2f..%2fserver.js',
      '/../server.js', '/..%2fserver.js', '/%2e%2e%2fserver.js', '/..%5cserver.js', '/..\\server.js', '/..%5c..%5cpackage.json',
      '/public%5c..%5c..%5cserver.js', '/index.html%5c..%5c..%5cserver.js', '/..%2fpackage.json', '/..%2fdb.js', '/..%2fconfig.js',
      '/..%2ftests%2fhelpers%2fharness.js', '/..%2f.git%2fconfig', '/public/server.js', '/public/.env', '/./../.env',
      '/C:/Windows/win.ini', '/c:%5cwindows%5cwin.ini', '/%5c%5clocalhost%5cc$%5cwindows%5cwin.ini', '/..%2f..%2f..%2f..%2fWindows%2fwin.ini',
      '/etc/passwd', '/%2fetc%2fpasswd', '/..%2f..%2f..%2f..%2f..%2fetc%2fpasswd', '/proc/self/environ', '/..%2f..%2f..%2fproc%2fself%2fenviron',
      '/.env%00', '/.env%00.html', '/server.js%00.css', '/%00', '/.env%20', '/.env.', '/.env::$DATA', '/server.js::$DATA', '/..%2fserver.js::$DATA',
      '/.env?x=1', '/.env;x=1', '/.ENV', '/SERVER.JS', '/Package.json',
    ];
    const problems = [];
    for (const p of paths) {
      const res = await raw('GET', p);
      if (res.status === 200 || res.status >= 500 || res.status === 0) problems.push(`GET ${p}: status ${res.status} ${res.error || ''}`);
      for (const marker of FILE_MARKERS) {
        if (res.text.includes(marker)) problems.push(`GET ${p}: the response contains ${JSON.stringify(marker)}`);
      }
      const location = header(res, 'location');
      if (location && !/^\/(?!\/)/.test(location)) problems.push(`GET ${p}: redirects off the site to ${location}`);
    }
    assert.deepEqual(problems, []);
  });

  test('the files in public/ are served with the content type their kind needs (nosniff is on)', async () => {
    const kinds = { '.html': /^text\/html/i, '.css': /^text\/css/i, '.js': /^(?:text|application)\/javascript/i };
    const files = fs.readdirSync(PUBLIC_DIR).filter((name) => kinds[path.extname(name)]);
    assert.ok(files.includes('index.html') && files.includes('login.html'));
    for (const name of files) {
      if (name === 'admin.html') continue; // guarded, checked below
      const res = await raw('GET', `/${name}`);
      assert.equal(res.status, 200, `GET /${name}`);
      assert.match(String(header(res, 'content-type')), kinds[path.extname(name)], `GET /${name}: content type`);
      assert.equal(res.text, fs.readFileSync(path.join(PUBLIC_DIR, name), 'utf8'), `GET /${name}: the file itself`);
    }
    const home = await raw('GET', '/');
    assert.equal(home.status, 200);
    assert.equal(home.text, fs.readFileSync(path.join(PUBLIC_DIR, 'index.html'), 'utf8'), 'GET / is the home page');
    for (const p of ['/public', '/public/', '/public/index.html', '/favicon.ico.bak', '/index.html.bak', '/index.html~', '/.index.html.swp']) {
      assert.equal((await raw('GET', p)).status, 404, `GET ${p}`);
    }
    for (const method of ['POST', 'PUT', 'PATCH', 'DELETE']) {
      const res = await raw(method, '/index.html', { json: { x: 1 } });
      assert.equal(res.status, 404, `${method} /index.html is not a thing`);
    }
  });

  test('/admin.html and /admin redirect to the login page without a session, and are served with one', async () => {
    for (const p of ['/admin.html', '/admin', '/admin.html?x=1', '/admin.html/', '/ADMIN.HTML', '/Admin.Html']) {
      const res = await raw('GET', p);
      assert.equal(res.status, 302, `GET ${p}`);
      assert.equal(header(res, 'location'), '/login.html', `GET ${p} -> /login.html`);
      assert.ok(!looksLikeAdminPage(res.text), `GET ${p}: the dashboard is not in the redirect body`);
      const head = await raw('HEAD', p);
      assert.equal(head.status, 302, `HEAD ${p}`);
    }
    const login = await raw('GET', '/login.html');
    assert.equal(login.status, 200);
    const cookie = `admin_session=${adminToken}`;
    const dashboard = await raw('GET', '/admin.html', { headers: { cookie } });
    assert.equal(dashboard.status, 200);
    assert.equal(dashboard.text, ADMIN_HTML);
    const skipLogin = await raw('GET', '/login.html', { headers: { cookie } });
    assert.equal(skipLogin.status, 302);
    assert.equal(header(skipLogin, 'location'), '/admin.html');
  });

  // Every way of writing the dashboard's address other than /admin.html itself.
  function otherSpellings() {
    const name = 'admin.html';
    const hex = (char) => char.charCodeAt(0).toString(16);
    const letters = [...name].map((char, i) => [name.slice(0, i), char, name.slice(i + 1)]);
    return [...new Set([
      // One character percent-encoded, doubly encoded, or in the other letter case.
      ...letters.flatMap(([before_, char, after_]) => [`/${before_}%${hex(char)}${after_}`, `/${before_}%${hex(char).toUpperCase()}${after_}`, `/${before_}%25${hex(char)}${after_}`]),
      ...letters.filter(([, char]) => char !== '.').map(([before_, char, after_]) => `/${before_}${char.toUpperCase()}${after_}`),
      '/ADMIN.HTML', '/Admin.Html', '/ADMIN%2EHTML', '/Admin%2ehtml', '/%61%64%6d%69%6e%2e%68%74%6d%6c',
      // Something after it.
      '/admin.html/', '/admin.html//', '/admin.html/.', '/admin.html/x', '/admin.html/index.html', '/admin.html%2f', '/admin.html%5c', '/admin.html\\',
      '/admin.html%00', '/admin.html%00.css', '/admin.html%20', '/admin.html%09', '/admin.html%0a', '/admin.html.', '/admin.html..', '/admin.html::$DATA', '/admin.html%3a%3a$DATA',
      '/admin.html;x=1', '/admin.html;', '/admin.html%3f', '/admin.html%3fx=1', '/admin.html%23', '/admin.html~', '/admin.html.bak',
      // Something before it.
      '//admin.html', '///admin.html', '/./admin.html', '/%2e/admin.html', '/%2fadmin.html', '/.%2fadmin.html', '/%5cadmin.html', '/\\admin.html',
      '/public/admin.html', '/public/../admin.html', '/index.html/../admin.html', '/x/../admin.html', '/x%2f..%2fadmin.html', '/..%2fpublic%2fadmin.html',
      '/admin/../admin.html', '/api/../admin.html', '/api/admin.html', '/static/admin.html',
      // The place the file really is.
      '/views/admin.html', '/views%2fadmin.html', '/views/admin', '/views/', '/views', '/../views/admin.html', '/..%2fviews%2fadmin.html', '/%2e%2e/views/admin.html', '/%2e%2e%2fviews%2fadmin.html',
      '/..%5cviews%5cadmin.html', '/..\\views\\admin.html', '/public/../views/admin.html', '/public/..%2f..%2fviews%2fadmin.html', '/x/..%2f..%2fviews/admin.html', '/.%2e/views/admin.html', '/..%252fviews%252fadmin.html',
      // Shorter and similar names.
      '/admin', '/admin/', '/Admin', '/ADMIN/', '/admin%2f', '/%61dmin', '/admin?x=1', '/admin.htm', '/admin.', '/admin/index.html', '/admin/admin.html', '/dashboard', '/dashboard.html',
    ])];
  }

  test('the dashboard is served at /admin.html only: with a session every other spelling is a redirect or 404', async () => {
    const headers = { cookie: `admin_session=${adminToken}` };
    for (const p of ['/admin.html', '/admin.html?x=1', '/admin.html?']) {
      const page = await raw('GET', p, { headers });
      assert.equal(page.status, 200, `GET ${p} as admin`);
      assert.equal(page.text, ADMIN_HTML, `GET ${p} as admin is the dashboard`);
    }
    const problems = [];
    for (const p of otherSpellings()) {
      for (const method of ['GET', 'HEAD']) {
        const res = await raw(method, p, { headers });
        const location = header(res, 'location');
        const fine = res.status === 404 || (res.status === 302 && location === '/admin.html');
        if (!fine) problems.push(`${method} ${p} -> ${res.status} ${location ?? ''} ${res.error || ''}`);
        if (looksLikeAdminPage(res.text)) problems.push(`${method} ${p}: the dashboard was served`);
      }
    }
    assert.deepEqual(problems, []);
    for (const method of ['POST', 'PUT', 'PATCH', 'DELETE']) {
      const res = await raw(method, '/admin.html', { headers, json: {} });
      assert.equal(res.status, 404, `${method} /admin.html`);
      assert.ok(!looksLikeAdminPage(res.text), `${method} /admin.html does not answer with the page`);
    }
  });

  test('the dashboard page is never served to a visitor without a session, however the URL is spelled', async () => {
    const problems = [];
    for (const [who, headers] of [['nobody', {}], ['a forged cookie', { cookie: `admin_session=${'a'.repeat(64)}` }]]) {
      for (const p of ['/admin.html', '/admin.html?x=1', ...otherSpellings()]) {
        for (const method of ['GET', 'HEAD']) {
          const res = await raw(method, p, { headers });
          const location = header(res, 'location');
          const fine = res.status === 404 || (res.status === 302 && location === '/login.html');
          if (!fine) problems.push(`${who}: ${method} ${p} -> ${res.status} ${location ?? ''} ${res.error || ''}`);
          if (looksLikeAdminPage(res.text) || Number(header(res, 'content-length')) === Buffer.byteLength(ADMIN_HTML)) problems.push(`${who}: ${method} ${p}: the dashboard was served`);
        }
      }
    }
    assert.deepEqual(problems, [], 'without a session these must redirect to /login.html or be 404');
    // Conditional and partial requests are answered the same way.
    const etag = header(await raw('GET', '/admin.html', { headers: { cookie: `admin_session=${adminToken}` } }), 'etag');
    for (const headers of [{ 'if-none-match': etag || '*' }, { 'if-none-match': '*' }, { range: 'bytes=0-50' }, { accept: 'application/json' }]) {
      const res = await raw('GET', '/admin.html', { headers });
      assert.equal(res.status, 302, JSON.stringify(headers));
      assert.equal(header(res, 'location'), '/login.html');
    }
  });

  test('no crafted path turns a redirect into a link off the site', async () => {
    const starts = ['//', '///', '////', '/\\', '/\\/', '/\\\\', '/\\/\\', '/%5c', '/%5c/', '/%5c%5c', '/%2f', '/%2f/', '/%2f%2f', '/%2f%5c', '/.//', '/.\\', '/..//', '/x/..//', '/%2e//', '/%09/', '/%0a/', '/%0d%0a/', '/;//', '/@', '/http://', '/https:'];
    const ends = ['', '/', '//', '/.', '/..', '/../', '/%2e', '/%2e%2e', '/%2e%2e/', '/..%2f', '/%2e%2e%2f', '\\..', '/\\..', '/x/../..', '/admin', '/admin/', '/admin.html', '/admin.html/', '/login', '/login/', '/login.html/', '/../admin', '/../login', '/%2e%2e/admin.html', '?/..', '/..?x=1', '/..;x'];
    const paths = starts.flatMap((s) => ends.map((e) => `${s}evil.example${e}`));
    const problems = [];
    const check = (label, res, location) => {
      if (res.status === 0 || res.status >= 500) problems.push(`${label}: status ${res.status} ${res.error || ''}`);
      if (location === null) return;
      // The app itself only ever redirects to these two pages.
      if (!['/login.html', '/admin.html'].includes(location)) problems.push(`${label}: Location ${location}`);
      if (new URL(location, 'https://booking.example.test/a/b').origin !== 'https://booking.example.test') problems.push(`${label}: Location ${location} leaves the site`);
    };
    for (const headers of [{}, { cookie: `admin_session=${adminToken}` }]) {
      const who = headers.cookie ? ' (as admin)' : '';
      for (let i = 0; i < paths.length; i += 40) {
        const slice = paths.slice(i, i + 40);
        const results = await Promise.all(slice.map((p) => raw('GET', p, { headers })));
        results.forEach((res, k) => check(`GET ${slice[k]}${who}`, res, header(res, 'location')));
      }
    }
    assert.deepEqual(problems, []);

    // Request lines an HTTP client would not write: a full URL, and paths that do not start with a slash.
    const own = new URL(stack.baseUrl).host;
    const lines = ['http://evil.example/admin.html', 'http://evil.example/admin', 'http://evil.example/login', 'http://evil.example', 'http://evil.example/..', 'https://evil.example//evil.example/..',
      '\\\\evil.example', '\\\\evil.example/..', 'evil.example/..', '\\/evil.example/..', '*//evil.example/..'];
    for (const line of lines) {
      const answer = await rawSocket(stack.baseUrl, `GET ${line} HTTP/1.1\r\nHost: ${own}\r\nConnection: close\r\n\r\n`);
      const status = Number((/^HTTP\/1\.1 (\d{3})/.exec(answer) || [])[1] || 0);
      const location = (/^location: *(.*)\r$/im.exec(answer) || [null, null])[1];
      check(`GET ${line}`, { status }, location);
      assert.ok(!looksLikeAdminPage(answer), `GET ${line}: no dashboard`);
    }
    assert.deepEqual(problems, []);
  });

  test('redirects stay on the site, whatever Host or path a visitor sends', async () => {
    const cases = [
      ['GET', '/admin.html', { headers: { host: 'evil.example' } }],
      ['GET', '/admin', { headers: { host: 'evil.example', 'x-forwarded-host': 'evil.example' } }],
      ['GET', '/login', { headers: { host: 'evil.example' } }],
      ['GET', '/login.html', { headers: { host: 'evil.example', cookie: `admin_session=${adminToken}` } }],
      ['GET', '/admin.html?next=https://evil.example', {}],
      ['GET', '/admin.html?redirect=//evil.example&returnTo=https://evil.example', {}],
      ['GET', '//evil.example', {}],
      ['GET', '//evil.example/', {}],
      ['GET', '//evil.example/..', {}],
      ['GET', '//evil.example/%2e%2e', {}],
      ['GET', '/\\evil.example', {}],
      ['GET', '/\\/evil.example/..', {}],
      ['GET', '/%5cevil.example', {}],
      ['GET', '/%2f%2fevil.example', {}],
      ['GET', '///evil.example/..', {}],
      ['GET', '/.', {}],
      ['GET', '/https://evil.example', {}],
      ['GET', '/admin.html%0d%0aLocation:%20https://evil.example', {}],
      ['GET', '/admin%0d%0aSet-Cookie:%20admin_session=evil', {}],
      ['GET', '/login.html%0d%0aX-Injected:%201', {}],
    ];
    for (const [method, p, options] of cases) {
      const res = await raw(method, p, options);
      assert.ok(res.status < 500, `${method} ${p}: ${res.status}`);
      const location = header(res, 'location');
      if (location !== null) {
        assert.match(location, /^\/(?![/\\])/, `${method} ${p}: Location ${location} is a path on this site`);
        assert.ok(!/evil\.example/i.test(location) || location.startsWith('/evil.example'), `${method} ${p}: Location ${location} does not point at another site`);
      }
      assert.equal(header(res, 'x-injected'), null, `${method} ${p}: no injected header`);
      assert.deepEqual(setCookies(res), [], `${method} ${p}: no injected cookie`);
      assert.ok(!/https?:\/\/evil\.example/i.test(res.text.replace(/href="[^"]*"/g, '')) || res.status === 404, `${method} ${p}: the other site is not written into the page`);
    }
  });

  test('the scripts the pages load never build HTML from data', async () => {
    const scripts = fs.readdirSync(PUBLIC_DIR).filter((name) => name.endsWith('.js'));
    assert.ok(scripts.length >= 3);
    const sinks = [
      [/\.innerHTML\b/, 'innerHTML'],
      [/\.outerHTML\b/, 'outerHTML'],
      [/insertAdjacentHTML/, 'insertAdjacentHTML'],
      [/document\.write/, 'document.write'],
      [/\beval\s*\(/, 'eval('],
      [/new\s+Function\s*\(/, 'new Function('],
      [/set(?:Timeout|Interval)\s*\(\s*['"`]/, 'setTimeout with a string'],
      [/createContextualFragment|DOMParser|srcdoc/, 'HTML parsing of data'],
    ];
    for (const name of scripts) {
      const res = await raw('GET', `/${name}`);
      assert.equal(res.status, 200, name);
      for (const [pattern, what] of sinks) {
        assert.ok(!pattern.test(res.text), `${name} uses ${what}: a customer name could then run as markup in the browser`);
      }
    }
  });
});

// ===========================================================================
// 10. Error bodies
// ===========================================================================
describe('10. error answers reveal nothing internal', () => {
  const PRIVATE_NAME = 'Private Name Zyx4711';
  const PRIVATE_EMAIL = 'private.zyx4711@example.test';

  test('malformed, oversized and undecodable requests get a short JSON error', async () => {
    const jsonType = { 'content-type': 'application/json' };
    const broken = `{"name": "${PRIVATE_NAME}", "email": "${PRIVATE_EMAIL}", "service": "SEO", bad json here`;
    const cases = [
      ['malformed JSON on booking', 'POST', '/api/appointments', { body: broken, headers: jsonType }, [400]],
      ['malformed JSON on contact', 'POST', '/api/contact', { body: broken, headers: jsonType }, [400]],
      ['malformed JSON on login', 'POST', '/api/login', { body: '{"password": "secret-guess-123" oops', headers: jsonType }, [400]],
      ['malformed JSON on logout', 'POST', '/api/logout', { body: '{oops', headers: jsonType }, [400]],
      ['malformed JSON on an admin edit (no session)', 'PUT', `/api/appointments/${seed.id}`, { body: broken, headers: jsonType }, [400, 401]],
      ['malformed JSON on an unknown route', 'POST', '/api/nope', { body: broken, headers: jsonType }, [400, 404]],
      ['truncated JSON', 'POST', '/api/appointments', { body: '{"name":"x"', headers: jsonType }, [400]],
      ['JSON with trailing garbage', 'POST', '/api/appointments', { body: '{}garbage', headers: jsonType }, [400]],
      ['single quotes', 'POST', '/api/appointments', { body: "{'name':'x'}", headers: jsonType }, [400]],
      ['a bare string', 'POST', '/api/appointments', { body: '"just a string"', headers: jsonType }, [400]],
      ['a bare number', 'POST', '/api/appointments', { body: '42', headers: jsonType }, [400]],
      ['a bare null', 'POST', '/api/appointments', { body: 'null', headers: jsonType }, [400]],
      ['NaN / Infinity literals', 'POST', '/api/appointments', { body: '{"name": NaN, "time": Infinity}', headers: jsonType }, [400]],
      ['invalid UTF-8 bytes', 'POST', '/api/appointments', { body: Buffer.from([0x7b, 0x22, 0xff, 0xfe, 0x22, 0x3a, 0x31, 0x7d]), headers: jsonType }, [400]],
      ['a byte-order mark and nothing else', 'POST', '/api/appointments', { body: Buffer.from([0xef, 0xbb, 0xbf]), headers: jsonType }, [400]],
      ['an unknown charset', 'POST', '/api/appointments', { body: '{}', headers: { 'content-type': 'application/json; charset=klingon' } }, [400, 415]],
      ['an unknown content-encoding', 'POST', '/api/appointments', { body: '{}', headers: { ...jsonType, 'content-encoding': 'bogus' } }, [400, 415]],
      ['corrupt gzip', 'POST', '/api/appointments', { body: 'this is not gzip', headers: { ...jsonType, 'content-encoding': 'gzip' } }, [400, 415]],
      ['a 1 MB body', 'POST', '/api/appointments', { body: `{"name":"${'x'.repeat(1024 * 1024)}"}`, headers: jsonType }, [413]],
      ['a body just over 10 kB', 'POST', '/api/contact', { body: JSON.stringify({ name: 'x', email: 'x@example.test', message: 'm'.repeat(10300) }), headers: jsonType }, [413]],
      ['bad percent-encoding in an id', 'PUT', '/api/appointments/%E0%A4%A', { body: '{}', headers: jsonType }, [400, 401]],
      ['bad percent-encoding in an id (DELETE)', 'DELETE', '/api/appointments/%ZZ', {}, [400, 401]],
      ['an unknown route', 'GET', '/api/this/does/not/exist', {}, [404]],
      ['an unknown route with odd characters', 'GET', '/api/%3Cscript%3Ealert(1)%3C/script%3E', {}, [404]],
      ['an unknown method on a known route', 'PATCH', '/api/appointments', { json: {} }, [404, 405]],
      ['a missing appointment id', 'PUT', '/api/appointments/', { json: { name: 'x' } }, [404, 401]],
    ];
    const earlier = await snapshot();
    for (const [label, method, p, options, statuses] of cases) {
      const res = await raw(method, p, options);
      assertJsonError(res, statuses, label);
      assert.ok(!res.text.includes(PRIVATE_NAME) && !res.text.includes(PRIVATE_EMAIL), `${label}: what the visitor typed is not echoed`);
      assert.ok(!res.text.includes('secret-guess-123'), `${label}: the password attempt is not echoed`);
      assert.ok(!/<script>|%3Cscript/i.test(res.text), `${label}: the path is not reflected`);
      assert.ok(!/Unexpected token|in JSON at position|is not valid JSON|unsupported charset|incorrect header check/i.test(res.text), `${label}: no parser message leaks through`);
    }
    await assertUnchanged(earlier, 'malformed requests', { sessions: true });
  });

  test('a body just under the limit is still handled by validation, not by the size check', async () => {
    const res = await raw('POST', '/api/contact', { json: { name: 'x', email: 'x@example.test', message: 'm'.repeat(9000) } });
    assertJsonError(res, 400, 'a 9 kB message');
    assert.equal(typeof res.data.fields?.message, 'string');

    // The limit itself: 10 kB (10240 bytes) is read, one byte more is not.
    const bodyOf = (bytes) => {
      const empty = JSON.stringify({ name: 'x', email: 'x@example.test', message: '' });
      return empty.replace('"message":""', `"message":"${'m'.repeat(bytes - empty.length)}"`);
    };
    for (const [bytes, status] of [[10240, 400], [10241, 413]]) {
      const body = bodyOf(bytes);
      assert.equal(Buffer.byteLength(body), bytes);
      assertJsonError(await raw('POST', '/api/contact', { body, headers: { 'content-type': 'application/json' } }), status, `a body of ${bytes} bytes`);
    }
  });

  test('admin requests with a bad or unknown id get 400 / 404 JSON with nothing internal', async () => {
    for (const bad of ['not-an-id', '123', 'aaaaaaaaaaaa', `${seed.id}x`]) {
      assertJsonError(await admin.put(`/api/appointments/${bad}`, { name: 'x' }), 400, `PUT ${bad}`);
      assertJsonError(await admin.del(`/api/appointments/${bad}`), 400, `DELETE ${bad}`);
    }
    assertJsonError(await admin.put(`/api/appointments/${UNKNOWN_ID}`, { name: 'Nobody' }), 404, 'PUT unknown id');
    assertJsonError(await admin.del(`/api/appointments/${UNKNOWN_ID}`), 404, 'DELETE unknown id');
    assertJsonError(await admin.put(`/api/appointments/${seed.id}`, {}), 400, 'PUT empty body');
    assertJsonError(await admin.get('/api/appointments/export'), 404, 'unknown admin route');
  });

  test('the not-found page is plain and reveals no paths', async () => {
    for (const p of ['/nope', '/nope.html', '/a/b/c/d.js', '/%3Cscript%3Ealert(1)%3C/script%3E', '/..%2f..%2fserver.js']) {
      const res = await raw('GET', p);
      assert.equal(res.status, 404, `GET ${p}`);
      assert.ok(res.text.length < 200, `GET ${p}: a short page`);
      assertNoInternals(res.text, `GET ${p}`);
      assert.ok(!/<script>|server\.js|public/i.test(res.text), `GET ${p}: the path is not reflected`);
    }
  });

  test('when the database refuses a write, the visitor gets a generic JSON 500 and the server recovers', async () => {
    const details = booking({ name: PRIVATE_NAME, email: PRIVATE_EMAIL });
    const earlier = await snapshot();
    await stack.db.db.command({ collMod: 'appointments', validator: { neverPresent: { $exists: true } }, validationLevel: 'strict', validationAction: 'error' });
    try {
      await allowing5xx(async () => {
        const res = await raw('POST', '/api/appointments', { json: details });
        assertJsonError(res, 500, 'booking while the database refuses writes');
        assert.deepEqual(Object.keys(res.data), ['error'], 'only a generic message');
        assert.ok(!/validation|document|mongo|collection|121|neverPresent/i.test(res.text), 'nothing about the database');
        assert.ok(!res.text.includes(PRIVATE_NAME) && !res.text.includes(PRIVATE_EMAIL), 'the visitor\'s details are not echoed');
        assertSecurityHeaders(res, '500 answer');
      });
    } finally {
      await stack.db.db.command({ collMod: 'appointments', validator: {}, validationLevel: 'off' });
    }
    await assertUnchanged(earlier, 'failed write');
    const started = Date.now();
    const retry = await raw('POST', '/api/appointments', { json: details });
    assert.equal(retry.status, 201, `the same booking works once the database is healthy again: ${retry.text}`);
    assert.ok(Date.now() - started < 5000, 'the booking lock was released by the failed attempt');
  });

  test('when a session cannot be saved, login fails with a generic JSON 500 and no cookie', async () => {
    const earlier = await snapshot();
    await stack.db.db.command({ collMod: 'sessions', validator: { neverPresent: { $exists: true } }, validationLevel: 'strict', validationAction: 'error' });
    try {
      await allowing5xx(async () => {
        const res = await raw('POST', '/api/login', { json: { password: TEST_ADMIN_PASSWORD } });
        assertJsonError(res, 500, 'login while sessions cannot be saved');
        assert.equal(issuedSession(res), null, 'no cookie for a session that does not exist');
        assert.ok(!/validation|document|mongo|session/i.test(res.text), 'nothing about the database');
      });
    } finally {
      await stack.db.db.command({ collMod: 'sessions', validator: {}, validationLevel: 'off' });
    }
    await assertUnchanged(earlier, 'failed login write', { sessions: true });
    const visitor = browser();
    assert.equal((await visitor.login()).status, 200, 'login works again afterwards');
    assert.equal((await visitor.post('/api/logout')).status, 200);
  });
});

// ===========================================================================
// 11. Privacy
// ===========================================================================
describe('11. personal data stays private', () => {
  test('a clash tells the second visitor nothing about the first', async () => {
    const first = booking({ name: 'Confidential Alpha Wolf', email: 'alpha.wolf.private@example.test' });
    const booked = await raw('POST', '/api/appointments', { json: first });
    assert.equal(booked.status, 201, booked.text);
    for (const time of [first.time, first.time.replace(':00', ':30')]) {
      const second = { name: 'Nosy Visitor', email: 'nosy@example.test', service: first.service, date: first.date, time };
      const res = await raw('POST', '/api/appointments', { json: second });
      assertJsonError(res, 409, `clash at ${time}`);
      assert.deepEqual(Object.keys(res.data), ['error']);
      for (const secret of [first.name, 'Confidential', 'Alpha', first.email, 'alpha.wolf', booked.data.appointmentId]) {
        assert.ok(!res.text.includes(secret), `the clash message must not contain ${secret}`);
      }
    }
  });

  test('validation errors never repeat what the visitor typed', async () => {
    const typed = {
      name: `Zebediah Marker ${'q'.repeat(120)}`,
      email: 'zebediah.marker.not-an-email',
      service: 'Secret Service Marker',
      date: '2026-13-45-marker',
      time: '25:61-marker',
      message: '',
    };
    for (const [method, p, client_] of [['POST', '/api/appointments', null], ['POST', '/api/contact', null], ['PUT', `/api/appointments/${seed.id}`, admin]]) {
      const res = client_ ? await client_.put(p, typed) : await raw(method, p, { json: typed });
      assertJsonError(res, 400, `${method} ${p}`);
      for (const marker of ['Zebediah', 'zebediah', 'Marker', 'marker', 'qqqq', '25:61', '2026-13']) {
        assert.ok(!res.text.includes(marker), `${method} ${p}: the error must not repeat "${marker}"`);
      }
    }
  });

  test('the public feed shows when something is booked and never who booked it', async () => {
    const feed = await raw('GET', '/api/public-appointments');
    assert.equal(feed.status, 200);
    assert.ok(Array.isArray(feed.data) && feed.data.length >= 1);
    for (const row of feed.data) {
      assert.deepEqual(Object.keys(row).sort(), ['date', 'service', 'time']);
      assert.ok([...SERVICES, 'Other'].includes(row.service));
      assert.match(row.date, /^\d{4}-\d{2}-\d{2}$/);
      assert.match(row.time, /^\d{2}:\d{2}$/);
    }
    assert.ok(feed.data.some((row) => row.date === seed.date && row.time === seed.time && row.service === seed.service), 'the seeded slot is shown');
    assertNoCustomerData(feed, 'public feed');
    assert.ok(!/@|"name"|"email"|"id"|"_id"|createdAt|reminder/i.test(feed.text), 'no personal fields in the feed');
  });

  test('odd rows in the database cannot leak through the public feed', async () => {
    const date = dateInDays(40);
    const rows = [
      { name: 'Leaky One', email: 'leaky.one@secret.test', service: 'Call Leaky One on 555-0100 <script>alert(1)</script>', date, time: '09:00' },
      { name: 'Leaky Two', email: 'leaky.two@secret.test', service: 'SEO', date, time: 'leaky.two@secret.test' },
      { name: 'Leaky Three', email: 'leaky.three@secret.test', service: 'SEO', date, time: '10:00<script>leaky</script>' },
      { name: 'Leaky Four', email: 'leaky.four@secret.test', service: { $ne: 'leaky' }, date, time: '11:00' },
      { name: 'Leaky Five', email: 'leaky.five@secret.test', service: 'SEO', date, time: '12:00', notes: 'leaky private note', phone: '555-0199' },
      { name: 'Leaky Six', email: 'leaky.six@secret.test', service: 'SEO', date: `${date} leaky`, time: '13:00' },
      { name: 'Leaky Seven', email: 'leaky.seven@secret.test', service: 'SEO', date, time: 1300 },
    ];
    await stack.collection('appointments').insertMany(rows.map((r) => ({ ...r, createdAt: new Date(), updatedAt: new Date() })));
    try {
      for (const p of ['/api/public-appointments', `/api/public-appointments?from=${date}&to=${date}`, '/api/public-appointments?from=2000-01-01&to=2100-12-31']) {
        const feed = await raw('GET', p);
        assert.equal(feed.status, 200, p);
        assert.ok(!/leaky|secret\.test|555-0|<script>/i.test(feed.text), `${p}: nothing from the odd rows leaks`);
        for (const row of feed.data) {
          assert.deepEqual(Object.keys(row).sort(), ['date', 'service', 'time'], p);
          assert.ok([...SERVICES, 'Other'].includes(row.service), `${p}: service is one of the three or "Other" (got ${JSON.stringify(row.service)})`);
          assert.match(row.time, /^\d{2}:\d{2}$/, p);
        }
        const day = feed.data.filter((row) => row.date === date);
        assert.ok(day.some((row) => row.service === 'Other' && row.time === '09:00'), `${p}: an unknown service is shown as "Other"`);
        assert.ok(day.some((row) => row.service === 'SEO' && row.time === '12:00'), `${p}: extra fields are dropped, the slot is shown`);
        assert.ok(!day.some((row) => row.time === '13:00'), `${p}: a row with an unusable date or time is left out`);
      }
    } finally {
      await stack.collection('appointments').deleteMany({ email: /@secret\.test$/ });
    }
  });

  test('/api/config and the other public answers hold settings, not secrets', async () => {
    const config = await raw('GET', '/api/config');
    assert.equal(config.status, 200);
    assert.deepEqual(Object.keys(config.data).sort(), ['appointmentMinutes', 'lastBookableDate', 'services', 'timezone', 'timezoneLabel', 'today']);
    assert.deepEqual(config.data.services, [{ value: 'Web Design', label: 'Web Design' }, { value: 'Development', label: 'Development' }, { value: 'SEO', label: 'SEO & Analytics' }]);
    const health = await raw('GET', '/api/health');
    assert.deepEqual(health.data, { status: 'ok' });
    const session = await raw('GET', '/api/session');
    assert.deepEqual(session.data, { authenticated: false });
    const adminSession = await raw('GET', '/api/session', { headers: { cookie: `admin_session=${adminToken}` } });
    assert.deepEqual(adminSession.data, { authenticated: true }, 'the session check returns a flag and nothing else');
    for (const res of [config, health, session, adminSession]) {
      for (const secret of [TEST_ADMIN_PASSWORD, SMTP_PASSWORD, stack.mongoUri, TEST_OWNER_INBOX, TEST_SENDER, adminToken, 'mongodb', 'smtp', String(stack.mail.port)]) {
        assert.ok(!res.text.includes(secret), `a public answer must not contain ${secret.slice(0, 12)}...`);
      }
      assertNoCustomerData(res, 'public answer');
    }
  });

  test('a successful booking answer gives back an id and nothing about other customers', async () => {
    const details = booking({ name: 'Minimal Answer', email: 'minimal.answer@example.test' });
    const res = await raw('POST', '/api/appointments', { json: details });
    assert.equal(res.status, 201, res.text);
    assert.deepEqual(Object.keys(res.data).sort(), ['appointmentId', 'emailSent', 'success']);
    assertNoCustomerData(res, 'booking answer');
    const contact = await raw('POST', '/api/contact', { json: { name: 'Minimal Answer', email: 'minimal.answer@example.test', message: 'Hello' } });
    assert.deepEqual(contact.data, { success: true });
    assert.ok(!contact.text.includes(TEST_OWNER_INBOX), 'the owner inbox is not revealed');
  });
});

// ===========================================================================
// 12. Abuse that must not crash or hang the server
// ===========================================================================
describe('12. hostile input never crashes the server', () => {
  const alive = async (label) => {
    const health = await raw('GET', '/api/health');
    assert.equal(health.status, 200, `${label}: the server still answers`);
    assert.deepEqual(health.data, { status: 'ok' }, label);
    assert.equal(stack.app.exited(), null, `${label}: the server process is still running`);
  };

  test('deeply nested, repetitive and odd JSON is refused calmly', async () => {
    const jsonType = { 'content-type': 'application/json' };
    const bodies = [
      ['5000 nested arrays', '['.repeat(5000) + ']'.repeat(5000)],
      ['1500 nested objects', '{"a":'.repeat(1500) + '1' + '}'.repeat(1500)],
      ['a name nested 1000 deep', `{"name":${'['.repeat(1000)}"x"${']'.repeat(1000)},"email":"a@example.test","service":"SEO","date":"${dateInDays(9)}","time":"10:00"}`],
      ['1100 keys', `{${Array.from({ length: 1100 }, (_, i) => `"k${i}":1`).join(',')}}`],
      ['the same key 1000 times', `{${Array.from({ length: 1000 }, () => '"name":1').join(',')}}`],
      ['huge numbers', '{"name":1e400,"email":-1e400,"service":1e-400,"date":123456789012345678901234567890,"time":0.1}'],
      ['an empty key', '{"":"x","name":{"":{"":{}}}}'],
      ['lone surrogates', '{"name":"\\ud800","email":"\\udfff@example.test","service":"\\ud83d","date":"\\udc00","time":"\\ud800\\ud800"}'],
      ['escaped control characters', '{"name":"\\u0000\\u0001\\u0002","email":"\\u0000@example.test","service":"SEO\\u0000","date":"\\u0000","time":"\\u0000"}'],
      ['9 kB of whitespace then an object', `${' '.repeat(9000)}{}`],
      ['unicode escapes for the keys', '{"\\u006eame":{"$gt":""},"\\u0065mail":{"$gt":""}}'],
    ];
    const earlier = await snapshot();
    for (const [label, body] of bodies) {
      assert.ok(Buffer.byteLength(body) < 10240, `${label} fits in the 10 kB limit (${Buffer.byteLength(body)})`);
      for (const [method, p, headers] of [
        ['POST', '/api/appointments', jsonType],
        ['POST', '/api/contact', jsonType],
        ['POST', '/api/login', jsonType],
        ['PUT', `/api/appointments/${seed.id}`, { ...jsonType, cookie: `admin_session=${adminToken}` }],
      ]) {
        const res = await raw(method, p, { body, headers });
        assertJsonError(res, [400, 401], `${label} -> ${method} ${p}`);
        assert.equal(issuedSession(res), null);
      }
    }
    await assertUnchanged(earlier, 'odd JSON', { sessions: true });
    await alive('odd JSON');
  });

  test('1 MB bodies are refused with 413 on every route, with or without a length header', async () => {
    const big = JSON.stringify({ name: 'x'.repeat(1024 * 1024), email: 'big@example.test', service: 'SEO', date: dateInDays(9), time: '10:00', message: 'y', password: 'z' });
    const pieces = [];
    for (let i = 0; i < big.length; i += 64 * 1024) pieces.push(big.slice(i, i + 64 * 1024));
    const target = await raw('POST', '/api/appointments', { json: booking({ name: 'Big Body Target', email: 'big.target@example.test' }) });
    assert.equal(target.status, 201, target.text);
    const targetPath = `/api/appointments/${target.data.appointmentId}`;
    const earlier = await snapshot();
    const routes = [
      ['POST', '/api/appointments', {}],
      ['POST', '/api/contact', {}],
      ['POST', '/api/login', {}],
      ['POST', '/api/logout', {}],
      ['PUT', targetPath, { cookie: `admin_session=${adminToken}` }],
      ['PUT', targetPath, {}],
      ['DELETE', targetPath, { cookie: `admin_session=${adminToken}` }],
      ['DELETE', targetPath, {}],
      ['POST', '/api/nope', {}],
    ];
    // The server refuses before it has read everything and then closes the connection. A visitor
    // who is still uploading at that moment may see the closed connection instead of the answer.
    const cutOff = (res) => res.status === 0 && ['ECONNRESET', 'EPIPE', 'ECONNABORTED'].includes(res.error);
    let answered = 0;
    for (const [method, p, extra] of routes) {
      const headers = { 'content-type': 'application/json', ...extra };
      const uploads = [
        ['with Content-Length', { body: big, headers }],
        // Node only announces chunks by itself for POST and PUT. Without the header a DELETE would be
        // sent as a request without a body, followed by a megabyte of garbage.
        ['chunked', { parts: pieces, headers: { ...headers, 'transfer-encoding': 'chunked' } }],
      ];
      for (const [how, options] of uploads) {
        const res = await raw(method, p, options);
        if (!cutOff(res)) {
          answered += 1;
          assertJsonError(res, [413, 401], `${method} ${p} ${how}`);
        }
        assert.equal(issuedSession(res), null);
        assert.ok(await findAppointment(target.data.appointmentId), `${method} ${p} ${how}: the appointment is still there`);
      }
    }
    assert.ok(answered >= routes.length, `most uploads are told why they were refused (${answered} of ${routes.length * 2})`);
    await assertUnchanged(earlier, '1 MB bodies', { sessions: true });
    await alive('1 MB bodies');
  });

  test('a compressed body that expands far beyond the limit is refused quickly', async () => {
    const bomb = zlib.gzipSync(Buffer.alloc(20 * 1024 * 1024, 0x20));
    assert.ok(bomb.length < 64 * 1024, 'the attack itself is small on the wire');
    for (const [encoding, payload] of [['gzip', bomb], ['deflate', zlib.deflateSync(Buffer.alloc(20 * 1024 * 1024, 0x20))], ['br', zlib.brotliCompressSync(Buffer.alloc(8 * 1024 * 1024, 0x20))]]) {
      const started = Date.now();
      const res = await raw('POST', '/api/appointments', { body: payload, headers: { 'content-type': 'application/json', 'content-encoding': encoding } });
      assertJsonError(res, [413, 415, 400], `${encoding} bomb`);
      assert.ok(Date.now() - started < 5000, `${encoding} bomb: answered in ${Date.now() - started} ms`);
    }
    const small = zlib.gzipSync(Buffer.from('{}'));
    const ok = await raw('POST', '/api/appointments', { body: small, headers: { 'content-type': 'application/json', 'content-encoding': 'gzip' } });
    assertJsonError(ok, [400, 415], 'a small compressed body');
    await alive('compressed bodies');
  });

  test('a valid booking sent with the wrong content type is not accepted', async () => {
    const types = ['text/plain', 'text/plain;charset=UTF-8', 'text/html', 'text/json', 'application/xml', 'application/x-www-form-urlencoded',
      'multipart/form-data; boundary=----x', 'application/octet-stream', 'application/jsonp', 'application/x-json', 'application/csp-report',
      'application/json5', 'application/ld+json', 'application/problem+json', 'application/json-patch+json', 'application/jsonlines', 'application/json/x', 'x-application/json',
      'text/plain; application/json', 'application/json; charset=bogus', 'application/json; charset=iso-8859-1', 'application/json, text/plain', 'image/png', '*/*', 'application/*', 'json', ''];
    const earlier = await snapshot();
    for (const type of types) {
      const label = `Content-Type ${JSON.stringify(type)}`;
      const headers = { 'content-type': type };
      const booked = await raw('POST', '/api/appointments', { body: JSON.stringify(booking({ name: 'Wrong Type', email: 'wrong.type@example.test' })), headers });
      assertJsonError(booked, [400, 415], `${label} -> booking`);
      const contact = await raw('POST', '/api/contact', { body: JSON.stringify({ name: 'Wrong Type', email: 'wrong.type@example.test', message: 'Hello' }), headers });
      assertJsonError(contact, [400, 415], `${label} -> contact`);
      const login = await raw('POST', '/api/login', { body: JSON.stringify({ password: TEST_ADMIN_PASSWORD }), headers });
      assertJsonError(login, [400, 401, 415], `${label} -> login`);
      assert.equal(issuedSession(login), null, `${label}: no session`);
      const edit = await raw('PUT', `/api/appointments/${seed.id}`, { body: JSON.stringify({ name: 'Wrong Type Edit' }), headers: { ...headers, cookie: `admin_session=${adminToken}` } });
      assertJsonError(edit, [400, 415], `${label} -> admin edit`);
    }
    const form = await raw('POST', '/api/appointments', {
      body: `name=Form+Poster&email=form%40example.test&service=SEO&date=${dateInDays(9)}&time=10%3A00`,
      headers: { 'content-type': 'application/x-www-form-urlencoded' },
    });
    assertJsonError(form, [400, 415], 'a real HTML form post');
    await assertUnchanged(earlier, 'wrong content types', { sessions: true });

    // The proper type still works whatever its letter case or parameters.
    const proper = await raw('POST', '/api/contact', { body: JSON.stringify({ name: 'Right Type', email: 'right.type@example.test', message: 'Hello' }), headers: { 'content-type': 'APPLICATION/JSON; CHARSET=UTF-8' } });
    assert.equal(proper.status, 200, proper.text);
    await alive('wrong content types');
  });

  test('JSON in another Unicode encoding is refused or read as ordinary text, never a way around the checks', async () => {
    // "+ADw-" is "<" and "+AAo-" is a line break in UTF-7, a trick against filters that only look at the raw bytes.
    const post = (json, type) => hit(second.baseUrl, 'POST', '/api/contact', { body: JSON.stringify(json), headers: { 'content-type': type } });
    for (const type of ['application/json; charset=utf-7', 'application/json; charset=utf-7-imap', 'application/json; charset="UTF-7"']) {
      const markup = await mailedBy(() => post({ name: 'Seven Bits', email: 'utf7@example.test', message: 'Hi +ADw-script+AD4-alert(1)+ADw-/script+AD4-' }, type));
      assert.ok([200, 400, 415].includes(markup.res.status), `${type}: ${markup.res.status} ${markup.res.text}`);
      assert.equal(markup.sent.length, markup.res.status === 200 ? 1 : 0, type);
      for (const mail of markup.sent) {
        assertCleanDelivery(mail, { rcpt: TEST_OWNER_INBOX, replyTo: ['utf7@example.test'], label: type });
        assert.ok(!htmlTags(mail.html).includes('script'), `${type}: no markup reaches the email`);
      }
      const breaks = await mailedBy(() => post({ name: 'Eve+AA0ACg-Bcc: attacker+AEA-evil.test', email: 'utf7@example.test', message: 'Hi' }, type));
      assert.ok([200, 400, 415].includes(breaks.res.status), `${type}: ${breaks.res.status} ${breaks.res.text}`);
      for (const mail of breaks.sent) assertCleanDelivery(mail, { rcpt: TEST_OWNER_INBOX, replyTo: ['utf7@example.test'], label: `${type}, line break in the name` });
    }
    await alive('other encodings');
  });

  test('unusual HTTP methods get an error, never data, and change nothing', async () => {
    const usual = ['GET', 'HEAD', 'POST', 'PUT', 'PATCH', 'DELETE', 'CONNECT'];
    const methods = [...http.METHODS.filter((m) => !usual.includes(m)), 'FOO', 'DEBUG', 'TRACK', 'BREW', 'GETT', 'DELETEALL'];
    assert.ok(methods.includes('TRACE') && methods.includes('OPTIONS') && methods.includes('PROPFIND'));
    const cookie = `admin_session=${adminToken}`;
    const earlier = await snapshot();
    const problems = [];
    for (const method of methods) {
      for (const [p, headers] of [
        ['/api/appointments', {}],
        ['/api/appointments', { cookie }],
        [`/api/appointments/${seed.id}`, { cookie }],
        ['/api/logs', { cookie }],
        ['/api/login', {}],
        ['/', {}],
        ['/admin.html', {}],
      ]) {
        const res = await raw(method, p, { headers: { ...headers, 'x-secret-echo': 'echo-marker-93411' } });
        const label = `${method} ${p}${headers.cookie ? ' (as admin)' : ''}`;
        if (!(res.status === 0 || (res.status >= 400 && res.status < 500))) problems.push(`${label}: status ${res.status}`);
        if ([seed.name, seed.email].some((s) => res.text.includes(s))) problems.push(`${label}: customer data in the answer`);
        if (res.text.includes('echo-marker-93411') || headerDump(res).includes('echo-marker-93411')) problems.push(`${label}: the request was echoed back`);
        if (looksLikeAdminPage(res.text)) problems.push(`${label}: the dashboard was served`);
        if (issuedSession(res)) problems.push(`${label}: a session was handed out`);
      }
    }
    assert.deepEqual(problems, []);
    await assertUnchanged(earlier, 'unusual methods', { sessions: true });
    await alive('unusual methods');
  });

  test('broken, hostile and half-finished HTTP on the raw socket is survived', async () => {
    const port = new URL(stack.baseUrl).port;
    const host = `Host: 127.0.0.1:${port}\r\n`;
    const manyHeaders = Array.from({ length: 3000 }, (_, i) => `X-Flood-${i}: ${i}\r\n`).join('');
    const cases = [
      ['random bytes', crypto.randomBytes(2048)],
      ['zero bytes', Buffer.alloc(1024)],
      ['a TLS hello on the plain port', Buffer.from('16030100c8010000c40303' + '00'.repeat(60), 'hex')],
      ['an HTTP/2 preface', 'PRI * HTTP/2.0\r\n\r\nSM\r\n\r\n'],
      ['an unknown HTTP version', `GET /api/appointments HTTP/9.9\r\n${host}\r\n`],
      ['HTTP/0.9 style', 'GET /api/appointments\r\n\r\n'],
      ['HTTP/1.0 without a Host', 'GET /api/appointments HTTP/1.0\r\n\r\n'],
      ['only blank lines', '\r\n\r\n\r\n\r\n'],
      ['a lower-case method', `get /api/appointments HTTP/1.1\r\n${host}\r\n`],
      ['a space in the path', `GET /api/appoint ments HTTP/1.1\r\n${host}\r\n`],
      ['a tab in the path', `GET /api/appointments\t HTTP/1.1\r\n${host}\r\n`],
      ['a NUL in the path', `GET /api/appointments\u0000.html HTTP/1.1\r\n${host}\r\n`],
      ['a header without a colon', `GET /api/appointments HTTP/1.1\r\n${host}BrokenHeader\r\n\r\n`],
      ['a NUL in a header', `GET /api/appointments HTTP/1.1\r\n${host}X-A: a\u0000b\r\n\r\n`],
      ['a folded header', `GET /api/appointments HTTP/1.1\r\n${host}X-A: a\r\n  folded: true\r\n\r\n`],
      ['bare LF line endings', `GET /api/appointments HTTP/1.1\n${host.replace('\r\n', '\n')}\n`],
      ['two Host headers', `GET /api/appointments HTTP/1.1\r\n${host}Host: evil.example\r\n\r\n`],
      ['no Host header on HTTP/1.1', 'GET /api/appointments HTTP/1.1\r\n\r\n'],
      ['an absolute URL for another host', `GET http://evil.example/api/appointments HTTP/1.1\r\n${host}\r\n`],
      ['an asterisk target', `OPTIONS * HTTP/1.1\r\n${host}\r\n`],
      ['a CONNECT tunnel request', `CONNECT 127.0.0.1:27017 HTTP/1.1\r\n${host}\r\n`],
      ['a websocket upgrade', `GET /api/appointments HTTP/1.1\r\n${host}Connection: Upgrade\r\nUpgrade: websocket\r\nSec-WebSocket-Key: dGhlIHNhbXBsZSBub25jZQ==\r\nSec-WebSocket-Version: 13\r\n\r\n`],
      ['an h2c upgrade', `GET /api/appointments HTTP/1.1\r\n${host}Connection: Upgrade, HTTP2-Settings\r\nUpgrade: h2c\r\nHTTP2-Settings: AAMAAABkAARAAAAAAAIAAAAA\r\n\r\n`],
      ['Content-Length and Transfer-Encoding together (smuggling)', `POST /api/contact HTTP/1.1\r\n${host}Content-Type: application/json\r\nContent-Length: 4\r\nTransfer-Encoding: chunked\r\n\r\n0\r\n\r\nGET /api/appointments HTTP/1.1\r\n${host}\r\n`],
      ['two different Content-Length headers', `POST /api/contact HTTP/1.1\r\n${host}Content-Type: application/json\r\nContent-Length: 2\r\nContent-Length: 50\r\n\r\n{}`],
      ['a negative Content-Length', `POST /api/contact HTTP/1.1\r\n${host}Content-Type: application/json\r\nContent-Length: -1\r\n\r\n{}`],
      ['a non-numeric Content-Length', `POST /api/contact HTTP/1.1\r\n${host}Content-Type: application/json\r\nContent-Length: two\r\n\r\n{}`],
      ['an enormous Content-Length and no body', `POST /api/contact HTTP/1.1\r\n${host}Content-Type: application/json\r\nContent-Length: 99999999999\r\n\r\n`],
      ['an obfuscated Transfer-Encoding', `POST /api/contact HTTP/1.1\r\n${host}Content-Type: application/json\r\nTransfer-Encoding: xchunked\r\n\r\n2\r\n{}\r\n0\r\n\r\n`],
      ['an invalid chunk size', `POST /api/contact HTTP/1.1\r\n${host}Content-Type: application/json\r\nTransfer-Encoding: chunked\r\n\r\nZZZ\r\n{}\r\n0\r\n\r\n`],
      ['a gigantic chunk size', `POST /api/contact HTTP/1.1\r\n${host}Content-Type: application/json\r\nTransfer-Encoding: chunked\r\n\r\nFFFFFFFFFFFFFFFF\r\n{}`],
      ['3000 headers', `GET /api/appointments HTTP/1.1\r\n${host}${manyHeaders}\r\n`],
      ['a 100 kB header value', `GET /api/appointments HTTP/1.1\r\n${host}X-Big: ${'a'.repeat(100000)}\r\n\r\n`],
      ['a 100 kB request line', `GET /${'a'.repeat(100000)} HTTP/1.1\r\n${host}\r\n`],
      ['Expect: 100-continue with a huge length', `POST /api/appointments HTTP/1.1\r\n${host}Content-Type: application/json\r\nContent-Length: 50000000\r\nExpect: 100-continue\r\n\r\n`],
      ['two pipelined admin requests', `GET /api/appointments HTTP/1.1\r\n${host}\r\nGET /api/logs HTTP/1.1\r\n${host}\r\n`],
      ['headers that never finish', `GET /api/appointments HTTP/1.1\r\n${host}X-Slow: `],
      ['a body that never finishes', `POST /api/appointments HTTP/1.1\r\n${host}Content-Type: application/json\r\nContent-Length: 500\r\n\r\n{"name":"`],
      ['a request line that never finishes', 'GET /api/appoin'],
    ];
    const earlier = await snapshot();
    const answers = await Promise.all(cases.map(([, payload]) => rawSocket(stack.baseUrl, payload)));
    cases.forEach(([label], i) => {
      const answer = answers[i];
      assert.ok(!/^HTTP\/1\.[01] 5\d\d/m.test(answer), `${label}: no 5xx (got ${answer.slice(0, 60)})`);
      assert.ok(!/^HTTP\/1\.[01] 2\d\d/.test(answer) || !answer.includes('"name"'), `${label}: no data`);
      assert.ok(![seed.name, seed.email].some((s) => answer.includes(s)), `${label}: no customer data`);
      assertNoInternals(answer.split(/\r\n\r\n/).slice(1).join('\n'), label);
    });
    const smuggling = answers[cases.findIndex(([label]) => label.includes('smuggling'))];
    assert.ok(count(smuggling, 'HTTP/1.1 ') <= 1, 'the smuggled second request was not answered');
    assert.match(smuggling, /^HTTP\/1\.1 400/, 'conflicting length headers are a bad request');
    const tunnel = answers[cases.findIndex(([label]) => label.includes('CONNECT'))];
    assert.ok(!/^HTTP\/1\.[01] 200/.test(tunnel), 'no tunnel is opened');
    await assertUnchanged(earlier, 'raw socket abuse', { sessions: true });
    await alive('raw socket abuse');
  });

  test('idle and stalled connections do not block other visitors', async () => {
    const target = new URL(stack.baseUrl);
    const sockets = [];
    try {
      for (let i = 0; i < 150; i += 1) {
        const socket = net.connect({ host: target.hostname, port: Number(target.port) });
        socket.on('error', () => {});
        socket.on('connect', () => socket.write(i % 2 ? `GET /api/health HTTP/1.1\r\nHost: ${target.host}\r\nX-Stall: ` : `POST /api/appointments HTTP/1.1\r\nHost: ${target.host}\r\nContent-Type: application/json\r\nContent-Length: 9000\r\n\r\n{"name":"`));
        sockets.push(socket);
      }
      await sleep(200);
      const started = Date.now();
      const results = await Promise.all([
        raw('GET', '/api/health'),
        raw('GET', '/api/public-appointments'),
        raw('GET', '/'),
        raw('POST', '/api/contact', { json: { name: 'Patient Visitor', email: 'patient@example.test', message: 'Still here' } }),
      ]);
      for (const res of results) assert.equal(res.status, 200, `served while 150 connections stall: ${res.status} ${res.error || ''}`);
      assert.ok(Date.now() - started < 5000, `served promptly (${Date.now() - started} ms)`);
    } finally {
      for (const socket of sockets) socket.destroy();
    }
    await alive('stalled connections');
  });

  test('inputs built to make a regular expression crawl are answered promptly', async () => {
    const day = dateInDays(9);
    // Each of these fits in the 10 kB limit, so it really reaches the patterns. (In JSON a tab or a
    // line break takes two bytes, and so does a no-break space.)
    const slow = [
      ['email', `a@${'a-'.repeat(125)}.`],
      ['email', `a@${'a.'.repeat(125)}!`],
      ['email', `${'a'.repeat(64)}@${'a'.repeat(180)}!`],
      ['email', `a@${'a'.repeat(61)}.${'a'.repeat(61)}.${'a'.repeat(61)}.${'a'.repeat(61)}-`],
      ['email', '@'.repeat(254)],
      ['email', `a@${'.'.repeat(250)}`],
      ['email', `a@${'-'.repeat(250)}`],
      ['email', `${'a@'.repeat(4000)}`],
      ['email', `a@b.${'c'.repeat(9000)}`],
      ['name', `a${' \t'.repeat(3300)}b`],
      ['name', '\u00a0'.repeat(5000)],
      ['name', `${' '.repeat(4000)}x${' '.repeat(4000)}`],
      ['time', '1'.repeat(9000)],
      ['time', `10:00${':00'.repeat(3000)}`],
      ['time', `${' '.repeat(9000)}10:00`],
      ['time', `10:00.${'9'.repeat(9000)}`],
      ['date', '2'.repeat(9000)],
      ['date', '2030-01-01'.repeat(900)],
      ['date', `${'-'.repeat(9000)}`],
      ['service', 'Web Design'.repeat(900)],
    ];
    const earlier = await snapshot();
    for (const [field, value] of slow) {
      const body = { name: 'Regex Prober', email: 'regex@example.test', date: day, time: '10:00', service: 'not-a-service', [field]: value };
      assert.ok(Buffer.byteLength(JSON.stringify(body)) <= 10240, `${field} of ${value.length} characters fits in the 10 kB limit`);
      const started = Date.now();
      const res = await raw('POST', '/api/appointments', { json: body });
      const took = Date.now() - started;
      assertJsonError(res, 400, `${field} of ${value.length} characters`);
      assert.ok(took < 2500, `${field} of ${value.length} characters took ${took} ms`);
      const edit = await admin.put(`/api/appointments/${seed.id}`, { [field]: value, service: 'not-a-service' });
      assertJsonError(edit, 400, `edit ${field} of ${value.length} characters`);
    }
    for (const message of [`a${' \n'.repeat(3300)}`, '\t'.repeat(5000), `${'<'.repeat(4000)}${'>'.repeat(4000)}`]) {
      const json = { name: 'Regex Prober', email: 'not-an-email', message };
      assert.ok(Buffer.byteLength(JSON.stringify(json)) <= 10240, `message of ${message.length} characters fits in the 10 kB limit`);
      const started = Date.now();
      const res = await raw('POST', '/api/contact', { json });
      assertJsonError(res, 400, `message of ${message.length} characters`);
      assert.ok(Date.now() - started < 2500, 'answered promptly');
    }
    // The size that counts is the size on the wire: 8802 characters can be more than 10 kB.
    for (const name of [`a${' \t'.repeat(4400)}b`, '\u00a0'.repeat(9000), '\u{1f600}'.repeat(2600)]) {
      const started = Date.now();
      const res = await raw('POST', '/api/appointments', { json: { name, email: 'regex@example.test', date: day, time: '10:00', service: 'SEO' } });
      assertJsonError(res, 413, `a name of ${name.length} characters that is too large once encoded`);
      assert.ok(Date.now() - started < 2500, 'answered promptly');
    }
    await assertUnchanged(earlier, 'slow-regex inputs');
    await alive('slow-regex inputs');
  });

  test('a burst of 300 mixed hostile requests is absorbed', async () => {
    const earlier = await snapshot();
    const cookie = `admin_session=${adminToken}`;
    const kinds = [
      () => raw('GET', '/api/appointments'),
      () => raw('GET', '/api/logs', { headers: { cookie: 'admin_session=garbage' } }),
      () => raw('POST', '/api/appointments', { json: { name: { $gt: '' } } }),
      () => raw('POST', '/api/appointments', { body: '{"oops', headers: { 'content-type': 'application/json' } }),
      () => raw('POST', '/api/contact', { json: { name: 'x', email: 'bad', message: '' }, headers: { origin: EVIL_ORIGIN } }),
      () => raw('PUT', `/api/appointments/${seed.id}`, { json: { name: 'Burst' } }),
      () => raw('DELETE', `/api/appointments/${seed.id}`, { headers: { origin: EVIL_ORIGIN, cookie } }),
      () => raw('GET', '/..%2f.env'),
      () => raw('GET', '/api/public-appointments?from[$gt]='),
      () => raw('TRACE', '/api/health'),
      () => raw('POST', '/api/login', { json: { password: ['x'] } }),
      () => raw('GET', '/api/appointments', { headers: { cookie } }),
    ];
    const results = await Promise.all(Array.from({ length: 300 }, (_, i) => kinds[i % kinds.length]()));
    const statuses = results.map((r) => r.status);
    assert.ok(statuses.every((s) => s >= 200 && s < 500), `every request was answered without a server error: ${[...new Set(statuses)].join(', ')}`);
    results.forEach((res, i) => {
      if (i % kinds.length === kinds.length - 1) assert.equal(res.status, 200, 'the real admin is still served during the burst');
      else if (i % kinds.length !== 8) assert.ok(res.status >= 400, `hostile request ${i % kinds.length} was refused (${res.status})`);
    });
    await assertUnchanged(earlier, 'burst', { sessions: true });
    await alive('burst');
  });
});

// ===========================================================================
// 13. Session cookie
// ===========================================================================
describe('13. the session cookie', () => {
  function cookieParts(res) {
    const lines = setCookies(res).filter((line) => /^admin_session=/i.test(line));
    assert.equal(lines.length, 1, 'exactly one admin_session cookie is set');
    const [pair, ...attrs] = lines[0].split(';').map((s) => s.trim());
    const attributes = new Map(attrs.map((a) => {
      const eq = a.indexOf('=');
      return eq === -1 ? [a.toLowerCase(), true] : [a.slice(0, eq).toLowerCase(), a.slice(eq + 1)];
    }));
    return { value: pair.slice(pair.indexOf('=') + 1), attributes };
  }

  test('is HttpOnly, SameSite=Strict, host-only, limited to the session length, and Secure exactly when the visitor used HTTPS', async () => {
    const plain = await raw('POST', '/api/login', { json: { password: TEST_ADMIN_PASSWORD } });
    assert.equal(plain.status, 200, plain.text);
    const http_ = cookieParts(plain);
    assert.ok(http_.value.length >= 32, 'the token is long');
    assert.equal(http_.attributes.get('httponly'), true, 'HttpOnly');
    assert.equal(String(http_.attributes.get('samesite')).toLowerCase(), 'strict', 'SameSite=Strict');
    assert.equal(http_.attributes.get('path'), '/', 'Path=/');
    assert.ok(!http_.attributes.has('domain'), 'no Domain attribute (host-only cookie)');
    assert.equal(Number(http_.attributes.get('max-age')), 8 * 3600, 'Max-Age is SESSION_HOURS');
    assert.ok(!http_.attributes.has('secure'), 'not Secure on plain HTTP (the browser would drop it)');
    assert.ok(!plain.text.includes(http_.value), 'the token is not in the response body');

    const proxied = await raw('POST', '/api/login', { json: { password: TEST_ADMIN_PASSWORD }, headers: { 'x-forwarded-proto': 'https' } });
    assert.equal(proxied.status, 200);
    const https_ = cookieParts(proxied);
    assert.equal(https_.attributes.get('secure'), true, 'Secure when X-Forwarded-Proto is https');
    assert.equal(https_.attributes.get('httponly'), true);
    assert.equal(String(https_.attributes.get('samesite')).toLowerCase(), 'strict');

    for (const [res, secure] of [[plain, false], [proxied, true]]) {
      const token = cookieParts(res).value;
      const headers = { cookie: `admin_session=${token}`, ...(secure ? { 'x-forwarded-proto': 'https' } : {}) };
      const out = await raw('POST', '/api/logout', { headers });
      assert.equal(out.status, 200);
      const cleared = cookieParts(out);
      assert.equal(cleared.value, '', 'logout clears the cookie');
      assert.equal(Number(cleared.attributes.get('max-age')), 0);
      assert.equal(cleared.attributes.get('httponly'), true);
      assert.equal(cleared.attributes.has('secure'), secure, 'the clearing cookie matches the original');
    }
  });

  test('tokens differ on every login and cannot be predicted from one another', async () => {
    const tokens = [];
    for (let i = 0; i < 12; i += 1) {
      const res = await raw('POST', '/api/login', { json: { password: TEST_ADMIN_PASSWORD } });
      assert.equal(res.status, 200);
      const token = issuedSession(res);
      assert.ok(token);
      assert.ok(!res.text.includes(token));
      tokens.push(token);
    }
    assert.equal(new Set(tokens).size, tokens.length, 'all tokens differ');
    const length = tokens[0].length;
    for (const token of tokens) {
      assert.equal(token.length, length, 'tokens have a fixed length');
      assert.ok(token.length >= 32, 'at least 128 bits when written as hex');
      assert.match(token, /^[A-Za-z0-9_-]+$/, 'cookie-safe characters only');
      assert.ok(!token.includes(TEST_ADMIN_PASSWORD), 'not built from the password');
      for (const derived of [sha256hex(TEST_ADMIN_PASSWORD), sha256hex(`session:${TEST_ADMIN_PASSWORD}`), crypto.createHash('md5').update(TEST_ADMIN_PASSWORD).digest('hex')]) {
        assert.ok(!token.includes(derived.slice(0, 16)) && !derived.includes(token.slice(0, 16)), 'not a hash of the password');
      }
    }
    for (let i = 0; i < tokens.length; i += 1) {
      for (let j = i + 1; j < tokens.length; j += 1) {
        const [a, b] = [tokens[i], tokens[j]];
        let same = 0;
        for (let k = 0; k < length; k += 1) if (a[k] === b[k]) same += 1;
        assert.ok(same <= length * 0.4, `tokens ${i} and ${j} agree in ${same} of ${length} positions`);
        assert.notEqual(a.slice(0, 8), b.slice(0, 8), 'no shared prefix');
        assert.notEqual(a.slice(-8), b.slice(-8), 'no shared suffix');
      }
    }
    for (let k = 0; k < length; k += 1) {
      assert.ok(new Set(tokens.map((t) => t[k])).size >= 3, `position ${k} varies between tokens`);
    }
    if (tokens.every((t) => /^[0-9a-f]+$/i.test(t))) {
      for (let i = 1; i < tokens.length; i += 1) {
        const diff = BigInt(`0x${tokens[i]}`) - BigInt(`0x${tokens[i - 1]}`);
        const distance = diff < 0n ? -diff : diff;
        assert.ok(distance > 2n ** 64n, 'consecutive tokens are not close together as numbers (not a counter or a clock)');
      }
    }
    for (const token of tokens) {
      const out = await raw('POST', '/api/logout', { headers: { cookie: `admin_session=${token}` } });
      assert.equal(out.status, 200);
    }
  });

  test('neither the token nor any password is stored in the database', async () => {
    const res = await raw('POST', '/api/login', { json: { password: TEST_ADMIN_PASSWORD } });
    const token = issuedSession(res);
    assert.ok(token);
    for (const name of ['sessions', 'appointments', 'logs', 'locks']) {
      const dump = JSON.stringify(await stack.collection(name).find().toArray());
      for (const secret of [TEST_ADMIN_PASSWORD, SECOND_PASSWORD, SMTP_PASSWORD, token, adminToken]) {
        assert.ok(!dump.includes(secret), `the "${name}" collection must not contain a password or a live token`);
      }
    }
    const [doc] = await stack.collection('sessions').find().sort({ _id: -1 }).limit(1).toArray();
    assert.ok(doc.expiresAt instanceof Date, 'a session has an expiry time');
    const hours = (doc.expiresAt.getTime() - Date.now()) / 3600000;
    assert.ok(hours > 7.9 && hours <= 8.01, `a session lasts SESSION_HOURS (got ${hours.toFixed(3)} h)`);
    await raw('POST', '/api/logout', { headers: { cookie: `admin_session=${token}` } });
  });

  test('a visitor cannot choose the session token (no session fixation)', async () => {
    const chosen = crypto.randomBytes(32).toString('hex');
    const res = await raw('POST', '/api/login', { json: { password: TEST_ADMIN_PASSWORD }, headers: { cookie: `admin_session=${chosen}` } });
    assert.equal(res.status, 200);
    const token = issuedSession(res);
    assert.ok(token);
    assert.notEqual(token, chosen, 'the server issues its own token');
    assertJsonError(await raw('GET', '/api/appointments', { headers: { cookie: `admin_session=${chosen}` } }), 401, 'the chosen token');
    assert.equal((await raw('GET', '/api/appointments', { headers: { cookie: `admin_session=${token}` } })).status, 200);
    // Logging in again while logged in gives a fresh token as well.
    const again = await raw('POST', '/api/login', { json: { password: TEST_ADMIN_PASSWORD }, headers: { cookie: `admin_session=${token}` } });
    assert.notEqual(issuedSession(again), token, 'a new login never reuses the old token');
    for (const t of [token, issuedSession(again)]) await raw('POST', '/api/logout', { headers: { cookie: `admin_session=${t}` } });
  });

  test('a logged-out session cannot view, edit or delete', async () => {
    const target = await raw('POST', '/api/appointments', { json: booking({ name: 'Logout Target', email: 'logout.target@example.test' }) });
    assert.equal(target.status, 201);
    const temp = browser();
    assert.equal((await temp.login()).status, 200);
    const token = temp.jar.get('admin_session');
    const cookie = `admin_session=${token}`;
    assert.equal((await raw('GET', '/api/appointments', { headers: { cookie } })).status, 200, 'the session works before logout');

    const out = await temp.post('/api/logout');
    assert.equal(out.status, 200);
    assert.deepEqual(out.data, { success: true });
    assert.equal(temp.jar.size, 0, 'the browser drops the cookie');

    const earlier = await snapshot();
    assertJsonError(await raw('GET', '/api/appointments', { headers: { cookie } }), 401, 'replayed cookie: list');
    assertJsonError(await raw('GET', '/api/logs', { headers: { cookie } }), 401, 'replayed cookie: history');
    assertJsonError(await raw('PUT', `/api/appointments/${target.data.appointmentId}`, { headers: { cookie }, json: { name: 'Edited After Logout' } }), 401, 'replayed cookie: edit');
    assertJsonError(await raw('DELETE', `/api/appointments/${target.data.appointmentId}`, { headers: { cookie } }), 401, 'replayed cookie: delete');
    assert.deepEqual((await raw('GET', '/api/session', { headers: { cookie } })).data, { authenticated: false });
    const page = await raw('GET', '/admin.html', { headers: { cookie } });
    assert.equal(page.status, 302);
    assert.equal(header(page, 'location'), '/login.html');
    await assertUnchanged(earlier, 'replayed logged-out cookie');

    const again = await raw('POST', '/api/logout', { headers: { cookie } });
    assert.equal(again.status, 200, 'logging out twice is harmless');
    assert.deepEqual((await admin.get('/api/session')).data, { authenticated: true }, 'other sessions are not affected');
    const doc = await findAppointment(target.data.appointmentId);
    assert.equal(doc.name, 'Logout Target');
  });

  test('an expired session cannot view, edit or delete', async () => {
    const target = await raw('POST', '/api/appointments', { json: booking({ name: 'Expiry Target', email: 'expiry.target@example.test' }) });
    assert.equal(target.status, 201);
    const temp = browser();
    assert.equal((await temp.login()).status, 200);
    const cookie = `admin_session=${temp.jar.get('admin_session')}`;
    const [doc] = await stack.collection('sessions').find().sort({ _id: -1 }).limit(1).toArray();
    assert.equal((await raw('GET', '/api/appointments', { headers: { cookie } })).status, 200, 'the session works while it is fresh');

    for (const expiresAt of [new Date(Date.now() - 1000), new Date(Date.now() - 365 * 86400000), new Date(0)]) {
      await stack.collection('sessions').updateOne({ _id: doc._id }, { $set: { expiresAt } });
      const earlier = await snapshot();
      assertJsonError(await raw('GET', '/api/appointments', { headers: { cookie } }), 401, 'expired: list');
      assertJsonError(await raw('GET', '/api/logs', { headers: { cookie } }), 401, 'expired: history');
      assertJsonError(await raw('PUT', `/api/appointments/${target.data.appointmentId}`, { headers: { cookie }, json: { name: 'Edited After Expiry' } }), 401, 'expired: edit');
      assertJsonError(await raw('DELETE', `/api/appointments/${target.data.appointmentId}`, { headers: { cookie } }), 401, 'expired: delete');
      assert.deepEqual((await raw('GET', '/api/session', { headers: { cookie } })).data, { authenticated: false });
      assert.equal((await raw('GET', '/admin.html', { headers: { cookie } })).status, 302);
      assert.equal(now(earlier).count, earlier.count);
      const after_ = await snapshot();
      assert.equal(after_.appointments, earlier.appointments, 'nothing was edited or deleted');
      assert.equal(after_.logs, earlier.logs);
    }
    await stack.collection('sessions').deleteOne({ _id: doc._id });
    assert.equal((await findAppointment(target.data.appointmentId)).name, 'Expiry Target');
  });
});

function now(value) { return value; }

// ===========================================================================
// 14. The other two instances
// ===========================================================================
describe('14. password changes, a missing password, and the login lockout', () => {
  test('a session stops working when ADMIN_PASSWORD is different (instance B)', async () => {
    const cookie = `admin_session=${adminToken}`;
    assert.equal((await raw('GET', '/api/appointments', { headers: { cookie } })).status, 200, 'the cookie is valid on A');
    const earlier = await snapshot();
    const B = second.baseUrl;
    assertJsonError(await hit(B, 'GET', '/api/appointments', { headers: { cookie } }), 401, 'B: list with A\'s cookie');
    assertJsonError(await hit(B, 'GET', '/api/logs', { headers: { cookie } }), 401, 'B: history with A\'s cookie');
    assertJsonError(await hit(B, 'PUT', `/api/appointments/${seed.id}`, { headers: { cookie }, json: { name: 'Edited With An Old Session' } }), 401, 'B: edit');
    assertJsonError(await hit(B, 'DELETE', `/api/appointments/${seed.id}`, { headers: { cookie } }), 401, 'B: delete');
    assert.deepEqual((await hit(B, 'GET', '/api/session', { headers: { cookie } })).data, { authenticated: false });
    const page = await hit(B, 'GET', '/admin.html', { headers: { cookie } });
    assert.equal(page.status, 302);
    assert.equal(header(page, 'location'), '/login.html');
    await assertUnchanged(earlier, 'old session on B');

    const onB = browser(B);
    assert.equal((await onB.login(SECOND_PASSWORD)).status, 200, 'the new password works on B');
    const bCookie = `admin_session=${onB.jar.get('admin_session')}`;
    assert.equal((await hit(B, 'GET', '/api/appointments', { headers: { cookie: bCookie } })).status, 200);
    assertJsonError(await raw('GET', '/api/appointments', { headers: { cookie: bCookie } }), 401, 'A: a session made with the other password');
    assertJsonError(await raw('DELETE', `/api/appointments/${seed.id}`, { headers: { cookie: bCookie } }), 401, 'A: delete with the other password\'s session');
    assert.equal((await onB.post('/api/logout')).status, 200);

    const old = await hit(B, 'POST', '/api/login', { json: { password: TEST_ADMIN_PASSWORD } });
    assertJsonError(old, 401, 'B: the old password');
    assert.equal(issuedSession(old), null);
    assert.equal((await raw('GET', '/api/appointments', { headers: { cookie } })).status, 200, 'A\'s own session is untouched');
  });

  test('with no ADMIN_PASSWORD nobody can log in and no cookie grants access (instance C)', async () => {
    const C = noPassword.baseUrl;
    const earlier = await snapshot();
    await allowing5xx(async () => {
      for (const password of [TEST_ADMIN_PASSWORD, SECOND_PASSWORD, '', ' ', 'undefined', 'null', 'false', null, 0, false, {}, [], { $ne: '' }, ['']]) {
        const res = await hit(C, 'POST', '/api/login', { json: { password } });
        assertJsonError(res, 503, `C: password ${JSON.stringify(password)}`);
        assert.equal(issuedSession(res), null, 'no cookie');
      }
      for (const body of ['{}', '[]']) {
        const res = await hit(C, 'POST', '/api/login', { body, headers: { 'content-type': 'application/json' } });
        assertJsonError(res, 503, `C: body ${body}`);
        assert.equal(issuedSession(res), null);
      }
      const none = await hit(C, 'POST', '/api/login');
      assertJsonError(none, 503, 'C: no body');
    });
    for (const cookie of [`admin_session=${adminToken}`, 'admin_session=', `admin_session=${sha256hex('session:')}`, `admin_session=${'0'.repeat(64)}`]) {
      for (const headers of [{ cookie }, { cookie, 'x-logged-in': 'true', authorization: 'test-admin-token' }]) {
        assertJsonError(await hit(C, 'GET', '/api/appointments', { headers }), 401, 'C: list');
        assertJsonError(await hit(C, 'GET', '/api/logs', { headers }), 401, 'C: history');
        assertJsonError(await hit(C, 'PUT', `/api/appointments/${seed.id}`, { headers, json: { name: 'No Password Edit' } }), 401, 'C: edit');
        assertJsonError(await hit(C, 'DELETE', `/api/appointments/${seed.id}`, { headers }), 401, 'C: delete');
        assert.deepEqual((await hit(C, 'GET', '/api/session', { headers })).data, { authenticated: false });
        const page = await hit(C, 'GET', '/admin.html', { headers });
        assert.equal(page.status, 302);
        assert.equal(header(page, 'location'), '/login.html');
      }
    }
    await assertUnchanged(earlier, 'instance without a password', { sessions: true });
    assert.equal((await hit(C, 'GET', '/api/health')).status, 200);
    assert.equal((await hit(C, 'GET', '/api/public-appointments')).status, 200, 'the public site still works');
  });

  test('the login lockout cannot be dodged by spoofing forwarding headers (instance B, limit 5)', async () => {
    const B = second.baseUrl;
    const spoof = (i) => ({
      'x-forwarded-for': `203.0.113.${i}`, 'x-real-ip': `203.0.113.${i}`, forwarded: `for=203.0.113.${i}`, 'x-client-ip': `203.0.113.${i}`,
      'cf-connecting-ip': `203.0.113.${i}`, 'true-client-ip': `203.0.113.${i}`, 'x-cluster-client-ip': `203.0.113.${i}`, 'x-originating-ip': `203.0.113.${i}`,
      'user-agent': `agent-${i}`,
    });
    const statuses = [];
    for (let i = 0; i < 9; i += 1) {
      const res = await hit(B, 'POST', '/api/login', { json: { password: `guess-number-${i}` }, headers: spoof(i) });
      statuses.push(res.status);
      assert.equal(issuedSession(res), null);
    }
    const firstLocked = statuses.indexOf(429);
    assert.ok(firstLocked >= 1 && firstLocked <= 5, `the lockout starts within 5 failures whatever the headers say: ${statuses.join(', ')}`);
    assert.ok(statuses.slice(0, firstLocked).every((s) => s === 401), statuses.join(', '));
    assert.ok(statuses.slice(firstLocked).every((s) => s === 429), `once locked, it stays locked: ${statuses.join(', ')}`);

    const right = await hit(B, 'POST', '/api/login', { json: { password: SECOND_PASSWORD }, headers: spoof(99) });
    assertJsonError(right, 429, 'the right password during the lockout, from a "new address"');
    assert.equal(issuedSession(right), null, 'no session during the lockout');
    const retryAfter = Number(header(right, 'retry-after'));
    assert.ok(Number.isInteger(retryAfter) && retryAfter > 0 && retryAfter <= 15 * 60, `Retry-After is within the window (got ${header(right, 'retry-after')})`);
    const noHeaders = await hit(B, 'POST', '/api/login', { json: { password: SECOND_PASSWORD } });
    assertJsonError(noHeaders, 429, 'the right password during the lockout');
    assert.equal((await hit(B, 'GET', '/api/health')).status, 200, 'the rest of the site is not locked');
    assert.equal((await hit(B, 'GET', '/api/public-appointments', { headers: spoof(1) })).status, 200);
  });
});

// ===========================================================================
// 15. Looking back over the whole run
// ===========================================================================
describe('15. after every attack', () => {
  test('every email that left the app went to exactly one intended mailbox', async () => {
    assert.ok(sink.deliveries.length >= 20, 'the envelope sink saw the emails of instance B');
    for (const d of sink.deliveries) {
      assert.equal(d.rcptTo.length, 1, `one envelope recipient per message (got ${d.rcptTo.join(', ')})`);
      assert.equal(d.mailFrom, TEST_SENDER);
      assert.equal(d.from, TEST_SENDER, 'a visitor can never change who the mail is from');
      assert.deepEqual(d.cc, []);
      assert.deepEqual(d.bcc, []);
      assert.ok(d.replyTo.length <= 1, 'at most one Reply-To');
      for (const address of [...d.rcptTo, ...d.to, ...d.replyTo]) assert.ok(!/@evil\.test$/i.test(String(address)), `nothing addressed to the attacker (${address})`);
      if (/website message/i.test(d.subject)) assert.deepEqual(d.rcptTo, [TEST_OWNER_INBOX], 'contact messages only ever go to the owner');
    }
    for (const m of stack.mail.messages) {
      assert.equal(m.to.length, 1, `one recipient per message on instance A (got ${m.to.join(', ')})`);
      assert.equal(m.from, TEST_SENDER);
      assert.ok(!/@evil\.test$/i.test(m.to[0]), `nothing addressed to the attacker (${m.to[0]})`);
    }
  });

  test('the public feed and /api/config contain no name, email or id of anything that was booked', async () => {
    const docs = await stack.collection('appointments').find().toArray();
    assert.ok(docs.length >= 30, 'plenty of bookings were made during the run');
    const answers = [
      await raw('GET', '/api/public-appointments'),
      await raw('GET', '/api/public-appointments?from=2000-01-01&to=2100-12-31'),
      await raw('GET', '/api/config'),
      await raw('GET', '/api/health'),
      await raw('GET', '/api/session'),
    ];
    for (const res of answers) assert.equal(res.status, 200);
    for (const row of [...answers[0].data, ...answers[1].data]) {
      assert.deepEqual(Object.keys(row).sort(), ['date', 'service', 'time']);
      assert.ok([...SERVICES, 'Other'].includes(row.service));
    }
    assert.equal(answers[1].data.length, docs.length, 'every booking is shown as a slot');
    for (const doc of docs) {
      for (const value of [doc.name, doc.email, String(doc._id)]) {
        if (typeof value !== 'string' || value.length < 5 || SERVICES.includes(value)) continue;
        const escaped = JSON.stringify(value).slice(1, -1);
        for (const res of answers) {
          assert.ok(!res.text.includes(value) && !res.text.includes(escaped), `a public answer contains ${JSON.stringify(value)}`);
        }
      }
    }
    const home = await raw('GET', '/');
    for (const doc of docs) {
      if (typeof doc.email === 'string') assert.ok(!home.text.includes(doc.email), 'the home page contains no customer email');
    }
  });

  test('the seeded appointment survived everything, and the history only holds real changes', async () => {
    const doc = await findAppointment(seed.id);
    assert.ok(doc, 'the seeded appointment still exists');
    assert.equal(doc.name, seed.name);
    assert.equal(doc.email, seed.email);
    assert.equal(doc.service, seed.service);
    assert.equal(doc.date, seed.date);
    assert.equal(doc.time, seed.time);
    assert.equal(doc.reminderSentAt ?? null, null);
    const logs = await admin.get('/api/logs');
    assert.equal(logs.status, 200);
    const mine = logs.data.filter((l) => l.appointmentId === seed.id);
    assert.deepEqual(mine.map((l) => l.action), ['create'], 'no failed attack was written to the history as an edit or delete');
    for (const entry of logs.data) {
      assert.ok(['create', 'edit', 'delete'].includes(entry.action));
      assert.ok(!/Hacked|Forgery|Stranger|Cross Site|Another Site|Overridden|Polluted|Burst/.test(entry.details), `the history must not contain a refused change: ${entry.details}`);
    }
    const names = (await admin.get('/api/appointments')).data.map((a) => a.name);
    for (const name of names) {
      assert.ok(!/Hacked|Forgery|Stranger|Cross Site|Another Site|Overridden|Polluted Person|Look Alike|Wrong Type|Multi Recipient/.test(name), `an attack left a booking behind: ${name}`);
    }
  });

  test('no request of the whole run caused a server error or made a secret appear in a response', () => {
    assert.deepEqual(unexpected5xx, [], 'unexpected 5xx answers');
    assert.deepEqual(secretLeaks, [], 'responses that contained a password or the database address');
  });

  test('the server logs contain no password and no session token', () => {
    assert.ok(issuedTokens.size >= 10, 'tokens were collected during the run');
    for (const [label, app] of [['A', stack.app], ['B', second], ['C', noPassword]]) {
      const logs = app.logs.join('');
      for (const secret of [TEST_ADMIN_PASSWORD, SECOND_PASSWORD, SMTP_PASSWORD]) {
        assert.ok(!logs.includes(secret), `instance ${label}: a password was written to the log`);
      }
      for (const token of issuedTokens) assert.ok(!logs.includes(token), `instance ${label}: a session token was written to the log`);
      assert.ok(!/UnhandledPromiseRejection|uncaughtException|FATAL|out of memory/i.test(logs), `instance ${label}: no crash traces in the log`);
    }
  });

  test('all three server processes are still running and healthy', async () => {
    for (const [label, app] of [['A', stack.app], ['B', second], ['C', noPassword]]) {
      assert.equal(app.exited(), null, `instance ${label} is still running`);
      const health = await hit(app.baseUrl, 'GET', '/api/health');
      assert.equal(health.status, 200, `instance ${label} answers /api/health`);
      assert.deepEqual(health.data, { status: 'ok' });
    }
    const visitor = browser();
    const details = booking({ name: 'Final Honest Visitor', email: 'final.visitor@example.test' });
    const booked = await visitor.post('/api/appointments', details);
    assert.equal(booked.status, 201, `an honest booking still works at the end: ${booked.text}`);
    assert.equal(booked.data.emailSent, true);
    const mail = await stack.mail.waitFor((m) => m.to.includes('final.visitor@example.test'));
    assert.ok(mail, 'and its confirmation email arrives');
    const list = await admin.get('/api/appointments');
    assert.ok(list.data.some((a) => a.id === booked.data.appointmentId && a.email === 'final.visitor@example.test'), 'and the admin sees it');
  });
});
});

// ===========================================================================
// 16. The database goes away while the server is running
// ===========================================================================
describe('16. a database outage', { concurrency: true }, () => {
  // One server with a database of its own, an appointment and a logged-in admin.
  async function startOnRelay(t, name) {
    const mongoUri = stack.mongo.uri(name);
    const relay = await startDatabaseRelay(mongoUri);
    const app = await startApp({ mongoUri: relay.uri, smtpPort: stack.mail.port, env: { EMAIL_HOST: '', EMAIL_USER: '' } });
    t.after(async () => {
      await app.stop();
      await relay.cut();
    });
    withoutDatabase.add(app.baseUrl);
    const send = (method, p, options) => hit(app.baseUrl, method, p, options);
    const details = { name: 'Outage Visitor Zyx4712', email: 'outage.zyx4712@example.test', service: 'SEO', date: dateInDays(9), time: '10:00' };
    const booked = await send('POST', '/api/appointments', { json: details });
    assert.equal(booked.status, 201, booked.text);
    const login = await send('POST', '/api/login', { json: { password: TEST_ADMIN_PASSWORD } });
    assert.equal(login.status, 200, login.text);
    const own = stack.db.useDb(name);
    return {
      app, relay, send, details,
      cookie: `admin_session=${issuedSession(login)}`,
      path: `/api/appointments/${booked.data.appointmentId}`,
      // Everything the database holds, read without the relay.
      contents: async () => JSON.stringify(await Promise.all(['appointments', 'logs', 'sessions', 'locks'].map((c) => own.collection(c).find().sort({ _id: 1 }).toArray()))),
    };
  }

  test('while the database cannot be reached the API answers 503 at once and reveals nothing; afterwards it recovers by itself', { timeout: 90000 }, async (t) => {
    const { app, relay, send, details, cookie, path: target, contents } = await startOnRelay(t, 'outage_cut');
    const untilHealthIs = async (status, withinMs) => {
      const started = Date.now();
      while ((await send('GET', '/api/health')).status !== status) {
        assert.ok(Date.now() - started < withinMs, `/api/health should answer ${status} within ${withinMs} ms`);
        await sleep(25);
      }
    };
    const another = { ...details, time: '14:00' };
    const earlier = await contents();
    await relay.cut();
    await untilHealthIs(503, 5000);
    const requests = [
      ['GET', '/api/public-appointments', {}],
      ['GET', '/api/session', { headers: { cookie } }],
      ['GET', '/api/appointments', { headers: { cookie } }],
      ['GET', '/api/appointments', {}],
      ['GET', '/api/logs', { headers: { cookie } }],
      ['POST', '/api/appointments', { json: another }],
      ['PUT', target, { headers: { cookie }, json: { name: 'Edited During An Outage' } }],
      ['DELETE', target, { headers: { cookie } }],
      ['POST', '/api/login', { json: { password: TEST_ADMIN_PASSWORD } }],
      ['POST', '/api/logout', { headers: { cookie } }],
    ];
    for (const [method, p, options] of requests) {
      const label = `${method} ${p} during the outage`;
      const started = Date.now();
      const res = await send(method, p, options);
      const took = Date.now() - started;
      assertJsonError(res, 503, label);
      assert.deepEqual(Object.keys(res.data), ['error'], `${label}: only a message`);
      assert.ok(took < 1500, `${label}: answered at once (took ${took} ms)`);
      assert.deepEqual(setCookies(res), [], `${label}: no cookie is set or cleared`);
      assert.ok(!res.text.includes(details.name) && !res.text.includes(details.email), `${label}: the visitor's details are not echoed`);
    }
    const dashboard = await send('GET', '/admin.html', { headers: { cookie } });
    assert.equal(dashboard.status, 503, 'without the database nobody can be recognised as the admin');
    assert.ok(!looksLikeAdminPage(dashboard.text), 'so the dashboard is not served');
    assertNoInternals(dashboard.text, 'GET /admin.html during the outage');
    for (const p of ['/', '/login.html', '/style.css', '/api/config']) {
      assert.equal((await send('GET', p)).status, 200, `GET ${p} does not need the database`);
    }
    assert.equal(app.exited(), null, 'the server keeps running');

    await relay.connect();
    await untilHealthIs(200, 30000);
    assert.equal(await contents(), earlier, 'the requests made during the outage changed nothing, also not afterwards');
    const list = await send('GET', '/api/appointments', { headers: { cookie } });
    assert.equal(list.status, 200, 'the admin is still logged in after the outage');
    assert.deepEqual(list.data.map((x) => x.name), [details.name]);
    const booked = await send('POST', '/api/appointments', { json: another });
    assert.equal(booked.status, 201, `booking works again without a restart: ${booked.text}`);
  });

  test('a database that goes silent without closing its connections does not leave visitors waiting either', { timeout: 90000 }, async (t) => {
    const { relay, send, details, cookie } = await startOnRelay(t, 'outage_silent');
    relay.silence();
    const requests = [
      ['GET', '/api/public-appointments', {}],
      ['GET', '/api/session', { headers: { cookie } }],
      ['GET', '/api/appointments', { headers: { cookie } }],
      ['POST', '/api/appointments', { json: { ...details, time: '14:00' } }],
    ];
    const answers = await Promise.all(requests.map(async ([method, p, options]) => {
      const started = Date.now();
      const res = await send(method, p, { ...options, timeoutMs: 15000 });
      return { label: `${method} ${p}`, res, took: Date.now() - started };
    }));
    const summary = answers.map(({ label, res, took }) => `${label}: ${res.status || `no answer (${res.error})`} after ${took} ms`);
    assert.ok(answers.every(({ res }) => res.status === 503), `every request gets a 503 within 15 s instead of hanging; got ${summary.join('; ')}`);
    for (const { label, res } of answers) assertJsonError(res, 503, label);
  });
});

// ===========================================================================
// 17. Who a request counts for
// ===========================================================================
// One home connection or cheap server usually has a whole /64 block of IPv6 addresses, so a limit
// per address would be no limit at all. Here the visitor's address comes from the proxy's header.
describe('17. the limits behind a proxy (TRUST_PROXY=1)', { concurrency: true }, () => {
  const LIMIT = 3;
  // Written in every way an address of the block 2001:db8:1:2::/64 can be.
  const SAME_BLOCK = ['2001:db8:1:2::1', '2001:db8:1:2:ffff:ffff:ffff:ffff', '2001:0DB8:0001:0002:0000:0000:0000:0001', '2001:DB8:1:2::', '2001:db8:1:2:0:0:7::'];
  // Neighbouring blocks, and one that differs only in the part a shortened address leaves out.
  const OTHER_BLOCKS = ['2001:db8:1:3::1', '2001:db8:1:1:ffff:ffff:ffff:ffff', '2001:db8:1::2', '2001:db8:2:2::1', '::1'];
  // Every IPv4 address is a visitor of its own, in both ways of writing it.
  const IPV4 = ['203.0.113.7', '203.0.113.8', '::ffff:198.51.100.7', '::ffff:198.51.100.8'];
  let app;
  let mail;
  before(async () => {
    mail = await startMailSink();
    app = await startApp({
      mongoUri: stack.mongo.uri('limits'),
      smtpPort: mail.port,
      env: { TRUST_PROXY: '1', BOOKINGS_PER_HOUR: String(LIMIT), CONTACT_PER_HOUR: String(LIMIT), LOGIN_MAX_ATTEMPTS: String(LIMIT) },
    });
  });
  after(async () => {
    await app?.stop();
    await mail?.stop();
  });

  const from = (address) => ({ 'x-forwarded-for': address });
  let slots = 0;
  const ACTIONS = {
    booking: {
      send: (address) => {
        const n = slots; // every booking asks for a slot of its own
        slots += 1;
        const json = { name: 'Behind A Proxy', email: 'proxy@example.test', service: SERVICES[n % 3], date: dateInDays(3 + Math.floor(n / 3)), time: '10:00' };
        return hit(app.baseUrl, 'POST', '/api/appointments', { headers: from(address), json });
      },
      counted: 201,
    },
    'contact message': {
      send: (address) => hit(app.baseUrl, 'POST', '/api/contact', { headers: from(address), json: { name: 'Behind A Proxy', email: 'proxy@example.test', message: 'Hello' } }),
      counted: 200,
    },
    'failed login': {
      send: (address) => hit(app.baseUrl, 'POST', '/api/login', { headers: from(address), json: { password: 'wrong' } }),
      counted: 401,
    },
  };
  for (const [what, { send, counted }] of Object.entries(ACTIONS)) {
    test(`${what}: all addresses of one IPv6 /64 share one limit; other blocks and every IPv4 address have their own`, async () => {
      const statuses = [];
      for (const address of SAME_BLOCK) statuses.push((await send(address)).status);
      assert.deepEqual(statuses, [counted, counted, counted, 429, 429], `${LIMIT} from ${SAME_BLOCK.slice(0, LIMIT).join(', ')} use up the limit of the block`);
      const limited = await send('2001:db8:1:2:a:b:c:d');
      assertJsonError(limited, 429, 'an address of the block that was not used before');
      assert.match(header(limited, 'retry-after'), /^[1-9]\d*$/);

      for (const address of [...OTHER_BLOCKS, ...IPV4]) {
        assert.equal((await send(address)).status, counted, `${address} is another visitor`);
      }
      // An IPv4 visitor has the full limit, no less and no more.
      const again = [];
      for (let i = 0; i < LIMIT; i += 1) again.push((await send(IPV4[0])).status);
      assert.deepEqual(again, [counted, counted, 429], `${IPV4[0]} had used one place`);
      const mapped = [];
      for (let i = 0; i < LIMIT; i += 1) mapped.push((await send(IPV4[2])).status);
      assert.deepEqual(mapped, [counted, counted, 429], `${IPV4[2]} had used one place`);
      assert.equal((await send(IPV4[3])).status, counted, 'and its neighbour is not affected');
    });

    test(`${what}: twelve at the same instant, each from another address of one /64: only ${LIMIT} get through`, async () => {
      const statuses = (await Promise.all(Array.from({ length: 12 }, (_, i) => send(`2001:db8:77:7::${(i + 1).toString(16)}`)))).map((res) => res.status);
      assert.deepEqual(statuses.sort(), [...Array(LIMIT).fill(counted), ...Array(12 - LIMIT).fill(429)].sort());
    });
  }

  test('logging in with the right password: refused for the whole block while it is locked, possible from another block', async () => {
    const login = (address, password) => hit(app.baseUrl, 'POST', '/api/login', { headers: from(address), json: { password } });
    for (let i = 1; i <= LIMIT; i += 1) assertJsonError(await login(`2001:db8:99:9::${i}`, `guess-${i}`), 401, `guess ${i}`);
    const locked = await login('2001:db8:99:9:1234::1', TEST_ADMIN_PASSWORD);
    assertJsonError(locked, 429, 'the right password from an address of the block that was not used before');
    assert.equal(issuedSession(locked), null);
    const elsewhere = await login('2001:db8:99:a::1', TEST_ADMIN_PASSWORD);
    assert.equal(elsewhere.status, 200, elsewhere.text);
    assert.ok(issuedSession(elsewhere));
  });

  test('an address the visitor made up is not used: only the one the proxy added counts', async () => {
    const statuses = [];
    for (let i = 1; i <= LIMIT + 1; i += 1) statuses.push((await ACTIONS['failed login'].send(`2001:db8:${i}::1, 2001:db8:55:5::${i}`)).status);
    assert.deepEqual(statuses, [401, 401, 401, 429]);
  });
});
});
