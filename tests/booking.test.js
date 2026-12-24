// The public booking endpoint (POST /api/appointments) and the public calendar feed
// (GET /api/public-appointments), tested against the real server through the rig.
//
// What is covered:
//   - the full validation matrix (types, names, emails, services, dates, times)
//   - "nothing is stored, logged or emailed" for every rejected request
//   - what is stored (normalised name, time and email domain, every field with its type),
//     checked through the admin list and the database
//   - the booking window: past, "just now", the whole last bookable day, the day after it,
//     and the business timezone
//   - the nights the clocks change: skipped times, and clashes in real time
//   - every double-booking rule, sequentially, concurrently and across two server processes
//   - the confirmation email and every way sending it can fail
//   - malformed JSON, missing body, wrong content type, oversized body, cross-site requests
//   - the public feed: shape, privacy, sorting, ranges, junk legacy rows
//   - the per-address booking limit
//   - a booking history that cannot be written, and a database that is down
//
// How it is laid out: every suite is a function that receives a "rig" - an app with a
// database, a mail sink and helpers of its own. Suites on different rigs cannot disturb each
// other's counts, so they run at the same time; suites on one rig run one after the other.
// Which suite runs where is decided at the very bottom of the file.
import { test, describe, before, after, beforeEach } from 'node:test';
import assert from 'node:assert/strict';
import net from 'node:net';
import mongoose from 'mongoose';
import { MongoMemoryServer } from 'mongodb-memory-server-core';
import {
  startMongo, startMailSink, startApp, client, dateInDays, prng, sleep, freePort,
  TEST_SENDER, TEST_OWNER_INBOX, TEST_TIMEZONE,
} from './helpers/harness.js';

const MIN = 60_000;
const DAY = 86_400_000;
const SERVICES = ['Web Design', 'Development', 'SEO'];
const LABELS = { 'Web Design': 'Web Design', Development: 'Development', SEO: 'SEO & Analytics' };
const FIELDS = ['name', 'email', 'service', 'date', 'time'];
const FAR_TIMEZONE = 'Pacific/Kiritimati'; // UTC+14: as far from any server clock as it gets

// ---------------------------------------------------------------------------
// Dates and times
// ---------------------------------------------------------------------------
const pad2 = (n) => String(n).padStart(2, '0');

function addDays(dateStr, days) {
  const [y, m, d] = dateStr.split('-').map(Number);
  return new Date(Date.UTC(y, m - 1, d + days)).toISOString().slice(0, 10);
}

// "Today" at the business, and calendar days counted from it (pure calendar arithmetic,
// so a daylight-saving change can never make two offsets land on the same date).
const TODAY = dateInDays(0);
const day = (n) => addDays(TODAY, n);

function zoneParts(ms, timeZone) {
  const out = {};
  const f = new Intl.DateTimeFormat('en-US', {
    timeZone, hourCycle: 'h23', year: 'numeric', month: '2-digit', day: '2-digit', hour: '2-digit', minute: '2-digit', second: '2-digit',
  });
  for (const p of f.formatToParts(new Date(ms))) if (p.type !== 'literal') out[p.type] = Number(p.value);
  return out;
}

// The wall clock (date + time) a given instant shows in a timezone.
function wallAt(ms, timeZone = TEST_TIMEZONE) {
  const p = zoneParts(ms, timeZone);
  return { date: `${p.year}-${pad2(p.month)}-${pad2(p.day)}`, time: `${pad2(p.hour)}:${pad2(p.minute)}` };
}

function offsetMs(ms, timeZone = TEST_TIMEZONE) {
  const p = zoneParts(ms, timeZone);
  return Date.UTC(p.year, p.month - 1, p.day, p.hour, p.minute, p.second) - Math.floor(ms / 1000) * 1000;
}

// The instant at which the wall clock in a timezone shows the given date and time.
function instantOf(dateStr, timeStr, timeZone = TEST_TIMEZONE) {
  const [y, m, d] = dateStr.split('-').map(Number);
  const [h, mi] = timeStr.split(':').map(Number);
  const wall = Date.UTC(y, m - 1, d, h, mi);
  let utc = wall - offsetMs(wall, timeZone);
  utc = wall - offsetMs(utc, timeZone);
  return utc;
}

function isRealDate(value) {
  if (typeof value !== 'string') return false;
  const m = /^(\d{4})-(\d{2})-(\d{2})$/.exec(value);
  if (!m) return false;
  const d = new Date(Date.UTC(+m[1], +m[2] - 1, +m[3]));
  return d.getUTCFullYear() === +m[1] && d.getUTCMonth() === +m[2] - 1 && d.getUTCDate() === +m[3];
}

// The test's own idea of a usable time: "H:MM", "HH:MM" or "HH:MM:SS" -> "HH:MM".
function normTime(value) {
  if (typeof value !== 'string') return null;
  const m = /^(\d{1,2}):(\d{2})(?::(\d{2}))?$/.exec(value);
  if (!m) return null;
  if (+m[1] > 23 || +m[2] > 59 || (m[3] !== undefined && +m[3] > 59)) return null;
  return `${pad2(+m[1])}:${m[2]}`;
}

const isLeap = (y) => (y % 4 === 0 && y % 100 !== 0) || y % 400 === 0;

// The first date between `min` and `max` days from today that satisfies `pred`.
function findDate(pred, min = 3, max = 340) {
  for (let n = min; n <= max; n += 1) if (pred(day(n))) return day(n);
  return null;
}

// The next spring-forward and fall-back dates of the business timezone inside the window.
function findClockChanges() {
  const out = { spring: null, fall: null };
  for (let n = 2; n <= 364; n += 1) {
    const [y, m, d] = day(n).split('-').map(Number);
    const midday = Date.UTC(y, m - 1, d, 17);
    const change = offsetMs(midday) - offsetMs(midday - DAY);
    if (change > 0 && !out.spring) out.spring = day(n);
    if (change < 0 && !out.fall) out.fall = day(n);
  }
  return out;
}

// Tests about "today" must not straddle midnight at the business: wait it out when it is near.
async function awayFromMidnight(timeZone = TEST_TIMEZONE, marginMs = 15000) {
  while (wallAt(Date.now(), timeZone).date !== wallAt(Date.now() + marginMs, timeZone).date) await sleep(250);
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

// A TCP server that accepts connections and then says nothing, like a mail server that hangs.
async function startBlackHole() {
  const sockets = new Set();
  const server = net.createServer((socket) => {
    sockets.add(socket);
    socket.on('error', () => {});
    socket.on('close', () => sockets.delete(socket));
  });
  await new Promise((resolve, reject) => {
    server.once('error', reject);
    server.listen(0, '127.0.0.1', resolve);
  });
  const stop = () => new Promise((resolve) => {
    for (const s of sockets) s.destroy();
    server.close(() => resolve());
  });
  cleanups.push({ kind: 'service', stop });
  return { port: server.address().port };
}

// A TCP relay in front of MongoDB that can fall silent: connections stay open, but nothing
// gets through any more, as when a firewall or a broken network swallows the traffic.
async function startMongoRelay(targetPort) {
  const sockets = new Set();
  let silent = false;
  const server = net.createServer((incoming) => {
    const upstream = net.connect(targetPort, '127.0.0.1');
    for (const [socket, other] of [[incoming, upstream], [upstream, incoming]]) {
      sockets.add(socket);
      socket.on('error', () => {});
      socket.on('close', () => { sockets.delete(socket); other.destroy(); });
      socket.on('data', (data) => { if (!silent) other.write(data); });
    }
  });
  await new Promise((resolve, reject) => {
    server.once('error', reject);
    server.listen(0, '127.0.0.1', resolve);
  });
  const stop = () => new Promise((resolve) => {
    for (const s of sockets) s.destroy();
    server.close(() => resolve());
  });
  cleanups.push({ kind: 'service', stop });
  return { port: server.address().port, fallSilent: () => { silent = true; } };
}

const portOf = (mongoUri) => Number(new URL(mongoUri.replace(/^mongodb:/, 'http:')).port);

let mongo; // the MongoDB all rigs share, each with a database of its own

// An app, a mail sink and a database, plus helpers bound to them (see makeRig).
async function startRig(name, { env = {}, mongoUri = mongo.uri(`booking_${name}`), appMongoUri = mongoUri, smtpPort } = {}) {
  const mail = await startMailSink();
  cleanups.push({ kind: 'service', stop: () => mail.stop() });
  const db = await mongoose.createConnection(mongoUri).asPromise();
  cleanups.push({ kind: 'service', stop: () => db.close() });
  const app = await runApp({ mongoUri: appMongoUri, smtpPort: smtpPort ?? mail.port, env });
  const rig = makeRig({ app, mail, db, mongoUri, baseUrl: app.baseUrl, collection: (n) => db.collection(n) });
  assert.equal((await rig.admin.login()).status, 200, 'admin login works');
  return rig;
}

// A MongoDB of its own that can be stopped and started again with its data, on the same port.
async function startOutageRig(name, env = {}) {
  const { version } = await mongoose.createConnection(mongo.uri('admin')).asPromise()
    .then(async (c) => { try { return await c.db.admin().serverInfo(); } finally { await c.close(); } });
  const server = await MongoMemoryServer.create({ binary: { version } }); // the version the rig already uses
  cleanups.push({ kind: 'mongo', stop: () => server.stop() });
  const rig = await startRig(name, { mongoUri: server.getUri(`booking_${name}`), env });
  rig.stopMongo = async () => {
    await rig.stack.db.db.admin().command({ fsync: 1 }); // everything answered so far is on disk
    await server.stop({ doCleanup: false });
  };
  rig.startMongoAgain = () => server.start(true);
  return rig;
}

async function startSilentRig() {
  const mongoUri = mongo.uri('booking_silent');
  const relay = await startMongoRelay(portOf(mongoUri));
  const rig = await startRig('silent', { mongoUri, appMongoUri: `mongodb://127.0.0.1:${relay.port}/booking_silent` });
  rig.relay = relay;
  return rig;
}

// ---------------------------------------------------------------------------
// Checks that need no server
// ---------------------------------------------------------------------------
// A body whose every field is valid, on a slot reserved for the "must be rejected" tables.
const good = () => ({ name: 'Valid Person', email: 'valid.person@example.test', service: 'Web Design', date: day(346), time: '10:00' });

const oid = (id) => new mongoose.Types.ObjectId(id);

const show = (value) => {
  const s = value === undefined ? 'undefined' : JSON.stringify(value);
  return s.length > 70 ? `${s.slice(0, 67)}...` : s;
};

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

function assertJson(res) {
  assert.match(res.headers.get('content-type') || '', /^application\/json\b/, 'the response is JSON');
}

// Nothing that looks like a stack trace, an exception name or a path on the server.
const LEAK = /\bat\s+\S+\s+\(|node_modules|[A-Za-z]:\\\\|\/home\/|\/Users\/|\.m?js:\d+|\b\w*Error:|"stack"/;

function assertError(res, status) {
  assert.equal(res.status, status, `expected HTTP ${status}, got ${res.status}: ${res.text.slice(0, 300)}`);
  assertJson(res);
  assert.ok(res.data && typeof res.data === 'object' && !Array.isArray(res.data), 'the error body is a JSON object');
  assert.equal(typeof res.data.error, 'string', 'the error body has an "error" string');
  assert.ok(res.data.error.trim().length > 0, 'the error message is not empty');
  assert.doesNotMatch(res.text, LEAK, 'the error does not leak internals');
}

function assertSecurityHeaders(res) {
  const csp = res.headers.get('content-security-policy');
  assert.ok(csp, 'Content-Security-Policy is set');
  const directives = csp.split(';').map((s) => s.trim());
  const scripts = directives.find((s) => s.startsWith('script-src')) || directives.find((s) => s.startsWith('default-src')) || '';
  assert.ok(scripts, 'the policy restricts scripts');
  assert.ok(!scripts.includes("'unsafe-inline'"), 'no unsafe-inline for scripts');
  assert.equal(res.headers.get('x-content-type-options'), 'nosniff');
  assert.equal(res.headers.get('x-frame-options'), 'DENY');
  assert.ok(res.headers.get('referrer-policy'), 'Referrer-Policy is set');
  assert.equal(res.headers.get('x-powered-by'), null);
  assert.equal(res.headers.get('access-control-allow-origin'), null);
}

// The request must be answered 201 { success, appointmentId, emailSent } and nothing else.
function assertCreated(res) {
  assert.equal(res.status, 201, `expected HTTP 201, got ${res.status}: ${res.text.slice(0, 300)}`);
  assertJson(res);
  assert.deepEqual(Object.keys(res.data).sort(), ['appointmentId', 'emailSent', 'success']);
  assert.equal(res.data.success, true);
  assert.equal(typeof res.data.emailSent, 'boolean');
  assert.match(res.data.appointmentId, /^[0-9a-f]{24}$/);
  return res.data;
}

function assertUnavailable(res, label) {
  assert.equal(res.status, 503, `${label}: expected HTTP 503, got ${res.status}: ${res.text.slice(0, 200)}`);
  assertError(res, 503);
}

const feedOf = async (base, query = '') => {
  const res = await client(base).get(`/api/public-appointments${query}`);
  assert.equal(res.status, 200, `the feed answers 200 for "${query}": ${res.text.slice(0, 200)}`);
  assertJson(res);
  assert.ok(Array.isArray(res.data), 'the feed is an array');
  return res.data;
};

const byStartThenService = (a, b) => `${a.date}T${a.time}|${a.service}`.localeCompare(`${b.date}T${b.time}|${b.service}`);
const canonical = (rows) => rows.map(({ service, date, time }) => ({ service, date, time })).sort(byStartThenService);

function assertSortedByStart(rows) {
  for (let i = 1; i < rows.length; i += 1) {
    const prev = `${rows[i - 1].date}T${rows[i - 1].time}`;
    const cur = `${rows[i].date}T${rows[i].time}`;
    assert.ok(prev <= cur, `the feed is sorted by start (${prev} came before ${cur})`);
  }
}

// What the feed must show for a set of stored rows and a range of days.
function expectedFeed(rows, from, to) {
  return canonical(rows
    .filter((r) => isRealDate(r.date) && normTime(r.time) && r.date >= from && r.date <= to)
    .map((r) => ({ service: SERVICES.includes(r.service) ? r.service : 'Other', date: r.date, time: normTime(r.time) })));
}

// ---------------------------------------------------------------------------
// Helpers bound to one rig
// ---------------------------------------------------------------------------
const CLOCK_CHANGES = findClockChanges();
const nearClockChange = (date) => Object.values(CLOCK_CHANGES)
  .some((night) => night && [addDays(night, -1), night, addDays(night, 1)].includes(date));

function makeRig(stack) {
  const visitor = client(stack.baseUrl);
  const admin = client(stack.baseUrl);
  const appts = stack.collection('appointments');
  const logs = stack.collection('logs');

  let counter = 0;
  const uniq = () => { counter += 1; return counter.toString(36); };

  // Every booking that is expected to succeed gets its own service + date, so tests never
  // get in each other's way. Dates advance two days at a time: the day after is always free,
  // which the "across midnight" tests rely on. The nights the clocks change have their own suite.
  let dateCursor = 6;
  function freshDate() {
    while (nearClockChange(day(dateCursor)) || nearClockChange(day(dateCursor + 1))) dateCursor += 2;
    if (dateCursor > 340) throw new Error('The rig ran out of free dates');
    const date = day(dateCursor);
    dateCursor += 2;
    return date;
  }
  const slotQueue = [];
  function freshSlot() {
    if (!slotQueue.length) {
      const date = freshDate();
      slotQueue.push(...SERVICES.map((service) => ({ service, date, nextDate: addDays(date, 1) })));
    }
    return slotQueue.shift();
  }

  // A booking that should be accepted. Without a date it lands on a slot nobody else uses.
  function valid(overrides = {}) {
    const n = uniq();
    const body = { name: `Guest ${n}`, email: `guest.${n}@example.test`, service: 'Web Design', time: '10:00' };
    if (overrides.date === undefined) {
      if (overrides.service === undefined) Object.assign(body, (({ service, date }) => ({ service, date }))(freshSlot()));
      else body.date = freshDate();
    }
    return { ...body, ...overrides };
  }

  // How many bookings were answered with "confirmation sent" so far.
  let confirmations = 0;
  const counted = (res) => {
    if (res.status === 201 && res.data?.emailSent) confirmations += 1;
    return res;
  };
  const post = async (body, opts) => counted(await visitor.post('/api/appointments', body, opts));
  const postRaw = async (body, headers = {}) => counted(await visitor.request('POST', '/api/appointments', { body, headers }));
  const rawDoc = (id) => appts.findOne({ _id: oid(id) });

  async function adminRow(id) {
    const res = await admin.get('/api/appointments');
    assert.equal(res.status, 200, 'the admin list is available');
    return res.data.find((a) => a.id === id);
  }

  async function removeAppointment(id) {
    await appts.deleteOne({ _id: oid(id) });
    await logs.deleteMany({ appointmentId: oid(id) });
  }

  async function clearDates(dates) {
    const ids = (await appts.find({ date: { $in: dates } }, { projection: { _id: 1 } }).toArray()).map((d) => d._id);
    if (!ids.length) return;
    await appts.deleteMany({ _id: { $in: ids } });
    await logs.deleteMany({ appointmentId: { $in: ids } });
  }

  const snapshot = async () => ({ appointments: await appts.countDocuments(), logs: await logs.countDocuments() });
  const mailTo = (address) => stack.mail.messages.filter((m) => m.to.some((t) => t.toLowerCase() === address.toLowerCase()));

  async function book(body, opts) {
    return assertCreated(await post(body, opts));
  }

  // The request must be refused as invalid: 400 { error, fields } naming exactly the given
  // fields, and nothing stored or logged.
  async function expectInvalid(body, fields, { send = post } = {}) {
    const before = await snapshot();
    const res = await send(body);
    // If the app wrongly accepted it, take the booking out again so later cases are unaffected.
    if (res.status === 201 && res.data?.appointmentId) await removeAppointment(res.data.appointmentId);
    assertError(res, 400);
    assert.deepEqual(Object.keys(res.data).sort(), ['error', 'fields']);
    assert.ok(res.data.fields && typeof res.data.fields === 'object' && !Array.isArray(res.data.fields), '"fields" is an object');
    assert.deepEqual(Object.keys(res.data.fields).sort(), [...fields].sort(), 'exactly the invalid fields are named');
    for (const f of fields) {
      assert.equal(typeof res.data.fields[f], 'string');
      assert.ok(res.data.fields[f].trim().length > 0, `fields.${f} has a message`);
    }
    assert.deepEqual(await snapshot(), before, 'a rejected booking stores nothing');
    return res;
  }

  // For input the specification does not pin down: it may be refused (400, nothing stored, no
  // email), or accepted provided that what ends up stored passes `check` and that exactly one
  // confirmation goes out. Either way nothing breaks. `check` also receives that email.
  async function refusedOrStoredAs(body, check) {
    const before = await snapshot();
    const mailsBefore = stack.mail.messages.length;
    const res = await post(body);
    if (res.status === 201) {
      const doc = await rawDoc(res.data.appointmentId);
      try {
        assert.equal(stack.mail.messages.length, mailsBefore + 1, 'an accepted booking sends exactly one email');
        check(doc, stack.mail.messages.at(-1));
      } finally {
        await removeAppointment(res.data.appointmentId);
      }
    } else {
      assertError(res, 400);
      assert.deepEqual(await snapshot(), before, 'a rejected booking stores nothing');
      assert.equal(stack.mail.messages.length, mailsBefore, 'a rejected booking sends nothing');
    }
  }

  // The request must be refused as a double booking: 409 { error }, nothing stored.
  async function expectConflict(body, holder) {
    const before = await snapshot();
    const res = await post(body);
    if (res.status === 201 && res.data?.appointmentId) await removeAppointment(res.data.appointmentId);
    assertError(res, 409);
    assert.deepEqual(Object.keys(res.data), ['error']);
    if (holder) {
      assert.ok(!res.text.includes(holder.name), 'the refusal does not say who holds the slot');
      assert.ok(!res.text.includes(holder.email), 'the refusal does not reveal the other email');
    }
    assert.deepEqual(await snapshot(), before, 'a refused booking stores nothing');
    return res;
  }

  // Registers a final test in the current suite: the refused requests in it sent no email.
  // Bookings that were accepted along the way account for exactly one each.
  function expectMailOnlyForBookings() {
    let mails;
    let booked;
    before(() => { mails = stack.mail.messages.length; booked = confirmations; });
    test('none of the rejected requests sent an email', async () => {
      await sleep(150);
      assert.equal(stack.mail.messages.length - mails, confirmations - booked, 'emails sent, compared with bookings accepted in this suite');
    });
  }

  const feed = (query = '') => feedOf(stack.baseUrl, query);

  return {
    stack, visitor, admin, appts, logs, uniq, freshDate, freshSlot, valid, post, postRaw, rawDoc, adminRow, removeAppointment,
    clearDates, snapshot, mailTo, book, expectInvalid, refusedOrStoredAs, expectConflict, expectMailOnlyForBookings, feed,
  };
}

// ---------------------------------------------------------------------------
// Accepted bookings
// ---------------------------------------------------------------------------
const acceptedBookings = ({
  stack, visitor, admin, appts, logs, uniq, valid, post, postRaw, rawDoc, adminRow, snapshot, mailTo, book, expectInvalid, feed,
}) => describe('POST /api/appointments: accepted bookings', () => {
  test('GET /api/config describes what can be booked', async () => {
    const res = await visitor.get('/api/config');
    assert.equal(res.status, 200);
    assert.deepEqual(res.data.services, [
      { value: 'Web Design', label: 'Web Design' },
      { value: 'Development', label: 'Development' },
      { value: 'SEO', label: 'SEO & Analytics' },
    ]);
    assert.equal(res.data.appointmentMinutes, 60);
    assert.equal(res.data.timezone, TEST_TIMEZONE);
    assert.equal(typeof res.data.timezoneLabel, 'string');
    assert.ok(res.data.timezoneLabel.length > 0);
    const today = wallAt(Date.now()).date;
    assert.equal(res.data.today, today);
    assert.equal(res.data.lastBookableDate, addDays(today, 365));
  });

  test('201 { success, appointmentId, emailSent } and exactly one appointment, one log entry, one email', async () => {
    const body = valid({ name: 'Ada Lovelace', time: '14:30' });
    const before = await snapshot();
    const mailsBefore = stack.mail.messages.length;
    const res = await post(body);
    const data = assertCreated(res);
    assert.equal(data.emailSent, true);
    assert.equal(res.headers.get('set-cookie'), null, 'booking does not hand out cookies');
    assertSecurityHeaders(res);

    assert.deepEqual(await snapshot(), { appointments: before.appointments + 1, logs: before.logs + 1 });
    assert.equal(stack.mail.messages.length, mailsBefore + 1);
    assert.equal(mailTo(body.email).length, 1);

    const doc = await rawDoc(data.appointmentId);
    assert.ok(doc, 'the appointment is in the database');
    assert.equal(doc.name, 'Ada Lovelace');
    assert.equal(doc.email, body.email);
    assert.equal(doc.service, body.service);
    assert.equal(doc.date, body.date);
    assert.equal(doc.time, '14:30');
    assert.ok(doc.createdAt instanceof Date && Math.abs(Date.now() - doc.createdAt.getTime()) < 60000, 'createdAt is now');
    assert.equal(doc.reminderSentAt ?? null, null);

    const row = await adminRow(data.appointmentId);
    assert.ok(row, 'the admin list shows the booking');
    assert.deepEqual(Object.keys(row).sort(), ['createdAt', 'date', 'email', 'id', 'name', 'reminderError', 'reminderSentAt', 'service', 'time', 'updatedAt']);
    assert.deepEqual(
      { name: row.name, email: row.email, service: row.service, date: row.date, time: row.time, reminderSentAt: row.reminderSentAt, reminderError: row.reminderError },
      { name: 'Ada Lovelace', email: body.email, service: body.service, date: body.date, time: '14:30', reminderSentAt: null, reminderError: null },
    );

    const history = await admin.get('/api/logs');
    assert.equal(history.status, 200);
    const entries = history.data.filter((l) => l.appointmentId === data.appointmentId);
    assert.equal(entries.length, 1, 'one history entry for the booking');
    assert.equal(entries[0].action, 'create');
    assert.equal(typeof entries[0].details, 'string');
    assert.ok(!Number.isNaN(Date.parse(entries[0].timestamp)));

    const slots = await feed(`?from=${body.date}&to=${body.date}`);
    assert.ok(slots.some((s) => s.service === body.service && s.date === body.date && s.time === '14:30'), 'the public calendar shows the slot');
  });

  test('the stored appointment and its history entry have exactly the expected fields, types and times', async () => {
    const body = valid({ name: '  Rosalind   Franklin ', time: '9:05' });
    const { service, date, email } = body;
    const sentAt = Date.now();
    const { appointmentId } = await book(body);
    const answeredAt = Date.now();

    const { createdAt, updatedAt, ...doc } = await rawDoc(appointmentId);
    assert.deepEqual(doc, {
      _id: oid(appointmentId),
      name: 'Rosalind Franklin',
      email,
      service,
      date,
      time: '09:05',
      reminderSentAt: null,
      reminderClaimedAt: null,
      reminderRetryAt: null,
      reminderAttempts: 0,
      reminderError: null,
      __v: 0,
    });
    assert.ok(createdAt instanceof Date && createdAt >= sentAt && createdAt <= answeredAt, 'createdAt is a date, the moment of the booking');
    assert.deepEqual(updatedAt, createdAt, 'a new appointment has not been changed yet');

    const { _id, timestamp, ...entry } = await logs.findOne({ appointmentId: oid(appointmentId) });
    assert.ok(_id instanceof mongoose.Types.ObjectId);
    assert.deepEqual(entry, { appointmentId: oid(appointmentId), action: 'create', details: `Rosalind Franklin – ${service} on ${date} at 09:05`, __v: 0 });
    assert.equal(new Date(timestamp).toISOString(), timestamp);
  });

  for (const service of SERVICES) {
    test(`the service "${service}" can be booked`, async () => {
      const body = valid({ service });
      const data = await book(body);
      assert.equal((await rawDoc(data.appointmentId)).service, service);
      assert.equal((await adminRow(data.appointmentId)).service, service);
    });
  }

  test('every booking gets its own id', async () => {
    const ids = [];
    for (let i = 0; i < 6; i += 1) ids.push((await book(valid())).appointmentId);
    assert.equal(new Set(ids).size, ids.length);
  });

  test('the same person may hold several appointments', async () => {
    const who = { name: 'Repeat Customer', email: `repeat.${uniq()}@example.test` };
    const a = await book(valid(who));
    const b = await book(valid(who));
    const c = await book(valid(who));
    assert.equal(new Set([a.appointmentId, b.appointmentId, c.appointmentId]).size, 3);
    assert.equal(mailTo(who.email).length, 3, 'one confirmation per booking');
  });

  test('properties the form does not have are ignored (no mass assignment)', async () => {
    const body = valid({ time: '11:15' });
    const hostile = {
      ...body,
      _id: '507f1f77bcf86cd799439011',
      id: '507f1f77bcf86cd799439011',
      reminderSentAt: '2020-01-01T00:00:00.000Z',
      reminderAttempts: 99,
      reminderError: 'planted',
      createdAt: '2000-01-01T00:00:00.000Z',
      updatedAt: '2000-01-01T00:00:00.000Z',
      isAdmin: true,
      __v: 7,
    };
    const data = await book(hostile);
    assert.notEqual(data.appointmentId, '507f1f77bcf86cd799439011');
    const doc = await rawDoc(data.appointmentId);
    assert.equal(doc.reminderSentAt ?? null, null);
    assert.equal(doc.reminderAttempts ?? 0, 0);
    assert.equal(doc.reminderError ?? null, null);
    assert.ok(doc.createdAt.getTime() > Date.now() - 60000);
    assert.equal(doc.isAdmin, undefined);
    assert.equal(doc.id, undefined);
    assert.equal(await appts.countDocuments({ _id: oid('507f1f77bcf86cd799439011') }), 0);
    const row = await adminRow(data.appointmentId);
    assert.equal(row.reminderSentAt, null);
    assert.equal(row.reminderError, null);
  });

  test('"__proto__" and "constructor" in the body neither satisfy the form nor poison later requests', async () => {
    const full = { name: 'Polluted', email: 'polluted@example.test', service: 'SEO', date: day(346), time: '10:00' };
    await expectInvalid(null, FIELDS, { send: () => postRaw(JSON.stringify({ ['__proto__']: full }).replace('"__proto__"', '"__proto__"'), { 'content-type': 'application/json' }) });
    await expectInvalid(null, FIELDS, { send: () => postRaw(`{"__proto__": ${JSON.stringify(full)}}`, { 'content-type': 'application/json' }) });
    await expectInvalid(null, FIELDS, { send: () => postRaw(`{"constructor": {"prototype": ${JSON.stringify(full)}}}`, { 'content-type': 'application/json' }) });
    await expectInvalid({}, FIELDS);
  });

  test('a JSON content type with a charset is accepted', async () => {
    const body = valid();
    const res = await postRaw(JSON.stringify(body), { 'content-type': 'application/json; charset=utf-8' });
    assertCreated(res);
  });

  test('field names are case-sensitive: "Name"/"EMAIL" do not count', async () => {
    const g = good();
    await expectInvalid({ Name: g.name, EMAIL: g.email, Service: g.service, Date: g.date, Time: g.time }, FIELDS);
  });

  test('values in the query string are not a substitute for the body', async () => {
    const g = good();
    const qs = new URLSearchParams(g).toString();
    await expectInvalid(null, FIELDS, { send: () => visitor.request('POST', `/api/appointments?${qs}`, { body: '{}', headers: { 'content-type': 'application/json' } }) });
  });
});

// An appointment is saved with a database expression, and in one of those "$name" means "the
// field called name" and "$$NOW" the current time. What a visitor types must never be read that way.
const literalText = ({ stack, admin, valid, rawDoc, adminRow, mailTo, book }) => describe('text with a meaning in database expressions is stored and shown as typed', () => {
  const NAMES = [
    '$name', '$', '$$NOW', '$$ROOT', '$$REMOVE', '$$CURRENT.email', 'a.b.c', '{"$literal":1}', '{ $cond: [true, "a", "b"] }', '{"$set":{"service":"SEO"}}',
    `$& $1 $$ $\``, '${name} {{name}} %s',
  ];
  for (const name of NAMES) {
    test(`the name ${show(name)}`, async () => {
      const body = valid({ name });
      const { appointmentId } = await book(body);
      assert.equal((await rawDoc(appointmentId)).name, name, 'in the database');
      const row = await adminRow(appointmentId);
      assert.deepEqual([row.name, row.email, row.service, row.date, row.time], [name, body.email, body.service, body.date, body.time], 'in the admin list');
      const entry = (await admin.get('/api/logs')).data.find((l) => l.appointmentId === appointmentId);
      assert.ok(entry.details.startsWith(`${name} – `), `in the history: ${entry.details}`);
      const [mail] = mailTo(body.email);
      assert.ok(mail.text.includes(`Thanks for booking, ${name}!`), `in the confirmation: ${mail.text}`);
    });
  }

  for (const email of ['$email@example.test', '$$NOW@example.test', '$$REMOVE.{$now}@example.test']) {
    test(`the address ${show(email)}`, async () => {
      const { appointmentId, emailSent } = await book(valid({ email }));
      assert.equal((await rawDoc(appointmentId)).email, email);
      assert.equal((await adminRow(appointmentId)).email, email);
      assert.equal(emailSent, true);
      assert.deepEqual(stack.mail.messages.at(-1).to, [email]);
    });
  }
});

// ---------------------------------------------------------------------------
// Validation: wrong types and missing fields
// ---------------------------------------------------------------------------
const fieldTypes = ({ postRaw, expectInvalid, expectMailOnlyForBookings }) => describe('validation: every field must be a non-empty string', () => {
  const badValues = (goodValue) => [
    ['is missing', undefined],
    ['is null', null],
    ['is a number', 12345],
    ['is zero', 0],
    ['is true', true],
    ['is false', false],
    ['is an array holding a valid value', [goodValue]],
    ['is an empty array', []],
    ['is an object', { value: goodValue }],
    ['is an empty object', {}],
    ['is an empty string', ''],
    ['is only spaces', '   '],
    ['is only tabs and line breaks', '\t\r\n'],
  ];

  for (const field of FIELDS) {
    for (const [label, value] of badValues(good()[field])) {
      test(`${field} ${label} -> 400 naming "${field}"`, async () => {
        const body = good();
        if (value === undefined) delete body[field]; else body[field] = value;
        await expectInvalid(body, [field]);
      });
    }
  }

  test('date as a number (20270110) and time as a number (1000) are refused', async () => {
    await expectInvalid({ ...good(), date: 20270110 }, ['date']);
    await expectInvalid({ ...good(), time: 1000 }, ['time']);
    await expectInvalid({ ...good(), time: 10.5 }, ['time']);
  });

  test('an empty object names all five fields', async () => {
    const res = await expectInvalid({}, FIELDS);
    assert.ok(res.data.error.length > 10);
  });

  test('several invalid fields are all reported at once', async () => {
    await expectInvalid({ ...good(), email: 'nope', time: '25:00' }, ['email', 'time']);
    await expectInvalid({ ...good(), name: '', service: 'Plumbing', date: 'tomorrow' }, ['name', 'service', 'date']);
    await expectInvalid({ name: 7, email: 7, service: 7, date: 7, time: 7 }, FIELDS);
    await expectInvalid({ name: null, email: null, service: null, date: null, time: null }, FIELDS);
  });

  for (const [label, raw] of [
    ['an empty array', '[]'],
    ['an array holding a valid booking', null],
    ['an array of strings', '["Jane","jane@example.test"]'],
  ]) {
    test(`a body that is ${label} is refused with every field named`, async () => {
      const text = raw ?? JSON.stringify([good()]);
      await expectInvalid(null, FIELDS, { send: () => postRaw(text, { 'content-type': 'application/json' }) });
    });
  }

  expectMailOnlyForBookings();
});

// ---------------------------------------------------------------------------
// Validation: name
// ---------------------------------------------------------------------------
const namesAccepted = ({ valid, rawDoc, adminRow, book }) => describe('validation: names that are accepted, and how they are stored', () => {
  const cases = [
    ['a single character', 'A', 'A'],
    ['exactly 100 characters', 'x'.repeat(100), 'x'.repeat(100)],
    ['100 characters surrounded by spaces', `   ${'y'.repeat(100)}    `, 'y'.repeat(100)],
    ['leading and trailing spaces', '   Jane Doe   ', 'Jane Doe'],
    ['runs of inner spaces', 'Jane     Q.    Doe', 'Jane Q. Doe'],
    ['a long run of spaces that collapses well under the limit', `a${' '.repeat(150)}b`, 'a b'],
    ['accents and a hyphen', 'Zoë Müller-Lüdenscheidt', 'Zoë Müller-Lüdenscheidt'],
    ['Chinese', '李 小龍', '李 小龍'],
    ['Arabic', 'أحمد علي', 'أحمد علي'],
    ['an apostrophe', "Mary-Jane O'Neil", "Mary-Jane O'Neil"],
    ['an emoji', 'Sam 🚀 Rocket', 'Sam 🚀 Rocket'],
    ['a zero-width non-joiner, which Persian spelling needs', 'علی\u200cرضا', 'علی\u200cرضا'],
    ['digits only', '12345', '12345'],
    ['the text "null"', 'null', 'null'],
    ['the text "0"', '0', '0'],
    ['markup characters', '<b>Bob</b> & "Co"', '<b>Bob</b> & "Co"'],
    ['something that looks like a database command', 'Robert\'); DROP TABLE appointments;-- {"$gt":""}', 'Robert\'); DROP TABLE appointments;-- {"$gt":""}'],
    ['50 emoji', '😀'.repeat(50), '😀'.repeat(50)],
  ];
  for (const [label, input, stored] of cases) {
    test(`name with ${label} (${show(input)}) is stored as ${show(stored)}`, async () => {
      const body = valid({ name: input });
      const data = await book(body);
      assert.equal((await rawDoc(data.appointmentId)).name, stored, 'in the database');
      assert.equal((await adminRow(data.appointmentId)).name, stored, 'in the admin list');
    });
  }
});

const namesRefused = ({ expectInvalid, refusedOrStoredAs, expectMailOnlyForBookings }) => describe('validation: names that are refused', () => {
  const cases = [
    ['101 characters', 'x'.repeat(101)],
    ['101 characters after trimming', `  ${'x'.repeat(101)}  `],
    ['101 characters of words', `${'ab '.repeat(33)}ab`],
    ['500 characters', 'n'.repeat(500)],
    ['5000 characters', 'n'.repeat(5000)],
    ['a NUL character', 'Jane\u0000Doe'],
    ['only a NUL character', '\u0000'],
    ['a start-of-heading character', 'Jane\u0001'],
    ['a bell character', '\u0007Bell'],
    ['a backspace', 'Back\u0008space'],
    ['an escape sequence', 'Esc\u001b[31mRed'],
    ['a unit separator', 'Jane\u001fDoe'],
    ['a delete character', 'Del\u007fete'],
    ['only a non-breaking space', '\u00a0'],
    ['only an ideographic space', '\u3000'],
    ['only mixed Unicode spaces', '\u2003 \u2009\u00a0'],
    // The second block of control characters, U+0080-U+009F ("C1")
    ['the control character U+0080', 'Jane\u0080Doe'],
    ['the control character U+0085 (next line)', 'Jane\u0085Doe'],
    ['the control character U+009B (control sequence introducer)', 'Jane\u009b31mDoe'],
    ['the control character U+009F at the end', 'Jane Doe\u009f'],
    // Characters that reorder or hide text
    ['a right-to-left override', 'Jane\u202eeoD'],
    ['a left-to-right embedding', 'Jane \u202aDoe\u202c'],
    ['a right-to-left isolate', 'Jane \u2067Doe\u2069'],
    ['a left-to-right mark', 'Jane\u200e Doe'],
    ['a right-to-left mark', 'Jane\u200f Doe'],
    ['an Arabic letter mark, which also changes the direction', 'Jane\u061c Doe'],
    ['a zero-width space inside', 'Jane\u200bDoe'],
    ['a zero-width space at the end', 'Jane Doe\u200b'],
    ['a word joiner', 'Jane\u2060Doe'],
    // Nothing a reader could see
    ['only a zero-width space', '\u200b'],
    ['only a zero-width joiner', '\u200d'],
    ['only a combining accent', '\u0301'],
    ['only a soft hyphen', '\u00ad'],
    ['only a Hangul filler', '\u3164'],
    ['only the fillers of a Hangul syllable', '\u115f\u1160'],
    ['only half-width Hangul fillers', '\uffa0 \uffa0'],
    ['only blank Braille patterns', '\u2800\u2800'],
  ];
  for (const [label, input] of cases) {
    test(`name with ${label} (${show(input)}) -> 400`, async () => {
      await expectInvalid({ ...good(), name: input }, ['name']);
    });
  }

  test('no control character of either block (U+0000-U+001F, U+007F-U+009F) is ever stored in a name', async () => {
    const codes = [...Array(0x20).keys(), ...Array.from({ length: 0x21 }, (_, i) => 0x7f + i)];
    for (const code of codes) {
      const ch = String.fromCharCode(code);
      if (/\s/.test(ch)) continue; // white space: see below
      await expectInvalid({ ...good(), name: `Jane${ch}Doe` }, ['name']);
    }
  });

  // A tab or a line break is both "white space", which is tidied into one plain space like any
  // other, and a "control character", which a name may not contain. Either reading is fine as
  // long as no such character is ever stored or emailed. (The app tidies: these are accepted.)
  for (const [label, input] of [
    ['a tab', 'Jane\tDoe'],
    ['a line feed', 'Jane\nDoe'],
    ['a carriage return', 'Jane\rDoe'],
    ['a carriage return and line feed', 'Jane\r\nDoe'],
    ['a vertical tab', 'Jane\u000bDoe'],
    ['a form feed', 'Jane\u000cDoe'],
    ['a line separator', 'Jane\u2028Doe'],
    ['a paragraph separator', 'Jane\u2029Doe'],
    ['a zero-width no-break space', 'Jane\ufeffDoe'],
  ]) {
    test(`name with ${label} inside is refused, or stored and emailed with a plain space instead`, async () => {
      await refusedOrStoredAs({ ...good(), name: input }, (doc, mail) => {
        assert.equal(doc.name, 'Jane Doe');
        assert.ok(mail.text.includes('Jane Doe') && mail.html.includes('Jane Doe'), 'the email uses the tidied name');
        assert.ok(!mail.text.includes(input) && !mail.html.includes(input), 'and not the original one');
      });
    });
  }

  expectMailOnlyForBookings();
});

// ---------------------------------------------------------------------------
// Validation: email
// ---------------------------------------------------------------------------
const LONG_254 = `${'a'.repeat(64)}@${'b'.repeat(63)}.${'c'.repeat(63)}.${'d'.repeat(56)}.test`;
const LONG_255 = `${'a'.repeat(64)}@${'b'.repeat(63)}.${'c'.repeat(63)}.${'d'.repeat(57)}.test`;
// 250 characters as typed, but 257 with the domain in the form it is stored in.
const LONG_INTERNATIONAL = `${'a'.repeat(64)}@${'b'.repeat(63)}.${'c'.repeat(63)}.${'ü'.repeat(52)}.test`;

const emailsAccepted = ({ stack, valid, rawDoc, adminRow, mailTo, book, refusedOrStoredAs }) => describe('validation: email addresses that are accepted', () => {
  const cases = [
    'simple@example.test',
    'first.last@example.test',
    'first.middle.last@example.test',
    'user+tag@example.test',
    'user+tag+more@example.test',
    'user_name@example.test',
    'user-name@example.test',
    'x@example.test',
    '1234567890@example.test',
    'UPPER.Case@Example.TEST',
    "o'brien@example.test",
    'user@sub.example.test',
    'user@a.b.c.d.example.test',
    'user@ex-ample.test',
    'user@example123.test',
    'user@123example.test',
    'user@example.co.uk',
    'user@example.photography',
    'user@xn--bcher-kva.test',
    `${'a'.repeat(64)}@example.test`,
  ];
  for (const email of cases) {
    test(`${show(email)} is accepted, stored and receives the confirmation`, async () => {
      const data = await book(valid({ email }));
      const doc = await rawDoc(data.appointmentId);
      assert.equal(doc.email.toLowerCase(), email.toLowerCase());
      assert.equal((await adminRow(data.appointmentId)).email.toLowerCase(), email.toLowerCase());
      assert.equal(data.emailSent, true, 'the confirmation was sent');
      const delivered = mailTo(email);
      assert.equal(delivered.length, 1, 'exactly one confirmation reached that address');
      assert.equal(delivered[0].to.length, 1, 'and nobody else');
    });
  }

  // A domain may be written with letters of any language. Mail servers know it by its "xn--" name.
  for (const [email, stored] of [
    ['jane@müller.test', 'jane@xn--mller-kva.test'],
    ['Jane.Doe+tag@MÜLLER.Test', 'Jane.Doe+tag@xn--mller-kva.test'],
    ['jane@mu\u0308ller.test', 'jane@xn--mller-kva.test'], // the dots typed as a character of their own
    ['jane@shop.bücher.example.test', 'jane@shop.xn--bcher-kva.example.test'],
    ['  jane@straße.test ', 'jane@xn--strae-oqa.test'],
    ['jane@例え.テスト', 'jane@xn--r8jz45g.xn--zckzah'],
    ['jane@例え。テスト', 'jane@xn--r8jz45g.xn--zckzah'], // the full stop of a Japanese keyboard
    ['jane@пример.испытание', 'jane@xn--e1afmkfd.xn--80akhbyknj4f'],
  ]) {
    test(`${show(email)} is stored as ${show(stored)}, and the confirmation goes there`, async () => {
      const data = await book(valid({ email }));
      assert.equal((await rawDoc(data.appointmentId)).email, stored, 'in the database');
      assert.equal((await adminRow(data.appointmentId)).email, stored, 'in the admin list');
      assert.equal(data.emailSent, true);
      assert.deepEqual(stack.mail.messages.at(-1).to, [stored]);
    });
  }

  test('a 254-character address is accepted', async () => {
    assert.equal(LONG_254.length, 254);
    const data = await book(valid({ email: LONG_254 }));
    assert.equal((await rawDoc(data.appointmentId)).email, LONG_254);
  });

  test('spaces around an address are trimmed away (or the address is refused); they are never stored', async () => {
    await refusedOrStoredAs({ ...good(), email: '   padded.address@example.test  ' }, (doc) => {
      assert.equal(doc.email, 'padded.address@example.test');
    });
    await refusedOrStoredAs({ ...good(), email: 'padded.address@example.test\n' }, (doc) => {
      assert.equal(doc.email, 'padded.address@example.test');
    });
  });
});

const emailsRefused = ({ post, rawDoc, removeAppointment, expectInvalid, expectMailOnlyForBookings }) => describe('validation: email addresses that are refused', () => {
  const cases = [
    'plainaddress',
    'no-at-sign.example.test',
    'example.test',
    'http://example.test',
    '@',
    '@example.test',
    'user@',
    'user@.',
    'user@.test',
    'user@test.',
    'user@@example.test',
    'user@example@example.test',
    'user@.example.test',
    'user@example..test',
    'user@example.test.',
    'user@-example.test',
    'user@example-.test',
    'user name@example.test',
    'user @example.test',
    'user@ example.test',
    'user@exam ple.test',
    'user@example.test extra',
    'Jane Doe <jane@example.test>',
    '"Jane" <jane@example.test>',
    '<jane@example.test>',
    'jane@example.test>',
    'jane@example.test,other@example.test',
    'jane@example.test, other@example.test',
    'jane@example.test;other@example.test',
    'jane@example.test\nBcc: other@example.test',
    'jane@example.test\r\nBcc: other@example.test',
    'jane@example.test\r\nSubject: hijacked',
    'jane\n@example.test',
    'jane@exam\tple.test',
    'mailto:jane@example.test',
    'jane(comment)@example.test',
    'jane@example,test',
    'jane@exam!ple.test',
    'jane@exam$ple.test',
    'jane@example.test/path',
    'jane@example.test?subject=x',
    'jane@example.test#fragment',
    'jane@[example.test',
    'jane@exam\u0000ple.test',
    'jane@exam\\ple.test',
    'ja"ne@example.test',
    'ja:ne@example.test',
    'ja;ne@example.test',
    'ja<ne@example.test',
    'ja>ne@example.test',
    'ja,ne@example.test',
    'ja[ne@example.test',
    'ja]ne@example.test',
    'ja\\ne@example.test',
    // domains with letters of another language that are not usable either
    'jane@müller',
    'jane@.müller.test',
    'jane@müller..test',
    'jane@müller.test.',
    'jane@mü ller.test',
    'jane@mü_ller.test',
    'jane@mü,ller.test',
    'jane@müller.test:25',
    'jane@müller.test, other@example.test',
    'jane@müller@example.test',
    'jane@example@müller.test',
    'jane@xn--ü.test',
    `jane@${'ü'.repeat(63)}.test`,
    LONG_INTERNATIONAL,
    LONG_255,
    `${'a'.repeat(60)}@${'b'.repeat(60)}.${'c'.repeat(60)}.${'d'.repeat(60)}.${'e'.repeat(60)}.test`,
  ];
  for (const email of cases) {
    test(`${show(email)} -> 400`, async () => {
      await expectInvalid({ ...good(), email }, ['email']);
    });
  }

  test('the 255-character address really is one character too long', () => {
    assert.equal(LONG_255.length, 255);
    assert.equal(LONG_INTERNATIONAL.length, 250);
  });

  // The visitor would not notice that the confirmation went to another address than the one typed.
  test('what does not belong in a domain is refused, not cut off, also when the domain has letters of another language', async () => {
    const accepted = [];
    for (const domain of ['example.test/path', 'example.test?subject=x', 'example.test#fragment', 'example.test\\path', 'exam%2eple.test']) {
      for (const email of [`jane@${domain}`, `jane@${domain.replace('example', 'exämple').replace('exam%', 'exäm%')}`]) {
        const res = await post({ ...good(), email });
        if (res.status === 201) {
          accepted.push(`${email} was stored as ${(await rawDoc(res.data.appointmentId)).email}`);
          await removeAppointment(res.data.appointmentId);
        } else {
          assertError(res, 400);
        }
      }
    }
    assert.deepEqual(accepted, []);
  });

  // An address with an invisible control character in it does not "look like an address",
  // can never receive mail, and ends up in the admin's list and mail links.
  for (const [label, ch] of [['NUL', '\u0000'], ['bell', '\u0007'], ['escape', '\u001b'], ['delete', '\u007f']]) {
    test(`an address with a ${label} control character in it (${show(`jane${ch}doe@example.test`)}) -> 400`, async () => {
      await expectInvalid({ ...good(), email: `jane${ch}doe@example.test` }, ['email']);
    });
  }

  // The same goes for characters nobody can see at all.
  for (const [label, ch] of [
    ['zero-width space', '\u200b'], ['zero-width non-joiner', '\u200c'], ['zero-width joiner', '\u200d'], ['zero-width no-break space', '\ufeff'],
    ['word joiner', '\u2060'], ['soft hyphen', '\u00ad'], ['right-to-left override', '\u202e'], ['left-to-right mark', '\u200e'],
    ['non-breaking space', '\u00a0'], ['ideographic space', '\u3000'], ['line separator', '\u2028'], ['C1 control character', '\u0085'],
    ['Arabic letter mark', '\u061c'], ['combining grapheme joiner', '\u034f'], ['variation selector', '\ufe0f'], ['Hangul filler', '\u3164'],
    ['blank Braille pattern', '\u2800'],
  ]) {
    test(`an address with a ${label} in it -> 400`, async () => {
      await expectInvalid({ ...good(), email: `jane${ch}doe@example.test` }, ['email']);
      await expectInvalid({ ...good(), email: `jane.doe@exam${ch}ple.test` }, ['email']);
      await expectInvalid({ ...good(), email: `jane.doe@exäm${ch}ple.test` }, ['email']);
    });
  }

  expectMailOnlyForBookings();
});

// ---------------------------------------------------------------------------
// Validation: service
// ---------------------------------------------------------------------------
const services = ({ expectInvalid, refusedOrStoredAs, expectMailOnlyForBookings }) => describe('validation: service must be exactly one of the three', () => {
  const cases = [
    'web design', 'WEB DESIGN', 'Web design', 'WebDesign', 'Web  Design', 'Web-Design', 'Web Design!',
    'development', 'Dev', 'Developments',
    'seo', 'Seo', 'SEO & Analytics', 'SEO &amp; Analytics', 'SEO and Analytics',
    'Other', 'Consulting', 'All', '*', '0', '1',
    'Web Design\u0000', 'Development\nSEO', 'Web Design,SEO', 'Web Design;SEO',
    '__proto__', 'constructor', 'toString', 'hasOwnProperty', 'length',
    '<script>alert(1)</script>', '{"$ne":null}', 's'.repeat(3000),
  ];
  for (const service of cases) {
    test(`service ${show(service)} -> 400`, async () => {
      await expectInvalid({ ...good(), service }, ['service']);
    });
  }

  for (const service of [' Web Design', 'Web Design ', ' SEO ', 'Development\n']) {
    test(`service with stray whitespace ${show(service)} is refused, or stored as the exact service name`, async () => {
      await refusedOrStoredAs({ ...good(), service }, (doc) => {
        assert.equal(doc.service, service.trim());
      });
    });
  }

  expectMailOnlyForBookings();
});

// ---------------------------------------------------------------------------
// Validation: date
// ---------------------------------------------------------------------------
const datesRefused = ({ expectInvalid, refusedOrStoredAs, expectMailOnlyForBookings }) => describe('validation: date must be a real calendar date written YYYY-MM-DD', () => {
  const sample = findDate((d) => d[5] === '0' && d[8] === '0', 3, 364) || day(40); // month and day both below 10
  const [Y, M, D] = sample.split('-');
  const thisYear = Number(TODAY.slice(0, 4));
  const years = [thisYear, thisYear + 1];

  const cases = [
    // The three named in the specification
    ['February 29 in a year that has none', '2027-02-29'],
    ['month 13', '2026-13-01'],
    ['month 00', '2026-00-10'],
    // Words
    ['a word', 'tomorrow'], ['a word', 'today'], ['a word', 'now'], ['words', 'next friday'],
    ['a written date', 'January 10, 2027'], ['a written date', '10 Jan 2027'], ['a JavaScript date string', 'Sun Jan 10 2027'],
    // Wrong separators and orders
    ['slashes', `${Y}/${M}/${D}`], ['dots', `${Y}.${M}.${D}`], ['spaces', `${Y} ${M} ${D}`], ['no separators', `${Y}${M}${D}`],
    ['underscores', `${Y}_${M}_${D}`], ['day-month-year', `${D}-${M}-${Y}`], ['month/day/year', `${M}/${D}/${Y}`],
    ['an unpadded month', `${Y}-${Number(M)}-${D}`], ['an unpadded day', `${Y}-${M}-${Number(D)}`], ['unpadded month and day', `${Y}-${Number(M)}-${Number(D)}`],
    ['a two-digit year', `${Y.slice(2)}-${M}-${D}`], ['a five-digit year', `1${Y}-${M}-${D}`],
    ['a leading minus', `-${sample}`], ['a leading plus', `+${sample}`],
    ['a date-time', `${sample}T10:00`], ['an ISO timestamp', `${sample}T10:00:00.000Z`], ['a date and time', `${sample} 10:00`],
    ['a trailing NUL', `${sample}\u0000`], ['text after the date', `${sample}abc`], ['text before the date', `x${sample}`],
    ['full-width digits', '２０２７-０１-１０'], ['Arabic-Indic digits', '٢٠٢٧-٠١-١٠'],
    ['a millisecond timestamp', '1800000000000'], ['"NaN"', 'NaN'], ['"Infinity"', 'Infinity'], ['"null"', 'null'], ['"undefined"', 'undefined'],
    ['"[object Object]"', '[object Object]'], ['only dashes', '--'], ['an empty date shape', '0000-00-00'],
    // Year out of range
    ['year 0000', '0000-01-01'], ['year 0001', '0001-01-01'], ['year 1899', '1899-12-31'], ['year 1999', '1999-12-31'],
    ['year 2101', '2101-01-01'], ['year 2500', '2500-06-15'], ['year 9999', '9999-12-31'], ['year 10000', '10000-01-01'], ['year 99999', '99999-12-31'],
  ];
  for (const y of years) {
    cases.push(
      [`month 13 of ${y}`, `${y}-13-01`], [`month 00 of ${y}`, `${y}-00-10`], [`day 00 in ${y}`, `${y}-06-00`], [`day 32 in ${y}`, `${y}-01-32`],
      [`February 30, ${y}`, `${y}-02-30`], [`February 31, ${y}`, `${y}-02-31`], [`April 31, ${y}`, `${y}-04-31`],
      [`June 31, ${y}`, `${y}-06-31`], [`September 31, ${y}`, `${y}-09-31`], [`November 31, ${y}`, `${y}-11-31`], [`day 99 in ${y}`, `${y}-12-99`],
    );
    if (!isLeap(y)) cases.push([`February 29, ${y} (not a leap year)`, `${y}-02-29`]);
  }
  for (const [label, date] of cases) {
    test(`date with ${label} (${show(date)}) -> 400`, async () => {
      await expectInvalid({ ...good(), date }, ['date']);
    });
  }

  for (const date of [` ${sample}`, `${sample} `, `${sample}\n`]) {
    test(`date with stray whitespace ${show(date)} is refused, or stored without it`, async () => {
      await refusedOrStoredAs({ ...good(), date, service: 'SEO', time: '04:44' }, (doc) => {
        assert.equal(doc.date, sample);
      });
    });
  }

  expectMailOnlyForBookings();
});

const datesAccepted = ({ valid, rawDoc, adminRow, clearDates, book, feed }) => describe('validation: real calendar dates are accepted', () => {
  const special = [
    ['the day after tomorrow', day(2)],
    ['a week from now', day(7)],
    ['a month from now', day(30)],
    ['364 days from now', day(364)],
    ['the next February 28', findDate((d) => d.endsWith('-02-28'), 2, 364)],
    ['the next February 29', findDate((d) => d.endsWith('-02-29'), 2, 364)],
    ['the next April 30', findDate((d) => d.endsWith('-04-30'), 2, 364)],
    ['the next 31st of a month', findDate((d) => d.endsWith('-31'), 2, 364)],
    ['the next December 31', findDate((d) => d.endsWith('-12-31'), 2, 364)],
    ['the next January 1', findDate((d) => d.endsWith('-01-01'), 2, 364)],
  ];
  for (const [label, date] of special) {
    test(`${label}${date ? ` (${date})` : ''} can be booked`, async (t) => {
      if (!date) return t.skip('no such date inside the booking window today');
      await clearDates([date]);
      try {
        const body = valid({ service: 'SEO', date, time: '03:33' });
        const data = await book(body);
        assert.equal((await rawDoc(data.appointmentId)).date, date);
        assert.equal((await adminRow(data.appointmentId)).date, date);
        assert.deepEqual(await feed(`?from=${date}&to=${date}`), [{ service: 'SEO', date, time: '03:33' }]);
      } finally {
        await clearDates([date]);
      }
    });
  }
});

// ---------------------------------------------------------------------------
// Validation: time
// ---------------------------------------------------------------------------
const timesAccepted = ({ valid, rawDoc, adminRow, book, refusedOrStoredAs, feed }) => describe('validation: times that are accepted are stored as HH:MM', () => {
  const cases = [
    ['9:05', '09:05'],
    ['09:05', '09:05'],
    ['09:05:00', '09:05'],
    ['9:05:00', '09:05'],
    ['0:00', '00:00'],
    ['00:00', '00:00'],
    ['1:01', '01:01'],
    ['12:00', '12:00'],
    ['12:30:00', '12:30'],
    ['19:07', '19:07'],
    ['23:59', '23:59'],
    ['23:59:00', '23:59'],
  ];
  for (const [input, stored] of cases) {
    test(`time ${show(input)} is stored as "${stored}"`, async () => {
      const body = valid({ time: input });
      const data = await book(body);
      assert.equal((await rawDoc(data.appointmentId)).time, stored, 'in the database');
      assert.equal((await adminRow(data.appointmentId)).time, stored, 'in the admin list');
      const slots = await feed(`?from=${body.date}&to=${body.date}`);
      assert.ok(slots.some((s) => s.service === body.service && s.time === stored), 'in the public calendar');
    });
  }

  for (const input of [' 09:05', '09:05 ', '\t09:05\n', '09:05:30', '09:05:00.000']) {
    test(`time ${show(input)} is refused, or stored as "09:05"`, async () => {
      await refusedOrStoredAs({ ...good(), time: input, service: 'Development' }, (doc) => {
        assert.equal(doc.time, '09:05');
      });
    });
  }
});

const timesRefused = ({ expectInvalid, expectMailOnlyForBookings }) => describe('validation: times that are refused', () => {
  const cases = [
    '24:00', '23:60', '24:01', '25:00', '99:99', '12:60', '12:99',
    '9am', '9 am', '9:05am', '09:05 AM', '9:05 PM', 'noon', 'midnight', 'now', 'morning',
    '9', '09', '0905', '905', '9.05', '09-05', '09h05', '09 05', '9,05',
    '9:5', '09:5', '9:050', '009:05', '09:005',
    '-1:00', '-09:05', '+09:05', '09:-5',
    '09:05:60', '09:05:99', '09:05:', '09:', ':05', ':', '::', '09::05', '9:05:00:00',
    '09:05Z', '09:05+01:00', 'T09:05', '2027-01-10T09:05', '1e1:00', '0x9:05',
    '９:０５', '٠٩:٠٥', '09:05\u0000', '09\n:05', 'null', 'NaN', 'true',
  ];
  for (const time of cases) {
    test(`time ${show(time)} -> 400`, async () => {
      await expectInvalid({ ...good(), time }, ['time']);
    });
  }

  expectMailOnlyForBookings();
});

// ---------------------------------------------------------------------------
// The booking window
// ---------------------------------------------------------------------------
const bookingWindow = ({ visitor, uniq, valid, post, rawDoc, removeAppointment, clearDates, snapshot, mailTo, book, feed, farApp }) => describe('booking window: the start must be in the future and its date at most 365 days ahead', () => {
  async function expectOutsideWindow(when, service = 'Web Design') {
    const before = await snapshot();
    const res = await post({ ...good(), service, ...when });
    if (res.status === 201 && res.data?.appointmentId) await removeAppointment(res.data.appointmentId);
    assertError(res, 400);
    assert.deepEqual(Object.keys(res.data).sort(), ['error', 'fields']);
    const named = Object.keys(res.data.fields);
    assert.ok(named.length > 0 && named.every((f) => f === 'date' || f === 'time'), `the date or the time is named, got ${JSON.stringify(named)}`);
    assert.deepEqual(await snapshot(), before, 'nothing is stored');
    return res;
  }

  test('a start three minutes from now is accepted', async () => {
    const when = wallAt(Date.now() + 3 * MIN);
    await clearDates([when.date]);
    const data = await book(valid({ service: 'Web Design', ...when }));
    const doc = await rawDoc(data.appointmentId);
    assert.equal(doc.date, when.date);
    assert.equal(doc.time, when.time);
    await removeAppointment(data.appointmentId);
  });

  test('the minute that has already begun is refused', async () => {
    await expectOutsideWindow(wallAt(Date.now()));
  });

  test('one minute ago is refused', async () => {
    await expectOutsideWindow(wallAt(Date.now() - MIN));
  });

  for (const [label, ms] of [['an hour ago', 60 * MIN], ['twelve hours ago', 12 * 60 * MIN], ['a day ago', DAY], ['a week ago', 7 * DAY], ['a year ago', 365 * DAY]]) {
    test(`${label} is refused`, async () => {
      await expectOutsideWindow(wallAt(Date.now() - ms));
    });
  }

  test('today at 00:00 and yesterday at 23:59 are refused', async () => {
    const today = wallAt(Date.now()).date;
    await expectOutsideWindow({ date: today, time: '00:00' });
    await expectOutsideWindow({ date: addDays(today, -1), time: '23:59' });
    await expectOutsideWindow({ date: addDays(today, -1), time: '00:00' });
  });

  test('dates long past are refused', async () => {
    await expectOutsideWindow({ date: '2020-02-29', time: '10:00' });
    await expectOutsideWindow({ date: '2000-01-01', time: '00:00' });
    await expectOutsideWindow({ date: addDays(TODAY, -3650), time: '12:00' });
  });

  // The limit is about the date, not about 365 times 24 hours: the whole last day counts.
  test('the whole last bookable day can be booked, from 00:00 up to 23:59', async () => {
    await awayFromMidnight();
    const cfg = (await visitor.get('/api/config')).data;
    const last = cfg.lastBookableDate;
    assert.equal(cfg.today, wallAt(Date.now()).date);
    assert.equal(last, addDays(cfg.today, 365), 'the last bookable date is 365 days after today at the business');
    await clearDates([last]);
    // The current time of day is exactly 365 days away; a minute later and 23:59 are further.
    const now = wallAt(Date.now()).time;
    const justLater = wallAt(Date.now() + 2 * MIN).time;
    for (const [service, time] of [['Development', '00:00'], ['Web Design', now], ['SEO', '23:59']]) {
      const data = await book(valid({ service, date: last, time }));
      const doc = await rawDoc(data.appointmentId);
      assert.deepEqual([doc.date, doc.time], [last, time]);
      assert.equal(data.emailSent, true);
    }
    const slots = await feed();
    for (const time of ['00:00', now, '23:59']) assert.ok(slots.some((s) => s.date === last && s.time === time), `the default calendar feed shows ${last} ${time}`);
    await clearDates([last]);
    await book(valid({ service: 'Web Design', date: last, time: justLater }));
    await clearDates([last]);
  });

  test('the day after the last bookable date is refused at any time of day, for every service', async () => {
    await awayFromMidnight();
    const cfg = (await visitor.get('/api/config')).data;
    const next = addDays(cfg.lastBookableDate, 1);
    for (const time of ['00:00', '00:01', '09:00', wallAt(Date.now()).time, '23:59']) {
      const res = await expectOutsideWindow({ date: next, time });
      assert.deepEqual(Object.keys(res.data.fields), ['date'], 'it is the date that is wrong');
      assert.match(res.data.error, /year|365|ahead|far|late/i, 'the message says it is too far ahead');
    }
    for (const service of SERVICES) await expectOutsideWindow({ date: next, time: '00:00' }, service);
  });

  for (const [label, n] of [['367 days', 367], ['400 days', 400], ['two years', 730], ['ten years', 3650]]) {
    test(`${label} ahead is refused`, async () => {
      await expectOutsideWindow({ date: day(n), time: '10:00' });
    });
  }

  test('past and too-far dates are refused for every service', async () => {
    for (const service of SERVICES) {
      await expectOutsideWindow(wallAt(Date.now() - 5 * MIN), service);
      await expectOutsideWindow({ date: day(500), time: '10:00' }, service);
    }
  });

  test('past/future is judged on the business clock (TIMEZONE), not on the clock of the server', async () => {
    await awayFromMidnight(FAR_TIMEZONE);
    const far = client(farApp.baseUrl);
    const cfg = (await far.get('/api/config')).data;
    assert.equal(cfg.timezone, FAR_TIMEZONE);
    assert.equal(cfg.today, wallAt(Date.now(), FAR_TIMEZONE).date);
    assert.equal(cfg.lastBookableDate, addDays(cfg.today, 365));

    // Two minutes ago at the business is refused...
    const justPast = wallAt(Date.now() - 2 * MIN, FAR_TIMEZONE);
    const before = await snapshot();
    const refused = await far.post('/api/appointments', { ...good(), service: 'SEO', ...justPast });
    if (refused.status === 201) await removeAppointment(refused.data.appointmentId);
    assertError(refused, 400);
    assert.deepEqual(await snapshot(), before);

    // ...and three minutes from now at the business is accepted.
    const soon = wallAt(Date.now() + 3 * MIN, FAR_TIMEZONE);
    await clearDates([soon.date]);
    const email = `far.${uniq()}@example.test`;
    const ok = await far.post('/api/appointments', { name: 'Far Away', email, service: 'SEO', ...soon });
    const data = assertCreated(ok);
    assert.equal(data.emailSent, true);
    const [mail] = mailTo(email);
    assert.ok(mail, 'the confirmation arrived');
    assert.ok(mail.text.includes(cfg.timezoneLabel) || mail.text.includes(FAR_TIMEZONE), `the email names the business timezone: ${mail.text}`);
    await removeAppointment(data.appointmentId);
  });

  test('the last bookable day is counted from the date at the business, too', async () => {
    await awayFromMidnight(FAR_TIMEZONE);
    const far = client(farApp.baseUrl);
    const last = addDays(wallAt(Date.now(), FAR_TIMEZONE).date, 365);
    await clearDates([last]);
    const data = assertCreated(await far.post('/api/appointments', valid({ service: 'SEO', date: last, time: '23:59' })));
    await removeAppointment(data.appointmentId);
    const before = await snapshot();
    const refused = await far.post('/api/appointments', valid({ service: 'SEO', date: addDays(last, 1), time: '00:00' }));
    assertError(refused, 400);
    assert.deepEqual(Object.keys(refused.data.fields), ['date']);
    assert.deepEqual(await snapshot(), before);
  });
});

// ---------------------------------------------------------------------------
// The nights the clocks change
// ---------------------------------------------------------------------------
const clockChanges = ({
  appts, valid, post, rawDoc, clearDates, mailTo, book, expectInvalid, expectConflict, expectMailOnlyForBookings,
}) => describe('the nights the clocks change', () => {
  const { spring, fall } = CLOCK_CHANGES;
  beforeEach(() => clearDates([spring, fall].filter(Boolean).flatMap((d) => [addDays(d, -1), d, addDays(d, 1)])));

  const minutesOf = (time) => Number(time.slice(0, 2)) * 60 + Number(time.slice(3));
  const realMinutes = (date, a, b) => Math.abs(instantOf(date, a) - instantOf(date, b)) / MIN;

  test('daylight saving starts on the date the calendar says', (t) => {
    if (TODAY >= '2027-03-13' || TODAY < '2026-03-20') return t.skip('2027-03-14 is not inside the booking window today');
    assert.equal(spring, '2027-03-14');
  });

  test(`${spring}: the hour the clock skips (02:00-02:59) is refused with a message on "time"`, async (t) => {
    if (!spring) return t.skip('daylight saving does not start inside the booking window today');
    for (const time of ['02:00', '02:01', '02:30', '02:59', '2:30', '02:30:00']) {
      const res = await expectInvalid(valid({ service: 'Development', date: spring, time }), ['time']);
      assert.match(res.data.fields.time, /clock|daylight|skip|exist/i, 'the message explains why');
      assert.equal(res.data.error, res.data.fields.time, 'and is the message the page shows');
    }
    for (const service of SERVICES) await expectInvalid(valid({ service, date: spring, time: '02:30' }), ['time']);
    // Together with another mistake, both are named.
    await expectInvalid({ ...valid({ date: spring, time: '02:30' }), email: 'nope' }, ['email', 'time']);
  });

  test(`${spring}: the minutes around the skipped hour can be booked, and so can 02:30 on the nights before and after`, async (t) => {
    if (!spring) return t.skip('daylight saving does not start inside the booking window today');
    for (const [service, date, time] of [
      ['Web Design', spring, '01:59'], ['Development', spring, '03:00'],
      ['SEO', addDays(spring, -1), '02:30'], ['SEO', addDays(spring, 1), '02:30'],
    ]) {
      const data = await book(valid({ service, date, time }));
      const doc = await rawDoc(data.appointmentId);
      assert.deepEqual([doc.date, doc.time], [date, time]);
    }
  });

  // On the clock 01:30 and 03:00 are 90 minutes apart; that night only 30 minutes pass.
  const SPRING = [
    ['01:30', '03:00', 409], ['03:00', '01:30', 409],
    ['01:01', '03:00', 409], ['03:00', '01:01', 409],
    ['01:59', '03:00', 409], ['01:59', '03:58', 409], ['03:58', '01:59', 409],
    ['01:00', '03:00', 201], ['03:00', '01:00', 201],
    ['01:59', '03:59', 201], ['01:30', '03:30', 201],
    ['00:30', '01:29', 409], ['00:30', '01:30', 201], ['03:00', '03:59', 409], ['03:00', '04:00', 201],
  ];
  for (const [first, second, expected] of SPRING) {
    test(`${spring}: ${first} is booked; ${second} for the same service -> ${expected}`, async (t) => {
      if (!spring) return t.skip('daylight saving does not start inside the booking window today');
      const real = realMinutes(spring, first, second);
      const clash = real < 60 || Math.abs(minutesOf(first) - minutesOf(second)) < 60;
      assert.equal(clash ? 409 : 201, expected, `the table is right: ${real} real minutes apart`);
      const holder = valid({ service: 'SEO', date: spring, time: first });
      await book(holder);
      const attempt = valid({ service: 'SEO', date: spring, time: second });
      if (expected === 409) {
        await expectConflict(attempt, holder);
        assert.equal(mailTo(attempt.email).length, 0, 'no confirmation for a refused booking');
      } else await book(attempt);
      // Another service is never in the way.
      await book(valid({ service: 'Web Design', date: spring, time: second }));
    });
  }

  test(`${spring}: 01:30 and 03:00 requested at the same instant: exactly one is booked`, async (t) => {
    if (!spring) return t.skip('daylight saving does not start inside the booking window today');
    const results = await Promise.all(Array.from({ length: 8 }, (_, i) => post(valid({ service: 'Development', date: spring, time: i % 2 ? '01:30' : '03:00' }))));
    assert.deepEqual(results.map((r) => r.status).sort(), [201, ...Array(7).fill(409)]);
    assert.equal(await appts.countDocuments({ date: spring }), 1);
  });

  // 01:30 happens twice on this night; it is still one slot on the calendar.
  const FALL = [
    ['01:30', '01:30', 409], ['01:30', '02:00', 409], ['01:30', '02:29', 409], ['01:30', '00:31', 409],
    ['01:30', '02:30', 201], ['01:30', '00:30', 201], ['00:30', '01:30', 201], ['02:00', '01:01', 409], ['02:00', '01:00', 201],
  ];
  for (const [first, second, expected] of FALL) {
    test(`${fall}: ${first} is booked; ${second} for the same service -> ${expected}`, async (t) => {
      if (!fall) return t.skip('daylight saving does not end inside the booking window today');
      const holder = valid({ service: 'Development', date: fall, time: first });
      await book(holder);
      const attempt = valid({ service: 'Development', date: fall, time: second });
      if (expected === 409) await expectConflict(attempt, holder);
      else await book(attempt);
    });
  }

  expectMailOnlyForBookings();
});

// ---------------------------------------------------------------------------
// The booking history cannot be written
// ---------------------------------------------------------------------------
const brokenHistory = ({
  stack, admin, appts, logs, freshDate, valid, post, rawDoc, adminRow, mailTo, book, expectConflict, expectMailOnlyForBookings, feed,
}) => describe('a booking history that cannot be written does not make a booking look failed', () => {
  // MongoDB itself refuses every new history entry while this rule is in place.
  const refuseHistory = (on) => stack.db.db.command({
    collMod: 'logs', validator: on ? { neverPresent: { $exists: true } } : {}, validationLevel: on ? 'strict' : 'off', validationAction: 'error',
  });
  before(() => refuseHistory(true));
  after(() => refuseHistory(false));

  test('the rig really makes history entries fail', async () => {
    await assert.rejects(logs.insertOne({ action: 'create', details: 'x', timestamp: new Date().toISOString() }), /validation/i);
  });

  test('the booking is stored, answered with 201 and confirmed by email', async () => {
    const logsBefore = await logs.countDocuments();
    const body = valid({ time: '10:00' });
    const data = await book(body);
    assert.equal(data.emailSent, true);
    assert.equal(mailTo(body.email).length, 1, 'exactly one confirmation');
    const doc = await rawDoc(data.appointmentId);
    assert.deepEqual([doc.name, doc.email, doc.service, doc.date, doc.time], [body.name, body.email, body.service, body.date, '10:00']);
    assert.ok(await adminRow(data.appointmentId), 'the admin sees it');
    assert.ok((await feed(`?from=${body.date}&to=${body.date}`)).some((s) => s.service === body.service && s.time === '10:00'), 'and so does the public calendar');
    assert.equal(await logs.countDocuments(), logsBefore, 'the history entry is what is missing');
    assert.equal((await admin.get('/api/logs')).status, 200, 'the history page still loads');

    await expectConflict(valid({ service: body.service, date: body.date, time: '10:59' }), body);
  });

  test('double booking is still prevented, and nobody has to wait for a lock left behind', async () => {
    const date = freshDate();
    const { value: results, ms, timedOut } = await within(Promise.all(Array.from({ length: 8 }, () => post(valid({ service: 'SEO', date, time: '10:00' })))), 5000);
    assert.ok(!timedOut, 'the requests were still waiting after 5 seconds');
    assert.deepEqual(results.map((r) => r.status).sort(), [201, ...Array(7).fill(409)], `after ${ms} ms`);
    assert.equal(await appts.countDocuments({ service: 'SEO', date }), 1);
  });

  test('once the history can be written again, new bookings are recorded', async () => {
    await refuseHistory(false);
    const data = await book(valid());
    assert.equal(await logs.countDocuments({ appointmentId: oid(data.appointmentId), action: 'create' }), 1);
  });

  expectMailOnlyForBookings();
});

// ---------------------------------------------------------------------------
// The database is down
// ---------------------------------------------------------------------------
// These tests build on each other: running, stopped, running again, stopped in mid-booking.
// The limits on this rig are low on purpose: BOOKINGS_PER_HOUR=3 and LOGIN_MAX_ATTEMPTS=2.
const databaseDown = ({ stack, visitor, admin, post, mailTo, book, expectConflict, stopMongo, startMongoAgain }) => describe('while MongoDB is stopped', () => {
  const QUICK_MS = 3000; // "quickly": answered at once, with room for a busy computer
  const early = { name: 'Before Outage', email: 'before.outage@example.test', service: 'SEO', date: day(20), time: '10:00' };
  const during = { name: 'During Outage', email: 'during.outage@example.test', service: 'SEO', date: day(20), time: '14:00' };
  let earlyId;

  // Waits until the app is ready for work again.
  async function untilHealthy(ms = 40000) {
    const deadline = Date.now() + ms;
    while ((await visitor.get('/api/health')).status !== 200) {
      assert.ok(Date.now() < deadline, `the app had not found the database again after ${ms} ms`);
      await sleep(100);
    }
  }

  test('before the outage everything works', async () => {
    earlyId = (await book(early)).appointmentId;
    assert.equal((await visitor.get('/api/health')).status, 200);
    await stopMongo();
  });

  test('booking, listing, logging in and every other API route answer 503 { error } quickly', async () => {
    const guest = client(stack.baseUrl);
    const requests = [
      ['book a free slot', () => post(during)],
      ['book a taken slot', () => post({ ...during, time: early.time })],
      ['the admin list', () => admin.get('/api/appointments')],
      ['log in', () => guest.login()],
      ['log in with a wrong password', () => guest.login('wrong-password')],
      ['the public calendar', () => visitor.get('/api/public-appointments')],
      ['the public calendar with a range', () => visitor.get(`/api/public-appointments?from=${day(1)}&to=${day(30)}`)],
      ['the history', () => admin.get('/api/logs')],
      ['the session', () => admin.get('/api/session')],
      ['an edit', () => admin.put(`/api/appointments/${earlyId}`, { name: 'Changed' })],
      ['a delete', () => admin.del(`/api/appointments/${earlyId}`)],
    ];
    // Twice: right after the database went away, and once the app has had time to notice.
    for (const round of ['right after the stop', 'a second later']) {
      for (const [label, send] of requests) {
        const { value: res, ms, timedOut } = await within(send(), 15000);
        assert.ok(!timedOut, `${label} (${round}) was still hanging after 15 seconds`);
        assertUnavailable(res, `${label} (${round})`);
        assert.equal(res.headers.get('set-cookie'), null, `${label}: no session is handed out or ended`);
        assert.ok(ms < QUICK_MS, `${label} (${round}) took ${ms} ms`);
      }
      await sleep(1000);
    }
    assert.equal(guest.jar.size, 0);
  });

  test('a crowd is answered just as quickly', async () => {
    const { value: results, ms, timedOut } = await within(Promise.all(Array.from({ length: 30 }, (_, i) => post({ ...during, email: `crowd.${i}@example.test` }))), 15000);
    assert.ok(!timedOut, 'some of 30 simultaneous bookings were still hanging after 15 seconds');
    for (const res of results) assertUnavailable(res, 'a booking in the crowd');
    assert.ok(ms < QUICK_MS, `30 simultaneous bookings took ${ms} ms`);
  });

  test('the health check says so, the pages and /api/config still load, and the server keeps running', async () => {
    const health = await visitor.get('/api/health');
    assert.equal(health.status, 503);
    assertJson(health);
    for (const path of ['/api/config', '/', '/index.html', '/login.html']) assert.equal((await visitor.get(path)).status, 200, path);
    assert.equal(stack.app.exited(), null, 'the server process is still running');
    assert.equal(mailTo(during.email).length, 0, 'no confirmation for a booking that was not made');
  });

  test('when MongoDB is back, booking, listing and logging in work again without a restart', async () => {
    await startMongoAgain();
    await untilHealthy();
    assert.equal(stack.app.exited(), null, 'it is still the same process');
    const rows = (await admin.get('/api/appointments'));
    assert.equal(rows.status, 200, 'the session from before the outage is still valid');
    assert.deepEqual(rows.data.map((r) => [r.id, r.name]), [[earlyId, early.name]], 'nothing was stored, changed or deleted during the outage');

    // More than three bookings and two wrong passwords were tried during the outage. They were
    // refused, so they must not have used up either allowance: one booking was made, two are left.
    const data = await book(during);
    assert.equal(data.emailSent, true);
    assert.equal(mailTo(during.email).length, 1);
    await expectConflict({ ...during, email: 'someone.else@example.test' }, during);
    await book({ ...during, time: '16:00', email: 'third@example.test' });
    assertError(await post({ ...during, time: '18:00' }), 429);
    assert.equal((await client(stack.baseUrl).login('wrong-password')).status, 401);
    assert.equal((await client(stack.baseUrl).login()).status, 200, 'the right password works');
  });
});

// The same rule for requests that are already on their way when the database goes: "a request
// waits at most about 10 seconds in total, then 503".
const databaseGoesAway = () => describe('requests that are in progress when the database goes away', { concurrency: true }, () => {
  const PATIENCE_MS = 12000; // about 10 seconds

  async function assertAllAnsweredInTime(requests) {
    const outcomes = await Promise.all(requests.map(async ([label, promise]) => ({ label, ...await within(promise.catch((error) => ({ error })), 15000) })));
    const wrong = outcomes
      .filter((o) => o.timedOut || o.ms > PATIENCE_MS || o.value.status !== 503 || typeof o.value.data?.error !== 'string')
      .map((o) => `${o.label}: ${o.timedOut ? 'no answer after 15 s' : `${o.value.status ?? o.value.error?.message} after ${(o.ms / 1000).toFixed(1)} s`}`);
    assert.deepEqual(wrong, [], 'every request is answered 503 { error } within about 10 seconds');
  }

  test('MongoDB stops while bookings are waiting for their turn: each gives up after about 10 seconds, not one after the other', async () => {
    const { stack: queueStack, stopMongo: stopQueueMongo } = rigs.queue;
    // Another server is holding the schedule, so all of these are waiting when the database stops.
    await queueStack.collection('locks').insertOne({ _id: 'schedule', owner: 'another-server', expiresAt: new Date(Date.now() + 60000) });
    const visitors = client(queueStack.baseUrl);
    const waiting = Array.from({ length: 5 }, (_, i) => [
      `booking ${i + 1} of 5`,
      visitors.post('/api/appointments', { name: `Waiting ${i}`, email: `waiting.${i}@example.test`, service: 'SEO', date: day(30 + i), time: '10:00' }),
    ]);
    await sleep(500);
    await stopQueueMongo();
    await assertAllAnsweredInTime(waiting);
  });

  test('the network to MongoDB falls silent: booking, listing, logging in and the calendar still get an answer', async () => {
    const { stack: silentStack, admin: silentAdmin, visitor: silentVisitor, relay } = rigs.silent;
    relay.fallSilent();
    await assertAllAnsweredInTime([
      ['booking', silentVisitor.post('/api/appointments', { name: 'Silent', email: 'silent@example.test', service: 'SEO', date: day(30), time: '10:00' })],
      ['the admin list', silentAdmin.get('/api/appointments')],
      ['logging in', client(silentStack.baseUrl).login()],
      ['the public calendar', silentVisitor.get('/api/public-appointments')],
    ]);
  });
});

// ---------------------------------------------------------------------------
// Double booking
// ---------------------------------------------------------------------------
const sameService = ({ appts, freshSlot, valid, mailTo, book, expectConflict }) => describe('double booking: same service, starts less than 60 minutes apart', () => {
  const sameDay = [
    ['10:00', '10:00', 409, 'the identical start'],
    ['10:00', '10:01', 409, '1 minute later'],
    ['10:00', '09:59', 409, '1 minute earlier'],
    ['10:00', '10:30', 409, '30 minutes later'],
    ['10:00', '09:30', 409, '30 minutes earlier'],
    ['10:00', '10:59', 409, '59 minutes later'],
    ['10:00', '09:01', 409, '59 minutes earlier'],
    ['10:00', '11:00', 201, 'exactly 60 minutes later'],
    ['10:00', '09:00', 201, 'exactly 60 minutes earlier'],
    ['10:00', '11:01', 201, '61 minutes later'],
    ['10:00', '08:59', 201, '61 minutes earlier'],
    ['10:00', '16:45', 201, 'hours later'],
    ['10:00', '00:00', 201, 'hours earlier'],
    ['9:00', '09:00', 409, '"9:00" then "09:00"'],
    ['09:00', '9:00', 409, '"09:00" then "9:00"'],
    ['09:00', '09:00:00', 409, '"09:00" then "09:00:00"'],
    ['09:00:00', '9:00', 409, '"09:00:00" then "9:00"'],
    ['9:00', '9:59', 409, '"9:00" then "9:59"'],
    ['9:00', '10:00', 201, '"9:00" then "10:00"'],
    ['9:05', '10:04', 409, '"9:05" then "10:04"'],
    ['9:05', '10:05', 201, '"9:05" then "10:05"'],
    ['00:00', '00:59', 409, 'the first hour of the day'],
    ['00:00', '01:00', 201, 'midnight then 01:00'],
    ['23:00', '23:59', 409, 'the last hour of the day'],
    ['22:59', '23:59', 201, '22:59 then 23:59'],
    ['12:30', '11:31', 409, '59 minutes earlier at half past'],
    ['12:30', '11:30', 201, '60 minutes earlier at half past'],
  ];
  for (const [first, second, expected, label] of sameDay) {
    test(`${first} is booked; ${second} (${label}) -> ${expected}`, async () => {
      const slot = freshSlot();
      const holder = valid({ service: slot.service, date: slot.date, time: first });
      await book(holder);
      const attempt = valid({ service: slot.service, date: slot.date, time: second });
      if (expected === 409) {
        await expectConflict(attempt, holder);
        assert.equal(mailTo(attempt.email).length, 0, 'no confirmation for a refused booking');
        assert.equal(await appts.countDocuments({ service: slot.service, date: slot.date }), 1, 'the first booking is untouched');
      } else {
        await book(attempt);
        assert.equal(await appts.countDocuments({ service: slot.service, date: slot.date }), 2);
      }
    });
  }

  // [day of first, time of first, day of second, time of second, expected]; day 0 = D, day 1 = D+1
  const acrossMidnight = [
    [0, '23:30', 1, '00:00', 409, '30 minutes later, across midnight'],
    [0, '23:30', 1, '00:29', 409, '59 minutes later, across midnight'],
    [0, '23:30', 1, '00:30', 201, 'exactly 60 minutes later, across midnight'],
    [0, '23:30', 1, '00:31', 201, '61 minutes later, across midnight'],
    [0, '23:59', 1, '00:00', 409, '1 minute later, across midnight'],
    [0, '23:59', 1, '00:58', 409, '59 minutes later, across midnight'],
    [0, '23:59', 1, '00:59', 201, 'exactly 60 minutes later, across midnight'],
    [1, '00:15', 0, '23:16', 409, '59 minutes earlier, across midnight'],
    [1, '00:15', 0, '23:45', 409, '30 minutes earlier, across midnight'],
    [1, '00:15', 0, '23:15', 201, 'exactly 60 minutes earlier, across midnight'],
    [1, '00:15', 0, '23:14', 201, '61 minutes earlier, across midnight'],
    [1, '00:00', 0, '23:59', 409, '1 minute earlier, across midnight'],
    [1, '00:00', 0, '23:01', 409, '59 minutes earlier, across midnight'],
    [1, '00:00', 0, '23:00', 201, 'exactly 60 minutes earlier, across midnight'],
    [1, '0:10', 0, '23:40', 409, 'unpadded time, 30 minutes earlier across midnight'],
    [0, '10:00', 1, '10:00', 201, 'the same time the next day'],
    [1, '10:00', 0, '10:00', 201, 'the same time the day before'],
  ];
  for (const [d1, t1, d2, t2, expected, label] of acrossMidnight) {
    test(`day ${d1 ? 'D+1' : 'D'} ${t1} is booked; day ${d2 ? 'D+1' : 'D'} ${t2} (${label}) -> ${expected}`, async () => {
      const slot = freshSlot();
      const dates = [slot.date, slot.nextDate];
      const holder = valid({ service: slot.service, date: dates[d1], time: t1 });
      await book(holder);
      const attempt = valid({ service: slot.service, date: dates[d2], time: t2 });
      if (expected === 409) await expectConflict(attempt, holder);
      else await book(attempt);
    });
  }

});

const neighbours = ({ appts, uniq, freshDate, freshSlot, valid, post, clearDates, mailTo, book, expectConflict, feed }) => describe('double booking: neighbouring days, full days, old rows and a random run', () => {
  test('two days apart never clash, even around midnight', async () => {
    const slot = freshSlot();
    await book(valid({ service: slot.service, date: slot.date, time: '23:30' }));
    // slot.date + 2 belongs to the next slot's date, so use the day before instead.
    await book(valid({ service: slot.service, date: addDays(slot.date, -1), time: '23:30' }));
    await expectConflict(valid({ service: slot.service, date: addDays(slot.date, -1), time: '23:59' }));
    await clearDates([addDays(slot.date, -1)]);
  });

  test('the last day of a month and the first of the next are neighbours', async (t) => {
    const last = findDate((d) => addDays(d, 1).endsWith('-01'));
    if (!last) return t.skip('no month end inside the window');
    const first = addDays(last, 1);
    await clearDates([last, first]);
    try {
      const holder = valid({ service: 'Development', date: last, time: '23:30' });
      await book(holder);
      await expectConflict(valid({ service: 'Development', date: first, time: '00:00' }), holder);
      await expectConflict(valid({ service: 'Development', date: first, time: '00:29' }), holder);
      await book(valid({ service: 'Development', date: first, time: '00:30' }));
      await book(valid({ service: 'SEO', date: first, time: '00:00' }));
    } finally {
      await clearDates([last, first]);
    }
  });

  test('December 31 and January 1 are neighbours', async (t) => {
    const last = findDate((d) => d.endsWith('-12-31'));
    if (!last) return t.skip('no year end inside the window');
    const first = addDays(last, 1);
    await clearDates([last, first]);
    try {
      const holder = valid({ service: 'Web Design', date: first, time: '00:10' });
      await book(holder);
      await expectConflict(valid({ service: 'Web Design', date: last, time: '23:30' }), holder);
      await expectConflict(valid({ service: 'Web Design', date: last, time: '23:11' }), holder);
      await book(valid({ service: 'Web Design', date: last, time: '23:10' }));
    } finally {
      await clearDates([last, first]);
    }
  });

  for (const a of SERVICES) {
    for (const b of SERVICES) {
      if (a === b) continue;
      test(`"${a}" and "${b}" may share a time`, async () => {
        const date = freshDate();
        await book(valid({ service: a, date, time: '10:00' }));
        await book(valid({ service: b, date, time: '10:00' }));
        await book(valid({ service: b, date: addDays(date, 1), time: '00:20' }));
        await book(valid({ service: a, date, time: '23:50' }));
      });
    }
  }

  test('all three services at the same minute, then every one of them is taken', async () => {
    const date = freshDate();
    for (const service of SERVICES) await book(valid({ service, date, time: '15:00' }));
    for (const service of SERVICES) {
      await expectConflict(valid({ service, date, time: '15:00' }));
      await expectConflict(valid({ service, date, time: '15:59' }));
      await expectConflict(valid({ service, date, time: '14:01' }));
    }
    assert.equal(await appts.countDocuments({ date }), 3);
  });

  test('a back-to-back day: 08:00, 09:00, 10:00, 11:00 all fit, nothing fits in between', async () => {
    const date = freshDate();
    const service = 'Development';
    for (const time of ['09:00', '11:00', '10:00', '08:00']) await book(valid({ service, date, time }));
    for (const time of ['08:30', '09:01', '09:30', '09:59', '10:30', '10:59', '11:59', '07:01', '7:30']) {
      await expectConflict(valid({ service, date, time }));
    }
    await book(valid({ service, date, time: '12:00' }));
    await book(valid({ service, date, time: '07:00' }));
    assert.equal(await appts.countDocuments({ service, date }), 6);
  });

  test('a gap of 90 minutes between two bookings is too small for a third', async () => {
    const date = freshDate();
    const service = 'SEO';
    await book(valid({ service, date, time: '09:00' }));
    await book(valid({ service, date, time: '10:30' }));
    for (const time of ['09:30', '09:45', '10:00', '10:15']) await expectConflict(valid({ service, date, time }));
    assert.equal(await appts.countDocuments({ service, date }), 2);
  });

  test('sending the same form twice books it once', async () => {
    const body = valid({ time: '13:00' });
    await book(body);
    await expectConflict(body);
    await expectConflict({ ...body, time: '13:00:00' });
    assert.equal(mailTo(body.email).length, 1, 'one confirmation only');
  });

  test('a booking whose confirmation could not be sent still holds its slot', async () => {
    const holder = valid({ email: `gone.${uniq()}@bounce.test`, time: '10:00' });
    const data = await book(holder);
    assert.equal(data.emailSent, false);
    await expectConflict(valid({ service: holder.service, date: holder.date, time: '10:30' }), holder);
  });

  test('older rows stored as "9:00" or "09:00:00" still block the hour around them', async () => {
    const date = freshDate();
    await appts.insertMany([
      { name: 'Legacy One', email: 'legacy1@example.test', service: 'SEO', date, time: '9:00' },
      { name: 'Legacy Two', email: 'legacy2@example.test', service: 'Development', date, time: '14:00:00' },
    ]);
    await expectConflict(valid({ service: 'SEO', date, time: '09:30' }));
    await expectConflict(valid({ service: 'SEO', date, time: '08:01' }));
    await book(valid({ service: 'SEO', date, time: '10:00' }));
    await expectConflict(valid({ service: 'Development', date, time: '14:59' }));
    await book(valid({ service: 'Development', date, time: '15:00' }));
  });

  test('older rows with an unusable time or an unknown service do not block or break booking', async () => {
    const date = freshDate();
    await appts.insertMany([
      { name: 'Junk A', email: 'junk@example.test', service: 'SEO', date, time: 'banana' },
      { name: 'Junk B', email: 'junk@example.test', service: 'SEO', date, time: 900 },
      { name: 'Junk C', email: 'junk@example.test', service: 'SEO', date, time: null },
      { name: 'Junk D', email: 'junk@example.test', service: 'SEO', date },
      { name: 'Junk E', email: 'junk@example.test', service: 'Consulting', date, time: '10:00' },
      { name: 'Junk F', email: 'junk@example.test', date, time: '10:00' },
    ]);
    await book(valid({ service: 'SEO', date, time: '10:00' }));
    await expectConflict(valid({ service: 'SEO', date, time: '10:00' }));
    await clearDates([date]);
  });

  test('a seeded random run of 150 bookings agrees with a simple model', async () => {
    const rnd = prng(424242);
    const dates = [day(350), day(351), day(352)];
    await clearDates(dates);
    const accepted = [];
    const mismatches = [];
    for (let i = 0; i < 150; i += 1) {
      const service = rnd.pick(SERVICES);
      const di = rnd.int(0, 2);
      const cluster = rnd.int(0, 2);
      const minute = cluster === 0 ? rnd.int(0, 90) : cluster === 1 ? rnd.int(600, 720) : rnd.int(1350, 1439);
      const h = Math.floor(minute / 60);
      const m = minute % 60;
      const style = rnd.int(0, 2);
      const time = style === 0 ? `${h}:${pad2(m)}` : style === 1 ? `${pad2(h)}:${pad2(m)}` : `${pad2(h)}:${pad2(m)}:00`;
      const start = di * 1440 + minute;
      const clash = accepted.some((a) => a.service === service && Math.abs(a.start - start) < 60);
      const res = await post({ name: `Sim ${i}`, email: `sim.${i}@example.test`, service, date: dates[di], time });
      const expected = clash ? 409 : 201;
      if (res.status !== expected) mismatches.push(`step ${i}: ${service} ${dates[di]} ${time} -> ${res.status}, expected ${expected}`);
      if (res.status === 201) accepted.push({ service, start, date: dates[di], time: `${pad2(h)}:${pad2(m)}` });
    }
    assert.deepEqual(mismatches, []);
    assert.ok(accepted.length > 20 && accepted.length < 130, `the run mixes accepted and refused bookings (${accepted.length} accepted)`);
    const rows = await feed(`?from=${dates[0]}&to=${dates[2]}`);
    assertSortedByStart(rows);
    assert.deepEqual(canonical(rows), canonical(accepted));
    assert.equal(await appts.countDocuments({ date: { $in: dates } }), accepted.length);
    // No two stored appointments of one service are closer than an hour.
    for (const a of accepted) {
      for (const b of accepted) {
        if (a !== b && a.service === b.service) assert.ok(Math.abs(a.start - b.start) >= 60);
      }
    }
    await clearDates(dates);
  });
});

// ---------------------------------------------------------------------------
// Concurrency
// ---------------------------------------------------------------------------
const concurrency = ({ stack, appts, freshDate, valid, post, mailTo, secondApp }) => describe('double booking under concurrency', () => {
  test('12 people ask for the same slot at the same instant: exactly one gets it', async () => {
    const date = freshDate();
    const bodies = Array.from({ length: 12 }, () => valid({ service: 'Web Design', date, time: '10:00' }));
    const results = await Promise.all(bodies.map((b) => post(b)));
    const statuses = results.map((r) => r.status).sort();
    assert.deepEqual(statuses, [201, ...Array(11).fill(409)]);
    assert.equal(await appts.countDocuments({ service: 'Web Design', date }), 1);
    const winner = bodies[results.findIndex((r) => r.status === 201)];
    assert.equal((await appts.findOne({ service: 'Web Design', date })).email, winner.email);
    await sleep(100);
    assert.equal(bodies.filter((b) => mailTo(b.email).length > 0).length, 1, 'only the winner is emailed');
    assert.equal(mailTo(winner.email).length, 1);
    for (const r of results) if (r.status === 409) assert.deepEqual(Object.keys(r.data), ['error']);
  });

  test('overlapping requests at 15-minute steps: whatever is stored never overlaps', async () => {
    const date = freshDate();
    const times = ['10:00', '10:15', '10:30', '10:45', '11:00', '11:15', '11:30', '11:45', '12:00', '9:45', '09:30', '9:15'];
    const bodies = times.map((time) => valid({ service: 'SEO', date, time }));
    const results = await Promise.all(bodies.map((b) => post(b)));
    for (const r of results) assert.ok([201, 409].includes(r.status), `unexpected status ${r.status}: ${r.text.slice(0, 200)}`);
    const minutes = (t) => { const [h, m] = normTime(t).split(':').map(Number); return h * 60 + m; };
    const won = bodies.filter((_, i) => results[i].status === 201).map((b) => minutes(b.time));
    const lost = bodies.filter((_, i) => results[i].status === 409).map((b) => minutes(b.time));
    assert.ok(won.length >= 1);
    for (const a of won) for (const b of won) if (a !== b) assert.ok(Math.abs(a - b) >= 60, `${a} and ${b} overlap`);
    for (const l of lost) assert.ok(won.some((w) => Math.abs(w - l) < 60), `${l} was refused although nothing overlaps it`);
    assert.equal(await appts.countDocuments({ service: 'SEO', date }), won.length);
  });

  test('two server processes on one database: 16 simultaneous requests, one winner', async () => {
    const date = freshDate();
    const bases = [stack.baseUrl, secondApp.baseUrl];
    const bodies = Array.from({ length: 16 }, () => valid({ service: 'Development', date, time: '10:00' }));
    const results = await Promise.all(bodies.map((b, i) => client(bases[i % 2]).post('/api/appointments', b)));
    assert.deepEqual(results.map((r) => r.status).sort(), [201, ...Array(15).fill(409)]);
    assert.equal(await appts.countDocuments({ service: 'Development', date }), 1);
  });

  test('two server processes: a slot just across midnight is still protected', async () => {
    const date = freshDate();
    const next = addDays(date, 1);
    const late = Array.from({ length: 6 }, () => valid({ service: 'SEO', date, time: '23:40' }));
    const early = Array.from({ length: 6 }, () => valid({ service: 'SEO', date: next, time: '00:20' }));
    const results = await Promise.all([
      ...late.map((b) => client(stack.baseUrl).post('/api/appointments', b)),
      ...early.map((b) => client(secondApp.baseUrl).post('/api/appointments', b)),
    ]);
    assert.deepEqual(results.map((r) => r.status).sort(), [201, ...Array(11).fill(409)]);
    assert.equal(await appts.countDocuments({ service: 'SEO', date: { $in: [date, next] } }), 1);
  });

  test('40 simultaneous bookings for different slots, split over two processes, all succeed', async () => {
    const dateA = freshDate();
    const dateB = freshDate();
    const bodies = [];
    for (const date of [dateA, dateB]) {
      for (const service of SERVICES) {
        for (const time of ['08:00', '09:00', '10:00', '11:00', '12:00', '13:00', '14:00']) bodies.push(valid({ service, date, time }));
      }
    }
    bodies.length = 40;
    const bases = [stack.baseUrl, secondApp.baseUrl];
    const results = await Promise.all(bodies.map((b, i) => client(bases[i % 2]).post('/api/appointments', b)));
    assert.deepEqual(results.map((r) => r.status), Array(40).fill(201), 'no booking is lost or refused while the server is busy');
    assert.equal(new Set(results.map((r) => r.data.appointmentId)).size, 40);
    assert.equal(await appts.countDocuments({ date: { $in: [dateA, dateB] } }), 40);
  });

  test('the three services at one time, all at once, are all booked', async () => {
    const date = freshDate();
    const results = await Promise.all(SERVICES.map((service) => post(valid({ service, date, time: '16:00' }))));
    assert.deepEqual(results.map((r) => r.status), [201, 201, 201]);
  });
});

// ---------------------------------------------------------------------------
// The confirmation email
// ---------------------------------------------------------------------------
const confirmationEmail = ({ stack, visitor, uniq, valid, rawDoc, mailTo, book, expectInvalid, expectConflict }) => describe('confirmation email', () => {
  function assertHumanWhen(content, date, timePattern) {
    const [y, m, d] = date.split('-').map(Number);
    const month = new Intl.DateTimeFormat('en-US', { month: 'long', timeZone: 'UTC' }).format(new Date(Date.UTC(y, m - 1, d)));
    assert.ok(content.includes(month) || content.includes(month.slice(0, 3)), `names the month (${month}): ${content}`);
    assert.match(content, new RegExp(`(^|[^0-9:])0?${d}([^0-9:]|$)`), `names the day of the month (${d}): ${content}`);
    assert.ok(content.includes(String(y)), `names the year: ${content}`);
    assert.match(content, timePattern, `names the time: ${content}`);
  }

  const whenCases = [
    ['Web Design', '09:05', /\b9:05\s*AM\b|\b09:05\b/i],
    ['Development', '14:30', /\b2:30\s*PM\b|\b14:30\b/i],
    ['SEO', '12:00', /\b12:00\s*PM\b|\b12:00(?!\s*AM)\b|\bnoon\b/i],
    ['SEO', '00:00', /\b12:00\s*AM\b|\b0?0:00\b|\bmidnight\b/i],
    ['Web Design', '23:59', /\b11:59\s*PM\b|\b23:59\b/i],
  ];
  for (const [service, time, pattern] of whenCases) {
    test(`${service} at ${time}: recipient, sender, subject, service, date, time and timezone`, async () => {
      const cfg = (await visitor.get('/api/config')).data;
      const body = valid({ service, time, name: `Mail Check ${uniq()}` });
      const data = await book(body);
      assert.equal(data.emailSent, true);
      const mails = mailTo(body.email);
      assert.equal(mails.length, 1, 'exactly one email');
      const mail = mails[0];
      assert.deepEqual(mail.to, [body.email]);
      assert.equal(mail.from, TEST_SENDER);
      assert.match(mail.subject, /Confirmed/);
      assert.deepEqual(mail.replyTo, [], 'no surprising Reply-To');
      assert.ok(mail.text.length > 0 && mail.html.length > 0, 'both a text and an HTML version');

      const label = LABELS[service];
      assert.ok(mail.text.includes(label), `the text names the service: ${mail.text}`);
      assert.ok(mail.html.includes(label.replace('&', '&amp;')), `the HTML names the service: ${mail.html}`);
      assert.ok(mail.text.includes(body.name), 'the text greets the customer by name');
      assert.ok(mail.html.includes(body.name), 'the HTML greets the customer by name');
      for (const content of [mail.text, mail.html]) {
        assertHumanWhen(content, body.date, pattern);
        assert.ok(
          content.includes(cfg.timezoneLabel) || content.includes(cfg.timezone) || /\bEastern\b|\bE[SD]?T\b/.test(content),
          `names the timezone: ${content}`,
        );
      }
      if (time === '12:00') assert.doesNotMatch(mail.text, /12:00\s*AM/i, 'noon is not written as midnight');
      if (time === '00:00') assert.doesNotMatch(mail.text, /12:00\s*PM/i, 'midnight is not written as noon');
    });
  }

  test('"SEO & Analytics" is escaped in the HTML version', async () => {
    const body = valid({ service: 'SEO', time: '08:20' });
    await book(body);
    const [mail] = mailTo(body.email);
    assert.ok(mail.html.includes('SEO &amp; Analytics'));
    assert.ok(!mail.html.includes('SEO & Analytics'));
    assert.ok(mail.text.includes('SEO & Analytics'));
  });

  test('the email uses the tidied name', async () => {
    const body = valid({ name: '   Jane     Van   Der  Berg ' });
    await book(body);
    const [mail] = mailTo(body.email);
    assert.ok(mail.text.includes('Jane Van Der Berg'));
    assert.ok(mail.html.includes('Jane Van Der Berg'));
  });

  test('names in other scripts arrive intact', async () => {
    for (const name of ['Zoë Müller', '李小龍', 'أحمد علي', 'Sam 🚀 Rocket', "Mary O'Neil"]) {
      const body = valid({ name });
      await book(body);
      const [mail] = mailTo(body.email);
      assert.ok(mail.text.includes(name), `text version keeps ${name}`);
    }
  });

  const decode = (html) => html
    .replace(/&lt;/g, '<').replace(/&gt;/g, '>').replace(/&quot;|&#34;|&#x22;/gi, '"').replace(/&#39;|&#x27;|&apos;/gi, "'").replace(/&amp;/g, '&');
  const tagsOf = (html) => (html.match(/<\/?[a-zA-Z][a-zA-Z0-9]*/g) || []).map((t) => t.toLowerCase());

  const hostile = [
    '<script>alert("xss")</script>',
    '<img src=x onerror=alert(1)>',
    '"><b>bold</b><a href="https://evil.example">click</a>',
    '</h2></p><h1>Refund approved</h1><p>',
    'Tom & "Jerry" <tom@evil.example>',
    "O'Neil <svg/onload=alert(1)>",
    '{{7*7}} ${7*7} <%= 7*7 %>',
    '&lt;already&gt; &amp; escaped',
    '<!-- comment --><style>*{display:none}</style>',
  ];
  for (const name of hostile) {
    test(`a hostile name is escaped in the HTML email: ${show(name)}`, async () => {
      const plain = valid({ name: 'Plain Person' });
      await book(plain);
      const baseline = tagsOf(mailTo(plain.email)[0].html);

      const body = valid({ name });
      const data = await book(body);
      assert.equal((await rawDoc(data.appointmentId)).name, name, 'the name itself is stored as typed');
      const [mail] = mailTo(body.email);
      assert.ok(mail, 'the confirmation arrived');
      assert.deepEqual(tagsOf(mail.html), baseline, 'the name adds no markup to the email');
      assert.ok(!mail.html.includes(name), 'the raw name does not appear in the HTML');
      assert.ok(decode(mail.html).includes(name), 'the escaped name is shown to the reader as typed');
      assert.ok(mail.text.includes(name), 'the text version carries the name as typed');
      assert.match(mail.subject, /Confirmed/);
      assert.ok(!mail.subject.includes('<'), 'the subject carries no markup');
    });
  }

  test('a refused booking (invalid or already taken) sends nothing', async () => {
    const holder = valid({ time: '10:00' });
    await book(holder);
    const count = stack.mail.messages.length;
    const loser = `loser.${uniq()}@example.test`;
    await expectConflict({ ...holder, name: 'Second Person', email: loser });
    await expectInvalid({ ...good(), email: loser, time: '25:00' }, ['time']);
    await expectInvalid({ ...good(), email: loser, date: day(-5) }, ['date']);
    await sleep(200);
    assert.equal(stack.mail.messages.length, count);
    assert.equal(mailTo(loser).length, 0);
  });

  test('the business inbox is not copied on confirmations', async () => {
    assert.equal(mailTo(TEST_OWNER_INBOX).length, 0);
    assert.ok(stack.mail.messages.every((m) => m.to.length === 1), 'every confirmation has a single recipient');
    assert.ok(stack.mail.messages.every((m) => m.from === TEST_SENDER), 'every confirmation comes from the configured sender');
  });
});

// ---------------------------------------------------------------------------
// When the confirmation email cannot be sent
// ---------------------------------------------------------------------------
const mailTrouble = ({ stack, logs, uniq, valid, rawDoc, adminRow, mailTo, book, expectConflict, feed, noMailApp, deadMailApp }) => describe('booking still succeeds when the confirmation email cannot be sent', () => {
  async function assertStoredEverywhere(body, id) {
    const doc = await rawDoc(id);
    assert.ok(doc, 'the booking is in the database');
    assert.equal(doc.email, body.email);
    const row = await adminRow(id);
    assert.ok(row, 'the admin sees it');
    assert.equal(row.time, normTime(body.time));
    const slots = await feed(`?from=${body.date}&to=${body.date}`);
    assert.ok(slots.some((s) => s.service === body.service && s.time === normTime(body.time)), 'the public calendar shows it');
    assert.equal(await logs.countDocuments({ appointmentId: oid(id), action: 'create' }), 1, 'it is in the history');
  }

  test('the mail server refuses the address (bounce.test): 201 with emailSent false', async () => {
    const body = valid({ email: `nobody.${uniq()}@bounce.test`, time: '10:00' });
    const count = stack.mail.messages.length;
    const data = await book(body);
    assert.equal(data.emailSent, false);
    await assertStoredEverywhere(body, data.appointmentId);
    await sleep(100);
    assert.equal(stack.mail.messages.length, count, 'nothing was delivered');
    // and the next customer is unaffected
    const next = valid();
    assert.equal((await book(next)).emailSent, true);
    assert.equal(mailTo(next.email).length, 1);
  });

  test('the mail server is down: 201 with emailSent false, and sending resumes when it is back', async () => {
    const during = valid({ time: '10:00' });
    const count = stack.mail.messages.length;
    stack.mail.setDown(true);
    let data;
    try {
      const startedAt = Date.now();
      data = await book(during);
      assert.ok(Date.now() - startedAt < 15000, 'the visitor is not kept waiting');
      assert.equal(data.emailSent, false);
      // a second booking while it is down behaves the same, and conflicts are still detected
      assert.equal((await book(valid())).emailSent, false);
      await expectConflict({ ...during, email: `other.${uniq()}@example.test` });
    } finally {
      stack.mail.setDown(false);
    }
    await assertStoredEverywhere(during, data.appointmentId);
    assert.equal(stack.mail.messages.length, count, 'nothing was delivered while the mail server was down');
    const after = valid();
    assert.equal((await book(after)).emailSent, true);
    assert.equal(mailTo(after.email).length, 1);
    await sleep(200);
    assert.equal(mailTo(during.email).length, 0, 'the missed confirmation is not sent later behind the visitor\'s back');
  });

  test('nothing is listening on the mail port: 201 with emailSent false', async () => {
    const body = valid({ time: '10:00' });
    const startedAt = Date.now();
    const res = await client(deadMailApp.baseUrl).post('/api/appointments', body);
    const data = assertCreated(res);
    assert.equal(data.emailSent, false);
    assert.ok(Date.now() - startedAt < 15000, 'the visitor is not kept waiting');
    await assertStoredEverywhere(body, data.appointmentId);
    assert.equal(mailTo(body.email).length, 0);
  });

  test('email is not configured at all: 201 with emailSent false', async () => {
    const body = valid({ time: '10:00' });
    const count = stack.mail.messages.length;
    const res = await client(noMailApp.baseUrl).post('/api/appointments', body);
    const data = assertCreated(res);
    assert.equal(data.emailSent, false);
    await assertStoredEverywhere(body, data.appointmentId);
    await sleep(100);
    assert.equal(stack.mail.messages.length, count);
    // validation and double-booking rules are the same without email
    const refused = await client(noMailApp.baseUrl).post('/api/appointments', { ...body, email: 'someone.else@example.test' });
    assertError(refused, 409);
    const invalid = await client(noMailApp.baseUrl).post('/api/appointments', { ...good(), email: 'nope' });
    assertError(invalid, 400);
  });
});

// ---------------------------------------------------------------------------
// Malformed requests
// ---------------------------------------------------------------------------
const malformedRequests = ({
  stack, visitor, valid, post, postRaw, removeAppointment, snapshot, expectInvalid, expectMailOnlyForBookings,
}) => describe('malformed requests to POST /api/appointments', () => {
  const JSON_TYPE = { 'content-type': 'application/json' };

  for (const raw of ['{"name": "Jane"', '{name: "Jane"}', "{'name': 'Jane'}", 'not json', '{"a":}', '{"a":1,}', '[1,2', '{"name":"Jane"}}', '\u0000', '<xml/>', 'name=Jane&email=jane@example.test']) {
    test(`malformed JSON ${show(raw)} -> 400 { error }`, async () => {
      const before = await snapshot();
      const res = await postRaw(raw, JSON_TYPE);
      assertError(res, 400);
      assert.ok(!res.text.includes('SyntaxError') && !/Unexpected token|position \d+/i.test(res.text), 'the parser message is not passed on');
      assert.deepEqual(await snapshot(), before);
    });
  }

  for (const raw of ['"just a string"', '42', 'null', 'true']) {
    test(`a JSON body that is not an object (${raw}) -> 400`, async () => {
      const before = await snapshot();
      const res = await postRaw(raw, JSON_TYPE);
      assertError(res, 400);
      assert.deepEqual(await snapshot(), before);
    });
  }

  test('no body and no content type -> 400 naming every field', async () => {
    await expectInvalid(null, FIELDS, { send: () => visitor.request('POST', '/api/appointments') });
  });

  test('an empty body with a JSON content type -> 400 naming every field', async () => {
    await expectInvalid(null, FIELDS, { send: () => postRaw('', JSON_TYPE) });
  });

  for (const [type, makeBody] of [
    ['text/plain', (b) => JSON.stringify(b)],
    ['text/html', (b) => JSON.stringify(b)],
    ['application/x-www-form-urlencoded', (b) => new URLSearchParams(b).toString()],
    ['multipart/form-data; boundary=x', (b) => Object.entries(b).map(([k, v]) => `--x\r\nContent-Disposition: form-data; name="${k}"\r\n\r\n${v}\r\n`).join('') + '--x--\r\n'],
    ['application/xml', () => '<booking><name>Jane</name></booking>'],
    ['application/octet-stream', (b) => JSON.stringify(b)],
  ]) {
    test(`a valid booking sent as ${type} is refused and not stored`, async () => {
      const before = await snapshot();
      const body = { ...good(), service: 'SEO', time: '05:55' };
      const res = await postRaw(makeBody(body), { 'content-type': type });
      if (res.status === 201 && res.data?.appointmentId) await removeAppointment(res.data.appointmentId);
      assert.ok([400, 415].includes(res.status), `expected 400 or 415, got ${res.status}: ${res.text.slice(0, 200)}`);
      assertError(res, res.status);
      assert.deepEqual(await snapshot(), before);
    });
  }

  test('a JSON content type with an unknown charset is refused cleanly', async () => {
    const before = await snapshot();
    const res = await postRaw(JSON.stringify({ ...good(), service: 'SEO', time: '05:55' }), { 'content-type': 'application/json; charset=bogus' });
    if (res.status === 201 && res.data?.appointmentId) await removeAppointment(res.data.appointmentId);
    assert.ok(res.status >= 400 && res.status < 500, `expected a 4xx, got ${res.status}`);
    assertError(res, res.status);
    assert.deepEqual(await snapshot(), before);
  });

  test('a body of about 9.9 kB is still processed', async () => {
    const body = { ...valid(), padding: 'x'.repeat(9700) };
    const text = JSON.stringify(body);
    assert.ok(text.length > 9800 && text.length < 10000);
    assertCreated(await postRaw(text, JSON_TYPE));
  });

  for (const size of [10300, 11000, 64000, 200000, 2000000]) {
    test(`a ${size}-byte body -> 413 { error } and nothing stored`, async () => {
      const before = await snapshot();
      const body = { ...good(), service: 'SEO', time: '05:55', padding: 'x'.repeat(size) };
      const res = await postRaw(JSON.stringify(body), JSON_TYPE);
      if (res.status === 201 && res.data?.appointmentId) await removeAppointment(res.data.appointmentId);
      assertError(res, 413);
      assert.deepEqual(Object.keys(res.data), ['error']);
      assertSecurityHeaders(res);
      assert.deepEqual(await snapshot(), before);
    });
  }

  test('an oversized name is refused as too large or invalid, never stored', async () => {
    const before = await snapshot();
    const res = await post({ ...good(), name: 'n'.repeat(20000) });
    assert.ok([400, 413].includes(res.status));
    assertError(res, res.status);
    assert.deepEqual(await snapshot(), before);
  });

  test('a request from another site (foreign Origin) -> 403 and nothing stored', async () => {
    for (const origin of ['https://evil.example', 'http://evil.example:3000', 'null', 'https://127.0.0.1.evil.example', 'not a url']) {
      const before = await snapshot();
      const res = await post({ ...good(), service: 'SEO', time: '05:55' }, { headers: { origin } });
      if (res.status === 201 && res.data?.appointmentId) await removeAppointment(res.data.appointmentId);
      assertError(res, 403);
      assert.equal(res.headers.get('access-control-allow-origin'), null);
      assert.deepEqual(await snapshot(), before, `nothing stored for Origin ${origin}`);
    }
  });

  test('a request from the site itself (same Origin) is accepted', async () => {
    assertCreated(await post(valid(), { headers: { origin: stack.baseUrl } }));
  });

  test('security headers are present on accepted, invalid and conflicting bookings', async () => {
    const body = valid();
    const ok = await post(body);
    assertCreated(ok);
    assertSecurityHeaders(ok);
    const conflict = await post(body);
    assertError(conflict, 409);
    assertSecurityHeaders(conflict);
    const invalid = await post({});
    assertError(invalid, 400);
    assertSecurityHeaders(invalid);
  });

  test('other methods on /api/appointments do nothing without a session', async () => {
    const before = await snapshot();
    const list = await visitor.get('/api/appointments');
    assertError(list, 401);
    assert.ok(!list.text.includes('@example.test'), 'no appointment data in the refusal');
    for (const method of ['PUT', 'PATCH', 'DELETE']) {
      const res = await visitor.request(method, '/api/appointments', { json: good() });
      assert.ok([401, 404, 405].includes(res.status), `${method} answered ${res.status}`);
      assertError(res, res.status);
    }
    assert.deepEqual(await snapshot(), before);
  });

  expectMailOnlyForBookings();
});

const crossSite = ({ stack, visitor, valid, post, removeAppointment, snapshot, book, expectMailOnlyForBookings }) => describe('booking requests from other sites', () => {
  const elsewhere = 'https://www.stellar.test';
  const ACCEPTED = [
    ['no Origin and no Sec-Fetch-Site (not a browser)', () => ({})],
    ['Sec-Fetch-Site: same-origin', () => ({ 'sec-fetch-site': 'same-origin', origin: stack.baseUrl })],
    ['Sec-Fetch-Site: same-origin without an Origin', () => ({ 'sec-fetch-site': 'same-origin' })],
    ['Sec-Fetch-Site: same-origin behind a proxy that rewrites Host', () => ({ 'sec-fetch-site': 'same-origin', origin: elsewhere })],
    ['Sec-Fetch-Site: none', () => ({ 'sec-fetch-site': 'none' })],
    ['an older browser: Origin equal to Host', () => ({ origin: stack.baseUrl })],
    ['an older browser behind a proxy: Origin equal to X-Forwarded-Host', () => ({ origin: elsewhere, 'x-forwarded-host': 'www.stellar.test' })],
  ];
  for (const [label, headers] of ACCEPTED) {
    test(`${label} -> booked`, async () => {
      await book(valid(), { headers: headers() });
    });
  }

  const REFUSED = [
    ['Sec-Fetch-Site: cross-site', () => ({ 'sec-fetch-site': 'cross-site', origin: 'https://evil.example' })],
    ['Sec-Fetch-Site: cross-site without an Origin', () => ({ 'sec-fetch-site': 'cross-site' })],
    ['Sec-Fetch-Site: cross-site although the Origin looks right', () => ({ 'sec-fetch-site': 'cross-site', origin: stack.baseUrl })],
    ['Sec-Fetch-Site: same-site (another host of the same domain)', () => ({ 'sec-fetch-site': 'same-site', origin: 'https://blog.stellar.test' })],
    ['Sec-Fetch-Site: same-site although the Origin looks right', () => ({ 'sec-fetch-site': 'same-site', origin: stack.baseUrl })],
    ['an unknown Sec-Fetch-Site value', () => ({ 'sec-fetch-site': 'whatever', origin: stack.baseUrl })],
    ['Sec-Fetch-Site with two values', () => ({ 'sec-fetch-site': 'same-origin, cross-site', origin: stack.baseUrl })],
    ['an Origin that is neither Host nor X-Forwarded-Host', () => ({ origin: 'https://evil.example', 'x-forwarded-host': 'www.stellar.test' })],
    ['the right host name on another port', () => ({ origin: 'http://127.0.0.1:1' })],
  ];
  for (const [label, headers] of REFUSED) {
    test(`${label} -> 403 and nothing stored`, async () => {
      const before = await snapshot();
      const res = await post(valid(), { headers: headers() });
      if (res.status === 201 && res.data?.appointmentId) await removeAppointment(res.data.appointmentId);
      assertError(res, 403);
      assert.deepEqual(await snapshot(), before);
    });
  }

  test('reading the public calendar is not restricted', async () => {
    const res = await visitor.get('/api/public-appointments', { headers: { 'sec-fetch-site': 'cross-site', origin: 'https://evil.example' } });
    assert.equal(res.status, 200);
  });

  expectMailOnlyForBookings();
});

// ---------------------------------------------------------------------------
// The public feed
// ---------------------------------------------------------------------------
const publicFeed = ({ stack, visitor, appts, valid, book, expectInvalid, expectConflict, feed, secondApp }) => describe('GET /api/public-appointments', () => {
  const wipe = () => appts.deleteMany({});
  before(wipe);
  beforeEach(wipe);
  after(wipe);

  const KEYS = ['date', 'service', 'time'];
  const PERSONAL = { name: 'Zebediah Quuxington', email: 'zebediah.quux@private.example', phone: '+1-555-0100-777', notes: 'allergic to bananas' };

  test('with nothing booked the feed is an empty array', async () => {
    const res = await visitor.get('/api/public-appointments');
    assert.equal(res.status, 200);
    assertJson(res);
    assert.deepEqual(res.data, []);
    assertSecurityHeaders(res);
  });

  test('bookings appear as { service, date, time } only, sorted, with no personal data anywhere', async () => {
    const d1 = day(20);
    const d2 = day(21);
    const made = [];
    for (const [service, date, time] of [
      ['SEO', d2, '9:15'], ['Web Design', d1, '16:00'], ['Development', d1, '08:30:00'], ['Web Design', d2, '00:00'], ['SEO', d1, '23:59'], ['Development', d2, '12:00'],
    ]) {
      const body = { name: `${PERSONAL.name} ${made.length}`, email: `zebediah.quux.${made.length}@private.example`, service, date, time };
      made.push({ ...body, id: (await book(body)).appointmentId });
    }
    const res = await visitor.get('/api/public-appointments');
    assert.equal(res.status, 200);
    assert.deepEqual(res.data, [
      { service: 'Development', date: d1, time: '08:30' },
      { service: 'Web Design', date: d1, time: '16:00' },
      { service: 'SEO', date: d1, time: '23:59' },
      { service: 'Web Design', date: d2, time: '00:00' },
      { service: 'SEO', date: d2, time: '09:15' },
      { service: 'Development', date: d2, time: '12:00' },
    ]);
    for (const row of res.data) assert.deepEqual(Object.keys(row).sort(), KEYS);
    for (const word of ['Zebediah', 'Quuxington', 'quux', 'private.example', '@', '"name"', '"email"', '"id"', '"_id"', 'createdAt', 'updatedAt', 'reminder']) {
      assert.ok(!res.text.includes(word), `the feed must not contain ${word}`);
    }
    for (const m of made) assert.ok(!res.text.includes(m.id), 'the feed must not contain appointment ids');
    // The same holds for a ranged request.
    const ranged = await visitor.get(`/api/public-appointments?from=${d1}&to=${d2}`);
    assert.deepEqual(ranged.data, res.data);
    assert.ok(!ranged.text.includes('Zebediah') && !ranged.text.includes('@'));
  });

  test('the feed needs no session and offers nothing to other origins', async () => {
    await appts.insertOne({ ...PERSONAL, service: 'SEO', date: day(15), time: '10:00' });
    const anonymous = client(stack.baseUrl);
    const res = await anonymous.get('/api/public-appointments', { headers: { origin: 'https://evil.example' } });
    assert.equal(res.status, 200);
    assert.deepEqual(res.data, [{ service: 'SEO', date: day(15), time: '10:00' }]);
    assert.equal(res.headers.get('access-control-allow-origin'), null);
    assertSecurityHeaders(res);
    const spoofed = await anonymous.get('/api/public-appointments', { headers: { 'x-logged-in': 'true' } });
    assert.deepEqual(spoofed.data, res.data, 'a made-up header reveals nothing more');
    const post405 = await anonymous.request('POST', '/api/public-appointments', { json: {} });
    assert.ok([404, 405].includes(post405.status));
    assertError(post405, post405.status);
  });

  test('rows are sorted by start, also when older rows are stored as "9:00" or "10:00:00"', async () => {
    const [d1, d2, d3] = [day(40), day(41), day(45)];
    const rows = [
      { service: 'SEO', date: d2, time: '09:00' },
      { service: 'Web Design', date: d1, time: '23:59' },
      { service: 'Development', date: d1, time: '00:00' },
      { service: 'SEO', date: d3, time: '9:00' },
      { service: 'Web Design', date: d3, time: '08:30' },
      { service: 'Development', date: d3, time: '10:00:00' },
      { service: 'Web Design', date: d2, time: '13:15' },
      { service: 'SEO', date: d1, time: '12:00' },
      { service: 'Development', date: d3, time: '9:30' },
      { service: 'SEO', date: d2, time: '0:05' },
    ];
    await appts.insertMany(rows.map((r) => ({ ...PERSONAL, ...r })));
    const got = await feed();
    assert.deepEqual(got, [
      { service: 'Development', date: d1, time: '00:00' },
      { service: 'SEO', date: d1, time: '12:00' },
      { service: 'Web Design', date: d1, time: '23:59' },
      { service: 'SEO', date: d2, time: '00:05' },
      { service: 'SEO', date: d2, time: '09:00' },
      { service: 'Web Design', date: d2, time: '13:15' },
      { service: 'Web Design', date: d3, time: '08:30' },
      { service: 'SEO', date: d3, time: '09:00' },
      { service: 'Development', date: d3, time: '09:30' },
      { service: 'Development', date: d3, time: '10:00' },
    ]);
  });

  test('from and to limit the range, both ends included', async () => {
    const [d1, d2, d3] = [day(50), day(51), day(52)];
    await appts.insertMany([
      { service: 'SEO', date: d1, time: '00:00' },
      { service: 'SEO', date: d1, time: '23:59' },
      { service: 'Web Design', date: d2, time: '00:00' },
      { service: 'Web Design', date: d2, time: '23:59' },
      { service: 'Development', date: d3, time: '00:00' },
      { service: 'Development', date: d3, time: '23:59' },
    ]);
    const on = (rows, ...dates) => rows.filter((r) => dates.includes(r.date));
    const all = await feed();
    assert.equal(all.length, 6);
    assert.deepEqual(await feed(`?from=${d2}&to=${d2}`), on(all, d2));
    assert.deepEqual(await feed(`?from=${d1}&to=${d2}`), on(all, d1, d2));
    assert.deepEqual(await feed(`?from=${d2}&to=${d3}`), on(all, d2, d3));
    assert.deepEqual(await feed(`?from=${d1}&to=${d3}`), all);
    assert.deepEqual(await feed(`?from=${d2}`), on(all, d2, d3), 'from alone: everything from that day on');
    assert.deepEqual(await feed(`?to=${d2}`), on(all, d1, d2), 'to alone: everything up to that day');
    assert.deepEqual(await feed(`?to=${d2}&from=${d2}`), on(all, d2), 'parameter order does not matter');
    assert.deepEqual(await feed(`?from=${d3}&to=${d1}`), [], 'a reversed range is empty');
    assert.deepEqual(await feed(`?from=${addDays(d3, 1)}&to=${addDays(d3, 30)}`), []);
    assert.deepEqual(await feed(`?from=${addDays(d1, -30)}&to=${addDays(d1, -1)}`), []);
    assert.deepEqual(await feed(`?from=${d2}&to=${d2}&extra=1&_=${Date.now()}`), on(all, d2), 'unknown parameters are ignored');
  });

  test('without a range the feed covers 31 days back to a year ahead', async () => {
    const today = (await visitor.get('/api/config')).data.today;
    const at = (n) => addDays(today, n);
    const offsets = [-400, -60, -32, -31, -30, -1, 0, 1, 180, 364, 365, 500, 700];
    await appts.insertMany(offsets.map((n) => ({ ...PERSONAL, service: 'Web Design', date: at(n), time: '10:00' })));
    const dates = (rows) => rows.map((r) => r.date);
    const got = dates(await feed());
    for (const n of [-31, -30, -1, 0, 1, 180, 364, 365]) assert.ok(got.includes(at(n)), `day ${n} is in the default range`);
    for (const n of [-400, -60, -32, 500, 700]) assert.ok(!got.includes(at(n)), `day ${n} is outside the default range`);
    assert.deepEqual(got, [-31, -30, -1, 0, 1, 180, 364, 365].map(at));
    // An explicit range reaches what the default leaves out.
    assert.deepEqual(dates(await feed(`?from=${at(-400)}&to=${at(700)}`)), offsets.map(at));
    assert.deepEqual(dates(await feed(`?from=${at(-60)}&to=${at(-32)}`)), [at(-60), at(-32)]);
  });

  describe('invalid from/to values are ignored', () => {
    const junk = [
      'garbage', '', 'null', 'undefined', 'today', 'tomorrow', '2027-02-30', '2027-13-01', '2027-00-10', '2027-1-5', '20270105', '2027/01/05',
      '05-01-2027', '2027-01-05T00:00:00Z', "2027-01-05'--", '{"$gt":""}', '%00', '-1', '0', '99999-01-01', '<script>', '../../etc/passwd',
    ];
    for (const value of junk) {
      test(`from/to = ${show(value)}`, async () => {
        const today = (await visitor.get('/api/config')).data.today;
        const at = (n) => addDays(today, n);
        await appts.insertMany([-40, 5, 300, 700].map((n) => ({ service: 'SEO', date: at(n), time: '10:00' })));
        const q = encodeURIComponent(value);
        const dates = async (query) => (await feed(query)).map((r) => r.date);
        const byDefault = [at(5), at(300)];
        assert.deepEqual(await dates(''), byDefault);
        assert.deepEqual(await dates(`?from=${q}`), byDefault, 'a junk "from" falls back to the default start');
        assert.deepEqual(await dates(`?to=${q}`), byDefault, 'a junk "to" falls back to the default end');
        assert.deepEqual(await dates(`?from=${q}&to=${q}`), byDefault);
        assert.deepEqual(await dates(`?from=${q}&to=${at(10)}`), [at(5)], 'the valid "to" still applies');
        assert.deepEqual(await dates(`?from=${at(-60)}&to=${q}`), [at(-40), at(5), at(300)], 'the valid "from" still applies');
      });
    }

    test('bracketed and repeated parameters cannot be used to widen or break the query', async () => {
      const today = (await visitor.get('/api/config')).data.today;
      const at = (n) => addDays(today, n);
      await appts.insertMany([-40, 5, 300, 700].map((n) => ({ ...PERSONAL, service: 'SEO', date: at(n), time: '10:00' })));
      const byDefault = [at(5), at(300)];
      for (const query of ['?from[$gt]=', '?from[$ne]=x&to[$ne]=x', '?to[$gt]=', '?from[]=x', '?from[$regex]=.*', '?from[$where]=1', '?to[$exists]=true']) {
        const res = await visitor.get(`/api/public-appointments${query}`);
        assert.equal(res.status, 200, `${query} -> ${res.status}`);
        assert.deepEqual(res.data.map((r) => r.date), byDefault, `${query} behaves like no range at all`);
        assert.ok(!res.text.includes('Zebediah'));
      }
      for (const query of [`?from=${at(-60)}&from=${at(-50)}`, `?to=${at(10)}&to=${at(20)}`, '?from=a&from=b&to=c&to=d']) {
        const res = await visitor.get(`/api/public-appointments${query}`);
        assert.equal(res.status, 200, `${query} -> ${res.status}`);
        assert.ok(Array.isArray(res.data));
        for (const row of res.data) assert.deepEqual(Object.keys(row).sort(), KEYS);
        assert.ok(!res.data.some((r) => r.date === at(700)), 'nothing beyond the default end leaks in');
      }
    });
  });

  test('older rows with an unknown service are shown as "Other"', async () => {
    const date = day(60);
    const services = ['Consulting', '', null, undefined, 42, { a: 1 }, ['SEO'], 'seo', 'web design', 'SEO & Analytics', 'Web Design ', '<script>alert(1)</script>'];
    const rows = services.map((service, i) => {
      const row = { ...PERSONAL, date, time: `${pad2(i)}:00` };
      if (service !== undefined) row.service = service;
      return row;
    });
    rows.push({ ...PERSONAL, service: 'Development', date, time: '20:00' });
    await appts.insertMany(rows);
    const got = await feed(`?from=${date}&to=${date}`);
    assert.deepEqual(got, [
      ...services.map((_, i) => ({ service: 'Other', date, time: `${pad2(i)}:00` })),
      { service: 'Development', date, time: '20:00' },
    ]);
    const res = await visitor.get(`/api/public-appointments?from=${date}&to=${date}`);
    for (const word of ['Consulting', 'script', 'Zebediah', '555-0100', 'bananas', 'private.example']) assert.ok(!res.text.includes(word), `the feed must not contain ${word}`);
  });

  test('older rows with an unusable date or time are left out', async () => {
    const date = day(70);
    const [y, m] = date.split('-');
    const badTimes = ['banana', '', null, undefined, 900, 9.5, '25:00', '10:60', '24:00', '9am', { h: 9 }, ['10:00'], true, '10', '1000', '10:00 PM'];
    const badDates = [
      'not-a-date', '', null, undefined, 20270110, new Date(), `${date}T10:00:00.000Z`, date.replace(/-/g, '/'), `${y}-${m}-32`, `${y}-${m}-00`, `${y}-02-30`, `${y}-13-01`,
      `${y}-${Number(m)}-5`, `${date} `, ` ${date}`, `${date}x`, `${y}${m}15`, { $gt: '' }, [date],
    ];
    const rows = [];
    for (const time of badTimes) {
      const row = { ...PERSONAL, service: 'SEO', date };
      if (time !== undefined) row.time = time;
      rows.push(row);
    }
    for (const d of badDates) {
      const row = { ...PERSONAL, service: 'Web Design', time: '11:00' };
      if (d !== undefined) row.date = d;
      rows.push(row);
    }
    rows.push({ ...PERSONAL, service: 'Development', date, time: '12:00' });
    await appts.insertMany(rows);
    const expected = [{ service: 'Development', date, time: '12:00' }];
    assert.deepEqual(await feed(), expected, 'default range');
    assert.deepEqual(await feed(`?from=${date}&to=${date}`), expected, 'one-day range');
    assert.deepEqual(await feed('?from=2000-01-01&to=2100-12-31'), expected, 'widest range');
    // Booking next to the junk still works.
    await book(valid({ service: 'SEO', date, time: '10:00' }));
    assert.deepEqual(await feed(`?from=${date}&to=${date}`), [{ service: 'SEO', date, time: '10:00' }, ...expected]);
  });

  test('extra fields stored on a row never reach the feed', async () => {
    const date = day(80);
    await appts.insertOne({
      ...PERSONAL, service: 'SEO', date, time: '10:00', ip: '203.0.113.7', password: 'hunter2', reminderError: 'smtp said no', internal: { secret: 'yes' },
    });
    const res = await visitor.get(`/api/public-appointments?from=${date}&to=${date}`);
    assert.deepEqual(res.data, [{ service: 'SEO', date, time: '10:00' }]);
    for (const word of ['203.0.113.7', 'hunter2', 'smtp said no', 'secret', 'Zebediah']) assert.ok(!res.text.includes(word));
  });

  test('a seeded random mix of 150 good and junk rows always matches the model', async () => {
    const rnd = prng(20261223);
    const dates = Array.from({ length: 9 }, (_, i) => day(100 + i));
    const junkDates = ['nope', '', `${dates[0]}T00:00`, dates[1].replace(/-/g, '/'), `${dates[2].slice(0, 8)}32`, null, 20270101];
    const junkTimes = ['later', '', '24:00', '12:60', null, 1200, '7pm'];
    const services = [...SERVICES, ...SERVICES, ...SERVICES, 'Consulting', '', null, 'seo', 7];
    const rows = [];
    for (let i = 0; i < 150; i += 1) {
      const h = rnd.int(0, 23);
      const m = rnd.int(0, 59);
      const kind = rnd.next();
      const time = kind < 0.6 ? `${pad2(h)}:${pad2(m)}` : kind < 0.72 ? `${h}:${pad2(m)}` : kind < 0.84 ? `${pad2(h)}:${pad2(m)}:00` : rnd.pick(junkTimes);
      rows.push({
        name: `Random ${i}`,
        email: `random.${i}@private.example`,
        service: rnd.pick(services),
        date: rnd.chance(0.88) ? rnd.pick(dates) : rnd.pick(junkDates),
        time,
      });
    }
    await appts.insertMany(rows.map((r) => ({ ...r })));
    const ranges = [[dates[0], dates[8]], [dates[0], dates[0]], [dates[8], dates[8]], [dates[4], dates[2]], ['2000-01-01', '2100-12-31']];
    for (let i = 0; i < 12; i += 1) {
      const a = rnd.int(-1, 9);
      const b = rnd.int(a, 10);
      ranges.push([day(100 + a), day(100 + b)]);
    }
    for (const [from, to] of ranges) {
      const res = await visitor.get(`/api/public-appointments?from=${from}&to=${to}`);
      assert.equal(res.status, 200);
      assertSortedByStart(res.data);
      assert.deepEqual(canonical(res.data), expectedFeed(rows, from, to), `range ${from}..${to}`);
      for (const row of res.data) assert.deepEqual(Object.keys(row).sort(), KEYS);
      assert.ok(!res.text.includes('Random') && !res.text.includes('private.example'), 'no personal data');
    }
    assert.deepEqual(canonical(await feed()), expectedFeed(rows, day(-31), day(365)), 'default range');
  });

  test('a rejected booking never appears; an accepted one appears at once, on every server process', async () => {
    const date = day(90);
    await expectInvalid({ ...good(), date, time: '24:00' }, ['time']);
    assert.deepEqual(await feed(`?from=${date}&to=${date}`), []);
    await book(valid({ service: 'Development', date, time: '10:00' }));
    await expectConflict(valid({ service: 'Development', date, time: '10:20' }));
    const expected = [{ service: 'Development', date, time: '10:00' }];
    assert.deepEqual(await feed(`?from=${date}&to=${date}`), expected);
    assert.deepEqual(await feedOf(secondApp.baseUrl, `?from=${date}&to=${date}`), expected);
  });
});

// ---------------------------------------------------------------------------
// The booking rate limit
// ---------------------------------------------------------------------------
const rateLimit = ({ stack: limited, mailTo, burstApp, clashApp }) => describe('booking rate limit (BOOKINGS_PER_HOUR=3)', () => {
  const body = (n, extra = {}) => ({ name: `Limit ${n}`, email: `limit.${n}@example.test`, service: 'Development', date: day(10 + n * 2), time: '11:00', ...extra });
  const JSON_TYPE = { 'content-type': 'application/json' };

  function assertLimited(res) {
    assertError(res, 429);
    assert.deepEqual(Object.keys(res.data), ['error']);
    const retry = res.headers.get('retry-after');
    assert.ok(retry, 'Retry-After is set');
    assert.match(retry, /^\d+$/, 'Retry-After is a number of seconds');
    assert.ok(Number(retry) >= 1 && Number(retry) <= 3600, `Retry-After is within the hour (${retry})`);
  }

  test('rejected attempts are free; the 4th successful booking within the hour -> 429 with Retry-After', async () => {
    const c = client(limited.baseUrl);
    const stored = limited.collection('appointments');
    const send = (b, opts) => c.post('/api/appointments', b, opts);

    // Plenty of failures first: none of them may use up the allowance.
    for (let i = 0; i < 6; i += 1) assertError(await send(body(1, { email: 'not-an-address' })), 400);
    assertError(await send(body(1, { time: '25:00' })), 400);
    assertError(await send(body(1, { date: day(-1) })), 400);
    assertError(await send({}), 400);
    assertError(await c.request('POST', '/api/appointments', { body: '{"broken', headers: JSON_TYPE }), 400);
    assertError(await c.request('POST', '/api/appointments', { body: JSON.stringify(body(1, { padding: 'x'.repeat(20000) })), headers: JSON_TYPE }), 413);
    assertError(await send(body(1), { headers: { origin: 'https://evil.example' } }), 403);
    assert.equal(await stored.countDocuments(), 0);

    assertCreated(await send(body(1)));
    for (let i = 0; i < 5; i += 1) assertError(await send(body(1, { email: `late.${i}@example.test` })), 409);
    for (let i = 0; i < 3; i += 1) assertError(await send(body(2, { service: 'Gardening' })), 400);
    assertCreated(await send(body(2)));
    assertError(await send(body(2)), 409);
    const third = await send(body(3));
    assertCreated(third);
    assert.equal(third.headers.get('retry-after'), null, 'no Retry-After while under the limit');
    assert.equal(await stored.countDocuments(), 3);

    const mailsBefore = limited.mail.messages.length;
    const fourth = await send(body(4));
    assertLimited(fourth);
    assertSecurityHeaders(fourth);
    assert.equal(await stored.countDocuments(), 3, 'the refused booking is not stored');
    assert.equal(await limited.collection('logs').countDocuments(), 3, 'and not logged');

    // Still refused, whatever is tried.
    assertLimited(await send(body(5)));
    assertLimited(await send(body(6, { service: 'SEO' })));
    assertLimited(await send(body(4), { headers: { 'x-forwarded-for': '203.0.113.9' } }));
    assertLimited(await send(body(4), { headers: { 'x-forwarded-for': '203.0.113.10, 198.51.100.4', 'x-real-ip': '203.0.113.11', forwarded: 'for=203.0.113.12' } }));
    assertLimited(await client(limited.baseUrl).post('/api/appointments', body(7)));
    assert.equal(await stored.countDocuments(), 3);
    await sleep(150);
    assert.equal(limited.mail.messages.length, mailsBefore, 'no confirmation for a rate-limited booking');
    assert.equal(mailTo('limit.4@example.test').length, 0);

    // Reading the calendar is not limited, and an invalid request is still answered sensibly.
    const slots = await feedOf(limited.baseUrl);
    assert.equal(slots.length, 3);
    const invalid = await send({});
    assert.ok([400, 429].includes(invalid.status));
    assertError(invalid, invalid.status);
  });

  test('the limit also holds when the requests arrive at the same instant', async () => {
    const { baseUrl } = burstApp; // a server of its own, so with a fresh allowance
    const stored = limited.collection('appointments');
    await stored.deleteMany({});
    const c = client(baseUrl);
    const bodies = Array.from({ length: 12 }, (_, i) => body(20 + i, { email: `burst.${i}@example.test` }));
    const results = await Promise.all(bodies.map((b) => c.post('/api/appointments', b)));
    const statuses = results.map((r) => r.status);
    const made = statuses.filter((s) => s === 201).length;
    const count = await stored.countDocuments();
    assert.ok(statuses.every((s) => s === 201 || s === 429), `only 201 and 429 are expected, got ${statuses.join(',')}`);
    assert.equal(count, made, 'every 201 is a stored booking and nothing else is stored');
    assert.equal(made, 3, `BOOKINGS_PER_HOUR=3: exactly three of 12 simultaneous bookings from one address succeed (statuses: ${statuses.join(',')})`);
    for (const r of results) if (r.status === 429) assertLimited(r);
    assertLimited(await c.post('/api/appointments', body(40)));
  });

  test('a burst of refused bookings gives every place back: the full allowance is still there', async () => {
    const stored = limited.collection('appointments');
    await stored.deleteMany({});
    const c = client(clashApp.baseUrl); // again a server with a fresh allowance
    const taken = body(50);
    await stored.insertOne({ ...taken, email: 'holder@example.test' });
    for (let round = 0; round < 3; round += 1) {
      const results = await Promise.all(Array.from({ length: 10 }, (_, i) => c.post('/api/appointments', { ...taken, email: `refused.${round}.${i}@example.test` })));
      // While a request is being decided it holds a place, so some may be told 429 instead of 409.
      for (const r of results) if (r.status === 429) assertLimited(r); else assertError(r, 409);
      assert.ok(results.some((r) => r.status === 409), 'at least some learn that the slot is taken');
    }
    assert.equal(await stored.countDocuments(), 1);

    // One free slot, wanted by eight at once: one booking, which uses one place of the three.
    const wanted = body(52);
    const race = await Promise.all(Array.from({ length: 8 }, (_, i) => c.post('/api/appointments', { ...wanted, email: `race.${i}@example.test` })));
    assert.equal(race.filter((r) => r.status === 201).length, 1, `statuses: ${race.map((r) => r.status).join(',')}`);
    for (const r of race) if (r.status !== 201) assertError(r, r.status === 429 ? 429 : 409);
    assertCreated(await c.post('/api/appointments', body(54)));
    assertCreated(await c.post('/api/appointments', body(56)));
    assertLimited(await c.post('/api/appointments', body(58)));
    assert.equal(await stored.countDocuments(), 4);
  });
});

// ---------------------------------------------------------------------------
// A mail server that never answers
// ---------------------------------------------------------------------------
const silentMailServer = ({ visitor, admin, appts, logs, valid, post, expectConflict, feed }) => describe('a mail server that accepts the connection and then says nothing', () => {
  test('the booking is stored at once, nobody else is held up, and the visitor gets 201 with emailSent false within half a minute', async () => {
    const body = valid({ time: '10:00' });
    let answered = false;
    const pending = post(body).finally(() => { answered = true; });
    pending.catch(() => {}); // reported by `await` below

    // Stored and logged before the email is even attempted.
    let doc = null;
    for (const deadline = Date.now() + 8000; Date.now() < deadline; await sleep(25)) {
      doc = await appts.findOne({ email: body.email });
      if (doc && await logs.countDocuments({ appointmentId: doc._id })) break;
    }
    assert.ok(doc, 'the booking is in the database before its confirmation email is attempted');
    assert.equal(await logs.countDocuments({ appointmentId: doc._id }), 1, 'and in the history');

    // Waiting for the mail server must not block the schedule for everyone else.
    const others = await within((async () => {
      await expectConflict(valid({ service: body.service, date: body.date, time: '10:30' }), body);
      assert.equal((await admin.put(`/api/appointments/${doc._id}`, { name: 'Edited Meanwhile' })).status, 200);
      assert.equal((await feed(`?from=${body.date}&to=${body.date}`)).length, 1);
    })(), 5000);
    assert.ok(!others.timedOut, 'other requests were held up for more than 5 seconds');
    assert.equal(answered, false, 'the mail server really is hanging');

    const outcome = await within(pending, 45000);
    assert.ok(!outcome.timedOut, 'the booking request was still hanging after 45 seconds');
    assert.equal(assertCreated(outcome.value).emailSent, false);
    assert.ok(outcome.ms < 30000, `the visitor waited ${outcome.ms} ms`);
  });
});

// ---------------------------------------------------------------------------
// Starting everything, and which suite runs where
// ---------------------------------------------------------------------------
let rigs;
try {
  mongo = await startMongo();
  cleanups.push({ kind: 'mongo', stop: () => mongo.stop() });
  const [blackHole, deadPort] = await Promise.all([startBlackHole(), freePort()]);

  // A rig with more servers on the same database.
  const withMore = async (rigPromise, extras) => {
    const rig = await rigPromise;
    const shared = { mongoUri: rig.stack.mongoUri, smtpPort: rig.stack.mail.port };
    await Promise.all(Object.entries(extras).map(async ([key, options]) => { rig[key] = await runApp({ ...shared, ...options }); }));
    return rig;
  };
  const LIMIT = { env: { BOOKINGS_PER_HOUR: '3' } };
  const entries = await Promise.allSettled(Object.entries({
    form: startRig('form'),
    details: startRig('details'),
    clashes: startRig('clashes'),
    neighbours: startRig('neighbours'),
    crowd: withMore(startRig('crowd'), { secondApp: {} }), // a second server process on the same database
    mail: withMore(startRig('mail'), {
      noMailApp: { env: { EMAIL_HOST: '', EMAIL_USER: '' } }, // email not configured
      deadMailApp: { smtpPort: deadPort }, // nothing listens on the mail port
    }),
    window: withMore(startRig('window'), { farApp: { env: { TIMEZONE: FAR_TIMEZONE } } }), // a business at UTC+14
    limit: withMore(startRig('limit', LIMIT), { burstApp: LIMIT, clashApp: LIMIT }),
    hungMail: startRig('hung', { smtpPort: blackHole.port }), // a mail server that never answers
    nights: startRig('nights'),
    outage: startOutageRig('outage', { BOOKINGS_PER_HOUR: '3', LOGIN_MAX_ATTEMPTS: '2' }),
    queue: startOutageRig('queue'),
    silent: startSilentRig(),
  }).map(async ([key, rig]) => [key, await rig]));
  const failed = entries.find((e) => e.status === 'rejected');
  if (failed) throw failed.reason;
  rigs = Object.fromEntries(entries.map((e) => e.value));
} catch (err) {
  await stopEverything();
  throw err;
}

describe('booking', { concurrency: true }, () => {
  // Suites on one rig, one after the other.
  const group = (name, rig, ...suites) => describe(name, { concurrency: 1 }, () => { for (const suite of suites) suite(rig); });

  group('the form', rigs.form, acceptedBookings, literalText, fieldTypes, namesAccepted, namesRefused);
  group('the details', rigs.details, emailsAccepted, emailsRefused, services, datesRefused, datesAccepted, timesAccepted, timesRefused);
  group('the window and odd requests', rigs.window, bookingWindow, malformedRequests, crossSite);
  group('clock changes and history', rigs.nights, clockChanges, brokenHistory);
  group('clashes', rigs.clashes, sameService);
  group('neighbours', rigs.neighbours, neighbours);
  group('crowds and the calendar', rigs.crowd, concurrency, publicFeed);
  group('email', rigs.mail, confirmationEmail, mailTrouble);
  group('a silent mail server', rigs.hungMail, silentMailServer);
  group('the booking limit', rigs.limit, rateLimit);
  group('a database outage', rigs.outage, databaseDown);
  databaseGoesAway(); // on rigs.queue and rigs.silent
});
