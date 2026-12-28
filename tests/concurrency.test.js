// Stress and race conditions: what happens when many people (and several copies of the
// server) do things at the very same instant.
//
// The rule being hammered throughout: for one service, two appointments may never start
// less than 60 minutes apart, whatever the amount of concurrency. On top of that, every
// successful booking must leave exactly one row, one "create" log entry and one
// confirmation email, and nothing may ever answer with a 5xx other than the documented
// 503 for a schedule that is held by another server or a database that cannot be reached.
//
// The groups below run at the same time. Each has its own servers, database and mail sink.
import net from 'node:net';
import { describe, test, before, after } from 'node:test';
import assert from 'node:assert/strict';
import mongoose from 'mongoose';
import {
  startStack,
  startMongo,
  startMailSink,
  startApp,
  applyTestEnv,
  client,
  dateInDays,
  prng,
  sleep,
  TEST_ADMIN_PASSWORD,
  TEST_SENDER,
  TEST_OWNER_INBOX,
  TEST_TIMEZONE,
} from './helpers/harness.js';

// ---------------------------------------------------------------------------
// Helpers
// ---------------------------------------------------------------------------
const SERVICES = ['Web Design', 'Development', 'SEO'];
const APPOINTMENT_MINUTES = 60;
const T = { timeout: 120_000 };

// One fixed "now" for the whole file, so a run that crosses midnight keeps its dates.
// Every date used is at least 3 days ahead and less than 60 days ahead.
const STARTED = new Date();
const day = (n) => dateInDays(n, STARTED);

const pad = (n) => String(n).padStart(2, '0');
const hhmm = (minutes) => `${pad(Math.floor(minutes / 60))}:${pad(minutes % 60)}`;
// "9:00" / "09:00" / "09:00:00" -> "09:00" (what the spec says is stored)
const normTime = (time) => {
  const [h, m] = time.split(':');
  return `${h.padStart(2, '0')}:${m}`;
};
// Wall-clock minutes since a fixed day: only differences matter (also across midnight).
function absMinutes(date, time) {
  const [y, mo, d] = date.split('-').map(Number);
  const [h, mi] = normTime(time).split(':').map(Number);
  return Date.UTC(y, mo - 1, d) / 60000 + h * 60 + mi;
}
const GRID_15 = Array.from({ length: 96 }, (_, i) => hhmm(i * 15)); // 00:00 .. 23:45
const ON_THE_HOUR = Array.from({ length: 24 }, (_, i) => hhmm(i * 60));

let personSeq = 0;
// A booking request with a name and an address nobody else in this file uses.
function bookingReq(slot, tag = 'racer') {
  personSeq += 1;
  return { name: `Racer ${personSeq}`, email: `${tag}${personSeq}@example.test`, ...slot };
}

function shuffle(list, rnd) {
  for (let i = list.length - 1; i > 0; i -= 1) {
    const j = rnd.int(0, i);
    [list[i], list[j]] = [list[j], list[i]];
  }
  return list;
}

// Hundreds of new connections in one tick can overflow the operating system's list of
// connections waiting to be accepted, and a computer that runs many tests at once can be out of
// free ports for a moment. The server has not seen anything of such a request, so it is safe
// to connect again. Any other failure counts as a failure.
async function connecting(call) {
  for (let attempt = 1; ; attempt += 1) {
    try {
      return await call();
    } catch (err) {
      const neverSent = err?.cause?.syscall === 'connect' && ['ECONNREFUSED', 'EADDRINUSE'].includes(err.cause.code);
      if (!neverSent || attempt === 80) throw err;
      await sleep(50);
    }
  }
}

// Starts every call in the same tick and waits for all of them, even when one fails, so that
// a failed test leaves no requests behind that would disturb the next one.
async function fire(calls) {
  const settled = await Promise.allSettled(calls.map((call) => connecting(call)));
  const failed = settled.find((s) => s.status === 'rejected');
  if (failed) throw failed.reason;
  return settled.map((s) => s.value);
}

async function timed(call) {
  const t0 = performance.now();
  const res = await call();
  return { res, ms: performance.now() - t0 };
}

// Runs the tasks with a fixed number of them in flight at any moment.
async function runPool(tasks, concurrency) {
  const results = new Array(tasks.length);
  let next = 0;
  async function worker() {
    for (;;) {
      const i = next;
      next += 1;
      if (i >= tasks.length) return;
      const t0 = performance.now();
      try {
        results[i] = { value: await connecting(tasks[i]), ms: performance.now() - t0 };
      } catch (err) {
        results[i] = { err, ms: performance.now() - t0 };
      }
    }
  }
  await Promise.all(Array.from({ length: concurrency }, worker));
  return results;
}

async function waitUntil(check, timeoutMs, stepMs = 10) {
  const deadline = Date.now() + timeoutMs;
  for (;;) {
    if (await check()) return true;
    if (Date.now() > deadline) return false;
    await sleep(stepMs);
  }
}

const tally = (statuses) => {
  const counts = {};
  for (const s of statuses) counts[s] = (counts[s] || 0) + 1;
  return counts;
};

// Pairs of rows for the same service that start less than 60 minutes apart.
function findClashes(rows) {
  const clashes = [];
  for (const service of new Set(rows.map((r) => r.service))) {
    const sorted = rows
      .filter((r) => r.service === service)
      .map((r) => ({ ...r, start: absMinutes(r.date, r.time) }))
      .sort((a, b) => a.start - b.start);
    for (let i = 1; i < sorted.length; i += 1) {
      if (sorted[i].start - sorted[i - 1].start < APPOINTMENT_MINUTES) {
        clashes.push(`${service}: ${sorted[i - 1].date} ${sorted[i - 1].time} and ${sorted[i].date} ${sorted[i].time}`);
      }
    }
  }
  return clashes;
}

const byDateTimeService = (a, b) => `${a.date}T${a.time}|${a.service}`.localeCompare(`${b.date}T${b.time}|${b.service}`);

// Everything a group of tests needs to talk to one database through one or more server processes.
function makeEnv({ apps, mail, db }) {
  const env = {
    apps,
    mail,
    db,
    visitors: apps.map((a) => client(a.baseUrl)),
    admins: apps.map((a) => client(a.baseUrl)),
    col: (name) => db.collection(name),
    async loginAdmins() {
      for (const admin of env.admins) assert.equal((await admin.login()).status, 200, 'admin login');
    },
    // A clean slate between tests (sessions are kept).
    async reset() {
      await Promise.all(['appointments', 'logs', 'locks'].map((name) => db.collection(name).deleteMany({})));
      mail.clear();
    },
    async rows(filter = {}) {
      const docs = await db.collection('appointments').find(filter).toArray();
      return docs.map((d) => ({
        id: String(d._id), name: d.name, email: d.email, service: d.service, date: d.date, time: d.time,
      }));
    },
    async logs() {
      const res = await env.admins[0].get('/api/logs');
      assert.equal(res.status, 200, 'GET /api/logs');
      assert.ok(Array.isArray(res.data), 'logs are an array');
      return res.data;
    },
    async lockCount() {
      return db.collection('locks').countDocuments({});
    },
    // What the servers logged about confirmation emails they could not send.
    mailProblems() {
      const lines = apps.flatMap((app) => app.logs.join('').split('\n').filter((line) => line.startsWith('Confirmation email')));
      return lines.slice(-3).join(' | ') || 'nothing about email';
    },
    assertHealthyProcesses() {
      for (const app of apps) {
        assert.equal(app.exited(), null, 'server process is still running');
        const out = app.logs.join('');
        assert.ok(!/Unexpected error/i.test(out), `server logged an unexpected error:\n${out.slice(-1500)}`);
      }
    },
  };
  return env;
}

// Books like a customer who is told to try again. With hundreds of bookings at once on a busy
// computer, the last ones can wait longer than the server allows. That answer may only come
// after the full wait: sooner it is returned, and counts as a failure.
const BUSY = 'The booking system is busy. Please try again in a moment.';
const LONGEST_WAIT_MS = 10_000;
async function bookPatiently(visitor, req) {
  for (let attempt = 1; ; attempt += 1) {
    const { res, ms } = await timed(() => visitor.post('/api/appointments', req));
    const waitedInVain = res.status === 503 && res.data?.error === BUSY && ms >= LONGEST_WAIT_MS;
    if (!waitedInVain || attempt === 5) return res;
  }
}

// Sends every booking at the same instant, spread round-robin over the given visitors
// (one visitor per server process).
function fireBookings(visitors, reqs) {
  return fire(reqs.map((req, i) => () => bookPatiently(visitors[i % visitors.length], req)
    .then((res) => ({ req, res, proc: i % visitors.length }))));
}

// The full audit after a burst of bookings into an empty database:
//   - every answer is 201 or 409 (nothing else, in particular no 5xx)
//   - the accepted bookings do not clash with each other
//   - every refused booking really did clash with an accepted one (no needless refusals)
//   - the database holds exactly the accepted bookings, with the submitted details
//   - the public feed shows exactly those slots
//   - the log has exactly one "create" entry per accepted booking and nothing else
//   - exactly one confirmation email per accepted booking, to the right address
//   - the schedule lock has been released
async function auditBookingBurst(env, results, label) {
  const unexpected = results.filter((r) => r.res.status !== 201 && r.res.status !== 409);
  assert.deepEqual(
    unexpected.slice(0, 5).map((r) => `${r.res.status} ${r.res.text.slice(0, 160)}`),
    [],
    `${label}: ${unexpected.length} answer(s) were neither 201 nor 409 (${JSON.stringify(tally(results.map((r) => r.res.status)))})`,
  );

  const accepted = [];
  const rejected = [];
  for (const { req, res } of results) {
    const entry = { ...req, time: normTime(req.time), start: absMinutes(req.date, req.time) };
    const where = `${label}: ${req.service} ${req.date} ${req.time}`;
    if (res.status === 201) {
      assert.equal(res.data?.success, true, `${where}: success flag`);
      assert.match(String(res.data?.appointmentId), /^[0-9a-f]{24}$/, `${where}: appointmentId`);
      assert.equal(res.data?.emailSent, true, `${where}: confirmation email reported as sent (server log: ${env.mailProblems()})`);
      accepted.push({ ...entry, id: res.data.appointmentId });
    } else {
      assert.equal(typeof res.data?.error, 'string', `${where}: 409 carries { error }`);
      assert.ok(res.data.error.length > 0, `${where}: 409 error text`);
      assert.match(res.headers.get('content-type') || '', /application\/json/, `${where}: 409 is JSON`);
      rejected.push(entry);
    }
  }

  assert.deepEqual(findClashes(accepted), [], `${label}: accepted bookings clash with each other`);
  assert.equal(new Set(accepted.map((a) => a.id)).size, accepted.length, `${label}: appointment ids are unique`);

  const needless = rejected.filter((r) => !accepted.some((a) => a.service === r.service
    && Math.abs(a.start - r.start) < APPOINTMENT_MINUTES));
  assert.deepEqual(
    needless.slice(0, 5).map((r) => `${r.service} ${r.date} ${r.time}`),
    [],
    `${label}: ${needless.length} booking(s) were refused although no accepted booking was within 60 minutes`,
  );

  const rows = await env.rows();
  assert.equal(rows.length, accepted.length, `${label}: number of stored rows`);
  const rowById = new Map(rows.map((r) => [r.id, r]));
  for (const a of accepted) {
    const row = rowById.get(a.id);
    assert.ok(row, `${label}: accepted booking ${a.id} is stored`);
    assert.deepEqual(
      { name: row.name, email: row.email, service: row.service, date: row.date, time: row.time },
      { name: a.name, email: a.email, service: a.service, date: a.date, time: a.time },
      `${label}: stored details of ${a.id}`,
    );
  }
  assert.deepEqual(findClashes(rows), [], `${label}: stored rows clash`);

  const feed = await env.visitors[0].get('/api/public-appointments');
  assert.equal(feed.status, 200, `${label}: public feed`);
  assert.deepEqual(
    [...feed.data].sort(byDateTimeService),
    accepted.map((a) => ({ service: a.service, date: a.date, time: a.time })).sort(byDateTimeService),
    `${label}: public feed shows exactly the accepted slots`,
  );

  const logs = await env.logs();
  assert.deepEqual(logs.filter((l) => l.action !== 'create'), [], `${label}: only "create" log entries`);
  assert.deepEqual(
    logs.map((l) => l.appointmentId).sort(),
    accepted.map((a) => a.id).sort(),
    `${label}: exactly one "create" log entry per successful booking (no duplicates, none for refused ones)`,
  );

  assert.deepEqual(
    env.mail.messages.flatMap((m) => m.to).sort(),
    accepted.map((a) => a.email).sort(),
    `${label}: exactly one confirmation email per successful booking, none for refused ones`,
  );
  for (const m of env.mail.messages) {
    assert.match(m.subject, /Confirmed/, `${label}: confirmation subject`);
    assert.equal(m.from, TEST_SENDER, `${label}: confirmation sender`);
  }

  assert.equal(await env.lockCount(), 0, `${label}: the schedule lock was released`);
  return { accepted, rejected };
}

// When every slot of a full-day 15-minute grid was requested, the accepted set is "maximal":
// between 14 (gaps of 105 minutes) and 24 (every hour) bookings fit.
function assertFullDayCount(count, label) {
  assert.ok(count >= 14 && count <= 24, `${label}: ${count} accepted bookings on a fully requested day (expected 14..24)`);
}

// Requests for a full-day 15-minute grid: every slot at least once, the rest at random.
function gridRequests({ service, date, total, rnd, tag }) {
  const times = [...GRID_15, ...Array.from({ length: total - GRID_15.length }, () => rnd.pick(GRID_15))];
  return shuffle(times, rnd).map((time) => bookingReq({ service, date, time }, tag));
}

// The instant at which the business's wall clock shows the given date and time.
function businessInstant(date, time) {
  const [y, mo, d] = date.split('-').map(Number);
  const [h, mi] = time.split(':').map(Number);
  const wall = Date.UTC(y, mo - 1, d, h, mi);
  const parts = {};
  const fmt = new Intl.DateTimeFormat('en-US', {
    timeZone: TEST_TIMEZONE, hourCycle: 'h23', year: 'numeric', month: '2-digit', day: '2-digit', hour: '2-digit', minute: '2-digit',
  });
  for (const p of fmt.formatToParts(new Date(wall))) if (p.type !== 'literal') parts[p.type] = Number(p.value);
  const shown = Date.UTC(parts.year, parts.month - 1, parts.day, parts.hour, parts.minute);
  return new Date(wall - (shown - wall));
}

// The outer group only makes the groups inside it run side by side.
describe('concurrency', { concurrency: true }, () => {
// ===========================================================================
// One server process
// ===========================================================================
async function startOneServer() {
  const stack = await startStack();
  const env = makeEnv({ apps: [stack.app], mail: stack.mail, db: stack.db });
  await env.loginAdmins();
  return { stack, env, visitor: env.visitors[0], admin: env.admins[0] };
}

describe('one server process: bursts and sustained load', { concurrency: false }, () => {
  let stack;
  let env;
  let visitor;
  let admin;

  before(async () => { ({ stack, env, visitor, admin } = await startOneServer()); });
  after(async () => { await stack?.stop(); });

  test('200 simultaneous requests for one slot: exactly one 201, 199 x 409, exactly one row', T, async () => {
    await env.reset();
    const date = day(3);
    // The same slot written the three ways the API accepts.
    const spellings = ['09:00', '9:00', '09:00:00'];
    const reqs = Array.from({ length: 200 }, (_, i) => bookingReq({ service: 'Web Design', date, time: spellings[i % 3] }));
    const results = await fireBookings([visitor], reqs);

    assert.deepEqual(tally(results.map((r) => r.res.status)), { 201: 1, 409: 199 });
    const { accepted } = await auditBookingBurst(env, results, 'one slot');
    assert.equal(accepted.length, 1);
    const rows = await env.rows();
    assert.equal(rows.length, 1, 'exactly one row');
    assert.equal(rows[0].time, '09:00', 'stored in the normal form');
    assert.equal(env.mail.messages.length, 1, 'exactly one confirmation email');
    assert.deepEqual(env.mail.messages[0].to, [accepted[0].email], 'the winner, and only the winner, was emailed');
  });

  test('300 simultaneous requests over a 15-minute grid for one service: no clash, no needless refusal', T, async () => {
    await env.reset();
    const rnd = prng(300_001);
    const reqs = gridRequests({ service: 'Development', date: day(4), total: 300, rnd });
    const results = await fireBookings([visitor], reqs);
    const { accepted, rejected } = await auditBookingBurst(env, results, 'grid');
    assert.equal(accepted.length + rejected.length, 300);
    assertFullDayCount(accepted.length, 'grid');
  });

  test('120 simultaneous requests for slots exactly 60 minutes apart: every hour is booked exactly once', T, async () => {
    await env.reset();
    const date = day(5);
    const reqs = shuffle(
      Array.from({ length: 120 }, (_, i) => bookingReq({ service: 'SEO', date, time: ON_THE_HOUR[i % 24] })),
      prng(120_001),
    );
    const results = await fireBookings([visitor], reqs);
    assert.deepEqual(tally(results.map((r) => r.res.status)), { 201: 24, 409: 96 });
    const { accepted } = await auditBookingBurst(env, results, 'hourly');
    assert.deepEqual(accepted.map((a) => a.time).sort(), ON_THE_HOUR, 'exactly 60 minutes apart is allowed, so all 24 hours are taken');
  });

  test('150 simultaneous requests around midnight: bookings on two days less than 60 minutes apart never both win', T, async () => {
    await env.reset();
    const rnd = prng(150_001);
    const [d1, d2] = [day(6), day(7)];
    // 22:00 on day one to 02:00 on day two, every 15 minutes.
    const slots = [];
    for (let m = 22 * 60; m < 24 * 60; m += 15) slots.push({ date: d1, time: hhmm(m) });
    for (let m = 0; m <= 2 * 60; m += 15) slots.push({ date: d2, time: hhmm(m) });
    const picks = shuffle([...slots, ...Array.from({ length: 150 - slots.length }, () => rnd.pick(slots))], rnd);
    const results = await fireBookings([visitor], picks.map((slot) => bookingReq({ service: 'Web Design', ...slot })));
    const { accepted } = await auditBookingBurst(env, results, 'midnight');
    // Four hours, fully requested: between 3 and 5 bookings fit.
    assert.ok(accepted.length >= 3 && accepted.length <= 5, `${accepted.length} accepted around midnight (expected 3..5)`);
    const starts = accepted.map((a) => a.start).sort((a, b) => a - b);
    for (let i = 1; i < starts.length; i += 1) {
      assert.ok(starts[i] - starts[i - 1] >= 60, 'accepted bookings are at least 60 minutes apart across midnight');
    }
  });

  test('600 simultaneous requests for three services over one day: each service is scheduled independently', T, async () => {
    await env.reset();
    const rnd = prng(600_001);
    const date = day(8);
    const reqs = shuffle(SERVICES.flatMap((service) => gridRequests({ service, date, total: 200, rnd })), rnd);
    const results = await fireBookings([visitor], reqs);
    // The audit only lets a refusal be explained by an accepted booking for the SAME service,
    // so a service blocking another one would show up as a needless refusal.
    const { accepted } = await auditBookingBurst(env, results, 'three services');
    for (const service of SERVICES) {
      assertFullDayCount(accepted.filter((a) => a.service === service).length, service);
    }
  });

  test('120 simultaneous requests for the same slot in three services: exactly one winner per service', T, async () => {
    await env.reset();
    const date = day(9);
    const reqs = Array.from({ length: 120 }, (_, i) => bookingReq({ service: SERVICES[i % 3], date, time: '13:30' }));
    const results = await fireBookings([visitor], reqs);
    assert.deepEqual(tally(results.map((r) => r.res.status)), { 201: 3, 409: 117 });
    const { accepted } = await auditBookingBurst(env, results, 'same slot, three services');
    assert.deepEqual(accepted.map((a) => a.service).sort(), [...SERVICES].sort(), 'different services may share a time');
  });

  test('50 simultaneous logins with the right password all succeed and every session works', T, async () => {
    const tabs = Array.from({ length: 50 }, () => client(stack.baseUrl));
    const logins = await fire(tabs.map((tab) => () => tab.login()));
    assert.deepEqual(tally(logins.map((r) => r.status)), { 200: 50 });
    for (const res of logins) {
      const cookie = (res.headers.getSetCookie() || []).find((c) => c.startsWith('admin_session='));
      assert.ok(cookie, 'a session cookie was set');
      assert.match(cookie, /;\s*HttpOnly/i);
      assert.match(cookie, /;\s*SameSite=Strict/i);
    }
    const tokens = tabs.map((tab) => tab.jar.get('admin_session'));
    assert.ok(tokens.every((tok) => /^[0-9a-f]{32,}$/i.test(String(tok))), 'every tab holds a session token');
    assert.equal(new Set(tokens).size, 50, '50 different sessions');

    const lists = await fire(tabs.map((tab) => () => tab.get('/api/appointments')));
    assert.deepEqual(tally(lists.map((r) => r.status)), { 200: 50 }, 'every session can read the appointments');
    const sessions = await fire(tabs.map((tab) => () => tab.get('/api/session')));
    assert.ok(sessions.every((r) => r.status === 200 && r.data.authenticated === true), 'every session is authenticated');

    // The raw tokens are not what the database stores.
    const stored = await env.col('sessions').find({}).toArray();
    assert.ok(stored.length >= 50);
    assert.ok(!stored.some((doc) => Object.values(doc).some((v) => tokens.includes(v))), 'session tokens are not stored in the clear');

    // Half of them log out at the same instant: exactly those stop working.
    const leaving = tabs.slice(0, 25);
    const staying = tabs.slice(25);
    const goneTokens = tokens.slice(0, 25);
    const logouts = await fire(leaving.map((tab) => () => tab.post('/api/logout', {})));
    assert.deepEqual(tally(logouts.map((r) => r.status)), { 200: 25 });
    const replays = await fire(goneTokens.map((token) => () => client(stack.baseUrl)
      .get('/api/appointments', { headers: { cookie: `admin_session=${token}` } })));
    assert.deepEqual(tally(replays.map((r) => r.status)), { 401: 25 }, 'a logged-out cookie no longer works');
    const still = await fire(staying.map((tab) => () => tab.get('/api/appointments')));
    assert.deepEqual(tally(still.map((r) => r.status)), { 200: 25 }, 'the other sessions are untouched');
    await fire(staying.map((tab) => () => tab.post('/api/logout', {})));
  });

  test('wrong passwords under the limit racing 40 correct logins never lock the admin out', T, async () => {
    const good = Array.from({ length: 40 }, () => client(stack.baseUrl));
    const bad = Array.from({ length: 4 }, () => client(stack.baseUrl));
    const [goodResults, badResults] = await Promise.all([
      fire(good.map((tab) => () => tab.login())),
      fire(bad.map((tab) => () => tab.login('not-the-password'))),
    ]);
    assert.deepEqual(tally(goodResults.map((r) => r.status)), { 200: 40 });
    assert.deepEqual(tally(badResults.map((r) => r.status)), { 401: 4 });
    for (const tab of bad) assert.equal((await tab.get('/api/appointments')).status, 401, 'a failed login gives no session');
    // A success resets the count, so the admin is still welcome afterwards.
    assert.equal((await client(stack.baseUrl).login()).status, 200);
    await fire(good.map((tab) => () => tab.post('/api/logout', {})));
  });

  test('sustained load: 1000 mixed requests at concurrency 50 with no 5xx, and the server stays healthy', T, async (t) => {
    await env.reset();
    const rnd = prng(1000_001);
    const days = [day(20), day(21), day(22), day(23)];
    const far = dateInDays(400, STARTED);
    const past = dateInDays(-3, STARTED);
    const good = () => ({ service: rnd.pick(SERVICES), date: rnd.pick(days), time: rnd.pick(GRID_15) });
    const rawPost = (body) => visitor.request('POST', '/api/appointments', { body, headers: { 'content-type': 'application/json' } });

    // Things a confused or hostile visitor posts. None of them may store anything.
    const invalid = [
      { why: 'no name', status: 400, field: 'name', send: () => visitor.post('/api/appointments', { ...bookingReq(good()), name: '   ' }) },
      { why: 'bad email', status: 400, field: 'email', send: () => visitor.post('/api/appointments', { ...bookingReq(good()), email: 'not-an-address' }) },
      { why: 'unknown service', status: 400, field: 'service', send: () => visitor.post('/api/appointments', { ...bookingReq(good()), service: 'Plumbing' }) },
      { why: 'impossible date', status: 400, field: 'date', send: () => visitor.post('/api/appointments', { ...bookingReq(good()), date: '2027-02-30' }) },
      { why: 'date in the past', status: 400, field: 'date', send: () => visitor.post('/api/appointments', { ...bookingReq(good()), date: past }) },
      { why: 'too far ahead', status: 400, field: 'date', send: () => visitor.post('/api/appointments', { ...bookingReq(good()), date: far }) },
      { why: 'bad time', status: 400, field: 'time', send: () => visitor.post('/api/appointments', { ...bookingReq(good()), time: '25:00' }) },
      { why: 'number as name', status: 400, field: 'name', send: () => visitor.post('/api/appointments', { ...bookingReq(good()), name: 12345 }) },
      { why: 'array body', status: 400, send: () => visitor.post('/api/appointments', []) },
      { why: 'empty body', status: 400, send: () => visitor.post('/api/appointments', {}) },
      { why: 'malformed JSON', status: 400, send: () => rawPost('{"name": "Half a requ') },
      { why: 'oversized body', status: 413, send: () => rawPost(JSON.stringify({ ...bookingReq(good()), name: 'x'.repeat(11_000) })) },
    ];

    const tasks = [];
    for (let i = 0; i < 1000; i += 1) {
      const roll = rnd.next();
      if (roll < 0.40) {
        const req = bookingReq(good(), 'load');
        tasks.push({ kind: 'booking', req, run: () => visitor.post('/api/appointments', req) });
      } else if (roll < 0.65) {
        const which = rnd.int(0, 2);
        const path = which === 0
          ? '/api/public-appointments'
          : which === 1
            ? `/api/public-appointments?from=${days[0]}&to=${days[3]}`
            : `/api/public-appointments?from=${days[1]}&to=${days[1]}`;
        tasks.push({ kind: 'feed', path, run: () => visitor.get(path) });
      } else if (roll < 0.80) {
        tasks.push({ kind: 'config', run: () => visitor.get('/api/config') });
      } else {
        const bad = rnd.pick(invalid);
        tasks.push({ kind: 'invalid', bad, run: bad.send });
      }
    }

    // A heartbeat on the side: the server must keep answering its health check throughout.
    let running = true;
    const beats = [];
    const heartbeat = (async () => {
      while (running) {
        beats.push(await timed(() => visitor.get('/api/health')));
        await sleep(40);
      }
    })();

    const t0 = performance.now();
    const outcomes = await runPool(tasks.map((task) => task.run), 50);
    const seconds = (performance.now() - t0) / 1000;
    running = false;
    await heartbeat;

    const failedToConnect = outcomes.filter((o) => o.err);
    assert.deepEqual(failedToConnect.slice(0, 3).map((o) => String(o.err?.cause?.code || o.err)), [], `${failedToConnect.length} request(s) got no answer at all`);
    const done = tasks.map((task, i) => ({ ...task, res: outcomes[i].value, ms: outcomes[i].ms }));

    const serverErrors = done.filter((d) => d.res.status >= 500);
    assert.deepEqual(serverErrors.slice(0, 5).map((d) => `${d.kind}: ${d.res.status} ${d.res.text.slice(0, 120)}`), [], `${serverErrors.length} answer(s) were 5xx`);

    const latencies = done.map((d) => d.ms).sort((a, b) => a - b);
    const slowest = done.reduce((worst, d) => (d.ms > worst.ms ? d : worst));
    const mix = tally(done.map((d) => d.kind));
    const line = `sustained load: 1000 requests in ${seconds.toFixed(2)} s = ${Math.round(1000 / seconds)} req/s at concurrency 50; `
      + `latency p50 ${Math.round(latencies[500])} ms, p95 ${Math.round(latencies[950])} ms, slowest ${Math.round(slowest.ms)} ms (${slowest.kind}); `
      + `mix ${JSON.stringify(mix)}; statuses ${JSON.stringify(tally(done.map((d) => d.res.status)))}; `
      + `health checks during the run: ${beats.length}, slowest ${Math.round(Math.max(...beats.map((b) => b.ms)))} ms`;
    t.diagnostic(line);
    console.log(`[concurrency] ${line}`);

    for (const d of done) {
      if (d.kind === 'booking') {
        assert.ok(d.res.status === 201 || d.res.status === 409, `booking answered ${d.res.status}: ${d.res.text.slice(0, 120)}`);
      } else if (d.kind === 'feed') {
        assert.equal(d.res.status, 200, `feed ${d.path}`);
        assert.ok(Array.isArray(d.res.data), 'feed is an array');
        for (const slot of d.res.data) assert.deepEqual(Object.keys(slot).sort(), ['date', 'service', 'time'], 'feed rows carry service, date and time only');
        // Only bookings are being made, so every snapshot a reader sees must itself be free of clashes.
        assert.deepEqual(findClashes(d.res.data), [], 'a reader never sees a double booking, even mid-burst');
        const starts = d.res.data.map((s) => absMinutes(s.date, s.time));
        assert.ok(starts.every((s, i) => i === 0 || starts[i - 1] <= s), 'feed is sorted by start');
      } else if (d.kind === 'config') {
        assert.equal(d.res.status, 200, 'config');
        assert.equal(d.res.data.appointmentMinutes, 60);
        assert.deepEqual(d.res.data.services.map((s) => s.value), SERVICES);
      } else {
        assert.equal(d.res.status, d.bad.status, `invalid post (${d.bad.why}) answered ${d.res.status}: ${d.res.text.slice(0, 120)}`);
        assert.equal(typeof d.res.data?.error, 'string', `invalid post (${d.bad.why}) carries { error }`);
        if (d.bad.field) assert.equal(typeof d.res.data.fields?.[d.bad.field], 'string', `invalid post (${d.bad.why}) names the field`);
      }
    }

    assert.ok(beats.length > 0 && beats.every((b) => b.res.status === 200 && b.res.data.status === 'ok'), 'health check stayed green during the load');
    assert.ok(slowest.ms < 10_000, `slowest answer took ${Math.round(slowest.ms)} ms`);
    assert.ok(seconds < 60, `the run took ${seconds.toFixed(1)} s`);

    // Rows, log and emails add up: exactly one of each per success, nothing for anything else.
    const bookings = done.filter((d) => d.kind === 'booking').map((d) => ({ req: d.req, res: d.res }));
    const { accepted } = await auditBookingBurst(env, bookings, 'sustained load');
    assert.ok(accepted.length > 50, `${accepted.length} bookings succeeded`);

    // Still healthy afterwards.
    const health = await visitor.get('/api/health');
    assert.equal(health.status, 200);
    assert.deepEqual(health.data, { status: 'ok' });
    const after1 = await timed(() => visitor.post('/api/appointments', bookingReq({ service: 'SEO', date: day(30), time: '10:00' })));
    assert.equal(after1.res.status, 201, 'a booking after the load works');
    assert.ok(after1.ms < 5000);
    assert.equal((await admin.get('/api/appointments')).data.length, accepted.length + 1);
    env.assertHealthyProcesses();
  });
});

describe('one server process: the admin and customers at the same moment', { concurrency: false }, () => {
  let stack;
  let env;
  let visitor;
  let admin;

  before(async () => { ({ stack, env, visitor, admin } = await startOneServer()); });
  after(async () => { await stack?.stop(); });

  test('an admin PUT into a slot racing a customer POST for that slot, 30 times: never both', T, async (t) => {
    await env.reset();
    const wins = { put: 0, post: 0 };
    const postedEmails = [];
    // The customer asks for the admin's target itself, 30 minutes after it, or 45 minutes before it.
    const customerTimes = ['14:00', '14:30', '13:15'];
    for (let i = 0; i < 30; i += 1) {
      const service = SERVICES[i % 3];
      const date = day(5 + i);
      const seedReq = bookingReq({ service, date, time: '09:00' });
      const seed = await visitor.post('/api/appointments', seedReq);
      assert.equal(seed.status, 201, 'seed booking');
      postedEmails.push(seedReq.email);
      const id = seed.data.appointmentId;

      const postReq = bookingReq({ service, date, time: customerTimes[Math.floor(i / 3) % 3] });
      const putCall = () => admin.put(`/api/appointments/${id}`, { date, time: '14:00' });
      const postCall = () => visitor.post('/api/appointments', postReq);
      // Alternate which request leaves first.
      const [put, post] = i % 2 === 0
        ? await fire([putCall, postCall])
        : (await fire([postCall, putCall])).reverse();

      const outcome = `PUT ${put.status} / POST ${post.status}`;
      assert.ok(
        outcome === 'PUT 200 / POST 409' || outcome === 'PUT 409 / POST 201',
        `round ${i} (${service} ${date}, customer asked for ${postReq.time}): ${outcome}; expected exactly one of them to win`,
      );
      const rows = (await env.rows({ service, date })).sort(byDateTimeService);
      if (put.status === 200) {
        wins.put += 1;
        assert.equal(put.data.success, true);
        assert.equal(put.data.appointment.id, id);
        assert.equal(put.data.appointment.time, '14:00');
        assert.equal(typeof post.data?.error, 'string', 'refused customer gets { error }');
        assert.deepEqual(rows.map((r) => [r.id, r.time]), [[id, '14:00']], `round ${i}: only the moved appointment exists`);
      } else {
        wins.post += 1;
        postedEmails.push(postReq.email);
        assert.equal(typeof put.data?.error, 'string', 'refused admin gets { error }');
        assert.deepEqual(
          rows.map((r) => [r.id, r.time]),
          [[id, '09:00'], [post.data.appointmentId, postReq.time]].sort((a, b) => a[1].localeCompare(b[1])),
          `round ${i}: the appointment stayed where it was and the customer got the slot`,
        );
      }
      assert.deepEqual(findClashes(rows), [], `round ${i}: no double booking`);
    }
    t.diagnostic(`PUT vs POST: the admin won ${wins.put} times, the customer ${wins.post} times`);

    const logs = await env.logs();
    assert.deepEqual(tally(logs.map((l) => l.action)), {
      create: 30 + wins.post,
      ...(wins.put ? { edit: wins.put } : {}),
    }, 'one log entry per successful booking and edit, none for the refused ones');
    assert.equal(new Set(logs.filter((l) => l.action === 'create').map((l) => l.appointmentId)).size, 30 + wins.post, 'no duplicate "create" entries');
    assert.deepEqual(env.mail.messages.flatMap((m) => m.to).sort(), [...postedEmails].sort(), 'one confirmation per successful booking');
    assert.equal(await env.lockCount(), 0);
  });

  test('an admin PUT next to a customer POST exactly 60 minutes away: both succeed', T, async () => {
    await env.reset();
    for (let i = 0; i < 6; i += 1) {
      const service = SERVICES[i % 3];
      const date = day(5 + i);
      const seed = await visitor.post('/api/appointments', bookingReq({ service, date, time: '09:00' }));
      assert.equal(seed.status, 201);
      const [put, post] = await fire([
        () => admin.put(`/api/appointments/${seed.data.appointmentId}`, { time: '14:00' }),
        () => visitor.post('/api/appointments', bookingReq({ service, date, time: i % 2 ? '15:00' : '13:00' })),
      ]);
      assert.equal(put.status, 200, `round ${i}: admin move`);
      assert.equal(post.status, 201, `round ${i}: customer booking 60 minutes away`);
      assert.deepEqual(findClashes(await env.rows({ service, date })), []);
    }
  });

  test('two admin PUTs moving two different appointments into the same slot at once: exactly one succeeds', T, async () => {
    await env.reset();
    let edits = 0;
    for (let i = 0; i < 20; i += 1) {
      const date = day(5 + i);
      const variant = i % 4;
      const service = SERVICES[Math.floor(i / 4) % 3];
      // 0: same target   1: targets 45 minutes apart   2: both change service into one slot
      // 3: control - different services may share the target, so both succeed
      const setup = [
        { p: { service, time: '09:00' }, q: { service, time: '11:00' }, pMove: { time: '15:00' }, qMove: { time: '15:00' }, both: false },
        { p: { service, time: '09:00' }, q: { service, time: '11:00' }, pMove: { time: '15:00' }, qMove: { time: '15:45' }, both: false },
        { p: { service: 'Web Design', time: '09:00' }, q: { service: 'Development', time: '09:00' }, pMove: { service: 'SEO' }, qMove: { service: 'SEO' }, both: false },
        { p: { service: 'Web Design', time: '09:00' }, q: { service: 'Development', time: '11:00' }, pMove: { time: '15:00' }, qMove: { time: '15:00' }, both: true },
      ][variant];

      const p = await visitor.post('/api/appointments', bookingReq({ ...setup.p, date }));
      const q = await visitor.post('/api/appointments', bookingReq({ ...setup.q, date }));
      assert.equal(p.status, 201);
      assert.equal(q.status, 201);
      const [pid, qid] = [p.data.appointmentId, q.data.appointmentId];

      const pCall = () => admin.put(`/api/appointments/${pid}`, setup.pMove);
      const qCall = () => admin.put(`/api/appointments/${qid}`, setup.qMove);
      const [pRes, qRes] = i % 2 === 0 ? await fire([pCall, qCall]) : (await fire([qCall, pCall])).reverse();
      const statuses = [pRes.status, qRes.status].sort();
      const rows = await env.rows({ date });
      const rowOf = (id) => rows.find((r) => r.id === id);
      const where = `round ${i} (variant ${variant})`;

      if (setup.both) {
        assert.deepEqual(statuses, [200, 200], `${where}: different services may share a time`);
        edits += 2;
      } else {
        assert.deepEqual(statuses, [200, 409], `${where}: exactly one of the two moves succeeds`);
        edits += 1;
        const [winner, loser] = pRes.status === 200
          ? [{ id: pid, was: setup.p, move: setup.pMove, res: pRes }, { id: qid, was: setup.q, res: qRes }]
          : [{ id: qid, was: setup.q, move: setup.qMove, res: qRes }, { id: pid, was: setup.p, res: pRes }];
        const expectedWinner = { ...winner.was, ...winner.move };
        assert.deepEqual(
          { service: rowOf(winner.id).service, time: rowOf(winner.id).time },
          expectedWinner,
          `${where}: the winner moved`,
        );
        assert.equal(winner.res.data.appointment.id, winner.id);
        assert.deepEqual(
          { service: rowOf(loser.id).service, time: rowOf(loser.id).time },
          loser.was,
          `${where}: the loser stayed where it was`,
        );
        assert.equal(typeof loser.res.data?.error, 'string', `${where}: the loser gets { error }`);
      }
      assert.equal(rows.length, 2, `${where}: both appointments still exist`);
      assert.deepEqual(findClashes(rows), [], `${where}: no double booking`);
    }
    const logs = await env.logs();
    assert.deepEqual(tally(logs.map((l) => l.action)), { create: 40, edit: edits }, 'one "edit" entry per successful move only');
    assert.equal(await env.lockCount(), 0);
  });

  test('two admins swapping two appointments at the same instant never produce a double booking', T, async () => {
    await env.reset();
    for (let i = 0; i < 10; i += 1) {
      const date = day(5 + i);
      const a = await visitor.post('/api/appointments', bookingReq({ service: 'SEO', date, time: '10:00' }));
      const b = await visitor.post('/api/appointments', bookingReq({ service: 'SEO', date, time: '10:45' }));
      assert.equal(a.status, 201);
      assert.equal(b.status, 409, 'setup: 45 minutes apart is refused');
      const c = await visitor.post('/api/appointments', bookingReq({ service: 'SEO', date, time: '11:00' }));
      assert.equal(c.status, 201);
      // Each one is moved onto the other one's time.
      const results = await fire([
        () => admin.put(`/api/appointments/${a.data.appointmentId}`, { time: '11:00' }),
        () => admin.put(`/api/appointments/${c.data.appointmentId}`, { time: '10:00' }),
      ]);
      for (const res of results) assert.ok([200, 409].includes(res.status), `swap answered ${res.status}`);
      const rows = await env.rows({ date });
      assert.equal(rows.length, 2, 'both appointments still exist');
      assert.deepEqual(findClashes(rows), [], `round ${i}: no double booking after a simultaneous swap`);
      assert.deepEqual(rows.map((r) => r.time).sort(), ['10:00', '11:00']);
    }
  });

  test('20 simultaneous moves of one appointment: it never clashes with itself, but still respects its neighbour', T, async () => {
    await env.reset();
    const date = day(12);
    const mine = await visitor.post('/api/appointments', bookingReq({ service: 'Development', date, time: '12:00' }));
    const neighbour = await visitor.post('/api/appointments', bookingReq({ service: 'Development', date, time: '14:00' }));
    assert.equal(mine.status, 201);
    assert.equal(neighbour.status, 201);
    const id = mine.data.appointmentId;

    // 11:00 .. 13:45 in 15-minute steps, twice over. Up to 13:00 is free (13:00 is exactly
    // 60 minutes before the neighbour); 13:15, 13:30 and 13:45 are too close to it.
    const targets = [];
    for (let m = 11 * 60; m <= 13 * 60 + 45; m += 15) targets.push(hhmm(m));
    const moves = shuffle([...targets, ...targets.slice(0, 20 - targets.length)], prng(20_001));
    assert.equal(moves.length, 20);
    const results = await fire(moves.map((time) => () => admin.put(`/api/appointments/${id}`, { time }).then((res) => ({ time, res }))));

    const applied = [];
    for (const { time, res } of results) {
      const tooClose = Math.abs(absMinutes(date, time) - absMinutes(date, '14:00')) < 60;
      assert.equal(res.status, tooClose ? 409 : 200, `move to ${time}`);
      if (res.status === 200) {
        assert.equal(res.data.appointment.id, id);
        assert.equal(res.data.appointment.time, time, 'the answer shows the time that was asked for');
        applied.push(time);
      }
    }
    const rows = await env.rows({ date });
    assert.equal(rows.length, 2);
    const row = rows.find((r) => r.id === id);
    assert.ok(applied.includes(row.time), `final time ${row.time} is one of the accepted moves`);
    assert.deepEqual(findClashes(rows), []);
    assert.equal(rows.find((r) => r.id === neighbour.data.appointmentId).time, '14:00', 'the neighbour was not touched');
    const logs = await env.logs();
    assert.equal(logs.filter((l) => l.action === 'edit').length, applied.length, 'one "edit" entry per successful move');
    assert.ok(logs.filter((l) => l.action === 'edit').every((l) => l.appointmentId === id));
  });

  test('simultaneous edits of different fields of one appointment are all kept (no lost update)', T, async () => {
    await env.reset();
    for (let i = 0; i < 10; i += 1) {
      const date = day(5 + i);
      const seed = await visitor.post('/api/appointments', bookingReq({ service: 'Web Design', date, time: '09:00' }));
      assert.equal(seed.status, 201);
      const id = seed.data.appointmentId;
      const changes = shuffle([
        { name: `Renamed ${i}` },
        { email: `renamed${i}@example.test` },
        { time: '16:30' },
        { service: 'SEO' },
      ], prng(i + 1));
      const results = await fire(changes.map((body) => () => admin.put(`/api/appointments/${id}`, body)));
      assert.deepEqual(results.map((r) => r.status), [200, 200, 200, 200], `round ${i}`);
      const [row] = await env.rows({ date });
      assert.deepEqual(
        { name: row.name, email: row.email, service: row.service, date: row.date, time: row.time },
        { name: `Renamed ${i}`, email: `renamed${i}@example.test`, service: 'SEO', date, time: '16:30' },
        `round ${i}: every change survived`,
      );
    }
    const logs = await env.logs();
    assert.deepEqual(tally(logs.map((l) => l.action)), { create: 10, edit: 40 });
  });

  test('50 simultaneous DELETEs of one appointment: exactly one 200, 49 x 404, one "delete" log entry', T, async () => {
    await env.reset();
    const date = day(13);
    const keep = await visitor.post('/api/appointments', bookingReq({ service: 'SEO', date, time: '08:00' }));
    const doomed = await visitor.post('/api/appointments', bookingReq({ service: 'SEO', date, time: '10:00' }));
    assert.equal(keep.status, 201);
    assert.equal(doomed.status, 201);
    const id = doomed.data.appointmentId;

    const results = await fire(Array.from({ length: 50 }, () => () => admin.del(`/api/appointments/${id}`)));
    assert.deepEqual(tally(results.map((r) => r.status)), { 200: 1, 404: 49 });
    assert.deepEqual(results.find((r) => r.status === 200).data, { success: true });
    for (const r of results.filter((x) => x.status === 404)) assert.equal(typeof r.data?.error, 'string', '404 carries { error }');

    const rows = await env.rows();
    assert.deepEqual(rows.map((r) => r.id), [keep.data.appointmentId], 'only the other appointment is left');
    const logs = await env.logs();
    assert.equal(logs.filter((l) => l.action === 'delete').length, 1, 'exactly one "delete" log entry');
    assert.equal(logs.find((l) => l.action === 'delete').appointmentId, id);
    assert.deepEqual(tally(logs.map((l) => l.action)), { create: 2, delete: 1 });

    // The slot is free again, for exactly one of 20 simultaneous new customers.
    env.mail.clear();
    const again = await fireBookings([visitor], Array.from({ length: 20 }, () => bookingReq({ service: 'SEO', date, time: '10:00' })));
    assert.deepEqual(tally(again.map((r) => r.res.status)), { 201: 1, 409: 19 });
    assert.equal(await env.lockCount(), 0);
  });

  test('simultaneous edit and delete of one appointment, 30 times: a consistent end state, never a resurrected row', T, async (t) => {
    await env.reset();
    const outcomes = { editedThenDeleted: 0, deletedFirst: 0 };
    const expected = new Map(); // id -> the actions its log must show, in order
    for (let i = 0; i < 30; i += 1) {
      const date = day(5 + i);
      const seed = await visitor.post('/api/appointments', bookingReq({ service: SERVICES[i % 3], date, time: '09:00' }));
      assert.equal(seed.status, 201);
      const id = seed.data.appointmentId;
      // Rename, move, or change everything.
      const body = [{ name: `Edited ${i}` }, { time: '16:00' }, { name: `Edited ${i}`, email: `edited${i}@example.test`, date, time: '17:15' }][Math.floor(i / 2) % 3];
      const putCall = () => admin.put(`/api/appointments/${id}`, body);
      const delCall = () => admin.del(`/api/appointments/${id}`);
      const [put, del] = i % 2 === 0 ? await fire([putCall, delCall]) : (await fire([delCall, putCall])).reverse();

      assert.equal(del.status, 200, `round ${i}: the delete succeeds`);
      assert.ok(put.status === 200 || put.status === 404, `round ${i}: the edit answered ${put.status} (expected 200 or 404)`);
      if (put.status === 200) {
        outcomes.editedThenDeleted += 1;
        assert.equal(put.data.appointment.id, id);
        expected.set(id, ['create', 'edit', 'delete']);
      } else {
        outcomes.deletedFirst += 1;
        assert.equal(typeof put.data?.error, 'string');
        expected.set(id, ['create', 'delete']);
      }
      assert.deepEqual(await env.rows({ date }), [], `round ${i}: the appointment is gone`);
    }
    t.diagnostic(`edit vs delete: edited-then-deleted ${outcomes.editedThenDeleted} times, deleted-first ${outcomes.deletedFirst} times`);

    await sleep(100);
    assert.deepEqual(await env.rows(), [], 'no row came back');
    assert.deepEqual((await admin.get('/api/appointments')).data, []);
    assert.deepEqual((await visitor.get('/api/public-appointments')).data, []);

    // Logs come newest first; read them oldest first per appointment.
    const logs = (await env.logs()).reverse();
    for (const [id, actions] of expected) {
      assert.deepEqual(logs.filter((l) => l.appointmentId === id).map((l) => l.action), actions, `log of ${id}`);
    }
    assert.equal(logs.length, [...expected.values()].reduce((n, a) => n + a.length, 0), 'no other log entries');
    assert.equal(await env.lockCount(), 0);
  });
});

// ===========================================================================
// The lock that several servers share
// ===========================================================================

// A TCP relay between one server and MongoDB. It can fall silent at the moment a save is on
// its way: the schedule lock is taken, the time was found free, and the write has left the
// server. Nothing is lost while it is silent. Everything arrives when it is released, even if
// the server has given up or died in the meantime, as can happen on a real network. Connections
// opened after the silence began can be let through earlier than the old ones.
async function startMongoRelay(targetPort) {
  const links = new Set();
  const commands = []; // what MongoDB has answered so far, such as "find appointments"
  let silent = false;
  let hold = null; // called with every command on its way to MongoDB
  let onHeartbeat = null;
  let lastHeartbeat = 0;
  let saving = null; // the connection that carries the held command
  // In MongoDB's wire format a command starts, after 26 bytes, with its name, a 4-byte length
  // and the name of the collection.
  const commandIn = (data) => /^[^]{26}(\w+)\0[^]{4}(\w+)\0/.exec(data.toString('latin1'))?.slice(1).join(' ');
  const isSave = (command) => ['insert appointments', 'update appointments', 'findAndModify appointments'].includes(command);
  const letThrough = (link) => {
    link.held = false;
    for (const part of link.toMongo.splice(0)) link.mongo.write(part);
    for (const part of link.toApp.splice(0)) link.app.write(part);
  };

  const server = net.createServer((app) => {
    const mongo = net.connect(targetPort, '127.0.0.1');
    const link = { app, mongo, held: silent, old: false, toMongo: [], toApp: [], asked: null };
    links.add(link);
    app.on('data', (data) => {
      link.asked = commandIn(data) ?? 'something else';
      hold?.(link);
      if (link.held) link.toMongo.push(data); else mongo.write(data);
    });
    mongo.on('data', (data) => {
      if (link.asked) commands.push(link.asked);
      else { // MongoDB speaks without being asked
        link.heartbeats = true;
        lastHeartbeat = performance.now();
        onHeartbeat?.();
      }
      link.asked = null;
      if (link.held) link.toApp.push(data); else app.write(data);
    });
    app.on('close', () => { if (!link.held && link !== saving) mongo.destroy(); });
    mongo.on('close', () => { links.delete(link); app.destroy(); });
    for (const socket of [app, mongo]) socket.on('error', () => socket.destroy());
  });
  await new Promise((resolve, reject) => {
    server.once('error', reject);
    server.listen(0, '127.0.0.1', resolve);
  });

  const relay = {
    port: server.address().port,
    commands,
    goSilent() {
      silent = true;
      for (const link of links) link.held = link.old = true;
    },
    // Resolves when a save has got as far as described above. Only its own connection is held,
    // or with `everything` all of them, so that the server cannot renew its lock either.
    // Another kind of command can be held in the same way.
    holdNextSave: ({ everything = false, matches = isSave } = {}) => new Promise((resolve, reject) => {
      const timer = setTimeout(() => reject(new Error('no such command reached the relay')), 10_000);
      hold = (link) => {
        if (!matches(link.asked)) return;
        clearTimeout(timer);
        hold = null;
        saving = link;
        link.held = true;
        if (everything) relay.goSilent();
        resolve();
      };
    }),
    // The server hears from MongoDB every 2 seconds and gives a connection up when it has heard
    // nothing for 6. Resolves when the next of these signs of life comes by.
    heartbeat: () => new Promise((resolve) => { onHeartbeat = resolve; }),
    sinceHeartbeat: () => performance.now() - lastHeartbeat,
    // Only the signs of life stay away; everything else works.
    silenceHeartbeats() { for (const link of links) if (link.heartbeats) link.held = true; },
    // The server's side of the connection that carries the held save is reset. The save itself
    // is still on its way and arrives with release().
    cutSave() { saving.app.resetAndDestroy(); },
    // Connections opened since the silence began work. The old ones stay silent.
    letNewConnectionsThrough() {
      silent = false;
      for (const link of links) if (!link.old) letThrough(link);
    },
    // Lets everything continue. Resolves when the database has answered the held command.
    async release() {
      silent = false;
      const answered = new Promise((resolve) => { saving.mongo.once('data', resolve); });
      for (const link of links) letThrough(link);
      await answered;
      saving = null;
      for (const link of links) if (link.app.destroyed) link.mongo.destroy();
    },
    stop: () => new Promise((resolve) => {
      for (const { app, mongo } of links) { app.destroy(); mongo.destroy(); }
      server.close(resolve);
    }),
  };
  return relay;
}

// Settings for a server whose clock is wrong by `ms` (ahead when positive).
const clockOffBy = (ms) => ({
  NODE_OPTIONS: `--import=data:text/javascript,${encodeURIComponent(`
    globalThis.Date = new Proxy(Date, {
      construct: (RealDate, args) => (args.length ? new RealDate(...args) : new RealDate(RealDate.now() + ${ms})),
      get: (RealDate, key) => (key === 'now' ? () => RealDate.now() + ${ms} : Reflect.get(RealDate, key)),
    });`)}`,
});

// A request that finds the schedule held gives up after about 10 seconds.
function assertWaitedTenSeconds(ms, what) {
  assert.ok(ms >= 9000 && ms <= 11_500, `${what} was answered after ${Math.round(ms)} ms (expected about 10 s)`);
}

// Not more than this many at once: some of these tests need a computer that answers in time.
describe('the schedule lock shared by all servers', { concurrency: 14 }, () => {
  let mongo;
  before(async () => { mongo = await startMongo(); });
  after(async () => { await mongo?.stop(); });

  // Servers of its own for one test, on a database of its own. Stopped when the test ends.
  async function startCluster(t, name, servers, serverEnv = {}) {
    const mongoUri = mongo.uri(`lock_${name}`);
    const mail = await startMailSink();
    const db = await mongoose.createConnection(mongoUri).asPromise();
    const running = [];
    const relays = [];
    t.after(async () => {
      await Promise.all(running.map((app) => app.stop()));
      await Promise.all(relays.map((relay) => relay.stop()));
      await db.close();
      await mail.stop();
    });
    const start = async (uri, extra) => {
      const app = await startApp({ mongoUri: uri, smtpPort: mail.port, env: extra });
      running.push(app);
      return app;
    };
    const apps = await Promise.all(Array.from({ length: servers }, () => start(mongoUri, serverEnv)));
    const env = makeEnv({ apps, mail, db });
    await env.loginAdmins();
    return {
      env,
      // One more server on the same database, reached through a relay the test controls.
      async startThroughRelay(extra = {}) {
        const { port } = new URL(mongoUri);
        const relay = await startMongoRelay(Number(port));
        relays.push(relay);
        const app = await start(mongoUri.replace(`:${port}/`, `:${relay.port}/`), extra);
        // Let the reminder check at the start look at the schedule first, so that every command
        // in the list from here on belongs to a request of the test.
        assert.ok(await waitUntil(() => relay.commands.includes('find appointments'), 5000), 'the first reminder check ran');
        relay.commands.length = 0;
        return { relay, app };
      },
    };
  }
  async function oneServer(t) {
    const { env } = await startCluster(t, t.name.replace(/\W+/g, '_').slice(0, 30), 1);
    return { env, visitor: env.visitors[0], admin: env.admins[0] };
  }

  // -------------------------------------------------------------------------
  // The holder is another server that is alive.
  // -------------------------------------------------------------------------
  test('a live foreign lock makes a booking wait about 10 s and answer 503 without storing anything; bookings work again once it is gone', T, async (t) => {
    const { env, visitor, admin } = await oneServer(t);
    const locks = env.col('locks');
    const date = day(15);
    const existing = await visitor.post('/api/appointments', bookingReq({ service: 'Development', date, time: '09:00' }));
    assert.equal(existing.status, 201);
    env.mail.clear();
    const rowsBefore = await env.rows();
    const logsBefore = await env.logs();

    await locks.insertOne({ _id: 'schedule', owner: 'another-server', expiresAt: new Date(Date.now() + 30_000) });
    const blockedReq = bookingReq({ service: 'Development', date, time: '15:00' });
    const pending = timed(() => visitor.post('/api/appointments', blockedReq));

    // While it waits, everything that only reads keeps answering promptly.
    await sleep(300);
    const reads = await Promise.all([
      timed(() => visitor.get('/api/health')),
      timed(() => visitor.get('/api/config')),
      timed(() => visitor.get('/api/public-appointments')),
      timed(() => admin.get('/api/appointments')),
      timed(() => admin.get('/api/logs')),
      timed(() => visitor.get('/api/session')),
      timed(() => visitor.post('/api/appointments', { name: '', email: 'nobody', service: 'x', date: 'y', time: 'z' })),
    ]);
    assert.deepEqual(reads.map((r) => r.res.status), [200, 200, 200, 200, 200, 200, 400], 'reads and validation are not held up by the lock');
    assert.ok(reads.every((r) => r.ms < 3000), `reads took ${reads.map((r) => Math.round(r.ms)).join(', ')} ms`);

    const { res, ms } = await pending;
    t.diagnostic(`booking under a live foreign lock: ${res.status} after ${Math.round(ms)} ms`);
    assert.equal(res.status, 503, `expected 503, got ${res.status}: ${res.text.slice(0, 200)}`);
    assert.equal(typeof res.data?.error, 'string', '503 carries { error }');
    assert.deepEqual(Object.keys(res.data), ['error']);
    assert.ok(!/at \w+ \(|node_modules|[A-Z]:\\|\.js:\d+/.test(res.text), 'no stack trace or file path in the answer');
    assertWaitedTenSeconds(ms, 'the booking');

    assert.deepEqual(await env.rows(), rowsBefore, 'nothing was stored');
    assert.deepEqual(await env.logs(), logsBefore, 'nothing was logged');
    assert.equal(env.mail.messages.length, 0, 'no email was sent');
    const lock = await locks.findOne({ _id: 'schedule' });
    assert.equal(lock?.owner, 'another-server', "the other server's live lock was left alone");

    await locks.deleteOne({ _id: 'schedule' });
    const retry = await timed(() => visitor.post('/api/appointments', blockedReq));
    assert.equal(retry.res.status, 201, 'the same booking works once the lock is gone');
    assert.ok(retry.ms < 5000);
    assert.equal(retry.res.data.emailSent, true);
    assert.equal((await env.rows()).length, 2);
    assert.equal(await env.lockCount(), 0);
    env.assertHealthyProcesses();
  });

  test('four requests queued behind a held lock are all answered within about 11 s, not one after the other', T, async (t) => {
    const cluster = await startCluster(t, 'queued', 2);
    const { env } = cluster;
    const [a, b] = env.visitors;
    const adminB = env.admins[1];
    const date = day(15);
    const toMove = await a.post('/api/appointments', bookingReq({ service: 'SEO', date, time: '08:00' }));
    const toDelete = await a.post('/api/appointments', bookingReq({ service: 'SEO', date, time: '10:00' }));
    assert.deepEqual([toMove.status, toDelete.status], [201, 201]);
    env.mail.clear();
    const rowsBefore = await env.rows();
    const logsBefore = await env.logs();

    await env.col('locks').insertOne({ _id: 'schedule', owner: 'another-server', expiresAt: new Date(Date.now() + 60_000) });
    // Four bookings for four free slots on one server; an edit and a delete on the other.
    const reqs = ['12:00', '14:00', '16:00', '18:00'].map((time) => bookingReq({ service: 'Development', date, time }));
    const lateReq = bookingReq({ service: 'Web Design', date, time: '12:00' });
    const [queued, late] = await Promise.all([
      fire([
        ...reqs.map((req) => () => timed(() => a.post('/api/appointments', req))),
        () => timed(() => adminB.put(`/api/appointments/${toMove.data.appointmentId}`, { time: '20:00' })),
        () => timed(() => adminB.del(`/api/appointments/${toDelete.data.appointmentId}`)),
      ]),
      // A fifth visitor joins the queue 2 seconds later: the wait counts from their own arrival.
      sleep(2000).then(() => timed(() => a.post('/api/appointments', lateReq))),
    ]);
    t.diagnostic(`queued behind a held lock: ${[...queued, late].map((q) => `${q.res.status} after ${Math.round(q.ms)} ms`).join(', ')}`);
    const what = ['booking 1', 'booking 2', 'booking 3', 'booking 4', 'the edit', 'the delete', 'the late booking'];
    [...queued, late].forEach(({ res, ms }, i) => {
      assert.equal(res.status, 503, `${what[i]}: ${res.text.slice(0, 160)}`);
      assert.deepEqual(Object.keys(res.data), ['error'], `${what[i]}: carries { error }`);
      assertWaitedTenSeconds(ms, what[i]);
    });
    assert.deepEqual(await env.rows(), rowsBefore, 'nothing was booked, moved or deleted');
    assert.deepEqual(await env.logs(), logsBefore, 'nothing was logged');
    assert.equal(env.mail.messages.length, 0, 'no email was sent');
    assert.equal((await env.col('locks').findOne({ _id: 'schedule' }))?.owner, 'another-server', "the other server's live lock was left alone");

    // Nothing of the queue lingers: once the lock is free the same requests go straight through.
    await env.col('locks').deleteOne({ _id: 'schedule' });
    const retried = await fire([...reqs, lateReq].map((req) => () => timed(() => a.post('/api/appointments', req))));
    assert.deepEqual(retried.map((r) => r.res.status), [201, 201, 201, 201, 201]);
    assert.ok(retried.every((r) => r.ms < 3000), `they took ${retried.map((r) => Math.round(r.ms)).join(', ')} ms`);
    assert.equal((await b.get('/api/public-appointments')).data.length, 7);
    assert.equal(await env.lockCount(), 0);
    env.assertHealthyProcesses();
  });

  test('a server that is alive but slow keeps its lock, and a save that comes too late is refused: the slot is never given away twice', T, async (t) => {
    const cluster = await startCluster(t, 'slow_holder', 1);
    const { env } = cluster;
    const [b] = env.visitors;
    const { app: slowApp, relay } = await cluster.startThroughRelay();
    const slot = { service: 'Web Design', date: day(18), time: '10:00' };

    // The slow server takes the lock, finds the slot free, and then its write gets stuck.
    const reached = relay.holdNextSave();
    const slow = timed(() => client(slowApp.baseUrl).post('/api/appointments', bookingReq(slot, 'slow')));
    await reached;
    const first = await env.col('locks').findOne({ _id: 'schedule' });
    assert.ok(first, 'the slow server holds the lock');

    const rivals = fire([
      () => timed(() => b.post('/api/appointments', bookingReq(slot, 'rival'))),
      () => timed(() => b.post('/api/appointments', bookingReq({ ...slot, time: '10:45' }, 'rival'))),
      () => timed(() => b.post('/api/appointments', bookingReq({ ...slot, time: '13:00' }, 'neighbour'))),
    ]);
    await sleep(4500); // less than socketTimeoutMS
    const still = await env.col('locks').findOne({ _id: 'schedule' });
    assert.equal(still?.owner, first.owner, 'after 4.5 s the lock still belongs to the slow server');
    assert.ok(still.expiresAt.getTime() > first.expiresAt.getTime(), 'because it was renewed');
    assert.deepEqual(await env.rows(), [], 'nobody got in between');
    await relay.release();

    const [mine, others] = await Promise.all([slow, rivals]);
    // The database only accepts a save that arrives before the lock could have run out.
    assert.equal(mine.res.status, 503, `the save that got stuck for 4.5 s is refused: ${mine.res.text}`);
    assert.deepEqual(others.map((r) => r.res.status).slice(0, 2).sort(), [201, 409], 'one of the two clashing requests gets the slot');
    assert.equal(others[2].res.status, 201, 'the free slot is booked');
    const rows = await env.rows();
    assert.equal(rows.length, 2);
    assert.ok(!rows.some((r) => /slow/.test(JSON.stringify(r))), 'the refused booking was not stored');
    assert.deepEqual(findClashes(rows), []);
    assert.equal(await env.lockCount(), 0);
    env.assertHealthyProcesses();
  });

  // -------------------------------------------------------------------------
  // The holder's connection to the database falls silent while its save is on the way.
  // -------------------------------------------------------------------------
  // Two ways to take a time. Each returns the function that sends the request (for that time, or
  // for another one of the same service), and what the server answers when it works.
  const SAVES = {
    'a new booking': async (server, slot) => ({
      send: (to = slot) => server.post('/api/appointments', bookingReq(to, 'stalled')),
      success: 201,
    }),
    'moving an appointment': async (server, slot) => {
      const own = await server.post('/api/appointments', bookingReq({ ...slot, time: '20:00' }, 'stalled'));
      assert.equal(own.status, 201);
      assert.equal((await server.login()).status, 200);
      return { send: ({ date, time } = slot) => server.put(`/api/appointments/${own.data.appointmentId}`, { date, time }), success: 200 };
    },
  };
  for (const [what, prepare] of Object.entries(SAVES)) {
    test(`${what}: silence for longer than the lock lasts gives the time to another server, and the late save is refused`, T, async (t) => {
      const cluster = await startCluster(t, `silent_${what.length}`, 1);
      const { env } = cluster;
      const [other] = env.visitors;
      const { app, relay } = await cluster.startThroughRelay();
      const stalling = client(app.baseUrl);
      const slot = { service: 'SEO', date: day(24), time: '10:00' };
      const { send } = await prepare(stalling, slot);
      const rowsBefore = await env.rows();
      const logsBefore = await env.logs();
      env.mail.clear();

      const reached = relay.holdNextSave({ everything: true });
      const stalled = timed(send);
      await reached;
      const lock = await env.col('locks').findOne({ _id: 'schedule' });
      const rivalReq = bookingReq(slot, 'rival');
      const rival = await timed(() => other.post('/api/appointments', rivalReq));
      assert.equal(rival.res.status, 201, `the other server gets the time: ${rival.res.text}`);
      assert.ok(Date.now() >= lock.expiresAt.getTime(), 'but not before the lock has run out');

      await relay.release(); // the save arrives only now
      const { res, ms } = await stalled;
      t.diagnostic(`the other server booked after ${Math.round(rival.ms)} ms; the stalled request got ${res.status} after ${Math.round(ms)} ms`);
      assert.equal(res.status, 503, `the stalled request: ${res.text}`);
      assert.deepEqual(Object.keys(res.data), ['error']);

      const rows = await env.rows();
      assert.deepEqual(rows.filter((r) => r.email === rivalReq.email).map((r) => r.time), ['10:00']);
      assert.deepEqual(rows.filter((r) => r.email !== rivalReq.email), rowsBefore, 'the late save changed nothing');
      assert.equal((await env.logs()).length, logsBefore.length + 1, 'only the other booking was logged');
      assert.deepEqual(env.mail.messages.flatMap((m) => m.to), [rivalReq.email], 'and only that visitor got an email');

      // The server that was cut off carries on by itself.
      assert.equal((await patiently(() => send())).status, 409, 'it sees that the time is taken');
      assert.equal((await patiently(() => stalling.post('/api/appointments', bookingReq({ ...slot, time: '15:00' })))).status, 201);
      assert.equal(await env.lockCount(), 0);
      env.assertHealthyProcesses();
    });

    test(`${what}: silence for 3 seconds only delays it`, T, async (t) => {
      const cluster = await startCluster(t, `short_${what.length}`, 1);
      const { env } = cluster;
      const [other] = env.visitors;
      const { app, relay } = await cluster.startThroughRelay();
      const slot = { service: 'SEO', date: day(25), time: '10:00' };
      const { send, success } = await prepare(client(app.baseUrl), slot);

      await relay.heartbeat();
      const reached = relay.holdNextSave({ everything: true });
      const stalled = timed(send);
      await reached;
      const rival = other.post('/api/appointments', bookingReq(slot, 'rival'));
      await sleep(3000);
      await relay.release();
      const { res, ms } = await stalled;
      t.diagnostic(`answered ${res.status} after ${Math.round(ms)} ms`);
      assert.equal(res.status, success, `the delayed request: ${res.text}`);
      assert.equal((await rival).status, 409, 'the other server waited its turn and sees that the time is taken');
      const rows = await env.rows();
      assert.deepEqual(rows.map((r) => [r.email.replace(/\d.*/, ''), r.time]), [['stalled', '10:00']]);
      assert.equal(await env.lockCount(), 0);
      env.assertHealthyProcesses();
    });
  }

  // The server gives up soonest, about 4 seconds after the silence began, when the next sign of
  // life was just due. This sends the request so that the silence begins at that moment, with
  // the save on its way. Each attempt needs a time of its own.
  async function fallSilentAtTheWorstMoment(relay, send, nextSlot) {
    for (;;) {
      const slot = nextSlot();
      await relay.heartbeat();
      await sleep(1850);
      const reached = relay.holdNextSave({ everything: true });
      const answer = timed(() => send(slot));
      await reached;
      if (relay.sinceHeartbeat() >= 1800) return { slot, answer };
      // The computer was so busy that the sign of life came first. Then this was an easy moment.
      await relay.release();
      await answer;
    }
  }
  const slotsOnNewDays = () => {
    let n = 3;
    return () => { n += 1; return { service: 'SEO', date: day(n), time: '10:00' }; };
  };
  // Tries again for as long as the booking system is unavailable, as its message asks visitors to.
  async function patiently(send) {
    let res;
    await waitUntil(async () => { res = await send(); return res.status !== 503; }, 20_000, 50);
    return res;
  }
  function bookPatiently(visitor, slot) {
    const req = bookingReq(slot, 'rival');
    return patiently(() => visitor.post('/api/appointments', req));
  }
  // Who has the time now: "stalled", "rival", or both.
  const holdersOf = async (env, { date, time }) => (await env.rows({ date, time })).map((r) => r.email.replace(/\d.*/, ''));
  // Everybody in the schedule has one history entry and one confirmation, and nobody else has.
  async function assertNothingHalfDone(env) {
    const rows = await env.rows();
    const created = await env.col('logs').find({ action: 'create' }).toArray();
    assert.deepEqual(created.map((l) => String(l.appointmentId)).sort(), rows.map((r) => r.id).sort(), 'the history');
    assert.deepEqual(env.mail.messages.flatMap((m) => m.to).sort(), rows.map((r) => r.email).sort(), 'the emails');
    assert.ok(await waitUntil(async () => await env.lockCount() === 0, 8000), 'the lock is free');
  }

  for (const [what, prepare] of Object.entries(SAVES)) {
    for (const servers of ['one server', 'two servers']) {
      test(`${what}, ${servers}: new connections work again after 3.3 seconds, but the save arrives later: never a double booking`, T, async (t) => {
        const cluster = await startCluster(t, `late_${what.length}_${servers.length}`, servers === 'one server' ? 0 : 1);
        const { env } = cluster;
        const { app, relay } = await cluster.startThroughRelay();
        const stalling = client(app.baseUrl);
        const rival = env.visitors[0] ?? stalling;
        const nextSlot = slotsOnNewDays();
        const { send } = await prepare(stalling, nextSlot());

        for (const arrivesAfter of [4300, 4700]) {
          const { slot, answer } = await fallSilentAtTheWorstMoment(relay, send, nextSlot);
          const theirs = bookPatiently(rival, slot);
          await sleep(3300);
          relay.letNewConnectionsThrough();
          await sleep(arrivesAfter - 3300);
          await relay.release();
          const { res, ms } = await answer;
          const { status } = await theirs;
          t.diagnostic(`the save arrived after ${arrivesAfter} ms: it was answered ${res.status} after ${Math.round(ms)} ms, the rival ${status}`);
          assert.deepEqual(await holdersOf(env, slot), ['rival'], `who has the time when the save arrives after ${arrivesAfter} ms`);
          assert.deepEqual([res.status, status], [503, 201]);
          assert.ok(await waitUntil(async () => (await stalling.get('/api/health')).status === 200, 15_000, 50), 'the server finds the database again');
        }
        await assertNothingHalfDone(env);
        assert.deepEqual(findClashes(await env.rows()), []);
        assert.equal(app.exited(), null);
      });
    }

    test(`${what}: silence of 3.5, 4 and 4.5 seconds from the worst moment: the answer agrees with what is stored`, T, async (t) => {
      const cluster = await startCluster(t, `agrees_${what.length}`, 1);
      const { env } = cluster;
      const { app, relay } = await cluster.startThroughRelay();
      const stalling = client(app.baseUrl);
      const nextSlot = slotsOnNewDays();
      const { send, success } = await prepare(stalling, nextSlot());

      for (const silence of [3500, 4000, 4500]) {
        const { slot, answer } = await fallSilentAtTheWorstMoment(relay, send, nextSlot);
        const theirs = bookPatiently(env.visitors[0], slot);
        await sleep(silence);
        await relay.release();
        const { res, ms } = await answer;
        const { status } = await theirs;
        t.diagnostic(`${silence} ms of silence: answered ${res.status} after ${Math.round(ms)} ms, the rival ${status}`);
        assert.ok([success, 503].includes(res.status), res.text);
        const stored = res.status === success;
        assert.deepEqual(await holdersOf(env, slot), [stored ? 'stalled' : 'rival'], `who has the time after ${silence} ms of silence and the answer ${res.status}`);
        assert.equal(status, stored ? 409 : 201, 'the rival');
        assert.ok(await waitUntil(async () => (await stalling.get('/api/health')).status === 200, 15_000, 50), 'the server finds the database again');
      }
      await assertNothingHalfDone(env);
      assert.equal(app.exited(), null);
    });
  }

  test('only the connection of one save is stuck: that booking gets 503, and those behind it are booked', T, async (t) => {
    const cluster = await startCluster(t, 'one_stuck', 1);
    const { env } = cluster;
    const { app, relay } = await cluster.startThroughRelay();
    const visitor = client(app.baseUrl);
    const slot = { service: 'SEO', date: day(26), time: '10:00' };
    const reached = relay.holdNextSave();
    const stuck = timed(() => visitor.post('/api/appointments', bookingReq(slot, 'stuck')));
    await reached;
    const behind = await fire([
      ...['12:00', '14:00', '16:00'].map((time) => () => timed(() => visitor.post('/api/appointments', bookingReq({ ...slot, time }, 'behind')))),
      () => timed(() => env.visitors[0].post('/api/appointments', bookingReq(slot, 'rival'))),
    ]);
    const { res, ms } = await stuck;
    t.diagnostic(`the stuck booking: ${res.status} after ${Math.round(ms)} ms; behind it: ${behind.map((b) => `${b.res.status} after ${Math.round(b.ms)}`).join(', ')}`);
    assert.equal(res.status, 503, res.text);
    assert.deepEqual(behind.map((b) => b.res.status), [201, 201, 201, 201]);
    assert.ok(ms < 10_000, `the stuck booking was answered after ${Math.round(ms)} ms`);

    await relay.release(); // the save arrives only now
    assert.deepEqual(await holdersOf(env, slot), ['rival']);
    await assertNothingHalfDone(env);
    env.assertHealthyProcesses();
  });

  test('the server cuts its connections because the signs of life stay away, but a save still arrives later: never a double booking', T, async (t) => {
    const cluster = await startCluster(t, 'no_heartbeat', 1);
    const { env } = cluster;
    const { app, relay } = await cluster.startThroughRelay();
    const slot = { service: 'SEO', date: day(28), time: '10:00' };
    await relay.heartbeat();
    relay.silenceHeartbeats();
    await sleep(3800);
    const reached = relay.holdNextSave();
    const cut = timed(() => client(app.baseUrl).post('/api/appointments', bookingReq(slot, 'cut')));
    await reached;
    const sentAt = performance.now();
    const { res, ms } = await cut;
    assert.equal(res.status, 503, res.text);
    // The save arrives when the rival has been answered, or while the database still accepts it.
    const theirs = bookPatiently(env.visitors[0], slot);
    await Promise.race([theirs, sleep(Math.max(0, 3700 - (performance.now() - sentAt)))]);
    const arrivedAfter = performance.now() - sentAt;
    await relay.release();
    const { status } = await theirs;
    const holders = await holdersOf(env, slot);
    t.diagnostic(`cut after ${Math.round(ms)} ms, arrived after ${Math.round(arrivedAfter)}; the rival got ${status}, the time belongs to ${holders}`);
    assert.equal(holders.length, 1, `who has the time: ${holders}`);
    assert.equal(status, holders[0] === 'rival' ? 201 : 409);
    env.assertHealthyProcesses();
  });

  test('the connection of a save is cut, but the save still arrives a little later: never a double booking', T, async (t) => {
    await Promise.all([300, 1500, 3000].map(async (arrivesAfter) => {
      const cluster = await startCluster(t, `cut_${arrivesAfter}`, 1);
      const { env } = cluster;
      const { app, relay } = await cluster.startThroughRelay();
      const slot = { service: 'SEO', date: day(27), time: '10:00' };
      const reached = relay.holdNextSave();
      const cut = timed(() => client(app.baseUrl).post('/api/appointments', bookingReq(slot, 'cut')));
      await reached;
      relay.cutSave();
      const { res, ms } = await cut;
      assert.equal(res.status, 503, res.text);
      assert.ok(ms < 2500, `answered after ${Math.round(ms)} ms`);
      const theirs = bookPatiently(env.visitors[0], slot);
      await sleep(arrivesAfter);
      await relay.release();
      const { status } = await theirs;
      const holders = await holdersOf(env, slot);
      t.diagnostic(`arrived after ${arrivesAfter} ms: the rival got ${status}, the time belongs to ${holders}`);
      assert.equal(holders.length, 1, `who has the time: ${holders}`);
      assert.equal(status, holders[0] === 'rival' ? 201 : 409);
      env.assertHealthyProcesses();
    }));
  });

  // -------------------------------------------------------------------------
  // The servers disagree about what time it is.
  // -------------------------------------------------------------------------
  for (const [holderClock, rivalClock] of [[0, 8000], [-8000, 0]]) {
    test(`clocks 8 s apart (${holderClock} and ${rivalClock}): two servers never both get a contested time`, T, async (t) => {
      const cluster = await startCluster(t, `clocks_${rivalClock}`, 1, clockOffBy(rivalClock));
      const { env } = cluster;
      const [rival] = env.visitors;
      const { app, relay } = await cluster.startThroughRelay(clockOffBy(holderClock));
      const holder = client(app.baseUrl);
      const slot = { service: 'Development', date: day(26), time: '10:00' };

      // The other server has a second and a half to wrongly decide that the lock has run out.
      const reached = relay.holdNextSave();
      const mine = holder.post('/api/appointments', bookingReq(slot, 'holder'));
      await reached;
      const theirs = rival.post('/api/appointments', bookingReq(slot, 'rival'));
      await Promise.race([theirs, sleep(1500)]);
      await relay.release();
      assert.deepEqual([(await mine).status, (await theirs).status], [201, 409]);
      assert.deepEqual((await env.rows()).map((r) => r.email.replace(/\d.*/, '')), ['holder']);

      // The simulation is real: each server stamps what it stores with its own clock.
      const other = await rival.post('/api/appointments', bookingReq({ ...slot, time: '15:00' }, 'rival'));
      assert.equal(other.status, 201);
      const stored = await env.col('appointments').find().sort({ time: 1 }).toArray();
      const apart = stored[1].createdAt - stored[0].createdAt;
      assert.ok(apart > 7000, `the clocks of the two servers are apart (${apart} ms)`);

      await env.reset();
      const reqs = gridRequests({ service: 'Development', date: day(27), total: 160, rnd: prng(160_001) });
      const results = await fireBookings([holder, rival], reqs);
      const { accepted } = await auditBookingBurst(env, results, 'clocks apart');
      assertFullDayCount(accepted.length, 'clocks apart');
      env.assertHealthyProcesses();
    });
  }

  // -------------------------------------------------------------------------
  // The database goes away while bookings are waiting for their turn.
  // -------------------------------------------------------------------------
  // Everybody hears about it at the same time, instead of one after another.
  function assertAnsweredTogether(t, answers) {
    t.diagnostic(answers.map((x) => `${x.res.status} after ${Math.round(x.ms)} ms`).join(', '));
    assert.deepEqual(tally(answers.map((x) => x.res.status)), { 503: answers.length }, answers.map((x) => x.res.text).join(' | '));
    for (const { res } of answers) assert.deepEqual(Object.keys(res.data), ['error']);
    const at = answers.map((x) => x.ms);
    assert.ok(Math.max(...at) - Math.min(...at) < 1500, 'all of them at the same time');
    assert.ok(Math.max(...at) < 13_000, 'nobody waited much longer than 12 s');
  }
  const waitingReqs = (n) => Array.from({ length: n }, (_, i) => bookingReq({ service: 'SEO', date: day(28 + i), time: '10:00' }, 'waiting'));
  const count = (list, item) => list.filter((x) => x === item).length;

  test('six bookings waiting for the lock of another server are all answered at once when the database stops', T, async (t) => {
    const cluster = await startCluster(t, 'database_stops', 0);
    const { env } = cluster;
    const { app, relay } = await cluster.startThroughRelay();
    const visitor = client(app.baseUrl);
    await env.col('locks').insertOne({ _id: 'schedule', owner: 'another-server', expiresAt: new Date(Date.now() + 60_000) });

    const pending = fire(waitingReqs(6).map((req) => () => timed(() => visitor.post('/api/appointments', req))));
    // Each of them has seen the schedule, and after that the first has tried the lock a few times.
    const waiting = await waitUntil(() => count(relay.commands, 'find appointments') === 6
      && relay.commands.slice(relay.commands.lastIndexOf('find appointments')).filter((c) => c.endsWith(' locks')).length >= 6, 8000);
    assert.ok(waiting, 'the six bookings are waiting');
    await relay.stop(); // from now on every connection is refused
    assertAnsweredTogether(t, await pending);
    assert.deepEqual(await env.rows(), []);
  });

  // What the first booking is doing at that moment, and how often the bookings have looked at the
  // schedule by then: each of them once before it queues, and the first again when it has the lock.
  for (const [doing, looks, lastCommand] of [
    ['the last look at the schedule', 6, (relay) => ({ matches: (command) => command === 'find appointments' && relay.commands.includes('findAndModify locks') })],
    ['the save', 7, () => ({})],
  ]) {
    test(`a booking under way (${doing}) and five behind it are all answered at once when the database falls silent`, T, async (t) => {
      const cluster = await startCluster(t, `database_silent_${looks}`, 0);
      const { env } = cluster;
      const { app, relay } = await cluster.startThroughRelay();
      const visitor = client(app.baseUrl);

      const [first, ...others] = waitingReqs(6).map((req) => () => timed(() => visitor.post('/api/appointments', req)));
      const reached = relay.holdNextSave(lastCommand(relay));
      const underWay = first();
      await reached;
      const behind = fire(others);
      assert.ok(await waitUntil(() => count(relay.commands, 'find appointments') === looks, 8000), 'the others are waiting');
      assert.equal((await visitor.get('/api/public-appointments')).status, 200);
      relay.goSilent();
      assertAnsweredTogether(t, [await underWay, ...await behind]);

      await relay.release();
      assert.deepEqual(await env.rows(), [], 'what arrives in the end stores nothing');
      assert.equal((await patiently(() => visitor.post('/api/appointments', waitingReqs(1)[0]))).status, 201, 'the server finds the database again');
    });
  }

  // MongoDB tells whoever is waiting for it that it is shutting down. Test commands are switched
  // on in this database, so that it can be told to take its time: every request is then waiting
  // for certain when the shutdown begins.
  test('requests under way when MongoDB is shut down normally get 503, never 500', T, async (t) => {
    const ownMongo = await startMongo({ args: ['--setParameter', 'enableTestCommands=1'] });
    const mail = await startMailSink();
    const mongoUri = ownMongo.uri('shutdown');
    const db = await mongoose.createConnection(mongoUri).asPromise();
    let app;
    t.after(async () => {
      await app?.stop();
      await db.close();
      await mail.stop();
      await ownMongo.stop();
    });
    app = await startApp({ mongoUri, smtpPort: mail.port });
    const visitor = client(app.baseUrl);
    const admins = Array.from({ length: 3 }, () => client(app.baseUrl));
    for (const admin of admins) assert.equal((await admin.login()).status, 200);
    const booked = await visitor.post('/api/appointments', bookingReq({ service: 'SEO', date: day(5), time: '10:00' }));
    assert.equal(booked.status, 201);

    const mongoAdmin = db.getClient().db('admin');
    await mongoAdmin.command({
      configureFailPoint: 'failCommand',
      mode: 'alwaysOn',
      data: { failCommands: ['insert', 'delete', 'findAndModify'], blockConnection: true, blockTimeMS: 60_000 },
    });
    const address = `/api/appointments/${booked.data.appointmentId}`;
    const pending = fire([
      ...Array.from({ length: 3 }, () => () => client(app.baseUrl).login()),
      () => admins[0].post('/api/logout'),
      // These come after each other. The first is waiting for the schedule lock.
      ...['12:00', '14:00'].map((time) => () => visitor.post('/api/appointments', bookingReq({ service: 'SEO', date: day(6), time }))),
      () => admins[1].put(address, { time: '16:00' }),
      () => admins[2].del(address),
    ]);
    const waiting = await waitUntil(async () => {
      const { inprog } = await mongoAdmin.command({ currentOp: 1 });
      return inprog.filter((op) => op.command?.insert || op.command?.delete || op.command?.findAndModify).length === 5;
    }, 10_000);
    assert.ok(waiting, 'MongoDB is working on three logins, a logout and the schedule lock');

    await mongoAdmin.command({ shutdown: 1, force: true, timeoutSecs: 1 }).catch(() => {}); // it hangs up
    const answers = await pending;
    assert.deepEqual(answers.map((res) => res.status), Array(8).fill(503), answers.map((res) => res.text).join(' | '));
    for (const res of answers) assert.deepEqual(Object.keys(res.data), ['error']);
    const log = app.logs.join('');
    assert.match(log, /interrupted at shutdown/, 'MongoDB did say so');
    assert.doesNotMatch(log, /Unexpected error/);
    assert.equal(app.exited(), null);
  });

  // -------------------------------------------------------------------------
  // The holder is dead.
  // -------------------------------------------------------------------------
  test('a server that crashes while holding the lock: the others book again within about 6 s, without help', T, async (t) => {
    const cluster = await startCluster(t, 'crashed_holder', 2);
    const { env } = cluster;
    const [a, b] = env.visitors;
    const { app: doomed, relay } = await cluster.startThroughRelay();
    const slot = { service: 'Development', date: day(19), time: '10:00' };

    const reached = relay.holdNextSave();
    const lost = client(doomed.baseUrl).post('/api/appointments', bookingReq(slot, 'lost')).then((res) => res.status, () => 'no answer');
    await reached;
    const locks = env.col('locks');
    const taken = await locks.findOne({ _id: 'schedule' });
    assert.ok(taken, 'the doomed server holds the lock');
    // The worst moment to die is just after the lock was renewed for another 6 seconds.
    const renewed = await waitUntil(async () => (await locks.findOne({ _id: 'schedule' })).expiresAt > taken.expiresAt, 5000, 5);
    assert.ok(renewed, 'a living holder renews its lock');
    doomed.child.kill('SIGKILL');
    const killedAt = Date.now();
    assert.equal(await lost, 'no answer');
    const left = await locks.findOne({ _id: 'schedule' });
    assert.equal(left?.owner, taken.owner, 'the crash left the lock behind');
    assert.ok(left.expiresAt.getTime() - killedAt <= 6000, `it runs out ${left.expiresAt.getTime() - killedAt} ms after the crash`);

    // Visitors who arrive right after the crash, on both surviving servers.
    const answers = await fire([
      ...[a, b, a, b].map((visitor) => () => visitor.post('/api/appointments', bookingReq(slot, 'survivor'))),
      () => a.post('/api/appointments', bookingReq({ ...slot, time: '15:00' }, 'survivor')),
      () => b.post('/api/appointments', bookingReq({ ...slot, service: 'SEO' }, 'survivor')),
    ].map((call) => async () => ({ res: await call(), at: Date.now() })));
    const waited = answers.map((x) => x.at - killedAt);
    t.diagnostic(`after the crash: ${answers.map((x, i) => `${x.res.status} after ${waited[i]} ms`).join(', ')}`);
    assert.deepEqual(tally(answers.slice(0, 4).map((x) => x.res.status)), { 201: 1, 409: 3 }, 'the slot of the lost booking is free, for exactly one visitor');
    assert.deepEqual(answers.slice(4).map((x) => x.res.status), [201, 201], 'other slots can be booked');
    assert.ok(Math.max(...waited) < 7500, `everyone was answered within about 6 s of the crash (slowest ${Math.max(...waited)} ms)`);
    for (const { res, at } of answers) {
      if (res.status === 201) assert.ok(at >= left.expiresAt.getTime(), 'nobody books before the lock has run out: its holder might still be alive');
    }

    await relay.release(); // what the crashed server had sent arrives only now
    const rows = await env.rows();
    assert.equal(rows.length, 3);
    assert.ok(rows.every((r) => r.email.startsWith('survivor')), 'the unfinished booking of the crashed server is not stored');
    assert.deepEqual(findClashes(rows), []);
    assert.equal(await env.lockCount(), 0);
    env.assertHealthyProcesses();
  });

  test('a server whose clock was 5 minutes ahead crashes while holding the lock: it frees itself within about 6 s all the same', T, async (t) => {
    const cluster = await startCluster(t, 'crashed_ahead', 1);
    const { env } = cluster;
    const [survivor] = env.visitors;
    const { app: doomed, relay } = await cluster.startThroughRelay(clockOffBy(5 * 60_000));
    const slot = { service: 'SEO', date: day(19), time: '10:00' };

    const reached = relay.holdNextSave();
    const lost = client(doomed.baseUrl).post('/api/appointments', bookingReq(slot, 'lost')).then((res) => res.status, () => 'no answer');
    await reached;
    assert.equal(await env.lockCount(), 1, 'the doomed server holds the lock');
    doomed.child.kill('SIGKILL');
    const killedAt = Date.now();
    assert.equal(await lost, 'no answer');
    assert.equal(await env.lockCount(), 1, 'the crash left the lock behind');

    const answers = await fire([slot, { ...slot, time: '14:00' }]
      .map((wanted) => () => survivor.post('/api/appointments', bookingReq(wanted, 'survivor'))));
    const waited = Date.now() - killedAt;
    t.diagnostic(`after the crash: ${answers.map((res) => res.status).join(', ')} within ${waited} ms`);
    assert.deepEqual(answers.map((res) => res.status), [201, 201]);
    assert.ok(waited < 7500, `bookings worked again ${waited} ms after the crash`);

    await relay.release(); // what the crashed server had sent arrives only now
    assert.deepEqual((await env.rows()).map((r) => r.time).sort(), ['10:00', '14:00'], 'the lost booking is not stored');
    assert.equal(await env.lockCount(), 0);
    env.assertHealthyProcesses();
  });

  test('a stale lock left by a dead process does not block bookings, edits or deletes', T, async (t) => {
    const { env, visitor, admin } = await oneServer(t);
    const locks = env.col('locks');
    const date = day(14);
    const plantStaleLock = async () => {
      await locks.deleteMany({});
      await locks.insertOne({ _id: 'schedule', owner: 'dead', expiresAt: new Date(Date.now() - 60_000) });
    };

    await plantStaleLock();
    const booked = await timed(() => visitor.post('/api/appointments', bookingReq({ service: 'Web Design', date, time: '10:00' })));
    assert.equal(booked.res.status, 201, 'booking goes through despite the stale lock');
    assert.ok(booked.ms < 5000, `booking took ${Math.round(booked.ms)} ms`);
    assert.equal(await locks.countDocuments({ owner: 'dead' }), 0, 'the stale lock was cleared');
    assert.equal(await env.lockCount(), 0, 'and no lock is left behind');
    const id = booked.res.data.appointmentId;

    await plantStaleLock();
    const edited = await timed(() => admin.put(`/api/appointments/${id}`, { time: '11:30' }));
    assert.equal(edited.res.status, 200, 'edit goes through despite the stale lock');
    assert.ok(edited.ms < 5000);
    assert.equal(await env.lockCount(), 0);

    await plantStaleLock();
    const removed = await timed(() => admin.del(`/api/appointments/${id}`));
    assert.equal(removed.res.status, 200, 'delete goes through despite the stale lock');
    assert.ok(removed.ms < 5000);
    assert.equal(await env.lockCount(), 0);

    // A burst arriving over a stale lock still has exactly one winner.
    await env.reset();
    await plantStaleLock();
    const results = await fireBookings([visitor], Array.from({ length: 50 }, () => bookingReq({ service: 'SEO', date, time: '12:00' })));
    assert.deepEqual(tally(results.map((r) => r.res.status)), { 201: 1, 409: 49 });
    await auditBookingBurst(env, results, 'burst over a stale lock');
  });
});

// ===========================================================================
// Several server processes on one database
// ===========================================================================
describe('several server processes sharing one database', { concurrency: false }, () => {
  let mongo;
  let mail;
  let db;
  let mongoUri;
  let env;
  let a; // visitor talking to process A
  let b; // visitor talking to process B
  let adminA;
  let adminB;
  const extraApps = [];

  before(async () => {
    mongo = await startMongo();
    mail = await startMailSink();
    mongoUri = mongo.uri('appointments_cluster');
    const appA = await startApp({ mongoUri, smtpPort: mail.port });
    const appB = await startApp({ mongoUri, smtpPort: mail.port });
    db = await mongoose.createConnection(mongoUri).asPromise();
    env = makeEnv({ apps: [appA, appB], mail, db });
    await env.loginAdmins();
    [a, b] = env.visitors;
    [adminA, adminB] = env.admins;
  });
  after(async () => {
    for (const app of extraApps) await app.stop().catch(() => {});
    for (const app of env?.apps || []) await app.stop().catch(() => {});
    await db?.close().catch(() => {});
    await mail?.stop();
    await mongo?.stop();
  });

  test('100 + 100 simultaneous requests for one slot through two processes: exactly one winner', T, async (t) => {
    await env.reset();
    const date = day(3);
    const reqs = Array.from({ length: 200 }, () => bookingReq({ service: 'Web Design', date, time: '10:00' }));
    const results = await fireBookings([a, b], reqs);
    assert.deepEqual(tally(results.map((r) => r.res.status)), { 201: 1, 409: 199 });
    assert.deepEqual(tally(results.map((r) => r.proc)), { 0: 100, 1: 100 }, '100 requests went to each process');
    const { accepted } = await auditBookingBurst(env, results, 'two processes, one slot');
    assert.equal(accepted.length, 1);
    t.diagnostic(`the winner came through process ${'AB'[results.find((r) => r.res.status === 201).proc]}`);
  });

  test('100 + 100 simultaneous requests for overlapping slots through two processes: exactly one winner per clash group', T, async () => {
    await env.reset();
    const rnd = prng(200_002);
    const [d1, d2] = [day(4), day(5)];
    // Each group is four starts 15 minutes apart, so any two of them clash; the groups
    // themselves are at least 75 minutes apart. One group straddles midnight.
    const groups = [];
    for (let g = 0; g < 10; g += 1) {
      const base = 60 + g * 120; // 01:00, 03:00, ... 19:00
      groups.push([0, 15, 30, 45].map((off) => ({ date: d1, time: hhmm(base + off) })));
    }
    groups.push([{ date: d1, time: '23:30' }, { date: d1, time: '23:45' }, { date: d2, time: '00:00' }, { date: d2, time: '00:15' }]);

    const reqs = [];
    for (let i = 0; i < 200; i += 1) {
      const g = Math.floor(i / 2) % groups.length; // both processes get requests for every group
      reqs.push({ ...bookingReq({ service: 'Development', ...rnd.pick(groups[g]) }), group: g });
    }
    const groupOf = new Map(reqs.map((r) => [r.email, r.group]));
    const results = await fireBookings([a, b], reqs.map(({ group, ...req }) => req));
    const { accepted } = await auditBookingBurst(env, results, 'two processes, clash groups');

    const winnersPerGroup = tally(accepted.map((w) => groupOf.get(w.email)));
    assert.deepEqual(winnersPerGroup, Object.fromEntries(groups.map((_, g) => [g, 1])), 'exactly one winner in every clash group');
    assert.equal(accepted.length, groups.length);
    assert.equal(results.filter((r) => r.res.status === 409).length, 200 - groups.length);
  });

  test('150 + 150 simultaneous requests over a 15-minute grid through two processes: no clash, no needless refusal', T, async () => {
    await env.reset();
    const rnd = prng(300_002);
    const reqs = gridRequests({ service: 'SEO', date: day(6), total: 300, rnd });
    const results = await fireBookings([a, b], reqs);
    const { accepted } = await auditBookingBurst(env, results, 'two processes, grid');
    assertFullDayCount(accepted.length, 'two processes, grid');
  });

  test('200 + 200 simultaneous requests for three services through two processes: independent and consistent', T, async () => {
    await env.reset();
    const rnd = prng(400_002);
    const date = day(7);
    const reqs = shuffle([
      ...SERVICES.flatMap((service) => gridRequests({ service, date, total: 110, rnd })),
      ...Array.from({ length: 70 }, (_, i) => bookingReq({ service: SERVICES[i % 3], date: day(8), time: '12:00' })),
    ], rnd);
    assert.equal(reqs.length, 400);
    const results = await fireBookings([a, b], reqs);
    const { accepted } = await auditBookingBurst(env, results, 'two processes, three services');
    for (const service of SERVICES) {
      assertFullDayCount(accepted.filter((w) => w.service === service && w.date === date).length, service);
    }
    assert.deepEqual(
      accepted.filter((w) => w.date === day(8)).map((w) => w.service).sort(),
      [...SERVICES].sort(),
      'the shared noon slot was taken once per service',
    );
  });

  test('on the nights the clocks change, slots that are close on the clock or in real time still have one winner', T, async () => {
    await env.reset();
    // How far the business clock is ahead of UTC at noon, in minutes: it differs from the day before after a change.
    const offset = (date) => absMinutes(date, '12:00') - businessInstant(date, '12:00').getTime() / 60_000;
    const nights = [];
    for (let n = 3; n <= 363; n += 1) {
      const change = offset(day(n)) - offset(day(n - 1));
      // Forward: 01:59 is followed by 03:00, so 01:15 and 03:10 are only 55 minutes apart.
      if (change > 0) nights.push({ date: day(n), times: ['01:15', '01:30', '01:45', '03:00', '03:10'] });
      // Back: 01:00 to 01:59 happens twice, so 01:15 and 02:10 are 55 minutes apart on the clock but more in real time.
      if (change < 0) nights.push({ date: day(n), times: ['01:15', '01:30', '01:45', '02:00', '02:10'] });
    }
    assert.ok(nights.length >= 1, 'the clocks change at least once in the coming year');
    for (const { date, times } of nights) {
      const reqs = Array.from({ length: 60 }, (_, i) => bookingReq({ service: 'Development', date, time: times[i % times.length] }));
      const results = await fireBookings([a, b], reqs);
      assert.deepEqual(tally(results.map((r) => r.res.status)), { 201: 1, 409: 59 }, `${date}: ${times.join(', ')}`);
      const rows = await env.rows({ date });
      assert.deepEqual(rows.map((r) => r.id), [results.find((r) => r.res.status === 201).res.data.appointmentId], date);
    }
    assert.equal(await env.lockCount(), 0);
  });

  test('a stale lock is taken over by exactly one of two processes: 50 + 50 requests still have one winner', T, async () => {
    await env.reset();
    await env.col('locks').insertOne({ _id: 'schedule', owner: 'dead', expiresAt: new Date(Date.now() - 60_000) });
    const reqs = Array.from({ length: 100 }, () => bookingReq({ service: 'Web Design', date: day(9), time: '11:00' }));
    const results = await fireBookings([a, b], reqs);
    assert.deepEqual(tally(results.map((r) => r.res.status)), { 201: 1, 409: 99 });
    await auditBookingBurst(env, results, 'two processes over a stale lock');
  });

  test('an admin PUT on one process racing a customer POST on the other for the same slot, 20 times: never both', T, async (t) => {
    await env.reset();
    const wins = { put: 0, post: 0 };
    for (let i = 0; i < 20; i += 1) {
      const service = SERVICES[i % 3];
      const date = day(5 + i);
      const seed = await a.post('/api/appointments', bookingReq({ service, date, time: '09:00' }));
      assert.equal(seed.status, 201);
      const id = seed.data.appointmentId;
      const postReq = bookingReq({ service, date, time: ['14:00', '14:45', '13:30'][Math.floor(i / 3) % 3] });
      // Alternate which process serves the admin and which the customer.
      const admin = i % 2 === 0 ? adminA : adminB;
      const customer = i % 2 === 0 ? b : a;
      const [put, post] = await fire([
        () => admin.put(`/api/appointments/${id}`, { time: '14:00' }),
        () => customer.post('/api/appointments', postReq),
      ]);
      const outcome = `PUT ${put.status} / POST ${post.status}`;
      assert.ok(
        outcome === 'PUT 200 / POST 409' || outcome === 'PUT 409 / POST 201',
        `round ${i}: ${outcome}; expected exactly one of them to win`,
      );
      if (put.status === 200) wins.put += 1; else wins.post += 1;
      const rows = await env.rows({ service, date });
      assert.equal(rows.length, put.status === 200 ? 1 : 2, `round ${i}: rows`);
      assert.deepEqual(findClashes(rows), [], `round ${i}: no double booking`);
      assert.equal(rows.find((r) => r.id === id).time, put.status === 200 ? '14:00' : '09:00');
    }
    t.diagnostic(`PUT vs POST across processes: the admin won ${wins.put} times, the customer ${wins.post} times`);
    const logs = await env.logs();
    assert.deepEqual(tally(logs.map((l) => l.action)), { create: 20 + wins.post, ...(wins.put ? { edit: wins.put } : {}) });
    assert.equal(env.mail.messages.length, 20 + wins.post, 'one confirmation per successful booking');
    assert.equal(await env.lockCount(), 0);
  });

  test('two admins on different processes moving two appointments into one slot, 15 times: exactly one succeeds', T, async () => {
    await env.reset();
    for (let i = 0; i < 15; i += 1) {
      const service = SERVICES[i % 3];
      const date = day(5 + i);
      const p = await a.post('/api/appointments', bookingReq({ service, date, time: '08:00' }));
      const q = await b.post('/api/appointments', bookingReq({ service, date, time: '10:00' }));
      assert.equal(p.status, 201);
      assert.equal(q.status, 201);
      const results = await fire([
        () => adminA.put(`/api/appointments/${p.data.appointmentId}`, { time: '16:00' }),
        () => adminB.put(`/api/appointments/${q.data.appointmentId}`, { time: i % 2 ? '16:00' : '16:30' }),
      ]);
      assert.deepEqual(results.map((r) => r.status).sort(), [200, 409], `round ${i}`);
      const rows = await env.rows({ service, date });
      assert.equal(rows.length, 2);
      assert.deepEqual(findClashes(rows), [], `round ${i}: no double booking`);
    }
    const logs = await env.logs();
    assert.deepEqual(tally(logs.map((l) => l.action)), { create: 30, edit: 15 });
  });

  test('25 + 25 simultaneous DELETEs of one appointment through two processes: exactly one 200, one "delete" log entry', T, async () => {
    await env.reset();
    const seed = await a.post('/api/appointments', bookingReq({ service: 'SEO', date: day(10), time: '10:00' }));
    assert.equal(seed.status, 201);
    const id = seed.data.appointmentId;
    const results = await fire(Array.from({ length: 50 }, (_, i) => () => (i % 2 ? adminB : adminA).del(`/api/appointments/${id}`)));
    assert.deepEqual(tally(results.map((r) => r.status)), { 200: 1, 404: 49 });
    assert.deepEqual(await env.rows(), []);
    const logs = await env.logs();
    assert.deepEqual(tally(logs.map((l) => l.action)), { create: 1, delete: 1 });
    assert.equal(await env.lockCount(), 0);
  });

  test('an edit on one process racing a delete on the other, 20 times: consistent, never a resurrected row', T, async (t) => {
    await env.reset();
    const expected = new Map();
    let edited = 0;
    for (let i = 0; i < 20; i += 1) {
      const date = day(5 + i);
      const seed = await a.post('/api/appointments', bookingReq({ service: SERVICES[i % 3], date, time: '09:00' }));
      assert.equal(seed.status, 201);
      const id = seed.data.appointmentId;
      const editor = i % 2 === 0 ? adminA : adminB;
      const remover = i % 2 === 0 ? adminB : adminA;
      const [put, del] = await fire([
        () => editor.put(`/api/appointments/${id}`, i % 4 < 2 ? { name: `Edited ${i}` } : { time: '18:00' }),
        () => remover.del(`/api/appointments/${id}`),
      ]);
      assert.equal(del.status, 200, `round ${i}: the delete succeeds`);
      assert.ok(put.status === 200 || put.status === 404, `round ${i}: the edit answered ${put.status} (expected 200 or 404)`);
      if (put.status === 200) edited += 1;
      expected.set(id, put.status === 200 ? ['create', 'delete', 'edit'] : ['create', 'delete']);
      assert.deepEqual(await env.rows({ date }), [], `round ${i}: the appointment is gone`);
    }
    t.diagnostic(`edit vs delete across processes: the edit landed first ${edited} times out of 20`);
    await sleep(100);
    assert.deepEqual(await env.rows(), [], 'no row came back');
    assert.deepEqual((await adminB.get('/api/appointments')).data, []);
    const logs = await env.logs();
    for (const [id, actions] of expected) {
      assert.deepEqual(logs.filter((l) => l.appointmentId === id).map((l) => l.action).sort(), actions, `log of ${id}`);
    }
    assert.equal(await env.lockCount(), 0);
  });

  test('a session started on one process works on the other, and logging out on one ends it on both', T, async () => {
    const tabs = Array.from({ length: 30 }, (_, i) => client(env.apps[i % 2].baseUrl));
    const logins = await fire(tabs.map((tab) => () => tab.login()));
    assert.deepEqual(tally(logins.map((r) => r.status)), { 200: 30 });
    const tokens = tabs.map((tab) => tab.jar.get('admin_session'));
    assert.equal(new Set(tokens).size, 30);

    // Use every session on the process that did NOT create it.
    const other = (i) => env.apps[(i + 1) % 2].baseUrl;
    const cookie = (i) => ({ headers: { cookie: `admin_session=${tokens[i]}` } });
    const crossed = await fire(tokens.map((_, i) => () => client(other(i)).get('/api/appointments', cookie(i))));
    assert.deepEqual(tally(crossed.map((r) => r.status)), { 200: 30 }, 'sessions are shared between processes');

    // Log out on the other process; the session must be dead where it was created too.
    const logouts = await fire(tokens.map((_, i) => () => client(other(i)).request('POST', '/api/logout', { json: {}, ...cookie(i) })));
    assert.deepEqual(tally(logouts.map((r) => r.status)), { 200: 30 });
    const replays = await fire(tabs.map((tab) => () => tab.get('/api/appointments')));
    assert.deepEqual(tally(replays.map((r) => r.status)), { 401: 30 }, 'a logged-out session is dead on every process');
  });

  test('simulation: 500 mixed bookings, moves, deletes and reads through two processes keep the schedule consistent', T, async (t) => {
    await env.reset();
    const rnd = prng(500_002);
    const dates = [day(30), day(31)];
    const times = Array.from({ length: 17 }, (_, i) => hhmm(8 * 60 + i * 15)); // 08:00 .. 12:00, crowded on purpose
    const slot = () => ({ service: rnd.pick(SERVICES), date: rnd.pick(dates), time: rnd.pick(times) });

    const known = []; // ids of every booking that succeeded (some get deleted later)
    const writes = new Map(); // id -> every slot a successful booking or move put it in
    const deleted = new Set();
    const editCount = new Map();
    const problems = [];
    const seen = { post: {}, put: {}, delete: {}, read: {} };
    const note = (kind, status) => { seen[kind][status] = (seen[kind][status] || 0) + 1; };

    const specs = Array.from({ length: 500 }, () => {
      const roll = rnd.next();
      const proc = rnd.int(0, 1);
      const pick = rnd.next();
      if (roll < 0.50) return { kind: 'post', proc, req: bookingReq(slot(), 'sim') };
      if (roll < 0.75) return { kind: 'put', proc, pick, to: slot(), rename: rnd.chance(0.2) };
      if (roll < 0.90) return { kind: 'delete', proc, pick };
      return { kind: 'read', proc };
    });

    const run = (spec) => async () => {
      const visitor = env.visitors[spec.proc];
      const admin = env.admins[spec.proc];
      if (spec.kind !== 'post' && spec.kind !== 'read' && known.length === 0) spec = { kind: 'read', proc: spec.proc };
      const sentAt = performance.now();
      // How long it took tells a full queue (about 10 s) from a server that gave up at once.
      const describeAnswer = (res) => `${res.status} by process ${'AB'[spec.proc]} after ${Math.round(performance.now() - sentAt)} ms: ${res.text.slice(0, 120)}`;
      if (spec.kind === 'post') {
        const res = await visitor.post('/api/appointments', spec.req);
        note('post', res.status);
        if (res.status === 201) {
          known.push(res.data.appointmentId);
          writes.set(res.data.appointmentId, [{ service: spec.req.service, date: spec.req.date, time: spec.req.time }]);
          if (res.data.emailSent !== true) problems.push('booking without confirmation email');
        } else if (res.status !== 409) problems.push(`POST answered ${describeAnswer(res)}`);
      } else if (spec.kind === 'put') {
        const id = known[Math.floor(spec.pick * known.length)];
        const body = spec.rename ? { name: 'Renamed By Admin' } : spec.to;
        const res = await admin.put(`/api/appointments/${id}`, body);
        note('put', res.status);
        if (res.status === 200) {
          editCount.set(id, (editCount.get(id) || 0) + 1);
          if (!spec.rename) {
            writes.get(id).push(spec.to);
            const got = res.data.appointment;
            if (got.id !== id || got.service !== spec.to.service || got.date !== spec.to.date || got.time !== spec.to.time) {
              problems.push(`PUT answered with a different appointment than was asked for: ${JSON.stringify(got)}`);
            }
          }
        } else if (res.status === 404) spec.notFound = id;
        else if (res.status !== 409) problems.push(`PUT answered ${describeAnswer(res)}`);
        if (res.status === 409 && spec.rename) problems.push('a rename was refused as a clash');
      } else if (spec.kind === 'delete') {
        const id = known[Math.floor(spec.pick * known.length)];
        const res = await admin.del(`/api/appointments/${id}`);
        note('delete', res.status);
        if (res.status === 200) {
          if (deleted.has(id)) problems.push(`appointment ${id} was deleted successfully twice`);
          deleted.add(id);
        } else if (res.status === 404) spec.notFound = id;
        else problems.push(`DELETE answered ${describeAnswer(res)}`);
      } else {
        const res = await visitor.get('/api/public-appointments');
        note('read', res.status);
        if (res.status !== 200 || !Array.isArray(res.data)) problems.push(`feed answered ${res.status}`);
      }
      return spec;
    };

    const t0 = performance.now();
    const outcomes = await runPool(specs.map(run), 40);
    const seconds = (performance.now() - t0) / 1000;
    t.diagnostic(`simulation: 500 operations through two processes in ${seconds.toFixed(2)} s; answers ${JSON.stringify(seen)}`);

    assert.deepEqual(outcomes.filter((o) => o.err).slice(0, 3).map((o) => String(o.err?.cause?.code || o.err)), [], 'every request got an answer');
    assert.deepEqual(problems.slice(0, 5), [], `${problems.length} problem(s) during the simulation`);
    // "Not found" is only a correct answer for something that really was deleted.
    for (const o of outcomes) {
      if (o.value.notFound) assert.ok(deleted.has(o.value.notFound), `${o.value.kind} of ${o.value.notFound} answered 404 although it was never deleted`);
    }
    assert.ok(known.length > 20 && deleted.size > 5, `the simulation exercised bookings (${known.length}) and deletes (${deleted.size})`);

    const rows = await env.rows();
    assert.deepEqual(rows.map((r) => r.id).sort(), known.filter((id) => !deleted.has(id)).sort(), 'the database holds exactly the bookings that were made and not deleted');
    assert.deepEqual(findClashes(rows), [], 'no double booking in the end state');
    for (const row of rows) {
      assert.ok(
        writes.get(row.id).some((w) => w.service === row.service && w.date === row.date && w.time === row.time),
        `appointment ${row.id} ended at ${row.service} ${row.date} ${row.time}, where no successful request put it`,
      );
    }

    const logs = await env.logs();
    const actionsOf = (action) => logs.filter((l) => l.action === action).map((l) => l.appointmentId).sort();
    assert.deepEqual(actionsOf('create'), [...known].sort(), 'one "create" entry per successful booking');
    assert.deepEqual(actionsOf('delete'), [...deleted].sort(), 'one "delete" entry per successful delete');
    assert.deepEqual(
      actionsOf('edit'),
      [...editCount].flatMap(([id, n]) => Array(n).fill(id)).sort(),
      'one "edit" entry per successful edit',
    );
    assert.equal(logs.length, known.length + deleted.size + [...editCount.values()].reduce((x, y) => x + y, 0), 'no other log entries');
    assert.equal(env.mail.messages.length, known.length, 'one confirmation email per successful booking');
    assert.equal(await env.lockCount(), 0);
    env.assertHealthyProcesses();
  });

  // -------------------------------------------------------------------------
  // A third process with low limits: the per-visitor limits must hold under a burst too.
  // -------------------------------------------------------------------------
  describe('limits under a simultaneous burst', () => {
    let limited;
    let c;

    before(async () => {
      limited = await startApp({ mongoUri, smtpPort: mail.port, env: { BOOKINGS_PER_HOUR: '5', CONTACT_PER_HOUR: '5', LOGIN_MAX_ATTEMPTS: '5', TRUST_PROXY: '1' } });
      extraApps.push(limited);
      c = client(limited.baseUrl);
    });

    test('BOOKINGS_PER_HOUR=5: 30 simultaneous bookings for 30 free slots -> 5 succeed, 25 get 429', T, async () => {
      await env.reset();
      const date = day(16);
      const reqs = Array.from({ length: 30 }, (_, i) => bookingReq({ service: SERVICES[i % 3], date, time: hhmm(8 * 60 + Math.floor(i / 3) * 60) }));
      const results = await fire(reqs.map((req) => () => c.post('/api/appointments', req).then((res) => ({ req, res }))));
      const counts = tally(results.map((r) => r.res.status));

      const rows = await env.rows();
      assert.equal(rows.length, results.filter((r) => r.res.status === 201).length, 'one row per accepted booking');
      for (const r of results.filter((x) => x.res.status === 429)) {
        assert.equal(typeof r.res.data?.error, 'string', '429 carries { error }');
        assert.match(String(r.res.headers.get('retry-after')), /^[1-9]\d*$/, '429 carries Retry-After');
      }
      // Whatever happened in the burst, the limit is in force straight afterwards.
      const next = await c.post('/api/appointments', bookingReq({ service: 'SEO', date: day(17), time: '10:00' }));
      assert.equal(next.status, 429, 'the next booking from the same address is refused');

      assert.deepEqual(counts, { 201: 5, 429: 25 }, `one address made ${counts[201] || 0} bookings in an instant although BOOKINGS_PER_HOUR is 5`);
      assert.equal(rows.length, 5);
    });

    // The next tests each use visitor addresses of their own (the server trusts one proxy).
    const from = (address) => ({ headers: { 'x-forwarded-for': address } });
    const bookFrom = (address, slot) => c.post('/api/appointments', bookingReq(slot), from(address));
    const assertLimited = (res, what) => {
      assert.equal(res.status, 429, what);
      assert.equal(typeof res.data?.error, 'string', `${what}: 429 carries { error }`);
      assert.match(String(res.headers.get('retry-after')), /^[1-9]\d*$/, `${what}: 429 carries Retry-After`);
    };

    test('BOOKINGS_PER_HOUR=5: 40 simultaneous bookings for a slot that is taken use up nothing', T, async () => {
      await env.reset();
      const date = day(18);
      const taken = { service: 'SEO', date, time: '09:00' };
      assert.equal((await bookFrom('198.51.100.1', taken)).status, 201, 'somebody else has the slot');

      const burst = await fire(Array.from({ length: 40 }, () => () => bookFrom('198.51.100.2', taken)));
      // While a request is being decided it holds a place, so some may be told to wait.
      for (const res of burst) if (res.status !== 409) assertLimited(res, 'a refused booking in the burst');
      assert.ok(burst.some((res) => res.status === 409), JSON.stringify(tally(burst.map((r) => r.status))));

      for (let i = 0; i < 5; i += 1) {
        assert.equal((await bookFrom('198.51.100.2', { service: 'SEO', date, time: hhmm((11 + i) * 60) })).status, 201, `all five bookings are still available (${i + 1})`);
      }
      assertLimited(await bookFrom('198.51.100.2', { service: 'SEO', date, time: '20:00' }), 'the sixth booking');
      assert.equal((await env.rows()).length, 6);
      assert.equal(await env.lockCount(), 0);
    });

    test('BOOKINGS_PER_HOUR=5: 40 simultaneous bookings for one free slot count as the one that succeeded', T, async () => {
      await env.reset();
      const date = day(19);
      const burst = await fire(Array.from({ length: 40 }, () => () => bookFrom('198.51.100.3', { service: 'Development', date, time: '09:00' })));
      const counts = tally(burst.map((r) => r.status));
      assert.equal(counts[201], 1, JSON.stringify(counts));
      for (const res of burst) if (![201, 409].includes(res.status)) assertLimited(res, 'a losing booking in the burst');

      // Four are left. Eight more at the same instant, all for free slots: exactly four get through.
      const second = await fire(Array.from({ length: 8 }, (_, i) => () => bookFrom('198.51.100.3', { service: 'Development', date, time: hhmm((11 + i) * 60) })));
      assert.deepEqual(tally(second.map((r) => r.status)), { 201: 4, 429: 4 });
      assert.equal((await env.rows()).length, 5);
      assert.equal(env.mail.messages.length, 5, 'one confirmation per booking');
      assert.equal((await bookFrom('198.51.100.4', { service: 'Development', date, time: '21:00' })).status, 201, 'another visitor is not affected');
    });

    test('CONTACT_PER_HOUR=5: 30 simultaneous messages -> 5 are delivered, 25 get 429', T, async () => {
      env.mail.clear();
      const results = await fire(Array.from({ length: 30 }, (_, i) => () => c.post('/api/contact', {
        name: `Sender ${i}`, email: `sender${i}@example.test`, message: `Message number ${i}`,
      })));
      assert.deepEqual(tally(results.map((r) => r.status)), { 200: 5, 429: 25 });
      for (const r of results.filter((x) => x.status === 429)) {
        assert.equal(typeof r.data?.error, 'string');
        assert.match(String(r.headers.get('retry-after')), /^[1-9]\d*$/);
      }
      const delivered = env.mail.to(TEST_OWNER_INBOX);
      assert.equal(delivered.length, 5, 'exactly five messages reached the owner');
      assert.equal(env.mail.messages.length, 5);
      for (const m of delivered) assert.match(m.replyTo[0] || '', /^sender\d+@example\.test$/, 'Reply-To is the visitor');
      assert.equal(new Set(delivered.map((m) => m.replyTo[0])).size, 5, 'five different messages');
    });

    test('LOGIN_MAX_ATTEMPTS=5: 30 simultaneous wrong passwords -> 5 x 401, 25 x 429, then even the right password is refused', T, async () => {
      const results = await fire(Array.from({ length: 30 }, () => () => client(limited.baseUrl).login('wrong-password')));
      assert.deepEqual(tally(results.map((r) => r.status)), { 401: 5, 429: 25 });
      const right = await client(limited.baseUrl).login(TEST_ADMIN_PASSWORD);
      assert.equal(right.status, 429, 'locked out, even with the right password');
      assert.match(String(right.headers.get('retry-after')), /^[1-9]\d*$/);
      // The lockout belongs to that process's visitor counter; nobody got a session out of the burst.
      const sessions = await fire(results.map(() => () => client(limited.baseUrl).get('/api/session')));
      assert.ok(sessions.every((r) => r.data.authenticated === false));
    });
  });

  // -------------------------------------------------------------------------
  // A server that dies in the middle of its work.
  // -------------------------------------------------------------------------
  test('a server killed in the middle of a burst: the others recover on their own, nothing is double-booked', T, async (t) => {
    await env.reset();
    const doomed = await startApp({ mongoUri, smtpPort: mail.port });
    extraApps.push(doomed);
    const victim = client(doomed.baseUrl);

    // 288 bookings for 288 free slots keep the doomed process inside the schedule lock almost all the time.
    const reqs = [];
    for (const service of SERVICES) {
      for (const date of [day(20), day(21), day(22), day(23)]) {
        for (const time of ON_THE_HOUR) reqs.push(bookingReq({ service, date, time }, 'doomed'));
      }
    }
    const inFlight = reqs.map((req) => victim.post('/api/appointments', req).then((res) => ({ req, res }), (err) => ({ req, err })));
    const midBurst = await waitUntil(async () => (await env.col('appointments').countDocuments({})) >= 25, 15_000, 2);
    assert.ok(midBurst, 'the burst got going');
    doomed.child.kill('SIGKILL');
    const killedAt = Date.now();
    const outcomes = await Promise.all(inFlight);
    const acknowledged = outcomes.filter((o) => o.res?.status === 201);
    const lockLeft = await env.col('locks').findOne({ _id: 'schedule' });

    // The survivors: a lock left behind frees itself within 6 s, which is less than the 10 s a
    // request waits for it, so the very first booking attempt goes through. Reads keep working.
    const attempts = [];
    let recovered = null;
    const wanted = bookingReq({ service: 'SEO', date: day(40), time: '10:00' }, 'survivor');
    while (Date.now() - killedAt < 20_000) {
      const feed = await a.get('/api/public-appointments');
      assert.equal(feed.status, 200, 'reads keep working while the dead lock is waited out');
      const attempt = await timed(() => b.post('/api/appointments', wanted));
      attempts.push(`${attempt.res.status} after ${Math.round(attempt.ms)} ms`);
      if (attempt.res.status === 201) { recovered = Date.now() - killedAt; break; }
      assert.equal(attempt.res.status, 503, `while the dead server's lock is live the answer is 503, got ${attempt.res.status}: ${attempt.res.text.slice(0, 160)}`);
      assert.equal(typeof attempt.res.data?.error, 'string');
    }
    t.diagnostic(`killed after ${acknowledged.length} of ${reqs.length} bookings were acknowledged; lock left behind: ${lockLeft ? 'yes' : 'no'}; `
      + `survivor attempts: ${attempts.join(', ')}; booking again ${recovered === null ? 'never' : `${recovered} ms`} after the kill`);
    assert.ok(recovered !== null, 'a surviving process books again without anyone cleaning up by hand');
    assert.ok(recovered < 7500, `recovery took ${recovered} ms (the dead server's lock expires after 6 s)`);
    assert.equal(attempts.length, 1, 'the first attempt succeeded');

    const viaA = await a.post('/api/appointments', bookingReq({ service: 'SEO', date: day(41), time: '10:00' }, 'survivor'));
    assert.equal(viaA.status, 201, 'the other surviving process books too');

    const rows = await env.rows();
    assert.deepEqual(findClashes(rows), [], 'no double booking');
    const ids = new Set(rows.map((r) => r.id));
    for (const o of acknowledged) assert.ok(ids.has(o.res.data.appointmentId), 'every booking that was confirmed to a visitor is stored');
    const logs = await env.logs();
    const created = logs.filter((l) => l.action === 'create').map((l) => l.appointmentId);
    assert.equal(new Set(created).size, created.length, 'no duplicate "create" log entries');
    assert.ok(created.every((id) => ids.has(id)), 'every "create" log entry belongs to a stored appointment');
    // At most the one booking that was being written when the process died can be missing its log entry.
    assert.ok(rows.length - created.length <= 1, `${rows.length - created.length} stored bookings have no log entry`);
    const recipients = env.mail.messages.flatMap((m) => m.to);
    assert.equal(new Set(recipients).size, recipients.length, 'nobody was emailed twice');
    for (const o of acknowledged) {
      assert.ok(o.res.data.emailSent !== true || recipients.includes(o.req.email), 'a confirmed booking with emailSent has its email');
    }
    assert.equal(await env.lockCount(), 0, 'no lock is left once the survivors have worked');
  });

  // -------------------------------------------------------------------------
  // Reminders racing with themselves and with the admin (reminders.js, in this process,
  // on the same database as the server processes above).
  // -------------------------------------------------------------------------
  describe('reminders racing with other work', () => {
    let sendDueReminders;

    before(async () => {
      applyTestEnv({ mongoUri, smtpPort: mail.port });
      const dbModule = await import('../db.js');
      await dbModule.connectDB(mongoUri);
      ({ sendDueReminders } = await import('../reminders.js'));
    });
    // Not disconnectDB(): that would also close the connections of the tests running beside these.
    after(() => mongoose.connection.close());

    const reminderState = async (id) => {
      const list = await adminA.get('/api/appointments');
      assert.equal(list.status, 200);
      return list.data.find((x) => x.id === id);
    };

    test('8 overlapping reminder checks over 20 due appointments: every reminder is sent exactly once', T, async () => {
      await env.reset();
      const date = day(9);
      const hours = Array.from({ length: 20 }, (_, i) => hhmm((2 + i) * 60)); // 02:00 .. 21:00
      const booked = await fireBookings([a, b], hours.map((time) => bookingReq({ service: 'Development', date, time }, 'due')));
      assert.deepEqual(tally(booked.map((r) => r.res.status)), { 201: 20 });
      const ids = booked.map((r) => r.res.data.appointmentId).sort();

      // "Now" is half past midnight on the day itself: all 20 start within the next 24 hours.
      const now = businessInstant(date, '00:30');
      const calls = [];
      const send = async (appointment) => {
        calls.push(String(appointment._id));
        await sleep(1 + Math.floor(Math.random() * 10));
      };
      const summaries = await Promise.all(Array.from({ length: 8 }, () => sendDueReminders({ now, send })));
      assert.deepEqual([...calls].sort(), ids, 'each appointment was reminded exactly once');
      assert.equal(summaries.reduce((n, s) => n + s.sent, 0), 20, 'the checks agree on how many were sent');
      assert.equal(summaries.reduce((n, s) => n + s.failed, 0), 0);

      const again = await Promise.all(Array.from({ length: 4 }, () => sendDueReminders({ now: new Date(now.getTime() + 60_000), send })));
      assert.equal(calls.length, 20, 'later checks send nothing more');
      assert.equal(again.reduce((n, s) => n + s.sent, 0), 0);
      const list = (await adminA.get('/api/appointments')).data;
      assert.ok(list.every((x) => x.reminderSentAt !== null), 'every appointment is marked as reminded');
    });

    test('6 overlapping reminder checks with the real mailer: one reminder email per appointment', T, async () => {
      await env.reset();
      const date = day(10);
      const reqs = Array.from({ length: 10 }, (_, i) => bookingReq({ service: 'SEO', date, time: hhmm((6 + i) * 60) }, 'remind'));
      const booked = await fireBookings([a, b], reqs);
      assert.deepEqual(tally(booked.map((r) => r.res.status)), { 201: 10 });
      env.mail.clear();

      const now = businessInstant(date, '00:30');
      const summaries = await Promise.all(Array.from({ length: 6 }, () => sendDueReminders({ now })));
      assert.equal(summaries.reduce((n, s) => n + s.sent, 0), 10);
      const reminders = env.mail.messages.filter((m) => /Reminder/i.test(m.subject));
      assert.deepEqual(reminders.flatMap((m) => m.to).sort(), reqs.map((r) => r.email).sort(), 'exactly one reminder email per appointment');
      assert.equal(env.mail.messages.length, 10, 'and no other email');
    });

    test('an appointment deleted while its reminder is being sent stays deleted', T, async () => {
      await env.reset();
      const date = day(11);
      const seed = await a.post('/api/appointments', bookingReq({ service: 'Web Design', date, time: '10:00' }));
      assert.equal(seed.status, 201);
      const id = seed.data.appointmentId;
      let sends = 0;
      const summary = await sendDueReminders({
        now: businessInstant(date, '00:30'),
        send: async () => {
          sends += 1;
          assert.equal((await adminB.del(`/api/appointments/${id}`)).status, 200);
        },
      });
      assert.equal(sends, 1);
      assert.equal(summary.sent + summary.failed, 1);
      assert.deepEqual(await env.rows(), [], 'the deleted appointment did not come back');
      assert.deepEqual((await adminA.get('/api/appointments')).data, []);
    });

    test('an appointment moved while its reminder is being sent still gets a reminder for its new time', T, async () => {
      await env.reset();
      const [oldDate, newDate] = [day(12), day(14)];
      const req = bookingReq({ service: 'Web Design', date: oldDate, time: '10:00' });
      const seed = await a.post('/api/appointments', req);
      assert.equal(seed.status, 201);
      const id = seed.data.appointmentId;

      const sent = [];
      const first = await sendDueReminders({
        now: businessInstant(oldDate, '00:30'),
        send: async (appointment) => {
          sent.push({ date: appointment.date, time: appointment.time });
          // The admin reschedules it at this very moment.
          const moved = await adminA.put(`/api/appointments/${id}`, { date: newDate, time: '11:00' });
          assert.equal(moved.status, 200);
        },
      });
      assert.equal(first.sent, 1);
      assert.deepEqual(sent, [{ date: oldDate, time: '10:00' }], 'the reminder that went out named the old time');

      const state = await reminderState(id);
      assert.equal(state.date, newDate);
      assert.equal(state.time, '11:00');
      assert.equal(state.reminderSentAt, null, 'moving an appointment resets its reminder state, also when a reminder was in flight');

      const second = await sendDueReminders({
        now: businessInstant(newDate, '00:30'),
        send: async (appointment) => { sent.push({ date: appointment.date, time: appointment.time }); },
      });
      assert.equal(second.sent, 1, 'the customer is reminded of the new time');
      assert.deepEqual(sent[1], { date: newDate, time: '11:00' });
    });

    test('an address corrected while the reminder to the old one is being refused gets its reminder', T, async () => {
      await env.reset();
      const date = day(13);
      const seed = await a.post('/api/appointments', bookingReq({ service: 'SEO', date, time: '10:00' }));
      assert.equal(seed.status, 201);
      const id = seed.data.appointmentId;
      const now = businessInstant(date, '00:30');

      const first = await sendDueReminders({
        now,
        send: async () => {
          // The admin fixes the address while the mail server is refusing the old one.
          const fixed = await adminB.put(`/api/appointments/${id}`, { email: 'corrected@example.test' });
          assert.equal(fixed.status, 200);
          const err = new Error('Mailbox unavailable (simulated)');
          err.responseCode = 550;
          throw err;
        },
      });
      assert.equal(first.failed, 1);

      const state = await reminderState(id);
      assert.equal(state.email, 'corrected@example.test');
      assert.equal(state.reminderSentAt, null);
      assert.equal(state.reminderError, null, 'changing the address resets the reminder state, so the old refusal is not shown against the new address');

      const delivered = [];
      const second = await sendDueReminders({
        now: new Date(now.getTime() + 2 * 3600_000),
        send: async (appointment) => { delivered.push(appointment.email); },
      });
      assert.deepEqual(delivered, ['corrected@example.test'], 'the corrected address is reminded');
      assert.equal(second.sent, 1);
    });
  });
});
});
