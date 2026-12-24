// The reminder job (reminders.js).
//
// Part 1 runs sendDueReminders({ now, send }) in this process with a clock the test controls
//        and a send function the test supplies, so every boundary can be hit exactly.
// Part 2 uses the real sender (nodemailer) against the local mail sink.
// Part 3 starts the real server as a child process and checks it sends reminders by itself.
// Part 3 has its own database and mail sink, so it runs at the same time as parts 1 and 2.
//
// Nothing here touches a real database or mailbox: MongoDB is in memory and SMTP is local.
import { test, describe, before, after, beforeEach } from 'node:test';
import assert from 'node:assert/strict';
import net from 'node:net';
import {
  startMongo, startMailSink, startStack, startApp, applyTestEnv, client, freePort, sleep, prng,
  TEST_SENDER, TEST_TIMEZONE,
} from './helpers/harness.js';

const SECOND = 1000;
const MIN = 60 * SECOND;
const HOUR = 60 * MIN;
const DAY = 24 * HOUR;

// ---------------------------------------------------------------------------
// Helpers that do not depend on the app's own date code
// ---------------------------------------------------------------------------

// The wall-clock date and time an instant has in the business timezone.
const wallFormat = new Intl.DateTimeFormat('en-CA', {
  timeZone: TEST_TIMEZONE, hourCycle: 'h23', year: 'numeric', month: '2-digit', day: '2-digit', hour: '2-digit', minute: '2-digit',
});
function wallClock(instant) {
  const p = Object.fromEntries(wallFormat.formatToParts(instant).map((x) => [x.type, x.value]));
  return { date: `${p.year}-${p.month}-${p.day}`, time: `${p.hour}:${p.minute}` };
}

const at = (iso) => new Date(iso);
const plus = (instant, ms) => new Date(instant.getTime() + ms);
const minus = (instant, ms) => new Date(instant.getTime() - ms);

function deferred() {
  let resolve; let reject;
  const promise = new Promise((res, rej) => { resolve = res; reject = rej; });
  return { promise, resolve, reject };
}

async function until(check, { timeoutMs = 5000, stepMs = 10, what = 'the expected state' } = {}) {
  const deadline = Date.now() + timeoutMs;
  for (;;) {
    const value = await check();
    if (value) return value;
    if (Date.now() > deadline) throw new Error(`Timed out waiting for ${what}`);
    await sleep(stepMs);
  }
}

// A send function that records every call. `behave(appointment, callNumber)` may throw.
function recorder(behave = () => {}) {
  const calls = [];
  const send = async (appointment) => {
    calls.push({ id: String(appointment._id), appointment });
    await behave(appointment, calls.length);
  };
  return {
    send,
    calls,
    ids: () => calls.map((c) => String(c.id)),
    countFor: (doc) => calls.filter((c) => c.id === String(doc._id)).length,
  };
}

function refusedAddress(extra = {}) {
  return Object.assign(new Error('Can\'t send mail - all recipients were rejected: 550 Mailbox unavailable'), { code: 'EENVELOPE', responseCode: 550, ...extra });
}

// The stages of one SMTP delivery, in order.
const SMTP_STAGES = ['CONNECT', 'EHLO', 'AUTH', 'MAIL FROM', 'RCPT TO', 'DATA', 'MESSAGE'];

// Plays the mail server's side of one SMTP conversation. Every stage is accepted unless
// `replies` holds another answer for it. Every stage that is reached is added to `heard`.
function speakSmtp(socket, replies, heard) {
  const accepts = {
    CONNECT: '220 scripted.test ESMTP',
    EHLO: '250-scripted.test\r\n250 AUTH PLAIN',
    AUTH: '235 2.7.0 Authenticated',
    'MAIL FROM': '250 2.1.0 Sender ok',
    'RCPT TO': '250 2.1.5 Recipient ok',
    DATA: '354 Go ahead',
    MESSAGE: '250 2.0.0 Accepted',
    RSET: '250 2.0.0 Reset',
    QUIT: '221 2.0.0 Bye',
  };
  const reach = (stage) => {
    heard.push(stage);
    const reply = replies[stage] ?? accepts[stage] ?? '502 5.5.2 Not understood';
    socket.write(`${reply}\r\n`);
    return reply;
  };
  if (!reach('CONNECT').startsWith('220')) { socket.end(); return; }
  let pending = '';
  let readingMessage = false;
  socket.on('data', (chunk) => {
    pending += chunk.toString('latin1');
    for (;;) {
      const terminator = readingMessage ? '\r\n.\r\n' : '\r\n';
      const end = pending.indexOf(terminator);
      if (end === -1) return;
      const line = pending.slice(0, end);
      pending = pending.slice(end + terminator.length);
      if (readingMessage) {
        readingMessage = false;
        reach('MESSAGE');
        continue;
      }
      const stage = /^(?:EHLO|AUTH|MAIL FROM|RCPT TO|DATA|RSET|QUIT)/i.exec(line)?.[0].toUpperCase() ?? line;
      const reply = reach(stage);
      if (stage === 'DATA') readingMessage = reply.startsWith('354');
      if (stage === 'QUIT') socket.end();
    }
  });
}

// A TCP relay in front of the mail sink or the database that can also misbehave like a server
// in trouble. A mail outage usually looks like a dropped connection or a "421 try again later";
// a refusal can come at any stage of the conversation. All of these are produced here.
async function startFaultProxy(targetPort) {
  const state = { mode: 'pass', replies: {}, heard: [], mayAnswer: Promise.resolve() };
  const open = new Set();
  const track = (socket) => {
    open.add(socket);
    socket.on('close', () => open.delete(socket));
    socket.on('error', () => socket.destroy());
    return socket;
  };
  const server = net.createServer((incoming) => {
    track(incoming);
    if (state.mode === 'drop') return incoming.destroy();
    if (state.mode === 'busy') return incoming.end('421 4.3.2 Service not available, try again later (simulated)\r\n');
    if (state.mode === 'scripted') return speakSmtp(incoming, state.replies, state.heard);
    const upstream = track(net.connect(targetPort, '127.0.0.1'));
    incoming.pipe(upstream);
    state.mayAnswer.then(() => upstream.pipe(incoming));
    return undefined;
  });
  const port = await freePort();
  await new Promise((resolve, reject) => {
    server.once('error', reject);
    server.listen(port, '127.0.0.1', resolve);
  });
  return {
    port,
    setMode: (mode) => { state.mode = mode; },
    // Ends every connection and lets no new one through, until setMode('pass').
    cut() {
      state.mode = 'drop';
      for (const socket of open) socket.destroy();
    },
    // From now on the server behind the relay is not heard, until the returned function is called.
    hold() {
      const gate = deferred();
      state.mayAnswer = gate.promise;
      return gate.resolve;
    },
    // From now on the proxy itself is the mail server and gives these answers.
    script(replies) { Object.assign(state, { mode: 'scripted', replies, heard: [] }); },
    // The last stage of the conversation that was reached since script().
    stageReached: () => SMTP_STAGES.findLast((stage) => state.heard.includes(stage)),
    stop: () => new Promise((resolve) => {
      for (const socket of open) socket.destroy();
      server.close(resolve);
    }),
  };
}

// The winter fixture most tests use: Friday 2027-01-15 14:00 in Toronto (EST, UTC-5) = 19:00 UTC.
const DATE = '2027-01-15';
const TIME = '14:00';
const START = at('2027-01-15T14:00:00-05:00');
const WINDOW_OPENS = minus(START, DAY);
const BOOKED_LONG_AGO = at('2026-06-01T12:00:00Z');

// ===========================================================================
// Part 1 and 2: in-process (these and part 3 run side by side, inside one outer group)
// ===========================================================================
describe('reminders', { concurrency: true, timeout: 180000 }, () => {
describe('reminder job in-process', { concurrency: false, timeout: 180000 }, () => {
  let mongo; let mail; let proxy; let dbProxy; let db; let Appointment; let sendDueReminders; let config;
  let seq = 0;
  const realConsoleError = console.error;
  const jobErrors = [];

  before(async () => {
    mongo = await startMongo();
    mail = await startMailSink();
    proxy = await startFaultProxy(mail.port);
    const mongoPort = new URL(mongo.uri()).port;
    dbProxy = await startFaultProxy(Number(mongoPort));
    applyTestEnv({ mongoUri: mongo.uri('reminders_inprocess').replace(`:${mongoPort}/`, `:${dbProxy.port}/`), smtpPort: proxy.port });
    db = await import('../db.js');
    ({ sendDueReminders } = await import('../reminders.js'));
    ({ config } = await import('../config.js'));
    await db.connectDB(process.env.MONGO_URI);
    Appointment = db.Appointment;
    // The job reports every failed send on stderr; keep the test output readable.
    console.error = (...args) => {
      if (typeof args[0] === 'string' && /^Reminder (?:failure )?for appointment/.test(args[0])) {
        jobErrors.push(args.join(' '));
        return;
      }
      realConsoleError(...args);
    };
  });

  after(async () => {
    console.error = realConsoleError;
    await db?.disconnectDB();
    await dbProxy?.stop();
    await proxy?.stop();
    await mail?.stop();
    await mongo?.stop();
  });

  beforeEach(async () => {
    await Appointment.deleteMany({});
    mail.clear();
    mail.setDown(false);
    proxy.setMode('pass');
    jobErrors.length = 0;
  });

  // Builds a document exactly as the app would store it (schema defaults included) and
  // writes it with the chosen createdAt.
  function build(fields = {}) {
    seq += 1;
    const doc = new Appointment({
      name: `Customer ${seq}`,
      email: `customer${seq}@example.test`,
      service: 'Web Design',
      date: DATE,
      time: TIME,
      ...fields,
    }).toObject();
    doc.createdAt = fields.createdAt ?? BOOKED_LONG_AGO;
    doc.updatedAt = doc.createdAt;
    return doc;
  }
  async function insert(fields = {}) {
    const doc = build(fields);
    await Appointment.collection.insertOne(doc);
    return doc;
  }
  // Writes exactly what is given, bypassing the schema (for damaged or very old records).
  async function insertRaw(fields) {
    seq += 1;
    const doc = { name: `Raw ${seq}`, email: `raw${seq}@example.test`, service: 'Web Design', createdAt: BOOKED_LONG_AGO, updatedAt: BOOKED_LONG_AGO, ...fields };
    const { insertedId } = await Appointment.collection.insertOne(doc);
    return { ...doc, _id: insertedId };
  }
  const fresh = (doc) => Appointment.collection.findOne({ _id: doc._id });
  const run = (now, send) => sendDueReminders({ now, send });

  async function assertUntouched(doc, label = '') {
    const stored = await fresh(doc);
    assert.equal(stored.reminderSentAt ?? null, null, `${label}: must not be marked as sent`);
    assert.equal(stored.reminderAttempts ?? 0, 0, `${label}: no attempt must be counted`);
    assert.equal(stored.reminderClaimedAt ?? null, null, `${label}: must not be left claimed`);
    assert.equal(stored.reminderError ?? null, null, `${label}: no error must be stored`);
  }
  async function assertSent(doc, when, label = '') {
    const stored = await fresh(doc);
    assert.ok(stored.reminderSentAt instanceof Date, `${label}: reminderSentAt must be set`);
    if (when) assert.equal(stored.reminderSentAt.getTime(), when.getTime(), `${label}: reminderSentAt is the time of the run`);
    assert.equal(stored.reminderClaimedAt ?? null, null, `${label}: the claim is released`);
    assert.equal(stored.reminderError ?? null, null, `${label}: no error remains`);
  }

  // -------------------------------------------------------------------------
  test('fixtures: the fixed instants used in this file are those wall-clock times in the business timezone', () => {
    assert.equal(config.timezone, TEST_TIMEZONE);
    const cases = [
      ['2027-01-15T14:00:00-05:00', '2027-01-15', '14:00'],
      ['2027-02-28T14:00:00-05:00', '2027-02-28', '14:00'],
      ['2027-07-20T09:30:00-04:00', '2027-07-20', '09:30'],
      ['2027-07-21T00:15:00-04:00', '2027-07-21', '00:15'],
      // Spring forward: 01:59 EST is followed by 03:00 EDT.
      ['2027-03-14T06:59:00Z', '2027-03-14', '01:59'],
      ['2027-03-14T07:00:00Z', '2027-03-14', '03:00'],
      ['2027-03-14T10:00:00-04:00', '2027-03-14', '10:00'],
      ['2027-03-15T01:30:00-04:00', '2027-03-15', '01:30'],
      // Fall back: 01:59 EDT is followed by 01:00 EST.
      ['2027-11-07T05:59:00Z', '2027-11-07', '01:59'],
      ['2027-11-07T06:00:00Z', '2027-11-07', '01:00'],
      ['2027-11-07T10:00:00-05:00', '2027-11-07', '10:00'],
      ['2027-11-08T00:30:00-05:00', '2027-11-08', '00:30'],
    ];
    for (const [iso, date, time] of cases) assert.deepEqual(wallClock(at(iso)), { date, time }, iso);
  });

  test('nothing to do: an empty database gives { sent: 0, failed: 0 }', async () => {
    const rec = recorder();
    assert.deepEqual(await run(WINDOW_OPENS, rec.send), { sent: 0, failed: 0 });
    assert.equal(rec.calls.length, 0);
  });

  // -------------------------------------------------------------------------
  describe('when a reminder is due', () => {
    const boundaries = [
      // [label, time of the run relative to the start (negative = before), expected to send]
      ['7 days before the start', -7 * DAY, false],
      ['48 hours before', -48 * HOUR, false],
      ['25 hours before', -25 * HOUR, false],
      ['24 hours and 1 minute before', -(DAY + MIN), false],
      ['24 hours and 1 second before', -(DAY + SECOND), false],
      ['24 hours and 1 millisecond before', -(DAY + 1), false],
      ['exactly 24 hours before', -DAY, true],
      ['1 millisecond inside the window', -(DAY - 1), true],
      ['23 hours 59 minutes before', -(DAY - MIN), true],
      ['12 hours before', -12 * HOUR, true],
      ['1 hour before', -HOUR, true],
      ['1 minute before', -MIN, true],
      ['1 second before', -SECOND, true],
      ['1 millisecond before', -1, true],
      ['exactly at the start', 0, false],
      ['1 millisecond after the start', 1, false],
      ['1 minute after the start', MIN, false],
      ['1 hour after the start', HOUR, false],
      ['24 hours after the start', DAY, false],
      ['3 days after the start', 3 * DAY, false],
    ];
    for (const [label, offset, expected] of boundaries) {
      test(`${label}: ${expected ? 'sent' : 'not sent'}`, async () => {
        const doc = await insert();
        const now = plus(START, offset);
        const rec = recorder();
        const summary = await run(now, rec.send);
        if (expected) {
          assert.deepEqual(summary, { sent: 1, failed: 0 });
          assert.deepEqual(rec.ids(), [String(doc._id)]);
          await assertSent(doc, now, label);
          assert.equal((await fresh(doc)).reminderAttempts, 1);
        } else {
          assert.deepEqual(summary, { sent: 0, failed: 0 });
          assert.equal(rec.calls.length, 0, `${label}: nothing may be sent`);
          await assertUntouched(doc, label);
        }
      });
    }

    test('a clock ticking towards the window sends on the first check inside it, not before', async () => {
      const doc = await insert();
      const rec = recorder();
      for (let minutes = 30; minutes >= 1; minutes -= 1) {
        await run(minus(WINDOW_OPENS, minutes * MIN), rec.send);
      }
      assert.equal(rec.calls.length, 0, 'nothing is sent while the appointment is more than 24 hours away');
      const firstInside = plus(WINDOW_OPENS, 17 * SECOND);
      assert.deepEqual(await run(firstInside, rec.send), { sent: 1, failed: 0 });
      await assertSent(doc, firstInside);
    });

    const minuteValues = ['14:00', '14:05', '14:30', '14:59', '00:00', '00:01', '09:07', '12:00', '23:59'];
    for (const time of minuteValues) {
      test(`an appointment at ${time} gets its reminder from exactly 24 hours before until it starts`, async () => {
        const start = at(`${DATE}T${time}:00-05:00`);
        assert.deepEqual(wallClock(start), { date: DATE, time });

        const early = await insert({ time });
        const rec = recorder();
        assert.deepEqual(await run(minus(start, DAY + MIN), rec.send), { sent: 0, failed: 0 });
        assert.equal(rec.calls.length, 0, 'not due 24 hours and 1 minute before');
        assert.deepEqual(await run(minus(start, DAY), rec.send), { sent: 1, failed: 0 });
        assert.equal(rec.countFor(early), 1, 'due exactly 24 hours before');

        await Appointment.deleteMany({});
        const late = await insert({ time });
        const recLate = recorder();
        assert.deepEqual(await run(minus(start, MIN), recLate.send), { sent: 1, failed: 0 });
        assert.equal(recLate.countFor(late), 1, 'still due 1 minute before the start');

        await Appointment.deleteMany({});
        const over = await insert({ time });
        const recOver = recorder();
        assert.deepEqual(await run(start, recOver.send), { sent: 0, failed: 0 });
        assert.deepEqual(await run(plus(start, MIN), recOver.send), { sent: 0, failed: 0 });
        assert.equal(recOver.calls.length, 0, 'not due once it has started');
        await assertUntouched(over);
      });
    }

    test('times are read in the business timezone, in summer (UTC-4) as well as winter (UTC-5)', async () => {
      const summer = await insert({ date: '2027-07-20', time: '09:30' });
      const summerStart = at('2027-07-20T13:30:00Z');
      const rec = recorder();
      await run(at('2027-07-19T13:29:00Z'), rec.send);
      assert.equal(rec.calls.length, 0, '24h01 before in Toronto time');
      // If the time were read as UTC the reminder would already have gone out at 09:30 UTC.
      await run(at('2027-07-19T13:30:00Z'), rec.send);
      assert.equal(rec.countFor(summer), 1);
      assert.equal(summerStart.getTime() - at('2027-07-19T13:30:00Z').getTime(), DAY);
    });

    test('an appointment just after midnight business time is not confused with the UTC day', async () => {
      const doc = await insert({ date: '2027-07-21', time: '00:15' }); // 04:15 UTC on the 21st
      const rec = recorder();
      await run(at('2027-07-20T04:14:00Z'), rec.send); // business date is still the 20th
      assert.equal(rec.calls.length, 0);
      await run(at('2027-07-20T04:15:00Z'), rec.send);
      assert.equal(rec.countFor(doc), 1);
    });

    test('a late-evening appointment (already the next day in UTC) is due until its real start', async () => {
      const doc = await insert({ date: DATE, time: '23:45' }); // 04:45 UTC on the 16th
      const rec = recorder();
      await run(at('2027-01-15T04:44:00Z'), rec.send);
      assert.equal(rec.calls.length, 0);
      await run(at('2027-01-16T04:44:00Z'), rec.send); // one minute before it starts
      assert.equal(rec.countFor(doc), 1);
    });

    test('only due appointments are picked out of a mixed day', async () => {
      const now = at('2027-01-14T17:00:00Z'); // 12:00 on Thursday the 14th
      const expectDue = [
        await insert({ date: '2027-01-14', time: '12:01' }),
        await insert({ date: '2027-01-14', time: '18:00', service: 'SEO' }),
        await insert({ date: '2027-01-15', time: '00:00', service: 'Development' }),
        await insert({ date: '2027-01-15', time: '12:00' }),
      ];
      const expectNotDue = [
        await insert({ date: '2027-01-13', time: '12:00' }), // yesterday
        await insert({ date: '2027-01-14', time: '09:00' }), // earlier today
        await insert({ date: '2027-01-14', time: '12:00', service: 'SEO' }), // starting this instant
        await insert({ date: '2027-01-15', time: '12:01', service: 'SEO' }), // 24h01 away
        await insert({ date: '2027-01-16', time: '09:00' }),
        await insert({ date: '2027-02-14', time: '12:30' }),
        await insert({ date: '2026-01-14', time: '12:30' }), // same day last year
      ];
      const rec = recorder();
      assert.deepEqual(await run(now, rec.send), { sent: expectDue.length, failed: 0 });
      assert.deepEqual(rec.ids().sort(), expectDue.map((d) => String(d._id)).sort());
      for (const doc of expectNotDue) await assertUntouched(doc, `${doc.date} ${doc.time}`);
    });

    test('the send function is given the appointment, and the booking itself is not altered', async () => {
      const doc = await insert({ name: 'Ada Lovelace', email: 'ada@example.test', service: 'SEO', time: '14:30' });
      const rec = recorder();
      await run(minus(START, HOUR), rec.send);
      assert.equal(rec.calls.length, 1);
      const given = rec.calls[0].appointment;
      assert.equal(String(given._id), String(doc._id));
      assert.equal(given.name, 'Ada Lovelace');
      assert.equal(given.email, 'ada@example.test');
      assert.equal(given.service, 'SEO');
      assert.equal(given.date, DATE);
      assert.equal(given.time, '14:30');
      const stored = await fresh(doc);
      for (const field of ['name', 'email', 'service', 'date', 'time']) assert.equal(stored[field], doc[field], field);
      assert.equal(stored.createdAt.getTime(), BOOKED_LONG_AGO.getTime());
    });

    test('older records still work: times saved as "9:05", "09:05:00" or with spaces, and records with no reminder fields', async () => {
      const start = at(`${DATE}T09:05:00-05:00`);
      const docs = [
        await insert({ time: '9:05' }),
        await insert({ time: '09:05:00', service: 'Development' }),
        await insert({ time: ' 09:05 ', service: 'SEO' }),
        await insertRaw({ date: DATE, time: '09:05', service: 'Other' }), // no reminder fields at all
        await insertRaw({ date: DATE, time: '09:05', service: 'Other', createdAt: undefined, updatedAt: undefined }),
      ];
      const rec = recorder();
      assert.deepEqual(await run(minus(start, DAY + MIN), rec.send), { sent: 0, failed: 0 });
      assert.deepEqual(await run(minus(start, DAY), rec.send), { sent: docs.length, failed: 0 });
      for (const doc of docs) assert.equal(rec.countFor(doc), 1, `time ${JSON.stringify(doc.time)}`);
      assert.deepEqual(await run(minus(start, HOUR), rec.send), { sent: 0, failed: 0 });
    });
  });

  // -------------------------------------------------------------------------
  describe('appointments booked less than 24 hours before they start never get a reminder', () => {
    const lateLeads = [
      ['1 minute', MIN], ['1 hour', HOUR], ['12 hours', 12 * HOUR], ['23 hours', 23 * HOUR],
      ['23 hours 59 minutes', DAY - MIN], ['24 hours less 1 second', DAY - SECOND], ['24 hours less 1 millisecond', DAY - 1],
    ];
    for (const [label, lead] of lateLeads) {
      test(`booked ${label} ahead: never`, async () => {
        const createdAt = minus(START, lead);
        const doc = await insert({ createdAt });
        const rec = recorder();
        const checks = [createdAt, plus(createdAt, 1), minus(START, 23 * HOUR), minus(START, 12 * HOUR), minus(START, HOUR), minus(START, MIN), minus(START, 1)]
          .filter((now) => now >= createdAt && now < START);
        assert.ok(checks.length >= 1);
        for (const now of checks) {
          assert.deepEqual(await run(now, rec.send), { sent: 0, failed: 0 }, `checked ${(START - now) / MIN} min before the start`);
        }
        assert.equal(rec.calls.length, 0);
        await assertUntouched(doc, label);
      });
    }

    const earlyLeads = [
      ['exactly 24 hours', DAY], ['24 hours and 1 millisecond', DAY + 1], ['24 hours and 1 minute', DAY + MIN],
      ['25 hours', 25 * HOUR], ['48 hours', 48 * HOUR], ['30 days', 30 * DAY],
    ];
    for (const [label, lead] of earlyLeads) {
      test(`booked ${label} ahead: gets one`, async () => {
        const doc = await insert({ createdAt: minus(START, lead) });
        const rec = recorder();
        assert.deepEqual(await run(WINDOW_OPENS, rec.send), { sent: 1, failed: 0 });
        assert.equal(rec.countFor(doc), 1);
        await assertSent(doc, WINDOW_OPENS, label);
      });
    }

    test('a late booking does not hold up the reminders of others in the same run', async () => {
      const late = await insert({ createdAt: minus(START, 2 * HOUR) });
      const early = await insert({ service: 'Development' });
      const rec = recorder();
      assert.deepEqual(await run(minus(START, HOUR), rec.send), { sent: 1, failed: 0 });
      assert.deepEqual(rec.ids(), [String(early._id)]);
      await assertUntouched(late);
    });
  });

  // -------------------------------------------------------------------------
  describe('a reminder is sent once only', () => {
    test('repeated checks through the whole window and beyond send it a single time', async () => {
      const doc = await insert();
      const rec = recorder();
      assert.deepEqual(await run(WINDOW_OPENS, rec.send), { sent: 1, failed: 0 });
      const later = [0, 0, 1, SECOND, MIN, 5 * MIN, 10 * MIN, 11 * MIN, 15 * MIN, HOUR, 6 * HOUR, 23 * HOUR, DAY - MIN, DAY - 1, DAY, DAY + HOUR];
      for (const offset of later) {
        assert.deepEqual(await run(plus(WINDOW_OPENS, offset), rec.send), { sent: 0, failed: 0 }, `re-check ${offset} ms later`);
      }
      assert.equal(rec.countFor(doc), 1);
      const stored = await fresh(doc);
      assert.equal(stored.reminderSentAt.getTime(), WINDOW_OPENS.getTime(), 'the first send time is kept');
      assert.equal(stored.reminderAttempts, 1);
    });

    test('an appointment already marked as reminded is left alone', async () => {
      const sentAt = minus(START, 20 * HOUR);
      const doc = await insert({ reminderSentAt: sentAt, reminderAttempts: 1 });
      const rec = recorder();
      for (const offset of [-DAY, -12 * HOUR, -MIN]) {
        assert.deepEqual(await run(plus(START, offset), rec.send), { sent: 0, failed: 0 });
      }
      assert.equal(rec.calls.length, 0);
      const stored = await fresh(doc);
      assert.equal(stored.reminderSentAt.getTime(), sentAt.getTime());
      assert.equal(stored.reminderAttempts, 1);
    });

    test('20 checks running at the same moment send exactly one reminder per appointment', async () => {
      const docs = [];
      for (let i = 0; i < 12; i += 1) {
        docs.push(await insert({ time: `${String(10 + (i % 6)).padStart(2, '0')}:${i % 2 ? '30' : '00'}`, service: ['Web Design', 'Development', 'SEO'][i % 3] }));
      }
      const now = minus(at(`${DATE}T10:00:00-05:00`), 2 * HOUR);
      const rng = prng(20);
      const rec = recorder(() => sleep(rng.int(1, 15)));
      const summaries = await Promise.all(Array.from({ length: 20 }, () => run(now, rec.send)));
      for (const doc of docs) assert.equal(rec.countFor(doc), 1, `appointment at ${doc.time} was sent ${rec.countFor(doc)} times`);
      assert.equal(rec.calls.length, docs.length);
      assert.equal(summaries.reduce((n, s) => n + s.sent, 0), docs.length, 'the runs together report each reminder once');
      assert.equal(summaries.reduce((n, s) => n + s.failed, 0), 0);
      for (const doc of docs) {
        await assertSent(doc, now);
        assert.equal((await fresh(doc)).reminderAttempts, 1);
      }
      // And nothing more afterwards.
      assert.deepEqual(await run(plus(now, 5 * MIN), rec.send), { sent: 0, failed: 0 });
      assert.equal(rec.calls.length, docs.length);
    });

    test('20 overlapping checks started a moment apart (different clocks) still send once each', async () => {
      const docs = [];
      for (let i = 0; i < 10; i += 1) docs.push(await insert({ time: `${String(8 + i).padStart(2, '0')}:15` }));
      const base = minus(at(`${DATE}T08:15:00-05:00`), HOUR);
      const rng = prng(21);
      const rec = recorder(() => sleep(rng.int(1, 12)));
      const runs = [];
      for (let i = 0; i < 20; i += 1) {
        runs.push(run(plus(base, i * 700), rec.send));
        if (i % 4 === 3) await sleep(3);
      }
      const summaries = await Promise.all(runs);
      for (const doc of docs) assert.equal(rec.countFor(doc), 1, `appointment at ${doc.time} was sent ${rec.countFor(doc)} times`);
      assert.equal(summaries.reduce((n, s) => n + s.sent, 0), docs.length);
    });

    test('a second check that starts while the first is still sending does not send the same reminder', async () => {
      const doc = await insert();
      const gate = deferred();
      const slow = recorder(() => gate.promise);
      const firstRun = run(WINDOW_OPENS, slow.send);
      await until(() => slow.calls.length === 1, { what: 'the first check to start sending' });

      const second = recorder();
      assert.deepEqual(await run(plus(WINDOW_OPENS, 30 * SECOND), second.send), { sent: 0, failed: 0 });
      assert.deepEqual(await run(plus(WINDOW_OPENS, 5 * MIN), second.send), { sent: 0, failed: 0 });
      assert.equal(second.calls.length, 0, 'the appointment is held by the first check');

      gate.resolve();
      assert.deepEqual(await firstRun, { sent: 1, failed: 0 });
      assert.deepEqual(await run(plus(WINDOW_OPENS, 6 * MIN), second.send), { sent: 0, failed: 0 });
      assert.equal(second.calls.length, 0);
      await assertSent(doc, WINDOW_OPENS);
    });
  });

  // -------------------------------------------------------------------------
  describe('when sending fails', () => {
    test('the appointment is not marked sent, the error is stored and the attempt is counted', async () => {
      const doc = await insert();
      const rec = recorder(() => { throw new Error('SMTP exploded'); });
      assert.deepEqual(await run(WINDOW_OPENS, rec.send), { sent: 0, failed: 1 });
      const stored = await fresh(doc);
      assert.equal(stored.reminderSentAt, null);
      assert.equal(stored.reminderError, 'SMTP exploded');
      assert.equal(stored.reminderAttempts, 1);
      assert.equal(stored.reminderClaimedAt, null, 'the claim is released so a later check can retry');
    });

    test('a very long error message is stored without breaking anything', async () => {
      const doc = await insert();
      const message = `Mail failure ${'x'.repeat(5000)}`;
      const rec = recorder(() => { throw new Error(message); });
      assert.deepEqual(await run(WINDOW_OPENS, rec.send), { sent: 0, failed: 1 });
      const stored = await fresh(doc);
      assert.equal(typeof stored.reminderError, 'string');
      assert.ok(stored.reminderError.startsWith('Mail failure xxx'));
      assert.ok(stored.reminderError.length <= message.length);
    });

    test('retries wait 5 minutes, then 15, then 60, then 60 again; success clears the error', async () => {
      const doc = await insert();
      let succeed = false;
      const rec = recorder((a, n) => { if (!succeed) throw new Error(`temporary failure #${n}`); });
      const state = async () => {
        const s = await fresh(doc);
        return { attempts: s.reminderAttempts, sent: s.reminderSentAt, error: s.reminderError, claimed: s.reminderClaimedAt };
      };
      const expectNoAttempt = async (now, why) => {
        const before = rec.calls.length;
        assert.deepEqual(await run(now, rec.send), { sent: 0, failed: 0 }, why);
        assert.equal(rec.calls.length, before, why);
      };
      const expectFailedAttempt = async (now, number) => {
        assert.deepEqual(await run(now, rec.send), { sent: 0, failed: 1 }, `attempt ${number} is made`);
        assert.equal(rec.calls.length, number, `attempt ${number} is made`);
        assert.deepEqual(await state(), { attempts: number, sent: null, error: `temporary failure #${number}`, claimed: null });
      };

      const t1 = WINDOW_OPENS;
      await expectFailedAttempt(t1, 1);
      await expectNoAttempt(t1, 'same instant');
      await expectNoAttempt(plus(t1, 1), '1 ms after the 1st failure');
      await expectNoAttempt(plus(t1, MIN), '1 min after the 1st failure');
      await expectNoAttempt(plus(t1, 5 * MIN - SECOND), '4:59 after the 1st failure');

      const t2 = plus(t1, 5 * MIN);
      await expectFailedAttempt(t2, 2);
      await expectNoAttempt(plus(t2, 5 * MIN), '5 min after the 2nd failure');
      await expectNoAttempt(plus(t2, 15 * MIN - SECOND), '14:59 after the 2nd failure');

      const t3 = plus(t2, 15 * MIN);
      await expectFailedAttempt(t3, 3);
      await expectNoAttempt(plus(t3, 5 * MIN), '5 min after the 3rd failure');
      await expectNoAttempt(plus(t3, 15 * MIN), '15 min after the 3rd failure');
      await expectNoAttempt(plus(t3, 60 * MIN - SECOND), '59:59 after the 3rd failure');

      const t4 = plus(t3, 60 * MIN);
      await expectFailedAttempt(t4, 4);
      await expectNoAttempt(plus(t4, 15 * MIN), '15 min after the 4th failure');
      await expectNoAttempt(plus(t4, 60 * MIN - SECOND), '59:59 after the 4th failure');

      const t5 = plus(t4, 60 * MIN);
      await expectFailedAttempt(t5, 5);
      await expectNoAttempt(plus(t5, 60 * MIN - SECOND), '59:59 after the 5th failure');

      succeed = true;
      const t6 = plus(t5, 60 * MIN);
      assert.deepEqual(await run(t6, rec.send), { sent: 1, failed: 0 });
      assert.equal(rec.calls.length, 6);
      const done = await fresh(doc);
      assert.equal(done.reminderSentAt.getTime(), t6.getTime());
      assert.equal(done.reminderError, null, 'success clears the stored error');
      assert.equal(done.reminderClaimedAt, null);
      assert.equal(done.reminderAttempts, 6);

      await expectNoAttempt(plus(t6, 5 * MIN), 'after success');
      await expectNoAttempt(plus(t6, 60 * MIN), 'after success');
      await expectNoAttempt(minus(START, MIN), 'after success');
    });

    test('a retry that comes late (well after the gap) is still made', async () => {
      const doc = await insert();
      let fail = true;
      const rec = recorder(() => { if (fail) throw new Error('temporary'); });
      await run(WINDOW_OPENS, rec.send);
      fail = false;
      assert.deepEqual(await run(plus(WINDOW_OPENS, 7 * HOUR), rec.send), { sent: 1, failed: 0 });
      assert.equal(rec.countFor(doc), 2);
      await assertSent(doc, plus(WINDOW_OPENS, 7 * HOUR));
    });

    test('a failure shortly before the start is retried if the gap ends in time', async () => {
      const doc = await insert();
      let fail = true;
      const rec = recorder(() => { if (fail) throw new Error('temporary'); });
      assert.deepEqual(await run(minus(START, 6 * MIN), rec.send), { sent: 0, failed: 1 });
      fail = false;
      assert.deepEqual(await run(minus(START, 2 * MIN), rec.send), { sent: 0, failed: 0 }, 'only 4 minutes later');
      assert.deepEqual(await run(minus(START, MIN), rec.send), { sent: 1, failed: 0 }, '5 minutes later, 1 minute before the start');
      assert.equal(rec.countFor(doc), 2);
    });

    test('nothing is retried once the appointment has started', async () => {
      const doc = await insert();
      const rec = recorder(() => { throw new Error('temporary'); });
      assert.deepEqual(await run(minus(START, 3 * MIN), rec.send), { sent: 0, failed: 1 });
      for (const offset of [0, 2 * MIN, 5 * MIN, HOUR, DAY]) {
        assert.deepEqual(await run(plus(START, offset), rec.send), { sent: 0, failed: 0 }, `${offset / MIN} min after the start`);
      }
      assert.equal(rec.countFor(doc), 1);
      const stored = await fresh(doc);
      assert.equal(stored.reminderSentAt, null);
      assert.equal(stored.reminderAttempts, 1);
    });

    const transientErrors = [
      ['a plain error', () => new Error('socket hang up')],
      ['ECONNECTION (server unreachable)', () => Object.assign(new Error('connect ECONNREFUSED'), { code: 'ECONNECTION' })],
      ['ETIMEDOUT', () => Object.assign(new Error('Connection timeout'), { code: 'ETIMEDOUT' })],
      ['ESOCKET', () => Object.assign(new Error('read ECONNRESET'), { code: 'ESOCKET' })],
      ['EDNS', () => Object.assign(new Error('getaddrinfo ENOTFOUND'), { code: 'EDNS' })],
      ['EAUTH with SMTP 535', () => Object.assign(new Error('Invalid login'), { code: 'EAUTH', responseCode: 535 })],
      ['SMTP 421 (service not available)', () => Object.assign(new Error('421 try again later'), { responseCode: 421 })],
      ['SMTP 450 while sending the message', () => Object.assign(new Error('450 mailbox busy'), { code: 'EMESSAGE', responseCode: 450 })],
      ['SMTP 451 (local error)', () => Object.assign(new Error('451 local error'), { responseCode: 451 })],
      ['SMTP 452 (insufficient storage)', () => Object.assign(new Error('452 insufficient storage'), { responseCode: 452 })],
      ['SMTP 454 (temporary authentication failure)', () => Object.assign(new Error('454 temporary failure'), { code: 'EAUTH', responseCode: 454 })],
    ];
    for (const [label, makeError] of transientErrors) {
      test(`temporary failure, ${label}: retried after the gap`, async () => {
        const doc = await insert();
        let fail = true;
        const rec = recorder(() => { if (fail) throw makeError(); });
        assert.deepEqual(await run(WINDOW_OPENS, rec.send), { sent: 0, failed: 1 });
        fail = false;
        assert.deepEqual(await run(plus(WINDOW_OPENS, 5 * MIN - SECOND), rec.send), { sent: 0, failed: 0 }, 'not before 5 minutes');
        assert.deepEqual(await run(plus(WINDOW_OPENS, 5 * MIN), rec.send), { sent: 1, failed: 0 }, 'retried after 5 minutes');
        assert.equal(rec.countFor(doc), 2);
        await assertSent(doc, plus(WINDOW_OPENS, 5 * MIN));
      });
    }

    const permanentErrors = [
      ['nodemailer code EENVELOPE', () => Object.assign(new Error('all recipients were rejected'), { code: 'EENVELOPE' })],
      ['SMTP 550 (mailbox unavailable)', () => Object.assign(new Error('550 mailbox unavailable'), { responseCode: 550 })],
      ['EENVELOPE with SMTP 550', () => refusedAddress()],
      ['SMTP 551 (user not local)', () => Object.assign(new Error('551 user not local'), { responseCode: 551 })],
      ['SMTP 553 (mailbox name not allowed)', () => Object.assign(new Error('553 mailbox name not allowed'), { responseCode: 553 })],
      ['EENVELOPE with SMTP 554', () => refusedAddress({ responseCode: 554 })],
    ];
    for (const [label, makeError] of permanentErrors) {
      test(`refused address, ${label}: never retried`, async () => {
        const doc = await insert();
        const rec = recorder(() => { throw makeError(); });
        assert.deepEqual(await run(WINDOW_OPENS, rec.send), { sent: 0, failed: 1 });
        const first = await fresh(doc);
        assert.equal(first.reminderSentAt, null);
        assert.equal(first.reminderAttempts, 1);
        assert.ok(first.reminderError && first.reminderError.length > 0, 'the reason is stored');
        assert.equal(first.reminderClaimedAt, null);

        for (const offset of [1, 5 * MIN, 15 * MIN, 20 * MIN, 60 * MIN, 80 * MIN, 6 * HOUR, 23 * HOUR, DAY - MIN, DAY - 1, DAY, DAY + HOUR]) {
          assert.deepEqual(await run(plus(WINDOW_OPENS, offset), rec.send), { sent: 0, failed: 0 }, `checked again ${offset / MIN} min later`);
        }
        assert.equal(rec.countFor(doc), 1, 'only the first attempt was ever made');
        const last = await fresh(doc);
        assert.equal(last.reminderSentAt, null);
        assert.equal(last.reminderAttempts, 1);
        assert.equal(last.reminderError, first.reminderError);
      });
    }

    test('a refused address on a retry (after a temporary failure) ends the retries', async () => {
      const doc = await insert();
      const rec = recorder((a, n) => { throw n === 1 ? new Error('temporary') : refusedAddress(); });
      assert.deepEqual(await run(WINDOW_OPENS, rec.send), { sent: 0, failed: 1 });
      assert.deepEqual(await run(plus(WINDOW_OPENS, 5 * MIN), rec.send), { sent: 0, failed: 1 });
      for (const offset of [20 * MIN, 80 * MIN, 12 * HOUR, DAY - MIN]) {
        assert.deepEqual(await run(plus(WINDOW_OPENS, offset), rec.send), { sent: 0, failed: 0 });
      }
      assert.equal(rec.countFor(doc), 2);
      assert.equal((await fresh(doc)).reminderAttempts, 2);
    });

    test('one failing appointment does not stop the others in the same run', async () => {
      const docs = [];
      for (let i = 0; i < 7; i += 1) docs.push(await insert({ time: `1${i}:00`, name: `Batch ${i}` }));
      const now = minus(at(`${DATE}T10:00:00-05:00`), HOUR);
      const failing = new Map([
        [String(docs[0]._id), () => new Error('temporary failure on the very first one')],
        [String(docs[2]._id), () => refusedAddress()],
        [String(docs[3]._id), () => Object.assign(new Error('timeout'), { code: 'ETIMEDOUT' })],
        [String(docs[6]._id), () => new Error('temporary failure on the very last one')],
      ]);
      const rec = recorder((a) => {
        const make = failing.get(String(a._id));
        if (make) throw make();
      });
      assert.deepEqual(await run(now, rec.send), { sent: 3, failed: 4 });
      assert.equal(rec.calls.length, 7, 'every due appointment was attempted');
      for (const doc of docs) {
        const stored = await fresh(doc);
        assert.equal(stored.reminderAttempts, 1, doc.name);
        assert.equal(stored.reminderClaimedAt, null, doc.name);
        if (failing.has(String(doc._id))) {
          assert.equal(stored.reminderSentAt, null, doc.name);
          assert.ok(stored.reminderError, doc.name);
        } else {
          assert.equal(stored.reminderSentAt.getTime(), now.getTime(), doc.name);
          assert.equal(stored.reminderError, null, doc.name);
        }
      }
    });

    test('a send that rejects with something that is not an Error is still handled as a failure', async () => {
      const bad = await insert({ time: '10:00' });
      const good = await insert({ time: '11:00' });
      const now = minus(at(`${DATE}T10:00:00-05:00`), HOUR);
      // eslint-disable-next-line prefer-promise-reject-errors
      const rec = recorder((a) => (String(a._id) === String(bad._id) ? Promise.reject('plain string rejection') : undefined));
      assert.deepEqual(await run(now, rec.send), { sent: 1, failed: 1 });
      const stored = await fresh(bad);
      assert.equal(stored.reminderSentAt, null);
      assert.equal(stored.reminderAttempts, 1);
      assert.equal(stored.reminderClaimedAt, null);
      assert.equal(typeof stored.reminderError, 'string');
      await assertSent(good, now);
    });
  });

  // -------------------------------------------------------------------------
  describe('claims left behind by a check that never finished', () => {
    test('a claim made 11 minutes ago with no result is taken over', async () => {
      const now = minus(START, 6 * HOUR);
      const doc = await insert({ reminderClaimedAt: minus(now, 11 * MIN), reminderAttempts: 1 });
      const rec = recorder();
      assert.deepEqual(await run(now, rec.send), { sent: 1, failed: 0 });
      assert.equal(rec.countFor(doc), 1);
      await assertSent(doc, now);
      assert.equal((await fresh(doc)).reminderAttempts, 2);
    });

    test('a claim made 2 minutes ago is respected', async () => {
      const now = minus(START, 6 * HOUR);
      const claimedAt = minus(now, 2 * MIN);
      const doc = await insert({ reminderClaimedAt: claimedAt, reminderAttempts: 1 });
      const rec = recorder();
      assert.deepEqual(await run(now, rec.send), { sent: 0, failed: 0 });
      assert.equal(rec.calls.length, 0);
      const stored = await fresh(doc);
      assert.equal(stored.reminderClaimedAt.getTime(), claimedAt.getTime(), 'the other check keeps its claim');
      assert.equal(stored.reminderAttempts, 1);
      assert.equal(stored.reminderSentAt, null);
    });

    const claimAges = [
      ['1 second', SECOND, false], ['5 minutes', 5 * MIN, false], ['9 minutes 59 seconds', 10 * MIN - SECOND, false],
      ['10 minutes 1 second', 10 * MIN + SECOND, true], ['11 minutes', 11 * MIN, true], ['3 hours', 3 * HOUR, true],
    ];
    for (const [label, age, takenOver] of claimAges) {
      test(`a claim ${label} old is ${takenOver ? 'taken over' : 'left alone'}`, async () => {
        const now = minus(START, 6 * HOUR);
        const doc = await insert({ reminderClaimedAt: minus(now, age), reminderAttempts: 1 });
        const rec = recorder();
        assert.deepEqual(await run(now, rec.send), { sent: takenOver ? 1 : 0, failed: 0 });
        assert.equal(rec.countFor(doc), takenOver ? 1 : 0);
      });
    }

    test('a check that died while sending: the reminder goes out once its claim is over 10 minutes old', async () => {
      const doc = await insert();
      const gate = deferred();
      const dead = recorder(() => gate.promise); // never answers until the end of the test
      const deadRun = run(WINDOW_OPENS, dead.send);
      await until(() => dead.calls.length === 1, { what: 'the first check to claim the appointment' });

      const rec = recorder();
      for (const offset of [SECOND, 2 * MIN, 5 * MIN, 10 * MIN - SECOND]) {
        assert.deepEqual(await run(plus(WINDOW_OPENS, offset), rec.send), { sent: 0, failed: 0 }, `${offset / MIN} min later`);
      }
      assert.equal(rec.calls.length, 0, 'the claim is still fresh');

      const takeover = plus(WINDOW_OPENS, 11 * MIN);
      assert.deepEqual(await run(takeover, rec.send), { sent: 1, failed: 0 });
      assert.equal(rec.countFor(doc), 1);
      await assertSent(doc, takeover);

      // The first check finally reports a failure. The reminder that did go out must stay recorded.
      gate.reject(new Error('the connection died long ago'));
      assert.deepEqual(await deadRun, { sent: 0, failed: 1 });
      assert.ok((await fresh(doc)).reminderSentAt instanceof Date, 'the reminder stays marked as sent');
      for (const offset of [12 * MIN, 20 * MIN, 2 * HOUR, 23 * HOUR]) {
        assert.deepEqual(await run(plus(WINDOW_OPENS, offset), rec.send), { sent: 0, failed: 0 });
      }
      assert.equal(rec.countFor(doc), 1, 'no second reminder');
    });

    test('a taken-over claim that fails again is recorded and retried like any other failure', async () => {
      const now = minus(START, 6 * HOUR);
      const doc = await insert({ reminderClaimedAt: minus(now, 30 * MIN), reminderAttempts: 1 });
      let fail = true;
      const rec = recorder(() => { if (fail) throw new Error('still failing'); });
      assert.deepEqual(await run(now, rec.send), { sent: 0, failed: 1 });
      const stored = await fresh(doc);
      assert.equal(stored.reminderError, 'still failing');
      assert.equal(stored.reminderClaimedAt, null);
      assert.equal(stored.reminderSentAt, null);
      assert.deepEqual(await run(plus(now, MIN), rec.send), { sent: 0, failed: 0 }, 'not retried a minute later');
      fail = false;
      assert.deepEqual(await run(plus(now, HOUR), rec.send), { sent: 1, failed: 0 });
      await assertSent(doc, plus(now, HOUR));
    });
  });

  // -------------------------------------------------------------------------
  describe('overlapping checks and failures', () => {
    // Two checks overlap. The slow one is still busy with its first appointment while the other
    // one tries the second appointment and fails. When the slow check moves on, it must respect
    // that failure instead of trying the same appointment again at once.
    async function overlap(makeError) {
      const first = await insert({ time: '14:00' });
      const second = await insert({ time: '15:00', service: 'Development' });
      const now = minus(START, 2 * HOUR);
      const attempts = [];
      const gate = deferred();
      let held = null;
      const slowSend = async (a) => {
        attempts.push({ id: String(a._id), by: 'slow check' });
        if (!held) { held = String(a._id); await gate.promise; }
      };
      const failingSend = async (a) => {
        attempts.push({ id: String(a._id), by: 'other check' });
        throw makeError();
      };
      const slowRun = run(now, slowSend);
      await until(() => held, { what: 'the slow check to start sending' });
      const otherSummary = await run(now, failingSend);
      const otherId = [first, second].map((d) => String(d._id)).find((id) => id !== held);
      assert.deepEqual(attempts.filter((x) => x.by === 'other check').map((x) => x.id), [otherId], 'the other check tried only the free appointment');
      assert.deepEqual(otherSummary, { sent: 0, failed: 1 });
      gate.resolve();
      await slowRun;
      return { attempts, otherId, now, other: String(first._id) === otherId ? first : second };
    }

    test('a temporary failure recorded by one check is not retried at once by a check already in progress', async () => {
      const { attempts, otherId, other } = await overlap(() => new Error('temporary failure'));
      const tries = attempts.filter((x) => x.id === otherId);
      assert.equal(tries.length, 1, `the failed reminder was attempted ${tries.length} times at the same instant (by: ${tries.map((x) => x.by).join(', ')}); a failed send must wait at least 5 minutes`);
      assert.equal((await fresh(other)).reminderAttempts, 1);
    });

    test('a refused address recorded by one check is not tried again by a check already in progress', async () => {
      const { attempts, otherId, other } = await overlap(() => refusedAddress());
      const tries = attempts.filter((x) => x.id === otherId);
      assert.equal(tries.length, 1, `the refused address was attempted ${tries.length} times (by: ${tries.map((x) => x.by).join(', ')}); a refused address must not be retried`);
      const stored = await fresh(other);
      assert.equal(stored.reminderAttempts, 1);
      assert.equal(stored.reminderSentAt, null);
    });
  });

  // -------------------------------------------------------------------------
  describe('records with an unusable date or time', () => {
    // Monday 2027-03-01 follows Sunday 2027-02-28: impossible dates like 02-30 fall inside the
    // range of days the job looks at, so they really reach the date handling.
    const GOOD_DATE = '2027-02-28';
    const goodStart = at('2027-02-28T14:00:00-05:00');
    const now = minus(goodStart, DAY);

    test('they are skipped, and the usable appointments around them are still reminded', async () => {
      const firstGood = await insert({ date: GOOD_DATE, time: '14:00', name: 'First good' });
      const broken = [
        ['time in words', await insert({ date: GOOD_DATE, time: 'banana' })],
        ['empty time', await insert({ date: GOOD_DATE, time: '' })],
        ['hour 24', await insert({ date: GOOD_DATE, time: '24:00' })],
        ['hour 25', await insert({ date: GOOD_DATE, time: '25:00' })],
        ['minute 60', await insert({ date: GOOD_DATE, time: '14:60' })],
        ['12-hour text', await insert({ date: GOOD_DATE, time: '2:00 PM' })],
        ['hour only', await insert({ date: GOOD_DATE, time: '14' })],
        ['negative hour', await insert({ date: GOOD_DATE, time: '-1:00' })],
        ['time with a script', await insert({ date: GOOD_DATE, time: '<script>14:00</script>' })],
        ['time is null', await insertRaw({ date: GOOD_DATE, time: null })],
        ['time is missing', await insertRaw({ date: GOOD_DATE })],
        ['time is a number', await insertRaw({ date: GOOD_DATE, time: 1400 })],
        ['time is an object', await insertRaw({ date: GOOD_DATE, time: { hour: 14, minute: 0 } })],
        ['time is a list', await insertRaw({ date: GOOD_DATE, time: ['14:00'] })],
        ['February 29 in a non-leap year', await insert({ date: '2027-02-29', time: '14:00' })],
        ['February 30', await insert({ date: '2027-02-30', time: '14:00' })],
        ['February 31', await insert({ date: '2027-02-31', time: '14:00' })],
        ['date with trailing text', await insert({ date: '2027-02-28x', time: '14:00' })],
        ['date with a time attached', await insert({ date: '2027-02-28T14:00', time: '14:00' })],
        ['date without leading zeros', await insert({ date: '2027-2-28', time: '14:00' })],
        ['day-first date', await insert({ date: '28/02/2027', time: '14:00' })],
        ['empty date', await insert({ date: '', time: '14:00' })],
        ['date is null', await insertRaw({ date: null, time: '14:00' })],
        ['date is missing', await insertRaw({ time: '14:00' })],
        ['date is a Date object', await insertRaw({ date: goodStart, time: '14:00' })],
        ['date is a number', await insertRaw({ date: 20270228, time: '14:00' })],
      ];
      const lastGood = await insert({ date: GOOD_DATE, time: '14:00', service: 'SEO', name: 'Last good' });

      const rec = recorder();
      const summary = await run(now, rec.send);
      assert.deepEqual(summary, { sent: 2, failed: 0 });
      assert.deepEqual(rec.ids().sort(), [String(firstGood._id), String(lastGood._id)].sort());
      for (const [label, doc] of broken) {
        assert.equal(rec.countFor(doc), 0, label);
        await assertUntouched(doc, label);
      }

      // Checking again and again over the following two days never fails and never sends them.
      for (let h = 1; h <= 50; h += 1) {
        assert.deepEqual(await run(plus(now, h * HOUR), rec.send), { sent: 0, failed: 0 }, `${h} hours later`);
      }
      assert.equal(rec.calls.length, 2);
    });
  });

  // -------------------------------------------------------------------------
  describe('daylight-saving days in America/Toronto', () => {
    const cases = [
      // [what, date, time, real start instant]
      ['spring forward day, 10:00 (the day before is only 23 hours long on the clock)', '2027-03-14', '10:00', '2027-03-14T14:00:00Z'],
      ['spring forward day, 01:30 (before the clocks change)', '2027-03-14', '01:30', '2027-03-14T06:30:00Z'],
      ['spring forward day, 03:30 (just after the clocks change)', '2027-03-14', '03:30', '2027-03-14T07:30:00Z'],
      ['the night after spring forward, 01:30', '2027-03-15', '01:30', '2027-03-15T05:30:00Z'],
      ['the evening before spring forward, 23:30', '2027-03-13', '23:30', '2027-03-14T04:30:00Z'],
      ['fall back day, 10:00 (the day before is 25 hours long on the clock)', '2027-11-07', '10:00', '2027-11-07T15:00:00Z'],
      ['fall back day, 00:30 (before the clocks change)', '2027-11-07', '00:30', '2027-11-07T04:30:00Z'],
      ['fall back day, 02:30 (after the clocks change)', '2027-11-07', '02:30', '2027-11-07T07:30:00Z'],
      ['the night after fall back, 00:30', '2027-11-08', '00:30', '2027-11-08T05:30:00Z'],
      ['the evening before fall back, 23:30', '2027-11-06', '23:30', '2027-11-07T03:30:00Z'],
    ];
    for (const [what, date, time, startIso] of cases) {
      test(`${what}: the 24 hours are real hours`, async () => {
        const start = at(startIso);
        assert.deepEqual(wallClock(start), { date, time }, 'fixture check');
        const doc = await insert({ date, time });
        const rec = recorder();
        for (const early of [DAY + HOUR, DAY + MIN, DAY + SECOND]) {
          assert.deepEqual(await run(minus(start, early), rec.send), { sent: 0, failed: 0 }, `${early / MIN} real minutes before the start is too early`);
        }
        assert.equal(rec.calls.length, 0);
        assert.deepEqual(await run(minus(start, DAY), rec.send), { sent: 1, failed: 0 }, 'due exactly 24 real hours before');
        assert.equal(rec.countFor(doc), 1);

        await Appointment.deleteMany({});
        const late = await insert({ date, time });
        const recLate = recorder();
        assert.deepEqual(await run(minus(start, DAY - HOUR), recLate.send), { sent: 1, failed: 0 }, 'due 23 real hours before');
        assert.equal(recLate.countFor(late), 1);

        await Appointment.deleteMany({});
        const last = await insert({ date, time });
        const recLast = recorder();
        assert.deepEqual(await run(minus(start, MIN), recLast.send), { sent: 1, failed: 0 }, 'still due 1 minute before the real start');
        assert.equal(recLast.countFor(last), 1);

        await Appointment.deleteMany({});
        const over = await insert({ date, time });
        const recOver = recorder();
        assert.deepEqual(await run(start, recOver.send), { sent: 0, failed: 0 }, 'not due at the real start');
        assert.deepEqual(await run(plus(start, HOUR), recOver.send), { sent: 0, failed: 0 });
        await assertUntouched(over);
      });
    }

    test('fall back: 25 clock-hours before a 10:00 appointment is too early, at 10:00 the day before nothing is sent', async () => {
      const doc = await insert({ date: '2027-11-07', time: '10:00' }); // starts 15:00 UTC
      const rec = recorder();
      // 10:00 on the 6th is still daylight time (14:00 UTC): 25 real hours before the start.
      assert.deepEqual(wallClock(at('2027-11-06T14:00:00Z')), { date: '2027-11-06', time: '10:00' });
      assert.deepEqual(await run(at('2027-11-06T14:00:00Z'), rec.send), { sent: 0, failed: 0 });
      assert.deepEqual(await run(at('2027-11-06T14:59:00Z'), rec.send), { sent: 0, failed: 0 });
      assert.equal(rec.calls.length, 0);
      assert.deepEqual(await run(at('2027-11-06T15:00:00Z'), rec.send), { sent: 1, failed: 0 });
      assert.equal(rec.countFor(doc), 1);
    });

    test('spring forward: at 09:00 the day before, a 10:00 appointment is exactly 24 real hours away and is reminded', async () => {
      const doc = await insert({ date: '2027-03-14', time: '10:00' }); // starts 14:00 UTC
      const rec = recorder();
      assert.deepEqual(wallClock(at('2027-03-13T14:00:00Z')), { date: '2027-03-13', time: '09:00' });
      assert.deepEqual(await run(at('2027-03-13T13:59:00Z'), rec.send), { sent: 0, failed: 0 });
      assert.deepEqual(await run(at('2027-03-13T14:00:00Z'), rec.send), { sent: 1, failed: 0 });
      assert.equal(rec.countFor(doc), 1);
    });

    test('the "booked less than 24 hours ahead" rule also counts real hours on those days', async () => {
      // Spring forward, 10:00 appointment (14:00 UTC on the 14th).
      const springLate = await insert({ date: '2027-03-14', time: '10:00', createdAt: at('2027-03-13T14:30:00Z') }); // 09:30 the day before: 24.5 clock-hours, 23.5 real hours
      const springOk = await insert({ date: '2027-03-14', time: '10:00', service: 'SEO', createdAt: at('2027-03-13T14:00:00Z') }); // exactly 24 real hours
      const rec = recorder();
      for (const iso of ['2027-03-13T14:30:00Z', '2027-03-13T18:00:00Z', '2027-03-14T13:59:00Z']) await run(at(iso), rec.send);
      assert.equal(rec.countFor(springLate), 0, 'booked 23.5 real hours ahead: no reminder');
      assert.equal(rec.countFor(springOk), 1, 'booked exactly 24 real hours ahead: reminder');

      // Fall back, 10:00 appointment (15:00 UTC on the 7th).
      const fallOk = await insert({ date: '2027-11-07', time: '10:00', createdAt: at('2027-11-06T14:30:00Z') }); // 10:30 the day before: 23.5 clock-hours, 24.5 real hours
      const fallLate = await insert({ date: '2027-11-07', time: '10:00', service: 'SEO', createdAt: at('2027-11-06T15:30:00Z') }); // 23.5 real hours
      const recFall = recorder();
      for (const iso of ['2027-11-06T15:00:00Z', '2027-11-06T15:30:00Z', '2027-11-07T03:00:00Z', '2027-11-07T14:59:00Z']) await run(at(iso), recFall.send);
      assert.equal(recFall.countFor(fallOk), 1, 'booked 24.5 real hours ahead: reminder');
      assert.equal(recFall.countFor(fallLate), 0, 'booked 23.5 real hours ahead: no reminder');
    });

    test('02:30 on the spring-forward day (a time the clocks skip) still gets exactly one reminder, about a day ahead', async () => {
      const doc = await insert({ date: '2027-03-14', time: '02:30' });
      const rec = recorder();
      const sentAt = [];
      for (let t = at('2027-03-13T04:00:00Z').getTime(); t <= at('2027-03-14T10:00:00Z').getTime(); t += 5 * MIN) {
        const summary = await run(new Date(t), rec.send);
        if (summary.sent) sentAt.push(new Date(t).toISOString());
        assert.equal(summary.failed, 0);
      }
      assert.equal(rec.countFor(doc), 1, 'exactly one reminder');
      // Read as 01:30 standard time or as 03:30 daylight time, the reminder belongs in this hour.
      assert.ok(sentAt[0] >= '2027-03-13T06:30:00.000Z' && sentAt[0] <= '2027-03-13T07:30:00.000Z', `sent at ${sentAt[0]}`);
    });

    test('01:30 on the fall-back day (a time that happens twice) still gets exactly one reminder, about a day ahead', async () => {
      const doc = await insert({ date: '2027-11-07', time: '01:30' });
      const rec = recorder();
      const sentAt = [];
      for (let t = at('2027-11-06T03:00:00Z').getTime(); t <= at('2027-11-07T09:00:00Z').getTime(); t += 5 * MIN) {
        const summary = await run(new Date(t), rec.send);
        if (summary.sent) sentAt.push(new Date(t).toISOString());
        assert.equal(summary.failed, 0);
      }
      assert.equal(rec.countFor(doc), 1, 'exactly one reminder');
      assert.ok(sentAt[0] >= '2027-11-06T05:30:00.000Z' && sentAt[0] <= '2027-11-06T06:30:00.000Z', `sent at ${sentAt[0]}`);
    });
  });

  // -------------------------------------------------------------------------
  describe('large batches', () => {
    function dueBatch(now, count, tag) {
      const docs = [];
      for (let i = 0; i < count; i += 1) {
        const start = plus(now, (i + 1) * 4 * MIN); // 4 minutes to 20 hours from now
        docs.push(build({ ...wallClock(start), name: `${tag} ${i}`, email: `${tag}${i}@example.test`, service: ['Web Design', 'Development', 'SEO'][i % 3] }));
      }
      return docs;
    }

    test('300 due appointments are all reminded exactly once', async () => {
      const now = at('2027-02-10T17:00:00Z');
      const docs = dueBatch(now, 300, 'batch');
      await Appointment.collection.insertMany(docs);
      const rec = recorder();
      assert.deepEqual(await run(now, rec.send), { sent: 300, failed: 0 });
      assert.equal(rec.calls.length, 300);
      assert.equal(new Set(rec.ids()).size, 300, 'no appointment twice');
      assert.deepEqual([...new Set(rec.ids())].sort(), docs.map((d) => String(d._id)).sort(), 'no appointment missed');
      assert.equal(await Appointment.countDocuments({ reminderSentAt: now, reminderClaimedAt: null, reminderAttempts: 1 }), 300);
      assert.deepEqual(await run(plus(now, MIN), rec.send), { sent: 0, failed: 0 });
      assert.deepEqual(await run(plus(now, 15 * MIN), rec.send), { sent: 0, failed: 0 });
      assert.equal(rec.calls.length, 300);
    });

    test('300 due appointments with 6 checks running at once: still exactly once each', async () => {
      const now = at('2027-02-10T17:00:00Z');
      const docs = dueBatch(now, 300, 'crowd');
      await Appointment.collection.insertMany(docs);
      const rec = recorder();
      const summaries = await Promise.all(Array.from({ length: 6 }, () => run(now, rec.send)));
      assert.equal(summaries.reduce((n, s) => n + s.sent, 0), 300);
      assert.equal(summaries.reduce((n, s) => n + s.failed, 0), 0);
      assert.equal(rec.calls.length, 300);
      assert.equal(new Set(rec.ids()).size, 300);
      assert.equal(await Appointment.countDocuments({ reminderSentAt: { $ne: null }, reminderClaimedAt: null, reminderAttempts: 1 }), 300);
    });

    test('300 due appointments where every seventh fails: the rest are sent, the failures are retried later', async () => {
      const now = at('2027-02-10T17:00:00Z');
      const docs = dueBatch(now, 300, 'mixed');
      await Appointment.collection.insertMany(docs);
      const failingIds = new Set(docs.filter((d, i) => i % 7 === 0).map((d) => String(d._id)));
      let failing = true;
      const rec = recorder((a) => { if (failing && failingIds.has(String(a._id))) throw new Error('temporary'); });
      assert.deepEqual(await run(now, rec.send), { sent: 300 - failingIds.size, failed: failingIds.size });
      failing = false;
      // 4 minutes later nothing is retried yet (the first appointment of the batch has started by then).
      assert.deepEqual(await run(plus(now, 4 * MIN - SECOND), rec.send), { sent: 0, failed: 0 });
      const retry = await run(plus(now, 5 * MIN), rec.send);
      // The appointment that started 4 minutes after `now` can no longer be reminded.
      assert.deepEqual(retry, { sent: failingIds.size - 1, failed: 0 });
      assert.equal(await Appointment.countDocuments({ reminderSentAt: { $ne: null } }), 299);
      const counts = new Map();
      for (const id of rec.ids()) counts.set(id, (counts.get(id) || 0) + 1);
      for (const doc of docs) {
        const id = String(doc._id);
        const expected = failingIds.has(id) ? (doc === docs[0] ? 1 : 2) : 1;
        assert.equal(counts.get(id), expected, doc.name);
      }
    });
  });

  // -------------------------------------------------------------------------
  // A randomised simulation checked against an independent model of the rules:
  // appointments are booked over time, the job runs every ~5 minutes for two days,
  // sends fail according to a plan made in advance.
  describe('simulation against a model of the rules', () => {
    const gapAfterFailure = (n) => [5 * MIN, 15 * MIN, 60 * MIN][Math.min(n, 3) - 1];

    async function simulate({ seed, t0, hours, count, skipStart = () => false }) {
      const rng = prng(seed);
      const plans = [];
      for (let i = 0; i < count; i += 1) {
        let start;
        do { start = plus(t0, rng.int(-6 * 60, (hours + 30) * 60) * MIN); } while (skipStart(start));
        const kind = rng.pick(['late', 'late', 'edge', 'early', 'early', 'early', 'early', 'early']);
        const lead = kind === 'late' ? rng.int(1, 24 * 60 - 1) * MIN : kind === 'edge' ? DAY : rng.int(24 * 60 + 1, 20 * 24 * 60) * MIN;
        const createdAt = minus(start, lead);
        const roll = rng.next();
        // How this customer's reminder will go: fail a few times then work, or hit a refused address.
        const outcome = roll < 0.1 ? { refusedOnAttempt: rng.int(1, 3) } : { failuresFirst: roll < 0.45 ? rng.int(1, 5) : 0 };
        const special = rng.next();
        plans.push({
          i,
          start,
          createdAt,
          outcome,
          alreadyReminded: special < 0.05,
          unusable: special >= 0.05 && special < 0.1,
          inserted: false,
          id: null,
          attempts: [],
        });
      }
      const byId = new Map();

      const ticks = [];
      let clock = t0.getTime();
      const end = t0.getTime() + hours * HOUR;
      while (clock <= end) {
        ticks.push(clock);
        clock += 5 * MIN + rng.int(0, 20) * SECOND; // the timer drifts a little
      }

      const outcomeOf = (plan, n) => {
        if (plan.outcome.refusedOnAttempt) return n < plan.outcome.refusedOnAttempt ? 'temporary' : 'refused';
        return n <= plan.outcome.failuresFirst ? 'temporary' : 'ok';
      };
      let now = null;
      const send = async (a) => {
        const plan = byId.get(String(a._id));
        const outcome = outcomeOf(plan, plan.attempts.length + 1);
        plan.attempts.push({ at: now.getTime(), outcome });
        if (outcome === 'temporary') throw new Error('simulated temporary failure');
        if (outcome === 'refused') throw refusedAddress();
      };

      for (const tick of ticks) {
        now = new Date(tick);
        const arriving = plans.filter((p) => !p.inserted && p.createdAt.getTime() <= tick);
        if (arriving.length) {
          const docs = arriving.map((p) => {
            const wall = wallClock(p.start);
            const doc = build({
              date: wall.date,
              time: p.unusable ? 'not a time' : wall.time,
              createdAt: p.createdAt,
              name: `Sim ${seed}-${p.i}`,
              service: ['Web Design', 'Development', 'SEO'][p.i % 3],
              ...(p.alreadyReminded ? { reminderSentAt: p.createdAt, reminderAttempts: 1 } : {}),
            });
            p.inserted = true;
            p.id = String(doc._id);
            byId.set(p.id, p);
            return doc;
          });
          await Appointment.collection.insertMany(docs);
        }
        await sendDueReminders({ now, send });
      }

      // The model: what the rules say must have happened.
      let reminded = 0; let attemptsTotal = 0;
      const stored = new Map((await Appointment.collection.find({}).toArray()).map((d) => [String(d._id), d]));
      for (const plan of plans) {
        const expected = [];
        const eligible = plan.inserted && !plan.alreadyReminded && !plan.unusable
          && plan.start.getTime() - plan.createdAt.getTime() >= DAY;
        if (eligible) {
          let notBefore = -Infinity;
          for (const tick of ticks) {
            const untilStart = plan.start.getTime() - tick;
            if (untilStart <= 0) break;
            if (untilStart > DAY || tick < notBefore) continue;
            const outcome = outcomeOf(plan, expected.length + 1);
            expected.push({ at: tick, outcome });
            if (outcome !== 'temporary') break;
            notBefore = tick + gapAfterFailure(expected.length);
          }
        }
        const label = `seed ${seed}, appointment ${plan.i} (starts ${plan.start.toISOString()}, booked ${plan.createdAt.toISOString()})`;
        assert.deepEqual(
          plan.attempts.map((x) => `${new Date(x.at).toISOString()} ${x.outcome}`),
          expected.map((x) => `${new Date(x.at).toISOString()} ${x.outcome}`),
          `attempts for ${label}`,
        );
        attemptsTotal += expected.length;
        if (!plan.inserted) continue;
        const doc = stored.get(plan.id);
        assert.ok(doc, `${label} is still stored`);
        if (plan.alreadyReminded) continue;
        const last = expected[expected.length - 1];
        assert.equal(doc.reminderAttempts ?? 0, expected.length, `attempt count for ${label}`);
        assert.equal(doc.reminderClaimedAt ?? null, null, `no claim left on ${label}`);
        if (last?.outcome === 'ok') {
          reminded += 1;
          assert.equal(doc.reminderSentAt?.getTime(), last.at, `sent time for ${label}`);
          assert.equal(doc.reminderError ?? null, null, `no error left on ${label}`);
        } else {
          assert.equal(doc.reminderSentAt ?? null, null, `${label} is not marked sent`);
          if (last) assert.ok(doc.reminderError, `error stored for ${label}`);
          else assert.equal(doc.reminderError ?? null, null, `no error on ${label}`);
        }
      }
      return { reminded, attemptsTotal, ticks: ticks.length, inserted: plans.filter((p) => p.inserted).length };
    }

    test('an ordinary winter week (seed 101)', async () => {
      const result = await simulate({ seed: 101, t0: at('2027-02-01T05:00:00Z'), hours: 48, count: 140 });
      assert.ok(result.reminded >= 20, `the simulation exercised real sends (${JSON.stringify(result)})`);
      assert.ok(result.attemptsTotal > result.reminded, 'and real failures');
    });

    test('across the spring-forward weekend (seed 202)', async () => {
      const result = await simulate({ seed: 202, t0: at('2027-03-13T00:00:00Z'), hours: 48, count: 140 });
      assert.ok(result.reminded >= 20, JSON.stringify(result));
    });

    test('across the fall-back weekend (seed 303)', async () => {
      // Starts inside the repeated hour (01:00-01:59 happens twice) are left out: the stored
      // wall-clock time cannot say which of the two is meant.
      const repeatedFrom = at('2027-11-07T05:00:00Z').getTime();
      const repeatedTo = at('2027-11-07T07:00:00Z').getTime();
      const result = await simulate({
        seed: 303,
        t0: at('2027-11-06T00:00:00Z'),
        hours: 48,
        count: 140,
        skipStart: (start) => start.getTime() >= repeatedFrom && start.getTime() < repeatedTo,
      });
      assert.ok(result.reminded >= 20, JSON.stringify(result));
    });
  });

  // -------------------------------------------------------------------------
  describe('rescheduled and corrected appointments (reminder state is reset)', () => {
    test('moving an appointment after its reminder went out sends a new reminder for the new time', async () => {
      const doc = await insert();
      const rec = recorder();
      await run(WINDOW_OPENS, rec.send);
      assert.equal(rec.countFor(doc), 1);

      await db.updateAppointment(String(doc._id), { date: '2027-01-20', time: '10:00' });
      await assertUntouched(doc, 'after the move');
      const newStart = at('2027-01-20T10:00:00-05:00');
      assert.deepEqual(await run(minus(START, HOUR), rec.send), { sent: 0, failed: 0 }, 'nothing for the old time');
      assert.deepEqual(await run(minus(newStart, DAY + MIN), rec.send), { sent: 0, failed: 0 });
      assert.deepEqual(await run(minus(newStart, DAY), rec.send), { sent: 1, failed: 0 });
      assert.equal(rec.countFor(doc), 2);
      assert.equal(rec.calls[1].appointment.date, '2027-01-20');
      assert.equal(rec.calls[1].appointment.time, '10:00');
    });

    test('correcting the email after a refused address lets the reminder go out', async () => {
      const doc = await insert({ email: 'typo@example.test' });
      const rec = recorder((a) => { if (a.email === 'typo@example.test') throw refusedAddress(); });
      assert.deepEqual(await run(WINDOW_OPENS, rec.send), { sent: 0, failed: 1 });
      assert.deepEqual(await run(plus(WINDOW_OPENS, HOUR), rec.send), { sent: 0, failed: 0 });

      await db.updateAppointment(String(doc._id), { email: 'right@example.test' });
      assert.deepEqual(await run(plus(WINDOW_OPENS, 2 * HOUR), rec.send), { sent: 1, failed: 0 });
      assert.equal(rec.calls.at(-1).appointment.email, 'right@example.test');
      await assertSent(doc, plus(WINDOW_OPENS, 2 * HOUR));
    });

    test('changing the email after the reminder went out sends it to the new address', async () => {
      const doc = await insert({ email: 'old@example.test' });
      const rec = recorder();
      await run(WINDOW_OPENS, rec.send);
      await db.updateAppointment(String(doc._id), { email: 'new@example.test' });
      assert.deepEqual(await run(plus(WINDOW_OPENS, HOUR), rec.send), { sent: 1, failed: 0 });
      assert.deepEqual(rec.calls.map((c) => c.appointment.email), ['old@example.test', 'new@example.test']);
    });

    test('an edit that changes neither the service, the time nor the email does not cause a second reminder', async () => {
      const doc = await insert({ email: 'same@example.test' });
      const rec = recorder();
      await run(WINDOW_OPENS, rec.send);
      await db.updateAppointment(String(doc._id), { name: 'Renamed Customer' });
      await db.updateAppointment(String(doc._id), { name: 'Renamed Again', email: 'same@example.test', service: 'Web Design', date: DATE, time: TIME });
      for (const offset of [MIN, HOUR, 12 * HOUR, DAY - MIN]) {
        assert.deepEqual(await run(plus(WINDOW_OPENS, offset), rec.send), { sent: 0, failed: 0 });
      }
      assert.equal(rec.countFor(doc), 1);
      assert.equal((await fresh(doc)).name, 'Renamed Again');
    });

    test('an appointment moved while its reminder was being sent still gets a reminder for the new time', async () => {
      const doc = await insert();
      const gate = deferred();
      const slow = recorder(() => gate.promise);
      const slowRun = run(WINDOW_OPENS, slow.send);
      await until(() => slow.calls.length === 1, { what: 'the check to start sending' });

      // The admin reschedules it to five days later while the email for the old time is in flight.
      await db.updateAppointment(String(doc._id), { date: '2027-01-20', time: '10:00' });
      gate.resolve();
      await slowRun;

      const newStart = at('2027-01-20T10:00:00-05:00');
      const rec = recorder();
      for (const offset of [DAY, 12 * HOUR, HOUR, MIN]) await run(minus(newStart, offset), rec.send);
      assert.equal(rec.countFor(doc), 1, 'the customer was only ever reminded of the old time (2027-01-15 14:00), never of the new one (2027-01-20 10:00)');
      assert.equal(rec.calls[0].appointment.date, '2027-01-20');
    });

    // Runs one check, applies `change` while its email is on the way, and lets the email finish.
    async function changeWhileSending(doc, now, change, outcome = () => {}) {
      const gate = deferred();
      const slow = recorder(async () => { await gate.promise; outcome(); });
      const slowRun = run(now, slow.send);
      await until(() => slow.calls.length === 1, { what: 'the check to start sending' });
      await db.updateAppointment(String(doc._id), change);
      gate.resolve();
      return slowRun;
    }

    for (const [field, before, after] of [['email', 'before@example.test', 'after@example.test'], ['service', 'Web Design', 'SEO']]) {
      for (const [how, outcome, summary] of [
        ['is delivered', () => {}, { sent: 1, failed: 0 }],
        ['is refused', () => { throw refusedAddress(); }, { sent: 0, failed: 1 }],
        ['fails for the moment', () => { throw new Error('temporary'); }, { sent: 0, failed: 1 }],
      ]) {
        test(`the ${field} is changed while a reminder is on its way, which then ${how}: the next check sends one with the new ${field}`, async () => {
          const doc = await insert({ [field]: before });
          assert.deepEqual(await changeWhileSending(doc, WINDOW_OPENS, { [field]: after }, outcome), summary);
          await assertUntouched(doc, 'the changed appointment starts with a clean slate');
          const rec = recorder();
          const next = plus(WINDOW_OPENS, 5 * MIN);
          assert.deepEqual(await run(next, rec.send), { sent: 1, failed: 0 });
          assert.deepEqual(rec.calls.map((c) => c.appointment[field]), [after]);
          await assertSent(doc, next);
          assert.deepEqual(await run(plus(next, HOUR), rec.send), { sent: 0, failed: 0 }, 'and only one');
        });
      }
    }

    test('an appointment moved to a later hour of the same day while its reminder was being sent is reminded of the new hour', async () => {
      const doc = await insert();
      assert.deepEqual(await changeWhileSending(doc, plus(WINDOW_OPENS, 6 * HOUR), { time: '17:30' }), { sent: 1, failed: 0 });
      const rec = recorder();
      const next = plus(WINDOW_OPENS, 6 * HOUR + 5 * MIN); // the new start is also less than 24 hours away
      assert.deepEqual(await run(next, rec.send), { sent: 1, failed: 0 });
      assert.deepEqual(rec.calls.map((c) => [c.appointment.date, c.appointment.time]), [[DATE, '17:30']]);
      await assertSent(doc, next);
    });
  });

  // -------------------------------------------------------------------------
  describe('when the database refuses a write', () => {
    // While fn runs, the database itself refuses every write that would leave `doc` in a state
    // that does not match `allowed`. All other appointments can be written as usual.
    async function refusingWrites(doc, allowed, fn) {
      const collMod = (options) => Appointment.db.db.command({ collMod: Appointment.collection.collectionName, ...options });
      await collMod({ validator: { $or: [{ _id: { $ne: doc._id } }, allowed] }, validationLevel: 'strict', validationAction: 'error' });
      try {
        return await fn();
      } finally {
        await collMod({ validator: {}, validationLevel: 'off' });
      }
    }
    // Three appointments with the troubled one in the middle, so there is work before and after it.
    async function trio() {
      const before = await insert({ time: '14:00', email: 'before@example.test' });
      const troubled = await insert({ time: '14:00', email: 'troubled@example.test', service: 'Development' });
      const after = await insert({ time: '14:00', email: 'after@example.test', service: 'SEO' });
      return { before, troubled, after };
    }

    test('a delivered reminder whose "sent" record cannot be written is not sent again, and is recorded once writing works', async () => {
      const { before, troubled, after } = await trio();
      await refusingWrites(troubled, { reminderSentAt: null }, async () => {
        assert.deepEqual(await sendDueReminders({ now: WINDOW_OPENS }), { sent: 3, failed: 0 }, 'all three emails went out');
        assert.equal(mail.to('troubled@example.test').length, 1);
        assert.equal((await fresh(troubled)).reminderSentAt, null, 'the database really did refuse the record');
        await assertSent(before, WINDOW_OPENS, 'before');
        await assertSent(after, WINDOW_OPENS, 'after');
        // The next check, and one after the 10-minute claim has run out, with the database still refusing.
        for (const offset of [5 * MIN, 11 * MIN]) {
          assert.deepEqual(await sendDueReminders({ now: plus(WINDOW_OPENS, offset) }), { sent: 0, failed: 0 }, `${offset / MIN} minutes later`);
        }
        assert.equal(mail.to('troubled@example.test').length, 1, 'the customer is not emailed again');
      });
      assert.ok(jobErrors.some((line) => line.includes(String(troubled._id))), 'the problem is reported on the server log');

      assert.deepEqual(await sendDueReminders({ now: plus(WINDOW_OPENS, 25 * MIN) }), { sent: 0, failed: 0 });
      await assertSent(troubled, null, 'recorded by the first check that can write');
      for (const offset of [40 * MIN, 2 * HOUR, 12 * HOUR, DAY - MIN]) {
        assert.deepEqual(await sendDueReminders({ now: plus(WINDOW_OPENS, offset) }), { sent: 0, failed: 0 }, `${offset / MIN} minutes later`);
      }
      assert.deepEqual(mail.messages.flatMap((m) => m.to).sort(), ['after@example.test', 'before@example.test', 'troubled@example.test'], 'one email each');
    });

    for (const [field, before, after] of [['time', '14:00', '16:00'], ['service', 'Web Design', 'SEO'], ['email', 'old@example.test', 'new@example.test']]) {
      test(`a delivered but unrecorded reminder does not swallow the one owed after the ${field} is changed`, async () => {
        const doc = await insert({ [field]: before });
        const rec = recorder();
        await refusingWrites(doc, { reminderSentAt: null }, async () => {
          assert.deepEqual(await run(WINDOW_OPENS, rec.send), { sent: 1, failed: 0 });
        });
        await db.updateAppointment(String(doc._id), { [field]: after });
        const next = plus(WINDOW_OPENS, 3 * HOUR);
        assert.deepEqual(await run(next, rec.send), { sent: 1, failed: 0 });
        assert.deepEqual(rec.calls.map((c) => c.appointment[field]), [before, after]);
        await assertSent(doc, next);
        assert.deepEqual(await run(plus(next, HOUR), rec.send), { sent: 0, failed: 0 });
      });
    }

    test('a failure that cannot be recorded does not stop the other reminders, and is still retried', async () => {
      const { before, troubled, after } = await trio();
      let failing = true;
      const rec = recorder((a) => { if (failing && String(a._id) === String(troubled._id)) throw new Error('temporary'); });
      await refusingWrites(troubled, { reminderError: null }, async () => {
        assert.deepEqual(await run(WINDOW_OPENS, rec.send), { sent: 2, failed: 1 });
      });
      assert.equal((await fresh(troubled)).reminderError, null, 'the database really did refuse the record');
      await assertSent(before, WINDOW_OPENS, 'before');
      await assertSent(after, WINDOW_OPENS, 'after');
      failing = false;
      assert.deepEqual(await run(plus(WINDOW_OPENS, MIN), rec.send), { sent: 0, failed: 0 }, 'not retried at once');
      assert.deepEqual(await run(plus(WINDOW_OPENS, 15 * MIN), rec.send), { sent: 1, failed: 0 }, 'but by the next quarter of an hour');
      assert.equal(rec.countFor(troubled), 2);
      await assertSent(troubled, plus(WINDOW_OPENS, 15 * MIN));
    });

    test('an appointment that cannot be claimed does not stop the other reminders, and gets its own once writing works', async () => {
      const { before, troubled, after } = await trio();
      const rec = recorder();
      const outcome = await refusingWrites(troubled, { reminderClaimedAt: null }, () => run(WINDOW_OPENS, rec.send).then(
        (summary) => `sent ${summary.sent}`,
        (err) => `the whole check stopped with: ${err.message}`,
      ));
      assert.equal(rec.countFor(troubled), 0, 'without a claim nothing is sent, or two servers could both send it');
      assert.equal(rec.countFor(before), 1, 'the appointment before it is reminded');
      assert.equal(rec.countFor(after), 1, `one failing database write must not stop the reminders after it (${outcome})`);
      await assertSent(after, WINDOW_OPENS);
      assert.deepEqual(await run(plus(WINDOW_OPENS, 5 * MIN), rec.send), { sent: 1, failed: 0 });
      assert.equal(rec.countFor(troubled), 1);
      await assertSent(troubled, plus(WINDOW_OPENS, 5 * MIN));
    });
  });

  // -------------------------------------------------------------------------
  describe('a check that stops before the end of its list', () => {
    const insertMany = async (count, fields) => {
      const docs = [];
      for (let i = 0; i < count; i += 1) docs.push(await insert(fields));
      return docs;
    };
    const once = (rec, docs) => assert.deepEqual(rec.ids().sort(), docs.map((d) => String(d._id)).sort(), 'every appointment is reminded exactly once');

    // A recorder for slow deliveries. An email does not really take long: the clock of this
    // computer is moved on instead, by `minutes[n]` minutes for the n-th email.
    function slowRecorder(t, minutes) {
      const realNow = Date.now;
      let passed = 0;
      t.mock.method(Date, 'now', () => realNow.call(Date) + passed);
      const sentAfter = [];
      const rec = recorder(async (appointment, n) => {
        sentAfter.push(passed);
        if (!minutes[n - 1]) return;
        passed += minutes[n - 1] * MIN;
        // After such a jump the database connection looks unused for minutes, and so lost, until
        // its next heartbeat (every 2 seconds). Losing the database is another test's subject.
        await until(() => db.isDBConnected(), { what: 'the next heartbeat of the database connection' });
      });
      return { ...rec, sentAfter };
    }

    test('after more than 5 minutes the rest is left to the next checks, which send every reminder once', async (t) => {
      const docs = await insertMany(8);
      // The third email takes the first check past 5 minutes, the sixth does the same to the second.
      const rec = slowRecorder(t, [0, 4, 2, 0, 0, 6]);
      assert.deepEqual(await run(WINDOW_OPENS, rec.send), { sent: 3, failed: 0 }, '4 minutes are not too long, 6 are');
      const left = docs.filter((d) => !rec.countFor(d));
      assert.equal(left.length, 5);
      for (const doc of left) await assertUntouched(doc, 'left for the next check');

      assert.deepEqual(await run(plus(WINDOW_OPENS, 6 * MIN), rec.send), { sent: 3, failed: 0 });
      assert.deepEqual(await run(plus(WINDOW_OPENS, 12 * MIN), rec.send), { sent: 2, failed: 0 });
      once(rec, docs);
      for (const doc of docs) await assertSent(doc);
      assert.deepEqual(await run(plus(WINDOW_OPENS, 17 * MIN), rec.send), { sent: 0, failed: 0 });
    });

    test('failed emails take time as well: a mail server that is slow to refuse does not keep a check going for ever', async (t) => {
      const docs = await insertMany(4);
      const slow = slowRecorder(t, [6]);
      const send = async (appointment) => { await slow.send(appointment); throw new Error('timed out'); };
      assert.deepEqual(await run(WINDOW_OPENS, send), { sent: 0, failed: 1 });
      const rec = recorder();
      assert.deepEqual(await run(plus(WINDOW_OPENS, 6 * MIN), rec.send), { sent: 4, failed: 0 }, 'the failed one is due again by then');
      once(rec, docs);
    });

    test('appointments that began during a slow check are not reminded after their start', async (t) => {
      const docs = await insertMany(4);
      const now = minus(START, 6 * MIN);
      const rec = slowRecorder(t, [7]);
      assert.deepEqual(await run(now, rec.send), { sent: 1, failed: 0 });
      assert.deepEqual(await run(plus(now, 7 * MIN), rec.send), { sent: 0, failed: 0 });
      assert.ok(rec.sentAfter.every((ms) => ms < 6 * MIN), `emails were sent ${rec.sentAfter.map((ms) => ms / MIN)} minutes after the check began, the appointments start after 6`);
      for (const doc of docs.filter((d) => !rec.countFor(d))) await assertUntouched(doc, 'too late for a reminder');
    });

    test('a server that is stopping finishes the reminder it is sending and leaves the rest', async () => {
      const docs = await insertMany(5);
      const rec = recorder();
      // The server is told to stop while the second email is on its way.
      const stopping = () => rec.calls.length >= 2;
      assert.deepEqual(await sendDueReminders({ now: WINDOW_OPENS, send: rec.send, stopping }), { sent: 2, failed: 0 });
      for (const doc of docs) {
        if (rec.countFor(doc)) await assertSent(doc, WINDOW_OPENS, 'was being sent');
        else await assertUntouched(doc, 'left for later');
      }
      assert.deepEqual(await sendDueReminders({ now: plus(WINDOW_OPENS, MIN), send: rec.send, stopping: () => true }), { sent: 0, failed: 0 });
      assert.equal(rec.calls.length, 2, 'nothing is begun once the server is stopping');

      assert.deepEqual(await run(plus(WINDOW_OPENS, 2 * MIN), rec.send), { sent: 3, failed: 0 }, 'the server that is started next sends the rest');
      once(rec, docs);
    });

    test('the database disappears while a reminder is on its way: the check ends, and the next one sends only what is missing', async () => {
      const docs = await insertMany(5);
      const rec = recorder(async (appointment, n) => {
        if (n !== 2) return;
        dbProxy.cut();
        await until(() => !db.isDBConnected(), { what: 'the lost connection to be noticed' });
      });
      try {
        assert.deepEqual(await run(WINDOW_OPENS, rec.send), { sent: 2, failed: 0 }, 'both emails were delivered');
        assert.equal(db.isDBConnected(), false, 'the database is still away when the check ends');
        assert.equal(rec.calls.length, 2, 'without the database no other reminder can be sent safely');
        assert.deepEqual(jobErrors.filter((line) => /could not be prepared/.test(line)), [], 'the others are not even tried');
        assert.ok(jobErrors.some((line) => line.includes(rec.ids()[1])), 'the log names the reminder that could not be recorded');
      } finally {
        dbProxy.setMode('pass');
        await until(() => db.isDBConnected(), { timeoutMs: 20000, what: 'the connection to come back' });
      }
      const next = plus(WINDOW_OPENS, 5 * MIN);
      assert.deepEqual(await run(next, rec.send), { sent: 3, failed: 0 });
      once(rec, docs);
      for (const doc of docs) await assertSent(doc);
      assert.deepEqual(await run(plus(next, 5 * MIN), rec.send), { sent: 0, failed: 0 });
    });
  });

  // =========================================================================
  // Part 2: the real sender through the mail sink
  // =========================================================================
  describe('with the real sender (email through the local mail sink)', () => {
    const real = (now) => sendDueReminders({ now });

    const services = [
      { service: 'Web Design', label: 'Web Design', htmlLabel: 'Web Design' },
      { service: 'Development', label: 'Development', htmlLabel: 'Development' },
      { service: 'SEO', label: 'SEO & Analytics', htmlLabel: 'SEO &amp; Analytics' },
    ];
    for (const { service, label, htmlLabel } of services) {
      test(`the ${service} reminder: recipient, sender, subject, date, time and timezone`, async () => {
        const email = `content-${service.replace(/\W/g, '').toLowerCase()}@example.test`;
        const doc = await insert({ name: 'Grace Hopper', email, service, time: '14:30' });
        const now = minus(at(`${DATE}T14:30:00-05:00`), DAY);
        assert.deepEqual(await real(now), { sent: 1, failed: 0 });

        assert.equal(mail.messages.length, 1, 'exactly one email');
        const message = mail.messages[0];
        assert.deepEqual(message.to, [email]);
        assert.equal(message.from, TEST_SENDER);
        assert.equal(message.subject, `Reminder: Your ${label} Appointment`);
        for (const [part, body] of [['html', message.html], ['text', message.text]]) {
          assert.ok(body.includes('Grace Hopper'), `${part} names the customer`);
          assert.match(body, /January 15, 2027|15 January 2027/, `${part} gives the date in words`);
          assert.match(body, /2:30\s?PM|14:30/i, `${part} gives the time`);
          assert.match(body, /Eastern|Toronto|\bE[SD]?T\b/, `${part} names the timezone`);
          assert.doesNotMatch(body, /undefined|null|NaN|Invalid Date|\[object/, `${part} has no placeholder junk`);
        }
        assert.ok(message.html.includes(htmlLabel), 'html names the service');
        assert.ok(message.text.includes(label), 'text names the service');
        await assertSent(doc, now);
      });
    }

    const clockTimes = [['09:05', /9:05\s?AM|09:05/i], ['00:00', /12:00\s?AM|00:00/i], ['12:00', /12:00\s?PM|12:00/i], ['23:59', /11:59\s?PM|23:59/i]];
    for (const [time, pattern] of clockTimes) {
      test(`the reminder for ${time} shows that time`, async () => {
        const email = `clock${time.replace(':', '')}@example.test`;
        await insert({ email, time });
        assert.deepEqual(await real(minus(at(`${DATE}T${time}:00-05:00`), HOUR)), { sent: 1, failed: 0 });
        const [message] = mail.to(email);
        assert.ok(message, 'email delivered');
        assert.match(message.html, pattern);
        assert.match(message.text, pattern);
        assert.match(message.html, /January 15, 2027|15 January 2027/);
      });
    }

    test('a summer reminder also names the timezone and the right day', async () => {
      await insert({ email: 'summer@example.test', date: '2027-07-20', time: '09:30' });
      assert.deepEqual(await real(at('2027-07-19T13:30:00Z')), { sent: 1, failed: 0 });
      const [message] = mail.to('summer@example.test');
      assert.match(message.html, /July 20, 2027|20 July 2027/);
      assert.match(message.html, /9:30\s?AM|09:30/i);
      assert.match(message.html, /Eastern|Toronto|\bE[SD]?T\b/);
    });

    test('the customer name is HTML-escaped in the email', async () => {
      const name = '<img src=x onerror=alert(1)> & <b>"Bob"</b> O\'Neil';
      await insert({ name, email: 'escape@example.test' });
      assert.deepEqual(await real(WINDOW_OPENS), { sent: 1, failed: 0 });
      const [message] = mail.to('escape@example.test');
      assert.ok(message, 'email delivered');
      assert.ok(!message.html.includes('<img'), 'no live <img> tag');
      assert.ok(!message.html.includes('<b>'), 'no live <b> tag');
      assert.ok(!/onerror=alert\(1\)>/.test(message.html), 'the tag is not closed with a real >');
      assert.ok(message.html.includes('&lt;img src=x onerror=alert(1)&gt; &amp; &lt;b&gt;'), 'the name is shown as text');
      assert.doesNotMatch(message.html, /&(?!amp;|lt;|gt;|quot;|#39;|#x27;|#34;|apos;)/, 'every & is part of an entity');
      assert.ok(message.text.includes(name), 'the plain-text part keeps the name as typed');
    });

    test('a script tag in the name cannot run', async () => {
      await insert({ name: '</p><script>alert("x")</script>', email: 'script@example.test' });
      assert.deepEqual(await real(WINDOW_OPENS), { sent: 1, failed: 0 });
      const [message] = mail.to('script@example.test');
      assert.ok(!/<script/i.test(message.html));
      assert.ok(message.html.includes('&lt;script&gt;'));
    });

    test('several due reminders each go to their own customer, once', async () => {
      const docs = [];
      for (let i = 0; i < 8; i += 1) docs.push(await insert({ email: `multi${i}@example.test`, name: `Multi ${i}`, time: `1${i}:00` }));
      const now = minus(at(`${DATE}T10:00:00-05:00`), HOUR);
      assert.deepEqual(await real(now), { sent: 8, failed: 0 });
      assert.equal(mail.messages.length, 8);
      for (const doc of docs) {
        const messages = mail.to(doc.email);
        assert.equal(messages.length, 1, doc.email);
        assert.deepEqual(messages[0].to, [doc.email], 'no other recipients');
        assert.ok(messages[0].text.includes(doc.name));
      }
      assert.deepEqual(await real(plus(now, 5 * MIN)), { sent: 0, failed: 0 });
      assert.equal(mail.messages.length, 8);
    });

    test('with no arguments the job uses the current time and the real sender', async () => {
      const started = Date.now();
      const due = await insert({ ...wallClock(new Date(started + 3 * HOUR)), email: 'realclock@example.test', createdAt: new Date(started - 3 * DAY) });
      const far = await insert({ ...wallClock(new Date(started + 30 * HOUR)), email: 'far@example.test', createdAt: new Date(started - 3 * DAY) });
      const lastMinute = await insert({ ...wallClock(new Date(started + 3 * HOUR)), email: 'lastminute@example.test', service: 'SEO', createdAt: new Date(started - HOUR) });
      const gone = await insert({ ...wallClock(new Date(started - 2 * HOUR)), email: 'gone@example.test', createdAt: new Date(started - 3 * DAY) });

      assert.deepEqual(await sendDueReminders(), { sent: 1, failed: 0 });
      assert.equal(mail.to('realclock@example.test').length, 1);
      assert.equal(mail.messages.length, 1);
      const stored = await fresh(due);
      assert.ok(stored.reminderSentAt.getTime() >= started - SECOND && stored.reminderSentAt.getTime() <= Date.now() + SECOND);
      for (const doc of [far, lastMinute, gone]) await assertUntouched(doc, doc.email);
      assert.deepEqual(await sendDueReminders(), { sent: 0, failed: 0 });
      assert.equal(mail.messages.length, 1);
    });

    test('a refused address (bounce.test) is recorded as a failure and never retried', async () => {
      const bounced = await insert({ email: 'nobody@bounce.test', time: '14:00' });
      const fine = await insert({ email: 'fine@example.test', time: '15:00', service: 'SEO' });
      const now = minus(START, 23 * HOUR);
      assert.deepEqual(await real(now), { sent: 1, failed: 1 });

      assert.equal(mail.to('nobody@bounce.test').length, 0);
      assert.equal(mail.to('fine@example.test').length, 1, 'the other customer still gets theirs');
      const first = await fresh(bounced);
      assert.equal(first.reminderSentAt, null);
      assert.equal(first.reminderAttempts, 1);
      assert.equal(first.reminderClaimedAt, null);
      assert.ok(first.reminderError && first.reminderError.length > 0, 'the reason is stored');
      assert.doesNotMatch(first.reminderError, /\n\s+at |node_modules/, 'no stack trace in the stored reason');
      assert.equal(jobErrors.length, 1, 'the failure is reported once on the server log');

      for (const offset of [5 * MIN, 15 * MIN, 20 * MIN, 80 * MIN, 6 * HOUR, 22 * HOUR, 23 * HOUR - MIN]) {
        assert.deepEqual(await real(plus(now, offset)), { sent: 0, failed: 0 }, `${offset / MIN} minutes later`);
      }
      const last = await fresh(bounced);
      assert.equal(last.reminderAttempts, 1, 'no further attempt was made');
      assert.equal(last.reminderSentAt, null);
      assert.equal(mail.messages.length, 1);
    });

    test('a record with no email address fails on its own and does not stop the others', async () => {
      const noAddress = await insertRaw({ date: DATE, time: '14:00', email: '' });
      await insert({ email: 'after-empty@example.test', time: '15:00' });
      assert.deepEqual(await real(minus(START, 2 * HOUR)), { sent: 1, failed: 1 });
      assert.equal(mail.to('after-empty@example.test').length, 1);
      const stored = await fresh(noAddress);
      assert.equal(stored.reminderSentAt ?? null, null);
      assert.ok(stored.reminderError);
    });

    // A mail server that is down is a temporary problem: the reminder must go out on a later
    // check, once the retry gap has passed.
    async function outageThenRecovery({ breakIt, repairIt }) {
      const doc = await insert({ email: 'patient@example.test' });
      breakIt();
      try {
        assert.deepEqual(await real(WINDOW_OPENS), { sent: 0, failed: 1 }, 'the send fails while the mail server is down');
        const failed = await fresh(doc);
        assert.equal(failed.reminderSentAt, null);
        assert.equal(failed.reminderAttempts, 1);
        assert.equal(failed.reminderClaimedAt, null);
        assert.ok(failed.reminderError, 'the reason is stored');
        assert.equal(mail.messages.length, 0);
      } finally {
        repairIt();
      }
      // The mail server is back, but the gap has not passed yet.
      assert.deepEqual(await real(plus(WINDOW_OPENS, 5 * MIN - SECOND)), { sent: 0, failed: 0 }, 'not retried before 5 minutes have passed');
      assert.equal(mail.messages.length, 0);
      const summary = await real(plus(WINDOW_OPENS, 5 * MIN));
      const stored = await fresh(doc);
      assert.deepEqual(summary, { sent: 1, failed: 0 }, `the reminder must be retried once the gap has passed (stored error: ${stored.reminderError})`);
      assert.equal(mail.to('patient@example.test').length, 1);
      await assertSent(doc, plus(WINDOW_OPENS, 5 * MIN));
      assert.equal((await fresh(doc)).reminderAttempts, 2);
    }

    test('mail server down (mail.setDown): a temporary failure, the reminder goes out on a later check', async () => {
      await outageThenRecovery({ breakIt: () => mail.setDown(true), repairIt: () => mail.setDown(false) });
    });

    test('mail server dropping connections: a temporary failure, the reminder goes out on a later check', async () => {
      await outageThenRecovery({ breakIt: () => proxy.setMode('drop'), repairIt: () => proxy.setMode('pass') });
    });

    test('mail server answering "421 try again later": a temporary failure, the reminder goes out on a later check', async () => {
      await outageThenRecovery({ breakIt: () => proxy.setMode('busy'), repairIt: () => proxy.setMode('pass') });
    });

    // Only the answer to RCPT TO is about the customer's address. The same numbers at any other
    // stage are about the mail server, the business's own account or the message.
    const temporaryRefusals = [
      ['CONNECT', '554 5.3.2 No SMTP service here'],
      ['CONNECT', '550 5.7.1 Connections from your network are refused'],
      ['AUTH', '535 5.7.8 Username and password not accepted'],
      ['AUTH', '454 4.7.0 Temporary authentication failure'],
      ['AUTH', '550 5.7.1 Account suspended'],
      ['MAIL FROM', '550 5.7.1 Sender address rejected'],
      ['MAIL FROM', '553 5.7.1 Sender not allowed for this account'],
      ['MAIL FROM', '451 4.3.0 Try again later'],
      ['RCPT TO', '421 4.7.0 Too many connections'],
      ['RCPT TO', '450 4.2.0 Mailbox busy (greylisted)'],
      ['RCPT TO', '451 4.3.0 Local error'],
      ['RCPT TO', '452 4.2.2 Mailbox full'],
      ['DATA', '554 5.5.1 No valid recipients'],
      ['MESSAGE', '550 5.7.1 Message looks like spam'],
      ['MESSAGE', '554 5.6.0 Message refused'],
      ['MESSAGE', '452 4.3.1 Insufficient storage'],
    ];
    for (const [stage, reply] of temporaryRefusals) {
      test(`mail server answers "${reply}" at ${stage}: a temporary failure, the reminder goes out on a later check`, async () => {
        await outageThenRecovery({
          breakIt: () => proxy.script({ [stage]: reply }),
          repairIt: () => {
            assert.equal(proxy.stageReached(), stage, 'the conversation ended at the stage under test');
            proxy.setMode('pass');
          },
        });
        assert.equal(jobErrors.length, 1, 'the failure is reported once on the server log');
        assert.ok(jobErrors[0].includes(reply.slice(0, 3)), `the log names the reason: ${jobErrors[0]}`);
      });
    }

    for (const reply of ['550 5.1.1 No such user', '551 5.1.6 User has moved', '552 5.2.2 Mailbox disabled', '553 5.1.3 Bad address', '554 5.7.1 Recipient refused']) {
      test(`mail server answers "${reply}" at RCPT TO: final, never retried, until the address is corrected`, async () => {
        const doc = await insert({ email: 'ghost@example.test' });
        proxy.script({ 'RCPT TO': reply });
        assert.deepEqual(await real(WINDOW_OPENS), { sent: 0, failed: 1 });
        assert.equal(proxy.stageReached(), 'RCPT TO', 'it was the recipient that was refused');
        const refused = await fresh(doc);
        assert.equal(refused.reminderSentAt, null);
        assert.equal(refused.reminderClaimedAt, null);
        assert.ok(refused.reminderError.includes(reply.slice(0, 3)), `the reason is stored for the admin: ${refused.reminderError}`);

        // The mail server would accept the address now, but nobody asks it again.
        proxy.setMode('pass');
        for (const offset of [5 * MIN, 20 * MIN, 80 * MIN, 12 * HOUR, DAY - MIN]) {
          assert.deepEqual(await real(plus(WINDOW_OPENS, offset)), { sent: 0, failed: 0 }, `${offset / MIN} minutes later`);
        }
        assert.equal((await fresh(doc)).reminderAttempts, 1);
        assert.equal(mail.messages.length, 0);

        await db.updateAppointment(String(doc._id), { email: 'found@example.test' });
        assert.deepEqual(await real(minus(START, HOUR)), { sent: 1, failed: 0 });
        assert.deepEqual(mail.messages.map((m) => m.to), [['found@example.test']]);
      });
    }

    test('a long outage: every retry fails, the gaps grow, and the reminder goes out when the server is back', async () => {
      const doc = await insert({ email: 'longwait@example.test' });
      proxy.setMode('drop');
      const t1 = WINDOW_OPENS;
      const t2 = plus(t1, 5 * MIN);
      const t3 = plus(t2, 15 * MIN);
      assert.deepEqual(await real(t1), { sent: 0, failed: 1 });
      assert.deepEqual(await real(plus(t1, 4 * MIN)), { sent: 0, failed: 0 });
      assert.deepEqual(await real(t2), { sent: 0, failed: 1 });
      assert.deepEqual(await real(plus(t2, 14 * MIN)), { sent: 0, failed: 0 });
      assert.deepEqual(await real(t3), { sent: 0, failed: 1 });
      assert.deepEqual(await real(plus(t3, 59 * MIN)), { sent: 0, failed: 0 });
      assert.equal((await fresh(doc)).reminderAttempts, 3);
      proxy.setMode('pass');
      assert.deepEqual(await real(plus(t3, 59 * MIN)), { sent: 0, failed: 0 }, 'the server is back but the gap is not over');
      assert.deepEqual(await real(plus(t3, 60 * MIN)), { sent: 1, failed: 0 });
      assert.equal(mail.to('longwait@example.test').length, 1);
      await assertSent(doc, plus(t3, 60 * MIN));
    });

    for (const [label, patch] of [['EMAIL_HOST is not set', { host: '' }], ['neither EMAIL_HOST nor EMAIL_USER is set', { host: '', user: '' }]]) {
      test(`email not configured (${label}): nothing is attempted`, async () => {
        const doc = await insert({ email: 'unconfigured@example.test' });
        const saved = { ...config.email };
        Object.assign(config.email, patch);
        try {
          assert.deepEqual(await real(WINDOW_OPENS), { sent: 0, failed: 0 });
          assert.deepEqual(await real(plus(WINDOW_OPENS, HOUR)), { sent: 0, failed: 0 });
          await assertUntouched(doc, 'while email is not configured');
          assert.equal(mail.messages.length, 0);
          assert.equal(jobErrors.length, 0, 'nothing is reported as failed either');
        } finally {
          Object.assign(config.email, saved);
        }
        // Once email is set up, the reminder is still owed and goes out.
        assert.deepEqual(await real(plus(WINDOW_OPENS, 2 * HOUR)), { sent: 1, failed: 0 });
        assert.equal(mail.to('unconfigured@example.test').length, 1);
      });
    }
  });
});

// ===========================================================================
// Part 3: the running server
// ===========================================================================
describe('the running server sends reminders by itself', { concurrency: false, timeout: 180000 }, () => {
  let stack;
  const extraApps = [];
  let n = 0;

  before(async () => { stack = await startStack({ dbName: 'reminders_server' }); });
  after(async () => {
    for (const app of extraApps) await app.stop();
    await stack?.stop();
  });
  beforeEach(async () => {
    await stack.collection('appointments').deleteMany({});
    stack.mail.setDown(false);
    stack.mail.clear();
  });

  // A stored appointment as the app writes it, placed relative to the real current time.
  function stored({ startsIn = 3 * HOUR, bookedAgo = 3 * DAY, ...fields } = {}) {
    n += 1;
    const nowMs = Date.now();
    const createdAt = new Date(nowMs - bookedAgo);
    return {
      name: `Server Customer ${n}`,
      email: `server${n}@example.test`,
      service: 'Web Design',
      ...wallClock(new Date(nowMs + startsIn)),
      reminderSentAt: null,
      reminderClaimedAt: null,
      reminderRetryAt: null,
      reminderAttempts: 0,
      reminderError: null,
      createdAt,
      updatedAt: createdAt,
      __v: 0,
      ...fields,
    };
  }
  const appointments = () => stack.collection('appointments');
  const byEmail = (email) => appointments().findOne({ email });

  test('a due reminder is sent shortly after startup; others are left alone; a restart does not send it again', async () => {
    const due = stored({ name: 'Due Soon', email: 'due@example.test', service: 'SEO' });
    const notYet = stored({ email: 'notyet@example.test', startsIn: 30 * HOUR });
    const lastMinute = stored({ email: 'lastminute@example.test', startsIn: 3 * HOUR, bookedAgo: HOUR, service: 'Development' });
    const reminded = stored({ email: 'already@example.test', startsIn: 5 * HOUR, reminderSentAt: new Date(Date.now() - HOUR), reminderAttempts: 1 });
    const over = stored({ email: 'over@example.test', startsIn: -2 * HOUR });
    await appointments().insertMany([due, notYet, lastMinute, reminded, over]);

    const startedAt = Date.now();
    await stack.restartApp();
    const message = await stack.mail.waitFor((m) => m.to.includes('due@example.test'), 20000);
    assert.ok(message, 'the reminder arrived without anyone asking for it');
    assert.equal(message.subject, 'Reminder: Your SEO & Analytics Appointment');
    assert.equal(message.from, TEST_SENDER);
    assert.deepEqual(message.to, ['due@example.test']);
    assert.ok(message.text.includes('Due Soon'));

    const after = await until(async () => {
      const doc = await byEmail('due@example.test');
      return doc.reminderSentAt ? doc : null;
    }, { what: 'the reminder to be recorded' });
    assert.ok(after.reminderSentAt.getTime() >= startedAt - SECOND && after.reminderSentAt.getTime() <= Date.now() + SECOND);
    assert.equal(after.reminderAttempts, 1);
    assert.equal(after.reminderClaimedAt, null);
    assert.equal(after.reminderError, null);

    await sleep(700);
    assert.equal(stack.mail.messages.length, 1, 'only the due reminder was sent');
    for (const email of ['notyet@example.test', 'lastminute@example.test', 'over@example.test']) {
      const doc = await byEmail(email);
      assert.equal(doc.reminderSentAt, null, email);
      assert.equal(doc.reminderAttempts, 0, email);
    }

    // Restart with a second due appointment: when its email arrives the startup check has run.
    await appointments().insertOne(stored({ email: 'canary@example.test', startsIn: 4 * HOUR, service: 'Development' }));
    await stack.restartApp();
    assert.ok(await stack.mail.waitFor((m) => m.to.includes('canary@example.test'), 20000), 'the second startup check ran');
    await sleep(700);
    assert.equal(stack.mail.to('due@example.test').length, 1, 'the first reminder was not sent again after the restart');
    assert.equal(stack.mail.messages.length, 2);
  });

  test('the admin sees what happened: sent time for a delivered reminder, the reason for a refused address', async () => {
    await appointments().insertMany([
      stored({ email: 'ghost@bounce.test', startsIn: 2 * HOUR }),
      stored({ email: 'happy@example.test', startsIn: 4 * HOUR, service: 'Development' }),
    ]);
    await stack.restartApp();
    assert.ok(await stack.mail.waitFor((m) => m.to.includes('happy@example.test'), 20000), 'a refused address does not stop the other reminder');
    const bounced = await until(async () => {
      const doc = await byEmail('ghost@bounce.test');
      return doc.reminderError ? doc : null;
    }, { what: 'the refused address to be recorded' });
    assert.equal(bounced.reminderSentAt, null);
    assert.equal(bounced.reminderAttempts, 1);
    assert.equal(stack.mail.to('ghost@bounce.test').length, 0);

    assert.equal(stack.app.exited(), null, 'the server is still running');
    const admin = client(stack.baseUrl);
    assert.equal((await admin.get('/api/health')).status, 200);
    assert.equal((await admin.login()).status, 200);
    const list = await admin.get('/api/appointments');
    assert.equal(list.status, 200);
    const ghost = list.data.find((a) => a.email === 'ghost@bounce.test');
    const happy = list.data.find((a) => a.email === 'happy@example.test');
    assert.equal(ghost.reminderSentAt, null);
    assert.equal(typeof ghost.reminderError, 'string');
    assert.ok(ghost.reminderError.length > 0);
    assert.doesNotMatch(ghost.reminderError, /\n\s+at |node_modules|[A-Za-z]:\\/, 'no stack trace or file path');
    assert.equal(typeof happy.reminderSentAt, 'string');
    assert.ok(!Number.isNaN(Date.parse(happy.reminderSentAt)));
    assert.equal(happy.reminderError, null);
  });

  test('the admin changes the service while the reminder is on its way: the customer gets a second one for the new service', async () => {
    const proxy = await startFaultProxy(stack.mail.port);
    try {
      await appointments().insertOne(stored({ email: 'switch@example.test', service: 'Web Design' }));
      const start = async () => {
        const app = await startApp({ mongoUri: stack.mongoUri, smtpPort: proxy.port });
        extraApps.push(app);
        return app;
      };
      const oneSent = (app) => until(() => app.logs.join('').includes('Reminders: 1 sent, 0 failed'), { timeoutMs: 20000, stepMs: 25, what: 'the check to end' });

      const letItThrough = proxy.hold();
      const app = await start();
      const { _id } = await until(async () => {
        const doc = await byEmail('switch@example.test');
        return doc.reminderClaimedAt ? doc : null;
      }, { what: 'the server to begin sending' });
      const admin = client(app.baseUrl);
      assert.equal((await admin.login()).status, 200);
      const edited = await admin.put(`/api/appointments/${_id}`, { service: 'SEO' });
      assert.equal(edited.status, 200, edited.text);
      assert.equal(stack.mail.messages.length, 0, 'the first email is still on its way');
      letItThrough();
      await oneSent(app);
      assert.equal((await byEmail('switch@example.test')).reminderSentAt, null, 'what was sent does not count for the new service');
      await app.stop();

      const next = await start();
      await oneSent(next);
      assert.deepEqual(stack.mail.to('switch@example.test').map((m) => m.subject), ['Reminder: Your Web Design Appointment', 'Reminder: Your SEO & Analytics Appointment']);
      assert.ok((await byEmail('switch@example.test')).reminderSentAt instanceof Date);
      await next.stop();
    } finally {
      await proxy.stop();
    }
  });

  test('several servers started together on one database send each reminder once', async () => {
    const docs = [];
    for (let i = 0; i < 40; i += 1) docs.push(stored({ email: `shared${i}@example.test`, startsIn: (2 + (i % 10)) * HOUR, service: ['Web Design', 'Development', 'SEO'][i % 3] }));
    await appointments().insertMany(docs);

    const started = await Promise.all([1, 2, 3].map(() => startApp({ mongoUri: stack.mongoUri, smtpPort: stack.mail.port })));
    extraApps.push(...started);
    await until(() => docs.every((d) => stack.mail.to(d.email).length >= 1), { timeoutMs: 30000, stepMs: 50, what: 'all 40 reminders to arrive' });
    await sleep(1500);
    for (const doc of docs) assert.equal(stack.mail.to(doc.email).length, 1, `${doc.email} received ${stack.mail.to(doc.email).length} reminders`);
    assert.equal(stack.mail.messages.length, 40);
    assert.equal(await appointments().countDocuments({ reminderSentAt: { $ne: null }, reminderAttempts: 1, reminderClaimedAt: null }), 40);
    for (const app of started) {
      assert.equal(app.exited(), null, 'every server is still running');
      await app.stop();
    }
  });

  test('mail server down at startup: the server still starts, nothing is marked as sent', async () => {
    await appointments().insertOne(stored({ email: 'downtime@example.test' }));
    stack.mail.setDown(true);
    try {
      await stack.restartApp();
      const doc = await until(async () => {
        const found = await byEmail('downtime@example.test');
        return found.reminderAttempts >= 1 && !found.reminderClaimedAt ? found : null;
      }, { timeoutMs: 20000, stepMs: 50, what: 'the failed attempt to be recorded' });
      assert.equal(doc.reminderSentAt, null);
      assert.ok(doc.reminderError);
      assert.equal(stack.mail.messages.length, 0);
      assert.equal(stack.app.exited(), null, 'the server keeps running');
      assert.equal((await client(stack.baseUrl).get('/api/health')).status, 200);
    } finally {
      stack.mail.setDown(false);
    }
  });

  test('email not configured: the server starts, attempts nothing, and sends once email is set up', async () => {
    await appointments().insertOne(stored({ email: 'later@example.test' }));
    await stack.restartApp({ EMAIL_HOST: '', EMAIL_USER: '', EMAIL_PASS: '' });
    assert.equal((await client(stack.baseUrl).get('/api/health')).status, 200);
    await sleep(1500);
    const idle = await byEmail('later@example.test');
    assert.equal(idle.reminderSentAt, null);
    assert.equal(idle.reminderAttempts, 0, 'no attempt is counted');
    assert.equal(idle.reminderClaimedAt, null);
    assert.equal(idle.reminderError, null);
    assert.equal(stack.mail.messages.length, 0);
    assert.match(stack.app.logs.join(''), /Email is not configured/i, 'the server says so at startup');

    await stack.restartApp();
    assert.ok(await stack.mail.waitFor((m) => m.to.includes('later@example.test'), 20000), 'the reminder goes out once email works');
  });
});
});
