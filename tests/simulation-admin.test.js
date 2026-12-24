// A seeded, model-based simulation of an admin working on the schedule while customers keep booking.
//
// How it works
//   - The schedule is seeded with customer bookings, three admin sessions log in (two that act, one
//     that only observes) and then a shuffled deck of several hundred admin and customer actions runs.
//   - A small model of the specification (not of the code) predicts every answer. Requests that are
//     sent at the same time are accepted when ANY serial order of them explains what the server did.
//   - What a run claims to have covered does not depend on luck: the deck holds a fixed number of every
//     action, tables of invalid input are worked through from start to end, and after the deck the
//     run repeats the fitting action for every kind of answer that has not come up often enough yet.
//   - After every action the admin list, the public feed and the booking log are compared with the
//     model. A mismatch is recorded, the model is re-read from the server and the run goes on, so one
//     bug does not hide the next one.
//   - Each seed prints one summary line. To run other seeds, or one of them again:
//       SIM_SEEDS=<seed>[,<seed>...] node --test tests/simulation-admin.test.js     (only these)
//       SIM_SEEDS=<seed> SIM_SERVERS=2 ...                                          (with two server processes)
//       SIM_SEED=<seed> ...                         (the usual seeds, and this one instead of a new one)
//     SIM_PARALLEL limits how many simulations run at the same time.
import { describe, test, after, before } from 'node:test';
import assert from 'node:assert/strict';
import mongoose from 'mongoose';
import {
  startMongo, startMailSink, startApp, client, dateInDays, prng, TEST_ADMIN_PASSWORD, TEST_TIMEZONE,
} from './helpers/harness.js';

// ---------------------------------------------------------------------------
// The runs
// ---------------------------------------------------------------------------
const CLOCK_SEED = Number(process.env.SIM_SEED) > 0 ? Number(process.env.SIM_SEED) >>> 0 : (Date.now() % 1000000007) >>> 0;
const LISTED_SEEDS = (process.env.SIM_SEEDS ?? '').split(',').map((s) => Number(s.trim())).filter((n) => Number.isInteger(n) && n > 0);
const LISTED_SERVERS = Number(process.env.SIM_SERVERS) || 1;
const RUNS = LISTED_SEEDS.length ? LISTED_SEEDS.map((seed) => (
  { title: `seed ${seed}${LISTED_SERVERS > 1 ? `, ${LISTED_SERVERS} server processes on one database` : ''}`, seed, servers: LISTED_SERVERS }
)) : [
  { title: 'seed 101', seed: 101, servers: 1 },
  { title: 'seed 202', seed: 202, servers: 1 },
  { title: 'seed 303', seed: 303, servers: 1 },
  { title: 'seed 404, two server processes on one database', seed: 404, servers: 2 },
  { title: 'a new seed every run (printed; set SIM_SEED to replay)', seed: CLOCK_SEED, servers: 1 },
];
const PARALLEL = Number(process.env.SIM_PARALLEL) || 6;
const TIME_LIMIT_MS = 150000;
const MAX_VIOLATIONS = 40;

const SERVICES = ['Web Design', 'Development', 'SEO'];
const APPOINTMENT_MINUTES = 60;
const DAYS_AHEAD = 365; // the last date a customer can book is this many days after today's date
const HEX24 = /^[0-9a-f]{24}$/;
const LIST_KEYS = ['createdAt', 'date', 'email', 'id', 'name', 'reminderError', 'reminderSentAt', 'service', 'time', 'updatedAt'].join(',');
const LOG_KEYS = ['action', 'appointmentId', 'details', 'id', 'timestamp'].join(',');
const MODEL_FIELDS = ['name', 'email', 'service', 'date', 'time', 'reminderSentAt', 'reminderError'];
// Anything that looks like a stack trace or a path on the server's disk.
const LEAK_RE = /\bat\s+[\w$.<>]+\s+\(|node_modules|\.js:\d+|[A-Za-z]:\\\\|file:\/\/|\/home\/|\/Users\//;
const MARKER = 'INJECTED-BY-SIMULATION';

// How often each kind of action is played per seed. The deck is shuffled with the seed, every
// action picks its own targets and values at random, and a few extra random draws are added.
const DECK = {
  openList: 6,
  fullEdit: 22,
  editName: 14,
  editEmail: 10,
  editService: 14,
  editDateOnly: 10,
  editTimeOnly: 12,
  moveToFreeSlot: 18,
  moveAroundMidnight: 14,
  moveIntoThePast: 12,
  moveOntoTakenSlot: 14,
  moveOntoOverlap: 14,
  moveExactlyOneHourAway: 12,
  moveOntoOwnTime: 8,
  moveWithinOwnHour: 6,
  moveOntoOtherServiceSlot: 8,
  invalidEdits: 16,
  massAssignment: 4,
  invalidId: 4,
  unknownId: 4,
  editDeleted: 8,
  deleteDeleted: 6,
  deleteOne: 14,
  deleteThenRebook: 6,
  customerBooksFree: 22,
  customerBooksTaken: 8,
  customerBooksOverlap: 6,
  customerBooksOneHourAway: 6,
  customerInvalid: 5,
  customerBooksLastDay: 3,
  customerBooksWhileMailIsDown: 2,
  clockChangeNight: 4,
  reminderKeptByNameEdit: 4,
  reminderKeptByOwnTimeMove: 3,
  reminderKeptByRejectedMove: 3,
  reminderResetByMove: 4,
  reminderResetByEmailChange: 3,
  logoutAndBackIn: 5,
  strangerTriesAdminApi: 4,
  crossSiteRequests: 4,
  raceMoveVsBookingSameSlot: 8,
  raceBookingIntoVacatedSlot: 6,
  raceDeleteVsBooking: 5,
  twoAdminsDifferentFields: 6,
  twoAdminsSameField: 5,
  twoAdminsMoveSameAppointment: 5,
  twoAdminsMoveOntoSameSlot: 6,
  twoAdminsSwap: 5,
  twoAdminsDeleteVsEdit: 6,
  twoAdminsDoubleDelete: 4,
  stampede: 4,
  randomMix: 12,
};
const EXTRA_RANDOM_ACTIONS = 30;

// ---------------------------------------------------------------------------
// Calendar arithmetic (written here on purpose, independent of the app's time.js)
// ---------------------------------------------------------------------------
const pad2 = (n) => String(n).padStart(2, '0');
const dayNumber = (date) => {
  const [y, m, d] = date.split('-').map(Number);
  return Math.round(Date.UTC(y, m - 1, d) / 86400000);
};
const dateOfDay = (n) => new Date(n * 86400000).toISOString().slice(0, 10);
const addDays = (date, n) => dateOfDay(dayNumber(date) + n);
const timeOfMinute = (m) => `${pad2(Math.floor(m / 60))}:${pad2(m % 60)}`;
const minuteOfTime = (time) => {
  const [h, m] = time.split(':').map(Number);
  return h * 60 + m;
};
// Minutes on the wall clock since a fixed day: two starts clash when these differ by less than 60.
const startOf = (a) => dayNumber(a.date) * 1440 + minuteOfTime(a.time);
const slotAt = (minutes) => {
  const day = Math.floor(minutes / 1440);
  return { date: dateOfDay(day), time: timeOfMinute(minutes - day * 1440) };
};
const sameSlot = (a, b) => a.date === b.date && a.time === b.time;

// The business clock. Appointments are wall-clock times there; how far apart two of them really are
// differs from what the clock says on the nights the clocks change.
const zoneClock = new Intl.DateTimeFormat('en-CA', {
  timeZone: TEST_TIMEZONE, hourCycle: 'h23', year: 'numeric', month: '2-digit', day: '2-digit', hour: '2-digit', minute: '2-digit', second: '2-digit',
});
// What the business clock shows at an instant (in minutes since 1970 UTC), as minutes since the same fixed day as startOf.
function clockAt(instant) {
  const p = {};
  for (const { type, value } of zoneClock.formatToParts(new Date(instant * 60000))) p[type] = Number(value);
  return Date.UTC(p.year, p.month - 1, p.day, p.hour, p.minute) / 60000;
}
// The instant (in minutes since 1970 UTC) at which the business clock shows this date and time.
const instants = new Map();
function instantOf(a) {
  const key = `${a.date}T${a.time}`;
  let instant = instants.get(key);
  if (instant === undefined) {
    const wall = startOf(a);
    instant = wall - (clockAt(wall) - wall);
    instant = wall - (clockAt(instant) - instant);
    instants.set(key, instant);
  }
  return instant;
}
// False for the hour that is skipped when daylight saving time starts.
const clockShows = (a) => clockAt(instantOf(a)) === startOf(a);
const tooClose = (a, b) => Math.abs(startOf(a) - startOf(b)) < APPOINTMENT_MINUTES || Math.abs(instantOf(a) - instantOf(b)) < APPOINTMENT_MINUTES;

// The dates from `from` to `to` days from today on which the clocks change.
function clockNights(from, to) {
  const today = dateInDays(0);
  const nights = [];
  for (let n = from; n <= to; n++) {
    const date = addDays(today, n);
    const hours = instantOf({ date, time: '12:00' }) - instantOf({ date: addDays(date, -1), time: '12:00' });
    if (hours !== 1440) nights.push({ date, forward: hours < 1440 });
  }
  return nights;
}
const CLOCK_NIGHTS = clockNights(2, DAYS_AHEAD);
const FORWARD_NIGHT = CLOCK_NIGHTS.find((night) => night.forward)?.date ?? null; // no 02:00-02:59 on this date

const lastBookableDate = () => addDays(dateInDays(0), DAYS_AHEAD);
// The window moves on at midnight, so in the last minutes before it one day more is taken.
const firstDateTooFar = () => addDays(lastBookableDate(), clockAt(Date.now() / 60000) % 1440 >= 1435 ? 2 : 1);

// Why a customer cannot book this start, as the fields the answer has to name; null when it is bookable.
function refusedStart(slot) {
  if (instantOf(slot) <= Date.now() / 60000) return [['date', 'time']];
  if (slot.date > lastBookableDate()) return [['date']];
  return clockShows(slot) ? null : [['time']];
}
const iso = (d) => (d ? new Date(d).toISOString() : null);
const isIso = (v) => typeof v === 'string' && !Number.isNaN(Date.parse(v)) && new Date(v).toISOString() === v;
const clip = (text, max = 300) => {
  const s = String(text ?? '');
  return s.length > max ? `${s.slice(0, max)}… (${s.length} characters)` : s;
};

function randomMinuteOfDay(rng) {
  const r = rng.next();
  if (r < 0.5) return 8 * 60 + 15 * rng.int(0, 40); // 08:00 .. 18:00
  if (r < 0.8) return (22 * 60 + 5 * rng.int(0, 47)) % 1440; // 22:00 .. 01:55, around midnight
  if (r < 0.95) return 15 * rng.int(0, 95);
  return rng.int(0, 1439);
}

// The same time written the three ways the API accepts.
function wireTime(time, rng) {
  const r = rng.next();
  if (r < 0.6) return time;
  if (r < 0.8) return `${time}:00`;
  return time.startsWith('0') ? time.slice(1) : time;
}

function shuffle(list, rng) {
  for (let i = list.length - 1; i > 0; i--) {
    const j = rng.int(0, i);
    [list[i], list[j]] = [list[j], list[i]];
  }
  return list;
}

function permutations(n) {
  const out = [];
  const idx = [...Array(n).keys()];
  const walk = (k) => {
    if (k === n) return void out.push(idx.slice());
    for (let i = k; i < n; i++) {
      [idx[k], idx[i]] = [idx[i], idx[k]];
      walk(k + 1);
      [idx[k], idx[i]] = [idx[i], idx[k]];
    }
  };
  walk(0);
  return out;
}

// ---------------------------------------------------------------------------
// The model: what the specification says each request does
// ---------------------------------------------------------------------------
const NO_REMINDER = Object.freeze({ retryAt: null, attempts: 0, claimedAt: null });
const isMarked = (a) => a.reminderSentAt !== null || a.reminderError !== null || a.raw.retryAt !== null || a.raw.attempts !== 0;

function findClash(appts, candidate, exceptId) {
  for (const other of appts.values()) {
    if (other.id === exceptId || other.service !== candidate.service) continue;
    if (tooClose(other, candidate)) return other;
  }
  return null;
}

// One request applied to one state. Returns the status the spec demands and the state afterwards.
function simulate(appts, op, res) {
  if (op.force) return { status: op.force, appts };

  if (op.type === 'book') {
    if (!op.valid) return { status: 400, appts };
    if (findClash(appts, op.norm, null)) return { status: 409, appts };
    const id = res.status === 201 && typeof res.data?.appointmentId === 'string' ? res.data.appointmentId : `unknown-${op.seq}`;
    const appt = Object.freeze({ id, ...op.norm, reminderSentAt: null, reminderError: null, raw: NO_REMINDER });
    return { status: 201, appts: new Map(appts).set(id, appt), appt, log: { appointmentId: id, action: 'create', snap: appt } };
  }

  if (op.type === 'put') {
    if (!op.idValid || !op.valid) return { status: 400, appts };
    const current = appts.get(op.id);
    if (!current) return { status: 404, appts };
    const next = { ...current, ...op.changes };
    const rescheduled = !sameSlot(next, current);
    const serviceChanged = next.service !== current.service;
    if ((rescheduled || serviceChanged) && findClash(appts, next, current.id)) return { status: 409, appts, rejectedMoveOfMarked: isMarked(current) };
    const resets = rescheduled || next.email !== current.email;
    let effect = null;
    if (isMarked(current)) {
      // The spec says a move or a new email resets the reminder; it is silent about a change of
      // service alone, so the generators never do that to an appointment with reminder state.
      if (serviceChanged && !resets) throw new Error('test bug: a service-only change was aimed at an appointment with reminder state');
      effect = resets ? 'reset' : 'kept';
    }
    if (resets) Object.assign(next, { reminderSentAt: null, reminderError: null, raw: NO_REMINDER });
    const appt = Object.freeze(next);
    return { status: 200, appts: new Map(appts).set(appt.id, appt), appt, effect, log: { appointmentId: appt.id, action: 'edit', snap: appt } };
  }

  if (!op.idValid) return { status: 400, appts };
  const current = appts.get(op.id);
  if (!current) return { status: 404, appts };
  const rest = new Map(appts);
  rest.delete(op.id);
  return { status: 200, appts: rest, log: { appointmentId: current.id, action: 'delete', snap: current } };
}

// A batch of requests applied in one particular order.
function play(appts, ops, results, order) {
  const out = { order, statuses: new Array(ops.length), after: new Array(ops.length).fill(null), effects: new Array(ops.length).fill(null), logs: [], rejectedMoves: 0, appts };
  for (const i of order) {
    const step = simulate(out.appts, ops[i], results[i]);
    out.statuses[i] = step.status;
    out.after[i] = step.appt ?? null;
    out.effects[i] = step.effect ?? null;
    if (step.rejectedMoveOfMarked) out.rejectedMoves += 1;
    if (step.log) out.logs.push(step.log);
    out.appts = step.appts;
  }
  return out;
}

function listDiff(appts, list) {
  for (const row of list) {
    const expected = appts.get(row.id);
    if (!expected) return `the admin list contains ${row.id} (${JSON.stringify(row.name)}, ${row.service} ${row.date} ${row.time}) which should not exist`;
    for (const field of MODEL_FIELDS) {
      if (row[field] !== expected[field]) {
        return `appointment ${row.id}: ${field} is ${JSON.stringify(row[field])} but should be ${JSON.stringify(expected[field])}`;
      }
    }
  }
  if (list.length !== appts.size) {
    const listed = new Set(list.map((row) => row.id));
    const missing = [...appts.values()].filter((a) => !listed.has(a.id)).slice(0, 3);
    return `the admin list has ${list.length} appointments but there should be ${appts.size}; missing e.g. ${missing.map((a) => `${a.id} (${a.service} ${a.date} ${a.time})`).join(', ')}`;
  }
  return null;
}

function expectedPublic(appts, from, to) {
  return [...appts.values()]
    .filter((a) => a.date >= from && a.date <= to)
    .map((a) => ({ service: a.service, date: a.date, time: a.time }))
    .sort((a, b) => `${a.date}T${a.time}|${a.service}`.localeCompare(`${b.date}T${b.time}|${b.service}`));
}

function publicDiff(appts, feed, from, to) {
  if (!Array.isArray(feed)) return `the public feed is not a list: ${clip(JSON.stringify(feed))}`;
  let previous = '';
  for (const row of feed) {
    const keys = row && typeof row === 'object' ? Object.keys(row).sort().join(',') : typeof row;
    if (keys !== 'date,service,time') return `a public row has the fields "${keys}" (only service, date and time may be shown): ${clip(JSON.stringify(row))}`;
    const key = `${row.date}T${row.time}`;
    if (key < previous) return `the public feed is not sorted by start: ${key} comes after ${previous}`;
    previous = key;
  }
  const expected = expectedPublic(appts, from, to);
  const actual = feed.slice().sort((a, b) => `${a.date}T${a.time}|${a.service}`.localeCompare(`${b.date}T${b.time}|${b.service}`));
  if (actual.length !== expected.length) return `the public feed shows ${actual.length} slots but should show ${expected.length}`;
  for (let i = 0; i < expected.length; i++) {
    if (actual[i].service !== expected[i].service || actual[i].date !== expected[i].date || actual[i].time !== expected[i].time) {
      return `public slot ${JSON.stringify(actual[i])} should be ${JSON.stringify(expected[i])}`;
    }
  }
  return null;
}

const logDetailsOk = (expected, actual) => typeof actual.details === 'string' && actual.details.length > 0
  && (!expected.snap || (actual.details.includes(expected.snap.name) && actual.details.includes(expected.snap.date) && actual.details.includes(expected.snap.time)));
const logSame = (expected, actual) => actual.appointmentId === expected.appointmentId && actual.action === expected.action && logDetailsOk(expected, actual);
const logText = (e) => `${e.action} of ${e.appointmentId}${e.snap ? ` (${JSON.stringify(e.snap.name)} ${e.snap.date} ${e.snap.time})` : ''}`;

// Compares the model's sequence of successful changes with the log (both oldest first).
// With several server processes, entries written in the very same millisecond have no defined
// order between them (the log is sorted by timestamp), so those may appear in either order.
function logDiff(expected, actual, tolerant) {
  if (expected.length !== actual.length) {
    return `the log has ${actual.length} entries but ${expected.length} changes succeeded`;
  }
  if (!tolerant) {
    for (let i = 0; i < expected.length; i++) {
      if (!logSame(expected[i], actual[i])) {
        return `log entry ${i + 1} of ${actual.length} (oldest first) is ${JSON.stringify(actual[i])} but should record the ${logText(expected[i])}`;
      }
    }
    return null;
  }
  let i = 0;
  while (i < actual.length) {
    let j = i + 1;
    while (j < actual.length && actual[j].timestamp === actual[i].timestamp) j += 1;
    const pool = expected.slice(i, j);
    for (let k = i; k < j; k++) {
      const at = pool.findIndex((e) => e && logSame(e, actual[k]));
      if (at === -1) return `log entry ${k + 1} of ${actual.length} (oldest first) is ${JSON.stringify(actual[k])} but should record the ${logText(expected[k])}`;
      pool[at] = null;
    }
    i = j;
  }
  return null;
}

// Is the body of one answer what the spec documents?
function bodyProblem(op, res, after) {
  const d = res.data;
  if (d === null || typeof d !== 'object' || Array.isArray(d)) return `the answer is not a JSON object: ${clip(res.text)}`;
  const keys = Object.keys(d).sort().join(',');
  if (op.type === 'book' && res.status === 201) {
    if (keys !== 'appointmentId,emailSent,success') return `a booking answer has the fields "${keys}"`;
    if (d.success !== true) return `success is ${JSON.stringify(d.success)}`;
    if (typeof d.appointmentId !== 'string' || !HEX24.test(d.appointmentId)) return `appointmentId is ${JSON.stringify(d.appointmentId)}`;
    if (d.emailSent !== (op.expectEmailSent !== false)) return `emailSent is ${JSON.stringify(d.emailSent)}`;
    return null;
  }
  if (op.type === 'put' && res.status === 200) {
    if (keys !== 'appointment,success' || d.success !== true) return `an edit answer has the fields "${keys}" and success ${JSON.stringify(d.success)}`;
    const a = d.appointment;
    if (!a || typeof a !== 'object') return 'the edit answer carries no appointment';
    if (Object.keys(a).sort().join(',') !== LIST_KEYS) return `the returned appointment has the fields "${Object.keys(a).sort().join(',')}"`;
    if (a.id !== op.id) return `the returned appointment is ${a.id}, not ${op.id}`;
    for (const field of MODEL_FIELDS) {
      if (a[field] !== after[field]) return `the returned appointment has ${field} = ${JSON.stringify(a[field])}, it should be ${JSON.stringify(after[field])}`;
    }
    if (!isIso(a.createdAt) || !isIso(a.updatedAt)) return 'the returned appointment has unusable timestamps';
    return null;
  }
  if (op.type === 'del' && res.status === 200) {
    return keys === 'success' && d.success === true ? null : `a delete answer should be {"success":true}, got ${clip(res.text)}`;
  }
  if (typeof d.error !== 'string' || !d.error) return `an error answer must carry { error }: ${clip(res.text)}`;
  if ('appointment' in d || 'appointmentId' in d) return `a refused request still returned appointment data: ${clip(res.text)}`;
  if (op.type === 'book' && res.status === 400) {
    if (!d.fields || typeof d.fields !== 'object' || Array.isArray(d.fields)) return `a refused booking must say which fields are wrong: ${clip(res.text)}`;
    for (const alternatives of op.badFields ?? []) {
      if (!alternatives.some((f) => typeof d.fields[f] === 'string' && d.fields[f])) {
        return `"fields" does not name ${alternatives.join(' or ')}: ${clip(res.text)}`;
      }
    }
  }
  return null;
}

function describeOp(op) {
  const who = op.via?.name ? ` [${op.via.name}]` : '';
  const headers = op.headers ? ` headers ${JSON.stringify(op.headers)}` : '';
  if (op.type === 'book') return `POST /api/appointments ${clip(JSON.stringify(op.body), 260)}${headers}${who}`;
  if (op.type === 'del') return `DELETE /api/appointments/${op.id}${headers}${who}`;
  return `PUT /api/appointments/${op.id} ${clip(op.raw ? String(op.rawBody) : JSON.stringify(op.body), 260)}${headers}${who}`;
}

// Same-service appointments that start less than an hour apart (there must be none).
function overlapsIn(rows) {
  const found = [];
  for (const service of new Set(rows.map((r) => r.service))) {
    const sorted = rows.filter((r) => r.service === service).sort((a, b) => startOf(a) - startOf(b));
    for (let i = 1; i < sorted.length; i++) {
      if (tooClose(sorted[i], sorted[i - 1])) {
        found.push(`${service}: ${sorted[i - 1].date} ${sorted[i - 1].time} and ${sorted[i].date} ${sorted[i].time}`);
      }
    }
  }
  return found;
}

// ---------------------------------------------------------------------------
// Test data
// ---------------------------------------------------------------------------
const NAME_POOL = [
  'Jane Doe', 'José Álvarez', '李小龙', "O'Brien & Sons", '<script>alert(1)</script>', 'Zoë 🚀 Müller',
  "Robert'); DROP TABLE appointments;--", '{"$gt":""}', 'Anne-Marie van der Berg', 'A', 'x'.repeat(100),
  '=HYPERLINK("http://evil.test")', 'Søren Kierkegaard', 'محمد علي', 'Ольга Иванова', '<img src=x onerror=alert(1)>',
  '../../etc/passwd', 'null', '0', '%00%0a', 'Mr. "Quotes" \\ Backslash', '👩\u200d💻 Dev', 'علی\u200cرضا',
];

// [label, (sim, appointment) => { body } | { raw: true, rawBody, contentType } (+ force: status)]
// Every one of these must be refused and must leave the appointment exactly as it was.
const INVALID_EDITS = [
  ['time 25:00', () => ({ body: { time: '25:00' } })],
  ['time 24:00', () => ({ body: { time: '24:00' } })],
  ['time 12:60', () => ({ body: { time: '12:60' } })],
  ['time as a word', () => ({ body: { time: 'noon' } })],
  ['time empty', () => ({ body: { time: '' } })],
  ['time as a number', () => ({ body: { time: 930 } })],
  ['time null', () => ({ body: { time: null } })],
  ['time without minutes', () => ({ body: { time: '12' } })],
  ['time with one-digit minutes', () => ({ body: { time: '1:5' } })],
  ['time on a 12-hour clock', () => ({ body: { time: '2:30 PM' } })],
  ['time negative', () => ({ body: { time: '-1:00' } })],
  ['time as an array', () => ({ body: { time: ['10:00'] } })],
  ['service unknown', () => ({ body: { service: 'Consulting' } })],
  ['service in the wrong case', () => ({ body: { service: 'seo' } })],
  ['service label instead of its value', () => ({ body: { service: 'SEO & Analytics' } })],
  ['service empty', () => ({ body: { service: '' } })],
  ['service null', () => ({ body: { service: null } })],
  ['service as an array', () => ({ body: { service: ['SEO'] } })],
  ['service "Other"', () => ({ body: { service: 'Other' } })],
  ['service as a number', () => ({ body: { service: 1 } })],
  ['name empty', () => ({ body: { name: '' } })],
  ['name only spaces', () => ({ body: { name: '     ' } })],
  ['name of 101 characters', () => ({ body: { name: 'x'.repeat(101) } })],
  ['name with a control character', () => ({ body: { name: 'Bad\u0007Name' } })],
  ['name with a NUL byte', () => ({ body: { name: 'Bad\u0000Name' } })],
  ['name with a C1 control character', () => ({ body: { name: 'Bad\u0085Name' } })],
  ['name with the 8-bit escape character', () => ({ body: { name: 'Bad\u009b31mName' } })],
  ['name with a zero-width space', () => ({ body: { name: 'Bad\u200bName' } })],
  ['name with a right-to-left override', () => ({ body: { name: 'Bad \u202eemaN' } })],
  ['name with a direction isolate', () => ({ body: { name: 'Bad \u2067Name\u2069' } })],
  ['name with nothing visible in it', () => ({ body: { name: '\u200d\u200c' } })],
  ['name as a number', () => ({ body: { name: 42 } })],
  ['name null', () => ({ body: { name: null } })],
  ['name as an object', () => ({ body: { name: { first: 'A' } } })],
  ['name as an array', () => ({ body: { name: ['A'] } })],
  ['name as a boolean', () => ({ body: { name: true } })],
  ['email without @', () => ({ body: { email: 'not-an-email' } })],
  ['email empty', () => ({ body: { email: '' } })],
  ['email with two @', () => ({ body: { email: 'two@@example.test' } })],
  ['email with a space', () => ({ body: { email: 'spa ce@example.test' } })],
  ['email with a line break', () => ({ body: { email: 'a@example.test\r\nBcc: b@example.test' } })],
  ['email with a zero-width space', () => ({ body: { email: 'zero\u200bwidth@example.test' } })],
  ['email with a soft hyphen', () => ({ body: { email: 'soft\u00adhyphen@example.test' } })],
  ['email with a right-to-left override', () => ({ body: { email: 'over\u202eride@example.test' } })],
  ['email with a C1 control character', () => ({ body: { email: 'c1\u0085@example.test' } })],
  ['email longer than 254', () => ({ body: { email: `${'a'.repeat(64)}@${'b'.repeat(63)}.${'c'.repeat(63)}.${'d'.repeat(63)}.test` } })],
  ['email as a number', () => ({ body: { email: 123 } })],
  ['email null', () => ({ body: { email: null } })],
  ['email without a domain', () => ({ body: { email: 'user@' } })],
  ['email without a local part', () => ({ body: { email: '@example.test' } })],
  ['date 30 February', () => ({ body: { date: '2027-02-30' } })],
  ['date 29 February in a non-leap year', () => ({ body: { date: '2027-02-29' } })],
  ['date month 13', () => ({ body: { date: '2027-13-01' } })],
  ['date as a word', () => ({ body: { date: 'tomorrow' } })],
  ['date empty', () => ({ body: { date: '' } })],
  ['date as a number', () => ({ body: { date: 20270101 } })],
  ['date without leading zeros', () => ({ body: { date: '2027-1-5' } })],
  ['date with slashes', () => ({ body: { date: '01/05/2027' } })],
  ['date null', () => ({ body: { date: null } })],
  ['date with a time attached', () => ({ body: { date: '2027-01-05T10:00:00Z' } })],
  ['empty body', () => ({ body: {} })],
  ['only unknown fields', () => ({ body: { foo: MARKER, id: MARKER, reminderSentAt: null, isAdmin: true } })],
  ['array body', () => ({ body: [] })],
  ['array of changes', (s) => ({ body: [{ name: `${MARKER} ${s.uniq()}` }] })],
  ['valid name with an invalid time', () => ({ body: { name: `${MARKER} name`, time: '99:99' } })],
  ['valid move with an invalid service', (s, x) => ({ body: { ...s.freeSlot(x.service, { excludeId: x.id }), service: 'Nope' } })],
  ['valid email with an invalid date', () => ({ body: { email: 'must.not.stick@example.test', date: '2027-02-31' } })],
  ['all five fields, one invalid', (s, x) => ({ body: { name: `${MARKER} name`, email: 'must.not.stick@example.test', service: 'SEO', date: s.freeSlot('SEO', { excludeId: x.id }).date, time: 'bad' } })],
  ['valid time with an invalid name', () => ({ body: { time: '03:33', name: '' } })],
  ['malformed JSON', () => ({ raw: true, rawBody: '{"name": ', contentType: 'application/json' })],
  ['a JSON string as the body', () => ({ raw: true, rawBody: `"${MARKER}"`, contentType: 'application/json' })],
  ['JSON null as the body', () => ({ raw: true, rawBody: 'null', contentType: 'application/json' })],
  ['no body at all', () => ({ raw: true, rawBody: undefined })],
  ['a form-encoded body', () => ({ raw: true, rawBody: `name=${MARKER}`, contentType: 'application/x-www-form-urlencoded' })],
  ['JSON sent as text/plain', () => ({ raw: true, rawBody: JSON.stringify({ name: MARKER }), contentType: 'text/plain' })],
  ['a body over 10kb', () => ({ body: { name: 'x'.repeat(20000) }, force: 413 })],
];

// [label, (sim, validBooking) => body, fields that must be named in the answer]
const INVALID_BOOKINGS = [
  ['yesterday', (s, good) => ({ ...good, date: addDays(s.today, -1) }), [['date', 'time']]],
  ['a week ago', (s, good) => ({ ...good, date: addDays(s.today, -7) }), [['date', 'time']]],
  ['more than a year ahead', (s, good) => ({ ...good, date: addDays(s.today, 400) }), [['date']]],
  ['the day after the last bookable day', (s, good) => ({ ...good, date: firstDateTooFar() }), [['date']]],
  ['the first minute after the last bookable day', (s, good) => ({ ...good, date: firstDateTooFar(), time: '00:00' }), [['date']]],
  ...(FORWARD_NIGHT ? [['a time the clock skips', (s, good) => ({ ...good, date: FORWARD_NIGHT, time: `02:${pad2(s.rng.int(0, 59))}` }), [['time']]]] : []),
  ['no name', (s, good) => ({ ...good, name: undefined }), [['name']]],
  ['a blank name', (s, good) => ({ ...good, name: '   ' }), [['name']]],
  ['a name of 101 characters', (s, good) => ({ ...good, name: 'y'.repeat(101) }), [['name']]],
  ['a name with a C1 control character', (s, good) => ({ ...good, name: 'Bad\u0090Name' }), [['name']]],
  ['a name with a right-to-left override', (s, good) => ({ ...good, name: 'Bad \u202eemaN' }), [['name']]],
  ['a name with nothing visible in it', (s, good) => ({ ...good, name: '\u200b\u200d' }), [['name']]],
  ['an email with a zero-width space', (s, good) => ({ ...good, email: `zero\u200b${good.email}` }), [['email']]],
  ['the service label instead of its value', (s, good) => ({ ...good, service: 'SEO & Analytics' }), [['service']]],
  ['an unknown service', (s, good) => ({ ...good, service: 'Consulting' }), [['service']]],
  ['a time like 7pm', (s, good) => ({ ...good, time: '7pm' }), [['time']]],
  ['an email without @', (s, good) => ({ ...good, email: 'nope' }), [['email']]],
  ['an impossible date', (s, good) => ({ ...good, date: '2027-02-30' }), [['date']]],
  ['numbers in every field', () => ({ name: 1, email: 2, service: 3, date: 4, time: 5 }), [['name'], ['email'], ['service'], ['date'], ['time']]],
  ['an empty object', () => ({}), [['name'], ['email'], ['service'], ['date'], ['time']]],
  ['an array', () => ([]), [['name'], ['email'], ['service'], ['date'], ['time']]],
];

// Enough entries per action that the planned number of actions gets through the whole table.
const INVALID_EDITS_PER_ACTION = Math.max(4, Math.ceil(INVALID_EDITS.length / DECK.invalidEdits));
const INVALID_BOOKINGS_PER_ACTION = Math.max(3, Math.ceil(INVALID_BOOKINGS.length / DECK.customerInvalid));

// How often each kind of answer has to come up in a run, and an action that always brings it about.
// The deck alone nearly always does; what is missing after it is made up for with that action.
const NEEDED = [
  ['POST /api/appointments -> 201', 60, (s) => { const service = s.rng.pick(SERVICES); return s.one(s.book(service, s.freeSlot(service))); }],
  ['POST /api/appointments -> 409', 20, (s) => ACTIONS.customerBooksTaken(s)],
  ['POST /api/appointments -> 400', 10, (s) => ACTIONS.customerInvalid(s)],
  ['POST /api/appointments -> 403', 3, (s) => ACTIONS.crossSiteRequests(s)],
  ['PUT /api/appointments/:id -> 200', 120, (s) => ACTIONS.editName(s)],
  ['PUT /api/appointments/:id -> 409', 40, (s) => ACTIONS.moveOntoTakenSlot(s)],
  ['PUT /api/appointments/:id -> 400', 60, (s) => ACTIONS.invalidEdits(s)],
  ['PUT /api/appointments/:id -> 404', 10, (s) => ACTIONS.editDeleted(s)],
  ['PUT /api/appointments/:id -> 401', 20, (s) => ACTIONS.strangerTriesAdminApi(s)],
  ['PUT /api/appointments/:id -> 403', 6, (s) => ACTIONS.crossSiteRequests(s)],
  ['PUT /api/appointments/:id -> 413', 1, (s) => ACTIONS.invalidEdits(s)],
  ['DELETE /api/appointments/:id -> 200', 25, (s) => ACTIONS.deleteOne(s)],
  ['DELETE /api/appointments/:id -> 404', 10, (s) => ACTIONS.deleteDeleted(s)],
  ['DELETE /api/appointments/:id -> 400', 4, (s) => ACTIONS.invalidId(s)],
  ['DELETE /api/appointments/:id -> 401', 15, (s) => ACTIONS.strangerTriesAdminApi(s)],
  ['DELETE /api/appointments/:id -> 403', 3, (s) => ACTIONS.crossSiteRequests(s)],
  ['GET /api/appointments -> 401', 15, (s) => ACTIONS.strangerTriesAdminApi(s)],
  ['GET /api/logs -> 401', 10, (s) => ACTIONS.strangerTriesAdminApi(s)],
  ['POST /api/logout -> 200', 5, (s) => ACTIONS.logoutAndBackIn(s)],
  ['POST /api/login -> 200', 8, (s) => ACTIONS.logoutAndBackIn(s)],
];

// ---------------------------------------------------------------------------
// One simulation
// ---------------------------------------------------------------------------
class Simulation {
  constructor({ seed, title, apps, mail, db }) {
    this.seed = seed;
    this.title = title;
    this.apps = apps;
    this.mail = mail;
    this.db = db;
    this.baseUrls = apps.map((a) => a.baseUrl);
    this.tolerantLogOrder = apps.length > 1;
    this.rng = prng(seed);

    this.today = dateInDays(0);
    // The usual days keep away from the nights the clocks change: those have an action of their own.
    const nights = clockNights(-90, 60).map((night) => dayNumber(night.date));
    const days = (from, step, count) => {
      const found = [];
      for (let n = from; found.length < count; n += step) {
        const date = addDays(this.today, n);
        if (!nights.some((night) => Math.abs(night - dayNumber(date)) <= 1)) found.push(date);
      }
      return found;
    };
    this.days = { future: days(3, 1, 7), nearPast: days(-3, -1, 3), farPast: days(-50, -1, 2) };
    this.days.past = [...this.days.nearPast, ...this.days.farPast];
    this.days.any = [...this.days.future, ...this.days.past];
    // The feed without a range covers "31 days back" up to the last bookable day: the near past days
    // are inside it and the far past days outside, whichever side of midnight the server is on.
    this.defaultFrom = addDays(this.today, -25);
    this.defaultTo = addDays(this.today, DAYS_AHEAD);
    this.wideFrom = addDays(this.today, -200);
    this.wideTo = addDays(this.today, 380);

    this.model = { appts: new Map(), logs: [], deleted: [] };
    this.violations = [];
    this.histogram = new Map();
    this.statuses = new Map();
    this.actionCounts = new Map();
    this.successes = { create: 0, edit: 0, delete: 0 };
    this.reminders = { marks: 0, kept: 0, reset: 0, keptAfterRejectedMove: 0 };
    this.expectedMail = new Map();
    this.createdAt = new Map();
    this.updatedAt = new Map();
    this.counter = 0;
    this.opSeq = 0;
    this.requests = 0;
    this.step = 0;
    this.action = 'setup';
    this.concurrentBatches = 0;
    this.resyncs = 0;
    this.invalidEditCursor = 0;
    this.invalidBookingCursor = 0;
    this.invalidEditOrder = [];
    this.invalidBookingOrder = [];
    this.lastDayTurns = 0;
    this.clockTurns = 0;
    this.crossSiteTurns = 0;
    this.outcomes = new Map();
    this.topUps = 0;
    this.final = null;

    this.customer = this.agent('customer');
    this.A = this.agent('admin A');
    this.B = this.agent('admin B');
    this.observer = this.agent('observer');
  }

  // ---- plumbing ------------------------------------------------------------
  // A browser: keeps its cookies, and with two servers behind one site lands on either of them.
  agent(name) {
    const sim = this;
    const clients = this.baseUrls.map((url) => client(url));
    const shareCookies = (from) => {
      for (const c of clients) {
        if (c === from) continue;
        c.jar.clear();
        for (const [k, v] of from.jar) c.jar.set(k, v);
      }
    };
    const agent = {
      name,
      async request(method, path, { server, ...options } = {}) {
        const index = server ?? (clients.length === 1 ? 0 : sim.rng.int(0, clients.length - 1));
        const res = await clients[index].request(method, path, options);
        if (clients.length > 1 && (path === '/api/login' || path === '/api/logout')) shareCookies(clients[index]);
        sim.observe(method, path, res);
        return res;
      },
      get: (path, options) => agent.request('GET', path, options),
      post: (path, json, options = {}) => agent.request('POST', path, { json, ...options }),
      put: (path, json, options = {}) => agent.request('PUT', path, { json, ...options }),
      del: (path, options) => agent.request('DELETE', path, options),
      login: (options = {}) => agent.request('POST', '/api/login', { json: { password: TEST_ADMIN_PASSWORD }, ...options }),
      cookie: () => clients[0].jar.get('admin_session') ?? null,
    };
    return agent;
  }

  observe(method, path, res) {
    this.requests += 1;
    const route = path.split('?')[0].replace(/^\/api\/appointments\/.+$/, '/api/appointments/:id');
    const key = `${method} ${route} -> ${res.status}`;
    this.histogram.set(key, (this.histogram.get(key) ?? 0) + 1);
    this.statuses.set(res.status, (this.statuses.get(res.status) ?? 0) + 1);
    if (res.status >= 500) this.violation('5xx', `${method} ${path} answered ${res.status}: ${clip(res.text)}`);
    if (path.startsWith('/api/') && res.status >= 400) {
      const type = res.headers.get('content-type') || '';
      if (!type.includes('application/json') || typeof res.data?.error !== 'string' || !res.data.error) {
        this.violation('body', `${method} ${path} answered ${res.status} without a JSON { error }: ${type} ${clip(res.text)}`);
      }
      if (LEAK_RE.test(res.text)) this.violation('body', `${method} ${path} answered ${res.status} and leaks internals: ${clip(res.text)}`);
    }
  }

  violation(category, message) {
    this.violations.push({ category, step: this.step, action: this.action, message });
    if (this.violations.length >= MAX_VIOLATIONS) {
      throw new Error(`stopped after ${MAX_VIOLATIONS} problems; the first one: [${this.violations[0].category}] ${this.violations[0].message}`);
    }
  }

  expect(condition, category, message) {
    if (!condition) this.violation(category, message);
    return Boolean(condition);
  }

  // A step whose outcome the scenario itself guarantees, whatever the model says; counted as covered.
  must(res, status, what) {
    this.expect(res.status === status, 'status', `${what}: expected ${status}, got ${res.status} ${clip(res.text)}`);
    if (res.status === status) this.outcomes.set(what, (this.outcomes.get(what) ?? 0) + 1);
    return res;
  }

  problems(category) {
    return this.violations.filter((v) => v.category === category);
  }

  report(category) {
    const found = this.problems(category);
    // What the servers themselves complained about (mail that was refused on purpose left out). A
    // "connect EADDRINUSE" there means this computer ran out of outgoing ports, not that the app is wrong.
    const complaints = this.apps.flatMap((app) => app.logs.join('').split('\n')).filter((l) => l.trim() && !/\(simulated\)|✅|TRUST_PROXY/.test(l));
    return `${found.length} problem(s) in the run with seed ${this.seed}:\n${found.slice(0, 6).map((v) => `  - step ${v.step} (${v.action}): ${v.message}`).join('\n')}`
      + (complaints.length ? `\n  server output:\n${complaints.slice(-5).map((l) => `    ${clip(l)}`).join('\n')}` : '');
  }

  // ---- generators ----------------------------------------------------------
  uniq() {
    this.counter += 1;
    return this.counter;
  }

  appts() {
    return [...this.model.appts.values()];
  }

  pick(filter) {
    const list = filter ? this.appts().filter(filter) : this.appts();
    return list.length ? this.rng.pick(list) : null;
  }

  // An appointment a customer could still book around.
  pickUpcoming() {
    return this.pick((a) => a.date >= this.days.future[0] && a.date <= this.days.future.at(-1));
  }

  // Two different appointments for the same service.
  samePair() {
    const groups = SERVICES.map((service) => this.appts().filter((a) => a.service === service)).filter((g) => g.length >= 2);
    if (!groups.length) return null;
    const group = this.rng.pick(groups);
    const first = this.rng.pick(group);
    const second = this.rng.pick(group.filter((a) => a.id !== first.id));
    return [first, second];
  }

  admin() {
    return this.rng.chance(0.5) ? this.A : this.B;
  }

  otherService(service) {
    return this.rng.pick(SERVICES.filter((s) => s !== service));
  }

  newName() {
    const n = this.uniq();
    const base = this.rng.pick(NAME_POOL);
    if (base.length > 90) return { wire: base, norm: base };
    const norm = `${base} #${n}`;
    // Sometimes typed with stray spaces: the server stores it trimmed with single spaces.
    return this.rng.chance(0.25) ? { wire: `   ${base}    #${n}  `, norm } : { wire: norm, norm };
  }

  newEmail(kind) {
    return `${kind}.s${this.seed}.n${this.uniq()}@example.test`;
  }

  randomSlot(pool = 'future') {
    return { date: this.rng.pick(this.days[pool]), time: timeOfMinute(randomMinuteOfDay(this.rng)) };
  }

  // A start that clashes with nothing for this service (and stays an hour away from `awayFrom`).
  freeSlot(service, { pool = 'future', excludeId = null, awayFrom = [] } = {}) {
    for (let tries = 0; tries < 2000; tries++) {
      const slot = this.randomSlot(pool);
      if (findClash(this.model.appts, { service, ...slot }, excludeId)) continue;
      if (awayFrom.some((other) => tooClose(other, slot))) continue;
      return slot;
    }
    throw new Error(`test bug: no free ${service} slot found in the ${pool} days`);
  }

  book(service, slot, { via = this.customer, junk = false, expectEmailSent = true, headers, force, category } = {}) {
    const name = this.newName();
    const email = this.newEmail('customer');
    const body = { name: name.wire, email, service, date: slot.date, time: wireTime(slot.time, this.rng) };
    if (junk) {
      Object.assign(body, {
        id: 'aaaaaaaaaaaaaaaaaaaaaaaa', _id: 'aaaaaaaaaaaaaaaaaaaaaaaa', reminderSentAt: '2020-01-01T00:00:00.000Z', reminderError: MARKER,
        reminderAttempts: 99, createdAt: '2000-01-01T00:00:00.000Z', isAdmin: true, note: MARKER,
      });
    }
    const badFields = refusedStart(slot);
    return { type: 'book', via, body, valid: badFields === null, badFields: badFields ?? [], expectEmailSent, headers, force, category, norm: { name: name.norm, email, service, date: slot.date, time: slot.time } };
  }

  // An admin edit. `fields` holds the canonical values; names and times go over the wire the way
  // a person might type them.
  edit(id, wanted, { via = this.admin(), headers, server, force, category } = {}) {
    const body = {};
    const changes = {};
    const fields = { ...wanted };
    // An admin may move an appointment into the past or far ahead. What happens to one dragged into the
    // hour that does not exist on the night the clocks go forward is not specified, so it goes an hour later.
    const now = this.model.appts.get(id);
    const target = { date: fields.date ?? now?.date, time: fields.time ?? now?.time };
    if (target.date && target.time && !clockShows(target)) fields.time = timeOfMinute(minuteOfTime(target.time) + 60);
    for (const [key, value] of Object.entries(fields)) {
      if (key === 'name' && typeof value === 'object') {
        body.name = value.wire;
        changes.name = value.norm;
      } else if (key === 'time') {
        body.time = wireTime(value, this.rng);
        changes.time = value;
      } else {
        body[key] = value;
        changes[key] = value;
      }
    }
    return { type: 'put', id, body, changes, valid: true, idValid: true, via, headers, server, force, category };
  }

  remove(id, { via = this.admin(), headers, force, category } = {}) {
    return { type: 'del', id, idValid: true, via, headers, force, category };
  }

  // ---- sending and checking ------------------------------------------------
  async send(op) {
    const path = op.type === 'book' ? '/api/appointments' : `/api/appointments/${op.id}`;
    let res;
    if (op.type === 'book') {
      res = await op.via.post(path, op.body, { headers: op.headers });
    } else if (op.type === 'del') {
      res = await op.via.del(path, { headers: op.headers, server: op.server });
    } else if (op.raw) {
      const headers = { ...(op.contentType ? { 'content-type': op.contentType } : {}), ...op.headers };
      res = await op.via.request('PUT', path, { body: op.rawBody, headers, server: op.server });
    } else {
      res = await op.via.put(path, op.body, { headers: op.headers, server: op.server });
    }
    // Counted from the answers alone, independently of the model.
    if (op.type === 'book' && res.status === 201) this.successes.create += 1;
    if (op.type === 'put' && res.status === 200) this.successes.edit += 1;
    if (op.type === 'del' && res.status === 200) this.successes.delete += 1;
    return res;
  }

  // Sends the requests at the same moment, then checks the outcome against the model.
  async batch(ops) {
    for (const op of ops) op.seq = ++this.opSeq;
    if (ops.length > 1) this.concurrentBatches += 1;
    const results = await Promise.all(ops.map((op) => this.send(op)));
    await this.settle(ops, results);
    return results;
  }

  async one(op) {
    return (await this.batch([op]))[0];
  }

  async snapshot() {
    const [list, logs, wide, standard] = await Promise.all([
      this.observer.get('/api/appointments'),
      this.observer.get('/api/logs'),
      this.customer.get(`/api/public-appointments?from=${this.wideFrom}&to=${this.wideTo}`),
      this.customer.get('/api/public-appointments'),
    ]);
    if (list.status !== 200 || !Array.isArray(list.data)) throw new Error(`the admin list could not be read: ${list.status} ${clip(list.text)}`);
    if (logs.status !== 200 || !Array.isArray(logs.data)) throw new Error(`the booking log could not be read: ${logs.status} ${clip(logs.text)}`);
    return { list: list.data, logsNewestFirst: logs.data, logs: logs.data.slice().reverse(), wide, standard };
  }

  checkListShape(list) {
    const seen = new Set();
    let previous = '';
    let problem = null;
    for (const row of list) {
      const keys = row && typeof row === 'object' ? Object.keys(row).sort().join(',') : typeof row;
      if (keys !== LIST_KEYS) { problem ??= `an admin row has the fields "${keys}"`; continue; }
      if (!HEX24.test(row.id) || seen.has(row.id)) problem ??= `the id ${JSON.stringify(row.id)} is malformed or listed twice`;
      seen.add(row.id);
      const key = `${row.date}T${row.time}`;
      if (key < previous) problem ??= `the admin list is not sorted by start: ${key} comes after ${previous}`;
      previous = key;
      if (!isIso(row.createdAt) || !isIso(row.updatedAt)) { problem ??= `appointment ${row.id} has unusable timestamps ${row.createdAt} / ${row.updatedAt}`; continue; }
      const born = this.createdAt.get(row.id);
      if (born === undefined) this.createdAt.set(row.id, row.createdAt);
      else if (born !== row.createdAt) problem ??= `appointment ${row.id}: createdAt changed from ${born} to ${row.createdAt}`;
      if (row.updatedAt < row.createdAt) problem ??= `appointment ${row.id}: updatedAt ${row.updatedAt} is before createdAt ${row.createdAt}`;
      const touched = this.updatedAt.get(row.id);
      if (touched !== undefined && row.updatedAt < touched) problem ??= `appointment ${row.id}: updatedAt went back from ${touched} to ${row.updatedAt}`;
      this.updatedAt.set(row.id, row.updatedAt);
    }
    if (problem) this.violation('list', problem);
  }

  checkLogShape(newestFirst) {
    const seen = new Set();
    let previous = Infinity;
    let problem = null;
    for (const entry of newestFirst) {
      const keys = entry && typeof entry === 'object' ? Object.keys(entry).sort().join(',') : typeof entry;
      if (keys !== LOG_KEYS) { problem ??= `a log entry has the fields "${keys}"`; continue; }
      if (typeof entry.id !== 'string' || !entry.id || seen.has(entry.id)) problem ??= `the log id ${JSON.stringify(entry.id)} is missing or repeated`;
      seen.add(entry.id);
      if (!['create', 'edit', 'delete'].includes(entry.action)) problem ??= `unknown log action ${JSON.stringify(entry.action)}`;
      const at = Date.parse(entry.timestamp);
      if (Number.isNaN(at)) problem ??= `log entry ${entry.id} has the timestamp ${JSON.stringify(entry.timestamp)}`;
      else if (at > previous) problem ??= `the log is not newest first at ${entry.timestamp}`;
      else previous = at;
    }
    if (problem) this.violation('log', problem);
  }

  checkPublic(snap) {
    for (const [what, res, from, to] of [
      ['with an explicit range', snap.wide, this.wideFrom, this.wideTo],
      ['without a range', snap.standard, this.defaultFrom, this.defaultTo],
    ]) {
      if (res.status !== 200) {
        this.violation('public', `the public feed ${what} answered ${res.status}: ${clip(res.text)}`);
        continue;
      }
      // Whether the feed also shows what an admin moved beyond the last bookable day is not specified.
      const shown = res === snap.standard && Array.isArray(res.data) ? res.data.filter((row) => !(row?.date > to)) : res.data;
      const problem = publicDiff(this.model.appts, shown, from, to);
      if (problem) this.violation('public', `${what}: ${problem}`);
    }
  }

  // Finds a serial order of the batch that explains the answers, the list and the log.
  async settle(ops = [], results = []) {
    const snap = await this.snapshot();
    this.checkListShape(snap.list);
    this.checkLogShape(snap.logsNewestFirst);
    // Every booking that was answered with 201 gets one confirmation, every other one none.
    ops.forEach((op, i) => {
      if (op.type === 'book' && typeof op.body?.email === 'string') {
        this.expectedMail.set(op.body.email, results[i].status === 201 && op.expectEmailSent !== false ? 1 : 0);
      }
    });

    const context = () => (ops.length
      ? ops.map((op, i) => `\n      ${describeOp(op)} -> ${results[i].status} ${clip(results[i].text, 200)}`).join('')
      : ' (no change was requested)');
    const candidates = permutations(ops.length).map((order) => play(this.model.appts, ops, results, order));

    let alive = candidates.filter((c) => ops.every((_, i) => c.statuses[i] === results[i].status));
    if (!alive.length) {
      if (ops.length === 1) {
        this.violation(ops[0].category ?? 'status', `expected ${candidates[0].statuses[0]}, got ${results[0].status}:${context()}`);
      } else {
        const possible = [...new Set(candidates.map((c) => c.statuses.join(' / ')))].slice(0, 6).join('  or  ');
        this.violation('concurrency', `no order of these ${ops.length} simultaneous requests explains the answers (possible: ${possible}):${context()}`);
      }
      await this.resync(snap);
      return this.checkPublic(snap);
    }

    let next = alive.filter((c) => listDiff(c.appts, snap.list) === null);
    if (!next.length) {
      this.violation(ops.length === 1 && ops[0].category ? ops[0].category : 'list', `${listDiff(alive[0].appts, snap.list)}, after:${context()}`);
      await this.resync(snap);
      return this.checkPublic(snap);
    }
    alive = next;

    next = alive.filter((c) => logDiff(this.model.logs.concat(c.logs), snap.logs, this.tolerantLogOrder) === null);
    if (!next.length) {
      this.violation('log', `${logDiff(this.model.logs.concat(alive[0].logs), snap.logs, this.tolerantLogOrder)}, after:${context()}`);
      await this.resync(snap);
      return this.checkPublic(snap);
    }
    alive = next;

    next = alive.filter((c) => ops.every((op, i) => bodyProblem(op, results[i], c.after[i]) === null));
    const chosen = next[0] ?? alive[0];
    if (!next.length) {
      const i = ops.findIndex((op, k) => bodyProblem(op, results[k], chosen.after[k]) !== null);
      this.violation('body', `${bodyProblem(ops[i], results[i], chosen.after[i])} for ${describeOp(ops[i])} -> ${results[i].status}`);
    }

    this.model.appts = chosen.appts;
    this.model.logs.push(...chosen.logs);
    this.reminders.keptAfterRejectedMove += chosen.rejectedMoves;
    ops.forEach((op, i) => {
      if (op.type === 'del' && chosen.statuses[i] === 200) this.model.deleted.push(op.id);
      if (chosen.effects[i]) this.reminders[chosen.effects[i]] += 1;
    });
    return this.checkPublic(snap);
  }

  // After a mismatch: take over what the server has, so the run can go on looking for more.
  async resync(snap) {
    this.resyncs += 1;
    const raw = new Map((await this.db.collection('appointments').find({}).toArray()).map((d) => [String(d._id), d]));
    const appts = new Map();
    for (const row of snap.list) {
      const doc = raw.get(row.id);
      appts.set(row.id, Object.freeze({
        id: row.id, name: row.name, email: row.email, service: row.service, date: row.date, time: row.time,
        reminderSentAt: row.reminderSentAt ?? null,
        reminderError: row.reminderError ?? null,
        raw: { retryAt: iso(doc?.reminderRetryAt), attempts: doc?.reminderAttempts ?? 0, claimedAt: iso(doc?.reminderClaimedAt) },
      }));
    }
    for (const id of this.model.appts.keys()) if (!appts.has(id) && !this.model.deleted.includes(id)) this.model.deleted.push(id);
    this.model.appts = appts;
    this.model.logs = snap.logs.map((entry) => ({ appointmentId: entry.appointmentId, action: entry.action, snap: null }));
  }

  // Writes reminder bookkeeping straight into the database, as if a reminder had been sent (or had failed).
  async mark(appointment, variant = this.rng.pick(['sent', 'sent', 'failed'])) {
    const set = variant === 'sent'
      ? { reminderSentAt: new Date(Date.now() - this.rng.int(1, 5000) * 1000), reminderClaimedAt: null, reminderRetryAt: null, reminderAttempts: 1, reminderError: null }
      : { reminderSentAt: null, reminderClaimedAt: null, reminderRetryAt: new Date(Date.now() + this.rng.int(5, 60) * 60000), reminderAttempts: this.rng.int(1, 3), reminderError: 'Simulated failure: the mail server did not answer' };
    const result = await this.db.collection('appointments').updateOne({ _id: new mongoose.Types.ObjectId(appointment.id) }, { $set: set });
    if (result.matchedCount !== 1) throw new Error(`test bug: appointment ${appointment.id} is not in the database`);
    const marked = Object.freeze({
      ...appointment,
      reminderSentAt: iso(set.reminderSentAt),
      reminderError: set.reminderError,
      raw: { retryAt: iso(set.reminderRetryAt), attempts: set.reminderAttempts, claimedAt: null },
    });
    this.model.appts = new Map(this.model.appts).set(marked.id, marked);
    this.reminders.marks += 1;
    await this.settle(); // the admin list must now show it
    return marked;
  }

  // ---- the run -------------------------------------------------------------
  async run() {
    for (const who of [this.A, this.B, this.observer]) {
      const res = await who.login();
      if (res.status !== 200) throw new Error(`${who.name} could not log in: ${res.status} ${clip(res.text)}`);
    }
    await this.settle(); // an empty schedule, an empty log

    // Seed the schedule: waves of customers booking at the same time, some of them for the same slot.
    for (let wave = 0; wave < 6; wave++) {
      const ops = [];
      for (let i = 0; i < 6; i++) ops.push(this.book(this.rng.pick(SERVICES), this.randomSlot('future'), { junk: this.rng.chance(0.15) }));
      await this.batch(ops);
    }

    this.invalidEditOrder = shuffle(INVALID_EDITS.slice(), this.rng);
    this.invalidBookingOrder = shuffle(INVALID_BOOKINGS.slice(), this.rng);
    const names = Object.keys(DECK);
    const deck = names.flatMap((name) => Array(DECK[name]).fill(name));
    for (let i = 0; i < EXTRA_RANDOM_ACTIONS; i++) deck.push(this.rng.pick(names));
    shuffle(deck, this.rng);

    for (const name of deck) {
      this.step += 1;
      this.action = name;
      await this.restock();
      await ACTIONS[name](this);
      this.actionCounts.set(name, (this.actionCounts.get(name) ?? 0) + 1);
    }

    // Whatever the shuffled deck left short, so that every run covers what it claims to cover.
    for (const [answer, least, bringAbout] of NEEDED) {
      this.action = `making up for "${answer}"`;
      for (let i = 0; i < 2 * least && this.count(answer) < least; i++) {
        await this.restock();
        await bringAbout(this);
        this.topUps += 1;
      }
    }
    // The last thing to happen leaves an appointment that still carries the reminder state it had.
    this.action = 'last actions';
    await this.restock();
    await ACTIONS.reminderKeptByNameEdit(this);
    this.action = 'final checks';
  }

  // Keep enough appointments around for every action to have targets.
  async restock() {
    for (let i = 0; i < 4 && (this.model.appts.size < 18 || !this.samePair()); i++) await ACTIONS.customerBooksFree(this);
  }

  count(answer) {
    return this.histogram.get(answer) ?? 0;
  }

  // What a brand-new admin session, the public and the database see at the end.
  async finish() {
    const fresh = this.agent('fresh admin');
    const login = await fresh.login();
    const [list, logs, session] = await Promise.all([fresh.get('/api/appointments'), fresh.get('/api/logs'), fresh.get('/api/session')]);
    const pub = await this.customer.get(`/api/public-appointments?from=${this.wideFrom}&to=${this.wideTo}`);
    const health = [];
    for (let server = 0; server < this.baseUrls.length; server++) health.push(await this.customer.get('/api/health', { server }));
    this.final = {
      loginStatus: login.status,
      authenticated: session.data?.authenticated,
      list: list.data,
      logsNewestFirst: logs.data,
      pub: pub.data,
      health,
      raw: await this.db.collection('appointments').find({}).toArray(),
      rawLogCount: await this.db.collection('logs').countDocuments(),
      mail: this.mail.messages.slice(),
    };
  }

  summary(seconds) {
    const statuses = [...this.statuses].sort((a, b) => a[0] - b[0]).map(([s, n]) => `${s}×${n}`).join(' ');
    return `[simulation-admin] seed=${this.seed} servers=${this.baseUrls.length} actions=${this.step}+${this.topUps} concurrent-batches=${this.concurrentBatches} `
      + `requests=${this.requests} answers: ${statuses} | changes: ${this.successes.create} booked, ${this.successes.edit} edited, ${this.successes.delete} deleted `
      + `| appointments at the end=${this.model.appts.size} problems=${this.violations.length} time=${seconds.toFixed(1)}s`;
  }
}

// ---------------------------------------------------------------------------
// The actions
// ---------------------------------------------------------------------------
const ACTIONS = {
  // --- the admin looks -------------------------------------------------------
  async openList(s) {
    const admin = s.admin();
    const session = await admin.get('/api/session');
    s.expect(session.status === 200 && session.data?.authenticated === true, 'auth', `/api/session for a logged-in admin: ${session.status} ${clip(session.text)}`);
    const page = await admin.get('/admin.html');
    s.expect(page.status === 200 && /<html/i.test(page.text), 'auth', `/admin.html for a logged-in admin answered ${page.status}`);
    const list = await admin.get('/api/appointments');
    s.expect(list.status === 200 && Array.isArray(list.data) && listDiff(s.model.appts, list.data) === null, 'list', `${admin.name} sees a different list: ${list.status} ${Array.isArray(list.data) ? listDiff(s.model.appts, list.data) : clip(list.text)}`);
    const logs = await admin.get('/api/logs');
    s.expect(logs.status === 200 && Array.isArray(logs.data) && logs.data.length === s.model.logs.length, 'log', `${admin.name} sees ${logs.data?.length} log entries, expected ${s.model.logs.length}`);
    await s.settle();
  },

  // --- edits through the edit window (all five fields are sent) -----------------
  async fullEdit(s) {
    const variant = s.rng.pick(['nameOnly', 'nameAndEmail', 'everything', 'everything', 'serviceOnly', 'unchanged']);
    const x = variant === 'serviceOnly' ? s.pick((a) => !isMarked(a)) : s.pick();
    if (!x) return ACTIONS.customerBooksFree(s);
    const fields = { name: x.name, email: x.email, service: x.service, date: x.date, time: x.time };
    if (variant === 'nameOnly' || variant === 'nameAndEmail' || variant === 'everything') fields.name = s.newName();
    if (variant === 'nameAndEmail' || variant === 'everything') fields.email = s.newEmail('edited');
    if (variant === 'serviceOnly') fields.service = s.otherService(x.service);
    if (variant === 'everything') {
      fields.service = s.rng.pick(SERVICES);
      Object.assign(fields, s.rng.chance(0.7)
        ? s.freeSlot(fields.service, { pool: s.rng.chance(0.8) ? 'future' : 'past', excludeId: x.id })
        : s.randomSlot('future'));
    }
    return s.one(s.edit(x.id, fields));
  },

  // --- single-field edits -----------------------------------------------------
  async editName(s) {
    return s.one(s.edit(s.pick().id, { name: s.newName() }));
  },
  async editEmail(s) {
    return s.one(s.edit(s.pick().id, { email: s.newEmail('edited') }));
  },
  async editService(s) {
    const x = s.pick((a) => !isMarked(a));
    if (!x) return ACTIONS.editName(s);
    return s.one(s.edit(x.id, { service: s.otherService(x.service) }));
  },
  async editDateOnly(s) {
    const x = s.pick();
    return s.one(s.edit(x.id, { date: s.rng.pick(s.days.any.filter((d) => d !== x.date)) }));
  },
  async editTimeOnly(s) {
    return s.one(s.edit(s.pick().id, { time: timeOfMinute(randomMinuteOfDay(s.rng)) }));
  },

  // --- drag and drop: only the date and the time are sent --------------------------
  async moveToFreeSlot(s) {
    const x = s.pick();
    return s.one(s.edit(x.id, s.freeSlot(x.service, { excludeId: x.id })));
  },
  async moveAroundMidnight(s) {
    const x = s.pick();
    const minute = (23 * 60 + 5 * s.rng.int(0, 23)) % 1440; // 23:00 .. 00:55
    return s.one(s.edit(x.id, { date: s.rng.pick(s.days.future), time: timeOfMinute(minute) }));
  },
  async moveIntoThePast(s) {
    const x = s.pick();
    return s.one(s.edit(x.id, s.randomSlot('past')));
  },
  async moveOntoTakenSlot(s) {
    const [x, y] = s.samePair();
    const stranger = s.pick((a) => a.service !== y.service && !isMarked(a));
    if (stranger && s.rng.chance(0.3)) {
      // From another service straight onto a taken slot of this one.
      return s.one(s.edit(stranger.id, { service: y.service, date: y.date, time: y.time }));
    }
    return s.one(s.edit(x.id, { date: y.date, time: y.time }));
  },
  async moveOntoOverlap(s) {
    const [x, y] = s.samePair();
    const shift = s.rng.int(1, 59) * (s.rng.chance(0.5) ? 1 : -1);
    return s.one(s.edit(x.id, slotAt(startOf(y) + shift)));
  },
  async moveExactlyOneHourAway(s) {
    const [x, y] = s.samePair();
    return s.one(s.edit(x.id, slotAt(startOf(y) + (s.rng.chance(0.5) ? 60 : -60))));
  },
  async moveOntoOwnTime(s) {
    const x = s.pick();
    return s.one(s.edit(x.id, { date: x.date, time: x.time }));
  },
  async moveWithinOwnHour(s) {
    const x = s.pick();
    const shift = s.rng.int(1, 59) * (s.rng.chance(0.5) ? 1 : -1);
    return s.one(s.edit(x.id, slotAt(startOf(x) + shift)));
  },
  async moveOntoOtherServiceSlot(s) {
    const x = s.pick();
    const y = s.pick((a) => a.service !== x.service);
    if (!y) return ACTIONS.moveToFreeSlot(s);
    return s.one(s.edit(x.id, { date: y.date, time: y.time }));
  },

  // --- edits that must be refused --------------------------------------------------
  async invalidEdits(s) {
    for (let i = 0; i < INVALID_EDITS_PER_ACTION; i++) {
      const [label, build] = s.invalidEditOrder[s.invalidEditCursor++ % s.invalidEditOrder.length];
      const x = s.pick();
      await s.one({ type: 'put', id: x.id, via: s.admin(), valid: false, idValid: true, changes: {}, label, ...build(s, x) });
    }
  },
  async massAssignment(s) {
    const x = s.pick();
    const other = s.pick((a) => a.id !== x.id);
    const op = s.edit(x.id, { name: s.newName() });
    Object.assign(op.body, {
      id: other.id, _id: other.id, reminderSentAt: '2020-01-01T00:00:00.000Z', reminderError: MARKER, reminderAttempts: 99,
      reminderRetryAt: '2099-01-01T00:00:00.000Z', reminderClaimedAt: '2099-01-01T00:00:00.000Z',
      createdAt: '2000-01-01T00:00:00.000Z', updatedAt: '2000-01-01T00:00:00.000Z', __v: 42, $set: { email: 'evil@example.test' }, note: MARKER,
    });
    return s.one(op);
  },
  async invalidId(s) {
    const real = s.pick().id;
    const bad = s.rng.pick(['abc', '123', 'z'.repeat(24), `${real}0`, real.slice(1), `${real.slice(0, 23)}g`, 'undefined', 'null', '%20', `${real}%00`, '-1', '0'.repeat(12)]);
    await s.one({ ...s.edit(bad, { name: s.newName() }), idValid: false });
    await s.one({ ...s.remove(bad), idValid: false });
  },
  async unknownId(s) {
    const id = [...Array(24)].map(() => '0123456789abcdef'[s.rng.int(0, 15)]).join('');
    const x = s.pick();
    await s.one(s.edit(id, s.rng.chance(0.5) ? { name: s.newName() } : s.freeSlot(x.service)));
    await s.one(s.remove(id));
  },
  async editDeleted(s) {
    if (!s.model.deleted.length) await ACTIONS.deleteOne(s);
    const id = s.rng.pick(s.model.deleted);
    const service = s.rng.pick(SERVICES);
    const fields = s.rng.pick([
      () => ({ name: s.newName() }),
      () => s.freeSlot(service),
      () => ({ name: s.newName(), email: s.newEmail('ghost'), service, ...s.freeSlot(service) }),
      () => ({ email: s.newEmail('ghost') }),
    ])();
    return s.one(s.edit(id, fields));
  },
  async deleteDeleted(s) {
    if (!s.model.deleted.length) await ACTIONS.deleteOne(s);
    return s.one(s.remove(s.rng.pick(s.model.deleted)));
  },

  // --- deletes ---------------------------------------------------------------------
  async deleteOne(s) {
    return s.one(s.remove(s.pick().id));
  },
  async deleteThenRebook(s) {
    const x = s.pickUpcoming() ?? s.pick();
    await s.one(s.remove(x.id));
    // The slot is free again (a customer cannot take it if the admin had moved it into the past).
    await s.one(s.book(x.service, { date: x.date, time: x.time }));
  },

  // --- customers ---------------------------------------------------------------------
  async customerBooksFree(s) {
    const service = s.rng.pick(SERVICES);
    const slot = s.rng.chance(0.75) ? s.freeSlot(service) : s.randomSlot('future');
    return s.one(s.book(service, slot, { junk: s.rng.chance(0.2) }));
  },
  async customerBooksTaken(s) {
    const y = s.pickUpcoming();
    if (!y) return ACTIONS.customerBooksFree(s);
    return s.one(s.book(y.service, { date: y.date, time: y.time }));
  },
  async customerBooksOverlap(s) {
    const y = s.pickUpcoming();
    if (!y) return ACTIONS.customerBooksFree(s);
    const shift = s.rng.pick([1, 15, 30, 45, 59, s.rng.int(1, 59)]) * (s.rng.chance(0.5) ? 1 : -1);
    return s.one(s.book(y.service, slotAt(startOf(y) + shift)));
  },
  async customerBooksOneHourAway(s) {
    const y = s.pickUpcoming();
    if (!y) return ACTIONS.customerBooksFree(s);
    return s.one(s.book(y.service, slotAt(startOf(y) + (s.rng.chance(0.5) ? 60 : -60))));
  },
  async customerInvalid(s) {
    for (let i = 0; i < INVALID_BOOKINGS_PER_ACTION; i++) {
      const [label, build, badFields] = s.invalidBookingOrder[s.invalidBookingCursor++ % s.invalidBookingOrder.length];
      const good = { name: 'Valid Visitor', email: s.newEmail('refused'), service: 'SEO', ...s.freeSlot('SEO') };
      await s.one({ type: 'book', via: s.customer, body: build(s, good), valid: false, badFields, label });
    }
  },
  // The last bookable date can be booked to its last minute, the day after it not at all.
  async customerBooksLastDay(s) {
    const service = SERVICES[s.lastDayTurns++ % SERVICES.length];
    const slot = { date: lastBookableDate(), time: '23:59' };
    const taken = findClash(s.model.appts, { service, ...slot }, null);
    if (taken) await s.one(s.remove(taken.id));
    s.must(await s.one(s.book(service, slot)), 201, 'booking 23:59 on the last bookable day');
    const after = { date: firstDateTooFar(), time: s.rng.pick(['00:00', '09:30', '23:59']) };
    s.must(await s.one(s.book(service, after)), 400, 'booking the day after the last bookable day');
  },
  // The nights the clocks change. In spring the clock jumps from 02:00 to 03:00, so 01:30 and 03:00 are
  // only 30 real minutes apart; in autumn 01:30 and 02:29 are 59 minutes apart on the clock, but 119 really.
  async clockChangeNight(s) {
    if (!CLOCK_NIGHTS.length) return ACTIONS.customerBooksFree(s);
    const { date, forward } = CLOCK_NIGHTS[s.clockTurns++ % CLOCK_NIGHTS.length];
    const service = s.rng.pick(SERVICES);
    const at = (time) => ({ date, time });
    const clearNight = async () => {
      const night = s.appts().filter((a) => a.service === service && Math.abs(dayNumber(a.date) - dayNumber(date)) <= 1);
      for (const a of night) await s.one(s.remove(a.id));
    };
    await clearNight();
    if (!s.pick((a) => a.service === service)) await s.one(s.book(service, s.freeSlot(service)));
    const other = s.pick((a) => a.service === service);
    const [close, free] = forward ? [`03:${pad2(s.rng.int(0, 29))}`, '03:30'] : [`02:${pad2(s.rng.int(1, 29))}`, '02:30'];
    const what = forward ? 'in real time only' : 'on the clock only';

    s.must(await s.one(s.book(service, at('01:30'))), 201, `a booking on the night the clocks go ${forward ? 'forward' : 'back'}`);
    if (forward) s.must(await s.one(s.book(service, at(`02:${pad2(s.rng.int(0, 59))}`))), 400, 'booking a time the clock skips');
    s.must(await s.one(s.book(service, at(close))), 409, `a booking less than an hour away ${what}`);
    s.must(await s.one(s.edit(other.id, at(close))), 409, `a move to less than an hour away ${what}`);
    s.must(await s.one(s.edit(other.id, at(free))), 200, `a move to exactly an hour away ${forward ? 'in real time' : 'on the clock'}`);

    // The same, at the same moment: a move and a booking that are too close together only by one of the two measures.
    await clearNight();
    if (!s.pick((a) => a.service === service)) await s.one(s.book(service, s.freeSlot(service)));
    const mover = s.pick((a) => a.service === service);
    const [moved, booked] = await s.batch([s.edit(mover.id, at('01:30')), s.book(service, at(close))]);
    s.expect((moved.status === 200) !== (booked.status === 201), 'concurrency', `a move to 01:30 and a booking at ${close} on ${date} at the same moment: ${moved.status} and ${booked.status}, exactly one may succeed`);
  },
  async customerBooksWhileMailIsDown(s) {
    const service = s.rng.pick(SERVICES);
    s.mail.setDown(true);
    try {
      await s.one(s.book(service, s.freeSlot(service), { expectEmailSent: false }));
    } finally {
      s.mail.setDown(false);
    }
  },

  // --- reminder state ------------------------------------------------------------------
  async reminderKeptByNameEdit(s) {
    const x = await s.mark(s.pick());
    // Once as a single-field edit, once the way the edit window sends it (every field, only the name differs).
    const fields = s.rng.chance(0.5) ? { name: s.newName() } : { name: s.newName(), email: x.email, service: x.service, date: x.date, time: x.time };
    return s.one(s.edit(x.id, fields));
  },
  async reminderKeptByOwnTimeMove(s) {
    const x = await s.mark(s.pick());
    return s.one(s.edit(x.id, { date: x.date, time: x.time }));
  },
  async reminderKeptByRejectedMove(s) {
    const [first, y] = s.samePair();
    const x = await s.mark(first);
    return s.one(s.edit(x.id, s.rng.chance(0.5) ? { date: y.date, time: y.time } : slotAt(startOf(y) + s.rng.pick([-30, 30]))));
  },
  async reminderResetByMove(s) {
    const x = await s.mark(s.pick());
    const slot = s.freeSlot(x.service, { pool: s.rng.chance(0.7) ? 'future' : 'past', excludeId: x.id, awayFrom: [x] });
    return s.one(s.edit(x.id, s.rng.chance(0.5) ? slot : { name: x.name, email: x.email, service: x.service, ...slot }));
  },
  async reminderResetByEmailChange(s) {
    const x = await s.mark(s.pick());
    return s.one(s.edit(x.id, { email: s.newEmail('corrected') }));
  },

  // --- sessions ------------------------------------------------------------------------
  async logoutAndBackIn(s) {
    const who = s.rng.pick([s.A, s.B]);
    const other = who === s.A ? s.B : s.A;
    const oldCookie = who.cookie();
    const x = s.pick();
    const path = `/api/appointments/${x.id}`;
    const slot = s.freeSlot(x.service, { excludeId: x.id });

    const out = await who.post('/api/logout', {});
    s.expect(out.status === 200 && out.data?.success === true, 'auth', `logout answered ${out.status} ${clip(out.text)}`);
    s.expect(who.cookie() === null, 'auth', 'logout did not clear the session cookie');

    const replay = s.agent('replayed cookie');
    const old = { cookie: `admin_session=${oldCookie}` };
    const probes = [
      ['reading the list', () => who.get('/api/appointments')],
      ['reading the log', () => who.get('/api/logs')],
      ['renaming', () => who.put(path, { name: `${MARKER} logged out` })],
      ['moving', () => who.put(path, slot)],
      ['deleting', () => who.del(path)],
      ['renaming with an x-logged-in header', () => who.put(path, { name: `${MARKER} logged out` }, { headers: { 'x-logged-in': 'true' } })],
    ];
    s.baseUrls.forEach((_, server) => {
      probes.push([`reading the list with the old cookie (server ${server + 1})`, () => replay.get('/api/appointments', { headers: old, server })]);
      probes.push([`renaming with the old cookie (server ${server + 1})`, () => replay.put(path, { name: `${MARKER} old cookie` }, { headers: old, server })]);
      probes.push([`deleting with the old cookie (server ${server + 1})`, () => replay.del(path, { headers: old, server })]);
    });
    for (const [what, go] of probes) {
      const res = await go();
      s.expect(res.status === 401 && typeof res.data?.error === 'string', 'auth', `${what} after logging out answered ${res.status} ${clip(res.text, 160)} instead of 401`);
    }
    const state = await who.get('/api/session');
    s.expect(state.status === 200 && state.data?.authenticated === false, 'auth', `/api/session after logout: ${state.status} ${clip(state.text)}`);
    const page = await who.get('/admin.html');
    s.expect(page.status === 302 && /\/login\.html$/.test(page.headers.get('location') || ''), 'auth', `/admin.html after logout answered ${page.status} -> ${page.headers.get('location')}`);
    const still = await other.get('/api/session');
    s.expect(still.data?.authenticated === true, 'auth', `logging ${who.name} out also ended the session of ${other.name}`);
    await s.settle(); // nothing changed while logged out

    const server = s.rng.int(0, s.baseUrls.length - 1);
    if (s.rng.chance(0.5)) {
      const wrong = s.rng.pick(['wrong-password', '', `${TEST_ADMIN_PASSWORD} `, TEST_ADMIN_PASSWORD.toUpperCase(), 12345, null, ['x'], { $ne: '' }, true, undefined]);
      const bad = await who.request('POST', '/api/login', { json: wrong === undefined ? {} : { password: wrong }, server });
      s.expect(bad.status === 401, 'auth', `logging in with ${JSON.stringify(wrong)} answered ${bad.status} ${clip(bad.text)}`);
      s.expect(who.cookie() === null, 'auth', `a failed login with ${JSON.stringify(wrong)} still set a session cookie`);
      const denied = await who.get('/api/appointments');
      s.expect(denied.status === 401, 'auth', `the list after a failed login answered ${denied.status}`);
    }
    const https = s.rng.chance(0.4);
    const back = await who.login({ server, headers: https ? { 'x-forwarded-proto': 'https' } : {} });
    const cookie = (back.headers.getSetCookie?.() ?? []).find((line) => line.startsWith('admin_session=')) ?? '';
    s.expect(back.status === 200, 'auth', `logging back in answered ${back.status} ${clip(back.text)}`);
    s.expect(/^admin_session=[^;]{16,};/.test(cookie) && /;\s*HttpOnly/i.test(cookie) && /;\s*SameSite=Strict/i.test(cookie), 'auth', `the session cookie is not HttpOnly + SameSite=Strict: ${cookie.replace(/=[^;]+/, '=…')}`);
    s.expect(/;\s*Secure/i.test(cookie) === https, 'auth', `the session cookie ${https ? 'lacks Secure over HTTPS' : 'is marked Secure over plain HTTP'}`);
    s.expect(who.cookie() !== oldCookie, 'auth', 'logging in again reused the old session token');
    const again = await who.get('/api/session');
    s.expect(again.data?.authenticated === true, 'auth', `/api/session after logging back in: ${clip(again.text)}`);
    const loginPage = await who.get('/login.html');
    s.expect(loginPage.status === 302 && /\/admin\.html$/.test(loginPage.headers.get('location') || ''), 'auth', `/login.html with a session answered ${loginPage.status}`);
    const stale = await replay.get('/api/appointments', { headers: old });
    s.expect(stale.status === 401, 'auth', `the logged-out cookie works again after a new login: ${stale.status}`);
    await s.settle();
  },

  async strangerTriesAdminApi(s) {
    const x = s.pick();
    const path = `/api/appointments/${x.id}`;
    const slot = s.freeSlot(x.service, { excludeId: x.id });
    const forged = [...Array(64)].map(() => '0123456789abcdef'[s.rng.int(0, 15)]).join('');
    const disguises = shuffle([
      ['nothing at all', {}],
      ['an x-logged-in header', { 'x-logged-in': 'true' }],
      ['a made-up session cookie', { cookie: `admin_session=${forged}` }],
      ['the cookie value "true"', { cookie: 'admin_session=true; logged_in=true; admin=1' }],
      ['an empty session cookie', { cookie: 'admin_session=' }],
      ['a bearer token', { authorization: `Bearer ${forged}` }],
      ['proxy and role headers', { 'x-forwarded-for': '127.0.0.1', 'x-admin': 'true', 'x-user-role': 'admin' }],
    ], s.rng).slice(0, 3);
    for (const [how, headers] of disguises) {
      const stranger = s.agent(`stranger with ${how}`);
      const attempts = [
        ['read the list', () => stranger.get('/api/appointments', { headers })],
        ['read the log', () => stranger.get('/api/logs', { headers })],
        ['rename', () => stranger.put(path, { name: `${MARKER} stranger` }, { headers })],
        ['move', () => stranger.put(path, slot, { headers })],
        ['delete', () => stranger.del(path, { headers })],
      ];
      for (const [what, go] of attempts) {
        const res = await go();
        s.expect(res.status === 401 && typeof res.data?.error === 'string', 'auth', `a visitor with ${how} tried to ${what}: ${res.status} ${clip(res.text, 160)} instead of 401`);
      }
      const session = await stranger.get('/api/session', { headers });
      s.expect(session.status === 200 && session.data?.authenticated === false, 'auth', `/api/session for a visitor with ${how}: ${clip(session.text)}`);
      const page = await stranger.get('/admin.html', { headers });
      s.expect(page.status === 302 && /\/login\.html$/.test(page.headers.get('location') || ''), 'auth', `/admin.html for a visitor with ${how} answered ${page.status}`);
    }
    await s.settle();
  },

  async crossSiteRequests(s) {
    const x = s.pick();
    const admin = s.admin();
    const evil = s.rng.pick(['https://evil.example', 'http://evil.example:3000', 'null', 'http://127.0.0.1:1', 'https://localhost', 'not a url']);
    // Browsers name the kind of request in Sec-Fetch-Site; that decides, whatever Origin says. In turn:
    const disguise = [
      { origin: evil },
      { origin: evil, 'sec-fetch-site': 'cross-site' },
      { origin: s.baseUrls[0], 'sec-fetch-site': 'same-site' },
      { 'sec-fetch-site': 'cross-site' },
    ][s.crossSiteTurns++ % 4];
    const refused = { headers: disguise, force: 403, category: 'csrf', via: admin, server: 0 };
    await s.one(s.edit(x.id, { name: s.newName() }, refused));
    await s.one(s.edit(x.id, s.freeSlot(x.service, { excludeId: x.id }), refused));
    await s.one(s.remove(x.id, refused));
    const service = s.rng.pick(SERVICES);
    await s.one(s.book(service, s.freeSlot(service), { headers: disguise, force: 403, category: 'csrf' }));
    const out = await admin.post('/api/logout', {}, { headers: disguise });
    s.expect(out.status === 403, 'csrf', `a cross-site logout with ${JSON.stringify(disguise)} answered ${out.status}`);
    const session = await admin.get('/api/session');
    if (!s.expect(session.data?.authenticated === true, 'csrf', `a cross-site logout with ${JSON.stringify(disguise)} ended the admin session`)) await admin.login();
    // Reading is not a change: the public feed may be fetched from anywhere.
    const feed = await s.customer.get('/api/public-appointments', { headers: disguise });
    s.expect(feed.status === 200, 'csrf', `reading the public feed with ${JSON.stringify(disguise)} answered ${feed.status}`);

    // The site's own pages, and the public address behind a reverse proxy, are let through.
    const server = s.rng.int(0, s.baseUrls.length - 1);
    await s.one(s.edit(x.id, { name: s.newName() }, { via: admin, server, headers: { origin: s.baseUrls[server] }, category: 'csrf' }));
    await s.one(s.edit(x.id, { name: s.newName() }, { via: admin, headers: { origin: 'https://booking.example', 'x-forwarded-host': 'booking.example' }, category: 'csrf' }));
    // And what the browser itself calls same-origin (or typed by the user), even when a proxy rewrote the host.
    await s.one(s.edit(x.id, { name: s.newName() }, { via: admin, headers: { origin: 'https://booking.example', 'sec-fetch-site': 'same-origin' }, category: 'csrf' }));
    await s.one(s.edit(x.id, { name: s.newName() }, { via: admin, headers: { 'sec-fetch-site': 'none' }, category: 'csrf' }));
  },

  // --- customers and admins at the same moment -------------------------------------------
  async raceMoveVsBookingSameSlot(s) {
    const x = s.pick();
    const slot = s.freeSlot(x.service, { excludeId: x.id });
    const ops = [s.edit(x.id, slot), s.book(x.service, slot)];
    if (s.rng.chance(0.35)) ops.push(s.book(x.service, slot));
    if (s.rng.chance(0.35)) ops.push(s.book(x.service, slotAt(startOf(slot) + s.rng.pick([-59, -30, 30, 59, 60]))));
    if (s.rng.chance(0.25)) ops.push(s.book(s.otherService(x.service), slot)); // another service may share the time
    return s.batch(shuffle(ops, s.rng));
  },
  async raceBookingIntoVacatedSlot(s) {
    const x = s.pickUpcoming();
    if (!x) return ACTIONS.raceMoveVsBookingSameSlot(s);
    const target = s.freeSlot(x.service, { excludeId: x.id, awayFrom: [x] });
    const ops = [s.edit(x.id, target), s.book(x.service, { date: x.date, time: x.time })];
    if (s.rng.chance(0.3)) ops.push(s.book(x.service, slotAt(startOf(x) + s.rng.pick([-30, 30]))));
    return s.batch(shuffle(ops, s.rng));
  },
  async raceDeleteVsBooking(s) {
    const x = s.pickUpcoming();
    if (!x) return ACTIONS.raceMoveVsBookingSameSlot(s);
    const ops = [s.remove(x.id, { via: s.A }), s.book(x.service, { date: x.date, time: x.time })];
    if (s.rng.chance(0.4)) ops.push(s.edit(x.id, { name: s.newName() }, { via: s.B }));
    return s.batch(shuffle(ops, s.rng));
  },

  // --- two admin sessions at the same moment ------------------------------------------------
  async twoAdminsDifferentFields(s) {
    const x = s.pick();
    const makers = [
      () => ({ name: s.newName() }),
      () => ({ email: s.newEmail('two') }),
      () => s.freeSlot(x.service, { excludeId: x.id }),
      () => ({ time: timeOfMinute(randomMinuteOfDay(s.rng)) }),
      () => ({ date: s.rng.pick(s.days.any) }),
    ];
    if (!isMarked(x)) makers.push(() => ({ service: s.otherService(x.service) }));
    const [first, second] = shuffle(makers, s.rng);
    return s.batch([s.edit(x.id, first(), { via: s.A }), s.edit(x.id, second(), { via: s.B })]);
  },
  async twoAdminsSameField(s) {
    const x = s.pick();
    const make = s.rng.chance(0.6) ? () => ({ name: s.newName() }) : () => ({ email: s.newEmail('two') });
    return s.batch([s.edit(x.id, make(), { via: s.A }), s.edit(x.id, make(), { via: s.B })]);
  },
  async twoAdminsMoveSameAppointment(s) {
    const x = s.pick();
    const options = { excludeId: x.id, pool: s.rng.chance(0.8) ? 'future' : 'past' };
    return s.batch([s.edit(x.id, s.freeSlot(x.service, options), { via: s.A }), s.edit(x.id, s.freeSlot(x.service, options), { via: s.B })]);
  },
  async twoAdminsMoveOntoSameSlot(s) {
    const [x, y] = s.samePair();
    const slot = s.freeSlot(x.service);
    const near = s.rng.chance(0.5) ? slot : slotAt(startOf(slot) + s.rng.pick([-59, -30, -1, 1, 30, 59]));
    return s.batch([s.edit(x.id, slot, { via: s.A }), s.edit(y.id, near, { via: s.B })]);
  },
  async twoAdminsSwap(s) {
    const [x, y] = s.samePair();
    return s.batch([s.edit(x.id, { date: y.date, time: y.time }, { via: s.A }), s.edit(y.id, { date: x.date, time: x.time }, { via: s.B })]);
  },
  async twoAdminsDeleteVsEdit(s) {
    const x = s.pick();
    const fields = s.rng.pick([() => ({ name: s.newName() }), () => s.freeSlot(x.service, { excludeId: x.id }), () => ({ email: s.newEmail('two') })])();
    return s.batch(shuffle([s.remove(x.id, { via: s.A }), s.edit(x.id, fields, { via: s.B })], s.rng));
  },
  async twoAdminsDoubleDelete(s) {
    const x = s.pick();
    return s.batch([s.remove(x.id, { via: s.A }), s.remove(x.id, { via: s.B })]);
  },

  // --- everybody at once -------------------------------------------------------------------
  async stampede(s) {
    const x = s.pick();
    const slot = s.freeSlot(x.service, { excludeId: x.id, awayFrom: [x] });
    const ops = [s.edit(x.id, slot)];
    for (let i = 0; i < 4; i++) ops.push(s.book(x.service, slot));
    return s.batch(shuffle(ops, s.rng));
  },
  async randomMix(s) {
    const service = s.rng.pick(SERVICES);
    const day = s.rng.pick(s.days.future);
    const base = 8 * 60 + 15 * s.rng.int(0, 32);
    const hotSlot = () => ({ date: day, time: timeOfMinute(base + 15 * s.rng.int(0, 8)) }); // a two-hour window
    const sameService = shuffle(s.appts().filter((a) => a.service === service), s.rng).slice(0, 2);
    const hot = [...sameService, s.pick()];
    const ops = [];
    const count = s.rng.int(3, 5);
    for (let i = 0; i < count; i++) {
      const via = i % 2 ? s.A : s.B;
      const x = s.rng.pick(hot);
      const kind = s.rng.pick(['book', 'book', 'move', 'move', 'rename', 'retime', 'delete', 'service', 'email']);
      if (kind === 'book') ops.push(s.book(service, hotSlot()));
      else if (kind === 'move') ops.push(s.edit(x.id, hotSlot(), { via }));
      else if (kind === 'rename') ops.push(s.edit(x.id, { name: s.newName() }, { via }));
      else if (kind === 'retime') ops.push(s.edit(x.id, { time: hotSlot().time }, { via }));
      else if (kind === 'delete') ops.push(s.remove(x.id, { via }));
      else if (kind === 'service' && !isMarked(x)) ops.push(s.edit(x.id, { service: s.otherService(x.service) }, { via }));
      else ops.push(s.edit(x.id, { email: s.newEmail('mix') }, { via }));
    }
    return s.batch(ops);
  },
};

// ---------------------------------------------------------------------------
// Running the simulations (side by side: each has its own server, database and mail sink)
// ---------------------------------------------------------------------------
let launched = null;
function launchAll() {
  launched ??= (async () => {
    const mongo = await startMongo();
    let places = PARALLEL;
    const waiting = [];
    const inTurn = async (work) => {
      if (places > 0) places -= 1; else await new Promise((resolve) => waiting.push(resolve));
      try {
        return await work();
      } finally {
        if (waiting.length) waiting.shift()(); else places += 1;
      }
    };
    return { mongo, runs: RUNS.map((run, index) => inTurn(() => runOne(mongo, run, index))) };
  })();
  return launched;
}

async function runOne(mongo, run, index) {
  const started = Date.now();
  const apps = [];
  const out = { sim: null, fatal: null, apps, seconds: 0, stop: async () => {} };
  let mail = null;
  let db = null;
  let timer = null;
  out.stop = async () => {
    for (const app of apps) await app.stop();
    if (db) await db.close().catch(() => {});
    if (mail) await mail.stop();
  };
  try {
    mail = await startMailSink();
    const mongoUri = mongo.uri(`simulation_admin_${index}`);
    for (let i = 0; i < run.servers; i++) apps.push(await startApp({ mongoUri, smtpPort: mail.port }));
    db = await mongoose.createConnection(mongoUri).asPromise();
    const sim = new Simulation({ ...run, apps, mail, db });
    out.sim = sim;
    const work = sim.run().then(() => sim.finish());
    work.catch(() => {});
    await Promise.race([
      work,
      new Promise((_, reject) => {
        timer = setTimeout(() => reject(new Error(`still running after ${TIME_LIMIT_MS / 1000}s (step ${sim.step}, ${sim.action})`)), TIME_LIMIT_MS);
      }),
    ]);
  } catch (err) {
    out.fatal = err;
  } finally {
    clearTimeout(timer);
  }
  out.seconds = (Date.now() - started) / 1000;
  if (out.sim) console.log(out.sim.summary(out.seconds));
  return out;
}

after(async () => {
  if (!launched) return;
  const { mongo, runs } = await launched;
  for (const run of await Promise.all(runs)) await run.stop();
  await mongo.stop();
});

for (const [index, run] of RUNS.entries()) {
  describe(`admin simulation, ${run.title}`, () => {
    let result;
    let sim;
    before(async () => {
      result = await (await launchAll()).runs[index];
      sim = result.sim;
    });

    const finished = () => {
      assert.ok(sim, `the simulation could not start: ${result.fatal?.stack}`);
      assert.ok(sim.final, `the simulation with seed ${run.seed} did not finish: ${result.fatal?.stack ?? result.fatal}`);
      return sim.final;
    };
    const clean = (category) => {
      assert.ok(sim, `the simulation could not start: ${result.fatal?.stack}`);
      assert.equal(sim.problems(category).length, 0, sim.report(category));
    };

    test('the whole deck of actions was played', () => {
      assert.equal(result.fatal, null, `seed ${run.seed}: ${result.fatal?.stack ?? result.fatal}`);
      const planned = Object.values(DECK).reduce((a, b) => a + b, 0) + EXTRA_RANDOM_ACTIONS;
      assert.equal(sim.step, planned);
      assert.ok(planned >= 300, 'several hundred actions');
      for (const name of Object.keys(DECK)) {
        assert.ok((sim.actionCounts.get(name) ?? 0) >= DECK[name], `${name} was played ${sim.actionCounts.get(name) ?? 0} times, planned ${DECK[name]}`);
      }
    });

    test('every kind of outcome actually happened', () => {
      finished();
      for (const [answer, least] of NEEDED) {
        assert.ok(sim.count(answer) >= least, `"${answer}" happened ${sim.count(answer)} times, expected at least ${least} (seed ${run.seed})`);
      }
      const outcome = (what, least) => assert.ok((sim.outcomes.get(what) ?? 0) >= least, `"${what}" happened ${sim.outcomes.get(what) ?? 0} times, expected at least ${least} (seed ${run.seed})`);
      outcome('booking 23:59 on the last bookable day', 3);
      outcome('booking the day after the last bookable day', 3);
      for (const { forward } of CLOCK_NIGHTS) {
        outcome(`a booking on the night the clocks go ${forward ? 'forward' : 'back'}`, 1);
        outcome(`a booking less than an hour away ${forward ? 'in real time only' : 'on the clock only'}`, 1);
        outcome(`a move to less than an hour away ${forward ? 'in real time only' : 'on the clock only'}`, 1);
        outcome(`a move to exactly an hour away ${forward ? 'in real time' : 'on the clock'}`, 1);
        if (forward) outcome('booking a time the clock skips', 1);
      }
      assert.ok(sim.concurrentBatches >= 70, `only ${sim.concurrentBatches} batches of simultaneous requests`);
      assert.equal(sim.invalidEditCursor >= INVALID_EDITS.length, true, 'every invalid edit in the table was tried');
      assert.equal(sim.invalidBookingCursor >= INVALID_BOOKINGS.length, true, 'every invalid booking in the table was tried');
    });

    test('every answer had the status the specification predicts', () => clean('status'));

    test('every answer body had the documented shape, and errors were JSON { error } without internals', () => clean('body'));

    test('the admin list equalled the model after every action (ids, fields, order)', () => clean('list'));

    test('the public feed equalled the model after every action and showed only service, date and time', () => clean('public'));

    test('requests without a valid session got 401 and changed nothing; sessions behaved', () => clean('auth'));

    test('cross-site requests got 403 and changed nothing; same-site ones went through', () => clean('csrf'));

    test('simultaneous requests always ended in a state that some serial order explains', () => clean('concurrency'));

    test('the booking log matched the model after every action', () => clean('log'));

    test('no answer anywhere was a 5xx', () => {
      clean('5xx');
      for (const [status, times] of sim.statuses) assert.ok(status < 500, `${times} answers had status ${status}`);
    });

    test('final state: a brand-new admin session sees exactly the model, sorted by start', () => {
      const final = finished();
      assert.equal(final.loginStatus, 200);
      assert.equal(final.authenticated, true);
      assert.ok(Array.isArray(final.list));
      assert.equal(listDiff(sim.model.appts, final.list), null);
      assert.equal(final.list.length, sim.model.appts.size);
      const starts = final.list.map((row) => `${row.date}T${row.time}`);
      assert.deepEqual(starts, starts.slice().sort(), 'sorted by start');
      for (const row of final.list) {
        assert.equal(Object.keys(row).sort().join(','), LIST_KEYS);
        assert.match(row.time, /^([01]\d|2[0-3]):[0-5]\d$/);
        assert.match(row.date, /^\d{4}-\d{2}-\d{2}$/);
        assert.ok(SERVICES.includes(row.service));
      }
      assert.equal(new Set(final.list.map((row) => row.id)).size, final.list.length, 'no id twice');
      assert.equal(final.raw.length, sim.model.appts.size, 'the database holds exactly the listed appointments');
    });

    test('final state: no two appointments for the same service start less than 60 minutes apart', () => {
      const final = finished();
      assert.deepEqual(overlapsIn(final.list), [], `seed ${run.seed}`);
      assert.deepEqual(overlapsIn(final.raw.map((d) => ({ service: d.service, date: d.date, time: d.time }))), [], 'in the database');
      assert.ok(final.list.length >= 15, 'the schedule is not empty at the end');
    });

    test('final state: the public feed shows every appointment as service, date and time only', () => {
      const final = finished();
      assert.equal(publicDiff(sim.model.appts, final.pub, sim.wideFrom, sim.wideTo), null);
      const text = JSON.stringify(final.pub);
      for (const a of sim.model.appts.values()) {
        assert.ok(!text.includes(a.email), 'no email address in the public feed');
        assert.ok(!text.includes(a.id), 'no id in the public feed');
      }
    });

    test('final log: exactly one entry per successful booking, edit and delete, in order, none for refused requests', () => {
      const final = finished();
      const log = final.logsNewestFirst.slice().reverse();
      const total = sim.successes.create + sim.successes.edit + sim.successes.delete;
      // Counted from the 201/200 answers alone:
      assert.equal(log.length, total, `the log has ${log.length} entries, ${total} requests succeeded`);
      assert.equal(final.rawLogCount, total, 'log documents in the database');
      for (const action of ['create', 'edit', 'delete']) {
        assert.equal(log.filter((e) => e.action === action).length, sim.successes[action], `"${action}" entries`);
      }
      // Entry by entry against the order in which the model saw the changes succeed:
      assert.equal(logDiff(sim.model.logs, log, sim.tolerantLogOrder), null);
      assert.equal(sim.model.logs.length, total);
      // And the story of each appointment makes sense on its own: booked once, deleted at most once and last.
      const story = new Map();
      for (const entry of log) story.set(entry.appointmentId, [...(story.get(entry.appointmentId) ?? []), entry.action]);
      for (const [id, actions] of story) {
        if (!sim.tolerantLogOrder) assert.equal(actions[0], 'create', `${id} starts with ${actions[0]}`);
        assert.equal(actions.filter((a) => a === 'create').length, 1, `${id} was booked once`);
        const deletes = actions.filter((a) => a === 'delete').length;
        assert.equal(deletes, sim.model.appts.has(id) ? 0 : 1, `${id} delete entries`);
        if (deletes && !sim.tolerantLogOrder) assert.equal(actions.at(-1), 'delete', `${id} ends with its delete`);
      }
      assert.equal(story.size, sim.successes.create, 'every booked appointment appears in the log');
      assert.equal(new Set(log.map((e) => e.id)).size, log.length, 'log ids are unique');
      for (const entry of log) assert.ok(!entry.details.includes(MARKER), `a refused change reached the log: ${entry.details}`);
    });

    test('reminder state was reset by moves and email changes and kept by every other edit', () => {
      const final = finished();
      assert.ok(sim.reminders.marks >= 15, `${sim.reminders.marks} appointments were given reminder state in the database`);
      assert.ok(sim.reminders.reset >= 6, `${sim.reminders.reset} marked appointments were moved or got a new email`);
      assert.ok(sim.reminders.kept >= 6, `${sim.reminders.kept} marked appointments were edited without moving`);
      assert.ok(sim.reminders.keptAfterRejectedMove >= 3, `${sim.reminders.keptAfterRejectedMove} marked appointments had a move refused`);
      // What the admin API showed was compared after every action (the "list" and "body" checks).
      // Here the stored bookkeeping is compared as well, so a moved appointment really gets a fresh reminder.
      const raw = new Map(final.raw.map((d) => [String(d._id), d]));
      let stillMarked = 0;
      for (const a of sim.model.appts.values()) {
        const doc = raw.get(a.id);
        assert.ok(doc, `${a.id} is in the database`);
        const stored = {
          reminderSentAt: iso(doc.reminderSentAt), reminderError: doc.reminderError ?? null,
          retryAt: iso(doc.reminderRetryAt), attempts: doc.reminderAttempts ?? 0, claimedAt: iso(doc.reminderClaimedAt),
        };
        const expected = { reminderSentAt: a.reminderSentAt, reminderError: a.reminderError, retryAt: a.raw.retryAt, attempts: a.raw.attempts, claimedAt: a.raw.claimedAt };
        assert.deepEqual(stored, expected, `reminder bookkeeping of ${a.id} (${a.name})`);
        if (isMarked(a)) stillMarked += 1;
        for (const field of ['name', 'email', 'service', 'date', 'time']) assert.equal(doc[field], a[field], `stored ${field} of ${a.id}`);
        assert.ok(!JSON.stringify(doc).includes(MARKER), `injected data was stored in ${a.id}`);
      }
      assert.ok(stillMarked >= 1, 'some appointments still carry the reminder state that was kept');
      assert.equal(sim.problems('list').length + sim.problems('body').length, 0, sim.report('list'));
    });

    test('customers got exactly one confirmation per successful booking and none for a refused one', () => {
      const final = finished();
      const received = new Map();
      for (const message of final.mail) {
        if (!/Confirmed/.test(message.subject)) continue;
        for (const to of message.to) received.set(to, (received.get(to) ?? 0) + 1);
      }
      let confirmed = 0;
      for (const [address, expected] of sim.expectedMail) {
        assert.equal(received.get(address) ?? 0, expected, `confirmation emails to ${address}`);
        confirmed += expected;
      }
      assert.ok(confirmed >= 50, `${confirmed} confirmations were checked`);
      for (const address of received.keys()) assert.ok(sim.expectedMail.has(address), `an unexpected confirmation went to ${address}`);
    });

    test('the server is still healthy afterwards', async () => {
      const final = finished();
      for (const res of final.health) {
        assert.equal(res.status, 200);
        assert.deepEqual(res.data, { status: 'ok' });
      }
      for (const app of result.apps) {
        assert.equal(app.exited(), null, 'the server process is still running');
        assert.doesNotMatch(app.logs.join(''), /Unexpected error|Unhandled|Reminder check failed/i);
      }
      // One more booking and one more admin round trip on every server, answered promptly.
      for (let server = 0; server < sim.baseUrls.length; server++) {
        const started = Date.now();
        const visitor = client(sim.baseUrls[server]);
        const slot = sim.freeSlot('Development');
        const booked = await visitor.post('/api/appointments', { name: 'Last Visitor', email: `last.${server}@example.test`, service: 'Development', ...slot });
        assert.equal(booked.status, 201, booked.text);
        const admin = client(sim.baseUrls[server]);
        assert.equal((await admin.login()).status, 200);
        const list = await admin.get('/api/appointments');
        assert.equal(list.status, 200);
        assert.equal(list.data.length, sim.model.appts.size + 1);
        assert.equal((await admin.del(`/api/appointments/${booked.data.appointmentId}`)).status, 200);
        assert.equal((await admin.get('/api/appointments')).data.length, sim.model.appts.size);
        assert.equal((await admin.post('/api/logout', {})).status, 200);
        assert.equal((await admin.get('/api/appointments')).status, 401);
        assert.ok(Date.now() - started < 10000, 'answered promptly');
      }
    });
  });
}
