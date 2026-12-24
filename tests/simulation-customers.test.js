// A large, seeded, model-based simulation of customer behaviour against the real server.
//
// The test keeps its own small model of what the schedule SHOULD contain, built only from
// the written rules (validation, future-only, bookable up to and including the day 365 days
// from today, "same service less than 60 minutes apart, on the clock or in real time, is a
// clash"). Several hundred simulated visitors then use the public API the way real people
// do: they look at the calendar, book free times, try taken times, mistype things,
// double-click, pile onto popular slots in bursts of 10-30 simultaneous requests, book the
// same time for different services, book back-to-back hours and late-night times around
// midnight, book on the nights the clocks change and on the very last bookable day, spell
// times and names in odd but valid ways, and a few of them give addresses that cannot
// receive email. One more simulation runs with a low BOOKINGS_PER_HOUR and many addresses.
//
// What the simulations claim to cover does not depend on luck: every kind of action is
// scheduled in every phase, actions with variants go through them in turn, and a scenario
// that needs an empty stretch of calendar gets a day of its own when the usual days are full.
//
// After every phase, and at the end, the invariants are checked: every response is what the
// model predicted, no two stored appointments of one service overlap, the database equals
// the model exactly, the public calendar equals the model without personal data, every
// successful booking to a deliverable address produced exactly one confirmation email (and
// nothing else produced any), the booking log has one "create" entry per appointment, no
// response was a 5xx and the server is still alive.
//
// Everything random comes from a seeded generator. The seed is printed, and a failure
// message says how to replay it:
//
//   SIM_SEEDS=101 node --test tests/simulation-customers.test.js
//   SIM_SEEDS=1,2,3,4 SIM_ACTIONS_PER_PHASE=80 node --test tests/simulation-customers.test.js
//   SIM_BURST_SEED=5,6 node --test tests/simulation-customers.test.js      (crowds, two servers, booking limit)
//
// The simulations run side by side, each with its own server, database and mailbox;
// SIM_PARALLEL limits how many run at the same time.
import { describe, test, before, after } from 'node:test';
import assert from 'node:assert/strict';
import { isDeepStrictEqual } from 'node:util';
import mongoose from 'mongoose';
import {
  startMongo, startMailSink, startApp, client, prng, sleep,
  TEST_SENDER, TEST_TIMEZONE,
} from './helpers/harness.js';

// ---------------------------------------------------------------------------
// The rules, as the specification states them
// ---------------------------------------------------------------------------
const SERVICES = ['Web Design', 'Development', 'SEO'];
const SERVICE_LABELS = { 'Web Design': 'Web Design', Development: 'Development', SEO: 'SEO & Analytics' };
const FIELDS = ['name', 'email', 'service', 'date', 'time'];
const SLOT = 60; // minutes; two appointments of one service closer than this clash
const MINUTE_MS = 60000;
const HOUR_MS = 60 * MINUTE_MS;
const DAY_MS = 24 * HOUR_MS;
const DAYS_AHEAD = 365; // the last bookable date is this many days after today's date

function parseSeeds(text) {
  if (!text) return null;
  const seeds = text.split(',').map((s) => Number(s.trim())).filter((n) => Number.isInteger(n) && n >= 0);
  return seeds.length ? seeds : null;
}
const SEEDS = parseSeeds(process.env.SIM_SEEDS) ?? [101, 20261223, 777013];
const ACTIONS_PER_PHASE = Number(process.env.SIM_ACTIONS_PER_PHASE) || 50;
const BURST_SEEDS = parseSeeds(process.env.SIM_BURST_SEED) ?? [424242];
const PARALLEL = Number(process.env.SIM_PARALLEL) || 8;
const BOOKING_LIMIT = 6; // BOOKINGS_PER_HOUR in the simulation of the booking limit
const MAX_BURSTS_PER_PHASE = 4;
const FILE = 'tests/simulation-customers.test.js';

// ---------------------------------------------------------------------------
// Wall-clock helpers (written here on purpose: the model must not borrow the app's code)
// ---------------------------------------------------------------------------
const pad2 = (n) => String(n).padStart(2, '0');
const zoneFormat = new Intl.DateTimeFormat('en-CA', {
  timeZone: TEST_TIMEZONE, hourCycle: 'h23',
  year: 'numeric', month: '2-digit', day: '2-digit', hour: '2-digit', minute: '2-digit', second: '2-digit',
});

function zoneParts(ms) {
  const out = {};
  for (const p of zoneFormat.formatToParts(new Date(ms))) if (p.type !== 'literal') out[p.type] = Number(p.value);
  return out;
}

// Minutes the business clock is ahead of UTC at the given instant (negative in Toronto).
function offsetMinutesAt(ms) {
  const p = zoneParts(ms);
  const shown = Date.UTC(p.year, p.month - 1, p.day, p.hour, p.minute, p.second);
  return Math.round((shown - Math.floor(ms / 1000) * 1000) / MINUTE_MS);
}

// The date and time the business clock shows at the given instant.
function wallOf(ms) {
  const p = zoneParts(ms);
  return { date: `${p.year}-${pad2(p.month)}-${pad2(p.day)}`, time: `${pad2(p.hour)}:${pad2(p.minute)}` };
}

// Minutes on the wall clock since a fixed day. Only differences mean anything.
function wallMinutes(date, time) {
  const [y, mo, d] = date.split('-').map(Number);
  const [h, mi] = time.split(':').map(Number);
  return Date.UTC(y, mo - 1, d, h, mi) / MINUTE_MS;
}

function fromWallMinutes(min) {
  const iso = new Date(min * MINUTE_MS).toISOString();
  return { date: iso.slice(0, 10), time: iso.slice(11, 16) };
}

const addDays = (date, n) => fromWallMinutes(wallMinutes(date, '00:00') + n * 1440).date;
const minutesToTime = (m) => `${pad2(Math.floor(m / 60))}:${pad2(m % 60)}`;

// The instant at which the business clock shows the given date and time.
function wallToUtcMs(date, time) {
  const wall = wallMinutes(date, time) * MINUTE_MS;
  let utc = wall - offsetMinutesAt(wall) * MINUTE_MS;
  utc = wall - offsetMinutesAt(utc) * MINUTE_MS;
  return utc;
}

// True when the clocks do not change anywhere near this date, so that "60 minutes on the
// wall clock" and "60 real minutes" are the same thing. (The nights on which they differ
// have a scenario of their own.)
function awayFromClockChange(date) {
  return offsetMinutesAt(wallToUtcMs(addDays(date, -2), '12:00')) === offsetMinutesAt(wallToUtcMs(addDays(date, 2), '12:00'));
}

// False for a time that no clock at the business ever shows, because it is skipped when
// daylight saving time starts.
function clockShows(date, time) {
  const shown = wallOf(wallToUtcMs(date, time));
  return shown.date === date && shown.time === time;
}

const today = () => wallOf(Date.now()).date; // on the business clock
const inDays = (n) => addDays(today(), n);
const minutesLeftToday = () => 1440 - (wallMinutes('2000-01-01', wallOf(Date.now()).time) - wallMinutes('2000-01-01', '00:00'));
// The first date that is too far ahead. The window moves on at midnight, so in the last
// minutes before it one day more is taken, to stay outside whenever the server looks.
const firstDateTooFar = () => inDays(DAYS_AHEAD + (minutesLeftToday() <= 5 ? 2 : 1));

// The next bookable night on which the clocks go forward (or back). In Toronto that is always
// at 2 AM. Null on the handful of days on which that night is 366 or more days away.
function nextClockChange(forward) {
  const first = today();
  for (let n = 2; n <= DAYS_AHEAD; n++) {
    const date = addDays(first, n);
    const change = offsetMinutesAt(wallToUtcMs(date, '12:00')) - offsetMinutesAt(wallToUtcMs(addDays(date, -1), '12:00'));
    if (forward ? change > 0 : change < 0) return date;
  }
  return null;
}
const FORWARD_NIGHT = nextClockChange(true); // 02:00-02:59 do not exist on this date
const BACK_NIGHT = nextClockChange(false); // 01:00-01:59 happen twice on this date
const CLOCK_NIGHTS = [FORWARD_NIGHT, BACK_NIGHT].filter(Boolean);
const nearClockNight = (date) => CLOCK_NIGHTS.some((night) => Math.abs(wallMinutes(date, '00:00') - wallMinutes(night, '00:00')) <= 1440);

const isLeap = (y) => (y % 4 === 0 && y % 100 !== 0) || y % 400 === 0;
const MONTHS = ['January', 'February', 'March', 'April', 'May', 'June', 'July', 'August', 'September', 'October', 'November', 'December'];

// ---------------------------------------------------------------------------
// The model: validation
// ---------------------------------------------------------------------------
// Control characters (C0, DEL, C1), the zero-width space and the characters that change the
// direction of text. Zero-width joiners are not in the list: some scripts and emoji need them.
const NOT_IN_A_NAME = /[\u0000-\u001f\u007f-\u009f\u200b\u200e\u200f\u202a-\u202e\u2066-\u2069]/;
const SOMETHING_VISIBLE = /[\p{L}\p{N}\p{P}\p{S}]/u;
const INVISIBLE = /[\p{C}\p{Z}]/u;

function modelName(v) {
  if (typeof v !== 'string') return null;
  const name = v.trim().replace(/\s+/g, ' ');
  if (name.length < 1 || name.length > 100 || NOT_IN_A_NAME.test(name) || !SOMETHING_VISIBLE.test(name)) return null;
  return name;
}

function modelEmail(v) {
  if (typeof v !== 'string' || v.length > 254 || INVISIBLE.test(v)) return null;
  return /^[^\s@]+@[^\s@.,]+(\.[^\s@.,]+)+$/.test(v) ? v : null;
}

const modelService = (v) => (typeof v === 'string' && SERVICES.includes(v) ? v : null);

function modelDate(v) {
  if (typeof v !== 'string') return null;
  const m = /^(\d{4})-(\d{2})-(\d{2})$/.exec(v);
  if (!m) return null;
  const [y, mo, d] = [Number(m[1]), Number(m[2]), Number(m[3])];
  const real = new Date(Date.UTC(y, mo - 1, d));
  return real.getUTCFullYear() === y && real.getUTCMonth() === mo - 1 && real.getUTCDate() === d ? v : null;
}

// "9:05", "09:05" and "09:05:00" all mean "09:05".
function modelTime(v) {
  if (typeof v !== 'string') return null;
  const m = /^(\d{1,2}):(\d{2})(?::(\d{2}))?$/.exec(v);
  if (!m) return null;
  if (Number(m[1]) > 23 || Number(m[2]) > 59 || Number(m[3] ?? 0) > 59) return null;
  return `${pad2(Number(m[1]))}:${m[2]}`;
}

// What the rules say about one booking request sent at `nowMs`.
function predict(body, nowMs) {
  const input = body && typeof body === 'object' && !Array.isArray(body) ? body : {};
  const value = {
    name: modelName(input.name),
    email: modelEmail(input.email),
    service: modelService(input.service),
    date: modelDate(input.date),
    time: modelTime(input.time),
  };
  const bad = new Set(FIELDS.filter((f) => value[f] === null));
  let temporal = null;
  let startMs = null;
  if (value.date && value.time) {
    startMs = wallToUtcMs(value.date, value.time);
    const ahead = startMs - nowMs;
    // The simulation never goes near "exactly now", and never asks for the first date after the
    // window in the last moments of a day: the answer would depend on the millisecond the
    // server looked at its clock.
    if (Math.abs(ahead) < 10 * MINUTE_MS) throw new Error(`test bug: a generated time is too close to "now" (${value.date} ${value.time})`);
    const lastDate = addDays(wallOf(nowMs).date, DAYS_AHEAD);
    if (value.date > lastDate && value.date <= addDays(wallOf(nowMs + MINUTE_MS).date, DAYS_AHEAD)) {
      throw new Error(`test bug: ${value.date} becomes bookable within a minute`);
    }
    if (ahead <= 0) temporal = 'past';
    else if (value.date > lastDate) temporal = 'too far ahead';
    else if (!clockShows(value.date, value.time)) temporal = 'skipped by the clock';
  }
  return { valid: bad.size === 0 && !temporal, bad, temporal, value, startMs };
}

// Which fields a refusal has to blame for each of these (one of them at least), and which it may.
const TEMPORAL_FIELDS = {
  past: { oneOf: ['date', 'time'], allowed: ['date', 'time'] },
  'too far ahead': { oneOf: ['date'], allowed: ['date'] },
  'skipped by the clock': { oneOf: ['time'], allowed: ['time'] },
};

function describePrediction(pred) {
  const parts = [...pred.bad].map((f) => `bad ${f}`);
  if (pred.temporal) parts.push(pred.temporal);
  return parts.join(', ') || 'valid';
}

// ---------------------------------------------------------------------------
// The model: the schedule
// ---------------------------------------------------------------------------
const slotOf = (service, date, time) => ({ service, min: wallMinutes(date, time), startMs: wallToUtcMs(date, time) });
const clockGap = (a, b) => Math.abs(a.min - b.min);
const realGap = (a, b) => Math.abs(a.startMs - b.startMs) / MINUTE_MS;
// Less than 60 minutes apart, on the clock or in real time.
const slotsClash = (a, b) => a.service === b.service && (clockGap(a, b) < SLOT || realGap(a, b) < SLOT);

class ScheduleModel {
  constructor() {
    this.byId = new Map();
    this.byService = new Map(SERVICES.map((s) => [s, []]));
  }

  get size() { return this.byId.size; }

  list() { return [...this.byId.values()]; }

  // The stored appointment that makes this start unavailable, or null.
  clash(slot) {
    return this.byService.get(slot.service).find((e) => slotsClash(e, slot)) ?? null;
  }

  add(entry) {
    this.byId.set(entry.id, entry);
    this.byService.get(entry.service).push(entry);
  }
}

// Judges the outcome of requests that were sent at the same moment. `cands` are the
// requests that were valid and free when the batch started: [{ slot:{service,min}, status }].
// Whatever order the server handled them in, the winners must not clash with each other and
// every refused request must clash with a winner. When all requests of a group want
// overlapping times, that means exactly one of them wins.
function judgeCandidates(cands) {
  const problems = [];
  const winners = cands.filter((c) => c.status === 201);
  for (const c of cands) {
    if (c.status !== 201 && c.status !== 409) problems.push({ kind: 'unexpected status', status: c.status, cand: c });
  }
  for (let i = 0; i < winners.length; i++) {
    for (let j = i + 1; j < winners.length; j++) {
      if (slotsClash(winners[i].slot, winners[j].slot)) problems.push({ kind: 'double booking', a: winners[i], b: winners[j] });
    }
  }
  for (const c of cands) {
    if (c.status === 409 && !winners.some((w) => slotsClash(w.slot, c.slot))) problems.push({ kind: 'refused although free', cand: c });
  }
  // Groups of requests connected by clashes.
  const groups = [];
  const seen = new Set();
  for (const start of cands) {
    if (seen.has(start)) continue;
    const group = [];
    const todo = [start];
    seen.add(start);
    while (todo.length) {
      const c = todo.pop();
      group.push(c);
      for (const other of cands) {
        if (!seen.has(other) && slotsClash(c.slot, other.slot)) { seen.add(other); todo.push(other); }
      }
    }
    groups.push(group);
  }
  let exactWinners = 0;
  let exact = true;
  for (const group of groups) {
    const everyPairClashes = group.every((a, i) => group.every((b, j) => i >= j || slotsClash(a.slot, b.slot)));
    const won = group.filter((c) => c.status === 201).length;
    if (everyPairClashes) {
      exactWinners += 1;
      if (won !== 1) problems.push({ kind: 'wrong number of winners', expected: 1, actual: won, requests: group.length, slot: group[0].slot });
    } else {
      exact = false;
    }
  }
  return { problems, winners, groups, exactWinners: exact ? exactWinners : null };
}

// ---------------------------------------------------------------------------
// Mistakes people make. Each one breaks exactly one thing in an otherwise valid booking.
// field "when" means the date and time are well-formed but not bookable (past / too far),
// field "clock" that the clock never shows the time on that date.
// ---------------------------------------------------------------------------
const THIS_YEAR = Number(today().slice(0, 4));
const NON_LEAP_YEAR = [THIS_YEAR + 1, THIS_YEAR + 2].find((y) => !isLeap(y));
const TOO_LONG_EMAIL = `${'a'.repeat(64)}@${'b'.repeat(63)}.${'c'.repeat(63)}.${'d'.repeat(63)}.test`; // 261 characters
const LONGEST_EMAIL = `${'a'.repeat(64)}@${'b'.repeat(63)}.${'c'.repeat(63)}.${'d'.repeat(56)}.test`; // 254 characters
const mistake = (id, field, apply) => ({ id, field, apply });
const splitDate = (b) => b.date.split('-');

const MISTAKES = [
  // name
  mistake('name left out', 'name', (b) => { delete b.name; }),
  mistake('name empty', 'name', (b) => { b.name = ''; }),
  mistake('name only spaces', 'name', (b) => { b.name = '      '; }),
  mistake('name 101 characters', 'name', (b) => { b.name = 'N'.repeat(101); }),
  mistake('name 101 characters once tidied', 'name', (b) => { b.name = `   ${'Ab  '.repeat(33)}Ab   `; }),
  mistake('name 5000 characters', 'name', (b) => { b.name = 'Lorem ipsum '.repeat(417).trim(); }),
  mistake('name is a number', 'name', (b) => { b.name = 12345; }),
  mistake('name is null', 'name', (b) => { b.name = null; }),
  mistake('name is true', 'name', (b) => { b.name = true; }),
  mistake('name is a list', 'name', (b) => { b.name = ['Jane', 'Doe']; }),
  mistake('name is an object', 'name', (b) => { b.name = { first: 'Jane', last: 'Doe' }; }),
  mistake('name contains a NUL character', 'name', (b) => { b.name = 'Jane\u0000Doe'; }),
  mistake('name contains a bell character', 'name', (b) => { b.name = 'Jane\u0007 Doe'; }),
  mistake('name contains an escape sequence', 'name', (b) => { b.name = 'Jane \u001b[31mDoe'; }),
  mistake('name contains a DEL character', 'name', (b) => { b.name = 'Jane Doe\u007f'; }),
  mistake('name starts with a control character', 'name', (b) => { b.name = '\u0001Jane Doe'; }),
  mistake('name contains a C1 control character', 'name', (b) => { b.name = 'Jane\u0085Doe'; }),
  mistake('name contains the 8-bit escape character', 'name', (b) => { b.name = 'Jane \u009b31mDoe'; }),
  mistake('name contains a zero-width space', 'name', (b) => { b.name = 'Jane\u200bDoe'; }),
  mistake('name contains a right-to-left override', 'name', (b) => { b.name = 'Jane \u202eeoD'; }),
  mistake('name contains a direction isolate', 'name', (b) => { b.name = 'Jane \u2066Doe\u2069'; }),
  mistake('name contains a left-to-right mark', 'name', (b) => { b.name = 'Jane\u200e Doe'; }),
  mistake('name with nothing visible in it', 'name', (b) => { b.name = '\u200d\u200d\u200d'; }),
  // email
  mistake('email left out', 'email', (b) => { delete b.email; }),
  mistake('email empty', 'email', (b) => { b.email = ''; }),
  mistake('email only spaces', 'email', (b) => { b.email = '   '; }),
  mistake('email without @', 'email', (b) => { b.email = 'plainaddress'; }),
  mistake('email with a dot instead of @', 'email', (b) => { b.email = 'jane.example.test'; }),
  mistake('email without a domain', 'email', (b) => { b.email = 'jane@'; }),
  mistake('email without a name part', 'email', (b) => { b.email = '@example.test'; }),
  mistake('email with a space in the name', 'email', (b) => { b.email = 'jane doe@example.test'; }),
  mistake('email with a space in the domain', 'email', (b) => { b.email = 'jane@exam ple.test'; }),
  mistake('email with two @', 'email', (b) => { b.email = 'jane@@example.test'; }),
  mistake('two email addresses', 'email', (b) => { b.email = 'jane@example.test,other@example.test'; }),
  mistake('email with a display name', 'email', (b) => { b.email = 'Jane Doe <jane@example.test>'; }),
  mistake('email with a line break and a header', 'email', (b) => { b.email = 'jane@example.test\nBcc: other@example.test'; }),
  mistake('email with a zero-width space', 'email', (b) => { b.email = 'jane\u200b@example.test'; }),
  mistake('email with a zero-width joiner', 'email', (b) => { b.email = 'ja\u200dne@example.test'; }),
  mistake('email with a soft hyphen', 'email', (b) => { b.email = 'ja\u00adne@example.test'; }),
  mistake('email with a right-to-left override', 'email', (b) => { b.email = 'jane\u202e@example.test'; }),
  mistake('email with a non-breaking space', 'email', (b) => { b.email = 'jane\u00a0doe@example.test'; }),
  mistake('email with a NUL character', 'email', (b) => { b.email = 'jane\u0000@example.test'; }),
  mistake('email with a C1 control character', 'email', (b) => { b.email = 'jane\u0090@example.test'; }),
  mistake('email of 261 characters', 'email', (b) => { b.email = TOO_LONG_EMAIL; }),
  mistake('email is a number', 'email', (b) => { b.email = 42; }),
  mistake('email is null', 'email', (b) => { b.email = null; }),
  mistake('email is a list', 'email', (b) => { b.email = ['jane@example.test']; }),
  mistake('email is an object', 'email', (b) => { b.email = { address: 'jane@example.test' }; }),
  // service
  mistake('service left out', 'service', (b) => { delete b.service; }),
  mistake('service empty', 'service', (b) => { b.service = ''; }),
  mistake('service that is not offered', 'service', (b) => { b.service = 'Plumbing'; }),
  mistake('service in lower case', 'service', (b) => { b.service = 'web design'; }),
  mistake('service in capitals', 'service', (b) => { b.service = 'DEVELOPMENT'; }),
  mistake('service label instead of value', 'service', (b) => { b.service = 'SEO & Analytics'; }),
  mistake('two services at once', 'service', (b) => { b.service = 'Web Design,SEO'; }),
  mistake('half a service name', 'service', (b) => { b.service = 'Design'; }),
  mistake('service is a number', 'service', (b) => { b.service = 2; }),
  mistake('service is null', 'service', (b) => { b.service = null; }),
  mistake('service is a list', 'service', (b) => { b.service = ['SEO']; }),
  mistake('service is an object', 'service', (b) => { b.service = { value: 'SEO' }; }),
  // date
  mistake('date left out', 'date', (b) => { delete b.date; }),
  mistake('date empty', 'date', (b) => { b.date = ''; }),
  mistake('date as day/month/year', 'date', (b) => { const [y, mo, d] = splitDate(b); b.date = `${d}/${mo}/${y}`; }),
  mistake('date as month-day-year', 'date', (b) => { const [y, mo, d] = splitDate(b); b.date = `${mo}-${d}-${y}`; }),
  mistake('date with slashes', 'date', (b) => { const [y, mo, d] = splitDate(b); b.date = `${y}/${mo}/${d}`; }),
  mistake('date without separators', 'date', (b) => { b.date = splitDate(b).join(''); }),
  mistake('date with a two-digit year', 'date', (b) => { b.date = b.date.slice(2); }),
  mistake('date without a day', 'date', (b) => { b.date = b.date.slice(0, 7); }),
  mistake('date with a time attached', 'date', (b) => { b.date = `${b.date}T10:00:00Z`; }),
  mistake('date in words', 'date', (b) => { b.date = 'next tuesday'; }),
  mistake('30 February', 'date', (b) => { b.date = `${THIS_YEAR + 1}-02-30`; }),
  mistake('29 February in a normal year', 'date', (b) => { b.date = `${NON_LEAP_YEAR}-02-29`; }),
  mistake('31 April', 'date', (b) => { b.date = `${THIS_YEAR + 1}-04-31`; }),
  mistake('month 13', 'date', (b) => { b.date = `${THIS_YEAR + 1}-13-01`; }),
  mistake('month 00', 'date', (b) => { b.date = `${THIS_YEAR + 1}-00-10`; }),
  mistake('day 00', 'date', (b) => { b.date = `${THIS_YEAR + 1}-06-00`; }),
  mistake('date is a number', 'date', (b) => { b.date = Number(splitDate(b).join('')); }),
  mistake('date is null', 'date', (b) => { b.date = null; }),
  mistake('date is a list', 'date', (b) => { b.date = [b.date]; }),
  // time
  mistake('time left out', 'time', (b) => { delete b.time; }),
  mistake('time empty', 'time', (b) => { b.time = ''; }),
  mistake('24:00', 'time', (b) => { b.time = '24:00'; }),
  mistake('25:30', 'time', (b) => { b.time = '25:30'; }),
  mistake('12:60', 'time', (b) => { b.time = '12:60'; }),
  mistake('7:5', 'time', (b) => { b.time = '7:5'; }),
  mistake('time in words', 'time', (b) => { b.time = 'noon'; }),
  mistake('9am', 'time', (b) => { b.time = '9am'; }),
  mistake('10:00 PM', 'time', (b) => { b.time = '10:00 PM'; }),
  mistake('1030', 'time', (b) => { b.time = '1030'; }),
  mistake('10.30', 'time', (b) => { b.time = '10.30'; }),
  mistake('hour only', 'time', (b) => { b.time = '10:'; }),
  mistake('minutes only', 'time', (b) => { b.time = ':30'; }),
  mistake('negative hour', 'time', (b) => { b.time = '-1:00'; }),
  mistake('letter o for zero', 'time', (b) => { b.time = '10:3o'; }),
  mistake('time is a number', 'time', (b) => { b.time = 1030; }),
  mistake('time is null', 'time', (b) => { b.time = null; }),
  mistake('time is a list', 'time', (b) => { b.time = ['10:00']; }),
  // well-formed, but not bookable
  mistake('two days ago', 'when', (b) => { b.date = inDays(-2); }),
  mistake('last week', 'when', (b) => { b.date = inDays(-7); }),
  mistake('a year ago', 'when', (b) => { b.date = inDays(-365); }),
  mistake('in the year 2020', 'when', (b) => { b.date = '2020-06-15'; }),
  mistake('in the year 1999', 'when', (b) => { b.date = '1999-12-31'; }),
  mistake('the day after the last bookable day', 'when', (b) => { b.date = firstDateTooFar(); }),
  mistake('the day after the last bookable day, at midnight', 'when', (b) => { b.date = firstDateTooFar(); b.time = '00:00'; }),
  mistake('368 days ahead', 'when', (b) => { b.date = inDays(368); }),
  mistake('500 days ahead', 'when', (b) => { b.date = inDays(500); }),
  mistake('ten years ahead', 'when', (b) => { b.date = inDays(3650); }),
  mistake('in the year 2099', 'when', (b) => { b.date = '2099-12-31'; }),
  // a time the clock jumps over when daylight saving time starts
  ...(FORWARD_NIGHT ? ['02:00', '2:30', '02:59:00'].map((time) => mistake(`${time} on the night the clocks go forward`, 'clock',
    (b) => { b.date = FORWARD_NIGHT; b.time = time; })) : []),
];
// The fields of the form that a mistake is about.
const mistakeFields = (m) => (m.field === 'when' || m.field === 'clock' ? ['date', 'time'] : [m.field]);

// ---------------------------------------------------------------------------
// People
// ---------------------------------------------------------------------------
const FIRST_NAMES = ['Ava', 'Liam', 'Sofia', 'Noah', 'Mia', 'Zoë', 'José', 'Björn', 'Chloé', 'Aarav', 'Yuki', 'Fatima',
  'Oluwaseun', 'Siobhán', 'Łukasz', 'Dmitri', 'Leilani', 'Mateo', 'Priya', 'Ngozi'];
const LAST_NAMES = ['Thompson', 'Chen', 'Martinez', 'Williams', 'Patel', "O'Brien", 'Müller', 'García', 'Smith-Jones',
  'van der Berg', 'Åkesson', 'Nakamura', "D'Angelo", 'Ibrahim', 'Kowalski', 'St. James', 'Lê', 'Okafor', 'MacDonald', 'de la Cruz'];
// Unusual, but every one of them is a valid name under the rules.
const ODD_NAMES = [
  '<b>Bob</b>', 'Tom & Jerry', '"Quoted" Name', "<script>alert('x')</script>", 'A', '李小龙', 'Мария Иванова',
  'محمد علي', 'Dr. Jane Q. Public, PhD', 'Ab'.repeat(50), 'Anne-Marie O’Neil', '100% Legit <jane@evil.test>',
  '=HYPERLINK("http://x.test")', '😀 Emoji Person', "Robert'); DROP TABLE appointments;--", '{"$gt":""}',
  'José Ángel Ñandú', '%00 %0d%0a Percent', '</h2><img src=x onerror=alert(1)>', '&lt;already escaped&gt; &amp; more',
  '👩\u200d💻 Dev Person', 'علی\u200cرضا کریمی', // zero-width joiners belong to these
];

const isDeliverable = (email) => !/@bounce\.test$/i.test(email);

function shuffle(rng, items) {
  const a = [...items];
  for (let i = a.length - 1; i > 0; i--) {
    const j = rng.int(0, i);
    [a[i], a[j]] = [a[j], a[i]];
  }
  return a;
}

function countBy(items, keyOf) {
  const out = {};
  for (const item of items) {
    const k = keyOf(item);
    out[k] = (out[k] || 0) + 1;
  }
  return out;
}

function short(value, max = 220) {
  let text;
  try { text = typeof value === 'string' ? value : JSON.stringify(value); } catch { text = String(value); }
  if (text === undefined) text = String(value);
  return text.length > max ? `${text.slice(0, max)}… (${text.length} characters)` : text;
}

// ---------------------------------------------------------------------------
// Reading the confirmation emails
// ---------------------------------------------------------------------------
function decodeEntities(html) {
  const named = { amp: '&', lt: '<', gt: '>', quot: '"', apos: "'", nbsp: '\u00a0' };
  return html.replace(/&(#x[0-9a-f]+|#\d+|[a-z]+);/gi, (whole, entity) => {
    if (entity[0] === '#') {
      const code = entity[1].toLowerCase() === 'x' ? parseInt(entity.slice(2), 16) : parseInt(entity.slice(1), 10);
      return Number.isFinite(code) ? String.fromCodePoint(code) : whole;
    }
    return named[entity.toLowerCase()] ?? whole;
  });
}

const escapeRegExp = (s) => s.replace(/[.*+?^${}()|[\]\\]/g, '\\$&');

// Does the text state this date and time in some human-readable form?
function mentionsWhen(text, date, time) {
  const [y, mo, d] = date.split('-').map(Number);
  const [h, mi] = time.split(':').map(Number);
  const twelve = `0?${((h + 11) % 12) + 1}:${pad2(mi)}\\s*${h < 12 ? 'a' : 'p'}\\.?m`;
  const twentyFour = `${pad2(h)}:${pad2(mi)}(?![0-9])`;
  const timeOk = new RegExp(`(?<![0-9:])(?:${twelve}|${twentyFour})`, 'i').test(text);
  const dateOk = text.includes(date)
    || (text.includes(String(y)) && new RegExp(`\\b${MONTHS[mo - 1].slice(0, 3)}`, 'i').test(text) && new RegExp(`(?<![0-9:])0?${d}(?![0-9:])`).test(text));
  return timeOk && dateOk;
}

// ---------------------------------------------------------------------------
// The servers under test: every simulation gets a world of its own (server, database and
// mailbox), so they can run side by side and a failure in one cannot confuse another.
// ---------------------------------------------------------------------------
let mongo;
const worlds = [];
const totals = { requests: 0, serverErrors: 0, assertions: 0, visitors: 0, bookings: 0, emails: 0, simulations: 0 };

async function newWorld(name, env = {}) {
  const world = {
    name,
    mongoUri: mongo.uri(`sim_customers_${worlds.length}`),
    mail: null,
    db: null,
    app: null, // the server visitors reach (a restart replaces it)
    everyApp: [], // every server process that ever ran in this world
    async startServer() {
      const app = await startApp({ mongoUri: world.mongoUri, smtpPort: world.mail.port, env });
      world.everyApp.push(app);
      return app;
    },
    async restartApp() {
      await world.app.stop();
      world.app = await world.startServer();
    },
    collection: (collectionName) => world.db.collection(collectionName),
    async stop() {
      for (const app of world.everyApp) await app.stop();
      if (world.db) await world.db.close();
      if (world.mail) await world.mail.stop();
    },
  };
  worlds.push(world);
  world.mail = await startMailSink();
  world.app = await world.startServer();
  world.db = await mongoose.createConnection(world.mongoUri).asPromise();
  return world;
}

before(async () => { mongo = await startMongo(); });

after(async () => {
  await Promise.all(worlds.map((world) => world.stop().catch(() => {})));
  if (mongo) await mongo.stop();
});

// ---------------------------------------------------------------------------
// The simulation
// ---------------------------------------------------------------------------
const ACTIONS = {
  browse: 'actBrowse',
  bookFree: 'actBookFree',
  bookRandom: 'actBookRandom',
  tryTaken: 'actTryTaken',
  boundary60: 'actBoundary60',
  mistake: 'actMistake',
  rawMistake: 'actRawMistake',
  doubleClick: 'actDoubleClick',
  burst: 'actBurst',
  allServices: 'actAllServices',
  backToBack: 'actBackToBack',
  midnight: 'actMidnight',
  nearNow: 'actNearNow',
  farAhead: 'actFarAhead',
  lastDay: 'actLastDay',
  clockChange: 'actClockChange',
  oddSpelling: 'actOddSpelling',
  bounce: 'actBounce',
  returning: 'actReturning',
  snoop: 'actSnoop',
};
const ACTION_NAMES = Object.keys(ACTIONS);
const BURST_TYPES = ['identical', 'cluster', 'services', 'ladder', 'chaotic', 'midnight', 'mixed'];
const RAW_MISTAKES = ['not JSON', 'cut off', 'empty form', 'a list', 'too large', 'just text', 'null'];

// Every action is played at least once in every phase; `atLeast` asks for more of some, so that
// all seven kinds of broken requests and all seven kinds of crowds come up, whatever the seed.
const PHASES = [
  { name: 'opening day: visitors discover the calendar and book',
    weights: { browse: 4, bookFree: 10, bookRandom: 4, oddSpelling: 2, returning: 2, allServices: 2, backToBack: 2 } },
  { name: 'typos and second attempts',
    atLeast: { mistake: 10, rawMistake: 2, nearNow: 2, farAhead: 2 },
    weights: { mistake: 12, rawMistake: 3, bookFree: 4, nearNow: 3, farAhead: 3, browse: 1 } },
  { name: 'rush hour: double-clicks and crowds',
    atLeast: { burst: 2 },
    weights: { doubleClick: 8, burst: 4, bookRandom: 4, tryTaken: 4, browse: 2 } },
  { name: 'night owls, back-to-back bookings and the 60-minute boundary',
    weights: { midnight: 6, backToBack: 5, boundary60: 6, tryTaken: 4, oddSpelling: 3, allServices: 3 } },
  { name: 'a busy calendar: taken times, bounced emails, returning customers',
    weights: { tryTaken: 8, bounce: 4, returning: 5, bookFree: 5, snoop: 2, mistake: 3, nearNow: 2 } },
  { name: 'everything at once',
    weights: Object.fromEntries(ACTION_NAMES.map((a) => [a, a === 'burst' ? 2 : 3])) },
];

class Sim {
  constructor({ seed, label, replay, world, servers, bookingLimit = null }) {
    this.seed = seed;
    this.label = label;
    this.replay = replay;
    this.world = world;
    this.rng = prng(seed);
    this.tag = `s${seed}n`;
    // Functions, because a restart replaces the process behind a server.
    this.servers = servers ?? [() => world.app];
    this.adminSession = null;
    // How many bookings one visitor address may make per hour (null: no limit worth mentioning),
    // and how many each address has made.
    this.bookingLimit = bookingLimit;
    this.bookedFrom = new Map();
    this.startedAt = Date.now();
    this.model = new ScheduleModel();
    this.journal = [];
    this.stats = { requests: 0, byStatus: {}, assertions: 0, actions: 0, bursts: 0, simultaneous: 0 };
    this.cov = {};
    this.serverErrors = [];
    this.phase = '(setup)';
    this.actionNo = 0;
    this.actionName = '';
    this.visitorSeq = 0;
    this.identities = new Map(); // email -> visitor
    this.mailCursor = 0;
    this.mailByAddress = new Map();
    this.counters = { oddSpelling: 0, doubleClick: 0, burst: 0, nearNow: 0, farAhead: 0, lastDay: 0, clockChange: 0, rawMistake: 0, returning: 0 };
    this.site = null;
    this.buildCalendar();
    totals.simulations += 1;
  }

  // ----- reporting -----
  hit(what, n = 1) { this.cov[what] = (this.cov[what] || 0) + n; }

  note(line) { this.journal.push(`#${this.actionNo} ${line}`); }

  fail(message, details) {
    const lines = [`[${this.label}, seed ${this.seed}] phase "${this.phase}", action #${this.actionNo} (${this.actionName}): ${message}`];
    if (details !== undefined) lines.push(`  details: ${short(details, 1500)}`);
    lines.push(`  replay:  ${this.replay} node --test ${FILE}`);
    // What the server itself complained about (refused bounce.test addresses are part of the game). A
    // "connect EADDRINUSE" here means this computer ran out of outgoing ports, not that the app is wrong.
    const complaints = this.servers.flatMap((app) => app().logs.join('').split('\n')).filter((l) => l.trim() && !/\(simulated\)|✅/.test(l));
    if (complaints.length) lines.push('  server output:', ...complaints.slice(-5).map((l) => `    ${short(l, 300)}`));
    lines.push('  most recent actions (oldest first):');
    for (const line of this.journal.slice(-14)) lines.push(`    ${line}`);
    throw new assert.AssertionError({ message: lines.join('\n'), operator: 'simulation' });
  }

  // One checked fact. Messages and details may be functions so that passing checks cost nothing.
  expect(condition, message, details) {
    this.stats.assertions += 1;
    if (condition) return;
    this.fail(typeof message === 'function' ? message() : message, typeof details === 'function' ? details() : details);
  }

  summary() {
    const s = this.stats;
    const statuses = Object.entries(s.byStatus).sort().map(([k, v]) => `${k}x${v}`).join(' ');
    return `${this.label} seed=${this.seed}: ${s.actions} actions by ${this.visitorSeq} visitors, ${s.requests} requests (${statuses}), `
      + `${s.bursts} bursts, ${this.model.size} appointments stored, ${this.expectedMailTotal()} confirmation emails, ${s.assertions} checks`;
  }

  finish() {
    totals.requests += this.stats.requests;
    totals.serverErrors += this.serverErrors.length;
    totals.assertions += this.stats.assertions;
    totals.visitors += this.visitorSeq;
    totals.bookings += this.model.size;
    totals.emails += this.expectedMailTotal();
  }

  // ----- the days and times this simulation plays with -----
  buildCalendar() {
    const r = this.rng;
    const firstDay = today();
    for (let attempt = 0; ; attempt++) {
      if (attempt > 30) throw new Error('test setup: could not find days away from a clock change');
      const base = addDays(firstDay, r.int(3, 30) + attempt * 6);
      const run = [0, 1, 2, 3, 4, 5].map((k) => addDays(base, k));
      const scattered = [8 + r.int(0, 9), 20 + r.int(0, 9), 35 + r.int(0, 14), 55 + r.int(0, 20)].map((k) => addDays(base, k));
      const days = [...run, ...scattered];
      if (days.every(awayFromClockChange)) {
        this.days = days;
        this.runDays = run.slice(0, 5); // days whose following day is in the pool too
        break;
      }
    }
    const now = Date.now();
    this.nearNowSafe = offsetMinutesAt(now - 3 * DAY_MS) === offsetMinutesAt(now + 3 * DAY_MS);
    // The slots everybody wants.
    this.popular = [];
    while (this.popular.length < 4) {
      const slot = { service: r.pick(SERVICES), date: r.pick(this.days), time: `${pad2(r.int(9, 17))}:00` };
      const start = slotOf(slot.service, slot.date, slot.time);
      if (!this.popular.some((p) => slotsClash(slotOf(p.service, p.date, p.time), start))) this.popular.push(slot);
    }
    // The order in which these take their turns.
    this.rawKinds = shuffle(r, RAW_MISTAKES);
    this.lastDayServices = shuffle(r, SERVICES);
    // Only the clock-change scenario and crowds book on those two nights, each time for a service
    // that has nothing there yet, as long as there is one.
    this.clockServices = { forward: shuffle(r, SERVICES), back: shuffle(r, SERVICES) };
    this.crowdSizes = [];
  }

  // How many people press the button at once: 10 to 30, all sizes equally often.
  crowd() {
    if (!this.crowdSizes.length) this.crowdSizes = shuffle(this.rng, [10, 13, 16, 19, 21, 24, 27, 30]);
    return this.crowdSizes.pop();
  }

  pickTime() {
    const r = this.rng;
    const x = r.next();
    if (x < 0.5) return `${pad2(r.int(8, 18))}:00`;
    if (x < 0.65) return `${pad2(r.int(8, 18))}:30`;
    if (x < 0.75) return `${pad2(r.int(7, 20))}:${r.pick(['15', '45'])}`;
    if (x < 0.85) return `${pad2(r.int(0, 23))}:${r.pick(['01', '05', '10', '20', '40', '50', '59'])}`;
    return minutesToTime((22 * 60 + 15 * r.int(0, 15)) % 1440); // 22:00 .. 01:45
  }

  randomSlot() {
    return { service: this.rng.pick(SERVICES), date: this.rng.pick(this.days), time: this.pickTime() };
  }

  isFree(slot) { return !this.model.clash(slotOf(slot.service, slot.date, slot.time)); }

  // A date on which nothing at all is booked, nor on the days around it, so that a scenario can
  // play out in full there. Used when the days everybody wants are full.
  freshDay() {
    const busy = new Set(this.days);
    for (const e of this.model.byId.values()) busy.add(e.date);
    const first = today();
    for (const n of shuffle(this.rng, Array.from({ length: 340 }, (_, i) => i + 10))) {
      const date = addDays(first, n);
      if (![-1, 0, 1, 2].some((k) => busy.has(addDays(date, k))) && awayFromClockChange(date)) return date;
    }
    throw new Error('test bug: no empty day is left within a year');
  }

  // A slot that is free according to the model.
  freeSlot() {
    for (let i = 0; i < 40; i++) {
      const slot = this.randomSlot();
      if (this.isFree(slot)) return slot;
    }
    for (const date of shuffle(this.rng, this.days)) {
      for (const service of shuffle(this.rng, SERVICES)) {
        for (const hour of shuffle(this.rng, [...Array(24).keys()])) {
          const slot = { service, date, time: `${pad2(hour)}:00` };
          if (this.isFree(slot)) return slot;
        }
      }
    }
    return { service: this.rng.pick(SERVICES), date: this.freshDay(), time: '10:00' };
  }

  // A service and day on which nothing of that service is booked anywhere near the given
  // stretch (minutes of the day; more than 1440 reaches into the following night).
  quietStretch(fromMinute, toMinute, days = this.days) {
    for (const date of shuffle(this.rng, days)) {
      for (const service of shuffle(this.rng, SERVICES)) {
        const base = wallMinutes(date, '00:00');
        const lo = base + fromMinute - (SLOT - 1);
        const hi = base + toMinute + (SLOT - 1);
        if (!this.model.byService.get(service).some((e) => e.min >= lo && e.min <= hi)) return { service, date };
      }
    }
    return null;
  }

  // Appointments with nothing special about their day, so that times up to two hours either side
  // are bookable too.
  settledEntries() {
    const now = Date.now();
    const last = inDays(DAYS_AHEAD - 2);
    return this.model.list().filter((e) => e.startMs - now > 6 * HOUR_MS && e.date <= last && !nearClockNight(e.date));
  }

  // ----- people -----
  newVisitor({ bounce, oddName } = {}) {
    const r = this.rng;
    const n = ++this.visitorSeq;
    const bounces = bounce ?? r.chance(0.06);
    const name = (oddName ?? r.chance(0.12)) ? r.pick(ODD_NAMES) : `${r.pick(FIRST_NAMES)} ${r.pick(LAST_NAMES)}`;
    const id = `${this.tag}${n}`;
    const local = r.pick([`visitor.${id}`, `v_${id}`, `first.last+${id}`, `v-${id}`, id, `${id}.booking`]);
    const domain = bounces ? 'bounce.test' : r.pick(['example.test', 'example.test', 'mail.example.test', 'customers.example.test', 'inbox.test']);
    const visitor = { n, name, email: `${local}@${domain}`, deliverable: !bounces, wins: 0, expectedMail: 0 };
    this.identities.set(visitor.email, visitor);
    return visitor;
  }

  // How a visitor happens to type a time: "09:05", "9:05" or "09:05:00".
  spell(time) {
    const [h, m] = time.split(':');
    const forms = [time, time, time, time, `${time}:00`];
    if (h[0] === '0') forms.push(`${Number(h)}:${m}`, `${Number(h)}:${m}`);
    return this.rng.pick(forms);
  }

  // How a visitor happens to type their name: sometimes with stray spaces.
  typed(name) {
    const r = this.rng;
    if (!r.chance(0.2)) return name;
    return `${' '.repeat(r.int(1, 3))}${name.split(' ').join(' '.repeat(r.int(2, 4)))}${' '.repeat(r.int(1, 3))}`;
  }

  booking(visitor, slot) {
    return { name: this.typed(visitor.name), email: visitor.email, service: slot.service, date: slot.date, time: this.spell(slot.time) };
  }

  applyMistakes(body, count = 1) {
    const copy = { ...body };
    const touched = new Set();
    const ids = [];
    for (let tries = 0; ids.length < count && tries < 100; tries++) {
      const m = this.rng.pick(MISTAKES);
      const targets = mistakeFields(m);
      if (targets.some((t) => touched.has(t))) continue;
      targets.forEach((t) => touched.add(t));
      m.apply(copy);
      ids.push(m.id);
    }
    return { body: copy, ids };
  }

  // ----- talking to the server -----
  async send(method, path, { json, body, headers, server = 0 } = {}) {
    const app = this.servers[server]();
    let res;
    try {
      res = await client(app.baseUrl).request(method, path, { json, body, headers });
    } catch (err) {
      const cause = err?.cause ? ` (${err.cause.code || err.cause.message})` : '';
      res = { status: 0, ok: false, headers: new Headers(), text: '', data: null, networkError: `${err?.message}${cause}` };
    }
    res.sent = { method, path, server };
    this.stats.requests += 1;
    this.stats.byStatus[res.status] = (this.stats.byStatus[res.status] || 0) + 1;
    if (res.status === 0 || res.status >= 500) {
      this.serverErrors.push({ method, path, status: res.status, request: short(json ?? body, 300), response: short(res.networkError ?? res.text, 300) });
    }
    return res;
  }

  // Things that hold for every answer, whatever the request was.
  checkResponse(res, request) {
    const { method, path, server } = res.sent;
    const what = `${method} ${path}`;
    this.expect(res.status !== 0,
      () => `the server did not answer ${what}: ${res.networkError}; process ${this.servers[server]().exited() ? 'has EXITED' : 'is still running'}`,
      () => ({ request }));
    this.expect(res.status < 500, () => `${what} was answered with ${res.status} (no response may be a 5xx)`,
      () => ({ request, response: res.text.slice(0, 600) }));
    if (!path.startsWith('/api')) return;
    this.expect(/application\/json/.test(res.headers.get('content-type') || ''),
      () => `${what} (${res.status}) did not answer with JSON`, () => ({ contentType: res.headers.get('content-type'), body: res.text.slice(0, 300) }));
    this.expect(res.data !== null && typeof res.data === 'object', () => `${what} (${res.status}) did not answer with a JSON object or list`, () => res.text.slice(0, 300));
    if (res.status >= 400) {
      this.expect(typeof res.data.error === 'string' && res.data.error.length > 0,
        () => `${what} (${res.status}) has no "error" text`, () => res.data);
      this.expect(!/\bat\s+\S+\s+\(|\.js:\d+|node_modules|file:\/\/|[A-Za-z]:\\{1,2}[\w .-]+\\{1,2}/.test(res.text),
        () => `${what} (${res.status}) leaks a stack trace or file path`, () => res.text.slice(0, 600));
    }
  }

  async adminGet(path) {
    const base = this.servers[0]().baseUrl;
    if (!this.adminSession || this.adminSession.base !== base) {
      const c = client(base);
      const login = await c.login();
      assert.equal(login.status, 200, 'test setup: the admin could not log in');
      this.adminSession = { base, c };
    }
    const res = await this.adminSession.c.get(path);
    res.sent = { method: 'GET', path, server: 0 };
    this.stats.requests += 1;
    this.stats.byStatus[res.status] = (this.stats.byStatus[res.status] || 0) + 1;
    if (res.status >= 500) this.serverErrors.push({ method: 'GET', path, status: res.status, response: short(res.text, 300) });
    this.checkResponse(res);
    return res;
  }

  // ----- email -----
  syncMail() {
    const messages = this.world.mail.messages;
    while (this.mailCursor < messages.length) {
      const m = messages[this.mailCursor++];
      this.expect(/Confirmed/.test(m.subject), () => `an email that is not a booking confirmation was sent: "${m.subject}"`, () => ({ to: m.to }));
      this.expect(m.from === TEST_SENDER, () => `a confirmation was sent from "${m.from}" instead of ${TEST_SENDER}`);
      this.expect(m.to.length === 1, () => `a confirmation has ${m.to.length} recipients`, () => m.to);
      const address = m.to[0];
      this.expect(this.identities.has(address), () => `a confirmation went to ${address}, who never asked for anything`, () => ({ subject: m.subject }));
      this.expect(isDeliverable(address), () => `a confirmation reached ${address}, an address the mail server refuses`);
      if (!this.mailByAddress.has(address)) this.mailByAddress.set(address, []);
      this.mailByAddress.get(address).push(m);
    }
  }

  mailCount(address) { return this.mailByAddress.get(address)?.length ?? 0; }

  expectedMailTotal() {
    let total = 0;
    for (const v of this.identities.values()) total += v.expectedMail;
    return total;
  }

  // The confirmation for one successful booking says who, what, when and in which timezone.
  confirmationMatches(mail, win) {
    const { name, service, date, time } = win;
    const html = mail.html || '';
    const readable = `${mail.text || ''}\n${decodeEntities(html.replace(/<[^>]*>/g, ' '))}`;
    const problems = [];
    if (!mentionsWhen(readable, date, time)) problems.push(`does not state the booked time ${date} ${time}`);
    if (!readable.includes(SERVICE_LABELS[service]) && !new RegExp(`\\b${escapeRegExp(service)}\\b`).test(readable)) problems.push(`does not name the service ${service}`);
    if (!decodeEntities(html).includes(name) && !(mail.text || '').includes(name)) problems.push('does not address the customer by name');
    if (/[<>&]/.test(name) && html.includes(name)) problems.push('puts the name into the HTML without escaping it');
    const zone = new RegExp([escapeRegExp(this.site.timezoneLabel), escapeRegExp(TEST_TIMEZONE), 'Eastern', 'Toronto', '\\bE[SD]?T\\b'].join('|'));
    if (!zone.test(readable)) problems.push('does not name the timezone');
    return problems;
  }

  // ----- the heart of it: send bookings (one, or many at the same moment) and judge the outcome -----
  predictStatus(body, address) {
    const pred = predict(body, Date.now());
    if (!pred.valid) return 400;
    if (this.placesLeft(address) <= 0) return 429;
    return this.model.clash(slotOf(pred.value.service, pred.value.date, pred.value.time)) ? 409 : 201;
  }

  // How many more bookings the limit allows this visitor address.
  placesLeft(address) {
    return this.bookingLimit === null ? Infinity : this.bookingLimit - (this.bookedFrom.get(address) ?? 0);
  }

  // The booking limit counts successful bookings per address. While a request is being decided it
  // holds a place too, so a request may be told "too many" (429) only when the bookings made
  // earlier plus the other requests of its batch that were looked at could fill every place.
  judgeLimit(plans, shown) {
    for (const address of new Set(plans.map((p) => p.address))) {
      const mine = plans.filter((p) => p.address === address);
      const earlier = this.bookedFrom.get(address) ?? 0;
      const tooMany = mine.filter((p) => p.status === 429);
      const looked = mine.filter((p) => p.pred.valid && p.status !== 429);
      const won = mine.filter((p) => p.status === 201).length;
      this.expect(earlier + won <= this.bookingLimit, () => `${address} made ${earlier + won} bookings within an hour, ${this.bookingLimit} are allowed`, () => mine.map(shown).slice(0, 4));
      for (const p of tooMany) {
        this.expect(earlier + looked.length >= this.bookingLimit,
          () => `${address} was told "too many" with ${earlier} earlier booking(s) and ${looked.length} other request(s) being decided; ${this.bookingLimit} are allowed`, () => shown(p));
        const wait = p.res.headers.get('retry-after');
        const running = Math.ceil((Date.now() - this.startedAt) / 1000);
        this.expect(/^\d+$/.test(wait ?? '') && Number(wait) <= 3600 && Number(wait) >= 3600 - running - 1,
          () => `Retry-After is ${JSON.stringify(wait)}; the first booking of ${address} is at most ${running}s old, so a place frees up in about an hour`, () => shown(p));
        this.expect(!('appointmentId' in p.res.data), 'a refused booking was given an appointment id', () => shown(p));
        this.hit(earlier >= this.bookingLimit ? 'refused: the address used up its bookings' : 'refused: too many at the same moment');
      }
    }
  }

  async runBatch(kind, reqs) {
    const model = this.model;
    this.syncMail();
    const nowMs = Date.now();
    const plans = reqs.map((r) => {
      const pred = predict(r.body, nowMs);
      const slot = pred.valid ? slotOf(pred.value.service, pred.value.date, pred.value.time) : null;
      const server = r.server ?? (this.servers.length > 1 ? this.rng.int(0, this.servers.length - 1) : 0);
      if (this.bookingLimit !== null && !r.address) throw new Error(`test bug: no visitor address given for ${kind}`);
      return { body: r.body, visitor: r.visitor, address: r.address, server, pred, slot, preClash: slot ? model.clash(slot) : null };
    });
    const addresses = new Set(plans.map((p) => p.body?.email).filter((e) => typeof e === 'string' && this.identities.has(e)));
    const mailBefore = new Map([...addresses].map((a) => [a, this.mailCount(a)]));
    const mailTotalBefore = this.world.mail.messages.length;

    // Everything is sent in the same tick; nothing is checked until every answer is in.
    const responses = await Promise.all(plans.map((p) => this.send('POST', '/api/appointments', {
      json: p.body, server: p.server, headers: p.address ? { 'x-forwarded-for': p.address } : undefined,
    })));
    plans.forEach((p, i) => { p.res = responses[i]; p.status = responses[i].status; });
    if (plans.length > 1) this.stats.simultaneous += plans.length;

    const tally = Object.entries(countBy(plans, (p) => p.status)).map(([k, v]) => `${k}x${v}`).join(' ');
    this.note(plans.length === 1
      ? `${kind}: ${short(plans[0].body, 170)} -> ${tally.replace('x1', '')} (model: ${describePrediction(plans[0].pred)}${plans[0].preClash ? ', taken' : ''})`
      : `${kind}: ${plans.length} at once, e.g. ${short(plans[0].body, 130)} -> ${tally}`);

    for (const p of plans) this.checkResponse(p.res, p.body);
    const shown = (p) => ({ request: p.body, address: p.address, status: p.status, response: p.res.data ?? p.res.text.slice(0, 300) });

    // 0. Where a booking limit applies: nobody gets past it, and nobody is held back by it too soon.
    //    The requests it (rightly) refused were never looked at, so they say nothing about the schedule.
    if (this.bookingLimit !== null) this.judgeLimit(plans, shown);
    const judged = this.bookingLimit === null ? plans : plans.filter((p) => p.status !== 429);

    // 1. Invalid requests are refused with 400 and say which fields are wrong.
    for (const p of judged.filter((x) => !x.pred.valid)) {
      this.expect(p.status === 400, () => `an invalid booking (${describePrediction(p.pred)}) was answered with ${p.status} instead of 400`, () => shown(p));
      const fields = p.res.data.fields;
      this.expect(fields && typeof fields === 'object' && !Array.isArray(fields), 'a 400 answer has no "fields" object', () => shown(p));
      const keys = Object.keys(fields);
      for (const f of p.pred.bad) this.expect(keys.includes(f), () => `the 400 answer does not blame "${f}" (${describePrediction(p.pred)})`, () => shown(p));
      const blame = p.pred.temporal ? TEMPORAL_FIELDS[p.pred.temporal] : { oneOf: [], allowed: [] };
      if (p.pred.temporal) {
        this.expect(blame.oneOf.some((f) => keys.includes(f)), () => `the 400 answer for a time that is ${p.pred.temporal} does not blame the ${blame.oneOf.join(' or ')}`, () => shown(p));
      }
      const allowed = new Set([...p.pred.bad, ...blame.allowed]);
      for (const k of keys) {
        this.expect(allowed.has(k), () => `the 400 answer blames "${k}", which was fine (${describePrediction(p.pred)})`, () => shown(p));
        this.expect(typeof fields[k] === 'string' && fields[k].length > 0, () => `the message for "${k}" is not text`, () => shown(p));
      }
      this.expect(!('appointmentId' in p.res.data), 'a refused booking was given an appointment id', () => shown(p));
      this.hit('refused: invalid');
      if (p.pred.temporal) this.hit(`refused: ${p.pred.temporal}`);
    }

    // 2. Valid requests for a time that was already taken are refused with 409.
    for (const p of judged.filter((x) => x.pred.valid && x.preClash)) {
      this.expect(p.status === 409,
        () => `a booking that overlaps an existing ${p.preClash.service} appointment (${p.preClash.date} ${p.preClash.time}) was answered with ${p.status} instead of 409`,
        () => shown(p));
      this.expect(!('appointmentId' in p.res.data), 'a refused booking was given an appointment id', () => shown(p));
      this.hit(p.preClash.min === p.slot.min ? 'refused: same time' : 'refused: overlap');
      if (p.preClash.date !== p.pred.value.date) this.hit('refused: overlap across midnight');
      if (clockGap(p.preClash, p.slot) >= SLOT) this.hit('refused: overlap in real time only');
      if (realGap(p.preClash, p.slot) >= SLOT) this.hit('refused: overlap on the clock only');
    }

    // 3. Valid requests for a time that was free: as many succeed as the rules allow.
    const cands = judged.filter((x) => x.pred.valid && !x.preClash);
    const verdict = judgeCandidates(cands);
    const tellSlot = (c) => `${c.slot.service} ${c.pred.value.date} ${c.pred.value.time}`;
    for (const problem of verdict.problems) {
      if (problem.kind === 'unexpected status') {
        this.expect(false, `a valid booking for a free time (${tellSlot(problem.cand)}) was answered with ${problem.status}; only 201 or 409 make sense`, shown(problem.cand));
      } else if (problem.kind === 'double booking') {
        this.expect(false, `DOUBLE BOOKING: ${tellSlot(problem.a)} and ${tellSlot(problem.b)} were both accepted although they are less than 60 minutes apart`,
          { first: shown(problem.a), second: shown(problem.b), batch: kind });
      } else if (problem.kind === 'refused although free') {
        this.expect(false, `a booking for ${tellSlot(problem.cand)} was refused with 409 although nothing stored or accepted overlaps it`, shown(problem.cand));
      } else {
        this.expect(false, `${problem.requests} simultaneous requests wanted overlapping times: exactly ${problem.expected} may succeed, but ${problem.actual} did`,
          { batch: kind, statuses: tally });
      }
    }
    this.stats.assertions += cands.length * 3; // the three facts judgeCandidates established for each of them

    // 4. What a successful answer looks like; the model learns the new appointments.
    const winners = verdict.winners;
    for (const p of winners) {
      const data = p.res.data;
      this.expect(isDeepStrictEqual(Object.keys(data).sort(), ['appointmentId', 'emailSent', 'success']), 'a 201 answer does not have exactly success, appointmentId and emailSent', () => shown(p));
      this.expect(data.success === true, 'a 201 answer does not say success:true', () => shown(p));
      this.expect(typeof data.appointmentId === 'string' && /^[0-9a-f]{24}$/.test(data.appointmentId), 'appointmentId is not an id', () => shown(p));
      this.expect(!model.byId.has(data.appointmentId), 'two bookings were given the same appointmentId', () => shown(p));
      const deliverable = isDeliverable(p.pred.value.email);
      this.expect(data.emailSent === deliverable,
        () => `emailSent is ${data.emailSent} for ${p.pred.value.email}, ${deliverable ? 'which accepts mail' : 'which the mail server refuses'}`, () => shown(p));

      const neighbours = model.byService.get(p.slot.service);
      if (neighbours.some((e) => Math.abs(e.min - p.slot.min) === SLOT)) this.hit('accepted: exactly 60 minutes from a neighbour');
      if (SERVICES.some((s) => s !== p.slot.service && model.byService.get(s).some((e) => e.min === p.slot.min))) this.hit('accepted: same time, other service');
      if (!deliverable) this.hit('accepted: undeliverable address');
      if (/^\d:/.test(p.body.time)) this.hit('accepted: time typed like 9:05');
      if (/^\d\d:\d\d:\d\d$/.test(p.body.time)) this.hit('accepted: time typed like 09:05:00');
      if (p.body.name !== p.pred.value.name) this.hit('accepted: name typed with stray spaces');
      this.hit('accepted');

      model.add({ id: data.appointmentId, ...p.pred.value, min: p.slot.min, startMs: p.pred.startMs });
      const visitor = this.identities.get(p.pred.value.email);
      visitor.wins += 1;
      if (deliverable) visitor.expectedMail += 1;
      if (p.address) this.bookedFrom.set(p.address, (this.bookedFrom.get(p.address) ?? 0) + 1);
    }

    // 5. Exactly one confirmation per successful booking to a deliverable address, none otherwise.
    this.syncMail();
    let expectedNew = 0;
    for (const address of addresses) {
      const wins = winners.filter((p) => p.pred.value.email === address).map((p) => p.pred.value);
      const expected = isDeliverable(address) ? wins.length : 0;
      expectedNew += expected;
      const arrived = this.mailCount(address) - mailBefore.get(address);
      this.expect(arrived === expected,
        () => `${address} received ${arrived} confirmation email(s) for ${wins.length} successful booking(s) out of ${plans.filter((p) => p.body?.email === address).length} request(s); expected ${expected}`,
        () => ({ batch: kind }));
      if (!expected) continue;
      const mails = this.mailByAddress.get(address).slice(-arrived);
      for (const win of wins) {
        const reports = mails.map((m) => this.confirmationMatches(m, win));
        this.expect(reports.some((r) => r.length === 0),
          () => `the confirmation email to ${address} ${reports[0].join('; ')}`,
          () => ({ booking: win, subject: mails[0].subject, text: mails[0].text, html: mails[0].html }));
      }
    }
    this.expect(this.world.mail.messages.length - mailTotalBefore === expectedNew,
      () => `${this.world.mail.messages.length - mailTotalBefore} emails were sent by this step, expected ${expectedNew}`, () => ({ batch: kind }));

    return { plans, winners, verdict };
  }

  // One request from one visitor. `must` is what the scenario itself guarantees; the model
  // has to agree with it, otherwise the scenario (not the app) is wrong.
  async single(kind, visitor, body, { must, server, address } = {}) {
    if (must !== undefined) {
      const predicted = this.predictStatus(body, address);
      if (predicted !== must) throw new Error(`test bug: scenario "${kind}" expects ${must} but the model predicts ${predicted} for ${short(body)}`);
    }
    const { plans } = await this.runBatch(kind, [{ body, visitor, server, address }]);
    if (must !== undefined) this.expect(plans[0].status === must, () => `${kind} was answered with ${plans[0].status} instead of ${must}`, () => ({ request: body, response: plans[0].res.data }));
    return plans[0];
  }

  // ----- looking at the site -----
  async checkFeed(from, to, server = 0) {
    const path = from ? `/api/public-appointments?from=${from}&to=${to}` : '/api/public-appointments';
    const res = await this.send('GET', path, { server });
    this.checkResponse(res);
    this.expect(res.status === 200, () => `GET ${path} was answered with ${res.status}`, () => res.text.slice(0, 300));
    this.expect(Array.isArray(res.data), () => `GET ${path} did not return a list`, () => res.text.slice(0, 300));
    for (const row of res.data) {
      this.expect(row && isDeepStrictEqual(Object.keys(row).sort(), ['date', 'service', 'time']),
        'the public calendar shows something other than service, date and time', () => row);
    }
    const key = (e) => `${e.date}T${e.time}|${e.service}`;
    const expected = this.model.list()
      .filter((e) => !from || (e.date >= from && e.date <= to))
      .map((e) => ({ service: e.service, date: e.date, time: e.time }))
      .sort((a, b) => key(a).localeCompare(key(b)));
    const got = [...res.data].sort((a, b) => key(a).localeCompare(key(b)));
    this.expect(isDeepStrictEqual(got, expected), () => `the public calendar (${path}) does not show exactly the booked times`, () => {
      const gotKeys = new Set(got.map(key));
      const expectedKeys = new Set(expected.map(key));
      return {
        shown: got.length,
        booked: expected.length,
        missing: expected.filter((e) => !gotKeys.has(key(e))).slice(0, 8),
        unexpected: got.filter((e) => !expectedKeys.has(key(e))).slice(0, 8),
      };
    });
    for (let i = 1; i < res.data.length; i++) {
      const [a, b] = [res.data[i - 1], res.data[i]];
      this.expect(`${a.date}T${a.time}` <= `${b.date}T${b.time}`, 'the public calendar is not sorted by start time', () => [a, b]);
    }
    return res.data;
  }

  async checkConfig() {
    const before = wallOf(Date.now()).date;
    const res = await this.send('GET', '/api/config');
    const afterwards = wallOf(Date.now()).date;
    this.checkResponse(res);
    this.expect(res.status === 200, () => `GET /api/config was answered with ${res.status}`);
    const cfg = res.data;
    this.expect(isDeepStrictEqual(cfg.services, SERVICES.map((value) => ({ value, label: SERVICE_LABELS[value] }))), 'the list of services is wrong', () => cfg.services);
    this.expect(cfg.appointmentMinutes === 60, 'appointmentMinutes is not 60', () => cfg);
    this.expect(cfg.timezone === TEST_TIMEZONE, 'the timezone is wrong', () => cfg);
    this.expect(typeof cfg.timezoneLabel === 'string' && cfg.timezoneLabel.length > 0, 'timezoneLabel is missing', () => cfg);
    this.expect(cfg.today === before || cfg.today === afterwards, () => `"today" is ${cfg.today}, but in ${TEST_TIMEZONE} it is ${afterwards}`);
    this.expect(cfg.lastBookableDate === addDays(cfg.today, 365), () => `lastBookableDate is ${cfg.lastBookableDate}, expected ${addDays(cfg.today, 365)}`);
    return cfg;
  }

  async init() {
    this.phase = '(setup)';
    this.site = await this.checkConfig();
    const rows = await this.world.collection('appointments').countDocuments({});
    assert.equal(rows, 0, 'test setup: the schedule should be empty before a simulation starts');
    const feed = await this.checkFeed();
    assert.deepEqual(feed, [], 'test setup: the public calendar should be empty before a simulation starts');
    const logs = await this.adminGet('/api/logs');
    assert.deepEqual(logs.data, [], 'test setup: the booking log should be empty before a simulation starts');
    assert.equal(this.world.mail.messages.length, 0, 'test setup: the mailbox should be empty before a simulation starts');
  }

  // ----- what visitors do -----
  async actBrowse() {
    const r = this.rng;
    if (r.chance(0.25)) {
      const page = await this.send('GET', '/');
      this.checkResponse(page);
      this.expect(page.status === 200 && /text\/html/.test(page.headers.get('content-type') || ''), () => `the home page was answered with ${page.status}`);
    }
    if (r.chance(0.5)) await this.checkConfig();
    if (r.chance(0.35)) {
      await this.checkFeed();
      this.note('browse: whole calendar');
    } else {
      const day = r.pick(this.days);
      const from = addDays(day, -r.int(0, 3));
      const to = addDays(day, r.int(0, 7));
      await this.checkFeed(from, to);
      this.note(`browse: calendar ${from}..${to}`);
    }
    this.hit('looked at the calendar');
  }

  // Look at the calendar for a day, pick a time it shows as free, book it.
  async actBookFree() {
    const r = this.rng;
    for (let attempt = 0; ; attempt++) {
      const service = r.pick(SERVICES);
      const day = attempt < 4 ? r.pick(this.days) : this.freshDay();
      const feed = await this.checkFeed(addDays(day, -1), addDays(day, 1));
      const taken = feed.filter((e) => e.service === service).map((e) => wallMinutes(e.date, e.time));
      const free = [];
      for (let minute = 7 * 60; minute <= 21 * 60; minute += 30) {
        const min = wallMinutes(day, minutesToTime(minute));
        if (taken.every((t) => Math.abs(t - min) >= SLOT)) free.push(minutesToTime(minute));
      }
      if (!free.length) continue;
      const visitor = this.newVisitor();
      const slot = { service, date: day, time: r.pick(free) };
      // The calendar said it is free, so the booking must go through.
      await this.single('bookFree (free on the public calendar)', visitor, this.booking(visitor, slot), { must: 201 });
      this.hit('booked a time the public calendar showed as free');
      return;
    }
  }

  async actBookRandom() {
    const visitor = this.newVisitor();
    await this.single('bookRandom', visitor, this.booking(visitor, this.randomSlot()));
  }

  async actTryTaken() {
    const pool = this.settledEntries();
    if (!pool.length) return this.actBookFree();
    const e = this.rng.pick(pool);
    const off = this.rng.pick([0, 0, 0, 0, 0, -59, -45, -30, -15, -1, 1, 15, 30, 45, 59]);
    const visitor = this.newVisitor();
    const slot = { service: e.service, ...fromWallMinutes(e.min + off) };
    await this.single(`tryTaken (${off >= 0 ? '+' : ''}${off} min from an existing appointment)`, visitor, this.booking(visitor, slot), { must: 409 });
  }

  // Exactly 60 minutes from an existing appointment is allowed; anything further is too.
  async actBoundary60() {
    const pool = this.settledEntries();
    if (!pool.length) return this.actBookFree();
    const e = this.rng.pick(pool);
    const off = this.rng.pick([-60, 60, -60, 60, -61, 61, -90, 120]);
    const visitor = this.newVisitor();
    const slot = { service: e.service, ...fromWallMinutes(e.min + off) };
    await this.single(`boundary60 (${off >= 0 ? '+' : ''}${off} min from an existing appointment)`, visitor, this.booking(visitor, slot));
  }

  // One to three things typed wrongly; most people then fix it and send the form again.
  async actMistake() {
    const r = this.rng;
    const visitor = this.newVisitor();
    const slot = r.chance(0.6) ? this.freeSlot() : this.randomSlot();
    const good = this.booking(visitor, slot);
    const { body, ids } = this.applyMistakes(good, r.pick([1, 1, 1, 1, 2, 2, 3]));
    await this.single(`mistake [${ids.join(' + ')}]`, visitor, body, { must: 400 });
    if (r.chance(0.6)) await this.single('mistake corrected', visitor, good);
  }

  // Requests that are broken as a whole rather than in one field, one kind after another.
  async actRawMistake() {
    const visitor = this.newVisitor();
    const good = this.booking(visitor, this.freeSlot());
    const kind = this.rawKinds[this.counters.rawMistake++ % this.rawKinds.length];
    const json = { 'content-type': 'application/json' };
    let res;
    if (kind === 'empty form') {
      await this.single('rawMistake (empty form)', visitor, {}, { must: 400 });
      this.hit(`refused: ${kind}`);
      return;
    }
    if (kind === 'a list') {
      await this.single('rawMistake (a list instead of a form)', visitor, [good], { must: 400 });
      this.hit(`refused: ${kind}`);
      return;
    }
    if (kind === 'not JSON') res = await this.send('POST', '/api/appointments', { body: `{"name": "Jane", "email": ${visitor.email}}`, headers: json });
    else if (kind === 'cut off') res = await this.send('POST', '/api/appointments', { body: JSON.stringify(good).slice(0, -7), headers: json });
    else if (kind === 'just text') res = await this.send('POST', '/api/appointments', { body: '"please book me in at ten"', headers: json });
    else if (kind === 'null') res = await this.send('POST', '/api/appointments', { body: 'null', headers: json });
    else res = await this.send('POST', '/api/appointments', { json: { ...good, name: 'x'.repeat(11000) } });
    this.note(`rawMistake (${kind}) -> ${res.status}`);
    this.checkResponse(res, kind);
    const expected = kind === 'too large' ? 413 : 400;
    this.expect(res.status === expected, () => `a request that is ${kind} was answered with ${res.status} instead of ${expected}`, () => res.text.slice(0, 300));
    this.hit(`refused: ${kind}`);
  }

  // The same form sent twice (or three times) at the same instant.
  async actDoubleClick() {
    const r = this.rng;
    const visitor = this.newVisitor();
    const mode = this.counters.doubleClick++ % 4 === 0 ? 'free' : r.pick(['free', 'free', 'random', 'taken', 'typo']);
    let body;
    if (mode === 'free') {
      body = this.booking(visitor, this.freeSlot());
    } else if (mode === 'taken' && this.settledEntries().length) {
      const e = r.pick(this.settledEntries());
      body = this.booking(visitor, e);
    } else if (mode === 'typo') {
      body = this.applyMistakes(this.booking(visitor, this.freeSlot())).body;
    } else {
      body = this.booking(visitor, this.randomSlot());
    }
    const clicks = r.chance(0.2) ? 3 : 2;
    const { winners } = await this.runBatch(`doubleClick (${mode}, ${clicks} identical requests)`, Array.from({ length: clicks }, () => ({ body: { ...body }, visitor })));
    if (mode === 'free') {
      this.expect(winners.length === 1, () => `a double-click on a free time created ${winners.length} appointments instead of 1`);
      this.hit('double-click: one appointment');
    }
  }

  // 10 to 30 people press "Book" at the same moment.
  async burst(type, n, { slot: given } = {}) {
    const r = this.rng;
    const person = () => this.newVisitor({ bounce: r.chance(0.08) });
    const reqs = [];
    const add = (slot) => { const visitor = person(); reqs.push({ visitor, body: this.booking(visitor, slot) }); };
    if (type === 'identical') {
      // everyone wants the very same slot
      const slot = given ?? (r.chance(0.5) ? r.pick(this.popular) : this.randomSlot());
      for (let i = 0; i < n; i++) add(slot);
    } else if (type === 'cluster') {
      // everyone wants a slightly different minute of the same hour
      const slot = given ?? this.randomSlot();
      const base = wallMinutes(slot.date, slot.time);
      for (let i = 0; i < n; i++) add({ service: slot.service, ...fromWallMinutes(base + r.int(0, SLOT - 1)) });
    } else if (type === 'services') {
      // one time, three services
      const slot = given ?? this.randomSlot();
      for (let i = 0; i < n; i++) add({ ...slot, service: r.pick(SERVICES) });
    } else if (type === 'ladder') {
      // a handful of consecutive hours
      const date = r.pick(this.days);
      const firstHour = r.int(8, 16);
      const minute = r.pick(['00', '30']);
      const services = shuffle(r, SERVICES).slice(0, r.int(1, 3));
      for (let i = 0; i < n; i++) add({ service: r.pick(services), date, time: `${pad2(firstHour + r.int(0, 3))}:${minute}` });
    } else if (type === 'chaotic') {
      // quarter-hour steps over an afternoon: chains of overlapping requests
      const service = r.pick(SERVICES);
      const date = r.pick(this.days);
      const firstHour = r.int(7, 18);
      for (let i = 0; i < n; i++) add({ service, date, time: minutesToTime(firstHour * 60 + 15 * r.int(0, 15)) });
    } else if (type === 'midnight') {
      // 23:00 to 00:45, across two dates
      const service = r.pick(SERVICES);
      const base = wallMinutes(r.pick(this.runDays), '23:00');
      for (let i = 0; i < n; i++) add({ service, ...fromWallMinutes(base + 15 * r.int(0, 7)) });
    } else if (type === 'clocks forward') {
      // within one real hour around the moment the clock jumps from 2 to 3 AM: 01:31 to 03:29
      const jump = wallToUtcMs(FORWARD_NIGHT, '03:00');
      for (let i = 0; i < n; i++) {
        const offset = i < 2 ? [-1, 0][i] : r.int(-29, 29);
        const shownAs = wallOf(jump + offset * MINUTE_MS);
        add({ service: given.service, ...shownAs });
      }
    } else if (type === 'clocks back') {
      // within one hour on the clock, 01:15 to 02:14, on the night on which it shows 1 to 2 AM twice
      const base = wallMinutes(BACK_NIGHT, '01:15');
      for (let i = 0; i < n; i++) add({ service: given.service, ...fromWallMinutes(base + (i < 2 ? [0, 59][i] : r.int(0, 59))) });
    } else {
      // a crowd on one hot slot, with typos, other slots and other services mixed in
      const hot = given ?? (r.chance(0.5) ? r.pick(this.popular) : this.randomSlot());
      for (let i = 0; i < n; i++) {
        const x = i === 0 ? 0.6 : r.next(); // at least one typo
        if (x < 0.5) add(hot);
        else if (x < 0.7) { const visitor = person(); reqs.push({ visitor, body: this.applyMistakes(this.booking(visitor, hot), r.pick([1, 1, 2])).body }); }
        else if (x < 0.85) add(this.randomSlot());
        else add({ ...hot, service: r.pick(SERVICES) });
      }
    }
    const out = await this.runBatch(`burst (${type}, ${n} simultaneous requests)`, reqs);
    this.stats.bursts += 1;
    this.hit(`burst: ${type}`);
    if (out.verdict.exactWinners !== null && out.verdict.exactWinners > 0) this.hit('burst: exact number of winners verified');
    if (out.winners.length === 1 && out.verdict.groups.some((g) => g.length >= 5)) this.hit('burst: many wanted it, one got it');
    return out;
  }

  async actBurst() {
    const turn = this.counters.burst++;
    // The first crowd wants a time that is still free, so that exactly one of them gets it.
    await this.burst(BURST_TYPES[turn % BURST_TYPES.length], this.crowd(), turn === 0 ? { slot: this.freeSlot() } : {});
  }

  // A crowd within one hour (in real time, or on the clock) on a night the clocks change:
  // exactly one of them can get an appointment.
  async burstOnClockNight(forward) {
    const service = this.clockServices[forward ? 'forward' : 'back'].pop();
    if (!service) throw new Error('test bug: every service is already booked on that clock-change night');
    const out = await this.burst(forward ? 'clocks forward' : 'clocks back', this.crowd(), { slot: { service } });
    this.expect(out.winners.length === 1, () => `a crowd within one hour on the night the clocks go ${forward ? 'forward' : 'back'}: ${out.winners.length} got an appointment instead of exactly 1`);
    return out;
  }

  // The same time for each of the three services: none of them gets in the way of the others.
  async actAllServices() {
    const r = this.rng;
    let slot = null;
    for (let i = 0; i < 40 && !slot; i++) {
      const s = this.randomSlot();
      if (SERVICES.every((service) => this.isFree({ ...s, service }))) slot = s;
    }
    slot ??= { date: this.freshDay(), time: this.pickTime() };
    const one = r.chance(0.5) ? this.newVisitor() : null; // one person booking all three, or three people
    const reqs = SERVICES.map((service) => {
      const visitor = one ?? this.newVisitor();
      return { visitor, body: this.booking(visitor, { ...slot, service }) };
    });
    if (r.chance(0.5)) {
      const { winners } = await this.runBatch('allServices (same time, three services, at once)', reqs);
      this.expect(winners.length === 3, () => `three different services at one free time: ${winners.length} of 3 bookings succeeded`);
    } else {
      for (const req of reqs) await this.single('allServices (same time, next service)', req.visitor, req.body, { must: 201 });
    }
    this.hit('three services at one time');
  }

  // Three consecutive hours, then attempts in between and just outside.
  async actBackToBack() {
    const r = this.rng;
    const start = r.int(7, 19) * 60 + r.pick([0, 0, 0, 30, 15, 45, 5]);
    const { service, date } = this.quietStretch(start, start + 120) ?? { service: r.pick(SERVICES), date: this.freshDay() };
    const at = (minute) => ({ service, date, time: minutesToTime(minute) });
    const visitor = this.newVisitor();
    for (const k of shuffle(r, [0, 1, 2])) {
      await this.single(`backToBack (hour ${k + 1} of 3)`, visitor, this.booking(visitor, at(start + 60 * k)), { must: 201 });
    }
    for (const off of shuffle(r, [-59, -1, 1, 15, 30, 59, 61, 90, 119, 121, 179]).slice(0, 3)) {
      const other = this.newVisitor();
      await this.single(`backToBack (squeezing in at ${off >= 0 ? '+' : ''}${off} min)`, other, this.booking(other, at(start + off)), { must: 409 });
    }
    const edge = this.newVisitor();
    await this.single('backToBack (the hour after)', edge, this.booking(edge, at(start + 180)));
    this.hit('back-to-back hours');
  }

  // Late-night times: 23:30 and 00:15 the next day are only 45 minutes apart.
  async actMidnight() {
    const r = this.rng;
    let quiet = this.quietStretch(22 * 60 + 30, 24 * 60 + 90, this.runDays);
    if (!quiet) {
      // The usual nights are full: try our luck there, then play the scenario on a night of its own.
      const service = r.pick(SERVICES);
      const date = r.pick(this.runDays);
      const base = wallMinutes(date, '22:30');
      for (let i = 0; i < 4; i++) {
        const visitor = this.newVisitor();
        await this.single('midnight (random late-night time)', visitor, this.booking(visitor, { service, ...fromWallMinutes(base + r.pick([0, 15, 30, 45, 60, 75, 89, 90, 91, 105, 120, 150, 180])) }));
      }
      quiet = { service, date: this.freshDay() };
    }
    const { service, date } = quiet;
    const next = addDays(date, 1);
    const first = this.newVisitor();
    await this.single('midnight (23:30)', first, this.booking(first, { service, date, time: '23:30' }), { must: 201 });
    const probes = [
      [next, '00:15', 409], // 45 minutes later, on the next date
      ...shuffle(r, [[next, '00:00', 409], [next, '00:29', 409], [date, '23:59', 409], [date, '22:31', 409], [date, '23:00', 409]]).slice(0, 2),
      [next, '00:30', 201], // exactly 60 minutes later, across midnight
      [date, '22:30', 201], // exactly 60 minutes earlier
      ...shuffle(r, [[next, '01:29', 409], [next, '00:31', 409], [date, '21:31', 409], [date, '23:29', 409]]).slice(0, 2),
    ];
    for (const [d, time, must] of probes) {
      const visitor = this.newVisitor();
      await this.single(`midnight (${d === date ? 'same night' : 'after midnight'} ${time})`, visitor, this.booking(visitor, { service, date: d, time }), { must });
    }
    // another service is not affected at all
    const other = this.newVisitor();
    await this.single('midnight (another service at 23:45)', other, this.booking(other, { service: SERVICES[(SERVICES.indexOf(service) + 1) % 3], date, time: '23:45' }));
    this.hit('midnight scenario');
  }

  // A few hours from now is bookable; a few hours ago is not (both on the business clock). In turn.
  async actNearNow() {
    const r = this.rng;
    const future = this.counters.nearNow++ % 2 === 0;
    // Within three days of a clock change "a few hours" becomes "a few days", because on that
    // night itself one and the same clock time can be both ahead and past.
    let offset = (future ? 1 : -1) * (this.nearNowSafe ? r.int(61, 20 * 60) : r.int(26 * 60, 60 * 60));
    while (nearClockNight(wallOf(Date.now() + offset * MINUTE_MS).date)) offset += 1440; // those nights have a scenario of their own
    const visitor = this.newVisitor();
    const slot = { service: r.pick(SERVICES), ...wallOf(Date.now() + offset * MINUTE_MS) };
    const p = await this.single(`nearNow (${offset >= 0 ? '+' : ''}${offset} min from now)`, visitor, this.booking(visitor, slot), { must: future ? undefined : 400 });
    if (future) {
      this.expect(p.status !== 400, () => `a time ${offset} minutes in the future (${slot.date} ${slot.time} ${TEST_TIMEZONE}) was refused as invalid`, () => p.res.data);
      this.hit('near now: future accepted or taken');
    } else {
      this.hit('near now: past refused');
    }
  }

  // Up to a year ahead is fine, more is not. In turn.
  async actFarAhead() {
    const r = this.rng;
    const visitor = this.newVisitor();
    if (this.counters.farAhead++ % 2 === 0) {
      let date = inDays(r.int(120, DAYS_AHEAD - 2));
      while (nearClockNight(date)) date = addDays(date, -5); // those nights have a scenario of their own
      const p = await this.single('farAhead (within a year)', visitor, this.booking(visitor, { service: r.pick(SERVICES), date, time: this.pickTime() }));
      this.expect(p.status !== 400, () => `${date}, less than 365 days ahead, was refused as invalid`, () => p.res.data);
      this.hit('far ahead: within a year');
    } else {
      const date = addDays(firstDateTooFar(), r.int(0, 900));
      await this.single('farAhead (more than a year)', visitor, this.booking(visitor, { service: r.pick(SERVICES), date, time: this.pickTime() }), { must: 400 });
      this.hit('far ahead: beyond a year');
    }
  }

  // The whole last day can be booked, up to 23:59 on the business clock; the next day cannot,
  // not even its first minute.
  async actLastDay() {
    const r = this.rng;
    const turn = this.counters.lastDay++;
    const date = inDays(DAYS_AHEAD);
    const visitor = this.newVisitor();
    const time = turn < SERVICES.length ? '23:59' : minutesToTime(r.int(5 * 60, 23 * 60 + 59));
    const slot = { service: this.lastDayServices[turn % SERVICES.length], date, time };
    // 23:59 is free the first time each service gets its turn.
    const p = await this.single('lastDay (the last bookable date)', visitor, this.booking(visitor, slot), { must: turn < SERVICES.length ? 201 : undefined });
    this.expect(p.status !== 400, () => `${date} ${time}, on the last bookable date, was refused as invalid`, () => p.res.data);
    if (p.status === 201 && time === '23:59') this.hit('last bookable day: 23:59 accepted');
    const late = this.newVisitor();
    const next = { service: r.pick(SERVICES), date: firstDateTooFar(), time: turn % 2 === 0 ? '00:00' : r.pick(['23:59', this.pickTime()]) };
    await this.single('lastDay (the day after it)', late, this.booking(late, next), { must: 400 });
    this.hit('the day after the last bookable day: refused');
  }

  // The nights on which the clocks change. In spring the clock jumps from 02:00 to 03:00, so
  // 01:30 and 03:00 are only half an hour apart and 02:30 does not exist. In autumn 01:00-01:59
  // comes twice, so 01:30 and 02:29 are far apart in real time but still clash on the clock.
  async actClockChange() {
    const r = this.rng;
    if (!CLOCK_NIGHTS.length) return this.actBookRandom();
    const date = CLOCK_NIGHTS[this.counters.clockChange++ % CLOCK_NIGHTS.length];
    const forward = date === FORWARD_NIGHT;
    const service = this.clockServices[forward ? 'forward' : 'back'].pop();
    if (!service) {
      for (let i = 0; i < 3; i++) {
        const visitor = this.newVisitor();
        const time = minutesToTime(r.int(0, 5 * 60));
        await this.single(`clockChange (random time, clocks go ${forward ? 'forward' : 'back'})`, visitor, this.booking(visitor, { service: r.pick(SERVICES), date, time }));
      }
      return;
    }
    const steps = forward ? [
      ['01:30', 201],
      ['02:30', 400], // does not exist
      [minutesToTime(r.int(120, 179)), 400],
      ['03:00', 409], // 90 minutes later on the clock, 30 in real time
      [minutesToTime(r.int(181, 208)), 409],
      ['03:29', 409],
      ['03:30', 201], // exactly 60 real minutes later
      ['00:31', 409],
      ['00:30', 201],
    ] : [
      ['01:30', 201],
      ['02:29', 409], // 59 minutes later on the clock, whatever really passes in between
      [minutesToTime(r.int(121, 148)), 409],
      ['02:30', 201],
      ['00:31', 409],
      ['00:30', 201],
    ];
    for (const [time, must] of steps) {
      const visitor = this.newVisitor();
      await this.single(`clockChange (clocks go ${forward ? 'forward' : 'back'}, ${time})`, visitor, this.booking(visitor, { service, date, time }), { must });
    }
    this.hit(forward ? 'the clocks go forward' : 'the clocks go back');
  }

  // "9:05" and "09:05:00" are the same time as "09:05"; names are tidied.
  async actOddSpelling() {
    const r = this.rng;
    let slot = null;
    for (let i = 0; i < 60 && !slot; i++) {
      const s = { service: r.pick(SERVICES), date: r.pick(this.days), time: `${pad2(r.int(0, 9))}:${r.pick(['05', '00', '30', '45', '09'])}` };
      if (this.isFree(s)) slot = s;
    }
    slot ??= { service: r.pick(SERVICES), date: this.freshDay(), time: '09:05' };
    const [h, m] = slot.time.split(':');
    const spellings = { 'H:MM': `${Number(h)}:${m}`, 'HH:MM:00': `${slot.time}:00`, 'HH:MM': slot.time };
    const forms = this.counters.oddSpelling++ % 2 === 0 ? ['H:MM', 'HH:MM:00'] : ['HH:MM:00', 'H:MM'];
    const visitor = this.newVisitor({ bounce: false, oddName: r.chance(0.7) });
    const body = {
      name: `  ${visitor.name.split(' ').join('    ')}   `,
      email: visitor.email,
      service: slot.service,
      date: slot.date,
      time: spellings[forms[0]],
    };
    await this.single(`oddSpelling (time typed as ${forms[0]})`, visitor, body, { must: 201 });
    const feed = await this.checkFeed(slot.date, slot.date);
    this.expect(feed.some((e) => e.service === slot.service && e.date === slot.date && e.time === slot.time),
      () => `a booking typed as "${body.time}" is not shown as "${slot.time}" on the public calendar`, () => feed);
    for (const form of [forms[1], 'HH:MM']) {
      const other = this.newVisitor();
      await this.single(`oddSpelling (same time typed as ${form})`, other,
        { name: other.name, email: other.email, service: slot.service, date: slot.date, time: spellings[form] }, { must: 409 });
    }
    this.hit('odd spellings');
  }

  // An address the mail server refuses: the booking still stands, without an email.
  async actBounce() {
    const visitor = this.newVisitor({ bounce: true });
    const p = await this.single('bounce (address refused by the mail server)', visitor, this.booking(visitor, this.freeSlot()), { must: 201 });
    this.expect(p.res.data.emailSent === false, 'a booking with an undeliverable address claims the email was sent', () => p.res.data);
    this.hit('bounced address, booking kept');
  }

  // Someone who booked before books again with the same name and address.
  async actReturning() {
    const r = this.rng;
    const regulars = [...this.identities.values()].filter((v) => v.wins > 0);
    if (!regulars.length) return this.actBookFree();
    const visitor = r.pick(regulars);
    const slot = this.counters.returning++ === 0 || r.chance(0.75) ? this.freeSlot() : this.randomSlot();
    const p = await this.single(`returning (booking no. ${visitor.wins + 1} for ${visitor.email})`, visitor, this.booking(visitor, slot));
    if (p.status === 201) this.hit('returning customer booked again');
  }

  // A curious visitor pokes at the admin side. Nothing is revealed and nothing changes.
  async actSnoop() {
    const r = this.rng;
    const fakeHeader = { 'x-logged-in': 'true' };
    const fakeCookie = { cookie: `admin_session=${'a'.repeat(64)}` };
    const tries = [
      ['GET', '/api/appointments', {}],
      ['GET', '/api/logs', {}],
      ['GET', '/api/appointments', { headers: fakeHeader }],
      ['GET', '/api/logs', { headers: fakeCookie }],
    ];
    const victim = this.model.size ? r.pick(this.model.list()) : null;
    if (victim) {
      tries.push(
        ['DELETE', `/api/appointments/${victim.id}`, {}],
        ['DELETE', `/api/appointments/${victim.id}`, { headers: fakeHeader }],
        ['PUT', `/api/appointments/${victim.id}`, { json: { name: 'Somebody Else', time: '03:00' }, headers: r.pick([{}, fakeHeader, fakeCookie]) }],
      );
    }
    for (const [method, path, options] of shuffle(r, tries).slice(0, 4)) {
      const res = await this.send(method, path, options);
      this.checkResponse(res);
      this.expect(res.status === 401, () => `a visitor without a session got ${res.status} from ${method} ${path}`, () => res.text.slice(0, 300));
      this.expect(!res.text.includes('@'), () => `the 401 answer of ${method} ${path} contains an email address`, () => res.text.slice(0, 300));
    }
    this.note(`snoop${victim ? ` (also tried to change ${victim.id})` : ''}`);
    this.hit('snooping refused');
  }

  // ----- phases -----
  schedule({ weights, atLeast = {} }, count) {
    const r = this.rng;
    // Everything happens at least once in every phase, and some things more often.
    const list = ACTION_NAMES.flatMap((name) => Array(atLeast[name] ?? 1).fill(name));
    const bag = Object.entries(weights).flatMap(([name, weight]) => Array(weight).fill(name));
    let bursts = atLeast.burst ?? 1;
    while (list.length < count) {
      let name = r.pick(bag);
      if (name === 'burst') {
        if (bursts >= MAX_BURSTS_PER_PHASE) name = 'doubleClick'; else bursts += 1;
      }
      list.push(name);
    }
    return shuffle(r, list);
  }

  async act(name, fn) {
    this.actionNo += 1;
    this.actionName = name;
    this.stats.actions += 1;
    await fn();
  }

  async runPhase(name, actionNames) {
    this.phase = name;
    for (const action of actionNames) await this.act(action, () => this[ACTIONS[action]]());
    await this.checkInvariants(`after phase "${name}"`);
  }

  // ----- the invariants -----
  async checkInvariants(when) {
    const model = this.model;
    this.actionName = `invariants ${when}`;

    // The server processes are alive and healthy, and nothing was ever answered with a 5xx.
    for (const [i, getApp] of this.servers.entries()) {
      this.expect(getApp().exited() === null, () => `server process ${i + 1} is no longer running (${JSON.stringify(getApp().exited())})`,
        () => getApp().logs.join('').slice(-1500));
      const health = await this.send('GET', '/api/health', { server: i });
      this.checkResponse(health);
      this.expect(health.status === 200 && isDeepStrictEqual(health.data, { status: 'ok' }), () => `GET /api/health on server ${i + 1} answered ${health.status} ${health.text}`);
    }
    this.expect(this.serverErrors.length === 0, () => `${this.serverErrors.length} request(s) were answered with a 5xx or not at all`, () => this.serverErrors.slice(0, 5));

    // The database holds exactly the appointments the model says were booked.
    const rows = await this.world.collection('appointments').find({}).toArray();
    const stored = new Map(rows.map((row) => [String(row._id), row]));
    for (const row of rows) {
      const id = String(row._id);
      const m = model.byId.get(id);
      this.expect(Boolean(m), () => `the database holds an appointment (${id}) that no successful booking created`,
        () => ({ name: row.name, email: row.email, service: row.service, date: row.date, time: row.time }));
      for (const f of FIELDS) {
        this.expect(row[f] === m[f], () => `stored ${f} of appointment ${id} is ${JSON.stringify(row[f])}, expected ${JSON.stringify(m[f])}`);
      }
      this.expect(row.reminderSentAt == null, () => `appointment ${id} is marked as reminded although no reminder was due`);
    }
    for (const m of model.list()) {
      this.expect(stored.has(m.id), () => `a booking that was confirmed with 201 is missing from the database (${m.id})`,
        () => ({ service: m.service, date: m.date, time: m.time, email: m.email }));
    }
    this.expect(rows.length === model.size, () => `the database holds ${rows.length} appointments, the model ${model.size}`);

    // Independently of the model: no two stored appointments of one service start less than 60 minutes apart.
    for (const service of SERVICES) {
      const starts = rows.filter((row) => row.service === service)
        .map((row) => ({ row, ...slotOf(service, row.date, row.time) }))
        .sort((a, b) => a.min - b.min);
      for (let i = 1; i < starts.length; i++) {
        const [a, b] = [starts[i - 1], starts[i]];
        this.expect(clockGap(a, b) >= SLOT && realGap(a, b) >= SLOT,
          () => `DOUBLE BOOKING in the database: two ${service} appointments start ${clockGap(a, b)} minutes apart on the clock and ${realGap(a, b)} in real time (${a.row.date} ${a.row.time} and ${b.row.date} ${b.row.time})`,
          () => ({ first: String(a.row._id), second: String(b.row._id) }));
      }
    }

    // The public calendar shows exactly those times, and nothing personal.
    for (const i of this.servers.keys()) await this.checkFeed(undefined, undefined, i);

    // Email: one confirmation per successful booking to a deliverable address, nothing else.
    this.syncMail();
    for (const v of this.identities.values()) {
      this.expect(this.mailCount(v.email) === v.expectedMail,
        () => `${v.email} has ${this.mailCount(v.email)} confirmation email(s) for ${v.wins} successful booking(s); expected ${v.expectedMail}`);
    }
    this.expect(this.world.mail.messages.length === this.expectedMailTotal(),
      () => `${this.world.mail.messages.length} emails were sent in total, expected ${this.expectedMailTotal()}`);

    // The booking log: exactly one "create" entry per stored appointment, newest first.
    const logs = await this.adminGet('/api/logs');
    this.expect(logs.status === 200 && Array.isArray(logs.data), () => `GET /api/logs answered ${logs.status}`, () => logs.text.slice(0, 300));
    const logged = new Map();
    for (const entry of logs.data) {
      this.expect(isDeepStrictEqual(Object.keys(entry).sort(), ['action', 'appointmentId', 'details', 'id', 'timestamp']), 'a log entry has unexpected fields', () => entry);
      this.expect(entry.action === 'create', () => `the log has a "${entry.action}" entry although customers only created bookings`, () => entry);
      this.expect(model.byId.has(entry.appointmentId), 'the log has an entry for an appointment that was never booked (failed attempts must not be logged)', () => entry);
      this.expect(typeof entry.details === 'string', 'a log entry has no details text', () => entry);
      this.expect(!Number.isNaN(Date.parse(entry.timestamp)), 'a log entry has no usable timestamp', () => entry);
      logged.set(entry.appointmentId, (logged.get(entry.appointmentId) || 0) + 1);
    }
    for (const m of model.list()) {
      this.expect(logged.get(m.id) === 1, () => `appointment ${m.id} has ${logged.get(m.id) || 0} "create" log entries instead of exactly 1`);
    }
    this.expect(logs.data.length === model.size, () => `the log has ${logs.data.length} entries for ${model.size} appointments`);
    for (let i = 1; i < logs.data.length; i++) {
      this.expect(Date.parse(logs.data[i - 1].timestamp) >= Date.parse(logs.data[i].timestamp), 'the log is not sorted newest first', () => [logs.data[i - 1], logs.data[i]]);
    }

    // What the admin sees is the same schedule, with the customers' details as they were tidied.
    const list = await this.adminGet('/api/appointments');
    this.expect(list.status === 200 && Array.isArray(list.data), () => `GET /api/appointments (admin) answered ${list.status}`, () => list.text.slice(0, 300));
    this.expect(list.data.length === model.size, () => `the admin sees ${list.data.length} appointments, the model has ${model.size}`);
    for (const a of list.data) {
      const m = model.byId.get(a.id);
      this.expect(Boolean(m), 'the admin sees an appointment nobody booked', () => a);
      for (const f of FIELDS) this.expect(a[f] === m[f], () => `the admin sees ${f}=${JSON.stringify(a[f])} for ${a.id}, expected ${JSON.stringify(m[f])}`);
      this.expect(a.reminderSentAt === null && a.reminderError === null, 'a fresh booking has reminder state', () => a);
    }
    for (let i = 1; i < list.data.length; i++) {
      const [a, b] = [list.data[i - 1], list.data[i]];
      this.expect(`${a.date}T${a.time}` <= `${b.date}T${b.time}`, 'the admin list is not sorted by start time', () => [a.date, a.time, b.date, b.time]);
    }
    this.journal.push(`-- invariants hold ${when}: ${model.size} appointments, ${this.world.mail.messages.length} emails`);
  }

  // The simulation must actually have done the things it claims to cover.
  checkCoverage(needed) {
    this.actionName = 'coverage';
    for (const what of needed) {
      this.expect((this.cov[what] || 0) > 0, () => `the simulation never exercised "${what}"`, () => this.cov);
    }
  }
}

// ---------------------------------------------------------------------------
// Tests of the test: the model and the judge
// ---------------------------------------------------------------------------
test('the model itself: wall-clock arithmetic, validation rules and the judge of simultaneous requests', () => {
  // Toronto is UTC-5 in winter and UTC-4 in summer.
  assert.equal(wallToUtcMs('2027-01-15', '12:00'), Date.UTC(2027, 0, 15, 17, 0));
  assert.equal(wallToUtcMs('2027-07-15', '12:00'), Date.UTC(2027, 6, 15, 16, 0));
  assert.deepEqual(wallOf(Date.UTC(2027, 0, 15, 4, 30)), { date: '2027-01-14', time: '23:30' });
  assert.deepEqual(wallOf(Date.UTC(2027, 6, 15, 4, 0)), { date: '2027-07-15', time: '00:00' });
  assert.equal(wallMinutes('2027-01-16', '00:15') - wallMinutes('2027-01-15', '23:30'), 45);
  assert.deepEqual(fromWallMinutes(wallMinutes('2027-01-15', '23:30') + 60), { date: '2027-01-16', time: '00:30' });
  assert.equal(addDays('2027-02-28', 1), '2027-03-01');
  assert.equal(addDays('2028-02-28', 1), '2028-02-29');
  assert.equal(addDays('2027-01-01', -1), '2026-12-31');
  assert.equal(awayFromClockChange('2027-01-15'), true);
  assert.equal(awayFromClockChange('2027-03-14'), false); // clocks go forward in Toronto
  assert.equal(awayFromClockChange('2027-11-07'), false); // and back
  for (const [time, exists] of [['01:59', true], ['02:00', false], ['02:30', false], ['02:59', false], ['03:00', true]]) {
    assert.equal(clockShows('2027-03-14', time), exists, `${time} on the night the clocks go forward`);
    assert.equal(clockShows('2027-11-07', time), true, `${time} on the night the clocks go back`);
  }
  assert.ok(CLOCK_NIGHTS.length >= 1, 'the clocks change at least once within a year');
  if (FORWARD_NIGHT) {
    assert.equal(clockShows(FORWARD_NIGHT, '02:30'), false);
    assert.equal(realGap(slotOf('SEO', FORWARD_NIGHT, '01:59'), slotOf('SEO', FORWARD_NIGHT, '03:00')), 1);
  }
  if (BACK_NIGHT) assert.equal(realGap(slotOf('SEO', BACK_NIGHT, '00:30'), slotOf('SEO', BACK_NIGHT, '02:30')), 180);

  const now = Date.now();
  const day = addDays(today(), 10);
  const good = { name: 'Jane Doe', email: 'jane@example.test', service: 'SEO', date: day, time: '10:00' };
  const ok = predict(good, now);
  assert.equal(ok.valid, true);
  assert.deepEqual(ok.value, good);
  for (const [typed, stored] of [['9:05', '09:05'], ['09:05', '09:05'], ['09:05:00', '09:05'], ['0:00', '00:00'], ['23:59', '23:59'], ['23:59:59', '23:59']]) {
    assert.equal(predict({ ...good, time: typed }, now).value.time, stored, `time ${typed}`);
  }
  assert.equal(predict({ ...good, name: '  Jane \t  Doe ' }, now).value.name, 'Jane Doe');
  assert.equal(predict({ ...good, name: 'x'.repeat(100) }, now).valid, true);
  assert.equal(predict({ ...good, email: LONGEST_EMAIL }, now).valid, true);
  assert.equal(LONGEST_EMAIL.length, 254);
  assert.equal(TOO_LONG_EMAIL.length, 261);
  for (const name of [...ODD_NAMES, ...FIRST_NAMES.map((f, i) => `${f} ${LAST_NAMES[i]}`)]) {
    assert.equal(predict({ ...good, name }, now).value.name, name, `the name ${JSON.stringify(name)} should be valid as it is`);
  }
  for (const service of SERVICES) assert.equal(predict({ ...good, service }, now).valid, true);
  assert.deepEqual([...predict({}, now).bad], FIELDS);
  assert.deepEqual([...predict([good], now).bad], FIELDS);
  assert.deepEqual([...predict(null, now).bad], FIELDS);

  // The booking window, seen from half past eleven in the evening of 15 January 2027 in Toronto
  // (already the 16th in UTC): the whole of 15 January 2028 is bookable, the day after is not.
  const evening = Date.UTC(2027, 0, 16, 4, 30);
  const verdictAt = (date, time) => predict({ ...good, date, time }, evening).temporal;
  assert.equal(verdictAt('2027-01-15', '23:00'), 'past');
  assert.equal(verdictAt('2027-01-15', '23:45'), null);
  assert.equal(verdictAt('2028-01-15', '00:00'), null);
  assert.equal(verdictAt('2028-01-15', '23:59'), null);
  assert.equal(verdictAt('2028-01-16', '00:00'), 'too far ahead');
  assert.equal(verdictAt('2027-03-14', '02:30'), 'skipped by the clock');
  assert.equal(verdictAt('2027-03-14', '01:59'), null);
  assert.equal(verdictAt('2027-03-14', '03:00'), null);
  assert.equal(verdictAt('2027-11-07', '01:30'), null);

  // Every catalogued mistake breaks exactly the field it claims to break.
  assert.ok(MISTAKES.length >= 105);
  assert.equal(new Set(MISTAKES.map((m) => m.id)).size, MISTAKES.length, 'mistake ids are unique');
  for (const m of MISTAKES) {
    const body = { ...good };
    m.apply(body);
    const pred = predict(body, now);
    assert.equal(pred.valid, false, `mistake "${m.id}" should make the booking invalid`);
    if (m.field === 'when') {
      assert.deepEqual([...pred.bad], [], `mistake "${m.id}"`);
      assert.ok(['past', 'too far ahead'].includes(pred.temporal), `mistake "${m.id}" should be about the past or the far future`);
    } else if (m.field === 'clock') {
      assert.deepEqual([...pred.bad], [], `mistake "${m.id}"`);
      assert.equal(pred.temporal, 'skipped by the clock', `mistake "${m.id}"`);
    } else {
      assert.deepEqual([...pred.bad], [m.field], `mistake "${m.id}"`);
      assert.equal(pred.temporal, null, `mistake "${m.id}"`);
    }
  }

  // The schedule: 59 minutes clash, 60 do not, other services never do.
  const model = new ScheduleModel();
  const plain = '2027-01-15';
  model.add({ id: 'a', date: plain, time: '23:30', ...slotOf('SEO', plain, '23:30') });
  const clashAt = (date, time, service = 'SEO') => model.clash(slotOf(service, date, time));
  assert.ok(clashAt(plain, '23:30'));
  assert.ok(clashAt(plain, '22:31'));
  assert.equal(clashAt(plain, '22:30'), null);
  assert.equal(clashAt(plain, '23:30', 'Development'), null);
  assert.ok(clashAt('2027-01-16', '00:15'), 'a clash across midnight');
  assert.ok(clashAt('2027-01-16', '00:29'));
  assert.equal(clashAt('2027-01-16', '00:30'), null);

  // On the nights the clocks change, 60 minutes have to pass both on the clock and in real time.
  const clashOn = (date, a, b) => slotsClash(slotOf('SEO', date, a), slotOf('SEO', date, b));
  for (const [date, a, b, expected] of [
    ['2027-03-14', '01:30', '03:00', true], ['2027-03-14', '01:30', '03:29', true], ['2027-03-14', '01:30', '03:30', false],
    ['2027-03-14', '01:59', '03:58', true], ['2027-03-14', '01:00', '03:00', false], ['2027-03-14', '00:30', '01:30', false],
    ['2027-11-07', '01:30', '02:29', true], ['2027-11-07', '01:30', '02:30', false], ['2027-11-07', '00:31', '01:30', true],
    ['2027-01-15', '01:30', '02:29', true], ['2027-01-15', '01:30', '02:30', false], ['2027-01-15', '01:30', '03:00', false],
  ]) assert.equal(clashOn(date, a, b), expected, `${date}: ${a} and ${b}`);

  // The judge of simultaneous requests.
  const cand = (time, status, service = 'SEO', date = plain) => ({ slot: slotOf(service, date, time), status });
  const kinds = (cands) => judgeCandidates(cands).problems.map((p) => p.kind);
  assert.deepEqual(kinds([cand('10:00', 201), cand('10:00', 409), cand('10:00', 409)]), []);
  assert.deepEqual(judgeCandidates([cand('10:00', 201), cand('10:00', 409), cand('10:00', 409)]).exactWinners, 1);
  assert.ok(kinds([cand('10:00', 201), cand('10:00', 201), cand('10:00', 409)]).includes('double booking'));
  assert.ok(kinds([cand('10:00', 201), cand('10:00', 201)]).includes('wrong number of winners'));
  assert.ok(kinds([cand('10:00', 409), cand('10:00', 409)]).includes('refused although free'));
  assert.ok(kinds([cand('10:00', 409), cand('10:00', 409)]).includes('wrong number of winners'));
  assert.ok(kinds([cand('10:00', 201), cand('10:00', 500)]).includes('unexpected status'));
  assert.deepEqual(kinds([cand('10:00', 201), cand('10:30', 409), cand('11:00', 201)]), []); // a chain: two can win
  assert.deepEqual(kinds([cand('10:00', 409), cand('10:30', 201), cand('11:00', 409)]), []); // or just the middle one
  assert.equal(judgeCandidates([cand('10:00', 409), cand('10:30', 201), cand('11:00', 409)]).exactWinners, null);
  assert.ok(kinds([cand('10:00', 201), cand('10:30', 409), cand('11:00', 409)]).includes('refused although free'));
  assert.ok(kinds([cand('10:00', 201), cand('10:59', 201)]).includes('double booking'));
  assert.deepEqual(kinds([cand('10:00', 201), cand('11:00', 201)]), []); // exactly 60 minutes apart
  assert.deepEqual(kinds([cand('10:00', 201, 'SEO'), cand('10:00', 201, 'Development'), cand('10:00', 201, 'Web Design')]), []);
  assert.equal(judgeCandidates([cand('10:00', 201, 'SEO'), cand('10:00', 201, 'Development'), cand('10:00', 409, 'SEO')]).exactWinners, 2);
  assert.ok(kinds([cand('01:30', 201, 'SEO', '2027-03-14'), cand('03:00', 201, 'SEO', '2027-03-14')]).includes('double booking'));
  assert.deepEqual(kinds([cand('01:30', 201, 'SEO', '2027-03-14'), cand('03:00', 409, 'SEO', '2027-03-14')]), []);
  assert.deepEqual(kinds([cand('01:30', 201), cand('03:00', 201)]), []); // the same times on any other night

  // Reading emails.
  assert.equal(mentionsWhen('Friday, January 15, 2027 at 2:30 PM (Eastern Time)', '2027-01-15', '14:30'), true);
  assert.equal(mentionsWhen('Friday, January 15, 2027 at 12:30 PM (Eastern Time)', '2027-01-15', '14:30'), false);
  assert.equal(mentionsWhen('Friday, January 15, 2027 at 12:05\u202fAM', '2027-01-15', '00:05'), true);
  assert.equal(mentionsWhen('on 2027-01-15 at 14:30', '2027-01-15', '14:30'), true);
  assert.equal(mentionsWhen('Saturday, January 16, 2027 at 2:30 PM', '2027-01-15', '14:30'), false);
  assert.equal(decodeEntities('Tom &amp; Jerry &lt;b&gt; &#39;x&#x27; &quot;'), 'Tom & Jerry <b> \'x\' "');
});

// ---------------------------------------------------------------------------
// A scripted warm-up with literal expectations: the rules the simulation relies on,
// written out by hand so that they do not depend on the model at all.
// ---------------------------------------------------------------------------
async function scriptedVisitors() {
  const world = await newWorld('scripted visitors');
  const visitor = client(world.app.baseUrl);
  let day = addDays(today(), 9);
  while (!awayFromClockChange(day)) day = addDays(day, 7);
  const next = addDays(day, 1);
  let n = 0;
  const steps = [
    // service, date, time as typed, expected status, why
    ['Web Design', day, '23:30', 201, 'a free late-night time'],
    ['Web Design', next, '00:15', 409, '45 minutes later, across midnight'],
    ['Web Design', next, '00:29', 409, '59 minutes later, across midnight'],
    ['Web Design', next, '0:00', 409, '30 minutes later, typed without the leading zero'],
    ['Web Design', next, '00:30', 201, 'exactly 60 minutes later is allowed'],
    ['Web Design', day, '22:31', 409, '59 minutes earlier'],
    ['Web Design', day, '22:30', 201, 'exactly 60 minutes earlier is allowed'],
    ['Development', next, '00:00', 201, 'another service is independent'],
    ['SEO', day, '23:30', 201, 'another service may share the exact time'],
    ['SEO', day, '23:30', 409, 'but not twice'],
    ['Web Design', day, '9:05', 201, 'a time typed as 9:05'],
    ['Web Design', day, '09:05:00', 409, 'the same time typed as 09:05:00'],
    ['Web Design', day, '09:05', 409, 'the same time typed as 09:05'],
    ['Web Design', day, '10:04', 409, '59 minutes after 09:05'],
    ['Web Design', day, '10:05:00', 201, 'exactly 60 minutes after 09:05, typed with seconds'],
    ['Web Design', day, '08:06', 409, '59 minutes before 09:05'],
    ['Web Design', day, '8:05', 201, 'exactly 60 minutes before 09:05'],
    ['Development', day, '09:35', 201, 'another service in the middle of all that'],
  ];
  const expectedFeed = [];
  for (const [service, date, time, status, why] of steps) {
    n += 1;
    const res = await visitor.post('/api/appointments', { name: `Scripted Visitor ${n}`, email: `scripted${n}@example.test`, service, date, time });
    assert.equal(res.status, status, `step ${n} (${service} ${date} ${time}: ${why}) -> ${res.text}`);
    if (status === 201) {
      assert.equal(res.data.success, true);
      assert.equal(res.data.emailSent, true);
      assert.match(res.data.appointmentId, /^[0-9a-f]{24}$/);
      expectedFeed.push({ service, date, time: modelTime(time) });
    } else {
      assert.equal(typeof res.data.error, 'string');
      assert.equal(res.data.appointmentId, undefined);
    }
  }

  // Tidying of names; the stored values are what the admin sees.
  const padded = await visitor.post('/api/appointments', { name: '   Ada    Lovelace  ', email: 'ada@example.test', service: 'SEO', date: day, time: '7:00' });
  assert.equal(padded.status, 201, padded.text);
  expectedFeed.push({ service: 'SEO', date: day, time: '07:00' });

  // The longest allowed name and address are accepted; one character more is not.
  const longest = await visitor.post('/api/appointments', { name: 'L'.repeat(100), email: LONGEST_EMAIL, service: 'SEO', date: day, time: '12:00' });
  assert.equal(longest.status, 201, `a 100-character name with a 254-character address: ${longest.text}`);
  expectedFeed.push({ service: 'SEO', date: day, time: '12:00' });
  const tooLongName = await visitor.post('/api/appointments', { name: 'L'.repeat(101), email: 'long@example.test', service: 'SEO', date: day, time: '14:00' });
  assert.equal(tooLongName.status, 400);
  assert.deepEqual(Object.keys(tooLongName.data.fields), ['name']);
  const tooLongEmail = await visitor.post('/api/appointments', { name: 'Long Email', email: `x${LONGEST_EMAIL}`, service: 'SEO', date: day, time: '14:00' });
  assert.equal(tooLongEmail.status, 400);
  assert.deepEqual(Object.keys(tooLongEmail.data.fields), ['email']);

  // An address the mail server refuses: booked, but honestly reported as not emailed.
  const bounced = await visitor.post('/api/appointments', { name: 'No Mail', email: 'nomail@bounce.test', service: 'Development', date: day, time: '15:00' });
  assert.equal(bounced.status, 201, bounced.text);
  assert.equal(bounced.data.emailSent, false);
  expectedFeed.push({ service: 'Development', date: day, time: '15:00' });
  assert.equal(world.mail.messages.filter((m) => m.to.includes('nomail@bounce.test')).length, 0);

  // A double-click on a free time and a crowd of 20 on another: one appointment each.
  const twice = { name: 'Double Click', email: 'double@example.test', service: 'Development', date: next, time: '11:00' };
  const clicks = await Promise.all([visitor.post('/api/appointments', twice), visitor.post('/api/appointments', twice)]);
  assert.deepEqual(clicks.map((r) => r.status).sort(), [201, 409], 'a double-click creates exactly one appointment');
  expectedFeed.push({ service: 'Development', date: next, time: '11:00' });
  assert.equal(world.mail.messages.filter((m) => m.to.includes('double@example.test')).length, 1, 'and exactly one confirmation email');
  const crowd = await Promise.all(Array.from({ length: 20 }, (_, i) => visitor.post('/api/appointments',
    { name: `Crowd ${i}`, email: `crowd${i}@example.test`, service: 'SEO', date: next, time: i % 2 ? '16:00' : '16:00:00' })));
  assert.deepEqual(countBy(crowd, (r) => r.status), { 201: 1, 409: 19 }, '20 people on one slot: exactly one gets it');
  expectedFeed.push({ service: 'SEO', date: next, time: '16:00' });
  assert.equal(world.mail.messages.filter((m) => /^crowd\d+@example\.test$/.test(m.to[0])).length, 1, 'only the winner of the crowd got an email');

  // The public calendar: exactly the booked times, tidied, sorted, and nothing personal.
  const byStart = (a, b) => `${a.date}T${a.time}|${a.service}`.localeCompare(`${b.date}T${b.time}|${b.service}`);
  const feed = await visitor.get(`/api/public-appointments?from=${day}&to=${next}`);
  assert.equal(feed.status, 200);
  assert.deepEqual([...feed.data].sort(byStart), [...expectedFeed].sort(byStart));
  assert.deepEqual(feed.data.map((e) => `${e.date}T${e.time}`), feed.data.map((e) => `${e.date}T${e.time}`).sort(), 'sorted by start');
  assert.ok(!/@|Scripted|Lovelace|Crowd|[0-9a-f]{24}/.test(feed.text), 'no names, addresses or ids in the public calendar');
  const firstDayOnly = await visitor.get(`/api/public-appointments?from=${day}&to=${day}`);
  assert.deepEqual([...firstDayOnly.data].sort(byStart), expectedFeed.filter((e) => e.date === day).sort(byStart), 'a one-day range shows that day');
  const whole = await visitor.get('/api/public-appointments');
  assert.deepEqual([...whole.data].sort(byStart), [...expectedFeed].sort(byStart), 'without a range everything upcoming is shown');

  // The database agrees, with tidied names and times.
  const rows = await world.collection('appointments').find({}).toArray();
  assert.equal(rows.length, expectedFeed.length);
  assert.equal(rows.find((r) => r.email === 'ada@example.test').name, 'Ada Lovelace');
  assert.equal(rows.find((r) => r.email === 'ada@example.test').time, '07:00');
  assert.equal(rows.find((r) => r.email === 'scripted11@example.test').time, '09:05');
  assert.equal(rows.find((r) => r.email === 'scripted15@example.test').time, '10:05');
  assert.equal(rows.find((r) => r.email === LONGEST_EMAIL).name, 'L'.repeat(100));
  for (const row of rows) assert.match(row.time, /^\d\d:\d\d$/);

  // One confirmation per deliverable successful booking; the email names the timezone.
  const deliverable = rows.filter((r) => isDeliverable(r.email) && r.email !== LONGEST_EMAIL);
  for (const row of deliverable) {
    const mails = world.mail.messages.filter((m) => m.to.includes(row.email));
    assert.equal(mails.length, 1, `exactly one confirmation for ${row.email}`);
    assert.match(mails[0].subject, /Confirmed/);
    assert.equal(mails[0].from, TEST_SENDER);
    assert.match(`${mails[0].text}\n${mails[0].html}`, /Eastern|Toronto|\bE[SD]?T\b/, 'the confirmation names the timezone');
    assert.ok(mentionsWhen(mails[0].text, row.date, row.time), `the confirmation states ${row.date} ${row.time}: ${mails[0].text}`);
  }
  assert.equal(world.mail.messages.length, deliverable.length + (longest.data.emailSent ? 1 : 0), 'no other email was sent');
}

async function scriptedClockChanges(t) {
  const world = await newWorld('scripted clock changes');
  const visitor = client(world.app.baseUrl);
  if (minutesLeftToday() <= 2) await sleep(minutesLeftToday() * MINUTE_MS); // do not start just before "today" changes
  const config = (await visitor.get('/api/config')).data;
  assert.equal(config.lastBookableDate, inDays(365));
  let n = 0;
  const expectedFeed = [];
  const play = async (steps) => {
    for (const [service, date, time, status, why] of steps) {
      n += 1;
      const res = await visitor.post('/api/appointments', { name: `Clock Visitor ${n}`, email: `clock${n}@example.test`, service, date, time });
      assert.equal(res.status, status, `step ${n} (${service} ${date} ${time}: ${why}) -> ${res.text}`);
      if (status === 201) expectedFeed.push({ service, date, time });
      if (status === 400) assert.deepEqual(Object.keys(res.data.fields), [date > config.lastBookableDate ? 'date' : 'time'], `step ${n} (${why}) blames the right field: ${res.text}`);
    }
  };

  await play([
    ['SEO', config.lastBookableDate, '23:59', 201, 'the very last minute that can be booked'],
    ['SEO', config.lastBookableDate, '23:00', 409, '59 minutes before that'],
    ['SEO', config.lastBookableDate, '22:59', 201, '60 minutes before that'],
    ['Development', config.lastBookableDate, '05:00', 201, 'the morning of the last day'],
    ['Development', addDays(config.lastBookableDate, 1), '00:00', 400, 'the first minute of the day after it'],
    ['Web Design', addDays(config.lastBookableDate, 1), '12:00', 400, 'the day after it'],
  ]);
  if (FORWARD_NIGHT) {
    await play([
      ['Web Design', FORWARD_NIGHT, '02:30', 400, 'a time that does not exist on that night'],
      ['Web Design', FORWARD_NIGHT, '02:00', 400, 'the first minute that is skipped'],
      ['Web Design', FORWARD_NIGHT, '02:59', 400, 'the last minute that is skipped'],
      ['Web Design', FORWARD_NIGHT, '01:59', 201, 'the last minute before the jump'],
      ['Web Design', FORWARD_NIGHT, '03:00', 409, 'one real minute later, although the clock says 61'],
      ['Web Design', FORWARD_NIGHT, '03:58', 409, '59 real minutes later'],
      ['Web Design', FORWARD_NIGHT, '03:59', 201, 'exactly 60 real minutes later'],
      ['Development', FORWARD_NIGHT, '03:00', 201, 'another service is independent'],
      ['Development', FORWARD_NIGHT, '01:01', 409, '59 real minutes earlier'],
      ['Development', FORWARD_NIGHT, '01:00', 201, 'exactly 60 real minutes earlier'],
      ['SEO', addDays(FORWARD_NIGHT, -1), '02:30', 201, 'the same time exists the night before'],
      ['SEO', addDays(FORWARD_NIGHT, -1), '03:29', 409, 'where an hour is an hour'],
      ['SEO', addDays(FORWARD_NIGHT, -1), '03:30', 201, 'and may be followed by the next one'],
    ]);
  } else t.diagnostic('no night on which the clocks go forward is bookable today');
  if (BACK_NIGHT) {
    await play([
      ['Web Design', BACK_NIGHT, '01:30', 201, 'a time the clock shows twice'],
      ['Web Design', BACK_NIGHT, '01:30', 409, 'but it is one slot'],
      ['Web Design', BACK_NIGHT, '02:29', 409, '59 minutes later on the clock'],
      ['Web Design', BACK_NIGHT, '02:30', 201, '60 minutes later on the clock'],
      ['Web Design', BACK_NIGHT, '00:31', 409, '59 minutes earlier'],
      ['Web Design', BACK_NIGHT, '00:30', 201, '60 minutes earlier'],
    ]);
  } else t.diagnostic('no night on which the clocks go back is bookable today');

  const byStart = (a, b) => `${a.date}T${a.time}|${a.service}`.localeCompare(`${b.date}T${b.time}|${b.service}`);
  const whole = await visitor.get('/api/public-appointments');
  assert.deepEqual([...whole.data].sort(byStart), [...expectedFeed].sort(byStart), 'the public calendar, which reaches to the last bookable day, shows exactly these');
  assert.equal(await world.collection('appointments').countDocuments({}), expectedFeed.length, 'nothing else was stored');
  assert.equal(world.mail.messages.length, expectedFeed.length, 'one confirmation each');
  for (const e of expectedFeed) assert.ok(world.mail.messages.some((m) => mentionsWhen(m.text, e.date, e.time)), `a confirmation states ${e.date} ${e.time}`);
}

async function everyMistake() {
  const world = await newWorld('every mistake');
  const visitor = client(world.app.baseUrl);
  const day = addDays(today(), 12);
  let i = 0;
  for (const m of MISTAKES) {
    i += 1;
    const body = { name: `Typo Visitor ${i}`, email: `typo${i}@example.test`, service: SERVICES[i % 3], date: day, time: minutesToTime(7 * 60 + (i % 13) * 60) };
    m.apply(body);
    const res = await visitor.post('/api/appointments', body);
    assert.equal(res.status, 400, `"${m.id}" (${short(body, 160)}) -> ${res.status} ${res.text.slice(0, 200)}`);
    assert.equal(typeof res.data.error, 'string', `"${m.id}" has an error text`);
    assert.ok(res.data.error.length > 0, `"${m.id}" has an error text`);
    assert.ok(res.data.fields && typeof res.data.fields === 'object', `"${m.id}" has a fields object`);
    const keys = Object.keys(res.data.fields);
    if (m.field === 'when') {
      assert.ok(keys.length >= 1 && keys.every((k) => k === 'date' || k === 'time'), `"${m.id}" should blame the date or time, got ${JSON.stringify(keys)}`);
    } else if (m.field === 'clock') {
      assert.deepEqual(keys, ['time'], `"${m.id}" should blame exactly the time`);
    } else {
      assert.deepEqual(keys, [m.field], `"${m.id}" should blame exactly "${m.field}"`);
    }
    for (const k of keys) assert.ok(typeof res.data.fields[k] === 'string' && res.data.fields[k].length > 0, `"${m.id}" explains ${k}`);
    assert.equal(res.data.appointmentId, undefined, `"${m.id}" gives no appointment id`);
    assert.ok(!/\.js:\d+|node_modules|\bat\s+\S+\s+\(/.test(res.text), `"${m.id}" leaks no stack trace`);
  }
  // Several mistakes at once are all reported together.
  const everything = await visitor.post('/api/appointments', { name: '', email: 'nope', service: 'Gardening', date: '2027-02-30', time: '25:00' });
  assert.equal(everything.status, 400);
  assert.deepEqual(Object.keys(everything.data.fields).sort(), [...FIELDS].sort());
  const nothing = await visitor.post('/api/appointments', {});
  assert.equal(nothing.status, 400);
  assert.deepEqual(Object.keys(nothing.data.fields).sort(), [...FIELDS].sort());

  assert.equal(await world.collection('appointments').countDocuments({}), 0, 'no mistaken request stored an appointment');
  assert.equal(world.mail.messages.length, 0, 'no mistaken request sent an email');
  assert.deepEqual((await visitor.get('/api/public-appointments')).data, [], 'the public calendar is still empty');
  const admin = client(world.app.baseUrl);
  assert.equal((await admin.login()).status, 200);
  assert.deepEqual((await admin.get('/api/logs')).data, [], 'failed attempts are not logged');
  assert.equal(world.app.exited(), null, 'the server is still running');
}

// ---------------------------------------------------------------------------
// The seeded simulations
// ---------------------------------------------------------------------------
// What the nights on which the clocks change add, as far as they are bookable today.
const CLOCK_COVERED = [
  ...(FORWARD_NIGHT ? ['the clocks go forward', 'refused: skipped by the clock', 'refused: overlap in real time only'] : []),
  ...(BACK_NIGHT ? ['the clocks go back', 'refused: overlap on the clock only'] : []),
];
const ALWAYS_COVERED = [
  ...CLOCK_COVERED, 'last bookable day: 23:59 accepted', 'the day after the last bookable day: refused',
  'far ahead: within a year', 'far ahead: beyond a year', 'near now: past refused', 'near now: future accepted or taken',
  ...RAW_MISTAKES.map((kind) => `refused: ${kind}`), ...BURST_TYPES.map((type) => `burst: ${type}`),
  'accepted', 'refused: invalid', 'refused: same time', 'refused: overlap', 'refused: overlap across midnight', 'refused: past',
  'refused: too far ahead', 'accepted: exactly 60 minutes from a neighbour', 'accepted: same time, other service',
  'accepted: undeliverable address', 'accepted: time typed like 9:05', 'accepted: time typed like 09:05:00',
  'accepted: name typed with stray spaces', 'looked at the calendar', 'booked a time the public calendar showed as free',
  'double-click: one appointment', 'burst: exact number of winners verified', 'burst: many wanted it, one got it',
  'three services at one time', 'back-to-back hours', 'midnight scenario', 'odd spellings', 'bounced address, booking kept',
  'returning customer booked again', 'snooping refused',
];

async function customerSimulation(seed, t) {
  const world = await newWorld(`customers, seed ${seed}`);
  const sim = new Sim({ seed, label: 'customers', replay: `SIM_SEEDS=${seed}`, world });
  console.log(`[simulation-customers] seed ${seed} (replay: SIM_SEEDS=${seed} node --test ${FILE})`);
  t.diagnostic(`seed ${seed}; days in play: ${sim.days.join(', ')}`);
  try {
    await sim.init();
    for (const phase of PHASES) await sim.runPhase(phase.name, sim.schedule(phase, ACTIONS_PER_PHASE));
    sim.phase = '(end)';
    await sim.checkInvariants('at the end');
    sim.checkCoverage(ALWAYS_COVERED);
    assert.ok(sim.visitorSeq >= 200, `only ${sim.visitorSeq} visitors were simulated`);
    assert.ok(sim.model.size >= 60, `only ${sim.model.size} bookings succeeded: the simulation is too thin`);
    assert.ok(sim.stats.byStatus[409] >= 60, 'too few refused bookings: the simulation is too thin');
    assert.ok(sim.stats.byStatus[400] >= 30, 'too few invalid bookings: the simulation is too thin');
  } finally {
    sim.finish();
    console.log(`[simulation-customers] ${sim.summary()}`);
    t.diagnostic(sim.summary());
  }
}

async function burstSimulation(seed, t) {
  const world = await newWorld(`bursts, seed ${seed}`);
  const sim = new Sim({ seed, label: 'bursts', replay: `SIM_BURST_SEED=${seed}`, world });
  const r = sim.rng;
  console.log(`[simulation-customers] burst seed ${seed} (replay: SIM_BURST_SEED=${seed} node --test ${FILE})`);
  const phase = async (name, fn) => {
    sim.phase = name;
    await fn();
    await sim.checkInvariants(`after phase "${name}"`);
  };
  try {
    await sim.init();

    await phase('the four most popular slots are hammered, twice', async () => {
      for (const slot of sim.popular) {
        await sim.act('burst', async () => {
          const first = await sim.burst('identical', 30, { slot });
          sim.expect(first.winners.length === 1, () => `30 people wanted ${slot.service} ${slot.date} ${slot.time}: ${first.winners.length} got it instead of exactly 1`);
        });
      }
      for (const slot of shuffle(r, sim.popular)) {
        await sim.act('burst', async () => {
          const second = await sim.burst('identical', sim.crowd(), { slot });
          sim.expect(second.winners.length === 0, () => `a slot that was already taken was given away again to ${second.winners.length} of a second crowd`);
        });
      }
    });

    await phase('near misses: everybody picks a slightly different minute of the same hour', async () => {
      for (let i = 0; i < 6; i++) {
        await sim.act('burst', async () => {
          const start = r.int(7, 20) * 60 + r.pick([0, 10, 30, 45]);
          const quiet = sim.quietStretch(start, start + 59) ?? { service: r.pick(SERVICES), date: sim.freshDay() };
          const out = await sim.burst('cluster', sim.crowd(), { slot: { ...quiet, time: minutesToTime(start) } });
          sim.expect(out.winners.length === 1, () => `overlapping requests within one free hour: ${out.winners.length} succeeded instead of exactly 1`);
        });
      }
    });

    await phase('one time, three services; ladders of consecutive hours', async () => {
      for (let i = 0; i < 5; i++) await sim.act('burst', () => sim.burst('services', sim.crowd()));
      for (let i = 0; i < 5; i++) await sim.act('burst', () => sim.burst('ladder', sim.crowd()));
    });

    await phase('chains of overlapping requests and pile-ups around midnight', async () => {
      for (let i = 0; i < 5; i++) await sim.act('burst', () => sim.burst('chaotic', sim.crowd()));
      for (let i = 0; i < 5; i++) await sim.act('burst', () => sim.burst('midnight', sim.crowd()));
    });

    await phase('crowds on the nights the clocks change', async () => {
      if (FORWARD_NIGHT) await sim.act('burst', () => sim.burstOnClockNight(true));
      if (BACK_NIGHT) await sim.act('burst', () => sim.burstOnClockNight(false));
      if (FORWARD_NIGHT) await sim.act('burst', () => sim.burstOnClockNight(true));
      if (BACK_NIGHT) await sim.act('burst', () => sim.burstOnClockNight(false));
    });

    // Between the crowds, single visitors do the things that must not depend on a lucky crowd.
    await phase('single visitors between the crowds', async () => {
      for (const action of shuffle(r, ['midnight', 'allServices', 'backToBack', 'lastDay', 'clockChange', 'clockChange', 'tryTaken', 'boundary60'])) {
        await sim.act(action, () => sim[ACTIONS[action]]());
      }
    });

    await phase('a storm of double-clicks: many visitors, each sending their own form twice at the same moment', async () => {
      for (let round = 0; round < 5; round++) {
        await sim.act('doubleClickStorm', async () => {
          const reqs = [];
          const chosen = [];
          const people = r.int(5, 15);
          for (let i = 0; i < people * 20 && chosen.length < people; i++) {
            const slot = sim.randomSlot();
            const start = slotOf(slot.service, slot.date, slot.time);
            if (!sim.isFree(slot) || chosen.some((c) => slotsClash(c, start))) continue;
            chosen.push(start);
            const visitor = sim.newVisitor();
            const body = sim.booking(visitor, slot);
            reqs.push({ visitor, body }, { visitor, body: { ...body } });
          }
          const out = await sim.runBatch(`doubleClickStorm (${chosen.length} visitors x 2 identical requests)`, shuffle(r, reqs));
          sim.stats.bursts += 1;
          sim.expect(out.winners.length === chosen.length, () => `${chosen.length} visitors double-clicked on different free times: ${out.winners.length} appointments were created`);
        });
      }
    });

    await phase('mixed crowds with typos, other slots and refused addresses', async () => {
      for (let i = 0; i < 7; i++) await sim.act('burst', () => sim.burst('mixed', sim.crowd()));
      for (let i = 0; i < 6; i++) await sim.act('nearNow', () => sim.actNearNow());
      for (let i = 0; i < 4; i++) await sim.act('bounce', () => sim.actBounce());
    });

    await phase('the server is restarted with a full calendar', async () => {
      sim.actionName = 'restart';
      const mailsBefore = world.mail.messages.length;
      const storedBefore = sim.model.size;
      await world.restartApp();
      sim.note(`server restarted with ${storedBefore} appointments stored`);
      // The start-up reminder check must not write to anybody: nothing is due, and bookings
      // made less than 24 hours before their start never get a reminder.
      await sleep(750);
      sim.expect(world.mail.messages.length === mailsBefore, () => `${world.mail.messages.length - mailsBefore} email(s) were sent just because the server restarted`,
        () => world.mail.messages.slice(mailsBefore).map((m) => ({ to: m.to, subject: m.subject })));
      // Taken stays taken: a crowd asks for existing slots again.
      await sim.act('burst', async () => {
        const again = shuffle(r, sim.settledEntries()).slice(0, 25).map((e) => {
          const visitor = sim.newVisitor();
          return { visitor, body: sim.booking(visitor, e) };
        });
        const out = await sim.runBatch(`afterRestart (${again.length} requests for times that were taken before the restart)`, again);
        sim.expect(out.winners.length === 0, () => `${out.winners.length} taken slots were given away again after the restart`);
        sim.expect(again.length >= 10, 'test setup: too few stored appointments to ask for again');
      });
      // And free is still free.
      for (let i = 0; i < 5; i++) await sim.act('bookFree', () => sim.actBookFree());
      await sim.act('burst', () => sim.burst('identical', 20, { slot: sim.freeSlot() }));
    });

    sim.phase = '(end)';
    await sim.checkInvariants('at the end');
    sim.checkCoverage(['accepted', 'refused: same time', 'refused: overlap', 'refused: overlap across midnight', 'refused: invalid',
      'accepted: same time, other service', 'accepted: exactly 60 minutes from a neighbour', 'accepted: undeliverable address',
      'burst: exact number of winners verified', 'burst: many wanted it, one got it', ...BURST_TYPES.map((b) => `burst: ${b}`),
      'near now: past refused', 'near now: future accepted or taken', 'last bookable day: 23:59 accepted', ...CLOCK_COVERED,
      ...(FORWARD_NIGHT ? ['burst: clocks forward'] : []), ...(BACK_NIGHT ? ['burst: clocks back'] : [])]);
    assert.ok(sim.stats.bursts >= 40, `only ${sim.stats.bursts} bursts ran`);
    assert.ok(sim.stats.simultaneous >= 700, `only ${sim.stats.simultaneous} simultaneous requests were sent`);
  } finally {
    sim.finish();
    console.log(`[simulation-customers] ${sim.summary()}`);
    t.diagnostic(sim.summary());
  }
}

async function twoServerSimulation(seed, t) {
  const world = await newWorld(`two servers, seed ${seed + 1}`);
  const second = await world.startServer();
  const sim = new Sim({ seed: seed + 1, label: 'two servers', replay: `SIM_BURST_SEED=${seed}`, world, servers: [() => world.app, () => second] });
  const r = sim.rng;
  console.log(`[simulation-customers] two-server seed ${seed + 1} (replay: SIM_BURST_SEED=${seed} node --test ${FILE})`);
  const phase = async (name, fn) => {
    sim.phase = name;
    await fn();
    await sim.checkInvariants(`after phase "${name}"`);
  };
  try {
    await sim.init();

    await phase('what one server books, the other one knows', async () => {
      for (let i = 0; i < 12; i++) {
        await sim.act('crossServer', async () => {
          const slot = sim.freeSlot();
          const here = i % 2;
          const there = 1 - here;
          const first = sim.newVisitor();
          await sim.single(`crossServer (booked on server ${here + 1})`, first, sim.booking(first, slot), { must: 201, server: here });
          const feed = await sim.checkFeed(slot.date, slot.date, there);
          sim.expect(feed.some((e) => e.service === slot.service && e.time === slot.time), `server ${there + 1} does not show a time that was just booked on server ${here + 1}`);
          const late = sim.newVisitor();
          await sim.single(`crossServer (same time on server ${there + 1})`, late, sim.booking(late, slot), { must: 409, server: there });
          const close = sim.newVisitor();
          const near = { service: slot.service, ...fromWallMinutes(wallMinutes(slot.date, slot.time) + r.pick([-59, -30, -1, 1, 30, 59])) };
          await sim.single(`crossServer (overlapping time on server ${there + 1})`, close, sim.booking(close, near), { must: 409, server: there });
        });
      }
    });

    await phase('a double-click whose two requests land on different servers', async () => {
      for (let i = 0; i < 12; i++) {
        await sim.act('splitDoubleClick', async () => {
          const slot = sim.freeSlot();
          const visitor = sim.newVisitor();
          const body = sim.booking(visitor, slot);
          const out = await sim.runBatch('splitDoubleClick (one request per server)', [{ visitor, body, server: 0 }, { visitor, body: { ...body }, server: 1 }]);
          sim.expect(out.winners.length === 1, () => `a double-click split over two servers created ${out.winners.length} appointments instead of 1`);
        });
      }
    });

    await phase('crowds of 10-30 split at random between the two servers', async () => {
      for (const slot of sim.popular) {
        await sim.act('burst', async () => {
          const free = sim.isFree(slot);
          const out = await sim.burst('identical', 30, { slot });
          sim.expect(out.winners.length === (free ? 1 : 0), () => `30 people on two servers wanted one slot: ${out.winners.length} got it`);
        });
      }
      for (let i = 0; i < 14; i++) await sim.act('burst', () => sim.burst(BURST_TYPES[i % BURST_TYPES.length], sim.crowd()));
      if (FORWARD_NIGHT) await sim.act('burst', () => sim.burstOnClockNight(true));
      if (BACK_NIGHT) await sim.act('burst', () => sim.burstOnClockNight(false));
    });

    await phase('ordinary visitors spread over both servers', async () => {
      for (const action of shuffle(r, ['bookFree', 'bookRandom', 'tryTaken', 'boundary60', 'mistake', 'doubleClick', 'allServices', 'backToBack',
        'midnight', 'oddSpelling', 'bounce', 'returning', 'tryTaken', 'bookRandom', 'midnight', 'backToBack', 'doubleClick', 'mistake',
        'lastDay', 'clockChange', 'clockChange'])) {
        await sim.act(action, () => sim[ACTIONS[action]]());
      }
    });

    sim.phase = '(end)';
    await sim.checkInvariants('at the end');
    sim.checkCoverage(['accepted', 'refused: same time', 'refused: overlap', 'refused: overlap across midnight', 'refused: invalid',
      'accepted: same time, other service', 'accepted: exactly 60 minutes from a neighbour', 'accepted: undeliverable address',
      'double-click: one appointment', 'burst: exact number of winners verified', 'burst: many wanted it, one got it',
      'last bookable day: 23:59 accepted', ...CLOCK_COVERED, ...BURST_TYPES.map((b) => `burst: ${b}`)]);
    assert.ok(sim.stats.bursts >= 18, `only ${sim.stats.bursts} bursts ran`);
  } finally {
    sim.finish();
    console.log(`[simulation-customers] ${sim.summary()}`);
    t.diagnostic(sim.summary());
  }
}

async function bookingLimitSimulation(seed, t) {
  // Behind a proxy (TRUST_PROXY), so that every simulated visitor can come from an address of their own.
  const world = await newWorld(`booking limit, seed ${seed + 2}`, { BOOKINGS_PER_HOUR: String(BOOKING_LIMIT), TRUST_PROXY: '1' });
  const sim = new Sim({ seed: seed + 2, label: 'booking limit', replay: `SIM_BURST_SEED=${seed}`, world, bookingLimit: BOOKING_LIMIT });
  const r = sim.rng;
  console.log(`[simulation-customers] booking-limit seed ${seed + 2} (replay: SIM_BURST_SEED=${seed} node --test ${FILE})`);
  const phase = async (name, fn) => {
    sim.phase = name;
    await fn();
    await sim.checkInvariants(`after phase "${name}"`);
  };
  let addresses = 0;
  const newAddress = () => { addresses += 1; return `203.0.113.${addresses}`; };
  const request = (address, slot) => { const visitor = sim.newVisitor(); return { visitor, address, body: sim.booking(visitor, slot) }; };
  const one = (kind, address, slot, must) => { const q = request(address, slot); return sim.single(kind, q.visitor, q.body, { must, address }); };
  // Free times that do not get in each other's way.
  const freeSlots = (count) => {
    const found = [];
    while (found.length < count) {
      const date = sim.freshDay();
      if (found.some((f) => Math.abs(wallMinutes(f.date, '00:00') - wallMinutes(date, '00:00')) <= 1440)) continue;
      for (let hour = 8; hour < 20 && found.length < count; hour += 2) found.push({ service: r.pick(SERVICES), date, time: `${pad2(hour)}:00` });
    }
    return shuffle(r, found);
  };
  try {
    await sim.init();

    await phase('one booking after another, with refused ones in between that must not count', async () => {
      for (let i = 0; i < 4; i++) {
        await sim.act('usedUp', async () => {
          const address = newAddress();
          let taken = null;
          for (let made = 0; made < BOOKING_LIMIT; made++) {
            const slot = sim.freeSlot();
            await one(`usedUp (booking ${made + 1} of ${BOOKING_LIMIT})`, address, slot, 201);
            taken = slot;
            // Taken times and typos, up to more of them than the limit allows bookings.
            for (let k = r.int(1, 3); k > 0; k--) await one('usedUp (a taken time does not count)', address, taken, made + 1 < BOOKING_LIMIT ? 409 : undefined);
            const typo = request(address, sim.freeSlot());
            await sim.single('usedUp (a typo does not count)', typo.visitor, sim.applyMistakes(typo.body).body, { address, must: made + 1 < BOOKING_LIMIT ? 400 : undefined });
          }
          const wanted = sim.freeSlot();
          for (let k = 0; k < 3; k++) await one('usedUp (one more than allowed)', address, wanted, 429);
          await one('usedUp (the refused time is still free for somebody else)', newAddress(), wanted, 201);
        });
      }
    });

    await phase('many different free times at the same moment from one address', async () => {
      for (const earlier of shuffle(r, [0, 1, 3, BOOKING_LIMIT - 1, BOOKING_LIMIT])) {
        await sim.act('limitBurst', async () => {
          const address = newAddress();
          for (let made = 0; made < earlier; made++) await one('limitBurst (booked before)', address, sim.freeSlot(), 201);
          const n = r.int(10, 16);
          const out = await sim.runBatch(`limitBurst (${n} free times at once after ${earlier} bookings)`, freeSlots(n).map((slot) => request(address, slot)));
          sim.expect(out.winners.length === BOOKING_LIMIT - earlier,
            () => `${n} simultaneous requests for free times from an address with ${earlier} bookings: ${out.winners.length} succeeded, expected ${BOOKING_LIMIT - earlier}`);
          sim.expect(out.plans.filter((p) => p.status === 429).length === n - (BOOKING_LIMIT - earlier), 'the others were not all told to come back later');
          await one('limitBurst (and one more afterwards)', address, sim.freeSlot(), 429);
        });
      }
    });

    await phase('one address wants the same time many times over: the refused requests give their places back', async () => {
      for (let i = 0; i < 4; i++) {
        await sim.act('limitSameSlot', async () => {
          const address = newAddress();
          const n = r.int(10, 20);
          const slot = sim.freeSlot();
          const out = await sim.runBatch(`limitSameSlot (${n} requests for one free time from one address)`, Array.from({ length: n }, () => request(address, slot)));
          sim.expect(out.winners.length === 1, () => `${n} requests from one address for one free time: ${out.winners.length} succeeded instead of 1`);
          for (let made = 1; made < BOOKING_LIMIT; made++) await one('limitSameSlot (the other places are still there)', address, sim.freeSlot(), 201);
          await one('limitSameSlot (now they are used up)', address, sim.freeSlot(), 429);
        });
      }
    });

    await phase('many addresses at once: nobody uses up the bookings of somebody else', async () => {
      for (let i = 0; i < 3; i++) {
        await sim.act('limitManyAddresses', async () => {
          const slots = freeSlots(12);
          const reqs = slots.flatMap((slot) => { const q = request(newAddress(), slot); return [q, { ...q, body: { ...q.body } }]; });
          const out = await sim.runBatch('limitManyAddresses (12 addresses, everybody double-clicks)', shuffle(r, reqs));
          sim.expect(out.winners.length === 12, () => `12 visitors from 12 addresses double-clicked on different free times: ${out.winners.length} appointments`);
        });
      }
      await sim.act('limitCrowd', async () => {
        const slot = sim.freeSlot();
        const out = await sim.runBatch('limitCrowd (25 addresses want one time)', Array.from({ length: 25 }, () => request(newAddress(), slot)));
        sim.expect(out.winners.length === 1 && out.plans.every((p) => p.status !== 429), 'a crowd from 25 addresses: exactly one gets the time and nobody is told "too many"');
      });
    });

    await phase('anything goes: eight addresses, free and taken times and typos, alone and at once', async () => {
      const regulars = Array.from({ length: 8 }, newAddress);
      for (let i = 0; i < 30; i++) {
        await sim.act('limitMix', async () => {
          const few = shuffle(r, regulars).slice(0, r.int(1, 3));
          const reqs = Array.from({ length: r.pick([1, 1, 2, 4, 8, 12]) }, () => {
            const taken = r.chance(0.3) && sim.settledEntries().length ? r.pick(sim.settledEntries()) : null;
            const q = request(r.pick(few), taken ?? (r.chance(0.6) ? sim.freeSlot() : sim.randomSlot()));
            return r.chance(0.15) ? { ...q, body: sim.applyMistakes(q.body).body } : q;
          });
          await sim.runBatch(`limitMix (${reqs.length} request(s) from ${few.length} address(es))`, reqs);
        });
      }
    });

    sim.phase = '(end)';
    await sim.checkInvariants('at the end');
    sim.checkCoverage(['accepted', 'refused: same time', 'refused: invalid', 'refused: the address used up its bookings', 'refused: too many at the same moment']);
    assert.ok(Math.max(...sim.bookedFrom.values()) === BOOKING_LIMIT, 'some address made as many bookings as it may');
  } finally {
    sim.finish();
    console.log(`[simulation-customers] ${sim.summary()}`);
    t.diagnostic(sim.summary());
  }
}

// ---------------------------------------------------------------------------
// Everything that talks to a server runs side by side, each test in a world of its own.
// ---------------------------------------------------------------------------
describe('simulated customers', { concurrency: PARALLEL }, () => {
  const LONG = { timeout: 240000 };
  for (const seed of SEEDS) {
    test(`simulation, seed ${seed}: several hundred visitors in ${PHASES.length} phases, checked against the model after every phase`, LONG, (t) => customerSimulation(seed, t));
  }
  for (const seed of BURST_SEEDS) {
    test(`burst-heavy simulation, seed ${seed}: crowds of 10-30 simultaneous requests, then a server restart`, LONG, (t) => burstSimulation(seed, t));
    test(`two server processes on one database, seed ${seed + 1}: crowds split between them still never double-book`, LONG, (t) => twoServerSimulation(seed, t));
    test(`booking limit of ${BOOKING_LIMIT} per hour, seed ${seed + 2}: many visitor addresses, one after another and all at once`, LONG, (t) => bookingLimitSimulation(seed, t));
  }
  test('scripted visitors: overlap, the 60-minute boundary, midnight, services, spellings and a refused address', LONG, scriptedVisitors);
  test('scripted visitors: the last bookable day, the skipped hour and the nights the clocks change', LONG, scriptedClockChanges);
  test('every catalogued mistake, one at a time: 400 naming exactly the wrong field, nothing stored, nothing sent', LONG, everyMistake);
});

test('afterwards: every server process is still alive, healthy, and never reported an unexpected error', async (t) => {
  t.diagnostic(`${totals.simulations} simulations, ${totals.visitors} visitors, ${totals.requests} requests, ${totals.bookings} appointments, `
    + `${totals.emails} confirmation emails, ${totals.assertions} checks`);
  assert.equal(totals.simulations, SEEDS.length + 3 * BURST_SEEDS.length, 'every simulation ran');
  assert.equal(totals.serverErrors, 0, 'no request of any simulation was answered with a 5xx');
  assert.equal(worlds.length, totals.simulations + 3);
  const day = addDays(today(), 80);
  await Promise.all(worlds.map(async (world) => {
    assert.ok(world.app, `the server of "${world.name}" started`);
    assert.equal(world.app.exited(), null, `the server process of "${world.name}" is still running`);
    const health = await client(world.app.baseUrl).get('/api/health');
    assert.equal(health.status, 200);
    assert.deepEqual(health.data, { status: 'ok' });
    for (const app of world.everyApp) {
      const output = app.logs.join('');
      assert.ok(!/Unexpected error|Unhandled|uncaught|Reminder check failed|Booking history|ECONNRESET|MongoServerError/i.test(output),
        `a server process of "${world.name}" logged an unexpected error:\n${output.split('\n').filter((l) => !/Confirmation email for appointment/.test(l)).slice(-30).join('\n')}`);
    }
    // A last visitor can still book, and gets the confirmation.
    const last = await client(world.app.baseUrl).post('/api/appointments', { name: 'Last Visitor', email: 'last.visitor@example.test', service: 'Web Design', date: day, time: '03:33' });
    assert.ok(last.status === 201 || last.status === 409, `the last booking in "${world.name}" was answered with ${last.status}: ${last.text}`);
    if (last.status === 201) assert.ok(world.mail.messages.some((m) => m.to.includes('last.visitor@example.test')), 'the last visitor got a confirmation');
  }));
});
