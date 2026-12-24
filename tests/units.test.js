// Pure unit tests: time.js, validation.js, escapeHtml (email.js), the rate limiter and who it
// counts (auth.js), and the parts of the page scripts that deal with times, the calendars and
// CSV files (run in a pretend page).
//
// No server, no database and no mail are used here. The app's modules are imported into this
// process with the test settings applied first, so a developer's .env file is never read.
import { test, describe } from 'node:test';
import assert from 'node:assert/strict';
import { spawn } from 'node:child_process';
import fs from 'node:fs';
import net from 'node:net';
import path from 'node:path';
import { inspect } from 'node:util';
import vm from 'node:vm';
import mongoose from 'mongoose';
import { applyTestEnv, testEnv, dateInDays, prng, sleep, ROOT, TEST_TIMEZONE } from './helpers/harness.js';

applyTestEnv();
const time = await import('../time.js');
const validation = await import('../validation.js');
const { escapeHtml } = await import('../email.js');
const { createRateLimiter, clientKey } = await import('../auth.js');
const { config, SERVICES, SERVICE_VALUES, APPOINTMENT_MINUTES, MAX_DAYS_AHEAD } = await import('../config.js');

const { isValidDate, normalizeTime, addDays, wallMinutes, zonedToUtc, existsInZone, todayIn, timezoneLabel, formatForPeople } = time;
const { validateBooking, validateAppointmentUpdate, validateContact, isValidId } = validation;

// ---------------------------------------------------------------------------
// Helpers that deliberately do NOT use the code under test
// ---------------------------------------------------------------------------
const MIN = 60000;
const HOUR = 3600000;
const DAY = 86400000;
const show = (v) => inspect(v, { depth: 4, breakLength: Infinity });
const pad2 = (n) => String(n).padStart(2, '0');
const isoDate = (y, m, d) => `${String(y).padStart(4, '0')}-${pad2(m)}-${pad2(d)}`;
const isLeap = (y) => (y % 4 === 0 && y % 100 !== 0) || y % 400 === 0;
const daysInMonth = (y, m) => [31, isLeap(y) ? 29 : 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31][m - 1];

// Days since 1970-01-01 for a calendar date, and back (pure integer arithmetic, no Date).
function daysFromCivil(y, m, d) {
  const yy = m <= 2 ? y - 1 : y;
  const era = Math.floor(yy / 400);
  const yoe = yy - era * 400;
  const doy = Math.floor((153 * (m + (m > 2 ? -3 : 9)) + 2) / 5) + d - 1;
  const doe = yoe * 365 + Math.floor(yoe / 4) - Math.floor(yoe / 100) + doy;
  return era * 146097 + doe - 719468;
}
function civilFromDays(days) {
  const z = days + 719468;
  const era = Math.floor(z / 146097);
  const doe = z - era * 146097;
  const yoe = Math.floor((doe - Math.floor(doe / 1460) + Math.floor(doe / 36524) - Math.floor(doe / 146096)) / 365);
  const doy = doe - (365 * yoe + Math.floor(yoe / 4) - Math.floor(yoe / 100));
  const mp = Math.floor((5 * doy + 2) / 153);
  const d = doy - Math.floor((153 * mp + 2) / 5) + 1;
  const m = mp < 10 ? mp + 3 : mp - 9;
  const y = yoe + era * 400 + (m <= 2 ? 1 : 0);
  return [y, m, d];
}
const FIRST_DAY = daysFromCivil(2000, 1, 1);
const LAST_DAY = daysFromCivil(2100, 12, 31);
const splitDate = (s) => s.split('-').map(Number);
const dayIndex = (s) => daysFromCivil(...splitDate(s));
const dateFromIndex = (i) => isoDate(...civilFromDays(i));

// What the wall clock shows in a zone at an instant (formatted with Intl, en-GB, not via time.js).
const wallFormatters = new Map();
function wallParts(ms, zone) {
  let f = wallFormatters.get(zone);
  if (!f) {
    f = new Intl.DateTimeFormat('en-GB', {
      timeZone: zone, hourCycle: 'h23', year: 'numeric', month: '2-digit', day: '2-digit', hour: '2-digit', minute: '2-digit', second: '2-digit',
    });
    wallFormatters.set(zone, f);
  }
  const p = {};
  for (const part of f.formatToParts(new Date(ms))) if (part.type !== 'literal') p[part.type] = part.value;
  return p;
}
function wallClock(ms, zone) {
  const p = wallParts(ms, zone);
  return { date: `${p.year}-${p.month}-${p.day}`, time: `${p.hour}:${p.minute}` };
}
function offsetMinutes(ms, zone) {
  const p = wallParts(ms, zone);
  return (Date.UTC(+p.year, +p.month - 1, +p.day, +p.hour, +p.minute, +p.second) - Math.floor(ms / 1000) * 1000) / MIN;
}
// The instants at which a zone's wall clock shows date+time: one normally, two in a fall-back
// hour, none inside a spring-forward gap. `candidates` are the two readings around a change.
function instantsShowing(date, hhmm, zone) {
  const [y, mo, d] = splitDate(date);
  const [h, mi] = hhmm.split(':').map(Number);
  const wallMs = Date.UTC(y, mo - 1, d, h, mi);
  const offsets = new Set([offsetMinutes(wallMs - 30 * HOUR, zone), offsetMinutes(wallMs + 30 * HOUR, zone)]);
  const candidates = [...offsets].map((o) => wallMs - o * MIN);
  const valid = candidates.filter((ms) => {
    const w = wallClock(ms, zone);
    return w.date === date && w.time === hhmm;
  });
  return { candidates, valid };
}

const SPEC_ZONES = ['America/Toronto', 'America/Vancouver', 'Europe/London', 'Asia/Kolkata', 'Australia/Sydney', 'UTC'];
const EXTRA_ZONES = ['America/St_Johns', 'America/Sao_Paulo', 'Europe/Berlin', 'Asia/Kathmandu', 'Asia/Tokyo', 'Australia/Lord_Howe', 'Pacific/Auckland', 'Pacific/Chatham', 'Pacific/Kiritimati', 'Pacific/Pago_Pago'];

const NOT_STRINGS = [undefined, null, 0, 1, 42, -1, 3.5, NaN, true, false, [], {}, { $gt: '' }, { $ne: null }, () => 'x', Symbol('x'), new Date(0)];

// ---------------------------------------------------------------------------
describe('test setup', () => {
  test('app modules run with the test settings', () => {
    assert.equal(process.env.NODE_ENV, 'test');
    assert.equal(config.timezone, TEST_TIMEZONE);
    assert.equal(config.mongoUri, 'mongodb://127.0.0.1:1/unused');
    assert.equal(config.email.host, '127.0.0.1');
  });

  test('exactly three services, 60-minute appointments, 365 days ahead', () => {
    assert.deepEqual([...SERVICE_VALUES], ['Web Design', 'Development', 'SEO']);
    assert.deepEqual(SERVICES.map((s) => ({ value: s.value, label: s.label })), [
      { value: 'Web Design', label: 'Web Design' },
      { value: 'Development', label: 'Development' },
      { value: 'SEO', label: 'SEO & Analytics' },
    ]);
    assert.equal(APPOINTMENT_MINUTES, 60);
    assert.equal(MAX_DAYS_AHEAD, 365);
  });

  test('the calendar helpers used by these tests are themselves right', () => {
    assert.equal(daysFromCivil(1970, 1, 1), 0);
    assert.equal(daysFromCivil(2000, 1, 1), 10957);
    assert.equal(daysFromCivil(2000, 3, 1), 11017);
    assert.equal(daysFromCivil(2027, 1, 1), 20819);
    assert.equal(LAST_DAY - FIRST_DAY + 1, 36890); // 101 years, 25 of them leap years
    assert.deepEqual(civilFromDays(0), [1970, 1, 1]);
    assert.deepEqual(civilFromDays(11016), [2000, 2, 29]);
    assert.deepEqual(civilFromDays(LAST_DAY), [2100, 12, 31]);
    for (let i = FIRST_DAY; i <= LAST_DAY; i += 97) assert.equal(daysFromCivil(...civilFromDays(i)), i);
    assert.deepEqual(wallClock(Date.UTC(2027, 0, 15, 15, 0), 'America/Toronto'), { date: '2027-01-15', time: '10:00' });
    assert.equal(offsetMinutes(Date.UTC(2027, 0, 15, 15, 0), 'Asia/Kolkata'), 330);
  });
});

// ===========================================================================
// time.js
// ===========================================================================
describe('time.js: isValidDate', () => {
  test('accepts real calendar dates', () => {
    for (const d of ['2027-01-01', '2027-01-31', '2027-04-30', '2027-06-15', '2027-12-31', '2026-12-23', '2050-07-04', '2000-01-01', '2100-12-31']) {
      assert.equal(isValidDate(d), true, d);
    }
  });

  test('leap years: 29 February exists only in leap years', () => {
    const cases = {
      '2028-02-29': true, '2032-02-29': true, '2096-02-29': true, '2000-02-29': true, '2024-02-29': true,
      '2027-02-29': false, '2026-02-29': false, '2029-02-29': false, '2030-02-29': false,
      '2100-02-29': false, // divisible by 100 but not by 400
      '2028-02-30': false, '2027-02-30': false, '2028-02-31': false,
      '2027-02-28': true, '2028-02-28': true, '2100-02-28': true,
    };
    for (const [d, expected] of Object.entries(cases)) assert.equal(isValidDate(d), expected, d);
  });

  test('year range: 2000 to 2100 inclusive', () => {
    const cases = {
      '1999-12-31': false, '1999-01-01': false, '1999-06-15': false,
      '2000-01-01': true, '2000-12-31': true,
      '2100-01-01': true, '2100-12-31': true,
      '2101-01-01': false, '2101-06-15': false, '2101-12-31': false,
      '1970-01-01': false, '1900-01-01': false, '0000-01-01': false, '0001-01-01': false, '2200-01-01': false, '9999-12-31': false,
    };
    for (const [d, expected] of Object.entries(cases)) assert.equal(isValidDate(d), expected, d);
    for (let y = 1990; y <= 2110; y++) {
      const expected = y >= 2000 && y <= 2100;
      for (const md of ['01-01', '06-15', '12-31']) assert.equal(isValidDate(`${y}-${md}`), expected, `${y}-${md}`);
    }
  });

  test('month and day ranges, every month of a normal year and a leap year', () => {
    for (const y of [2027, 2028]) {
      for (let m = 0; m <= 13; m++) {
        for (let d = 0; d <= 32; d++) {
          const expected = m >= 1 && m <= 12 && d >= 1 && d <= daysInMonth(y, m);
          assert.equal(isValidDate(`${y}-${pad2(m)}-${pad2(d)}`), expected, `${y}-${pad2(m)}-${pad2(d)}`);
        }
      }
    }
    for (const d of ['2027-00-10', '2027-13-01', '2027-01-00', '2027-01-32', '2027-04-31', '2027-06-31', '2027-09-31', '2027-11-31', '2027-99-99', '2027-00-00']) {
      assert.equal(isValidDate(d), false, d);
    }
  });

  test('every one of the 36,890 days from 2000-01-01 to 2100-12-31 is valid', () => {
    let count = 0;
    for (let i = FIRST_DAY; i <= LAST_DAY; i++) {
      const d = dateFromIndex(i);
      if (!isValidDate(d)) assert.fail(`${d} should be valid`);
      count += 1;
    }
    assert.equal(count, 36890);
    assert.equal(isValidDate(dateFromIndex(FIRST_DAY - 1)), false, '1999-12-31');
    assert.equal(isValidDate(dateFromIndex(LAST_DAY + 1)), false, '2101-01-01');
  });

  test('rejects strings of the wrong shape', () => {
    const wrong = [
      '', ' ', 'today', 'tomorrow', 'abc', '2027', '2027-01', '2027-1-1', '2027-01-1', '2027-1-01', '27-01-01', '02027-01-01', '2027-001-01', '2027-01-001',
      '2027/01/01', '2027.01.01', '2027 01 01', '20270101', '01-01-2027', '01/01/2027', '1 Jan 2027', 'January 1, 2027',
      '2027-01-01T00:00', '2027-01-01T00:00:00Z', '2027-01-01 10:00', '2027-01-01Z', '+2027-01-01', '-2027-01-01', '+002027-01-01',
      ' 2027-01-01', '2027-01-01 ', '2027-01-01\n', '\n2027-01-01', '2027-01-01\t', '2027-01-01\r\n', '2027-01-01\u0000',
      '2027-01-0a', '2027-0a-01', 'a027-01-01', '2027-01--1', '2027--1-01', '2027-1.-01', '2027-01-1e', '2027-W01-1', '2027-365',
      '２０２７-０１-０１', '٢٠٢٧-٠١-٠١', '2027‐01‐01', '2027-01-01,2027-01-02', '2027-01-01;', 'NaN-NaN-NaN', 'null', 'undefined', '[object Object]',
    ];
    for (const d of wrong) assert.equal(isValidDate(d), false, show(d));
  });

  test('rejects everything that is not a string, and always answers true or false', () => {
    const notStrings = [...NOT_STRINGS, 20270101, 2027, 1800000000000, ['2027-01-01'], ['2027', '01', '01'], { date: '2027-01-01' }, { toString: () => '2027-01-01' }, new Date('2027-01-01')];
    for (const v of notStrings) assert.strictEqual(isValidDate(v), false, show(v));
    assert.strictEqual(isValidDate(), false);
    assert.strictEqual(isValidDate('2027-01-01'), true);
  });
});

describe('time.js: normalizeTime', () => {
  test('the forms named in the spec all become "HH:MM"', () => {
    const cases = {
      '9:05': '09:05', '09:05': '09:05', '09:05:00': '09:05',
      '0:00': '00:00', '00:00': '00:00', '00:00:00': '00:00',
      '0:05': '00:05', '1:00': '01:00', '7:30': '07:30', '9:59': '09:59', '10:00': '10:00', '12:00': '12:00', '12:30:00': '12:30',
      '13:07': '13:07', '19:45': '19:45', '20:00': '20:00', '23:59': '23:59', '23:59:00': '23:59', '5:00:00': '05:00',
    };
    for (const [input, expected] of Object.entries(cases)) assert.equal(normalizeTime(input), expected, show(input));
  });

  test('every minute of the day in the forms H:MM, HH:MM and HH:MM:00', () => {
    for (let h = 0; h < 24; h++) {
      for (let m = 0; m < 60; m++) {
        const expected = `${pad2(h)}:${pad2(m)}`;
        assert.equal(normalizeTime(`${h}:${pad2(m)}`), expected);
        assert.equal(normalizeTime(expected), expected);
        assert.equal(normalizeTime(`${expected}:00`), expected);
        assert.equal(normalizeTime(normalizeTime(`${h}:${pad2(m)}`)), expected, 'normalising twice changes nothing');
      }
    }
  });

  test('hours 24-99 and minutes 60-99 are not times', () => {
    for (let h = 24; h <= 99; h++) for (const m of ['00', '30', '59']) assert.equal(normalizeTime(`${h}:${m}`), null, `${h}:${m}`);
    for (let m = 60; m <= 99; m++) for (const h of ['0', '9', '09', '12', '23']) assert.equal(normalizeTime(`${h}:${m}`), null, `${h}:${m}`);
    for (const t of ['24:00', '24:00:00', '24:01', '25:00', '29:59', '30:00', '99:99', '23:60', '12:60', '00:60', '09:05:60', '09:05:99']) assert.equal(normalizeTime(t), null, t);
  });

  test('rejects strings that are not a 24-hour time', () => {
    const wrong = [
      '', ' ', ':', '::', '9', '09', '900', '0905', '09050', '9:5', '9:', ':05', '09:', '09:5', '09:050', '009:05', '9:005', '100:00', '1:2:3',
      '9.05', '9-05', '9,05', '9h05', '9 05', '09 : 05', '09: 05', '09 :05',
      '9:05 PM', '9:05PM', '9:05pm', '9:05 am', '09:05 AM', '12:00 noon', 'noon', 'midnight', 'now', 'abc', 'ab:cd', 'NaN:NaN',
      '09:05:', '09:05:0', '09:05:000', '09:05:00:00', '09:05:00:', '-1:00', '-9:05', '+9:05', '1e1:00', '0x9:05', '9:0x5',
      '09:05Z', '09:05z', 'T09:05', '09:05+01:00', '09:05-05:00', '09:05:00Z', '2027-01-01T09:05', '2027-01-01 09:05',
      '１０:００', '٠٩:٠٥', '09：05', '09:05,10:00', '09:05;10:00', '09:05\u0000', '09\n:05',
    ];
    for (const t of wrong) assert.equal(normalizeTime(t), null, show(t));
  });

  test('rejects everything that is not a string', () => {
    const notStrings = [...NOT_STRINGS, 905, 9.05, 900, 1000, ['09:05'], ['09', '05'], { time: '09:05' }, { toString: () => '09:05' }];
    for (const v of notStrings) assert.strictEqual(normalizeTime(v), null, show(v));
    assert.strictEqual(normalizeTime(), null);
  });

  test('looser forms are either refused or stored as plain "HH:MM", never anything else', () => {
    // The spec does not say whether these are accepted; whichever it is, the result must be clean.
    for (const t of [' 09:05', '09:05 ', '  9:05  ', '09:05\n', '\t09:05', '09:05:30', '09:05:59', '09:05:00.000', '09:05:00.5']) {
      const out = normalizeTime(t);
      assert.ok(out === null || out === '09:05', `${show(t)} -> ${show(out)}`);
    }
  });
});

describe('time.js: addDays', () => {
  test('month, year and leap-day boundaries, forwards and backwards', () => {
    const cases = [
      ['2027-01-15', 0, '2027-01-15'], ['2027-01-15', 1, '2027-01-16'], ['2027-01-15', -1, '2027-01-14'],
      ['2027-01-31', 1, '2027-02-01'], ['2027-02-01', -1, '2027-01-31'],
      ['2027-02-28', 1, '2027-03-01'], ['2027-03-01', -1, '2027-02-28'],
      ['2028-02-28', 1, '2028-02-29'], ['2028-02-29', 1, '2028-03-01'], ['2028-03-01', -1, '2028-02-29'], ['2028-02-28', 2, '2028-03-01'],
      ['2027-04-30', 1, '2027-05-01'], ['2027-05-01', -1, '2027-04-30'], ['2027-06-30', 1, '2027-07-01'], ['2027-07-31', 1, '2027-08-01'],
      ['2027-08-31', 1, '2027-09-01'], ['2027-09-30', 1, '2027-10-01'], ['2027-10-31', 1, '2027-11-01'], ['2027-11-30', 1, '2027-12-01'],
      ['2027-12-31', 1, '2028-01-01'], ['2028-01-01', -1, '2027-12-31'], ['2026-12-31', 1, '2027-01-01'], ['2027-01-01', -1, '2026-12-31'],
      ['2027-01-01', 365, '2028-01-01'], ['2028-01-01', 366, '2029-01-01'], ['2028-01-01', 365, '2028-12-31'],
      ['2026-12-23', 365, '2027-12-23'], ['2027-06-15', -365, '2026-06-15'], ['2028-06-15', -366, '2027-06-15'],
      ['2027-03-01', 365, '2028-02-29'], ['2028-02-29', 365, '2029-02-28'], ['2028-02-29', -366, '2027-02-28'],
      ['2027-01-01', 31, '2027-02-01'], ['2027-01-01', -31, '2026-12-01'], ['2027-01-15', 7, '2027-01-22'], ['2027-01-15', -15, '2026-12-31'],
      ['2027-01-15', 2, '2027-01-17'], ['2027-01-15', -31, '2026-12-15'], ['2027-01-15', 366, '2028-01-16'],
      // days on which clocks change in the business timezone are ordinary calendar days
      ['2027-03-13', 1, '2027-03-14'], ['2027-03-14', 1, '2027-03-15'], ['2027-03-15', -1, '2027-03-14'], ['2027-03-13', 2, '2027-03-15'],
      ['2027-11-06', 1, '2027-11-07'], ['2027-11-07', 1, '2027-11-08'], ['2027-11-08', -1, '2027-11-07'], ['2027-11-06', 2, '2027-11-08'],
      // century years
      ['2000-02-28', 1, '2000-02-29'], ['2000-02-29', 1, '2000-03-01'], ['2100-02-28', 1, '2100-03-01'], ['2100-03-01', -1, '2100-02-28'],
      ['2099-12-31', 1, '2100-01-01'], ['2000-01-01', 36889, '2100-12-31'], ['2100-12-31', -36889, '2000-01-01'],
      ['2027-01-01', 1000, '2029-09-27'], ['2027-01-01', -1000, '2024-04-06'],
    ];
    for (const [from, days, expected] of cases) assert.equal(addDays(from, days), expected, `addDays(${from}, ${days})`);
  });

  test('800 random dates and offsets agree with independent calendar arithmetic', () => {
    const rand = prng(11);
    for (let i = 0; i < 800; i++) {
      const start = rand.int(FIRST_DAY + 900, LAST_DAY - 900);
      const days = rand.int(-800, 800);
      const from = dateFromIndex(start);
      const got = addDays(from, days);
      assert.equal(got, dateFromIndex(start + days), `addDays(${from}, ${days})`);
      assert.equal(isValidDate(got), true, got);
      assert.equal(addDays(got, -days), from, `there and back from ${from} by ${days}`);
    }
  });

  test('walking a whole leap year one day at a time visits every date once, in order', () => {
    let d = '2027-12-31';
    for (let i = daysFromCivil(2028, 1, 1); i <= daysFromCivil(2028, 12, 31); i++) {
      d = addDays(d, 1);
      assert.equal(d, dateFromIndex(i));
    }
    assert.equal(addDays(d, 1), '2029-01-01');
  });
});

describe('time.js: wallMinutes', () => {
  const diff = (a, b) => wallMinutes(...b) - wallMinutes(...a);

  test('differences inside a day, across midnight, month ends, leap days and year ends', () => {
    const cases = [
      [['2027-01-15', '09:00'], ['2027-01-15', '10:00'], 60],
      [['2027-01-15', '09:00'], ['2027-01-15', '09:00'], 0],
      [['2027-01-15', '09:00'], ['2027-01-15', '09:59'], 59],
      [['2027-01-15', '09:00'], ['2027-01-15', '10:01'], 61],
      [['2027-01-15', '10:00'], ['2027-01-15', '09:00'], -60],
      [['2027-01-15', '00:00'], ['2027-01-15', '23:59'], 1439],
      [['2027-01-15', '00:00'], ['2027-01-16', '00:00'], 1440],
      // across midnight
      [['2027-01-15', '23:45'], ['2027-01-16', '00:15'], 30],
      [['2027-01-15', '23:30'], ['2027-01-16', '00:29'], 59],
      [['2027-01-15', '23:30'], ['2027-01-16', '00:30'], 60],
      [['2027-01-15', '23:59'], ['2027-01-16', '00:00'], 1],
      [['2027-01-16', '00:15'], ['2027-01-15', '23:45'], -30],
      // month ends
      [['2027-01-31', '23:30'], ['2027-02-01', '00:10'], 40],
      [['2027-02-28', '23:00'], ['2027-03-01', '00:00'], 60],
      [['2027-04-30', '23:59'], ['2027-05-01', '00:58'], 59],
      [['2027-06-30', '23:20'], ['2027-07-01', '00:20'], 60],
      // leap day
      [['2028-02-28', '23:00'], ['2028-02-29', '00:00'], 60],
      [['2028-02-29', '23:30'], ['2028-03-01', '00:15'], 45],
      [['2028-02-28', '23:00'], ['2028-03-01', '00:00'], 1500],
      [['2027-02-28', '12:00'], ['2027-03-01', '12:00'], 1440],
      [['2028-02-28', '12:00'], ['2028-03-01', '12:00'], 2880],
      // year ends
      [['2027-12-31', '23:20'], ['2028-01-01', '00:10'], 50],
      [['2026-12-31', '23:59'], ['2027-01-01', '00:00'], 1],
      [['2027-01-01', '00:00'], ['2028-01-01', '00:00'], 365 * 1440],
      [['2028-01-01', '00:00'], ['2029-01-01', '00:00'], 366 * 1440],
      // wall clock only: days when the clocks change count like any other day
      [['2027-03-14', '01:00'], ['2027-03-14', '03:00'], 120],
      [['2027-03-13', '23:30'], ['2027-03-14', '00:30'], 60],
      [['2027-11-07', '00:30'], ['2027-11-07', '02:30'], 120],
      [['2027-11-06', '12:00'], ['2027-11-08', '12:00'], 2880],
      // the whole supported range
      [['2000-01-01', '00:00'], ['2100-12-31', '23:59'], 36890 * 1440 - 1],
    ];
    for (const [a, b, expected] of cases) assert.equal(diff(a, b), expected, `${a.join(' ')} -> ${b.join(' ')}`);
  });

  test('the same moment written in different time forms gives the same number', () => {
    const base = wallMinutes('2027-01-15', '09:05');
    assert.equal(Number.isInteger(base), true);
    for (const t of ['9:05', '09:05', '09:05:00']) assert.equal(wallMinutes('2027-01-15', t), base, t);
    assert.equal(wallMinutes('2027-01-15', '0:00'), wallMinutes('2027-01-15', '00:00'));
  });

  test('null for unusable dates or times', () => {
    const junk = [
      ['2027-02-29', '10:00'], ['2027-13-01', '10:00'], ['2027-1-1', '10:00'], ['', '10:00'], ['today', '10:00'], ['1999-12-31', '10:00'], ['2101-01-01', '10:00'],
      ['2027-01-15', '24:00'], ['2027-01-15', '23:60'], ['2027-01-15', ''], ['2027-01-15', '10'], ['2027-01-15', 'noon'], ['2027-01-15', '10:00 PM'],
      ['', ''], ['x', 'y'], ['10:00', '2027-01-15'],
      [null, '10:00'], ['2027-01-15', null], [undefined, undefined], [null, null], [20270115, '10:00'], ['2027-01-15', 1000], ['2027-01-15', 600],
      [['2027-01-15'], '10:00'], ['2027-01-15', ['10:00']], [{}, {}], [new Date(), '10:00'], [true, true],
    ];
    for (const [d, t] of junk) assert.strictEqual(wallMinutes(d, t), null, `${show(d)} ${show(t)}`);
    assert.strictEqual(wallMinutes(), null);
    assert.strictEqual(wallMinutes('2027-01-15'), null);
  });

  test('600 random pairs agree with independent arithmetic and order the same way as the clock', () => {
    const rand = prng(12);
    for (let i = 0; i < 600; i++) {
      const dayA = rand.int(FIRST_DAY, LAST_DAY);
      const dayB = rand.chance(0.5) ? dayA + rand.int(-2, 2) : rand.int(FIRST_DAY, LAST_DAY);
      if (dayB < FIRST_DAY || dayB > LAST_DAY) continue;
      const [ha, ma, hb, mb] = [rand.int(0, 23), rand.int(0, 59), rand.int(0, 23), rand.int(0, 59)];
      const a = [dateFromIndex(dayA), `${pad2(ha)}:${pad2(ma)}`];
      const b = [dateFromIndex(dayB), `${rand.chance(0.5) ? hb : pad2(hb)}:${pad2(mb)}`];
      const expected = (dayB - dayA) * 1440 + (hb * 60 + mb) - (ha * 60 + ma);
      assert.equal(diff(a, b), expected, `${a.join(' ')} -> ${b.join(' ')}`);
      assert.equal(Number.isInteger(wallMinutes(...a)), true);
    }
  });
});

describe('time.js: zonedToUtc', () => {
  // Expected instants worked out by hand from each zone's rules (and cross-checked by brute force):
  //   Toronto   UTC-5, UTC-4 from the 2nd Sunday of March 02:00 to the 1st Sunday of November 02:00
  //   Vancouver UTC-8, UTC-7 between the same local changes
  //   London    UTC+0, UTC+1 from the last Sunday of March 01:00 UTC to the last Sunday of October 01:00 UTC
  //   Kolkata   UTC+5:30 all year
  //   Sydney    UTC+10, UTC+11 from the 1st Sunday of October 02:00 to the 1st Sunday of April 03:00
  const EXACT = [
    // ordinary days
    ['America/Toronto', '2027-01-15', '10:00', '2027-01-15T15:00:00.000Z'],
    ['America/Toronto', '2027-07-15', '10:00', '2027-07-15T14:00:00.000Z'],
    ['America/Toronto', '2027-01-01', '00:00', '2027-01-01T05:00:00.000Z'],
    ['America/Toronto', '2027-12-31', '23:59', '2028-01-01T04:59:00.000Z'],
    ['America/Toronto', '2026-12-26', '14:30', '2026-12-26T19:30:00.000Z'],
    ['America/Toronto', '2028-02-29', '12:00', '2028-02-29T17:00:00.000Z'],
    ['America/Toronto', '2000-01-01', '00:00', '2000-01-01T05:00:00.000Z'],
    ['America/Toronto', '2100-12-31', '23:59', '2101-01-01T04:59:00.000Z'],
    // Toronto, clocks go forward on 2027-03-14 (02:00 -> 03:00, at 07:00 UTC)
    ['America/Toronto', '2027-03-13', '23:30', '2027-03-14T04:30:00.000Z'],
    ['America/Toronto', '2027-03-14', '00:00', '2027-03-14T05:00:00.000Z'],
    ['America/Toronto', '2027-03-14', '01:59', '2027-03-14T06:59:00.000Z'],
    ['America/Toronto', '2027-03-14', '03:00', '2027-03-14T07:00:00.000Z'],
    ['America/Toronto', '2027-03-14', '03:30', '2027-03-14T07:30:00.000Z'],
    ['America/Toronto', '2027-03-14', '12:00', '2027-03-14T16:00:00.000Z'],
    ['America/Toronto', '2027-03-14', '23:59', '2027-03-15T03:59:00.000Z'],
    ['America/Toronto', '2027-03-15', '01:30', '2027-03-15T05:30:00.000Z'],
    // Toronto, clocks go back on 2027-11-07 (02:00 -> 01:00, at 06:00 UTC)
    ['America/Toronto', '2027-11-06', '23:30', '2027-11-07T03:30:00.000Z'],
    ['America/Toronto', '2027-11-07', '00:30', '2027-11-07T04:30:00.000Z'],
    ['America/Toronto', '2027-11-07', '00:59', '2027-11-07T04:59:00.000Z'],
    ['America/Toronto', '2027-11-07', '02:00', '2027-11-07T07:00:00.000Z'],
    ['America/Toronto', '2027-11-07', '02:30', '2027-11-07T07:30:00.000Z'],
    ['America/Toronto', '2027-11-07', '12:00', '2027-11-07T17:00:00.000Z'],
    ['America/Toronto', '2027-11-07', '23:59', '2027-11-08T04:59:00.000Z'],
    // Toronto, other years (including the pre-2007 rules: first Sunday of April)
    ['America/Toronto', '2028-03-12', '03:00', '2028-03-12T07:00:00.000Z'],
    ['America/Toronto', '2028-11-05', '02:00', '2028-11-05T07:00:00.000Z'],
    ['America/Toronto', '2025-03-09', '03:30', '2025-03-09T07:30:00.000Z'],
    ['America/Toronto', '2025-11-02', '02:30', '2025-11-02T07:30:00.000Z'],
    ['America/Toronto', '2024-03-10', '01:30', '2024-03-10T06:30:00.000Z'],
    ['America/Toronto', '2006-03-15', '12:00', '2006-03-15T17:00:00.000Z'],
    ['America/Toronto', '2006-04-02', '03:30', '2006-04-02T07:30:00.000Z'],
    // Vancouver (2025: forward on 03-09 at 10:00 UTC, back on 11-02 at 09:00 UTC)
    ['America/Vancouver', '2025-01-15', '10:00', '2025-01-15T18:00:00.000Z'],
    ['America/Vancouver', '2025-07-15', '10:00', '2025-07-15T17:00:00.000Z'],
    ['America/Vancouver', '2025-03-09', '01:59', '2025-03-09T09:59:00.000Z'],
    ['America/Vancouver', '2025-03-09', '03:00', '2025-03-09T10:00:00.000Z'],
    ['America/Vancouver', '2025-03-09', '03:30', '2025-03-09T10:30:00.000Z'],
    ['America/Vancouver', '2025-11-02', '00:30', '2025-11-02T07:30:00.000Z'],
    ['America/Vancouver', '2025-11-02', '02:00', '2025-11-02T10:00:00.000Z'],
    ['America/Vancouver', '2025-11-02', '02:30', '2025-11-02T10:30:00.000Z'],
    ['America/Vancouver', '2025-12-31', '23:59', '2026-01-01T07:59:00.000Z'],
    // London (2027: forward on 03-28 at 01:00 UTC, back on 10-31 at 01:00 UTC)
    ['Europe/London', '2027-01-15', '10:00', '2027-01-15T10:00:00.000Z'],
    ['Europe/London', '2027-07-15', '10:00', '2027-07-15T09:00:00.000Z'],
    ['Europe/London', '2027-07-01', '00:30', '2027-06-30T23:30:00.000Z'],
    ['Europe/London', '2027-03-28', '00:30', '2027-03-28T00:30:00.000Z'],
    ['Europe/London', '2027-03-28', '00:59', '2027-03-28T00:59:00.000Z'],
    ['Europe/London', '2027-03-28', '02:00', '2027-03-28T01:00:00.000Z'],
    ['Europe/London', '2027-03-28', '02:30', '2027-03-28T01:30:00.000Z'],
    ['Europe/London', '2027-03-28', '12:00', '2027-03-28T11:00:00.000Z'],
    ['Europe/London', '2027-10-31', '00:30', '2027-10-30T23:30:00.000Z'],
    ['Europe/London', '2027-10-31', '00:59', '2027-10-30T23:59:00.000Z'],
    ['Europe/London', '2027-10-31', '02:00', '2027-10-31T02:00:00.000Z'],
    ['Europe/London', '2027-10-31', '02:30', '2027-10-31T02:30:00.000Z'],
    ['Europe/London', '2027-10-31', '12:00', '2027-10-31T12:00:00.000Z'],
    // Kolkata (no daylight saving)
    ['Asia/Kolkata', '2027-01-15', '10:00', '2027-01-15T04:30:00.000Z'],
    ['Asia/Kolkata', '2027-07-15', '10:00', '2027-07-15T04:30:00.000Z'],
    ['Asia/Kolkata', '2027-01-01', '00:00', '2026-12-31T18:30:00.000Z'],
    ['Asia/Kolkata', '2027-03-14', '02:30', '2027-03-13T21:00:00.000Z'],
    ['Asia/Kolkata', '2027-11-07', '01:30', '2027-11-06T20:00:00.000Z'],
    ['Asia/Kolkata', '2027-12-31', '23:59', '2027-12-31T18:29:00.000Z'],
    ['Asia/Kolkata', '2028-02-29', '05:30', '2028-02-29T00:00:00.000Z'],
    ['Asia/Kolkata', '2028-02-29', '05:29', '2028-02-28T23:59:00.000Z'],
    // Sydney (2027: back on 04-04 03:00 -> 02:00 at 04-03 16:00 UTC, forward on 10-03 02:00 -> 03:00 at 10-02 16:00 UTC)
    ['Australia/Sydney', '2027-01-15', '10:00', '2027-01-14T23:00:00.000Z'],
    ['Australia/Sydney', '2027-07-15', '10:00', '2027-07-15T00:00:00.000Z'],
    ['Australia/Sydney', '2028-01-01', '00:00', '2027-12-31T13:00:00.000Z'],
    ['Australia/Sydney', '2027-04-04', '01:30', '2027-04-03T14:30:00.000Z'],
    ['Australia/Sydney', '2027-04-04', '01:59', '2027-04-03T14:59:00.000Z'],
    ['Australia/Sydney', '2027-04-04', '03:00', '2027-04-03T17:00:00.000Z'],
    ['Australia/Sydney', '2027-04-04', '03:30', '2027-04-03T17:30:00.000Z'],
    ['Australia/Sydney', '2027-04-04', '12:00', '2027-04-04T02:00:00.000Z'],
    ['Australia/Sydney', '2027-10-03', '01:30', '2027-10-02T15:30:00.000Z'],
    ['Australia/Sydney', '2027-10-03', '01:59', '2027-10-02T15:59:00.000Z'],
    ['Australia/Sydney', '2027-10-03', '03:00', '2027-10-02T16:00:00.000Z'],
    ['Australia/Sydney', '2027-10-03', '03:30', '2027-10-02T16:30:00.000Z'],
    ['Australia/Sydney', '2027-10-03', '12:00', '2027-10-03T01:00:00.000Z'],
    // UTC: no offset, no changes, including on other zones' change days
    ['UTC', '2027-01-15', '10:00', '2027-01-15T10:00:00.000Z'],
    ['UTC', '2027-03-14', '02:30', '2027-03-14T02:30:00.000Z'],
    ['UTC', '2027-11-07', '01:30', '2027-11-07T01:30:00.000Z'],
    ['UTC', '2028-02-29', '23:59', '2028-02-29T23:59:00.000Z'],
    ['UTC', '2000-01-01', '00:00', '2000-01-01T00:00:00.000Z'],
    ['UTC', '2100-12-31', '23:59', '2100-12-31T23:59:00.000Z'],
  ];

  for (const zone of SPEC_ZONES) {
    test(`${zone}: hard-coded instants on normal days and on clock-change days`, () => {
      const rows = EXACT.filter((r) => r[0] === zone);
      assert.ok(rows.length >= 6);
      for (const [z, date, hhmm, expected] of rows) {
        const got = zonedToUtc(date, hhmm, z);
        assert.ok(got instanceof Date, `${z} ${date} ${hhmm} should give a Date`);
        assert.equal(got.toISOString(), expected, `${z} ${date} ${hhmm}`);
      }
    });
  }

  test('the three time forms give the same instant', () => {
    for (const zone of SPEC_ZONES) {
      const expected = zonedToUtc('2027-06-01', '09:05', zone).getTime();
      assert.equal(zonedToUtc('2027-06-01', '9:05', zone).getTime(), expected, zone);
      assert.equal(zonedToUtc('2027-06-01', '09:05:00', zone).getTime(), expected, zone);
    }
  });

  test('one minute later on the clock is one minute later in time on ordinary days', () => {
    for (const zone of SPEC_ZONES) {
      let previous = zonedToUtc('2027-06-01', '00:00', zone).getTime();
      for (let m = 1; m < 1440; m++) {
        const now = zonedToUtc('2027-06-01', `${pad2(Math.floor(m / 60))}:${pad2(m % 60)}`, zone).getTime();
        if (now - previous !== MIN) assert.fail(`${zone} minute ${m}: step of ${now - previous} ms`);
        previous = now;
      }
      assert.equal(zonedToUtc('2027-06-02', '00:00', zone).getTime() - previous, MIN, `${zone} midnight`);
    }
  });

  test('a time that happens twice when clocks go back resolves to one of its two real instants', () => {
    const AMBIGUOUS = [
      ['America/Toronto', '2027-11-07', '01:00', ['2027-11-07T05:00:00.000Z', '2027-11-07T06:00:00.000Z']],
      ['America/Toronto', '2027-11-07', '01:30', ['2027-11-07T05:30:00.000Z', '2027-11-07T06:30:00.000Z']],
      ['America/Toronto', '2027-11-07', '01:59', ['2027-11-07T05:59:00.000Z', '2027-11-07T06:59:00.000Z']],
      ['America/Vancouver', '2025-11-02', '01:30', ['2025-11-02T08:30:00.000Z', '2025-11-02T09:30:00.000Z']],
      ['Europe/London', '2027-10-31', '01:00', ['2027-10-31T00:00:00.000Z', '2027-10-31T01:00:00.000Z']],
      ['Europe/London', '2027-10-31', '01:30', ['2027-10-31T00:30:00.000Z', '2027-10-31T01:30:00.000Z']],
      ['Australia/Sydney', '2027-04-04', '02:00', ['2027-04-03T15:00:00.000Z', '2027-04-03T16:00:00.000Z']],
      ['Australia/Sydney', '2027-04-04', '02:30', ['2027-04-03T15:30:00.000Z', '2027-04-03T16:30:00.000Z']],
    ];
    for (const [zone, date, hhmm, either] of AMBIGUOUS) {
      const got = zonedToUtc(date, hhmm, zone).toISOString();
      assert.ok(either.includes(got), `${zone} ${date} ${hhmm}: got ${got}, expected one of ${either.join(' / ')}`);
      assert.equal(zonedToUtc(date, hhmm, zone).toISOString(), got, 'same answer every time');
    }
  });

  test('a time skipped when clocks go forward still gives a real instant next to the gap', () => {
    // The spec leaves the exact choice open; the two sensible readings are the clock time taken
    // with the offset from before the change or with the offset from after it.
    const GAPS = [
      ['America/Toronto', '2027-03-14', '02:00', ['2027-03-14T07:00:00.000Z', '2027-03-14T06:00:00.000Z']],
      ['America/Toronto', '2027-03-14', '02:30', ['2027-03-14T07:30:00.000Z', '2027-03-14T06:30:00.000Z']],
      ['America/Toronto', '2027-03-14', '02:59', ['2027-03-14T07:59:00.000Z', '2027-03-14T06:59:00.000Z']],
      ['America/Vancouver', '2025-03-09', '02:30', ['2025-03-09T10:30:00.000Z', '2025-03-09T09:30:00.000Z']],
      ['Europe/London', '2027-03-28', '01:30', ['2027-03-28T01:30:00.000Z', '2027-03-28T00:30:00.000Z']],
      ['Australia/Sydney', '2027-10-03', '02:30', ['2027-10-02T16:30:00.000Z', '2027-10-02T15:30:00.000Z']],
    ];
    for (const [zone, date, hhmm, either] of GAPS) {
      const got = zonedToUtc(date, hhmm, zone);
      assert.ok(got instanceof Date && !Number.isNaN(got.getTime()), `${zone} ${date} ${hhmm} should give a usable Date`);
      assert.ok(either.includes(got.toISOString()), `${zone} ${date} ${hhmm}: got ${got.toISOString()}, expected one of ${either.join(' / ')}`);
    }
  });

  test('null for unusable dates or times', () => {
    const junk = [
      ['2027-02-29', '10:00'], ['2027-13-01', '10:00'], ['2027-1-1', '10:00'], ['', '10:00'], ['today', '10:00'], ['1999-12-31', '10:00'], ['2101-01-01', '10:00'],
      ['2027-01-15', '24:00'], ['2027-01-15', '23:60'], ['2027-01-15', ''], ['2027-01-15', '10'], ['2027-01-15', 'noon'],
      [null, '10:00'], ['2027-01-15', null], [undefined, undefined], [20270115, '10:00'], ['2027-01-15', 1000], [['2027-01-15'], '10:00'], ['2027-01-15', ['10:00']], [{}, {}],
    ];
    for (const zone of ['America/Toronto', 'UTC']) {
      for (const [d, t] of junk) assert.strictEqual(zonedToUtc(d, t, zone), null, `${show(d)} ${show(t)} ${zone}`);
    }
  });

  test('2,400 random date/time/zone triples show the same wall clock when formatted back with Intl', () => {
    const rand = prng(20261223);
    const zones = [...SPEC_ZONES, ...EXTRA_ZONES];
    // Days around clock changes (found by scanning with Intl), so the edges are well covered.
    const changeDays = new Map();
    for (const zone of zones) {
      const days = [];
      for (let i = daysFromCivil(2025, 1, 1); i < daysFromCivil(2030, 1, 1); i++) {
        if (offsetMinutes(i * DAY + 12 * HOUR, zone) !== offsetMinutes((i + 1) * DAY + 12 * HOUR, zone)) days.push(i, i + 1);
      }
      changeDays.set(zone, days);
    }
    assert.ok(changeDays.get('America/Toronto').length >= 10, 'found Toronto clock changes');
    assert.equal(changeDays.get('Asia/Kolkata').length, 0);

    const failures = [];
    let normal = 0;
    let twice = 0;
    let gaps = 0;
    for (let i = 0; i < 2400; i++) {
      const zone = i < SPEC_ZONES.length * 300 ? SPEC_ZONES[i % SPEC_ZONES.length] : rand.pick(zones);
      const near = changeDays.get(zone);
      let day;
      let hour;
      if (near.length && rand.chance(0.35)) {
        day = rand.pick(near) + rand.int(-1, 1);
        hour = rand.int(0, 4);
      } else {
        day = rand.int(FIRST_DAY, LAST_DAY);
        hour = rand.int(0, 23);
      }
      const date = dateFromIndex(day);
      const hhmm = `${pad2(hour)}:${pad2(rand.int(0, 59))}`;
      const written = rand.pick([hhmm, hhmm, `${hhmm}:00`, hhmm.replace(/^0/, '')]);
      const got = zonedToUtc(date, written, zone);
      const label = `${zone} ${date} ${written}`;
      if (!(got instanceof Date) || Number.isNaN(got.getTime())) {
        failures.push(`${label}: not a usable Date (${show(got)})`);
        continue;
      }
      if (got.getTime() % MIN !== 0) failures.push(`${label}: not on a whole minute (${got.toISOString()})`);
      const { candidates, valid } = instantsShowing(date, hhmm, zone);
      if (valid.length === 0) {
        gaps += 1; // inside a spring-forward gap: any reading next to the gap is acceptable
        if (!candidates.includes(got.getTime())) failures.push(`${label}: in a gap, got ${got.toISOString()}`);
        continue;
      }
      if (valid.length === 2) twice += 1; else normal += 1;
      const back = wallClock(got.getTime(), zone);
      if (back.date !== date || back.time !== hhmm) failures.push(`${label}: got ${got.toISOString()} which shows ${back.date} ${back.time}`);
      else if (!valid.includes(got.getTime())) failures.push(`${label}: got ${got.toISOString()}, not one of ${valid.map((v) => new Date(v).toISOString()).join(' / ')}`);
    }
    assert.deepEqual(failures.slice(0, 15), [], `${failures.length} of 2400 conversions are wrong`);
    assert.ok(normal >= 2000, `ordinary times checked: ${normal}`);
    assert.ok(twice >= 5, `fall-back times checked: ${twice}`);
    assert.ok(gaps >= 5, `spring-forward gaps met: ${gaps}`);
  });
});

describe('time.js: existsInZone', () => {
  const minutesOfDay = Array.from({ length: 1440 }, (_, m) => `${pad2(Math.floor(m / 60))}:${pad2(m % 60)}`);

  // [zone, date, first skipped minute, first minute after the gap]
  const GAPS = [
    ['America/Toronto', '2027-03-14', '02:00', '03:00'],
    ['America/Toronto', '2028-03-12', '02:00', '03:00'],
    ['America/Toronto', '2006-04-02', '02:00', '03:00'], // the rule before 2007
    ['America/Vancouver', '2025-03-09', '02:00', '03:00'],
    ['Europe/London', '2027-03-28', '01:00', '02:00'],
    ['Europe/Berlin', '2027-03-28', '02:00', '03:00'],
    ['Australia/Sydney', '2027-10-03', '02:00', '03:00'],
    ['Pacific/Auckland', '2027-09-26', '02:00', '03:00'],
    ['Australia/Lord_Howe', '2027-10-03', '02:00', '02:30'], // half an hour
    ['America/St_Johns', '2010-03-14', '00:01', '01:01'], // St John's used to change at 00:01
    ['America/Sao_Paulo', '2018-11-04', '00:00', '01:00'], // a day without a midnight
  ];
  for (const [zone, date, from, to] of GAPS) {
    test(`${zone} on ${date}: exactly the times from ${from} up to ${to} do not exist`, () => {
      const missing = minutesOfDay.filter((hhmm) => existsInZone(date, hhmm, zone) === false);
      assert.deepEqual(missing, minutesOfDay.filter((hhmm) => hhmm >= from && hhmm < to));
      for (const hhmm of minutesOfDay) assert.equal(typeof existsInZone(date, hhmm, zone), 'boolean');
      // the days next to it are complete
      for (const near of [dateFromIndex(dayIndex(date) - 1), dateFromIndex(dayIndex(date) + 1)]) {
        assert.deepEqual(minutesOfDay.filter((hhmm) => !existsInZone(near, hhmm, zone)), [], near);
      }
    });
  }

  test('a time that happens twice when the clocks go back does exist', () => {
    for (const [zone, date] of [['America/Toronto', '2027-11-07'], ['America/Vancouver', '2025-11-02'], ['Europe/London', '2027-10-31'], ['Australia/Sydney', '2027-04-04'], ['Australia/Lord_Howe', '2027-04-04']]) {
      assert.deepEqual(minutesOfDay.filter((hhmm) => !existsInZone(date, hhmm, zone)), [], `${zone} ${date}`);
    }
  });

  test('zones without daylight saving never skip a time, whatever happens elsewhere that night', () => {
    for (const zone of ['UTC', 'Asia/Kolkata', 'Asia/Tokyo', 'Pacific/Kiritimati']) {
      for (const date of ['2027-03-14', '2027-03-28', '2027-10-03']) {
        assert.deepEqual(minutesOfDay.filter((hhmm) => !existsInZone(date, hhmm, zone)), [], `${zone} ${date}`);
      }
    }
  });

  test('a whole day that a country skipped (Samoa, 30 December 2011) does not exist', () => {
    assert.deepEqual(minutesOfDay.filter((hhmm) => existsInZone('2011-12-30', hhmm, 'Pacific/Apia')), []);
    for (const date of ['2011-12-29', '2011-12-31']) assert.deepEqual(minutesOfDay.filter((hhmm) => !existsInZone(date, hhmm, 'Pacific/Apia')), [], date);
  });

  test('the accepted ways to write a time give the same answer', () => {
    for (const t of ['2:30', '02:30', '02:30:00']) assert.equal(existsInZone('2027-03-14', t, 'America/Toronto'), false, t);
    for (const t of ['3:30', '03:30', '03:30:00']) assert.equal(existsInZone('2027-03-14', t, 'America/Toronto'), true, t);
  });

  test('false, not an error, for unusable dates and times', () => {
    for (const [d, t] of [['2027-02-29', '10:00'], ['2027-13-01', '10:00'], ['', '10:00'], ['1999-12-31', '10:00'], ['2101-01-01', '10:00'], ['2027-01-15', '24:00'], ['2027-01-15', 'noon'], ['2027-01-15', ''],
      [null, null], [undefined, undefined], [20270115, 1000], [['2027-01-15'], '10:00'], ['2027-01-15', ['10:00']], [{}, {}]]) {
      assert.strictEqual(existsInZone(d, t, 'America/Toronto'), false, `${show(d)} ${show(t)}`);
    }
  });

  test('3,000 random times in 16 zones agree with a direct search on the clock', () => {
    const rand = prng(15);
    const zones = [...SPEC_ZONES, ...EXTRA_ZONES];
    const gapDays = GAPS.map(([zone, date]) => [zone, dayIndex(date)]);
    let gaps = 0;
    for (let i = 0; i < 3000; i++) {
      let zone = rand.pick(zones);
      let day = rand.int(FIRST_DAY, LAST_DAY);
      let hour = rand.int(0, 23);
      if (rand.chance(0.3)) {
        [zone, day] = rand.pick(gapDays);
        day += rand.int(-1, 1);
        hour = rand.int(0, 4);
      }
      const date = dateFromIndex(day);
      const hhmm = `${pad2(hour)}:${pad2(rand.int(0, 59))}`;
      const expected = instantsShowing(date, hhmm, zone).valid.length > 0;
      if (!expected) gaps += 1;
      assert.equal(existsInZone(date, hhmm, zone), expected, `${zone} ${date} ${hhmm}`);
    }
    assert.ok(gaps >= 40, `skipped times met: ${gaps}`);
  });
});

describe('time.js: todayIn', () => {
  test('the date changes exactly at local midnight in each zone', () => {
    const cases = [
      // Toronto (UTC-5 in winter, UTC-4 in summer)
      ['America/Toronto', '2027-01-01T04:59:59.999Z', '2026-12-31'],
      ['America/Toronto', '2027-01-01T05:00:00.000Z', '2027-01-01'],
      ['America/Toronto', '2027-07-01T03:59:59.999Z', '2027-06-30'],
      ['America/Toronto', '2027-07-01T04:00:00.000Z', '2027-07-01'],
      ['America/Toronto', '2027-01-15T15:00:00.000Z', '2027-01-15'],
      // ... around the days the clocks change (a 23-hour day and a 25-hour day)
      ['America/Toronto', '2027-03-14T04:59:59.999Z', '2027-03-13'],
      ['America/Toronto', '2027-03-14T05:00:00.000Z', '2027-03-14'],
      ['America/Toronto', '2027-03-15T03:59:59.999Z', '2027-03-14'],
      ['America/Toronto', '2027-03-15T04:00:00.000Z', '2027-03-15'],
      ['America/Toronto', '2027-11-07T03:59:59.999Z', '2027-11-06'],
      ['America/Toronto', '2027-11-07T04:00:00.000Z', '2027-11-07'],
      ['America/Toronto', '2027-11-08T04:59:59.999Z', '2027-11-07'],
      ['America/Toronto', '2027-11-08T05:00:00.000Z', '2027-11-08'],
      // Vancouver (UTC-8 / UTC-7)
      ['America/Vancouver', '2025-01-01T07:59:59.999Z', '2024-12-31'],
      ['America/Vancouver', '2025-01-01T08:00:00.000Z', '2025-01-01'],
      ['America/Vancouver', '2025-07-01T06:59:59.999Z', '2025-06-30'],
      ['America/Vancouver', '2025-07-01T07:00:00.000Z', '2025-07-01'],
      // London (UTC+0 / UTC+1)
      ['Europe/London', '2026-12-31T23:59:59.999Z', '2026-12-31'],
      ['Europe/London', '2027-01-01T00:00:00.000Z', '2027-01-01'],
      ['Europe/London', '2027-06-30T22:59:59.999Z', '2027-06-30'],
      ['Europe/London', '2027-06-30T23:00:00.000Z', '2027-07-01'],
      // Kolkata (UTC+5:30), including a leap day
      ['Asia/Kolkata', '2027-02-28T18:29:59.999Z', '2027-02-28'],
      ['Asia/Kolkata', '2027-02-28T18:30:00.000Z', '2027-03-01'],
      ['Asia/Kolkata', '2028-02-28T18:29:59.999Z', '2028-02-28'],
      ['Asia/Kolkata', '2028-02-28T18:30:00.000Z', '2028-02-29'],
      ['Asia/Kolkata', '2028-02-29T18:30:00.000Z', '2028-03-01'],
      // Sydney (UTC+11 in January, UTC+10 in July)
      ['Australia/Sydney', '2027-12-31T12:59:59.999Z', '2027-12-31'],
      ['Australia/Sydney', '2027-12-31T13:00:00.000Z', '2028-01-01'],
      ['Australia/Sydney', '2027-06-30T13:59:59.999Z', '2027-06-30'],
      ['Australia/Sydney', '2027-06-30T14:00:00.000Z', '2027-07-01'],
      // UTC
      ['UTC', '2028-02-28T23:59:59.999Z', '2028-02-28'],
      ['UTC', '2028-02-29T00:00:00.000Z', '2028-02-29'],
      ['UTC', '2028-02-29T23:59:59.999Z', '2028-02-29'],
      ['UTC', '2028-03-01T00:00:00.000Z', '2028-03-01'],
      ['UTC', '2026-12-31T23:59:59.999Z', '2026-12-31'],
      ['UTC', '2027-01-01T00:00:00.000Z', '2027-01-01'],
    ];
    for (const [zone, instant, expected] of cases) assert.equal(todayIn(zone, new Date(instant)), expected, `${zone} at ${instant}`);
  });

  test('one instant is three different dates around the world', () => {
    const at = new Date('2027-01-01T10:30:00.000Z');
    assert.equal(todayIn('Pacific/Kiritimati', at), '2027-01-02'); // UTC+14
    assert.equal(todayIn('UTC', at), '2027-01-01');
    assert.equal(todayIn('Pacific/Pago_Pago', at), '2026-12-31'); // UTC-11
    const evening = new Date('2027-06-15T03:30:00.000Z');
    assert.equal(todayIn('America/Toronto', evening), '2027-06-14');
    assert.equal(todayIn('America/Vancouver', evening), '2027-06-14');
    assert.equal(todayIn('Europe/London', evening), '2027-06-15');
    assert.equal(todayIn('Asia/Kolkata', evening), '2027-06-15');
    assert.equal(todayIn('Australia/Sydney', evening), '2027-06-15');
  });

  test('600 random instants agree with Intl, zero-padded and always a real date', () => {
    const rand = prng(13);
    const zones = [...SPEC_ZONES, ...EXTRA_ZONES];
    for (let i = 0; i < 600; i++) {
      const zone = rand.pick(zones);
      // half of them within two minutes of a UTC hour boundary, where local midnights fall
      const base = rand.int(FIRST_DAY + 1, LAST_DAY - 1) * DAY + rand.int(0, 23) * HOUR;
      const ms = rand.chance(0.5) ? base + rand.int(-120000, 120000) : base + rand.int(0, HOUR - 1);
      const got = todayIn(zone, new Date(ms));
      assert.equal(got, wallClock(ms, zone).date, `${zone} at ${new Date(ms).toISOString()}`);
      assert.match(got, /^\d{4}-\d{2}-\d{2}$/);
      assert.equal(isValidDate(got), true, got);
    }
  });

  test('without a second argument it means right now', () => {
    for (const zone of SPEC_ZONES) {
      const before = wallClock(Date.now(), zone).date;
      const got = todayIn(zone);
      const after = wallClock(Date.now(), zone).date;
      assert.ok(got === before || got === after, `${zone}: ${got} vs ${before}/${after}`);
    }
    const before = dateInDays(0);
    const got = todayIn(TEST_TIMEZONE);
    assert.ok(got === before || got === dateInDays(0));
  });
});

describe('time.js: timezoneLabel', () => {
  test('names people recognise', () => {
    assert.equal(timezoneLabel('America/Toronto'), 'Eastern Time');
    assert.equal(timezoneLabel('America/Vancouver'), 'Pacific Time');
    for (const zone of SPEC_ZONES) {
      const label = timezoneLabel(zone);
      assert.equal(typeof label, 'string', zone);
      assert.ok(label.trim().length > 0, zone);
    }
    for (const zone of ['Europe/London', 'Asia/Kolkata', 'Australia/Sydney']) {
      const label = timezoneLabel(zone);
      assert.notEqual(label, zone);
      assert.doesNotMatch(label, /[/_]/, `${zone} -> ${label}`);
    }
  });

  test('the same name in winter and in summer', () => {
    const winter = new Date('2027-01-15T12:00:00.000Z');
    const summer = new Date('2027-07-15T12:00:00.000Z');
    for (const zone of SPEC_ZONES) assert.equal(timezoneLabel(zone, winter), timezoneLabel(zone, summer), zone);
    assert.equal(timezoneLabel('America/Toronto', winter), 'Eastern Time');
    assert.equal(timezoneLabel('America/Toronto', summer), 'Eastern Time');
    assert.equal(timezoneLabel('America/Vancouver', summer), 'Pacific Time');
  });

  test('an unknown zone does not throw', () => {
    for (const zone of ['Not/AZone', 'Mars/Olympus_Mons', '']) {
      let label;
      assert.doesNotThrow(() => { label = timezoneLabel(zone); }, show(zone));
      assert.equal(typeof label, 'string');
    }
  });
});

describe('time.js: formatForPeople', () => {
  const WEEKDAYS = ['Sunday', 'Monday', 'Tuesday', 'Wednesday', 'Thursday', 'Friday', 'Saturday'];
  const MONTHS = ['January', 'February', 'March', 'April', 'May', 'June', 'July', 'August', 'September', 'October', 'November', 'December'];
  // Written out independently: weekday from day arithmetic (1970-01-01 was a Thursday), 12-hour clock by hand.
  function expectedText(date, hhmm) {
    const [y, m, d] = splitDate(date);
    const [h, mi] = hhmm.split(':').map(Number);
    const weekday = WEEKDAYS[(daysFromCivil(y, m, d) + 4) % 7];
    return `${weekday}, ${MONTHS[m - 1]} ${d}, ${y} at ${h % 12 === 0 ? 12 : h % 12}:${pad2(mi)} ${h < 12 ? 'AM' : 'PM'}`;
  }

  test('with a timezone it names the timezone', () => {
    assert.equal(formatForPeople('2026-12-26', '14:30', 'America/Toronto'), 'Saturday, December 26, 2026 at 2:30 PM (Eastern Time)');
    assert.equal(formatForPeople('2027-07-01', '09:05', 'America/Toronto'), 'Thursday, July 1, 2027 at 9:05 AM (Eastern Time)');
    assert.equal(formatForPeople('2027-01-01', '23:59', 'America/Vancouver'), 'Friday, January 1, 2027 at 11:59 PM (Pacific Time)');
    for (const zone of SPEC_ZONES) {
      assert.equal(formatForPeople('2027-01-01', '00:00', zone), `Friday, January 1, 2027 at 12:00 AM (${timezoneLabel(zone)})`, zone);
      assert.equal(formatForPeople('2027-12-31', '23:59', zone), `Friday, December 31, 2027 at 11:59 PM (${timezoneLabel(zone)})`, zone);
    }
  });

  test('without a timezone it is just the day and the time', () => {
    assert.equal(formatForPeople('2026-12-26', '14:30'), 'Saturday, December 26, 2026 at 2:30 PM');
    assert.equal(formatForPeople('2026-12-26', '14:30', undefined), 'Saturday, December 26, 2026 at 2:30 PM');
    assert.equal(formatForPeople('2026-12-26', '14:30', ''), 'Saturday, December 26, 2026 at 2:30 PM');
    assert.equal(formatForPeople('2026-12-26', '14:30', null), 'Saturday, December 26, 2026 at 2:30 PM');
  });

  test('AM and PM, noon and midnight', () => {
    const cases = {
      '00:00': '12:00 AM', '00:01': '12:01 AM', '00:59': '12:59 AM', '01:00': '1:00 AM', '09:05': '9:05 AM', '10:00': '10:00 AM', '11:59': '11:59 AM',
      '12:00': '12:00 PM', '12:01': '12:01 PM', '12:59': '12:59 PM', '13:00': '1:00 PM', '14:30': '2:30 PM', '18:45': '6:45 PM', '22:10': '10:10 PM', '23:59': '11:59 PM',
    };
    for (const [hhmm, clock] of Object.entries(cases)) {
      assert.equal(formatForPeople('2027-01-01', hhmm), `Friday, January 1, 2027 at ${clock}`, hhmm);
      assert.equal(formatForPeople('2027-01-01', hhmm, 'America/Toronto'), `Friday, January 1, 2027 at ${clock} (Eastern Time)`, hhmm);
    }
  });

  test('accepts the same time forms as bookings', () => {
    assert.equal(formatForPeople('2027-01-01', '9:05'), 'Friday, January 1, 2027 at 9:05 AM');
    assert.equal(formatForPeople('2027-01-01', '09:05:00'), 'Friday, January 1, 2027 at 9:05 AM');
    assert.equal(formatForPeople('2027-01-01', '0:00'), 'Friday, January 1, 2027 at 12:00 AM');
  });

  test('weekdays and months: leap day, year ends and clock-change days', () => {
    const cases = {
      '2028-02-29': 'Tuesday, February 29, 2028', '2027-12-31': 'Friday, December 31, 2027', '2028-01-01': 'Saturday, January 1, 2028',
      '2027-03-14': 'Sunday, March 14, 2027', '2027-11-07': 'Sunday, November 7, 2027', '2027-02-28': 'Sunday, February 28, 2027',
      '2026-12-23': 'Wednesday, December 23, 2026', '2000-01-01': 'Saturday, January 1, 2000', '2100-12-31': 'Friday, December 31, 2100',
    };
    for (const [date, day] of Object.entries(cases)) {
      assert.equal(formatForPeople(date, '10:00'), `${day} at 10:00 AM`, date);
      assert.equal(formatForPeople(date, '03:30', 'America/Toronto'), `${day} at 3:30 AM (Eastern Time)`, date);
    }
  });

  test('the day never shifts with the timezone, even at the edges of the day', () => {
    for (const zone of [...SPEC_ZONES, 'Pacific/Kiritimati', 'Pacific/Pago_Pago']) {
      for (const hhmm of ['00:00', '00:30', '12:00', '23:30', '23:59']) {
        assert.equal(formatForPeople('2027-06-15', hhmm, zone), `${expectedText('2027-06-15', hhmm)} (${timezoneLabel(zone)})`, `${zone} ${hhmm}`);
      }
    }
  });

  test('every minute of a day, and 500 random dates, match the independently written text', () => {
    for (let m = 0; m < 1440; m++) {
      const hhmm = `${pad2(Math.floor(m / 60))}:${pad2(m % 60)}`;
      assert.equal(formatForPeople('2027-08-09', hhmm), expectedText('2027-08-09', hhmm), hhmm);
    }
    const rand = prng(14);
    for (let i = 0; i < 500; i++) {
      const date = dateFromIndex(rand.int(FIRST_DAY, LAST_DAY));
      const hhmm = `${pad2(rand.int(0, 23))}:${pad2(rand.int(0, 59))}`;
      assert.equal(formatForPeople(date, hhmm), expectedText(date, hhmm), `${date} ${hhmm}`);
      assert.equal(formatForPeople(date, hhmm, 'America/Toronto'), `${expectedText(date, hhmm)} (Eastern Time)`, `${date} ${hhmm}`);
    }
  });

  test('uses plain spaces only (no narrow or non-breaking spaces from the formatter)', () => {
    const text = formatForPeople('2026-12-26', '14:30', 'America/Toronto');
    assert.doesNotMatch(text, /[\u00A0\u202F\u2009\u200B]/);
  });

  test('unusable values do not throw', () => {
    for (const [d, t] of [['bad', '14:30'], ['2027-02-29', '14:30'], ['2027-01-01', 'bad'], ['2027-01-01', '25:00'], [undefined, undefined], [null, null], ['', '']]) {
      let text;
      assert.doesNotThrow(() => { text = formatForPeople(d, t, 'America/Toronto'); }, `${show(d)} ${show(t)}`);
      assert.equal(typeof text, 'string');
    }
  });
});

// The business timezone is a setting; the computer the server runs on may be anywhere.
describe('time.js and validation.js do not depend on the computer\'s own timezone', () => {
  // Runs in this process and, as text, inside a child process started with another TZ.
  function evaluate(spec, t, v) {
    return {
      zoned: spec.zoned.map(([d, hhmm, z]) => { const r = t.zonedToUtc(d, hhmm, z); return r ? r.toISOString() : null; }),
      today: spec.today.map(([z, iso]) => t.todayIn(z, new Date(iso))),
      add: spec.add.map(([d, n]) => t.addDays(d, n)),
      wall: spec.wall.map(([d, hhmm]) => t.wallMinutes(d, hhmm)),
      valid: spec.valid.map((d) => t.isValidDate(d)),
      people: spec.people.map(([d, hhmm, z]) => t.formatForPeople(d, hhmm, z || undefined)),
      labels: spec.labels.map((z) => t.timezoneLabel(z, new Date('2027-01-15T12:00:00.000Z'))),
      exists: spec.exists.map(([d, hhmm, z]) => t.existsInZone(d, hhmm, z)),
      bookings: spec.bookings.map(([body, nowIso, z]) => v.validateBooking(body, { now: new Date(nowIso), timezone: z })),
    };
  }

  const person = { name: 'Jane Doe', email: 'jane@example.com', service: 'SEO' };
  const spec = {
    zoned: [],
    today: [],
    add: [['2027-03-13', 1], ['2027-03-14', 1], ['2027-11-07', 1], ['2027-12-31', 1], ['2028-02-28', 1], ['2028-03-01', -1], ['2027-01-01', -1], ['2027-01-01', 365]],
    wall: [['2027-03-14', '03:00'], ['2027-03-14', '01:00'], ['2027-11-07', '01:30'], ['2027-12-31', '23:59'], ['2028-01-01', '00:00'], ['2027-02-30', '10:00']],
    valid: ['2028-02-29', '2027-02-29', '2027-03-14', '2027-11-07', '2000-01-01', '2100-12-31', '1999-12-31', '2101-01-01'],
    people: [['2026-12-26', '14:30', 'America/Toronto'], ['2027-01-01', '00:00', ''], ['2027-12-31', '23:59', 'Australia/Sydney'], ['2027-03-14', '03:30', 'America/Toronto'], ['2028-02-29', '12:00', 'Asia/Kolkata']],
    labels: SPEC_ZONES,
    exists: [['2027-03-14', '01:59', 'America/Toronto'], ['2027-03-14', '02:30', 'America/Toronto'], ['2027-03-14', '03:00', 'America/Toronto'], ['2027-03-28', '01:30', 'Europe/London'], ['2027-03-14', '02:30', 'Asia/Kolkata']],
    bookings: [],
  };
  for (const zone of SPEC_ZONES) {
    for (const [d, hhmm] of [['2027-01-15', '10:00'], ['2027-07-15', '10:00'], ['2027-03-14', '03:30'], ['2027-11-07', '00:30'], ['2027-12-31', '23:59'], ['2027-01-01', '00:00'], ['2028-02-29', '00:00']]) {
      spec.zoned.push([d, hhmm, zone]);
    }
    for (const iso of ['2027-01-01T04:59:59.999Z', '2027-01-01T05:00:00.000Z', '2027-06-30T23:00:00.000Z', '2027-12-31T13:00:00.000Z', '2028-02-28T18:30:00.000Z']) {
      spec.today.push([zone, iso]);
    }
    // one minute before, at, and one minute after "now", and the last bookable minute and the one after it
    for (const nowIso of ['2027-01-15T15:00:00.000Z', '2027-07-15T03:30:00.000Z']) {
      const now = Date.parse(nowIso);
      const lastDay = dayIndex(wallClock(now, zone).date) + 365;
      const starts = [now - MIN, now, now + MIN].map((ms) => wallClock(ms, zone));
      starts.push({ date: dateFromIndex(lastDay), time: '23:59' }, { date: dateFromIndex(lastDay + 1), time: '00:00' });
      for (const start of starts) spec.bookings.push([{ ...person, ...start }, nowIso, zone]);
    }
  }

  const childScript = `
    const t = await import('./time.js');
    const v = await import('./validation.js');
    const evaluate = ${evaluate.toString()};
    const spec = JSON.parse(process.env.UNIT_SPEC);
    process.stdout.write(JSON.stringify({
      tz: process.env.TZ,
      offset: new Date(2027, 0, 15, 12).getTimezoneOffset(),
      results: evaluate(spec, t, v),
    }));
  `;

  function runUnder(tz) {
    return new Promise((resolve, reject) => {
      const env = testEnv({ port: 0, mongoUri: 'mongodb://127.0.0.1:1/unused', smtpPort: 1, extra: { TZ: tz, UNIT_SPEC: JSON.stringify(spec) } });
      const child = spawn(process.execPath, ['--input-type=module', '-e', childScript], { cwd: ROOT, env, stdio: ['ignore', 'pipe', 'pipe'] });
      let out = '';
      let err = '';
      child.stdout.on('data', (d) => { out += d; });
      child.stderr.on('data', (d) => { err += d; });
      child.on('error', reject);
      child.on('exit', (code) => {
        if (code !== 0) return reject(new Error(`child under TZ=${tz} exited with ${code}: ${err}`));
        try { resolve(JSON.parse(out)); } catch (e) { reject(new Error(`child under TZ=${tz} printed ${out.slice(0, 300)} ${err}`)); }
      });
    });
  }

  test('same answers when the computer is set to UTC+14, UTC-11 and UTC+5:30', async () => {
    const here = JSON.parse(JSON.stringify(evaluate(spec, time, validation)));
    // sanity: this process gives the hard-coded answers for the first rows
    assert.equal(here.zoned[0], '2027-01-15T15:00:00.000Z');
    assert.equal(here.people[0], 'Saturday, December 26, 2026 at 2:30 PM (Eastern Time)');
    assert.deepEqual(here.exists, [true, false, true, false, true]);
    assert.deepEqual(here.bookings.map((b) => b.ok), Array(SPEC_ZONES.length * 2).fill([false, false, true, true, false]).flat(), 'a minute from now and the last minute of the last day are accepted');

    const runs = await Promise.all([
      ['Pacific/Kiritimati', -840],
      ['Pacific/Pago_Pago', 660],
      ['Asia/Kolkata', -330],
    ].map(async ([tz, offset]) => ({ tz, offset, child: await runUnder(tz) })));
    for (const { tz, offset, child } of runs) {
      assert.equal(child.tz, tz);
      assert.equal(child.offset, offset, `the child process really ran in ${tz}`);
      assert.deepEqual(child.results, here, `results under TZ=${tz}`);
    }
  });
});

// ===========================================================================
// validation.js
// ===========================================================================
const MISSING = Symbol('missing');
const FIELDS = ['name', 'email', 'service', 'date', 'time'];
// "Now" for the booking matrices: Friday 15 January 2027, 10:00 in Toronto.
const NOW = new Date('2027-01-15T15:00:00.000Z');
const OPTS = Object.freeze({ now: NOW, timezone: 'America/Toronto' });
const BASE = Object.freeze({ name: 'Jane Doe', email: 'jane@example.com', service: 'Web Design', date: '2027-02-01', time: '10:00' });
const CONTACT_BASE = Object.freeze({ name: 'Jane Doe', email: 'jane@example.com', message: 'Hello, I would like a quote.' });
const book = (body, opts = OPTS) => validateBooking(body, opts);

function withField(base, field, value) {
  const body = { ...base };
  if (value === MISSING) delete body[field]; else body[field] = value;
  return body;
}

function assertOk(result, expectedValue, label = '') {
  assert.deepEqual(result, { ok: true, value: expectedValue }, `${label}: expected to be accepted, got ${show(result)}`);
}

function assertRejectedShape(result, label = '') {
  assert.ok(result && typeof result === 'object', `${label}: a result object`);
  assert.strictEqual(result.ok, false, `${label}: expected to be refused, got ${show(result)}`);
  assert.deepEqual(Object.keys(result).sort(), ['error', 'fields', 'ok'], `${label}: result is { ok, error, fields }`);
  assert.equal(typeof result.error, 'string', `${label}: error is text`);
  assert.ok(result.error.trim().length > 0, `${label}: error is not empty`);
  assert.ok(result.fields && typeof result.fields === 'object' && !Array.isArray(result.fields), `${label}: fields is an object`);
  for (const [field, message] of Object.entries(result.fields)) {
    assert.equal(typeof message, 'string', `${label}: message for ${field} is text`);
    assert.ok(message.trim().length > 0, `${label}: message for ${field} is not empty`);
    assert.doesNotMatch(message, /[<>]|\bat .+:\d+|node_modules|[A-Za-z]:\\/, `${label}: message for ${field} is plain`);
  }
  assert.doesNotMatch(result.error, /[<>]|\bat .+:\d+|node_modules|[A-Za-z]:\\/, `${label}: error is plain`);
}

function assertRejected(result, expectedFields, label = '') {
  assertRejectedShape(result, label);
  assert.deepEqual(Object.keys(result.fields).sort(), [...expectedFields].sort(), `${label}: fields reported (${show(result.fields)})`);
}

// Refused because of when it is (in the past or too far ahead): reported on the date and/or the time.
function assertRejectedForTiming(result, label = '') {
  assertRejectedShape(result, label);
  const reported = Object.keys(result.fields);
  assert.ok(reported.length > 0 && reported.every((f) => f === 'date' || f === 'time'), `${label}: reported on date/time, got ${show(result.fields)}`);
}

const nonStrings = (valid) => [
  null, 0, 1, 42, -1, 3.5, true, false, [], [valid], [valid, valid], {}, { $gt: '' }, { $ne: null }, { $in: [valid] }, { $regex: '.*' },
  { $exists: true }, { value: valid }, { trim: 1 }, { toString: 1 }, { length: 5 },
];

// The C0 control characters (and DEL) that are not white space, and the ones that are.
const CONTROLS = [];
for (let c = 0; c <= 0x1f; c++) if (![0x09, 0x0a, 0x0b, 0x0c, 0x0d].includes(c)) CONTROLS.push(String.fromCharCode(c));
CONTROLS.push('\u007f');
const SPACE_CONTROLS = ['\t', '\n', '\v', '\f', '\r', '\r\n'];
const C1_CONTROLS = [];
for (let c = 0x80; c <= 0x9f; c++) C1_CONTROLS.push(String.fromCharCode(c));
const HAS_CONTROL = /[\u0000-\u001F\u007F-\u009F]/;
const range = (from, to) => Array.from({ length: to - from + 1 }, (_, i) => String.fromCodePoint(from + i));
const codes = (text) => [...text].map((c) => `U+${c.codePointAt(0).toString(16).toUpperCase().padStart(4, '0')}`).join(' ');
// Characters that turn text around: marks, embeddings, overrides and isolates.
const BIDI = ['\u061c', '\u200e', '\u200f', ...range(0x202a, 0x202e), ...range(0x2066, 0x2069)];
const ZERO_WIDTH = ['\u200b', '\u2060']; // the zero-width space and the word joiner

// [input, value that should be kept]
const NAME_GOOD = [
  ['Jane Doe', 'Jane Doe'], ['A', 'A'], ['Jo', 'Jo'], ['  Jane Doe  ', 'Jane Doe'], ['Jane    Doe', 'Jane Doe'], ['  Mary   Jane    Watson ', 'Mary Jane Watson'],
  ['x'.repeat(100), 'x'.repeat(100)], [` ${'x'.repeat(100)} `, 'x'.repeat(100)], [`${'a'.repeat(50)}   ${'b'.repeat(49)}`, `${'a'.repeat(50)} ${'b'.repeat(49)}`],
  [`a${' '.repeat(500)}b`, 'a b'], ['é'.repeat(100), 'é'.repeat(100)],
  ["Zoë Müller-O'Brien", "Zoë Müller-O'Brien"], ['山田 太郎', '山田 太郎'], ['محمد علي', 'محمد علي'], ['Jo 🚀', 'Jo 🚀'], ['Dr. J. R. "Bob" Dobbs, Jr.', 'Dr. J. R. "Bob" Dobbs, Jr.'],
  // joiners that some scripts and emoji need, accents typed separately, and right-to-left names
  ['علی\u200cرضا', 'علی\u200cرضا'], ['क्\u200dष', 'क्\u200dष'], ['👩\u200d💻 Jo', '👩\u200d💻 Jo'], ['Zoe\u0308', 'Zoe\u0308'], ['דוד לוי', 'דוד לוי'], ['.', '.'], ['🚀', '🚀'],
  ['\u00a0Jane\u2003Doe\u3000', 'Jane Doe'], ['\ufeffJane Doe', 'Jane Doe'],
  // odd but harmless text is kept as typed: it is escaped when shown, not rewritten here
  ['<script>alert(1)</script>', '<script>alert(1)</script>'], ['Jane & John <b>', 'Jane & John <b>'], ["Robert'); DROP TABLE appointments;--", "Robert'); DROP TABLE appointments;--"],
  ['$gt', '$gt'], ['{"$ne":null}', '{"$ne":null}'], ['null', 'null'], ['0', '0'], ['__proto__', '__proto__'],
];
const NAME_BAD = [
  '', ' ', '     ', '\t', '\n', ' \t\r\n ', 'x'.repeat(101), `${'x'.repeat(50)} ${'y'.repeat(50)}`, ` ${'x'.repeat(101)} `, 'x'.repeat(5000),
  ...[...CONTROLS, ...C1_CONTROLS, ...BIDI, ...ZERO_WIDTH].flatMap((c) => [`Jane${c}Doe`, `${c}Jane`, `Jane${c}`]),
  // nothing a reader could see
  '\u200d', '\u200c\u200d', ' \u200d ', '\u00ad', '\u3164', '\u115f\u1160', '\uffa0', '\u2800', '\u0301', '\u200d\u0301', '\ufe0f', '\u00a0', '\u3000', '\ufeff', '\u2028', '\u{E0041}',
  ...nonStrings('Jane Doe'),
];

const EMAIL_254 = `${'a'.repeat(64)}@${'b'.repeat(63)}.${'c'.repeat(63)}.${'d'.repeat(57)}.com`;
const EMAIL_255 = `${'a'.repeat(64)}@${'b'.repeat(63)}.${'c'.repeat(63)}.${'d'.repeat(58)}.com`;
const EMAIL_GOOD = [
  ['jane@example.com', 'jane@example.com'], ['jane.doe+tag@example.co.uk', 'jane.doe+tag@example.co.uk'], ["o'brien@example.ie", "o'brien@example.ie"],
  ['j@a.co', 'j@a.co'], ['jane_doe-1@sub.domain.example.org', 'jane_doe-1@sub.domain.example.org'], ['1234567890@example.com', '1234567890@example.com'],
  ['jane@xn--bcher-kva.example', 'jane@xn--bcher-kva.example'], ['jane@123.example.com', 'jane@123.example.com'], ['jane@example.test', 'jane@example.test'],
  [`${'x'.repeat(64)}@example.com`, `${'x'.repeat(64)}@example.com`], [EMAIL_254, EMAIL_254],
  ['  jane@example.com  ', 'jane@example.com'], [' jane@example.com', 'jane@example.com'], ['jane@example.com ', 'jane@example.com'],
  // a domain in any language is kept in the form mail servers use
  ['info@müller.de', 'info@xn--mller-kva.de'], [' Info@MÜLLER.DE ', 'Info@xn--mller-kva.de'], ['info@mu\u0308ller.de', 'info@xn--mller-kva.de'],
  ['info@例え.テスト', 'info@xn--r8jz45g.xn--zckzah'], ['info@例え。テスト', 'info@xn--r8jz45g.xn--zckzah'], ['jürgen@straße.de', 'jürgen@xn--strae-oqa.de'],
];
const EMAIL_BAD = [
  '', ' ', '   ', 'jane', 'jane.example.com', 'jane@', '@example.com', '@', '@@', 'jane@@example.com', 'jane@example@example.com',
  'ja ne@example.com', 'jane @example.com', 'jane@ example.com', 'jane@exam ple.com', 'ja\tne@example.com', 'jane\n@example.com', 'jane@exa\nmple.com',
  'jane@.com', 'jane@example..com', 'jane@-example.com', 'jane@example-.com', 'jane@example,com', 'jane@example.com/..', 'jane@example.com?subject=hi',
  // characters nobody can see, which would make two different addresses look the same
  ...[...CONTROLS, ...C1_CONTROLS, ...BIDI, ...ZERO_WIDTH, '\u200c', '\u200d', '\u00ad', '\u180e', '\ufff9', '\ufe0f', '\u034f', '\u3164', '\u2800', '\u{E0041}', '\ud800', '\ue000'].map((c) => `ja${c}ne@example.com`),
  ...['\u00a0', '\u2003', '\u3000', '\u2028', '\u2029', '\ufeff'].map((c) => `ja${c}ne@example.com`),
  'jane@example.com\u200b', '\u200bjane@example.com', 'jane@exam\u00adple.com', 'jane@example.com\u202e',
  // international domains with the same mistakes
  'info@müller', '@müller.de', 'info@@müller.de', 'info@example@müller.de', 'info@müller@example.com', 'info@mü ller.de', 'info@.müller.de', 'info@müller..de', 'info@müller.de.',
  'info@mü_ller.de', 'info@mü,ller.de', 'info@müller.de, evil@example.org', 'info@müller.de:25', 'info@xn--ü.de', 'info@mü\u00adller.de', 'info@mü\u200bller.de', 'info@müller.de\u202e',
  `info@${'ü'.repeat(63)}.de`, `${'a'.repeat(64)}@${'b'.repeat(63)}.${'c'.repeat(63)}.${'ü'.repeat(52)}.com`,
  // more than one recipient, or anything that could add mail headers
  'jane@example.com, evil@example.org', 'jane@example.com,evil@example.org', 'jane@example.com;evil@example.org', 'jane@example.com evil@example.org',
  'Jane Doe <jane@example.com>', '<jane@example.com>', '"Jane" <jane@example.com>',
  'jane@example.com\r\nBcc: evil@example.org', 'jane@example.com\nBcc: evil@example.org', 'jane@example.com\rBcc: evil@example.org', 'jane@example.com%0ABcc:evil@example.org',
  'jane\r\nBcc: evil@example.org\r\n@example.com',
  // too long
  EMAIL_255, `${'a'.repeat(300)}@example.com`, `x@${'a.'.repeat(200)}com`, `${'ab'.repeat(2000)}@example.com`,
  ...nonStrings('jane@example.com'),
];

const SERVICE_GOOD = [['Web Design', 'Web Design'], ['Development', 'Development'], ['SEO', 'SEO']];
const SERVICE_BAD = [
  '', ' ', 'web design', 'WEB DESIGN', 'Web design', 'Web  Design', 'WebDesign', ' Web Design', 'Web Design ', 'Web Design\n', 'development', 'Develop', 'Developments',
  'seo', 'Seo', 'SEO & Analytics', 'SEO &amp; Analytics', 'Other', 'Consulting', 'Web Design,SEO', 'Development,SEO', '0', '1', 'null', 'undefined',
  'constructor', '__proto__', 'toString', 'length', 'includes', '<b>SEO</b>',
  ...nonStrings('SEO'),
];

// All of these are at least a day after NOW, on or before the last bookable day (2028-01-15).
const DATE_GOOD = ['2027-01-16', '2027-02-01', '2027-02-28', '2027-03-14', '2027-11-07', '2027-12-31', '2028-01-14'].map((d) => [d, d]);
const DATE_MALFORMED = [
  '', ' ', '2027-02-29', '2027-02-30', '2027-13-01', '2027-00-10', '2027-01-00', '2027-01-32', '2027-04-31', '2027-1-5', '2027-01-5', '27-01-16',
  '2027/01/16', '2027.01.16', '16-01-2027', '01/16/2027', 'Jan 16 2027', '2027-01-16T10:00', '2027-01-16T10:00:00.000Z', '2027-01-16 10:00',
  'tomorrow', 'today', ' 2027-01-16', '2027-01-16 ', '2027-01-16\n', '20270116', '2027-W03-6', '+2027-01-16', '２０２７-０１-１６',
  ...nonStrings('2027-01-16'), 20270116, 1800000000000,
];
// Real dates that are refused because of when they are.
const DATE_PAST = ['2027-01-14', '2027-01-01', '2026-12-31', '2026-01-15', '2025-06-01', '2000-01-01'];
const DATE_TOO_FAR = ['2028-01-16', '2028-02-29', '2028-06-01', '2029-01-01', '2050-01-01', '2100-12-31'];

const TIME_GOOD = [
  ['9:05', '09:05'], ['09:05', '09:05'], ['09:05:00', '09:05'], ['0:00', '00:00'], ['00:00', '00:00'], ['00:00:00', '00:00'], ['23:59', '23:59'],
  ['12:00', '12:00'], ['7:30', '07:30'], ['14:30:00', '14:30'], ['10:00', '10:00'], ['1:01', '01:01'], ['20:15', '20:15'],
];
const TIME_BAD = [
  '', ' ', '24:00', '24:01', '25:00', '99:99', '23:60', '12:60', '9', '09', '9:5', '9:005', '0905', '905', '9.05', '9-05', '9h05', '9:05 PM', '9:05pm', '09:05 AM',
  'noon', 'midnight', '09:05:60', '09:05:', ':05', '09:', '-1:00', '+9:05', '09:05Z', 'T09:05', '09:05+01:00', '2027-02-01T09:05', '１０:００', '09:05:00:00',
  ...nonStrings('10:00'), 905, 1000,
];
const TIME_LOOSE = [' 9:05 ', '09:05\n', '\t09:05', '09:05:30', '09:05:00.000'];

const MESSAGE_GOOD = [
  ['Hello', 'Hello'], ['  Hello  ', 'Hello'], ['\n\nHello\n\n', 'Hello'], ['x', 'x'], ['Line 1\nLine 2', 'Line 1\nLine 2'], ['Line 1\r\nLine 2\r\n\r\nLine 4', 'Line 1\r\nLine 2\r\n\r\nLine 4'],
  ['Tabs\tare\tfine', 'Tabs\tare\tfine'], ['x'.repeat(2000), 'x'.repeat(2000)], [` ${'x'.repeat(2000)}\n`, 'x'.repeat(2000)],
  ['<script>alert(1)</script>', '<script>alert(1)</script>'], ['Emoji 🚀 and ünïcödé, 日本語', 'Emoji 🚀 and ünïcödé, 日本語'], ['Price? $100 & "quotes" \'single\'', 'Price? $100 & "quotes" \'single\''],
  ['{"$gt":""}', '{"$gt":""}'], ['Bcc: someone@example.org', 'Bcc: someone@example.org'],
];
const MESSAGE_BAD = [
  '', ' ', '     ', '\n\t \r\n', 'x'.repeat(2001), ` ${'x'.repeat(2001)} `, 'x'.repeat(10000),
  'null\u0000byte', 'escape \u001b[31m sequence', 'bell\u0007', 'backspace\u0008', 'del\u007f',
  ...nonStrings('Hello'),
];

const BOOKING_MATRIX = {
  name: { good: NAME_GOOD, bad: NAME_BAD },
  email: { good: EMAIL_GOOD, bad: EMAIL_BAD },
  service: { good: SERVICE_GOOD, bad: SERVICE_BAD },
  date: { good: DATE_GOOD, bad: DATE_MALFORMED },
  time: { good: TIME_GOOD, bad: TIME_BAD },
};
const CONTACT_MATRIX = {
  name: { good: NAME_GOOD, bad: NAME_BAD },
  email: { good: EMAIL_GOOD, bad: EMAIL_BAD },
  message: { good: MESSAGE_GOOD, bad: MESSAGE_BAD },
};

describe('validation.js: validateBooking', () => {
  test('a valid booking gives exactly { ok: true, value: { name, email, service, date, time } }', () => {
    const result = book({ ...BASE });
    assert.deepEqual(result, { ok: true, value: { name: 'Jane Doe', email: 'jane@example.com', service: 'Web Design', date: '2027-02-01', time: '10:00' } });
    assert.deepEqual(Object.keys(result), ['ok', 'value']);
    assert.deepEqual(Object.keys(result.value).sort(), [...FIELDS].sort());
    for (const service of ['Web Design', 'Development', 'SEO']) assertOk(book({ ...BASE, service }), { ...BASE, service }, service);
  });

  test('everything is cleaned at once: trimmed name and email, collapsed spaces, time as HH:MM', () => {
    const result = book({ name: '   Jane    Q.   Doe ', email: '  jane@example.com ', service: 'SEO', date: '2027-02-01', time: '9:05' });
    assertOk(result, { name: 'Jane Q. Doe', email: 'jane@example.com', service: 'SEO', date: '2027-02-01', time: '09:05' });
  });

  test('the input object is not changed', () => {
    const body = { name: '  Jane   Doe ', email: ' jane@example.com ', service: 'SEO', date: '2027-02-01', time: '9:05:00', extra: { keep: true } };
    const copy = structuredClone(body);
    const result = book(body);
    assert.equal(result.ok, true);
    assert.deepEqual(body, copy);
    assert.notStrictEqual(result.value, body);
    const frozen = Object.freeze({ ...BASE });
    assert.doesNotThrow(() => book(frozen));
  });

  for (const field of FIELDS) {
    test(`${field}: accepted values and what is kept`, () => {
      for (const [input, kept] of BOOKING_MATRIX[field].good) {
        assertOk(book(withField(BASE, field, input)), { ...BASE, [field]: kept }, `${field}=${show(input)}`);
      }
    });

    test(`${field}: refused values are reported on "${field}" only, and nothing is returned to store`, () => {
      for (const input of [MISSING, undefined, ...BOOKING_MATRIX[field].bad]) {
        const result = book(withField(BASE, field, input));
        assertRejected(result, [field], `${field}=${show(input)}`);
        assert.equal('value' in result, false, `${field}=${show(input)}: no value`);
      }
    });
  }

  test('name: 100 characters is the limit, counted after trimming and collapsing', () => {
    for (let n = 1; n <= 100; n += 9) assertOk(book({ ...BASE, name: 'n'.repeat(n) }), { ...BASE, name: 'n'.repeat(n) }, `${n} chars`);
    assertOk(book({ ...BASE, name: 'n'.repeat(99) }), { ...BASE, name: 'n'.repeat(99) }, '99');
    assertOk(book({ ...BASE, name: 'n'.repeat(100) }), { ...BASE, name: 'n'.repeat(100) }, '100');
    assertRejected(book({ ...BASE, name: 'n'.repeat(101) }), ['name'], '101');
    assertRejected(book({ ...BASE, name: 'n'.repeat(102) }), ['name'], '102');
    assertOk(book({ ...BASE, name: `   ${'n'.repeat(100)}   ` }), { ...BASE, name: 'n'.repeat(100) }, '100 plus outer spaces');
    assertOk(book({ ...BASE, name: `${'n'.repeat(49)}     ${'m'.repeat(50)}` }), { ...BASE, name: `${'n'.repeat(49)} ${'m'.repeat(50)}` }, '104 typed, 100 after collapsing');
    assertRejected(book({ ...BASE, name: `${'n'.repeat(50)} ${'m'.repeat(50)}` }), ['name'], '101 after collapsing');
  });

  test('name: tabs and line breaks are either refused or turned into single spaces, never stored', () => {
    // The spec says both "inner whitespace collapsed" and "control characters rejected"; either reading is safe.
    for (const c of SPACE_CONTROLS) {
      for (const name of [`Jane${c}Doe`, `Jane ${c} Doe`, `Jane${c}${c}Doe`, `${c}Jane Doe${c}`]) {
        const result = book({ ...BASE, name });
        if (result.ok) {
          assert.equal(result.value.name, 'Jane Doe', show(name));
        } else {
          assertRejected(result, ['name'], show(name));
        }
      }
    }
    const injected = book({ ...BASE, name: 'Jane\r\nBcc: evil@example.org' });
    if (injected.ok) assert.doesNotMatch(injected.value.name, /[\r\n]/); else assertRejected(injected, ['name']);
  });

  test('name: C1 control characters (U+0080 to U+009F) are refused like the other control characters', () => {
    const accepted = [];
    for (const c of C1_CONTROLS) {
      const result = book({ ...BASE, name: `Jane${c}Doe` });
      if (result.ok) accepted.push(`U+00${c.charCodeAt(0).toString(16).toUpperCase()} -> stored ${JSON.stringify(result.value.name)}`);
      else assertRejected(result, ['name']);
    }
    assert.deepEqual(accepted, [], 'names containing control characters were accepted');
  });

  test('email: 254 characters is the limit', () => {
    assert.equal(EMAIL_254.length, 254);
    assert.equal(EMAIL_255.length, 255);
    assertOk(book({ ...BASE, email: EMAIL_254 }), { ...BASE, email: EMAIL_254 }, '254');
    assertRejected(book({ ...BASE, email: EMAIL_255 }), ['email'], '255');
    assertOk(book({ ...BASE, email: `  ${EMAIL_254}  ` }), { ...BASE, email: EMAIL_254 }, '254 plus outer spaces');
  });

  test('email: letter case does not make an address invalid', () => {
    const result = book({ ...BASE, email: 'Jane.Doe@Example.COM' });
    assert.equal(result.ok, true, show(result));
    assert.equal(result.value.email.toLowerCase(), 'jane.doe@example.com');
  });

  test('email: an accepted address never carries white space, a second recipient or a line break', () => {
    for (const email of [...EMAIL_GOOD.map((g) => g[0]), ...EMAIL_BAD.filter((e) => typeof e === 'string'), 'jane@example.com\n', '\tjane@example.com', '\r\njane@example.com\r\n']) {
      const result = book({ ...BASE, email });
      if (!result.ok) continue;
      assert.doesNotMatch(result.value.email, /[\s,;<>]/, show(email));
      assert.equal(result.value.email.split('@').length, 2, show(email));
      assert.ok(result.value.email.length <= 254, show(email));
    }
  });

  test('email: control characters are not part of an address', () => {
    const accepted = [];
    const samples = [];
    for (const c of [...CONTROLS, ...C1_CONTROLS]) samples.push(`ja${c}ne@example.com`, `${c}jane@example.com`, `jane${c}@example.com`, `jane@exa${c}mple.com`, `jane@example.com${c}`);
    for (const email of samples) {
      const result = book({ ...BASE, email });
      if (result.ok) {
        if (HAS_CONTROL.test(result.value.email)) accepted.push(JSON.stringify(email));
      } else {
        assertRejected(result, ['email'], JSON.stringify(email));
      }
    }
    assert.deepEqual(accepted.slice(0, 12), [], `${accepted.length} of ${samples.length} addresses containing control characters were accepted and kept as typed`);
  });

  test('service: only the three exact values', () => {
    for (const service of SERVICE_VALUES) assert.equal(book({ ...BASE, service }).ok, true, service);
    for (const service of SERVICE_VALUES) {
      for (const variant of [service.toLowerCase(), service.toUpperCase() === service ? service.toLowerCase() : service.toUpperCase(), ` ${service}`, `${service} `, `${service}s`]) {
        if (SERVICE_VALUES.includes(variant)) continue;
        assertRejected(book({ ...BASE, service: variant }), ['service'], show(variant));
      }
    }
    for (const { label, value } of SERVICES) if (label !== value) assertRejected(book({ ...BASE, service: label }), ['service'], `label ${label}`);
  });

  test('time: looser forms are either refused or stored as "09:05"', () => {
    for (const t of TIME_LOOSE) {
      const result = book({ ...BASE, time: t });
      if (result.ok) assert.equal(result.value.time, '09:05', show(t)); else assertRejected(result, ['time'], show(t));
    }
  });

  test('several bad fields are all reported together', () => {
    assertRejected(book({ ...BASE, name: '', email: 'nope' }), ['name', 'email']);
    assertRejected(book({ ...BASE, service: 'Other', time: '25:00' }), ['service', 'time']);
    assertRejected(book({ ...BASE, date: '2027-02-30', time: 'noon' }), ['date', 'time']);
    assertRejected(book({ name: ' ', email: 'x', service: 'y', date: 'z', time: 'w' }), FIELDS);
    assertRejected(book({ name: 1, email: 2, service: 3, date: 4, time: 5 }), FIELDS);
    assertRejected(book({ name: { $gt: '' }, email: { $gt: '' }, service: { $gt: '' }, date: { $gt: '' }, time: { $gt: '' } }), FIELDS);
    assertRejected(book({ name: ['Jane Doe'], email: ['jane@example.com'], service: ['SEO'], date: ['2027-02-01'], time: ['10:00'] }), FIELDS);
    assertRejected(book({}), FIELDS);
    const result = book({});
    for (const field of FIELDS) assert.ok(result.fields[field].length > 0);
  });

  test('a body that is not an object reports every field and never throws', () => {
    for (const body of [undefined, null, '', 'name=Jane', 0, 42, true, false, [], [{ ...BASE }], [[]], () => ({}), Symbol('x'), NaN]) {
      let result;
      assert.doesNotThrow(() => { result = book(body); }, show(body));
      assertRejected(result, FIELDS, show(body));
    }
  });

  test('unknown keys are ignored and never reach the value', () => {
    const body = {
      ...BASE, id: '507f1f77bcf86cd799439011', _id: '507f1f77bcf86cd799439011', admin: true, role: 'admin', createdAt: '2020-01-01T00:00:00.000Z', updatedAt: '2020-01-01',
      reminderSentAt: '2020-01-01T00:00:00.000Z', reminderError: 'x', reminderAttempts: 99, $where: 'sleep(1000)', $set: { name: 'x' }, nested: { a: { b: 1 } }, list: [1, 2, 3],
      Name: 'Other', NAME: 'Other', ' name': 'Other', 'name ': 'Other', emailSent: true, message: 'hi', length: 3,
    };
    assertOk(book(body), { ...BASE });
  });

  test('"__proto__", "constructor" and friends in the JSON body change nothing', () => {
    // exactly what express.json() would hand over for these request bodies
    const onlyProto = JSON.parse('{"__proto__":{"name":"Mallory","email":"m@example.com","service":"SEO","date":"2027-02-01","time":"10:00","polluted":"yes"}}');
    assertRejected(book(onlyProto), FIELDS, '__proto__ carrying the fields');

    const withProto = JSON.parse('{"__proto__":{"polluted":"yes","admin":true},"constructor":{"prototype":{"polluted":"yes"}},"toString":"x","hasOwnProperty":"y","valueOf":1,"name":"Jane Doe","email":"jane@example.com","service":"Web Design","date":"2027-02-01","time":"10:00"}');
    const result = book(withProto);
    assertOk(result, { ...BASE }, 'valid fields next to prototype keys');
    assert.equal(Object.getPrototypeOf(result.value), Object.prototype);
    assert.deepEqual(Object.getOwnPropertyNames(result.value).sort(), [...FIELDS].sort());
    assert.equal(result.value.polluted, undefined);
    assert.equal(result.value.admin, undefined);

    assert.equal({}.polluted, undefined);
    assert.equal({}.admin, undefined);
    assert.equal(Object.prototype.polluted, undefined);
    for (const key in {}) assert.fail(`Object.prototype gained "${key}"`); // eslint-disable-line guard-for-in
  });

  test('2,000 random mixes of good and bad fields: exactly the bad ones are reported', () => {
    const rand = prng(21);
    let accepted = 0;
    let refused = 0;
    for (let i = 0; i < 2000; i++) {
      const body = {};
      const expected = {};
      const bad = [];
      for (const field of FIELDS) {
        const roll = rand.next();
        if (roll < 0.8) {
          const [input, kept] = rand.pick(BOOKING_MATRIX[field].good);
          body[field] = input;
          expected[field] = kept;
        } else if (roll < 0.97) {
          body[field] = rand.pick(BOOKING_MATRIX[field].bad);
          bad.push(field);
        } else {
          bad.push(field); // left out
        }
      }
      const result = book(body);
      if (bad.length === 0) {
        assertOk(result, expected, `#${i} ${show(body)}`);
        accepted += 1;
      } else {
        assertRejected(result, bad, `#${i} ${show(body)}`);
        refused += 1;
      }
    }
    assert.ok(accepted > 300 && refused > 300, `accepted ${accepted}, refused ${refused}`);
  });

  // ---- when: in the future, and at most 365 days ahead ---------------------------------------
  test('past dates and dates more than 365 days ahead are refused on the date/time', () => {
    for (const date of DATE_PAST) assertRejectedForTiming(book({ ...BASE, date }), `past ${date}`);
    for (const date of DATE_TOO_FAR) assertRejectedForTiming(book({ ...BASE, date }), `too far ${date}`);
    for (const date of [...DATE_PAST, ...DATE_TOO_FAR]) {
      for (const hhmm of ['00:00', '9:05', '23:59']) assertRejectedForTiming(book({ ...BASE, date, time: hhmm }), `${date} ${hhmm}`);
    }
  });

  test('today: an earlier time or this very minute is refused, a later time is accepted', () => {
    // NOW is 10:00 on 2027-01-15 in Toronto
    for (const hhmm of ['00:00', '0:00', '09:00', '09:59', '9:59', '10:00', '10:00:00']) assertRejectedForTiming(book({ ...BASE, date: '2027-01-15', time: hhmm }), hhmm);
    for (const [hhmm, kept] of [['10:01', '10:01'], ['10:30', '10:30'], ['11:00', '11:00'], ['23:59', '23:59'], ['10:01:00', '10:01']]) {
      assertOk(book({ ...BASE, date: '2027-01-15', time: hhmm }), { ...BASE, date: '2027-01-15', time: kept }, hhmm);
    }
    assertRejectedForTiming(book({ ...BASE, date: '2027-01-14', time: '23:59' }), 'last minute of yesterday');
    assertOk(book({ ...BASE, date: '2027-01-16', time: '00:00' }), { ...BASE, date: '2027-01-16', time: '00:00' }, 'first minute of tomorrow');
  });

  test('the whole day 365 days from today can be booked, the next day cannot (Toronto)', () => {
    // NOW is 10:00 on 2027-01-15; 365 days later is 2028-01-15
    for (const hhmm of ['00:00', '09:59', '10:00', '10:01', '12:00', '23:00', '23:59']) {
      assertOk(book({ ...BASE, date: '2028-01-15', time: hhmm }), { ...BASE, date: '2028-01-15', time: hhmm }, `last day ${hhmm}`);
      assertOk(book({ ...BASE, date: '2028-01-14', time: hhmm }), { ...BASE, date: '2028-01-14', time: hhmm }, `the day before ${hhmm}`);
      assertRejected(book({ ...BASE, date: '2028-01-16', time: hhmm }), ['date'], `the day after ${hhmm}`);
    }
  });

  test('the last bookable day depends on today\'s date, not on the time of day', () => {
    // 2027-01-15 in Toronto runs from 05:00 UTC on the 15th to 04:59 UTC on the 16th
    for (const nowIso of ['2027-01-15T05:00:00.000Z', '2027-01-15T05:00:01.000Z', '2027-01-15T15:00:00.000Z', '2027-01-16T00:00:00.000Z', '2027-01-16T04:59:59.999Z']) {
      const opts = { now: new Date(nowIso), timezone: 'America/Toronto' };
      assertOk(book({ ...BASE, date: '2028-01-15', time: '00:00' }, opts), { ...BASE, date: '2028-01-15', time: '00:00' }, nowIso);
      assertOk(book({ ...BASE, date: '2028-01-15', time: '23:59' }, opts), { ...BASE, date: '2028-01-15', time: '23:59' }, nowIso);
      assertRejected(book({ ...BASE, date: '2028-01-16', time: '00:00' }, opts), ['date'], nowIso);
    }
    // one millisecond either side of midnight moves it by exactly one day
    const before = { now: new Date('2027-01-15T04:59:59.999Z'), timezone: 'America/Toronto' };
    const after = { now: new Date('2027-01-16T05:00:00.000Z'), timezone: 'America/Toronto' };
    assertOk(book({ ...BASE, date: '2028-01-14', time: '23:59' }, before), { ...BASE, date: '2028-01-14', time: '23:59' }, 'before midnight');
    assertRejected(book({ ...BASE, date: '2028-01-15', time: '00:00' }, before), ['date'], 'before midnight');
    assertOk(book({ ...BASE, date: '2028-01-16', time: '23:59' }, after), { ...BASE, date: '2028-01-16', time: '23:59' }, 'after midnight');
    assertRejected(book({ ...BASE, date: '2028-01-17', time: '00:00' }, after), ['date'], 'after midnight');
  });

  test('the last bookable day on leap days and year ends, in every zone', () => {
    const cases = [ // today, the last bookable day, the day after
      ['2027-01-01', '2028-01-01', '2028-01-02'], ['2027-02-28', '2028-02-28', '2028-02-29'], ['2027-03-01', '2028-02-29', '2028-03-01'], ['2027-03-02', '2028-03-01', '2028-03-02'],
      ['2028-01-01', '2028-12-31', '2029-01-01'], ['2028-02-28', '2029-02-27', '2029-02-28'], ['2028-02-29', '2029-02-28', '2029-03-01'], ['2028-03-01', '2029-03-01', '2029-03-02'],
      ['2027-12-31', '2028-12-30', '2028-12-31'], ['2026-12-31', '2027-12-31', '2028-01-01'],
    ];
    for (const zone of SPEC_ZONES) {
      for (const [today, last, next] of cases) {
        assert.equal(dayIndex(last) - dayIndex(today), 365, 'the table itself is right');
        const [now] = instantsShowing(today, '12:00', zone).valid;
        const opts = { now: new Date(now), timezone: zone };
        for (const hhmm of ['00:00', '23:59']) {
          assertOk(book({ ...BASE, date: last, time: hhmm }, opts), { ...BASE, date: last, time: hhmm }, `${zone}, today ${today}: ${last} ${hhmm}`);
          assertRejected(book({ ...BASE, date: next, time: hhmm }, opts), ['date'], `${zone}, today ${today}: ${next} ${hhmm}`);
        }
      }
    }
  });

  const BOUNDARY_NOWS = ['2027-01-15T15:00:00.000Z', '2027-07-15T03:30:00.000Z', '2027-12-31T23:30:00.000Z', '2028-02-29T23:59:00.000Z'];
  for (const zone of SPEC_ZONES) {
    test(`"now" to the minute and the last bookable day with the business in ${zone}`, () => {
      for (const nowIso of BOUNDARY_NOWS) {
        const now = Date.parse(nowIso);
        const opts = { now: new Date(now), timezone: zone };
        const at = (ms) => ({ ...BASE, ...wallClock(ms, zone) });
        const today = dayIndex(wallClock(now, zone).date);
        const onDay = (offset, hhmm) => ({ ...BASE, date: dateFromIndex(today + offset), time: hhmm });
        const label = (what) => `${zone}, now ${nowIso}: ${what}`;
        // the past, up to and including this very minute
        assertRejectedForTiming(book(at(now - 365 * DAY), opts), label('a year ago'));
        assertRejectedForTiming(book(at(now - DAY), opts), label('yesterday'));
        assertRejectedForTiming(book(at(now - HOUR), opts), label('an hour ago'));
        assertRejectedForTiming(book(at(now - MIN), opts), label('a minute ago'));
        assertRejectedForTiming(book(at(now), opts), label('exactly now'));
        // the bookable year
        assertOk(book(at(now + MIN), opts), at(now + MIN), label('in a minute'));
        assertOk(book(at(now + HOUR), opts), at(now + HOUR), label('in an hour'));
        assertOk(book(at(now + DAY), opts), at(now + DAY), label('tomorrow'));
        for (const hhmm of ['00:00', wallClock(now, zone).time, wallClock(now + MIN, zone).time, '23:59']) {
          assertOk(book(onDay(364, hhmm), opts), onDay(364, hhmm), label(`364 days ahead at ${hhmm}`));
          assertOk(book(onDay(365, hhmm), opts), onDay(365, hhmm), label(`365 days ahead at ${hhmm}`));
          // beyond it
          assertRejected(book(onDay(366, hhmm), opts), ['date'], label(`366 days ahead at ${hhmm}`));
          assertRejected(book(onDay(730, hhmm), opts), ['date'], label(`two years ahead at ${hhmm}`));
        }
      }
    });
  }

  test('seconds count: the minute that has already started is in the past', () => {
    for (const zone of SPEC_ZONES) {
      const now = Date.parse('2027-01-15T15:00:30.500Z');
      const minute = Date.parse('2027-01-15T15:00:00.000Z');
      const opts = { now: new Date(now), timezone: zone };
      const at = (ms) => ({ ...BASE, ...wallClock(ms, zone) });
      assertRejectedForTiming(book(at(minute), opts), `${zone}: started 30.5 s ago`);
      assertOk(book(at(minute + MIN), opts), at(minute + MIN), `${zone}: starts in 29.5 s`);
    }
    // the very last instant before a start, and the start itself
    for (const [nowIso, ok] of [['2027-01-15T15:59:59.999Z', true], ['2027-01-15T16:00:00.000Z', false]]) {
      const result = book({ ...BASE, date: '2027-01-15', time: '11:00' }, { now: new Date(nowIso), timezone: 'America/Toronto' });
      if (ok) assertOk(result, { ...BASE, date: '2027-01-15', time: '11:00' }, nowIso); else assertRejectedForTiming(result, nowIso);
    }
  });

  test('past and future are judged on the business\'s clock, not UTC', () => {
    // At 03:30 UTC on 15 June it is still the evening of the 14th in Toronto (23:30) and Vancouver (20:30),
    // and already the 15th in London (04:30), Kolkata (09:00) and Sydney (13:30).
    const now = new Date('2027-06-15T03:30:00.000Z');
    const ALREADY_15TH = ['UTC', 'Europe/London', 'Asia/Kolkata', 'Australia/Sydney'];
    const cases = [
      // date, time, zones where that moment is still ahead
      ['2027-06-15', '00:15', ['America/Toronto', 'America/Vancouver']],
      ['2027-06-14', '23:45', ['America/Toronto', 'America/Vancouver']],
      ['2027-06-14', '23:30', ['America/Vancouver']],
      ['2027-06-14', '21:00', ['America/Vancouver']],
      ['2027-06-14', '20:30', []],
      ['2027-06-15', '03:31', ['America/Toronto', 'America/Vancouver', 'UTC']],
      ['2027-06-15', '04:31', ['America/Toronto', 'America/Vancouver', 'UTC', 'Europe/London']],
      ['2027-06-15', '09:01', ['America/Toronto', 'America/Vancouver', 'UTC', 'Europe/London', 'Asia/Kolkata']],
      ['2027-06-15', '13:31', SPEC_ZONES],
      // the far end: 365 days after the 14th is 2028-06-13 (2028 is a leap year), after the 15th 2028-06-14
      ['2028-06-13', '00:00', SPEC_ZONES],
      ['2028-06-13', '20:31', SPEC_ZONES],
      ['2028-06-13', '23:59', SPEC_ZONES],
      ['2028-06-14', '00:00', ALREADY_15TH],
      ['2028-06-14', '03:30', ALREADY_15TH],
      ['2028-06-14', '13:31', ALREADY_15TH],
      ['2028-06-14', '23:59', ALREADY_15TH],
      ['2028-06-15', '00:00', []],
      ['2028-06-15', '13:30', []],
    ];
    for (const [date, hhmm, okZones] of cases) {
      for (const zone of SPEC_ZONES) {
        const result = book({ ...BASE, date, time: hhmm }, { now, timezone: zone });
        if (okZones.includes(zone)) assertOk(result, { ...BASE, date, time: hhmm }, `${date} ${hhmm} in ${zone}`);
        else assertRejectedForTiming(result, `${date} ${hhmm} in ${zone}`);
      }
    }
  });

  test('on the days the clocks change in Toronto', () => {
    const cases = [
      // now, date, time, accepted?
      // 2027-03-14, 01:50 before the clocks go forward (the next real minute after 01:59 is 03:00)
      ['2027-03-14T06:50:00.000Z', '2027-03-14', '01:49', false],
      ['2027-03-14T06:50:00.000Z', '2027-03-14', '01:50', false],
      ['2027-03-14T06:50:00.000Z', '2027-03-14', '01:51', true],
      ['2027-03-14T06:50:00.000Z', '2027-03-14', '03:00', true],
      ['2027-03-14T06:50:00.000Z', '2027-03-14', '03:30', true],
      ['2027-03-14T06:50:00.000Z', '2027-03-13', '23:59', false],
      // 2027-03-14, 03:10 after the change
      ['2027-03-14T07:10:00.000Z', '2027-03-14', '01:59', false],
      ['2027-03-14T07:10:00.000Z', '2027-03-14', '03:05', false],
      ['2027-03-14T07:10:00.000Z', '2027-03-14', '03:10', false],
      ['2027-03-14T07:10:00.000Z', '2027-03-14', '03:11', true],
      ['2027-03-14T07:10:00.000Z', '2027-03-14', '12:00', true],
      // 2027-11-07, 00:45 before the clocks go back
      ['2027-11-07T04:45:00.000Z', '2027-11-07', '00:44', false],
      ['2027-11-07T04:45:00.000Z', '2027-11-07', '00:46', true],
      ['2027-11-07T04:45:00.000Z', '2027-11-07', '02:00', true],
      // 2027-11-07, 02:15 after the change (01:00-01:59 has happened twice by now)
      ['2027-11-07T07:15:00.000Z', '2027-11-07', '00:59', false],
      ['2027-11-07T07:15:00.000Z', '2027-11-07', '01:30', false],
      ['2027-11-07T07:15:00.000Z', '2027-11-07', '02:14', false],
      ['2027-11-07T07:15:00.000Z', '2027-11-07', '02:15', false],
      ['2027-11-07T07:15:00.000Z', '2027-11-07', '02:16', true],
      // the last bookable day is a whole day even when the clocks differ between now and then:
      // from winter time (2027-03-13) to the day the clocks go forward, 2028-03-12 ...
      ['2027-03-13T15:00:00.000Z', '2028-03-12', '00:00', true],
      ['2027-03-13T15:00:00.000Z', '2028-03-12', '10:01', true],
      ['2027-03-13T15:00:00.000Z', '2028-03-12', '23:59', true],
      ['2027-03-13T15:00:00.000Z', '2028-03-13', '00:00', false],
      // ... from summer time (2027-11-06, 23:30) to winter time, 2028-11-05, the day they go back ...
      ['2027-11-07T03:30:00.000Z', '2028-11-05', '00:00', true],
      ['2027-11-07T03:30:00.000Z', '2028-11-05', '01:30', true],
      ['2027-11-07T03:30:00.000Z', '2028-11-05', '23:59', true],
      ['2027-11-07T03:30:00.000Z', '2028-11-06', '00:00', false],
      // ... and from the 23-hour day itself (2027-03-14, 23:59)
      ['2027-03-15T03:59:00.000Z', '2028-03-13', '23:59', true],
      ['2027-03-15T03:59:00.000Z', '2028-03-14', '00:00', false],
    ];
    for (const [nowIso, date, hhmm, ok] of cases) {
      const result = book({ ...BASE, date, time: hhmm }, { now: new Date(nowIso), timezone: 'America/Toronto' });
      if (ok) assertOk(result, { ...BASE, date, time: hhmm }, `now ${nowIso}: ${date} ${hhmm}`);
      else assertRejectedForTiming(result, `now ${nowIso}: ${date} ${hhmm}`);
    }
  });

  test('a time the clocks skip at the start of daylight saving is refused with a message on "time"', () => {
    const cases = [ // zone, date, skipped times, times that exist
      ['America/Toronto', '2027-03-14', ['02:00', '2:00', '02:30', '02:30:00', '02:59'], ['01:59', '03:00', '03:30']],
      ['Europe/London', '2027-03-28', ['01:00', '01:30', '01:59'], ['00:59', '02:00', '02:30']],
      ['Australia/Sydney', '2027-10-03', ['02:00', '02:30', '02:59'], ['01:59', '03:00']],
      ['Australia/Lord_Howe', '2027-10-03', ['02:00', '02:29'], ['01:59', '02:30', '02:59']],
      ['UTC', '2027-03-14', [], ['02:00', '02:30', '02:59']],
      ['Asia/Kolkata', '2027-03-28', [], ['01:30', '02:30']],
    ];
    for (const [zone, date, skipped, real] of cases) {
      const opts = { now: NOW, timezone: zone };
      for (const hhmm of skipped) {
        const result = book({ ...BASE, date, time: hhmm }, opts);
        assertRejected(result, ['time'], `${zone} ${date} ${hhmm}`);
        assert.match(result.fields.time, /clock/i, 'the message says why');
      }
      for (const hhmm of real) assertOk(book({ ...BASE, date, time: hhmm }, opts), { ...BASE, date, time: hhmm }, `${zone} ${date} ${hhmm}`);
    }
    // on the last bookable day as well, and together with other mistakes
    const lastDay = { now: new Date('2027-03-13T15:00:00.000Z'), timezone: 'America/Toronto' };
    assertRejected(book({ ...BASE, date: '2028-03-12', time: '02:30' }, lastDay), ['time'], 'last day');
    assertRejected(book({ ...BASE, name: '', date: '2027-03-14', time: '02:30' }), ['name', 'time'], 'with a missing name');
    // one minute before the change, the skipped times are refused too
    for (const hhmm of ['02:00', '02:59']) {
      assertRejectedForTiming(book({ ...BASE, date: '2027-03-14', time: hhmm }, { now: new Date('2027-03-14T06:59:00.000Z'), timezone: 'America/Toronto' }), hhmm);
    }
  });

  test('without an injected "now" it uses the real clock', async (t) => {
    const opts = { timezone: TEST_TIMEZONE };
    assertOk(validateBooking({ ...BASE, date: dateInDays(2), time: '10:00' }, opts), { ...BASE, date: dateInDays(2), time: '10:00' }, 'in 2 days');
    assertOk(validateBooking({ ...BASE, date: dateInDays(30), time: '9:05' }, opts), { ...BASE, date: dateInDays(30), time: '09:05' }, 'in 30 days');
    assertOk(validateBooking({ ...BASE, date: dateInDays(363), time: '10:00' }, opts), { ...BASE, date: dateInDays(363), time: '10:00' }, 'in 363 days');
    assertRejectedForTiming(validateBooking({ ...BASE, date: dateInDays(-2), time: '10:00' }, opts), '2 days ago');
    assertRejectedForTiming(validateBooking({ ...BASE, date: dateInDays(-400), time: '10:00' }, opts), '400 days ago');
    assertRejectedForTiming(validateBooking({ ...BASE, date: dateInDays(367), time: '10:00' }, opts), 'in 367 days');
    assertRejectedForTiming(validateBooking({ ...BASE, date: dateInDays(800), time: '10:00' }, opts), 'in 800 days');

    // Close to the real "now", with a five-minute margin. Skipped during the few hours a year
    // when the business clock is changing, because clock times are not unique then.
    const now = Date.now();
    if (offsetMinutes(now - 3 * HOUR, TEST_TIMEZONE) !== offsetMinutes(now + 3 * HOUR, TEST_TIMEZONE)) {
      t.diagnostic('clocks are changing in the business timezone right now; near-now checks skipped');
      return;
    }
    const soon = { ...BASE, ...wallClock(now + 5 * MIN, TEST_TIMEZONE) };
    const justGone = { ...BASE, ...wallClock(now - 5 * MIN, TEST_TIMEZONE) };
    assertOk(validateBooking(soon, opts), soon, 'five minutes from now');
    assertRejectedForTiming(validateBooking(justGone, opts), 'five minutes ago');
  });

  test('without an injected "now" the last bookable day is counted from the real date at the business', () => {
    for (let attempt = 1; ; attempt += 1) {
      const today = wallClock(Date.now(), TEST_TIMEZONE).date;
      const last = dateFromIndex(dayIndex(today) + 365);
      const next = dateFromIndex(dayIndex(today) + 366);
      const run = (date, hhmm) => validateBooking({ ...BASE, date, time: hhmm }, { timezone: TEST_TIMEZONE });
      const accepted = [run(last, '00:00'), run(last, '23:59')];
      const refused = [run(next, '00:00'), run(next, '23:59')];
      if (wallClock(Date.now(), TEST_TIMEZONE).date !== today && attempt < 3) continue; // midnight passed meanwhile
      assertOk(accepted[0], { ...BASE, date: last, time: '00:00' }, `${last} 00:00`);
      assertOk(accepted[1], { ...BASE, date: last, time: '23:59' }, `${last} 23:59`);
      for (const result of refused) assertRejected(result, ['date'], next);
      return;
    }
  });
});

describe('validation.js: validateAppointmentUpdate', () => {
  test('all five fields: exactly { ok: true, value } with the cleaned values', () => {
    const result = validateAppointmentUpdate({ name: '  Jane   Doe ', email: ' jane@example.com ', service: 'Development', date: '2027-02-01', time: '9:05' });
    assert.deepEqual(result, { ok: true, value: { name: 'Jane Doe', email: 'jane@example.com', service: 'Development', date: '2027-02-01', time: '09:05' } });
    assert.deepEqual(Object.keys(result), ['ok', 'value']);
  });

  for (const field of FIELDS) {
    test(`only ${field}: accepted values give a value with just that field`, () => {
      for (const [input, kept] of BOOKING_MATRIX[field].good) {
        const result = validateAppointmentUpdate({ [field]: input });
        assertOk(result, { [field]: kept }, `${field}=${show(input)}`);
        assert.deepEqual(Object.getOwnPropertyNames(result.value), [field]);
      }
    });

    test(`only ${field}: refused values are reported on "${field}" only`, () => {
      for (const input of BOOKING_MATRIX[field].bad) {
        const result = validateAppointmentUpdate({ [field]: input });
        assertRejected(result, [field], `${field}=${show(input)}`);
        assert.equal('value' in result, false);
      }
    });
  }

  test('an admin may move an appointment into the past or far ahead', () => {
    for (const date of [...DATE_PAST, ...DATE_TOO_FAR, '2000-01-01', '2100-12-31', dateInDays(-1), dateInDays(-400), dateInDays(0), dateInDays(500)]) {
      assertOk(validateAppointmentUpdate({ date }), { date }, date);
      assertOk(validateAppointmentUpdate({ date, time: '00:00' }), { date, time: '00:00' }, `${date} 00:00`);
    }
    assertOk(validateAppointmentUpdate({ date: '2020-02-29', time: '9:05' }), { date: '2020-02-29', time: '09:05' });
    // but it still has to be a real date and time
    assertRejected(validateAppointmentUpdate({ date: '2021-02-29' }), ['date']);
    assertRejected(validateAppointmentUpdate({ date: '1999-12-31' }), ['date']);
    assertRejected(validateAppointmentUpdate({ date: '2101-01-01' }), ['date']);
    assertRejected(validateAppointmentUpdate({ date: '2020-01-01', time: '24:00' }), ['time']);
  });

  test('drag-and-drop sends just the date and time', () => {
    assertOk(validateAppointmentUpdate({ date: '2027-05-01', time: '14:30' }), { date: '2027-05-01', time: '14:30' });
    assertOk(validateAppointmentUpdate({ date: '2027-05-01', time: '14:30:00' }), { date: '2027-05-01', time: '14:30' });
    assertOk(validateAppointmentUpdate({ time: '7:00' }), { time: '07:00' });
    assertRejected(validateAppointmentUpdate({ date: '2027-05-01', time: '14:60' }), ['time']);
    assertRejected(validateAppointmentUpdate({ date: '2027-05-32', time: '14:30' }), ['date']);
    assertRejected(validateAppointmentUpdate({ date: '2027-05-32', time: '14:60' }), ['date', 'time']);
  });

  test('one bad field refuses the whole edit, and only the bad fields are reported', () => {
    assertRejected(validateAppointmentUpdate({ name: 'Jane Doe', email: 'not-an-email' }), ['email']);
    assertRejected(validateAppointmentUpdate({ name: '', email: 'jane@example.com', service: 'SEO' }), ['name']);
    assertRejected(validateAppointmentUpdate({ name: null, email: null, service: null, date: null, time: null }), FIELDS);
    assertRejected(validateAppointmentUpdate({ name: { $gt: '' }, email: { $ne: null }, service: { $in: ['SEO'] }, date: { $gte: '2000-01-01' }, time: { $exists: true } }), FIELDS);
    assertRejected(validateAppointmentUpdate({ name: 'x'.repeat(101), time: '10:00' }), ['name']);
  });

  test('an empty edit is refused with no fields to point at', () => {
    for (const body of [{}, { other: 1 }, { id: '507f1f77bcf86cd799439011', reminderSentAt: null }, { Name: 'Jane', EMAIL: 'jane@example.com' }, { name: undefined }, { name: undefined, time: undefined },
      undefined, null, '', 'name=Jane', 0, 42, true, [], [{ name: 'Jane' }], () => ({})]) {
      let result;
      assert.doesNotThrow(() => { result = validateAppointmentUpdate(body); }, show(body));
      assertRejected(result, [], show(body));
      assert.equal('value' in result, false, show(body));
    }
  });

  test('explicit null or an empty string is a bad value, not "leave it alone"', () => {
    for (const field of FIELDS) {
      assertRejected(validateAppointmentUpdate({ [field]: null }), [field], `${field}: null`);
      assertRejected(validateAppointmentUpdate({ [field]: '' }), [field], `${field}: ''`);
      assertRejected(validateAppointmentUpdate({ [field]: '   ' }), [field], `${field}: spaces`);
    }
  });

  test('unknown keys never reach the value (no mass assignment)', () => {
    const result = validateAppointmentUpdate({
      name: 'Jane Doe', id: 'x', _id: '507f1f77bcf86cd799439011', createdAt: '2020-01-01', updatedAt: '2020-01-01', reminderSentAt: null, reminderClaimedAt: null,
      reminderRetryAt: null, reminderAttempts: 0, reminderError: null, __v: 7, $set: { email: 'evil@example.org' }, $where: '1', admin: true,
    });
    assertOk(result, { name: 'Jane Doe' });
    assert.deepEqual(Object.getOwnPropertyNames(result.value), ['name']);
  });

  test('"__proto__" in the JSON body is not read as fields', () => {
    assertRejected(validateAppointmentUpdate(JSON.parse('{"__proto__":{"name":"Mallory","email":"m@example.com"}}')), []);
    const result = validateAppointmentUpdate(JSON.parse('{"__proto__":{"name":"Mallory","polluted":"yes"},"constructor":{"prototype":{"polluted":"yes"}},"time":"10:00"}'));
    assertOk(result, { time: '10:00' });
    assert.equal(result.value.name, undefined);
    assert.equal(Object.getPrototypeOf(result.value), Object.prototype);
    assert.equal({}.polluted, undefined);
  });

  test('the input object is not changed', () => {
    const body = { name: '  Jane   Doe ', time: '9:05:00' };
    const copy = structuredClone(body);
    assert.equal(validateAppointmentUpdate(body).ok, true);
    assert.deepEqual(body, copy);
  });

  test('name: tabs and line breaks are either refused or turned into single spaces', () => {
    for (const c of SPACE_CONTROLS) {
      const result = validateAppointmentUpdate({ name: `Jane${c}Doe` });
      if (result.ok) assert.deepEqual(result.value, { name: 'Jane Doe' }, show(c)); else assertRejected(result, ['name'], show(c));
    }
  });

  test('1,500 random partial edits: exactly the supplied fields come back, exactly the bad ones are reported', () => {
    const rand = prng(22);
    let accepted = 0;
    let refused = 0;
    let empty = 0;
    for (let i = 0; i < 1500; i++) {
      const body = {};
      const expected = {};
      const bad = [];
      for (const field of FIELDS) {
        const roll = rand.next();
        if (roll < 0.45) continue; // not part of this edit
        if (roll < 0.9) {
          const [input, kept] = rand.pick(BOOKING_MATRIX[field].good);
          body[field] = input;
          expected[field] = kept;
        } else {
          body[field] = rand.pick(BOOKING_MATRIX[field].bad);
          bad.push(field);
        }
      }
      if (rand.chance(0.3)) body.unknown = 'ignored';
      const result = validateAppointmentUpdate(body);
      if (bad.length) {
        assertRejected(result, bad, `#${i} ${show(body)}`);
        refused += 1;
      } else if (Object.keys(expected).length === 0) {
        assertRejected(result, [], `#${i} ${show(body)}`);
        empty += 1;
      } else {
        assertOk(result, expected, `#${i} ${show(body)}`);
        accepted += 1;
      }
    }
    assert.ok(accepted > 300 && refused > 100 && empty > 5, `accepted ${accepted}, refused ${refused}, empty ${empty}`);
  });
});

describe('validation.js: validateContact', () => {
  const CONTACT_FIELDS = ['name', 'email', 'message'];

  test('a valid message gives exactly { ok: true, value: { name, email, message } }', () => {
    const result = validateContact({ ...CONTACT_BASE });
    assert.deepEqual(result, { ok: true, value: { name: 'Jane Doe', email: 'jane@example.com', message: 'Hello, I would like a quote.' } });
    assert.deepEqual(Object.keys(result), ['ok', 'value']);
    assertOk(validateContact({ name: '  Jane   Doe ', email: ' jane@example.com ', message: '\n  Hello there.\nSecond line.  \n' }),
      { name: 'Jane Doe', email: 'jane@example.com', message: 'Hello there.\nSecond line.' });
  });

  for (const field of CONTACT_FIELDS) {
    test(`${field}: accepted values and what is kept`, () => {
      for (const [input, kept] of CONTACT_MATRIX[field].good) {
        assertOk(validateContact(withField(CONTACT_BASE, field, input)), { ...CONTACT_BASE, [field]: kept }, `${field}=${show(input).slice(0, 80)}`);
      }
    });

    test(`${field}: refused values are reported on "${field}" only`, () => {
      for (const input of [MISSING, undefined, ...CONTACT_MATRIX[field].bad]) {
        const result = validateContact(withField(CONTACT_BASE, field, input));
        assertRejected(result, [field], `${field}=${show(input).slice(0, 80)}`);
        assert.equal('value' in result, false);
      }
    });
  }

  test('message: 2000 characters is the limit, counted after trimming', () => {
    for (const n of [1, 2, 500, 1999, 2000]) assertOk(validateContact({ ...CONTACT_BASE, message: 'm'.repeat(n) }), { ...CONTACT_BASE, message: 'm'.repeat(n) }, `${n}`);
    for (const n of [2001, 2002, 4000, 9000]) assertRejected(validateContact({ ...CONTACT_BASE, message: 'm'.repeat(n) }), ['message'], `${n}`);
    assertOk(validateContact({ ...CONTACT_BASE, message: `\n\n   ${'m'.repeat(2000)}   \n` }), { ...CONTACT_BASE, message: 'm'.repeat(2000) }, '2000 plus outer white space');
    const lines = `${'line\n'.repeat(399)}last!`; // 399 * 5 + 5 = 2000 characters with line breaks inside
    assert.equal(lines.length, 2000);
    assertOk(validateContact({ ...CONTACT_BASE, message: lines }), { ...CONTACT_BASE, message: lines }, '2000 with line breaks');
    assertRejected(validateContact({ ...CONTACT_BASE, message: `${lines}!` }), ['message'], '2001 with line breaks');
  });

  test('message: line breaks, tabs and spacing inside the message are kept as typed', () => {
    const message = 'Hi,\n\n  I need:\n\t- a website\n\t- hosting\r\n\r\nThanks,   Jane';
    assertOk(validateContact({ ...CONTACT_BASE, message }), { ...CONTACT_BASE, message });
  });

  test('several bad fields are all reported together; a non-object body reports all three', () => {
    assertRejected(validateContact({ name: '', email: 'x', message: '' }), CONTACT_FIELDS);
    assertRejected(validateContact({ ...CONTACT_BASE, name: ' ', message: ' ' }), ['name', 'message']);
    assertRejected(validateContact({ ...CONTACT_BASE, email: 'jane@example.com, evil@example.org', message: 'x'.repeat(2001) }), ['email', 'message']);
    assertRejected(validateContact({ name: { $gt: '' }, email: { $gt: '' }, message: { $gt: '' } }), CONTACT_FIELDS);
    assertRejected(validateContact({ name: ['Jane'], email: ['jane@example.com'], message: ['Hello'] }), CONTACT_FIELDS);
    for (const body of [undefined, null, '', 'hello', 0, 42, true, [], [{ ...CONTACT_BASE }], {}, () => ({})]) {
      let result;
      assert.doesNotThrow(() => { result = validateContact(body); }, show(body));
      assertRejected(result, CONTACT_FIELDS, show(body));
    }
  });

  test('unknown and prototype keys are ignored', () => {
    assertOk(validateContact({ ...CONTACT_BASE, subject: 'x', to: 'evil@example.org', cc: 'evil@example.org', bcc: 'evil@example.org', replyTo: 'evil@example.org', html: '<b>x</b>', attachments: [{ path: '/etc/passwd' }], $where: '1' }), { ...CONTACT_BASE });
    const result = validateContact(JSON.parse('{"__proto__":{"polluted":"yes"},"constructor":{"prototype":{"polluted":"yes"}},"name":"Jane Doe","email":"jane@example.com","message":"Hello, I would like a quote."}'));
    assertOk(result, { ...CONTACT_BASE });
    assert.equal({}.polluted, undefined);
    assertRejected(validateContact(JSON.parse('{"__proto__":{"name":"M","email":"m@example.com","message":"hi"}}')), CONTACT_FIELDS);
  });

  test('the visitor\'s name can never add a line to the email that is sent', () => {
    for (const name of ['Jane\r\nBcc: evil@example.org', 'Jane\nSubject: hello', 'Jane\rX-Header: 1', 'Jane\u2028Doe', 'Jane\u2029Doe']) {
      const result = validateContact({ ...CONTACT_BASE, name });
      if (result.ok) assert.doesNotMatch(result.value.name, /[\r\n\u2028\u2029]/, show(name)); else assertRejected(result, ['name'], show(name));
    }
  });

  test('the input object is not changed', () => {
    const body = { name: '  Jane   Doe ', email: ' jane@example.com ', message: '  hi  ' };
    const copy = structuredClone(body);
    assert.equal(validateContact(body).ok, true);
    assert.deepEqual(body, copy);
  });

  test('1,000 random mixes of good and bad fields: exactly the bad ones are reported', () => {
    const rand = prng(23);
    let accepted = 0;
    let refused = 0;
    for (let i = 0; i < 1000; i++) {
      const body = {};
      const expected = {};
      const bad = [];
      for (const field of CONTACT_FIELDS) {
        const roll = rand.next();
        if (roll < 0.75) {
          const [input, kept] = rand.pick(CONTACT_MATRIX[field].good);
          body[field] = input;
          expected[field] = kept;
        } else if (roll < 0.96) {
          body[field] = rand.pick(CONTACT_MATRIX[field].bad);
          bad.push(field);
        } else {
          bad.push(field);
        }
      }
      const result = validateContact(body);
      if (bad.length === 0) {
        assertOk(result, expected, `#${i}`);
        accepted += 1;
      } else {
        assertRejected(result, bad, `#${i} ${show(body).slice(0, 200)}`);
        refused += 1;
      }
    }
    assert.ok(accepted > 200 && refused > 200, `accepted ${accepted}, refused ${refused}`);
  });
});

describe('validation.js: control characters, in all three validators', () => {
  const validators = [
    ['validateBooking', (extra) => book({ ...BASE, ...extra })],
    ['validateAppointmentUpdate', (extra) => validateAppointmentUpdate(extra)],
    ['validateContact', (extra) => validateContact({ ...CONTACT_BASE, ...extra })],
  ];

  test('name: every C0 control character that is not white space, and DEL, is refused', () => {
    assert.equal(CONTROLS.length, 28);
    for (const [label, run] of validators) {
      for (const c of CONTROLS) {
        for (const name of [`Jane${c}Doe`, `${c}Jane Doe`, `Jane Doe${c}`, c, `${c}${c}`]) {
          assertRejected(run({ name }), ['name'], `${label} name=${JSON.stringify(name)}`);
        }
      }
    }
  });

  test('name: every C1 control character, bidi control, zero-width space and word joiner is refused wherever it stands', () => {
    assert.equal(C1_CONTROLS.length, 32);
    assert.equal(BIDI.length, 12);
    for (const [label, run] of validators) {
      for (const c of [...C1_CONTROLS, ...BIDI, ...ZERO_WIDTH]) {
        for (const name of [`Jane${c}Doe`, `${c}Jane Doe`, `Jane Doe${c}`, `Jane ${c} Doe`, c]) {
          assertRejected(run({ name }), ['name'], `${label} ${codes(name)}`);
        }
      }
    }
  });

  test('name: letters and symbols that are drawn as nothing do not count as a visible character', () => {
    const accepted = [];
    for (const [label, run] of validators) {
      // Hangul fillers and the blank Braille pattern: "letters" and a "symbol" without any ink
      for (const name of ['\u3164', '\u115f', '\u1160', '\uffa0', '\u2800', ' \u3164 \u3164 ']) if (run({ name }).ok) accepted.push(`${label}: ${codes(name)}`);
    }
    assert.deepEqual(accepted, [], 'names that look completely empty were accepted');
  });

  test('email: no invisible character of any kind is accepted inside an address', () => {
    // Every character Unicode says is normally not displayed.
    const invisible = [];
    for (let c = 0x80; c <= 0xe0fff; c++) {
      if (c >= 0xd800 && c <= 0xf8ff) c = 0xf900; // surrogates and private use
      if (c === 0x20000) c = 0xe0000; // nothing but ideographs and unassigned planes in between
      const text = String.fromCodePoint(c);
      if (/\p{Default_Ignorable_Code_Point}/u.test(text)) invisible.push(text);
    }
    assert.ok(invisible.length > 300 && invisible.includes('\u200b') && invisible.includes('\ufe0f'), `found ${invisible.length} characters`);
    const accepted = invisible.filter((c) => book({ ...BASE, email: `ja${c}ne@example.com` }).ok);
    assert.deepEqual(accepted.slice(0, 12).map(codes), [], `${accepted.length} of ${invisible.length} invisible characters were accepted in an email address`);
  });

  test('an accepted name never contains a line break, a tab or any other control character, bidi control or zero-width space', () => {
    const rand = prng(24);
    const pieces = ['Jane', 'Doe', ' ', '  ', '\t', '\n', '\r\n', '\v', '\f', '\u0000', '\u001b', '\u007f', '\u0085', '\u009b', '\u202e', '\u2066', '\u061c', '\u200b', '\u2060', '\ufeff', '\u2028', 'é', '-', "O'Neil", '\u00a0'];
    for (let i = 0; i < 1500; i++) {
      let name = '';
      for (let n = rand.int(1, 6); n > 0; n--) name += rand.pick(pieces);
      for (const [label, run] of validators) {
        const result = run({ name });
        if (!result.ok) continue;
        const kept = result.value.name;
        assert.doesNotMatch(kept, /[\u0000-\u001F\u007F-\u009F\u061C\u200B\u200E\u200F\u2028-\u202E\u2060\u2066-\u2069\uFEFF]/, `${label} ${JSON.stringify(name)} -> ${JSON.stringify(kept)}`);
        assert.doesNotMatch(kept, /^\s|\s$|\s\s/, `${label} ${JSON.stringify(name)} -> ${JSON.stringify(kept)}`);
        assert.ok(kept.length >= 1 && kept.length <= 100);
      }
    }
  });
});

describe('validation.js: isValidId', () => {
  test('24 hexadecimal characters, in either case', () => {
    const ids = ['507f1f77bcf86cd799439011', '507F1F77BCF86CD799439011', '507f1F77bcF86Cd799439011', '000000000000000000000000', 'ffffffffffffffffffffffff', 'FFFFFFFFFFFFFFFFFFFFFFFF', '0123456789abcdefABCDEF01'];
    for (let i = 0; i < 20; i++) ids.push(new mongoose.Types.ObjectId().toString());
    for (const id of ids) assert.strictEqual(isValidId(id), true, id);
  });

  test('anything else is not an id', () => {
    const bad = [
      '', ' ', '1', 'abc', '507f1f77bcf86cd79943901', '507f1f77bcf86cd7994390111', '507f1f77bcf86cd79943901g', '507f1f77bcf86cd79943901 ', ' 507f1f77bcf86cd79943901',
      'zzzzzzzzzzzzzzzzzzzzzzzz', 'abcdefghijkl', '123456789012', 'twelve chars', // 12 characters would pass a naive ObjectId check
      ' 507f1f77bcf86cd799439011', '507f1f77bcf86cd799439011 ', '507f1f77bcf86cd799439011\n', '\n507f1f77bcf86cd799439011', '507f1f77bcf86cd799439011\u0000',
      '507f1f77-bcf8-6cd7-9943-9011', '507f1f77bcf86cd799439011/extra', '507f1f77bcf86cd799439011?x=1', '507f1f77bcf86cd799439011,507f1f77bcf86cd799439012',
      '0x507f1f77bcf86cd7994390', '507f1f77bcf86cd7994390.1', '-07f1f77bcf86cd799439011', '+07f1f77bcf86cd799439011', '1e2345678901234567890123x',
      'undefined', 'null', 'NaN', '[object Object]', '../../../etc/passwd', '{"$ne":null}', '{"$oid":"507f1f77bcf86cd799439011"}',
      '５０７f1f77bcf86cd799439011', '507f1f77bcf86cd79943901१',
      '507f1f77bcf86cd799439011507f1f77bcf86cd799439011',
    ];
    for (const id of bad) assert.strictEqual(isValidId(id), false, show(id));
  });

  test('values that are not strings are not ids', () => {
    const bad = [
      undefined, null, 0, 1, 123456789012, 5.07e23, NaN, Infinity, true, false, [], ['507f1f77bcf86cd799439011'], {}, { $ne: null }, { $gt: '' },
      { id: '507f1f77bcf86cd799439011' }, { toString: () => '507f1f77bcf86cd799439011' }, { length: 24 }, Buffer.alloc(12), Buffer.from('507f1f77bcf86cd799439011'),
      () => '507f1f77bcf86cd799439011', Symbol('507f1f77bcf86cd799439011'), new Date(),
    ];
    for (const id of bad) assert.strictEqual(isValidId(id), false, show(id));
    assert.strictEqual(isValidId(), false);
  });
});

// ===========================================================================
// email.js: escapeHtml
// ===========================================================================
describe('email.js: escapeHtml', () => {
  const unescape = (s) => s.replace(/&(amp|lt|gt|quot|#39);/g, (m, name) => ({ amp: '&', lt: '<', gt: '>', quot: '"', '#39': "'" })[name]);

  test('the five characters', () => {
    assert.equal(escapeHtml('&'), '&amp;');
    assert.equal(escapeHtml('<'), '&lt;');
    assert.equal(escapeHtml('>'), '&gt;');
    assert.equal(escapeHtml('"'), '&quot;');
    assert.equal(escapeHtml("'"), '&#39;');
    assert.equal(escapeHtml('&<>"\''), '&amp;&lt;&gt;&quot;&#39;');
    assert.equal(escapeHtml('\'"><&'), '&#39;&quot;&gt;&lt;&amp;');
  });

  test('every occurrence is escaped, not just the first', () => {
    assert.equal(escapeHtml('&&&'), '&amp;&amp;&amp;');
    assert.equal(escapeHtml('<<>>'), '&lt;&lt;&gt;&gt;');
    assert.equal(escapeHtml('""\'\''), '&quot;&quot;&#39;&#39;');
    assert.equal(escapeHtml('a<b>c<d>e'), 'a&lt;b&gt;c&lt;d&gt;e');
    assert.equal(escapeHtml('<'.repeat(1000)), '&lt;'.repeat(1000));
  });

  test('markup and attribute break-outs become harmless text', () => {
    assert.equal(escapeHtml('<script>alert("x")</script>'), '&lt;script&gt;alert(&quot;x&quot;)&lt;/script&gt;');
    assert.equal(escapeHtml('<img src=x onerror=\'alert(1)\'>'), '&lt;img src=x onerror=&#39;alert(1)&#39;&gt;');
    assert.equal(escapeHtml('<a href="https://evil.example">Tom & Jerry</a>'), '&lt;a href=&quot;https://evil.example&quot;&gt;Tom &amp; Jerry&lt;/a&gt;');
    assert.equal(escapeHtml('" onmouseover="alert(1)'), '&quot; onmouseover=&quot;alert(1)');
    assert.equal(escapeHtml("O'Brien & Sons <o'brien@example.com>"), 'O&#39;Brien &amp; Sons &lt;o&#39;brien@example.com&gt;');
    assert.equal(escapeHtml('</p><h1>Hi</h1>'), '&lt;/p&gt;&lt;h1&gt;Hi&lt;/h1&gt;');
  });

  test('null and undefined become an empty string', () => {
    assert.strictEqual(escapeHtml(null), '');
    assert.strictEqual(escapeHtml(undefined), '');
    assert.strictEqual(escapeHtml(), '');
    assert.strictEqual(escapeHtml(''), '');
  });

  test('numbers and other values are turned into text', () => {
    assert.strictEqual(escapeHtml(42), '42');
    assert.strictEqual(escapeHtml(0), '0');
    assert.strictEqual(escapeHtml(-1.5), '-1.5');
    assert.strictEqual(escapeHtml(1e21), '1e+21');
    assert.strictEqual(escapeHtml(NaN), 'NaN');
    assert.strictEqual(escapeHtml(10n), '10');
    assert.strictEqual(escapeHtml(true), 'true');
    assert.strictEqual(escapeHtml(false), 'false');
    assert.strictEqual(escapeHtml(['<a>', '&']), '&lt;a&gt;,&amp;');
    assert.strictEqual(escapeHtml({ toString: () => '<b>bold</b>' }), '&lt;b&gt;bold&lt;/b&gt;');
    assert.strictEqual(escapeHtml({}), '[object Object]');
    assert.strictEqual(escapeHtml(new Date(0)).includes('<'), false);
  });

  test('already-escaped text is escaped again, so it shows exactly as typed', () => {
    assert.equal(escapeHtml('&amp;'), '&amp;amp;');
    assert.equal(escapeHtml('&lt;b&gt;'), '&amp;lt;b&amp;gt;');
    assert.equal(escapeHtml('&quot;'), '&amp;quot;');
    assert.equal(escapeHtml('&#39;'), '&amp;#39;');
    assert.equal(escapeHtml('&#x3C;script&#x3E;'), '&amp;#x3C;script&amp;#x3E;');
    assert.equal(escapeHtml('&nbsp;&copy;'), '&amp;nbsp;&amp;copy;');
    assert.equal(escapeHtml(escapeHtml('<')), '&amp;lt;');
    assert.equal(escapeHtml(escapeHtml('Tom & Jerry')), 'Tom &amp;amp; Jerry');
  });

  test('ordinary text, accents, emoji and line breaks are left alone', () => {
    for (const s of ['Hello World', 'Jane Doe', 'jane@example.com', 'Zoë Müller', '山田 太郎', 'محمد', 'Jo 🚀', 'a\nb\tc\r\n', '100% / 50 = 2; (ok) [x] {y} `z` $1 #2 *3 \\ | ~ ^', ' ', 'Web Design', 'SEO']) {
      assert.strictEqual(escapeHtml(s), s, show(s));
    }
    assert.equal(escapeHtml('SEO & Analytics'), 'SEO &amp; Analytics');
  });

  test('1,000 random strings: nothing dangerous is left, and unescaping gives the original back', () => {
    const rand = prng(31);
    const alphabet = ['&', '<', '>', '"', "'", 'a', 'b', ' ', '/', '=', ';', '#', '3', '9', 'amp', 'lt', 'gt', 'quot', '&#39;', '&amp;', '&lt;', 'é', '🚀', '\n', '\u0000'];
    for (let i = 0; i < 1000; i++) {
      let s = '';
      for (let n = rand.int(0, 30); n > 0; n--) s += rand.pick(alphabet);
      const out = escapeHtml(s);
      assert.equal(typeof out, 'string');
      assert.doesNotMatch(out, /[<>"']/, show(s));
      assert.equal(out.replace(/&(amp|lt|gt|quot|#39);/g, '').includes('&'), false, `stray & in ${show(out)}`);
      assert.equal(unescape(out), s, show(s));
      assert.ok(out.length >= s.length);
    }
  });
});

// ===========================================================================
// The page scripts: public/shared.js, the two calendars and the CSV export of public/admin.js
// ===========================================================================
const appFile = (...parts) => fs.readFileSync(path.join(ROOT, ...parts), 'utf8');
const plain = (value) => JSON.parse(JSON.stringify(value)); // objects made inside a vm context have other prototypes
const VISITOR_ZONES = [ // zone of the visitor's computer, its getTimezoneOffset() on 15 January
  ['America/Toronto', 300], ['Pacific/Kiritimati', -840], ['Pacific/Pago_Pago', 660], ['Asia/Kolkata', -330], ['Europe/London', 0], ['Australia/Sydney', -660],
];

// Runs fn while this process (and so the pretend browser) believes it is in another timezone.
async function inTimezone(zone, offset, fn) {
  const had = process.env.TZ;
  const home = Intl.DateTimeFormat().resolvedOptions().timeZone;
  const offsetBefore = new Date(2027, 0, 15, 12).getTimezoneOffset();
  process.env.TZ = zone;
  try {
    assert.equal(new Date(2027, 0, 15, 12).getTimezoneOffset(), offset, `the clock of this process is really in ${zone}`);
    return await fn();
  } finally {
    process.env.TZ = had ?? home; // Node only notices a changed TZ, not a removed one
    if (had === undefined) delete process.env.TZ;
    assert.equal(new Date(2027, 0, 15, 12).getTimezoneOffset(), offsetBefore, 'the timezone was put back');
  }
}

// A pretend browser page with shared.js loaded: its own clock (page.clock.now), its own language,
// elements that remember what was done to them, and answers to fetch() given by the test (a value,
// or a function that returns one, now or later; undefined stands for a failed request).
function openPage({ now = '2027-01-15T15:00:00.000Z', language = 'en-US', responses = {}, narrow = false, extra = {} } = {}) {
  const elements = new Map();
  const listeners = new Map();
  const listen = (type, fn) => { listeners.set(type, [...(listeners.get(type) || []), fn]); };
  const element = (id) => {
    if (!elements.has(id)) {
      const classes = new Set();
      elements.set(id, {
        id, textContent: '', hidden: false, value: '', scrolledTo: [], classes, buttons: [],
        classList: { add: (c) => classes.add(c), remove: (...cs) => cs.forEach((c) => classes.delete(c)) },
        scrollIntoView(options) { this.scrolledTo.push(options); },
        addEventListener() {},
        // Knows one kind of selector: button[title^="Previous"], alone or several with commas.
        querySelectorAll(selector) {
          const starts = selector.split(',').map((part) => /^button\[title\^="([^"]+)"\]$/.exec(part.trim())[1]);
          return this.buttons.filter((b) => starts.some((start) => b.title.startsWith(start)));
        },
        elements: { date: { value: '' }, time: { value: '' }, fullname: { focused: 0, focus() { this.focused += 1; } } },
      });
    }
    return elements.get(id);
  };
  const page = {
    clock: { now: Date.parse(now) },
    language,
    requests: [],
    document: { body: { dataset: {}, classList: { toggle() {} } }, getElementById: element, addEventListener: listen },
    localStorage: { getItem: () => null, setItem() {} },
    addEventListener: listen,
    matchMedia: () => ({ matches: narrow, addEventListener() {} }),
    async fetch(url) {
      page.requests.push(url);
      const answer = responses[url.split('?')[0]];
      const body = typeof answer === 'function' ? await answer(url) : answer;
      if (body === undefined) throw new Error('no network in this test');
      return { ok: true, status: 200, json: async () => structuredClone(body) };
    },
    element,
    // Fires an event and waits for what the page does because of it.
    fire: (type) => Promise.all((listeners.get(type) || []).map((fn) => fn({ type }))),
    ...extra,
  };
  page.window = page;
  vm.createContext(page);
  vm.runInContext(`{
    const RealDate = Date;
    globalThis.Date = class Date extends RealDate {
      constructor(...args) { if (args.length) super(...args); else super(clock.now); }
      static now() { return clock.now; }
    };
    for (const method of ['toLocaleString', 'toLocaleDateString', 'toLocaleTimeString']) {
      const original = RealDate.prototype[method];
      RealDate.prototype[method] = function (locale, options) { return original.call(this, locale === undefined ? language : locale, options); };
    }
  }`, page);
  vm.runInContext(appFile('public', 'shared.js'), page, { filename: 'shared.js' });
  assert.ok(page.App, 'shared.js defines window.App');
  return page;
}

describe('public/shared.js: times are the business\'s wall-clock times, wherever the visitor is', () => {
  const { App } = openPage();

  test('eventTimes: 60 minutes, across midnight, month ends, leap days, year ends and clock changes', async () => {
    const cases = [
      ['2027-06-15', '09:30', '2027-06-15T09:30:00Z', '2027-06-15T10:30:00Z'],
      ['2027-06-15', '00:00', '2027-06-15T00:00:00Z', '2027-06-15T01:00:00Z'],
      ['2027-06-15', '22:59', '2027-06-15T22:59:00Z', '2027-06-15T23:59:00Z'],
      ['2027-06-15', '23:00', '2027-06-15T23:00:00Z', '2027-06-16T00:00:00Z'],
      ['2027-06-15', '23:59', '2027-06-15T23:59:00Z', '2027-06-16T00:59:00Z'],
      ['2027-06-30', '23:30', '2027-06-30T23:30:00Z', '2027-07-01T00:30:00Z'],
      ['2027-02-28', '23:30', '2027-02-28T23:30:00Z', '2027-03-01T00:30:00Z'],
      ['2028-02-28', '23:30', '2028-02-28T23:30:00Z', '2028-02-29T00:30:00Z'],
      ['2028-02-29', '23:01', '2028-02-29T23:01:00Z', '2028-03-01T00:01:00Z'],
      ['2027-12-31', '23:15', '2027-12-31T23:15:00Z', '2028-01-01T00:15:00Z'],
      // nights on which clocks change somewhere: still one hour on the page
      ['2027-03-14', '01:30', '2027-03-14T01:30:00Z', '2027-03-14T02:30:00Z'],
      ['2027-11-07', '00:30', '2027-11-07T00:30:00Z', '2027-11-07T01:30:00Z'],
      ['2027-11-07', '01:30', '2027-11-07T01:30:00Z', '2027-11-07T02:30:00Z'],
      ['2027-03-28', '01:15', '2027-03-28T01:15:00Z', '2027-03-28T02:15:00Z'],
    ];
    for (const [zone, offset] of VISITOR_ZONES) {
      await inTimezone(zone, offset, () => {
        for (const [date, hhmm, start, end] of cases) assert.deepEqual(plain(App.eventTimes(date, hhmm)), { start, end }, `${date} ${hhmm} for a visitor in ${zone}`);
      });
    }
  });

  test('eventTimes: 600 random appointments match independent arithmetic', async () => {
    const rand = prng(51);
    for (const [zone, offset] of VISITOR_ZONES) {
      await inTimezone(zone, offset, () => {
        for (let i = 0; i < 100; i++) {
          const day = rand.int(FIRST_DAY, LAST_DAY - 1);
          const minute = rand.chance(0.4) ? rand.int(1370, 1439) : rand.int(0, 1439);
          const text = (d, m) => `${dateFromIndex(d + Math.floor(m / 1440))}T${pad2(Math.floor((m % 1440) / 60))}:${pad2(m % 60)}:00Z`;
          const [date, hhmm] = [dateFromIndex(day), text(day, minute).slice(11, 16)];
          assert.deepEqual(plain(App.eventTimes(date, hhmm)), { start: text(day, minute), end: text(day, minute + 60) }, `${date} ${hhmm} in ${zone}`);
        }
      });
    }
  });

  test('businessNow: what the clock at the business shows, whatever the visitor\'s computer is set to', async () => {
    const cases = [ // instant, business timezone, wall clock
      ['2027-01-15T15:00:05.000Z', 'America/Toronto', '2027-01-15T10:00:05'],
      ['2027-07-15T14:00:59.999Z', 'America/Toronto', '2027-07-15T10:00:59'],
      // around midnight at the business: 00, never 24, and the right day
      ['2027-01-15T04:59:59.000Z', 'America/Toronto', '2027-01-14T23:59:59'],
      ['2027-01-15T05:00:00.000Z', 'America/Toronto', '2027-01-15T00:00:00'],
      ['2027-01-15T05:59:59.000Z', 'America/Toronto', '2027-01-15T00:59:59'],
      ['2028-01-01T04:59:59.000Z', 'America/Toronto', '2027-12-31T23:59:59'],
      ['2028-01-01T05:00:00.000Z', 'America/Toronto', '2028-01-01T00:00:00'],
      ['2028-02-29T05:00:00.000Z', 'America/Toronto', '2028-02-29T00:00:00'],
      // the clocks go forward, and back
      ['2027-03-14T06:59:59.000Z', 'America/Toronto', '2027-03-14T01:59:59'],
      ['2027-03-14T07:00:00.000Z', 'America/Toronto', '2027-03-14T03:00:00'],
      ['2027-11-07T05:30:00.000Z', 'America/Toronto', '2027-11-07T01:30:00'],
      ['2027-11-07T06:30:00.000Z', 'America/Toronto', '2027-11-07T01:30:00'],
      ['2027-11-07T07:00:00.000Z', 'America/Toronto', '2027-11-07T02:00:00'],
      // other businesses
      ['2027-01-15T18:30:00.000Z', 'Asia/Kolkata', '2027-01-16T00:00:00'],
      ['2027-01-15T12:59:59.000Z', 'Australia/Sydney', '2027-01-15T23:59:59'],
      ['2027-01-15T13:00:00.000Z', 'Australia/Sydney', '2027-01-16T00:00:00'],
      ['2027-01-15T00:00:00.000Z', 'UTC', '2027-01-15T00:00:00'],
      ['2027-01-15T10:00:00.000Z', 'Pacific/Kiritimati', '2027-01-16T00:00:00'],
      ['2027-01-15T10:59:59.000Z', 'Pacific/Pago_Pago', '2027-01-14T23:59:59'],
    ];
    const page = openPage();
    for (const [zone, offset] of VISITOR_ZONES) {
      await inTimezone(zone, offset, () => {
        for (const [instant, business, expected] of cases) {
          page.clock.now = Date.parse(instant);
          assert.equal(page.App.businessNow(business), expected, `${instant} at a business in ${business}, visitor in ${zone}`);
        }
      });
    }
  });

  test('businessNow: 600 random instants agree with Intl', () => {
    const rand = prng(52);
    const page = openPage();
    for (let i = 0; i < 600; i++) {
      const zone = rand.pick([...SPEC_ZONES, ...EXTRA_ZONES]);
      const ms = rand.int(FIRST_DAY + 1, LAST_DAY - 1) * DAY + rand.int(0, 86399) * 1000 + rand.int(0, 999);
      page.clock.now = ms;
      const p = wallParts(ms, zone);
      assert.equal(page.App.businessNow(zone), `${p.year}-${p.month}-${p.day}T${p.hour}:${p.minute}:${p.second}`, `${zone} at ${new Date(ms).toISOString()}`);
    }
  });

  test('businessNow: without a usable timezone it is the visitor\'s own clock', async () => {
    const page = openPage();
    for (const [zone, offset] of VISITOR_ZONES) {
      await inTimezone(zone, offset, () => {
        for (const instant of ['2027-01-15T15:04:05.000Z', '2027-06-30T23:59:59.000Z', '2027-12-31T10:00:00.000Z']) {
          page.clock.now = Date.parse(instant);
          const { date, time: hhmm } = wallClock(page.clock.now, zone);
          for (const unknown of ['', undefined, null, 'Not/AZone']) {
            assert.equal(page.App.businessNow(unknown), `${date}T${hhmm}:${instant.slice(17, 19)}`, `${show(unknown)} at ${instant} in ${zone}`);
          }
        }
      });
    }
  });

  test('"passed" on the pages (start <= businessNow) means the same as on the server', () => {
    const rand = prng(53);
    const page = openPage();
    let passed = 0;
    let ahead = 0;
    for (let i = 0; i < 600; i++) {
      const zone = rand.pick(SPEC_ZONES);
      const now = Date.UTC(2027, 0, 1) + rand.int(0, 360 * 1440) * MIN + rand.int(0, 59) * 1000;
      if (offsetMinutes(now - 3 * HOUR, zone) !== offsetMinutes(now + 3 * HOUR, zone)) continue; // clock times are not unique around a change
      const start = wallClock(now + rand.int(-90, 90) * MIN, zone);
      page.clock.now = now;
      const onPage = `${start.date}T${start.time}:00` <= page.App.businessNow(zone);
      const onServer = !book({ ...BASE, ...start }, { now: new Date(now), timezone: zone }).ok;
      assert.equal(onPage, onServer, `${zone}: ${start.date} ${start.time} at ${new Date(now).toISOString()}`);
      if (onPage) passed += 1; else ahead += 1;
    }
    assert.ok(passed > 150 && ahead > 150, `passed ${passed}, ahead ${ahead}`);
  });

  const tidy = (text) => text.replace(/[\u00a0\u202f]/g, ' ');

  test('formatWhen: the day and time as written, for visitors in every timezone', async () => {
    const cases = {
      '2026-12-26 14:30': 'Sat, Dec 26, 2026 at 2:30 PM',
      '2027-01-01 00:00': 'Fri, Jan 1, 2027 at 12:00 AM', '2027-01-01 00:59': 'Fri, Jan 1, 2027 at 12:59 AM',
      '2026-12-31 23:59': 'Thu, Dec 31, 2026 at 11:59 PM', '2027-06-15 12:00': 'Tue, Jun 15, 2027 at 12:00 PM',
      '2028-02-29 09:05': 'Tue, Feb 29, 2028 at 9:05 AM', '2027-02-28 23:30': 'Sun, Feb 28, 2027 at 11:30 PM',
      // times that the clock skips or repeats where the visitor lives
      '2027-03-14 02:30': 'Sun, Mar 14, 2027 at 2:30 AM', '2027-11-07 01:30': 'Sun, Nov 7, 2027 at 1:30 AM', '2027-03-28 01:30': 'Sun, Mar 28, 2027 at 1:30 AM',
    };
    for (const [zone, offset] of VISITOR_ZONES) {
      await inTimezone(zone, offset, () => {
        for (const [when, expected] of Object.entries(cases)) assert.equal(tidy(App.formatWhen(...when.split(' '))), expected, `${when} for a visitor in ${zone}`);
      });
    }
  });

  test('formatWhen: every quarter of an hour around midnight, and 400 random dates, say the same as the emails', async () => {
    const short = (date, hhmm) => { // "Saturday, December 26, 2026 at 2:30 PM" -> "Sat, Dec 26, 2026 at 2:30 PM"
      const [weekday, monthDay, rest] = formatForPeople(date, hhmm).split(', ');
      const [month, day] = monthDay.split(' ');
      return `${weekday.slice(0, 3)}, ${month.slice(0, 3)} ${day}, ${rest}`;
    };
    const rand = prng(54);
    for (const [zone, offset] of VISITOR_ZONES) {
      await inTimezone(zone, offset, () => {
        for (let m = 22 * 60; m < 26 * 60; m += 15) {
          const [date, hhmm] = [m < 1440 ? '2027-06-30' : '2027-07-01', `${pad2(Math.floor((m % 1440) / 60))}:${pad2(m % 60)}`];
          assert.equal(tidy(App.formatWhen(date, hhmm)), short(date, hhmm), `${date} ${hhmm} in ${zone}`);
        }
        for (let i = 0; i < 70; i++) {
          const date = dateFromIndex(rand.int(FIRST_DAY, LAST_DAY));
          const hhmm = `${pad2(rand.int(0, 23))}:${pad2(rand.int(0, 59))}`;
          assert.equal(tidy(App.formatWhen(date, hhmm)), short(date, hhmm), `${date} ${hhmm} in ${zone}`);
        }
      });
    }
  });

  test('formatWhen: in the visitor\'s own language, but still the same day and time', async () => {
    for (const [language, pattern] of [['de-DE', /26\..*2026.* 14:30$/], ['en-GB', /26 Dec 2026.* 14:30$/], ['en-CA', /Dec.* 26, 2026.* 2:30 p\.m\.$/], ['ja-JP', /2026年12月26日.*14:30$/]]) {
      const page = openPage({ language });
      for (const [zone, offset] of VISITOR_ZONES) {
        await inTimezone(zone, offset, () => assert.match(tidy(page.App.formatWhen('2026-12-26', '14:30')), pattern, `${language} in ${zone}`));
      }
    }
  });

  test('asSentence: exactly one full stop at the end, also in languages where the time ends with one', () => {
    assert.equal(App.asSentence('SEO on Sat, Dec 26, 2026 at 2:30 PM'), 'SEO on Sat, Dec 26, 2026 at 2:30 PM.');
    assert.equal(App.asSentence('SEO on Sat, Dec 26, 2026 at 2:30 p.m.'), 'SEO on Sat, Dec 26, 2026 at 2:30 p.m.');
    for (const [language, ending] of [['en-CA', 'p.m.'], ['es-MX', 'p.m.'], ['en-US', 'PM.'], ['en-GB', '14:30.'], ['de-DE', '14:30.']]) {
      const page = openPage({ language });
      const text = tidy(page.App.asSentence(page.App.formatWhen('2026-12-26', '14:30')));
      assert.ok(text.endsWith(ending) && !text.endsWith('..'), `${language}: ${text}`);
    }
  });

  test('formatWhen: unusable values are shown as they are, without an error', () => {
    for (const [date, hhmm] of [['nonsense', '10:00'], ['2026-12-26', ''], ['2026-12-26', 'noon'], ['', '']]) {
      assert.equal(App.formatWhen(date, hhmm), `${date} at ${hhmm}`);
    }
  });
});

describe('the calendars on both pages run on the business\'s clock', () => {
  // The part of FullCalendar the pages use: it only keeps the options it is given.
  function openCalendar(file, options) {
    const made = [];
    class Calendar {
      constructor(el, settings) { Object.assign(this, { el, settings, rendered: 0, refetched: 0 }); made.push(this); }
      render() { this.rendered += 1; }
      refetchEvents() { this.refetched += 1; }
    }
    const page = openPage({
      ...options,
      extra: { FullCalendar: { Calendar }, ...options.extra },
      responses: { '/api/config': { timezone: 'America/Toronto', timezoneLabel: 'Eastern Time', today: '2027-01-15', lastBookableDate: '2028-01-15' }, ...options.responses },
    });
    vm.runInContext(appFile('public', file), page, { filename: file });
    return page.fire('DOMContentLoaded').then(() => {
      assert.equal(made.length, 1, `${file} draws one calendar`);
      assert.equal(made[0].rendered, 1);
      return { page, calendar: made[0], settings: made[0].settings };
    });
  }
  const events = (settings, info = {}) => new Promise((resolve, reject) => { settings.events(info, (list) => resolve(plain(list)), reject); });

  const ADMIN = {
    list: [
      { id: 'a1', name: 'Ada', service: 'SEO', date: '2027-01-15', time: '23:30' },
      { id: 'a2', name: 'Bob', service: 'Development', date: '2027-03-14', time: '01:30' },
      { id: 'a3', name: 'Cy', service: 'SEO', date: 'soon', time: 'later' },
    ],
    moves: [],
    opened: [],
    answer: true,
  };
  const Admin = {
    appointments: () => ADMIN.list,
    hasUsableTime: (a) => /^\d{4}-\d{2}-\d{2}$/.test(a.date) && /^\d{2}:\d{2}$/.test(a.time),
    describe: (a) => `${a.name} – ${a.service}`,
    openEditor: (id) => ADMIN.opened.push(id),
    move: async (...args) => { ADMIN.moves.push(args); return ADMIN.answer; },
  };

  for (const [zone, offset] of VISITOR_ZONES) {
    test(`"now" and the drawn times for a visitor and an admin in ${zone}`, async () => {
      await inTimezone(zone, offset, async () => {
        const slots = [{ service: 'SEO', date: '2027-01-15', time: '23:30' }, { service: 'Other', date: '2027-03-14', time: '01:30' }, { service: 'SEO', date: 'x', time: '10:00' }];
        const visitor = await openCalendar('calendar-public.js', { responses: { '/api/public-appointments': slots } });
        const admin = await openCalendar('calendar.js', { extra: { Admin } });
        for (const { page, settings } of [visitor, admin]) {
          assert.equal(settings.timeZone, 'UTC', 'times are drawn exactly as written');
          assert.equal(settings.now(), '2027-01-15T10:00:00');
          page.clock.now = Date.parse('2027-01-16T04:59:59.000Z');
          assert.equal(settings.now(), '2027-01-15T23:59:59', 'the clock keeps running');
          page.clock.now = Date.parse('2027-01-16T05:00:00.000Z');
          assert.equal(settings.now(), '2027-01-16T00:00:00', 'a new day begins when it does at the business');
        }
        const times = [{ start: '2027-01-15T23:30:00Z', end: '2027-01-16T00:30:00Z' }, { start: '2027-03-14T01:30:00Z', end: '2027-03-14T02:30:00Z' }];
        const drawn = await events(visitor.settings, { startStr: '2027-01-10T00:00:00Z', endStr: '2027-01-17T00:00:00Z' });
        assert.deepEqual(drawn.map(({ start, end }) => ({ start, end })), times, 'public calendar');
        assert.deepEqual(drawn.map((e) => e.title), ['Booked – SEO & Analytics', 'Booked']);
        assert.equal(visitor.page.requests.at(-1), '/api/public-appointments?from=2027-01-09&to=2027-01-17', 'only the days on screen, and the evening before');
        assert.deepEqual((await events(admin.settings)).map(({ id, start, end }) => ({ id, start, end })), [{ id: 'a1', ...times[0] }, { id: 'a2', ...times[1] }], 'dashboard calendar');
      });
    });

    test(`clicking a free time on the public calendar is judged on the business's clock for a visitor in ${zone}`, async () => {
      await inTimezone(zone, offset, async () => {
        // It is 10:00 on Friday 15 January 2027 at the business in Toronto.
        const { page, settings } = await openCalendar('calendar-public.js', {});
        const form = page.element('bookingForm');
        const message = page.element('calendarMessage');
        const click = (dateStr, allDay = false) => {
          Object.assign(form.elements.date, { value: '' });
          Object.assign(form.elements.time, { value: '' });
          settings.dateClick({ dateStr, allDay });
          return { date: form.elements.date.value, time: form.elements.time.value, message: message.textContent };
        };
        for (const [dateStr, allDay] of [['2027-01-15T09:30:00Z', false], ['2027-01-15T10:00:00Z', false], ['2027-01-14T23:30:00Z', false], ['2027-01-14', true], ['2026-01-15T12:00:00Z', false]]) {
          const result = click(dateStr, allDay);
          assert.deepEqual([result.date, result.time], ['', ''], `${dateStr} has passed`);
          assert.match(result.message, /already passed/, dateStr);
          assert.ok(message.classes.has('error'));
        }
        for (const [dateStr, date, hhmm] of [['2027-01-15T10:30:00Z', '2027-01-15', '10:30'], ['2027-01-15T23:30:00Z', '2027-01-15', '23:30'], ['2027-01-16T00:00:00Z', '2027-01-16', '00:00'], ['2028-01-15T23:30:00Z', '2028-01-15', '23:30']]) {
          assert.deepEqual(click(dateStr), { date, time: hhmm, message: '' }, dateStr);
        }
        assert.deepEqual(page.element('booking').scrolledTo, [undefined, undefined, undefined, undefined], 'smooth or not is left to the style sheet, which knows who asked for less motion');
        assert.deepEqual(click('2027-01-15', true), { date: '2027-01-15', time: '', message: '' }, 'today without a time');
        assert.deepEqual(click('2028-01-15', true), { date: '2028-01-15', time: '', message: '' }, 'the last bookable day');
        for (const [dateStr, allDay] of [['2028-01-16T00:00:00Z', false], ['2028-01-16', true]]) {
          const result = click(dateStr, allDay);
          assert.deepEqual([result.date, result.time], ['', ''], `${dateStr} is too far ahead`);
          assert.match(result.message, /one year/, dateStr);
        }
      });
    });
  }

  test('the day before the first one on screen is requested too, for bookings that run past midnight', async () => {
    const { page, settings } = await openCalendar('calendar-public.js', { responses: { '/api/public-appointments': [{ service: 'SEO', date: '2027-02-28', time: '23:30' }] } });
    for (const [startStr, endStr, from, to] of [
      ['2027-03-01T00:00:00Z', '2027-03-02T00:00:00Z', '2027-02-28', '2027-03-02'],
      ['2028-03-01T00:00:00Z', '2028-03-08T00:00:00Z', '2028-02-29', '2028-03-08'],
      ['2027-01-01', '2027-02-01', '2026-12-31', '2027-02-01'], // the month view gives days without a time
      ['2027-03-15T00:00:00Z', '2027-03-16T00:00:00Z', '2027-03-14', '2027-03-16'], // after the night the clocks change
    ]) {
      const drawn = await events(settings, { startStr, endStr });
      assert.equal(page.requests.at(-1), `/api/public-appointments?from=${from}&to=${to}`, startStr);
      assert.deepEqual(drawn.map((e) => [e.start, e.end]), [['2027-02-28T23:30:00Z', '2027-03-01T00:30:00Z']], 'the booking of the evening before is handed to the calendar');
    }
  });

  test('a late answer for days the visitor has already left neither shows nor clears a message', async () => {
    // Every request waits until the test answers it: with bookings, or with undefined for a failure.
    const answers = [];
    const { page, settings } = await openCalendar('calendar-public.js', { responses: { '/api/public-appointments': () => new Promise((resolve) => { answers.push(resolve); }) } });
    const message = page.element('calendarMessage');
    const load = (startStr, endStr) => events(settings, { startStr, endStr }).then((list) => list.length, () => 'failed');
    const FAILED = 'Booked times could not be loaded. Please refresh the page.';

    const firstWeek = load('2027-01-10', '2027-01-17');
    const secondWeek = load('2027-01-17', '2027-01-24');
    answers[1]([]);
    assert.equal(await secondWeek, 0);
    answers[0](undefined);
    assert.equal(await firstWeek, 'failed', 'the calendar itself is told, and ignores it');
    assert.equal(message.textContent, '', 'no error for a week that is no longer on screen');

    const thirdWeek = load('2027-01-24', '2027-01-31');
    const fourthWeek = load('2027-01-31', '2027-02-07');
    answers[3](undefined);
    assert.equal(await fourthWeek, 'failed');
    assert.equal(message.textContent, FAILED);
    answers[2]([]);
    assert.equal(await thirdWeek, 0);
    assert.equal(message.textContent, FAILED, 'the week on screen still could not be loaded');
    assert.ok(message.classes.has('error'));

    const again = load('2027-01-31', '2027-02-07');
    answers[4]([]);
    assert.equal(await again, 0);
    assert.equal(message.textContent, '', 'the message goes away once the week on screen is loaded');
  });

  test('without the settings from the server a visitor in any timezone is never told that a time has passed', async () => {
    for (const [zone, offset] of VISITOR_ZONES) {
      await inTimezone(zone, offset, async () => {
        const { page, settings } = await openCalendar('calendar-public.js', { responses: { '/api/config': undefined, '/api/public-appointments': [] } });
        const form = page.element('bookingForm');
        const message = page.element('calendarMessage');
        const own = wallClock(page.clock.now, zone);
        assert.equal(settings.now().slice(0, 16), `${own.date}T${own.time}`, `${zone}: the visitor's own clock is the best guess for drawing "now"`);
        assert.deepEqual(await events(settings, { startStr: '2027-01-10', endStr: '2027-01-17' }), [], 'the calendar still loads');
        // The time on the visitor's own clock, the day before it and a time to come: the server decides.
        for (const [dateStr, hhmm] of [[`${own.date}T00:00:00Z`, '00:00'], [`${addDays(own.date, -1)}T10:00:00Z`, '10:00'], [`${addDays(own.date, 1)}T10:00:00Z`, '10:00']]) {
          settings.dateClick({ dateStr, allDay: false });
          assert.deepEqual([form.elements.date.value, form.elements.time.value, message.textContent], [dateStr.slice(0, 10), hhmm, ''], `${dateStr} for a visitor in ${zone}`);
        }
        settings.dateClick({ dateStr: addDays(own.date, -1), allDay: true });
        assert.deepEqual([form.elements.date.value, message.textContent], [addDays(own.date, -1), ''], 'a day in the month view');
        settings.dateClick({ dateStr: addDays(own.date, 400), allDay: true });
        assert.match(message.textContent, /one year/, 'more than a year ahead is refused in every timezone');
      });
    }
  });

  test('both calendars name their arrow buttons for screen readers, again after every change of view', async () => {
    for (const [file, options] of [['calendar-public.js', {}], ['calendar.js', { extra: { Admin } }]]) {
      const { page, settings } = await openCalendar(file, options);
      const button = (title) => ({ title, attributes: {}, setAttribute(name, value) { this.attributes[name] = value; } });
      const [previous, next, today] = page.element('calendar').buttons = ['Previous week', 'Next week', 'This week'].map(button);
      settings.datesSet();
      assert.deepEqual([previous, next, today].map((b) => b.attributes), [{ 'aria-label': 'Previous week' }, { 'aria-label': 'Next week' }, {}], file);
      previous.title = 'Previous month';
      next.title = 'Next month';
      settings.datesSet();
      assert.deepEqual([previous, next].map((b) => b.attributes['aria-label']), ['Previous month', 'Next month'], file);
    }
  });

  test('both calendars say AM or PM in the week and day views, and load again when an appointment changes', async () => {
    for (const [file, options, event] of [['calendar-public.js', {}, 'appointments:changed'], ['calendar.js', { extra: { Admin } }, 'appointments:loaded']]) {
      const { page, calendar, settings } = await openCalendar(file, options);
      assert.deepEqual(plain(settings.views.timeGrid.eventTimeFormat), { hour: 'numeric', minute: '2-digit', meridiem: 'short' }, file);
      const { refetched } = calendar;
      await page.fire(event);
      assert.equal(calendar.refetched, refetched + 1, `${file} after ${event}`);
    }
  });

  test('dragging an appointment on the dashboard saves the day and time shown on screen', async () => {
    for (const [zone, offset] of VISITOR_ZONES) {
      await inTimezone(zone, offset, async () => {
        const { calendar, settings } = await openCalendar('calendar.js', { extra: { Admin } });
        for (const [startStr, date, hhmm] of [['2027-06-15T14:30:00Z', '2027-06-15', '14:30'], ['2027-06-16T00:00:00Z', '2027-06-16', '00:00'], ['2027-06-15T23:30:00Z', '2027-06-15', '23:30']]) {
          ADMIN.moves.length = 0;
          ADMIN.answer = true;
          await settings.eventDrop({ event: { id: 'a1', startStr } });
          assert.deepEqual(plain(ADMIN.moves), [['a1', date, hhmm]], `${startStr} in ${zone}`);
          ADMIN.answer = false; // refused, for example because the time is taken
          const { refetched } = calendar;
          await settings.eventDrop({ event: { id: 'a1', startStr } });
          assert.equal(calendar.refetched, refetched + 1, 'after a refused move the calendar is drawn from the list again');
        }
        assert.equal(settings.eventDurationEditable, false, 'appointments cannot be stretched');
      });
    }
  });
});

describe('public/admin.js: CSV export', () => {
  // The two functions as they are in the file, run with just what they need around them.
  const source = appFile('public', 'admin.js');
  function functionText(name) {
    const found = [...source.matchAll(new RegExp(`^  function ${name}\\([\\s\\S]*?^  \\}$`, 'gm'))];
    assert.equal(found.length, 1, `public/admin.js has one function ${name}`);
    return found[0][0];
  }
  const csvCell = vm.runInNewContext(`(${functionText('csvCell').trim()})`);

  // A small CSV reader (RFC 4180) for any separator, as a spreadsheet program would read it.
  function readCsv(text, separator) {
    const rows = [[]];
    let i = 0;
    while (i < text.length) {
      let cell = '';
      if (text[i] === '"') {
        i += 1;
        for (;;) {
          assert.ok(i < text.length, 'every quote is closed');
          if (text[i] === '"' && text[i + 1] === '"') { cell += '"'; i += 2; } else if (text[i] === '"') { i += 1; break; } else { cell += text[i]; i += 1; }
        }
      } else {
        while (i < text.length && text[i] !== separator && text[i] !== '\r' && text[i] !== '\n') { cell += text[i]; i += 1; }
      }
      rows.at(-1).push(cell);
      if (i >= text.length) break;
      if (text[i] === separator) { i += 1; if (i === text.length) rows.at(-1).push(''); continue; }
      assert.equal(text.slice(i, i + 2), '\r\n', `after a cell comes a separator or the end of the line, not ${show(text.slice(i, i + 5))}`);
      i += 2;
      if (i < text.length) rows.push([]);
    }
    return rows;
  }
  // What a spreadsheet would run instead of show: a formula sign first, also after blanks or invisible characters.
  const runsAsFormula = (cell) => /^[\s\p{C}]*[=+\-@＝＋－＠]/u.test(cell);

  test('ordinary values are quoted and otherwise unchanged', () => {
    const cases = [
      ['Jane Doe', '"Jane Doe"'], ['jane@example.com', '"jane@example.com"'], ['SEO & Analytics', '"SEO & Analytics"'], ['2027-02-01', '"2027-02-01"'], ['09:05', '"09:05"'],
      ['', '""'], [null, '""'], [undefined, '""'], [0, '"0"'], [42, '"42"'], [false, '"false"'],
      ['Zoë Müller-O\'Brien 山田 🚀', '"Zoë Müller-O\'Brien 山田 🚀"'], ['a=b+c-d@e', '"a=b+c-d@e"'], ['1-2', '"1-2"'], ["'quoted'", '"\'quoted\'"'],
      ['Ada – SEO on 2027-02-01 at 09:05', '"Ada – SEO on 2027-02-01 at 09:05"'],
    ];
    for (const [value, expected] of cases) assert.equal(csvCell(value), expected, show(value));
  });

  test('quotes are doubled, so a value cannot end its cell early', () => {
    assert.equal(csvCell('"'), '""""');
    assert.equal(csvCell('Bob "Bobby" Tables'), '"Bob ""Bobby"" Tables"');
    assert.equal(csvCell('","=1+1","'), '""",""=1+1"",""\"');
    assert.equal(csvCell('x"\r\n"=1+1'), '"x""\r\n""=1+1"');
  });

  test('anything a spreadsheet would run as a formula becomes plain text', () => {
    const FORMULAS = [
      '=1+1', '=HYPERLINK("https://evil.test","click")', '+1+1', '-1+1', '@SUM(A1:A9)', "=cmd|' /C calc'!A0", "+cmd|' /C calc'!A0", '=', '+', '-', '@', '-5', '+1 416 555 0100', '@home',
      ' =1+1', '   =1+1', '\t=1+1', '\r=1+1', '\n=1+1', '\r\n =1+1', '\u00a0=1+1', '\u3000=1+1', '\u2003@x', '\ufeff=1+1', '\u200b=1+1', '\u200e=1+1', '\u202e=1+1', '\u0000=1+1', '\u0001+1', '\u0085-1', '\u00ad=1', '\u2060=1',
      '＝1+1', '＋1', '－1', '＠SUM(A1)', ' ＝1+1', '==1', '=\u200b1', -5, -0.5,
    ];
    for (const value of FORMULAS) {
      const cell = csvCell(value);
      const [[read]] = readCsv(cell, ',');
      assert.equal(read, `'${value}`, `${show(value)}: the apostrophe that marks text, then the value as it was`);
      assert.equal(runsAsFormula(read), false, show(value));
    }
  });

  test('each value stays in its own cell whichever separator the spreadsheet uses', () => {
    const row = ['a,b', 'a;b', 'a\tb', 'a|b', 'line 1\nline 2', 'line 1\r\nline 2', '"', '""', '";"', '","', '"\t"', 'x;=1+1', 'x,=1+1', 'x\t=1+1', 'x\n=1+1', '', ' spaced ', 'plain'];
    for (const separator of [',', ';', '\t', '|']) {
      const line = row.map(csvCell).join(separator);
      assert.deepEqual(readCsv(line, separator), [row], `separator ${show(separator)}`);
    }
  });

  test('2,000 random values: one cell each, never a formula, and nothing lost', () => {
    const rand = prng(61);
    const pieces = ['=', '+', '-', '@', '＝', '"', '""', "'", ',', ';', '\t', '\r', '\n', '\r\n', ' ', '\u00a0', '\u200b', '\ufeff', 'a', 'B', '1', 'é', '山', '🚀', 'SUM(A1)', '|'];
    let guarded = 0;
    for (let i = 0; i < 500; i++) {
      const row = Array.from({ length: 4 }, () => Array.from({ length: rand.int(0, 6) }, () => rand.pick(pieces)).join(''));
      const separator = rand.pick([',', ';', '\t']);
      const [read, ...more] = readCsv(row.map(csvCell).join(separator), separator);
      assert.equal(more.length, 0, show(row));
      assert.equal(read.length, row.length, show(row));
      read.forEach((cell, n) => {
        assert.equal(runsAsFormula(cell), false, show(row[n]));
        const expected = runsAsFormula(row[n]) ? `'${row[n]}` : row[n];
        if (expected !== row[n]) guarded += 1;
        assert.equal(cell, expected);
      });
    }
    assert.ok(guarded > 200, `formulas met: ${guarded}`);
  });

  test('the downloaded file: a byte order mark, one line per row, every cell quoted', () => {
    const saved = [];
    const link = { click() { saved.push({ name: this.download, url: this.href }); }, remove() {} };
    const page = {
      Blob: class { constructor(parts, options) { this.text = parts.join(''); this.type = options.type; } },
      URL: { createObjectURL: (blob) => { page.blob = blob; return 'blob:test'; }, revokeObjectURL() {} },
      document: { createElement: () => link, body: { appendChild() {} } },
      setTimeout: () => 0,
    };
    vm.createContext(page);
    vm.runInContext(`${functionText('csvCell')}\n${functionText('downloadCsv')}`, page);
    page.downloadCsv('appointments.csv', ['Name', 'Email'], [['Zoë "Z" Müller', 'zoe@example.com'], ['=1+1', null]]);
    assert.deepEqual(saved, [{ name: 'appointments.csv', url: 'blob:test' }]);
    assert.match(page.blob.type, /^text\/csv\b.*utf-8/i);
    assert.equal(page.blob.text, '\ufeff"Name","Email"\r\n"Zoë ""Z"" Müller","zoe@example.com"\r\n"\'=1+1",""\r\n');
    assert.deepEqual(readCsv(page.blob.text.slice(1), ','), [['Name', 'Email'], ['Zoë "Z" Müller', 'zoe@example.com'], ["'=1+1", '']]);
  });
});

// ===========================================================================
// auth.js: createRateLimiter
// ===========================================================================
describe('auth.js: clientKey', () => {
  const key = (ip) => clientKey({ ip });

  test('an IPv4 address is its own key, in both ways of writing it', () => {
    for (const ip of ['203.0.113.7', '127.0.0.1', '0.0.0.0', '255.255.255.255', '::ffff:203.0.113.7', '::FFFF:203.0.113.7']) assert.equal(key(ip), ip);
  });

  test('every way of writing the addresses of one /64 gives one key', () => {
    const blocks = [
      ['2001:db8:1:2::', '2001:db8:1:2::1', '2001:db8:1:2:0:0:0:1', '2001:0db8:0001:0002:0000:0000:0000:0001', '2001:DB8:1:2::ABCD', '2001:db8:1:2:ffff:ffff:ffff:ffff', '2001:db8:1:2:3:4:5::'],
      ['2001:db8:1::', '2001:db8:1::1', '2001:db8:1:0:ffff::', '2001:db8:1:0:1:2:3:4', '2001:db8:1::1:2:3:4'],
      ['2001:db8::', '2001:db8::1', '2001:db8:0:0:9::', '2001:db8::5:6:7:8'],
      ['2001::', '2001::1', '2001:0:0:0:1::'],
      ['::', '::1', '0:0:0:0:0:0:0:1', '::5:6:7:8', '0::ffff'],
      ['0:0:0:1::', '::1:0:0:0:0', '::1:5:6:7:8'],
      ['1:2:3:4:5:6:7:8', '1:2:3:4::', '1:2:3:4:5:6:7::', '1:2:3:4::8'],
      ['::2:3:4:5:6:7:8', '0:2:3:4::'],
      ['fe80::1', 'fe80::1%eth0', 'fe80::1%12', 'fe80::2%eth1'], // with the network card it came in on
    ];
    const keys = blocks.map((addresses) => {
      const found = new Set(addresses.map(key));
      assert.equal(found.size, 1, `${addresses.join(', ')} -> ${[...found].join(', ')}`);
      return [...found][0];
    });
    assert.equal(new Set(keys).size, blocks.length, `different blocks have different keys: ${keys.join(', ')}`);
  });

  test('3,000 random pairs of public addresses: one key exactly when Node counts them to the same /64', () => {
    const rand = prng(61);
    // Public IPv6 addresses begin with 2 or 3.
    const group = (i) => (i === 0 ? rand.pick([0x2001, 0x2a00, rand.int(0x2000, 0x3fff)]) : rand.pick([0, 0, 0, 1, 0xffff, rand.int(0, 0xffff)]));
    const write = (groups) => {
      const texts = groups.map((g) => (rand.chance(0.3) ? g.toString(16).padStart(4, '0') : g.toString(16))).map((t) => (rand.chance(0.3) ? t.toUpperCase() : t));
      // Leave out one run of zeros, sometimes.
      const runs = [];
      for (let i = 0; i < 8; i++) for (let j = i; j < 8 && groups[j] === 0; j++) runs.push([i, j]);
      if (!runs.length || rand.chance(0.2)) return texts.join(':');
      const [i, j] = rand.pick(runs);
      return `${texts.slice(0, i).join(':')}::${texts.slice(j + 1).join(':')}`;
    };
    let same = 0;
    for (let n = 0; n < 3000; n++) {
      const a = Array.from({ length: 8 }, (_, i) => group(i));
      const b = a.map((g, i) => (i < 4 ? g : group(i)));
      const changed = rand.int(0, 7); // half of the time one of the first four groups differs
      if (changed < 4) b[changed] = group(changed);
      const [first, second] = [write(a), write(b)];
      const block = new net.BlockList();
      block.addSubnet(first, 64, 'ipv6');
      const together = block.check(second, 'ipv6');
      assert.equal(key(first) === key(second), together, `${first} (${key(first)}) and ${second} (${key(second)})`);
      same += together ? 1 : 0;
    }
    assert.ok(same > 1000 && same < 2500, `${same} pairs in one block`);
  });

  test('without an address from Express the one of the connection counts, and without any the request still has a key', () => {
    assert.equal(clientKey({ socket: { remoteAddress: '203.0.113.7' } }), '203.0.113.7');
    assert.equal(clientKey({ ip: undefined, socket: { remoteAddress: '2001:db8:1:2::9' } }), key('2001:db8:1:2::1'));
    assert.equal(clientKey({ ip: '203.0.113.8', socket: { remoteAddress: '10.0.0.1' } }), '203.0.113.8');
    for (const req of [{}, { socket: {} }, { socket: null }]) assert.equal(clientKey(req), 'unknown');
  });
});

describe('auth.js: createRateLimiter', () => {
  const T0 = Date.UTC(2027, 0, 15, 15, 0, 0);
  const fakeClock = (t) => {
    t.mock.timers.enable({ apis: ['Date'], now: T0 });
    assert.equal(Date.now(), T0, 'the clock is under test control');
    return { advance: (ms) => t.mock.timers.tick(ms), set: (ms) => t.mock.timers.setTime(ms) };
  };

  test('a key that has done nothing is not limited', () => {
    const limiter = createRateLimiter({ max: 3, windowMs: 60000 });
    assert.strictEqual(limiter.retryAfter('203.0.113.7'), 0);
    assert.strictEqual(limiter.retryAfter('203.0.113.7'), 0, 'asking does not count as an event');
    assert.strictEqual(limiter.retryAfter(''), 0);
  });

  test('under the limit: up to max-1 events leave the key free', () => {
    for (const max of [2, 3, 5, 20]) {
      const limiter = createRateLimiter({ max, windowMs: 60000 });
      for (let i = 1; i < max; i++) {
        limiter.record('k');
        assert.strictEqual(limiter.retryAfter('k'), 0, `max ${max}: after ${i} events`);
      }
    }
  });

  test('at the limit: the max-th event blocks the key', () => {
    for (const max of [1, 2, 3, 5, 20]) {
      const limiter = createRateLimiter({ max, windowMs: 60000 });
      for (let i = 0; i < max - 1; i++) limiter.record('k');
      assert.strictEqual(limiter.retryAfter('k'), 0, `max ${max}: one short of the limit`);
      limiter.record('k');
      const wait = limiter.retryAfter('k');
      assert.ok(Number.isInteger(wait) && wait >= 1 && wait <= 60, `max ${max}: blocked, retry in ${wait}s`);
    }
  });

  test('over the limit: further events keep it blocked', () => {
    const limiter = createRateLimiter({ max: 3, windowMs: 60000 });
    for (let i = 0; i < 10; i++) limiter.record('k');
    const wait = limiter.retryAfter('k');
    assert.ok(Number.isInteger(wait) && wait >= 1 && wait <= 60, `retry in ${wait}s`);
    assert.strictEqual(limiter.retryAfter('other'), 0);
  });

  test('retryAfter is the number of whole seconds until the oldest event leaves the window', (t) => {
    const clock = fakeClock(t);
    const limiter = createRateLimiter({ max: 5, windowMs: 15 * 60000 });
    for (let i = 0; i < 5; i++) limiter.record('k');
    assert.strictEqual(limiter.retryAfter('k'), 900, 'straight away: the whole 15 minutes');
    clock.advance(1);
    assert.strictEqual(limiter.retryAfter('k'), 900, 'rounded up');
    clock.advance(999);
    assert.strictEqual(limiter.retryAfter('k'), 899, 'after one second');
    clock.set(T0 + 60000);
    assert.strictEqual(limiter.retryAfter('k'), 840, 'after one minute');
    clock.set(T0 + 899000);
    assert.strictEqual(limiter.retryAfter('k'), 1);
    clock.set(T0 + 899001);
    assert.strictEqual(limiter.retryAfter('k'), 1, 'never 0 while still blocked');
    clock.set(T0 + 899999);
    assert.strictEqual(limiter.retryAfter('k'), 1, 'never 0 while still blocked');
    clock.set(T0 + 900000);
    assert.strictEqual(limiter.retryAfter('k'), 0, 'free once the window has passed');
  });

  test('one-hour and sub-second windows report sensible seconds', (t) => {
    const clock = fakeClock(t);
    const hour = createRateLimiter({ max: 1, windowMs: 3600000 });
    hour.record('k');
    assert.strictEqual(hour.retryAfter('k'), 3600);
    clock.advance(1800000);
    assert.strictEqual(hour.retryAfter('k'), 1800);
    const short = createRateLimiter({ max: 1, windowMs: 150 });
    short.record('k');
    assert.strictEqual(short.retryAfter('k'), 1, 'at least one second');
    const odd = createRateLimiter({ max: 1, windowMs: 2500 });
    odd.record('k');
    assert.strictEqual(odd.retryAfter('k'), 3);
    clock.advance(600);
    assert.strictEqual(odd.retryAfter('k'), 2);
    clock.advance(1000);
    assert.strictEqual(odd.retryAfter('k'), 1);
    clock.advance(899);
    assert.strictEqual(odd.retryAfter('k'), 1);
    clock.advance(1);
    assert.strictEqual(odd.retryAfter('k'), 0);
  });

  test('window expiry to the millisecond (150 ms window)', (t) => {
    const clock = fakeClock(t);
    const limiter = createRateLimiter({ max: 2, windowMs: 150 });
    limiter.record('k');
    limiter.record('k');
    assert.strictEqual(limiter.retryAfter('k'), 1);
    clock.advance(149);
    assert.strictEqual(limiter.retryAfter('k'), 1, '149 ms: still blocked');
    clock.advance(1);
    assert.strictEqual(limiter.retryAfter('k'), 0, '150 ms: free again');
    // and it is a fresh allowance, not a permanent pass
    limiter.record('k');
    assert.strictEqual(limiter.retryAfter('k'), 0);
    limiter.record('k');
    assert.strictEqual(limiter.retryAfter('k'), 1);
  });

  test('the window slides: each event expires on its own schedule', (t) => {
    const clock = fakeClock(t);
    const limiter = createRateLimiter({ max: 3, windowMs: 60000 });
    limiter.record('k'); // T0
    clock.advance(10000);
    limiter.record('k'); // T0 + 10 s
    clock.advance(10000);
    limiter.record('k'); // T0 + 20 s
    assert.strictEqual(limiter.retryAfter('k'), 40, 'blocked until the first event is a minute old');
    clock.advance(39999);
    assert.strictEqual(limiter.retryAfter('k'), 1);
    clock.advance(1); // T0 + 60 s: the first event has left the window
    assert.strictEqual(limiter.retryAfter('k'), 0);
    limiter.record('k'); // T0 + 60 s, now holding 10 s, 20 s and 60 s
    assert.strictEqual(limiter.retryAfter('k'), 10, 'blocked until the second event leaves');
    clock.advance(10000); // T0 + 70 s
    assert.strictEqual(limiter.retryAfter('k'), 0);
    clock.advance(60000); // everything has expired
    assert.strictEqual(limiter.retryAfter('k'), 0);
    limiter.record('k');
    limiter.record('k');
    assert.strictEqual(limiter.retryAfter('k'), 0, 'old events no longer count');
    limiter.record('k');
    assert.strictEqual(limiter.retryAfter('k'), 60);
  });

  test('more events than the limit: still blocked while max of them are inside the window', (t) => {
    const clock = fakeClock(t);
    const limiter = createRateLimiter({ max: 2, windowMs: 1000 });
    limiter.record('k'); // T0
    clock.advance(100);
    limiter.record('k'); // T0 + 100
    clock.advance(100);
    limiter.record('k'); // T0 + 200 (one more than the limit)
    clock.set(T0 + 999);
    assert.ok(limiter.retryAfter('k') >= 1, 'three events in the window');
    clock.set(T0 + 1000);
    assert.ok(limiter.retryAfter('k') >= 1, 'two events still in the window');
    clock.set(T0 + 1099);
    assert.ok(limiter.retryAfter('k') >= 1, 'two events still in the window');
    clock.set(T0 + 1100);
    assert.strictEqual(limiter.retryAfter('k'), 0, 'only one event left');
  });

  test('asking again and again does not extend a block', (t) => {
    const clock = fakeClock(t);
    const limiter = createRateLimiter({ max: 1, windowMs: 10000 });
    limiter.record('k');
    for (let s = 0; s < 10; s++) {
      assert.strictEqual(limiter.retryAfter('k'), 10 - s, `after ${s}s`);
      clock.advance(1000);
    }
    assert.strictEqual(limiter.retryAfter('k'), 0);
  });

  test('reset clears a key at once, and only that key', (t) => {
    const clock = fakeClock(t);
    const limiter = createRateLimiter({ max: 2, windowMs: 60000 });
    for (const key of ['a', 'b']) { limiter.record(key); limiter.record(key); }
    assert.strictEqual(limiter.retryAfter('a'), 60);
    assert.strictEqual(limiter.retryAfter('b'), 60);
    limiter.reset('a');
    assert.strictEqual(limiter.retryAfter('a'), 0, 'a is free');
    assert.strictEqual(limiter.retryAfter('b'), 60, 'b is untouched');
    // a starts from zero again: a full allowance
    limiter.record('a');
    assert.strictEqual(limiter.retryAfter('a'), 0);
    limiter.record('a');
    assert.strictEqual(limiter.retryAfter('a'), 60);
    clock.advance(1000);
    // resetting below the limit also wipes the count
    const partial = createRateLimiter({ max: 3, windowMs: 60000 });
    partial.record('k');
    partial.record('k');
    partial.reset('k');
    partial.record('k');
    partial.record('k');
    assert.strictEqual(partial.retryAfter('k'), 0, 'two events after a reset, limit three');
    assert.doesNotThrow(() => limiter.reset('never-seen'));
    assert.doesNotThrow(() => limiter.reset(undefined));
    assert.strictEqual(limiter.retryAfter('never-seen'), 0);
  });

  test('keys are independent, including odd ones', () => {
    const limiter = createRateLimiter({ max: 1, windowMs: 60000 });
    const keys = ['127.0.0.1', '127.0.0.2', '::1', '::ffff:127.0.0.1', '203.0.113.7', 'unknown', '', ' ', '__proto__', 'constructor', 'toString', 'hasOwnProperty', '127.0.0.10', '127.0.0.100'];
    for (const key of keys) assert.strictEqual(limiter.retryAfter(key), 0, `fresh ${show(key)}`);
    keys.forEach((key, i) => {
      limiter.record(key);
      assert.ok(limiter.retryAfter(key) >= 1, `${show(key)} is blocked`);
      for (const later of keys.slice(i + 1)) assert.strictEqual(limiter.retryAfter(later), 0, `${show(later)} is not affected by ${show(key)}`);
    });
    assert.equal({}.polluted, undefined);
  });

  test('separate limiters do not share anything', () => {
    const logins = createRateLimiter({ max: 1, windowMs: 60000 });
    const bookings = createRateLimiter({ max: 1, windowMs: 60000 });
    logins.record('1.2.3.4');
    assert.ok(logins.retryAfter('1.2.3.4') >= 1);
    assert.strictEqual(bookings.retryAfter('1.2.3.4'), 0);
    bookings.record('1.2.3.4');
    logins.reset('1.2.3.4');
    assert.strictEqual(logins.retryAfter('1.2.3.4'), 0);
    assert.ok(bookings.retryAfter('1.2.3.4') >= 1);
  });

  test('undo takes back the latest record, so the place is free again', (t) => {
    const clock = fakeClock(t);
    const limiter = createRateLimiter({ max: 2, windowMs: 60000 });
    limiter.record('k'); // T0
    clock.advance(10000);
    limiter.record('k'); // T0 + 10 s
    assert.strictEqual(limiter.retryAfter('k'), 50);
    limiter.undo('k');
    assert.strictEqual(limiter.retryAfter('k'), 0, 'one place free');
    clock.advance(5000);
    limiter.record('k'); // T0 + 15 s
    assert.strictEqual(limiter.retryAfter('k'), 45, 'the first record is still there: it was the latest that was taken back');
    clock.set(T0 + 60000);
    assert.strictEqual(limiter.retryAfter('k'), 0, 'the first record has expired');
    limiter.record('k');
    assert.strictEqual(limiter.retryAfter('k'), 15, 'the record made after the undo counts until its own time is up');
  });

  test('undo brings a key back to nothing, never below', () => {
    const limiter = createRateLimiter({ max: 2, windowMs: 60000 });
    limiter.record('k');
    limiter.undo('k');
    assert.strictEqual(limiter.retryAfter('k'), 0);
    for (let i = 0; i < 5; i++) assert.doesNotThrow(() => limiter.undo('k'));
    limiter.record('k');
    assert.strictEqual(limiter.retryAfter('k'), 0, 'one record');
    limiter.record('k');
    assert.ok(limiter.retryAfter('k') >= 1, 'extra undos gave no extra allowance');
    for (const key of ['never-seen', '', undefined, '__proto__']) assert.doesNotThrow(() => limiter.undo(key), show(key));
    assert.strictEqual(limiter.retryAfter('never-seen'), 0);
  });

  test('undo touches only its own key', () => {
    const limiter = createRateLimiter({ max: 1, windowMs: 60000 });
    for (const key of ['a', 'b']) limiter.record(key);
    limiter.undo('a');
    assert.strictEqual(limiter.retryAfter('a'), 0);
    assert.ok(limiter.retryAfter('b') >= 1);
    limiter.undo('c');
    assert.ok(limiter.retryAfter('b') >= 1);
  });

  test('undo after the window has passed does nothing, and the next record counts in full', (t) => {
    const clock = fakeClock(t);
    const limiter = createRateLimiter({ max: 1, windowMs: 1000 });
    limiter.record('k');
    clock.advance(1000);
    assert.doesNotThrow(() => limiter.undo('k'));
    limiter.record('k');
    assert.strictEqual(limiter.retryAfter('k'), 1, 'a full window from now');
    clock.advance(999);
    assert.strictEqual(limiter.retryAfter('k'), 1);
    clock.advance(1);
    assert.strictEqual(limiter.retryAfter('k'), 0);
  });

  test('a burst handled as the app does: never more than max succeed, and refused requests use nothing up', () => {
    // Every request checks and takes a place at once; the outcome is only known later, in any order.
    for (const [seed, max] of [[71, 1], [72, 3], [73, 20]]) {
      const rand = prng(seed);
      const limiter = createRateLimiter({ max, windowMs: 3600000 });
      let succeeded = 0;
      let tooMany = 0;
      let refused = 0;
      const pending = [];
      const settle = () => {
        const [willSucceed] = pending.splice(rand.int(0, pending.length - 1), 1);
        if (willSucceed) succeeded += 1; else { limiter.undo('visitor'); refused += 1; }
      };
      for (let i = 0; i < 400; i++) {
        if (limiter.retryAfter('visitor')) tooMany += 1;
        else { limiter.record('visitor'); pending.push(rand.chance(0.15)); }
        assert.ok(succeeded + pending.length <= max, `max ${max}: ${succeeded} done and ${pending.length} under way`);
        while (pending.length && rand.chance(0.6)) settle();
      }
      while (pending.length) settle();
      assert.equal(succeeded, max, `max ${max}: exactly the allowance`);
      assert.ok(refused > max && tooMany > 20, `refused ${refused}, too many ${tooMany}`);
      assert.ok(limiter.retryAfter('visitor') >= 1);
    }
    // only refused requests: the allowance is untouched
    const limiter = createRateLimiter({ max: 2, windowMs: 3600000 });
    for (let i = 0; i < 100; i++) {
      assert.strictEqual(limiter.retryAfter('visitor'), 0, `after ${i} refused requests`);
      limiter.record('visitor');
      limiter.undo('visitor');
    }
  });

  test('used the way the app uses it, it matches a simple model over 6,000 random steps and really reaches the limit', (t) => {
    const clock = fakeClock(t);
    const rand = prng(41);
    for (const { max, windowMs } of [{ max: 5, windowMs: 15 * 60000 }, { max: 1, windowMs: 1000 }, { max: 20, windowMs: 3600000 }]) {
      const limiter = createRateLimiter({ max, windowMs });
      const model = new Map(); // key -> timestamps of recorded events
      // Three keys share the steps, so most steps are much shorter than windowMs / max: the keys
      // really reach their limit. Now and then a long pause empties the window again.
      const shortSteps = [0, 0, 1, 7, 250, windowMs / max / 50, windowMs / max / 10, windowMs / max / 4].map(Math.floor);
      const longSteps = [999, 1000, 1001, windowMs / max, windowMs / 2, windowMs - 1, windowMs].map(Math.floor);
      let now = Date.now();
      let blocked = 0;
      let allowed = 0;
      let undone = 0;
      let waited = 0;
      for (let step = 0; step < 2000; step++) {
        now += rand.pick(rand.chance(0.04) ? longSteps : shortSteps);
        clock.set(now);
        const key = rand.pick(['a', 'b', 'c']);
        const live = (model.get(key) || []).filter((at) => now - at < windowMs);
        model.set(key, live);
        const expected = live.length >= max ? Math.max(1, Math.ceil((live[0] + windowMs - now) / 1000)) : 0;
        const wait = limiter.retryAfter(key);
        assert.strictEqual(wait, expected, `max ${max}, window ${windowMs}, step ${step}, key ${key}`);
        if (wait > 0) {
          blocked += 1;
          // waiting exactly that long is enough
          if (rand.chance(0.1)) {
            now += wait * 1000;
            clock.set(now);
            assert.strictEqual(limiter.retryAfter(key), 0, `free after waiting the ${wait}s it asked for`);
            model.set(key, live.filter((at) => now - at < windowMs));
            waited += 1;
          }
          continue;
        }
        allowed += 1;
        const roll = rand.next();
        if (roll < 0.03) {
          limiter.reset(key); // e.g. a successful login
          model.set(key, []);
        } else {
          limiter.record(key); // e.g. a failed login, a booking
          model.get(key).push(now);
          if (roll < 0.25) { // e.g. a booking that was refused
            limiter.undo(key);
            model.get(key).pop();
            undone += 1;
          }
        }
      }
      const counts = `max ${max}: blocked ${blocked}, allowed ${allowed}, undone ${undone}, waited ${waited}`;
      assert.ok(blocked > 100 && allowed > 100 && undone > 20 && waited > 10, counts);
      t.diagnostic(counts);
    }
  });

  test('real time: a 150 ms window blocks, then frees the key by itself', async () => {
    const windowMs = 150;
    const limiter = createRateLimiter({ max: 2, windowMs });
    const started = Date.now();
    limiter.record('k');
    limiter.record('k');
    const wait = limiter.retryAfter('k');
    const other = limiter.retryAfter('someone-else');
    if (Date.now() - started < windowMs) assert.strictEqual(wait, 1, 'blocked inside the window');
    assert.strictEqual(other, 0);
    const recordedBy = Date.now();
    while (Date.now() - recordedBy < windowMs + 40) await sleep(20);
    assert.strictEqual(limiter.retryAfter('k'), 0, 'free after the window');
    // usable again up to the limit
    const again = Date.now();
    limiter.record('k');
    const afterOne = limiter.retryAfter('k');
    limiter.record('k');
    const afterTwo = limiter.retryAfter('k');
    assert.strictEqual(afterOne, 0);
    if (Date.now() - again < windowMs) assert.strictEqual(afterTwo, 1, 'blocked again at the limit');
    // long enough for the limiter's own clean-up timer to run a few times without upsetting anything
    await sleep(windowMs * 2 + 60);
    assert.strictEqual(limiter.retryAfter('k'), 0);
    assert.strictEqual(limiter.retryAfter('someone-else'), 0);
  });
});
