// The login page and the dashboard in a real browser, used the way the owner uses them.
//
// Each suite has its own app and database, so the suites run side by side; the tests of one
// suite run one after the other. All of them share one browser, in which every page is a
// separate person. After each test the pages are asked whether anything went wrong in them:
// an uncaught error or a Content-Security-Policy violation fails the test.
//
// Without a browser everything is skipped; without cdn.jsdelivr.net, the tests of the calendar.
import { test, describe, before, after, beforeEach, afterEach } from 'node:test';
import assert from 'node:assert/strict';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { isDeepStrictEqual } from 'node:util';
import mongoose from 'mongoose';
import { findBrowser, launchBrowser, PATIENCE_MS, whyNoBrowser } from './helpers/browser.js';
import {
  ROOT, startMongo, startMailSink, startApp, client, dateInDays, sleep, TEST_ADMIN_PASSWORD, TEST_TIMEZONE,
} from './helpers/harness.js';

const CDN = 'https://cdn.jsdelivr.net/';
const calendarFiles = findBrowser() ? await downloadCalendar() : null;
const needsCalendar = { skip: calendarFiles ? false : 'cdn.jsdelivr.net cannot be reached, so there is no calendar' };

// The calendar's files are downloaded once and then given to every page from memory. The
// browser still checks them against the integrity hashes in the page.
async function downloadCalendar() {
  const page = fs.readFileSync(path.join(ROOT, 'views', 'admin.html'), 'utf8');
  const urls = page.match(/https:\/\/cdn\.jsdelivr\.net\/[^"]+/g);
  try {
    return new Map(await Promise.all(urls.map(async (url) => {
      const res = await fetch(url, { signal: AbortSignal.timeout(15000) });
      if (!res.ok) throw new Error(`${url} answered ${res.status}`);
      return [url, { type: res.headers.get('content-type'), body: await res.text(), headers: { 'Access-Control-Allow-Origin': '*' } }];
    })));
  } catch {
    return null;
  }
}

// --- Dates: most tests use next week, so that every day is in the future and in one week.
// On a Saturday it is the week after that, because next week could begin during the tests ---
const addDays = (date, n) => new Date(Date.parse(date) + n * 86400000).toISOString().slice(0, 10);
const TODAY = dateInDays(0);
const daysToSunday = 7 - new Date(TODAY).getUTCDay();
const nextWeek = (weekday) => addDays(TODAY, (daysToSunday > 1 ? daysToSunday : 8) + weekday);
const [SUN, MON, TUE, WED, THU, FRI, SAT] = [0, 1, 2, 3, 4, 5, 6].map(nextWeek);

// "14:30" -> "2:30pm", as the calendar writes it
const clock = (time) => `${Number(time.slice(0, 2)) % 12 || 12}${time.slice(2)}${time < '12' ? 'am' : 'pm'}`;
// The date and time on the clock of the business.
const businessClock = (moment) => new Intl.DateTimeFormat('sv-SE', { timeZone: TEST_TIMEZONE, dateStyle: 'short', timeStyle: 'short' }).format(moment).split(' ');

// The same day, counted on from the month before: "2026-12-29" -> "2026-11-59". A program that
// does not notice that this date is impossible ends up on the real one.
function impossible(date) {
  const lastDayBefore = addDays(`${date.slice(0, 7)}-01`, -1);
  return `${lastDayBefore.slice(0, 8)}${Number(lastDayBefore.slice(8)) + Number(date.slice(8))}`;
}

// The next date on which the business puts its clocks forward: 02:30 does not exist that night.
function nextSpringForward() {
  const noonUtc = (date) => Number(businessClock(new Date(`${date}T12:00:00Z`))[1].slice(0, 2));
  let date = addDays(TODAY, 2);
  while (noonUtc(date) <= noonUtc(addDays(date, -1))) date = addDays(date, 1);
  return date;
}

// --- Waiting: until something is as it should be, or fail and show the difference ---
async function becomes(read, expected, message) {
  const deadline = Date.now() + PATIENCE_MS;
  for (;;) {
    const value = await read();
    if (isDeepStrictEqual(value, expected)) return;
    if (Date.now() > deadline) assert.deepEqual(value, expected, message);
    await sleep(40);
  }
}
async function says(page, selector, pattern) {
  const deadline = Date.now() + PATIENCE_MS;
  for (;;) {
    const text = await page.text(selector).catch(() => null); // the page may be changing
    if (text !== null && pattern.test(text)) return text;
    if (Date.now() > deadline) assert.match(String(text), pattern);
    await sleep(40);
  }
}
const announces = (page, pattern) => says(page, '#adminStatus', pattern);

// --- Reading the dashboard ---
// The list: [date, time, name, email, service, reminder] of every row.
const rows = (page) => page.run(() => [...document.querySelectorAll('#appointmentsTable tbody tr')]
  .map((row) => [...row.cells].slice(0, 6).map((cell) => cell.textContent)));
const names = async (page) => (await rows(page)).map((row) => row[2]);
const history = (page) => page.run(() => [...document.querySelectorAll('#logsTable tbody tr')]
  .map((row) => [...row.cells].map((cell) => cell.textContent.replace(/\s+/g, ' '))));
// The calendar: "2026-12-29 10:00am Ava – Web Design" for every appointment that starts in it.
const drawn = (page) => page.run(() => [...document.querySelectorAll('#calendar .fc-event-start:not(.fc-event-mirror)')]
  .map((el) => `${el.closest('[data-date]').dataset.date} ${el.querySelector('.fc-event-time').textContent.split(' - ')[0]} ${el.title}`)
  .sort());
const shows = (page, ...expected) => becomes(() => drawn(page), expected.sort(), 'the calendar');
const editorIsOpen = (page) => page.run(() => !document.getElementById('editModal').hidden);
const editorCloses = (page) => page.waitFor(() => document.getElementById('editModal').hidden);
const formValues = (page) => page.run(() => ['name', 'email', 'service', 'date', 'time'].map((key) => document.getElementById(`edit-${key}`).value));
// What the control with the keyboard focus is called.
const focused = (page) => page.run(() => {
  const el = document.activeElement;
  if (el === document.body) return 'nothing';
  return el.getAttribute('aria-label') || el.labels?.[0]?.textContent.trim() || el.title || el.textContent.trim();
});
const changesSent = (page) => page.requests.filter((r) => r.method === 'PUT').map((r) => JSON.parse(r.body));
// How many requests to this address the page has had an answer to.
const finished = (page, url) => page.run((end) => performance.getEntriesByType('resource').filter((r) => r.name.endsWith(end)).length, url);
const pathOf = (page) => page.run(() => window.location.pathname + window.location.search);
const pageWidth = (page) => page.run(() => document.documentElement.scrollWidth);

// --- Using the dashboard ---
const editButton = (name) => `#appointmentsTable button[aria-label^="Edit appointment for ${name} "]`;
async function edit(page, name) {
  await page.waitFor((button) => document.querySelector(button), editButton(name));
  await page.click(editButton(name));
  await page.waitFor(() => !document.getElementById('editModal').hidden);
}
// Opens an appointment from the control that shows it, with the keyboard.
async function openByKeyboard(page, control) {
  await page.waitFor((sel) => document.querySelector(sel), control);
  await page.run((sel) => document.querySelector(sel).focus(), control);
  await page.key('Enter');
  await page.waitFor(() => !document.getElementById('editModal').hidden);
}
const inCalendar = (name) => `#calendar .fc-event[title^="${name} "]`;
// The page has done everything that it had planned for right after the last event.
const settled = (page) => page.run(() => new Promise((resolve) => { setTimeout(() => setTimeout(resolve)); }));
// Makes a change and waits until the list and the calendar have been drawn again.
async function redrawnAfter(page, change) {
  await page.run(() => { document.querySelector('#appointmentsTable table').dataset.old = 'yes'; });
  await change();
  await page.waitFor(() => !document.querySelector('#appointmentsTable table')?.dataset.old);
  await settled(page);
}
// Presses the buttons of the edit window with the keyboard, starting from its first field.
async function deleteByKeyboard(page) {
  for (let i = 0; i < 2; i += 1) await page.key('Tab', { shift: true }); // backwards: Cancel, Delete
  await page.key('Enter');
  await page.key('Tab', { shift: true });
  assert.equal(await focused(page), 'Yes, delete');
  await page.key('Enter');
}
// Makes a change that the server refuses, waits for the message and the fresh list, and gives up.
async function refusedThenEscape(page, message) {
  await redrawnAfter(page, async () => {
    await page.key('Enter');
    await says(page, '#editError', message);
  });
  assert.equal(await focused(page), 'Save');
  await page.key('Escape');
  await settled(page);
  assert.equal(await editorIsOpen(page), false);
}
// Turns the week view until the week that the tests use is on screen.
async function turnToNextWeek(page) {
  const firstDay = () => document.querySelector('.fc-timegrid-col[data-date]').dataset.date;
  for (let shown = await page.run(firstDay); shown < SUN;) {
    await page.click('.fc-next-button');
    shown = await page.waitFor((before) => {
      const { date } = document.querySelector('.fc-timegrid-col[data-date]').dataset;
      return date !== before && date;
    }, shown);
  }
}
const scrollCalendarTo = (page, time) => page.run((t) => {
  window.scrollTo(0, 0);
  const row = document.querySelector(`.fc-timegrid-slot-lane[data-time="${t}:00"]`);
  row.closest('.fc-scroller').scrollTop += row.getBoundingClientRect().top - row.closest('.fc-scroller').getBoundingClientRect().top;
}, time);
// A point near the start of an appointment at this day and time, in the week view.
const slot = (page, date, time) => page.run((d, t) => {
  const column = document.querySelector(`.fc-timegrid-col[data-date="${d}"]`).getBoundingClientRect();
  const row = document.querySelector(`.fc-timegrid-slot-lane[data-time="${t}:00"]`).getBoundingClientRect();
  return { x: column.left + column.width / 2, y: row.top + 10 };
}, date, time);
const dragInWeek = async (page, from, to) => page.drag(await slot(page, ...from), await slot(page, ...to));
// Carries an appointment to another place and keeps holding it; the function that is returned lets go.
async function carryInWeek(page, from, to, below = 0) {
  const [start, end] = [await slot(page, ...from), await slot(page, ...to)];
  end.y += below;
  await page.mouse('hover', start.x, start.y);
  await page.mouse('mousePressed', start.x, start.y);
  for (let step = 1; step <= 5; step += 1) await page.mouse('mouseMoved', start.x + ((end.x - start.x) * step) / 5, start.y + ((end.y - start.y) * step) / 5);
  await page.waitFor((date) => document.querySelector(`[data-date="${date}"] .fc-event-mirror`), to[0]);
  return () => page.mouse('mouseReleased', end.x, end.y);
}
// In the month view: takes hold of a part of an appointment and carries it from one day to another.
async function dragInMonth(page, title, from, to) {
  const points = await page.run((name, start, end) => {
    const cell = (date) => document.querySelector(`.fc-daygrid-day[data-date="${date}"]`).getBoundingClientRect();
    const bar = [...document.querySelectorAll('.fc-daygrid-event')].find((el) => el.title.startsWith(name)).getBoundingClientRect();
    const x = cell(start).left + 20;
    const y = bar.top + bar.height / 2;
    return [{ x, y }, { x: x + cell(end).left - cell(start).left, y: y + cell(end).top - cell(start).top }];
  }, title, from, to);
  await page.drag(...points);
}
const showMonth = async (page) => {
  await page.run(() => window.scrollTo(0, 0));
  await page.click('.fc-dayGridMonth-button');
  await page.waitFor(() => document.querySelector('.fc-dayGridMonth-view .fc-daygrid-event'));
};

let browser;
let mongo;
let mail;

// One app with its own database, and the pages opened on it.
async function startRig(name) {
  const mongoUri = mongo.uri(name);
  const app = await startApp({ mongoUri, smtpPort: mail.port });
  const db = await mongoose.createConnection(mongoUri).asPromise();
  const appointments = db.collection('appointments');
  const logs = db.collection('logs');
  const sessions = db.collection('sessions');
  const downloads = fs.mkdtempSync(path.join(os.tmpdir(), 'appointment-app-downloads-'));
  let pages = [];

  const rig = {
    baseUrl: app.baseUrl,
    appointments,
    logs,
    sessions,

    // Stores appointments directly, so they can also be in the past or impossible.
    async book(...list) {
      const docs = list.map((a) => ({ email: `${a.name?.toLowerCase()}@mail.test`, createdAt: new Date(), updatedAt: new Date(), ...a }));
      const { insertedIds } = await appointments.insertMany(docs);
      return Object.values(insertedIds).map(String);
    },
    async stored(id) {
      const a = await appointments.findOne({ _id: new mongoose.Types.ObjectId(id) });
      return a && [a.name, a.email, a.service, a.date, a.time];
    },
    // The same owner on another device.
    async otherDevice() {
      const device = client(app.baseUrl);
      assert.equal((await device.login()).status, 200);
      return device;
    },

    // `calendar` answers the requests for the calendar's files; null lets them go to the real CDN.
    // Requests to the app can be answered by page.answer (see intercept() in helpers/browser.js).
    async open(url, { loggedIn = true, waitForLoad = true, calendar = (file) => calendarFiles?.get(file) ?? 'fail', ...settings } = {}) {
      const page = await browser.newPage({ height: 1000, locale: 'en-US', ...settings });
      pages.push(page);
      // Several pages are in use at once; each must believe that it is the one in front.
      await page.cdp('Emulation.setFocusEmulationEnabled', { enabled: true });
      if (loggedIn) {
        const { jar } = await rig.otherDevice();
        await page.cdp('Network.setCookie', { name: 'admin_session', value: jar.get('admin_session'), url: app.baseUrl, httpOnly: true, sameSite: 'Strict' });
      }
      if (calendar) await page.intercept((request) => (request.url.startsWith(CDN) ? calendar(request.url) : page.answer?.(request)));
      await page.goto(app.baseUrl + url, { waitForLoad });
      return page;
    },
    // The dashboard with its list loaded and, when there is a calendar, next week in view.
    async dashboard(settings) {
      const page = await rig.open('/admin.html', settings);
      await page.waitFor(() => document.getElementById('appointmentsTable').childElementCount);
      if (await page.run(() => Boolean(document.querySelector('.fc-timeGridWeek-view')))) {
        await turnToNextWeek(page);
      }
      return page;
    },
    // Presses an export button and returns the name and the text of the file that arrives.
    async download(page, button) {
      const folder = fs.mkdtempSync(path.join(downloads, 'file-'));
      await page.cdp('Page.setDownloadBehavior', { behavior: 'allow', downloadPath: folder });
      await page.click(button);
      const deadline = Date.now() + PATIENCE_MS;
      for (;;) {
        const file = fs.readdirSync(folder).find((f) => f.endsWith('.csv') && fs.statSync(path.join(folder, f)).size);
        if (file) return [file, fs.readFileSync(path.join(folder, file), 'utf8')];
        if (Date.now() > deadline) assert.fail(`No file was downloaded. The page says: ${await page.text('#adminStatus')}`);
        await sleep(40);
      }
    },

    clear: () => Promise.all([appointments, logs, sessions].map((collection) => collection.deleteMany({}))),
    async closePages() {
      const closing = pages;
      pages = [];
      await Promise.all(closing.map((page) => page.close()));
      return closing.flatMap((page) => page.errors);
    },
    async stop() {
      await db.close();
      await app.stop();
      fs.rmSync(downloads, { recursive: true, force: true });
    },
  };
  return rig;
}

let suites = 0;
function suite(title, define) {
  describe(title, { concurrency: 1 }, () => {
    const rig = {};
    suites += 1;
    const database = `browser_admin_${suites}`;
    before(async () => { Object.assign(rig, await startRig(database)); });
    after(() => rig.stop?.());
    beforeEach(() => rig.clear());
    afterEach(async () => assert.deepEqual(await rig.closePages(), [], 'errors in the browser'));
    define(rig);
  });
}

// Puts functions into the page that measure contrast (WCAG) as it is on screen: colours are
// blended with everything behind them, and faded elements are counted as faded.
const addMeasures = (page) => page.run(() => {
  const parse = (text) => { const [r, g, b, a = 1] = text.match(/[\d.]+/g).map(Number); return [r, g, b, a]; };
  const over = ([r, g, b, a], under) => [r, g, b].map((c, i) => c * a + under[i] * (1 - a));
  const parents = (el) => (el ? [...parents(el.parentElement), el] : []);
  const behind = (el) => parents(el).reduce((under, at) => over(parse(getComputedStyle(at).backgroundColor), under), [255, 255, 255]);
  const brightness = (colour) => {
    const [r, g, b] = colour.map((c) => (c / 255 <= 0.04045 ? c / 255 / 12.92 : ((c / 255 + 0.055) / 1.055) ** 2.4));
    return 0.2126 * r + 0.7152 * g + 0.0722 * b;
  };
  const contrast = (one, two) => {
    const [dark, light] = [brightness(one), brightness(two)].sort((x, y) => x - y);
    return (light + 0.05) / (dark + 0.05);
  };
  window.textContrast = (el) => {
    const [r, g, b, a] = parse(getComputedStyle(el).color);
    const opacity = parents(el).reduce((product, at) => product * Number(getComputedStyle(at).opacity), a);
    return contrast(over([r, g, b, opacity], behind(el)), behind(el));
  };
  // The line around the control that has the keyboard focus (0 when there is none).
  window.focusContrast = () => {
    const el = document.activeElement.id === 'themeSwitch' ? document.querySelector('.slider') : document.activeElement;
    const { outlineStyle, outlineWidth, outlineColor } = getComputedStyle(el);
    if (outlineStyle === 'none' || Number.parseFloat(outlineWidth) < 2) return 0;
    return contrast(over(parse(outlineColor), behind(el.parentElement)), behind(el.parentElement));
  };
});

describe('login and dashboard in a browser', { concurrency: true, timeout: 180000, skip: findBrowser() ? false : whyNoBrowser() }, () => {
  before(async () => {
    [browser, mongo, mail] = await Promise.all([launchBrowser(), startMongo(), startMailSink()]);
  });
  after(async () => {
    await browser?.close();
    await mail?.stop();
    await mongo?.stop();
  });

  suite('logging in and out', (rig) => {
    test('an empty and a wrong password are explained, and the right one opens the dashboard', async () => {
      await rig.book({ name: 'Ava', service: 'SEO', date: TUE, time: '10:00' });
      const page = await rig.open('/login.html', { loggedIn: false });
      assert.equal(await focused(page), 'Admin password');
      assert.equal(await page.text('#loginError'), '');

      await page.key('Enter');
      await says(page, '#loginError', /^Please enter the admin password\.$/);
      assert.equal(page.requests.filter((r) => r.method === 'POST').length, 0, 'an empty password is not sent');

      await page.type('#password', 'not the password');
      await page.key('Enter');
      await says(page, '#loginError', /^Incorrect password$/);
      assert.equal(await page.run(() => document.querySelector('#loginForm button').disabled), false);

      // The wrong password is selected, so typing replaces it.
      await page.cdp('Input.insertText', { text: TEST_ADMIN_PASSWORD });
      await page.click('#loginForm button');
      await page.waitFor(() => window.location.pathname === '/admin.html');
      await becomes(() => names(page), ['Ava']);
    });

    test('each page leads to the other one when it is not needed', async () => {
      const [loggedIn, stranger] = await Promise.all([rig.open('/login.html'), rig.open('/admin.html', { loggedIn: false })]);
      assert.equal(await pathOf(loggedIn), '/admin.html');
      assert.equal(await pathOf(stranger), '/login.html');
      assert.equal(await stranger.text('#loginError'), '', 'nothing has expired');
    });

    test('a login that does not reach the server is explained and can be tried again', async () => {
      const page = await rig.open('/login.html', { loggedIn: false });
      page.answer = (request) => (request.method === 'POST' ? 'fail' : null);
      await page.type('#password', TEST_ADMIN_PASSWORD);
      await page.key('Enter');
      await says(page, '#loginError', /^Could not reach the server\./);
      page.answer = null;
      await page.key('Enter');
      await page.waitFor(() => window.location.pathname === '/admin.html');
    });

    test('after logging out, Back does not show the dashboard again', async () => {
      await rig.book({ name: 'Ava', service: 'SEO', date: TUE, time: '10:00' });
      const page = await rig.dashboard();
      await page.click('#logoutBtn');
      await page.waitFor(() => window.location.pathname === '/login.html' && document.readyState === 'complete');
      assert.equal(await rig.sessions.countDocuments(), 0, 'the session is gone on the server too');

      await page.run(() => { window.beforeBack = true; window.history.back(); });
      await page.waitFor(() => !window.beforeBack && document.readyState === 'complete');
      await page.waitFor(() => window.location.pathname === '/login.html');
      assert.doesNotMatch(await page.text('body'), /Ava/);
    });

    // Last, because this address stays locked out of this app.
    test('after five wrong passwords even the right one has to wait', async () => {
      const page = await rig.open('/login.html', { loggedIn: false });
      for (let attempt = 1; attempt <= 5; attempt += 1) {
        await page.type('#password', `guess ${attempt}`);
        await page.key('Enter');
        await becomes(() => finished(page, '/api/login'), attempt);
        await says(page, '#loginError', /^Incorrect password$/);
      }
      await page.type('#password', TEST_ADMIN_PASSWORD);
      await page.key('Enter');
      await says(page, '#loginError', /^Too many failed login attempts\. Please try again in 15 minutes\.$/);
      assert.equal(await pathOf(page), '/login.html');
    });
  });

  suite('list and calendar', (rig) => {
    test('both show the same appointments, with the calendar from the real CDN', needsCalendar, async () => {
      await rig.book(
        { name: 'Ava', service: 'Web Design', date: TUE, time: '10:00' },
        { name: 'Bob', service: 'SEO', date: TUE, time: '10:00' },
        { name: 'Cleo', service: 'Development', date: SAT, time: '13:30' },
        { name: 'Dan', service: 'Web Design', date: SUN, time: '08:00' },
        { name: 'Eve', service: 'SEO', date: THU, time: '23:30' },
      );
      const page = await rig.dashboard({ calendar: null });
      const list = await rows(page);
      assert.deepEqual(list.map((row) => row.join(' | ')), [
        `${SUN} | 08:00 | Dan | dan@mail.test | Web Design | —`,
        `${TUE} | 10:00 | Ava | ava@mail.test | Web Design | —`,
        `${TUE} | 10:00 | Bob | bob@mail.test | SEO & Analytics | —`,
        `${THU} | 23:30 | Eve | eve@mail.test | SEO & Analytics | —`,
        `${SAT} | 13:30 | Cleo | cleo@mail.test | Development | —`,
      ]);
      await shows(page, ...list.map(([date, time, name, , service]) => `${date} ${clock(time)} ${name} – ${service}`));
      assert.deepEqual(await page.run(() => ['prev', 'next'].map((which) => document.querySelector(`.fc-${which}-button`).getAttribute('aria-label'))), ['Previous week', 'Next week']);
    });

    // Finding 31
    test('an owner in another timezone sees every time on the clock of the business', async () => {
      const [pastDate, pastTime] = businessClock(Date.now() - 3600000);
      const [soonDate, soonTime] = businessClock(Date.now() + 3600000);
      await rig.book(
        { name: 'Past', service: 'SEO', date: pastDate, time: pastTime },
        { name: 'Soon', service: 'SEO', date: soonDate, time: soonTime },
        { name: 'Ava', service: 'SEO', date: TUE, time: '10:00', reminderSentAt: new Date('2026-12-24T03:30:00Z') },
      );
      await rig.logs.insertOne({ action: 'create', details: 'Ava', timestamp: '2026-12-24T08:52:20.000Z' });
      const page = await rig.dashboard({ timezone: 'Asia/Tokyo' });
      assert.match(await says(page, '#timezoneNote', /./), /^All times are in Eastern/);
      assert.equal((await rows(page)).at(-1)[5].replace(/\s/g, ' '), 'Sent 12/23/2026, 10:30:00 PM');
      assert.deepEqual(await page.run(() => [...document.querySelectorAll('#appointmentsTable tr.past')].map((row) => row.cells[2].textContent)), ['Past']);
      await page.click('#showLogsBtn');
      await becomes(async () => (await history(page))[0]?.[0], '12/24/2026, 3:52:20 AM');
    });

    test('an owner in another timezone drags an appointment to the time that is shown', needsCalendar, async () => {
      const [ava] = await rig.book({ name: 'Ava', service: 'SEO', date: TUE, time: '10:00' });
      const page = await rig.dashboard({ timezone: 'Asia/Tokyo' });
      await shows(page, `${TUE} 10:00am Ava – SEO & Analytics`);
      await scrollCalendarTo(page, '08:00');
      await dragInWeek(page, [TUE, '10:00'], [THU, '12:30']);
      await announces(page, /^✅ Moved: Ava – SEO & Analytics to Thu, .* at 12:30 PM\.$/);
      assert.deepEqual((await rig.stored(ava)).slice(3), [THU, '12:30']);
    });

    test('a busy day in the month view opens a list from which each appointment can be edited', needsCalendar, async () => {
      const people = Array.from({ length: 8 }, (_, i) => `Nr${i}`);
      await rig.book(...people.map((name, i) => ({ name, service: 'SEO', date: WED, time: `${10 + i}:00` })));
      const page = await rig.dashboard();
      await showMonth(page);
      await page.click('.fc-daygrid-more-link');
      await becomes(() => page.run(() => [...document.querySelectorAll('.fc-popover .fc-event')].map((el) => el.title.split(' ')[0])), people);
      await page.click('.fc-popover .fc-event[title^="Nr7"]');
      assert.equal(await editorIsOpen(page), true);
      assert.equal((await formValues(page))[0], 'Nr7');
    });

    // Finding 39
    test('an old record with an impossible or missing value is listed as it is, not drawn, and can be repaired', async () => {
      const [broken] = await rig.book(
        { name: 'Broken', service: 'SEO', date: TUE, time: '25:61' },
        { name: 'Far', service: 'SEO', date: impossible(WED), time: '10:00' },
        { name: 'Good', service: 'SEO', date: TUE, time: '10:00' },
        { email: 'somebody@mail.test' },
      );
      const page = await rig.dashboard();
      const list = await rows(page);
      assert.deepEqual(list.find((row) => row[2] === 'Broken').slice(0, 2), [TUE, '25:61']);
      assert.deepEqual(list.find((row) => row[2] === 'Far').slice(0, 2), [impossible(WED), '10:00']);
      assert.deepEqual(list.find((row) => row[2] === '—'), ['—', '—', '—', 'somebody@mail.test', '—', '—']);
      if (calendarFiles) await shows(page, `${TUE} 10:00am Good – SEO & Analytics`);
      assert.equal(await page.run(() => window.Admin.hasUsableTime({ date: '2027-02-30', time: '10:00' })), false);

      await edit(page, 'unnamed customer');
      assert.deepEqual(await formValues(page), ['', 'somebody@mail.test', '', '', '']);
      await page.click('#cancelBtn');

      await edit(page, 'Broken');
      assert.deepEqual(await formValues(page), ['Broken', 'broken@mail.test', 'SEO', TUE, '']);
      await page.click('#saveBtn');
      await says(page, '#editError', /^Please choose a time\.$/);
      await page.set('#edit-time', '13:00');
      await page.click('#saveBtn');
      await announces(page, /^✅ Saved: Broken – .* at 1:00 PM\.$/);
      assert.deepEqual((await rig.stored(broken)).slice(3), [TUE, '13:00']);
      if (calendarFiles) await shows(page, `${TUE} 10:00am Good – SEO & Analytics`, `${TUE} 1:00pm Broken – SEO & Analytics`);
    });

    // Finding 33
    test('a very long name and email address do not push anything off the screen', async () => {
      const longName = 'W'.repeat(100);
      const booking = { name: longName, email: `${'w'.repeat(64)}@${'m'.repeat(60)}.${'n'.repeat(60)}.test`, service: 'SEO', date: TUE, time: '10:00' };
      assert.equal((await client(rig.baseUrl).post('/api/appointments', booking)).status, 201, 'a visitor can book with these');
      await rig.book({ name: 'Bob', service: 'SEO', date: WED, time: '10:00' });

      const [desktop, phone] = await Promise.all([rig.dashboard(), rig.dashboard({ width: 375, height: 700, mobile: true })]);
      const { panel, buttons } = await desktop.run(() => ({
        panel: document.querySelector('.panel').getBoundingClientRect().right,
        buttons: [...document.querySelectorAll('#appointmentsTable button')].map((button) => button.getBoundingClientRect().right),
      }));
      assert.equal(buttons.length, 2);
      for (const right of buttons) assert.ok(right <= panel, `an Edit button ends at ${right}, the panel at ${panel}`);

      await edit(phone, longName);
      await phone.set('#edit-service', 'Development');
      await phone.click('#saveBtn');
      await announces(phone, /^✅ Saved: W{100} – Development/);
      assert.equal(await pageWidth(phone), 375, 'the page does not scroll sideways');
    });
  });

  suite('appearance', (rig) => {
    // Findings 34, 40 and 41
    for (const theme of ['dark', 'light']) {
      test(`focus rings, texts and the scrollbar are right in the ${theme} theme`, async () => {
        await rig.book(
          { name: 'Ava', service: 'SEO', date: TUE, time: '10:00' },
          { name: 'Old', service: 'SEO', date: addDays(TODAY, -40), time: '10:00' },
        );
        const page = await rig.dashboard({ media: { 'prefers-reduced-motion': 'reduce' } });
        if (theme === 'light') await page.click('#themeSwitch');
        await addMeasures(page);
        assert.equal(await page.run(() => getComputedStyle(document.documentElement).colorScheme), theme, 'colours of the page scrollbar');

        // With the keyboard through the whole page, starting from its heading.
        await page.click('.admin-header h1');
        const stops = {};
        const walkTo = async (last) => {
          for (let i = 0; i < 40 && !(last in stops); i += 1) {
            await page.key('Tab');
            // The date and time fields have more stops, for their parts. Only the first counts:
            // around the button for the picker, the browser draws a ring of its own.
            stops[await focused(page)] ??= await page.run(() => window.focusContrast());
          }
        };
        await walkTo('Export logs (CSV)');
        await edit(page, 'Ava');
        await walkTo('Cancel');
        await page.key('Escape');
        const expected = ['Dark mode', 'View site', 'Logout', 'Export appointments (CSV)', `Edit appointment for Ava on ${TUE}`, 'Show booking logs', 'Export logs (CSV)', 'Email', 'Service', 'Date', 'Time', 'Save', 'Delete', 'Cancel'];
        if (calendarFiles) expected.push('Previous week', 'Next week', 'This week', 'month view', 'week view', 'day view', 'Ava – SEO & Analytics');
        for (const name of expected) assert.ok(name in stops, `Tab does not reach "${name}", only: ${Object.keys(stops).join(', ')}`);
        for (const [name, contrast] of Object.entries(stops)) assert.ok(contrast >= 3, `the focus ring of "${name}" has a contrast of ${contrast.toFixed(2)}, it needs 3`);

        // The texts, with a message of either kind on screen.
        const readable = async (selectors) => {
          for (const selector of selectors) {
            const contrast = await page.run((sel) => window.textContrast(document.querySelector(sel)), selector);
            assert.ok(contrast >= 4.5, `"${selector}" has a contrast of ${contrast.toFixed(2)}, it needs 4.5`);
          }
        };
        page.answer = (request) => (request.url.endsWith('/api/logs') ? { status: 503, body: { error: 'Not now.' } } : null);
        await page.click('#showLogsBtn');
        await page.waitFor(() => document.querySelector('.status.error'));
        await readable(['.status.error', '.hint', '#appointmentsTable th', '#appointmentsTable tr:not(.past) td', '#appointmentsTable tr.past td', '.btn', '.btn-secondary']);
        page.answer = null;
        await edit(page, 'Ava');
        await readable(['#editForm label', '#edit-name', '#saveBtn', '#deleteBtn', '#cancelBtn']);
        await page.type('#edit-name', 'Ada');
        await page.click('#saveBtn');
        await page.waitFor(() => document.querySelector('.status.success'));
        await readable(['.status.success']);

        if (!calendarFiles) return;
        await showMonth(page);
        await readable(['.fc-daygrid-day:not(.fc-day-other) .fc-daygrid-day-number', '.fc-day-other .fc-daygrid-day-number', '.fc-toolbar-title', '.fc-button']);
      });
    }

    test('the theme is remembered, and shared with the login page and the public site', async () => {
      const page = await rig.dashboard();
      const theme = () => page.run(() => [document.body.className, document.getElementById('themeSwitch')?.checked]);
      assert.deepEqual(await theme(), ['dark-mode', true]);
      await page.click('#themeSwitch');
      assert.deepEqual(await theme(), ['light-mode', false]);
      await page.goto(`${rig.baseUrl}/admin.html`);
      assert.deepEqual(await theme(), ['light-mode', false]);
      await page.goto(`${rig.baseUrl}/index.html`);
      assert.match((await theme())[0], /light-mode/);
      await page.goto(`${rig.baseUrl}/admin.html`);
      await page.click('#logoutBtn');
      await page.waitFor(() => window.location.pathname === '/login.html' && document.readyState === 'complete');
      assert.deepEqual(await theme(), ['light-mode', null]);
    });

    for (const width of [320, 375]) {
      test(`everything fits on a phone ${width} pixels wide`, async () => {
        await rig.book({ name: 'Ava', service: 'SEO', date: TODAY, time: '10:00' });
        const phone = { width, height: 640, mobile: true };
        const [login, page] = await Promise.all([rig.open('/login.html', { ...phone, loggedIn: false }), rig.dashboard(phone)]);
        const fits = async (where, inside, controls) => {
          assert.equal(await pageWidth(inside), width, `${where} does not scroll sideways`);
          for (const [control, left, right] of await inside.run((selector) => [...document.querySelectorAll(selector)]
            .filter((el) => el.offsetParent).map((el) => {
              const box = el.getBoundingClientRect();
              return [el.id || el.className, box.left, box.right];
            }), controls)) assert.ok(left >= 0 && right <= width, `${where}: ${control} is at ${left} to ${right}`);
        };
        await fits('the login page', login, 'input, button, a');

        await page.click('#showLogsBtn');
        await page.waitFor(() => document.getElementById('logsTable').childElementCount);
        await fits('the dashboard', page, '.admin-header a, .admin-header button, .panel-head button, #calendar .fc-button');
        if (calendarFiles) assert.ok(await page.run(() => document.querySelector('.fc-timeGridDay-view')), 'the calendar shows one day');
        await edit(page, 'Ava');
        await fits('the edit window', page, '#editForm, #editForm input:not([type="hidden"]), #editForm select, #editForm button');
        await page.click('#deleteBtn');
        await fits('the question before deleting', page, '#editForm button');
        await page.click('#keepBtn');
        await page.type('#edit-name', 'Ada');
        await page.click('#saveBtn');
        await announces(page, /^✅ Saved: Ada/);
        await fits('the dashboard with a message', page, '#adminStatus');
      });
    }
  });

  suite('focus after a click in the calendar', (rig) => {
    const waysToClose = {
      Cancel: (page) => page.click('#cancelBtn'),
      Save: async (page) => { await page.type('#edit-name', 'New'); await redrawnAfter(page, () => page.click('#saveBtn')); },
      'a click into a field and Escape': async (page) => { await page.click('#edit-email'); await page.key('Escape'); },
      'a press beside the window': (page) => page.clickAt(30, 500),
    };
    for (const [how, close] of Object.entries(waysToClose)) {
      test(`an appointment opened from the "+N more" list and closed with ${how}: the page stays there`, needsCalendar, async () => {
        await rig.book(...Array.from({ length: 8 }, (_, i) => ({ name: `Nr${i}`, service: 'SEO', date: TUE, time: `${10 + i}:00` })));
        const page = await rig.dashboard({ height: 800 });
        await showMonth(page);
        await page.click(`.fc-daygrid-day[data-date="${TUE}"] .fc-daygrid-more-link`);
        await page.waitFor(() => document.querySelector('.fc-popover'));
        const before = await page.run(() => { window.scrollTo(0, 100); return window.scrollY; });
        const { x, y } = await page.run(() => {
          const box = [...document.querySelectorAll('.fc-popover .fc-event')].find((el) => el.title.startsWith('Nr6')).getBoundingClientRect();
          return { x: box.left + 30, y: box.top + box.height / 2 };
        });
        await page.clickAt(x, y);
        await page.waitFor(() => !document.getElementById('editModal').hidden);
        await close(page);
        await editorCloses(page);
        await becomes(() => focused(page), `${how === 'Save' ? 'New' : 'Nr6'} – SEO & Analytics`);
        assert.equal(await page.run(() => Boolean(document.activeElement.closest('.fc-popover'))), true, 'the list is still open');
        assert.equal(await page.run(() => window.scrollY), before);
      });
    }

    test('the page stays at the appointment that was clicked, also when another one was opened from the list before', needsCalendar, async () => {
      await rig.book({ name: 'Lia', service: 'SEO', date: MON, time: '10:00' }, { name: 'Cal', service: 'Web Design', date: TUE, time: '10:00' });
      const page = await rig.dashboard({ height: 800 });
      await edit(page, 'Lia');
      await page.key('Escape');
      assert.match(await focused(page), /^Edit appointment for Lia /);
      for (const change of [null, 'Cam']) {
        await scrollCalendarTo(page, '08:00');
        const { x, y } = await slot(page, TUE, '10:00');
        await page.clickAt(x, y);
        await page.waitFor(() => !document.getElementById('editModal').hidden);
        if (change) {
          await page.type('#edit-name', change);
          await page.run(() => { window.scrollTo(0, 0); });
          await redrawnAfter(page, () => page.key('Enter'));
        } else await page.key('Escape');
        await editorCloses(page);
        await becomes(() => focused(page), `${change ?? 'Cal'} – Web Design`);
        assert.equal(await page.run(() => window.scrollY), 0, 'the page has not moved');
      }
    });
  });

  suite('messages and the calendar', (rig) => {
    for (const [width, message] of [[1280, 'moved'], [375, 'exported']]) {
      test(`${width} pixels wide: the calendar stays where it is when a message comes and goes`, needsCalendar, async () => {
        await rig.book({ name: 'Ava', service: 'SEO', date: TUE, time: '10:00' });
        const page = await rig.dashboard({ width, height: 800, mobile: width < 768 });
        const top = () => page.run(() => document.getElementById('calendar').getBoundingClientRect().top + window.scrollY);
        const before = await top();
        if (message === 'moved') {
          await scrollCalendarTo(page, '08:00');
          await dragInWeek(page, [TUE, '10:00'], [WED, '12:00']);
          await announces(page, /^✅ Moved: Ava/);
        } else {
          await page.click('#exportBtn');
          await announces(page, /^✅ Exported 1 appointment/);
        }
        assert.equal(await top(), before, 'with the message');
        await page.waitFor(() => !document.getElementById('adminStatus').textContent);
        assert.equal(await top(), before, 'after the message');
      });
    }

    test('an appointment held still while a message comes is saved at the time under the pointer', needsCalendar, async () => {
      const { page, eve, answerDan, answerEve } = await dragDanWhileMovesWait(rig);
      await page.run(() => { window.scrollBy(0, 150); });
      // In the middle of the half hour, where a small shift would lead to the next one.
      const height = await page.run(() => document.querySelector('.fc-timegrid-slot-lane[data-time="11:00:00"]').getBoundingClientRect().height);
      const drop = await carryInWeek(page, [WED, '09:00'], [THU, '11:00'], height / 2 - 10);
      answerDan();
      await announces(page, /^✅ Moved: Dan/);
      await sleep(300); // the calendar follows a page that moves
      await drop();
      await becomes(() => changesSent(page).at(-1), { date: THU, time: '11:00' });
      answerEve();
      await announces(page, /^✅ Moved: Eve/);
      assert.deepEqual((await rig.stored(eve)).slice(3), [THU, '11:00']);
    });
  });

  suite('layout', (rig) => {
    // Finding S16
    test('dates, times, services, actions and ordinary names are not broken in two at any width', async () => {
      await rig.book(
        { name: 'Alexander Thompson', email: 'alex.thompson@mail.test', service: 'Development', date: TUE, time: '10:00', reminderError: "Can't send mail - all recipients were rejected: 550 Mailbox unavailable" },
        { name: 'Bob', email: `${'w'.repeat(64)}@${'m'.repeat(60)}.${'n'.repeat(60)}.test`, service: 'SEO', date: WED, time: '14:30' },
        { name: 'Christopher Montgomery', email: 'chris@mail.test', service: 'Web Design', date: THU, time: '23:30', reminderSentAt: new Date() },
      );
      await rig.logs.insertMany(['create', 'edit', 'delete'].map((action) => ({
        action, details: `Alexander Thompson – Development on ${TUE} at 10:00`, appointmentId: 'a'.repeat(24), timestamp: new Date().toISOString(),
      })));
      const page = await rig.dashboard();
      await page.click('#showLogsBtn');
      await page.waitFor(() => document.querySelector('#logsTable table'));
      for (const width of [375, 480, 600, 768, 900, 1024, 1100, 1280, 1366, 1600, 1920]) {
        await page.resize(width, 1000);
        await page.waitFor((w) => window.innerWidth === w, width);
        const { broken, addresses, outside, buttons } = await page.run(() => {
          const lines = (node, start, end) => {
            const range = document.createRange();
            range.setStart(node, start);
            range.setEnd(node, end);
            return new Set([...range.getClientRects()].map((box) => Math.round(box.top))).size;
          };
          // Names and services may continue on a second line after a space, the others may not.
          const parts = (selector, pattern) => [...document.querySelectorAll(selector)].flatMap((el) => [...el.textContent.matchAll(pattern)]
            .filter(({ 0: text, index }) => lines(el.firstChild, index, index + text.length) > 1).map(([text]) => text));
          const list = '#appointmentsTable tbody';
          const log = '#logsTable tbody';
          const edge = document.querySelector('.panel').getBoundingClientRect().right;
          const edits = [...document.querySelectorAll(`${list} button`)];
          return {
            addresses: [...document.querySelectorAll(`${list} td:nth-child(4)`)].map((el) => el.textContent).filter((text, i) => text.length < 25
              && lines(document.querySelectorAll(`${list} td:nth-child(4)`)[i].firstChild, 0, text.length) > 1),
            broken: [
              ...parts(`${list} td:nth-child(1), ${list} td:nth-child(2), ${list} button, ${log} td:nth-child(1), ${log} td:nth-child(2)`, /.+/g),
              ...parts(`${list} td:nth-child(3), ${list} td:nth-child(5)`, /\S+/g),
            ],
            outside: edits.filter((el) => el.getBoundingClientRect().right > edge).length,
            buttons: edits.length,
          };
        });
        assert.deepEqual(broken, [], `broken in two at ${width} px`);
        assert.deepEqual(addresses, [], `ordinary email addresses on two lines at ${width} px`);
        assert.equal(buttons, 3);
        if (width >= 900) assert.equal(outside, 0, `Edit buttons outside the panel at ${width} px`);
      }
    });

    // Finding S18
    test('the list does not move when the calendar arrives late', needsCalendar, async () => {
      const today = dateInDays(0); // not TODAY: a phone shows this one day, and midnight may have passed
      await rig.book({ name: 'Ava', service: 'SEO', date: today, time: '10:00' });
      await Promise.all([1280, 375].map(async (width) => {
        const files = Promise.withResolvers();
        const page = await rig.dashboard({ width, mobile: width < 768, waitForLoad: false, calendar: async (file) => { await files.promise; return calendarFiles.get(file); } });
        const top = () => page.run(() => document.querySelector('#appointmentsTable button').getBoundingClientRect().top + window.scrollY);
        const before = await top();
        assert.equal(await page.run(() => Boolean(document.querySelector('.fc-event'))), false, 'the calendar is not there yet');
        files.resolve();
        await shows(page, `${today} 10:00am Ava – SEO & Analytics`);
        assert.equal(await top(), before, `the first Edit button at ${width} px`);
      }));
    });

    // Finding S22
    test('the "+N more" list stays underneath the message line, and the edit window is above both', needsCalendar, async () => {
      await rig.book(...Array.from({ length: 8 }, (_, i) => ({ name: `Nr${i}`, service: 'SEO', date: WED, time: `${10 + i}:00` })));
      const page = await rig.dashboard({ height: 700 });
      page.answer = (request) => (request.url.endsWith('/api/logs') ? { status: 503, body: { error: 'Not now.' } } : null);
      await page.click('#showLogsBtn');
      await announces(page, /Not now\.$/);
      await showMonth(page);
      await page.click('.fc-more-link');
      await page.waitFor(() => document.querySelector('.fc-popover'));

      // Scrolls until the top of the list is where the message line is, and tells what is seen there.
      const seen = () => page.run(() => {
        const list = document.querySelector('.fc-popover').getBoundingClientRect();
        const line = document.getElementById('adminStatus').getBoundingClientRect();
        const at = (y) => ['#adminStatus', '.fc-popover', '#editModal'].find((sel) => document.elementFromPoint(list.left + list.width / 2, y).closest(sel));
        return { overlap: list.top < line.bottom - 4 && list.bottom > line.bottom + 4, inTheLine: at(line.bottom - 3), below: at(line.bottom + 3) };
      });
      await page.run(() => window.scrollBy(0, document.querySelector('.fc-popover').getBoundingClientRect().top - 10));
      assert.deepEqual(await seen(), { overlap: true, inTheLine: '#adminStatus', below: '.fc-popover' });

      await openByKeyboard(page, '.fc-popover .fc-event[title^="Nr0"]');
      assert.deepEqual(await seen(), { overlap: true, inTheLine: '#editModal', below: '#editModal' });
    });

    // Finding S23
    test('the calendar follows when a phone is turned or the window is made narrower', needsCalendar, async () => {
      await rig.book(...[SUN, MON, TUE, WED, THU, FRI, SAT].map((date, i) => ({ name: `Nr${i}`, service: 'SEO', date, time: '10:00' })));
      const look = (page) => page.run(() => ({
        view: document.querySelector('#calendar .fc-view').className.match(/fc-(\w+)-view/)[1],
        days: [...document.querySelectorAll('.fc-col-header-cell')].map((el) => el.dataset.date),
        arrows: ['prev', 'next'].map((which) => document.querySelector(`.fc-${which}-button`).getAttribute('aria-label')),
        choices: document.querySelectorAll('.fc-dayGridMonth-button, .fc-timeGridWeek-button, .fc-timeGridDay-button').length,
        tooWide: [...document.querySelectorAll('.fc-col-header-cell-cushion')].filter((el) => el.scrollWidth > el.closest('th').clientWidth + 1 || el.getClientRects().length > 1).length,
      }));
      const week = { view: 'timeGridWeek', days: [SUN, MON, TUE, WED, THU, FRI, SAT], arrows: ['Previous week', 'Next week'], choices: 3 };
      const all = week.days.map((date, i) => `${date} 10:00am Nr${i} – SEO & Analytics`);
      const day = { view: 'timeGridDay', arrows: ['Previous day', 'Next day'], choices: 0, tooWide: 0 };
      const turn = async (page, expected, ...size) => {
        await page.resize(...size);
        await becomes(async () => (await look(page)).view, expected.view);
        const { days, ...rest } = await look(page);
        if (expected.days) assert.deepEqual({ ...rest, days, tooWide: 0 }, { ...expected, tooWide: 0 });
        else assert.deepEqual(rest, expected);
        return days;
      };
      await Promise.all([[[844, 390], [390, 844], true], [[769, 900], [768, 900], false]].map(async ([wide, narrow, mobile]) => {
        const page = await rig.dashboard({ width: wide[0], height: wide[1], mobile });
        await shows(page, ...all);
        for (let turns = 0; turns < 2; turns += 1) {
          const [shown, ...more] = await turn(page, day, ...narrow);
          assert.deepEqual(more, []);
          assert.ok(week.days.includes(shown), `${shown} is a day of the week that was on screen`);
          await shows(page, all[week.days.indexOf(shown)]);
          assert.ok(await pageWidth(page) <= narrow[0], 'the page does not scroll sideways');
          await turn(page, week, ...wide);
          await shows(page, ...all);
        }
      }));
    });

    // Finding S24
    test('in the month view an appointment that runs past midnight takes one line on its own day', needsCalendar, async () => {
      const late = [[TUE, '23:30'], [THU, '23:01'], [SAT, '23:59'], [WED, '10:00']];
      await rig.book(...late.map(([date, time], i) => ({ name: `Nr${i}`, service: 'SEO', date, time })));
      const page = await rig.dashboard();
      await showMonth(page);
      // Every day that a part of an appointment reaches into.
      await becomes(() => page.run(() => [...document.querySelectorAll('.fc-daygrid-event')].flatMap((el) => {
        const box = el.getBoundingClientRect();
        return [...document.querySelectorAll('.fc-daygrid-day')].filter((cell) => {
          const { left, right, top, bottom } = cell.getBoundingClientRect();
          return Math.min(right, box.right) - Math.max(left, box.left) > 3 && Math.min(bottom, box.bottom) - Math.max(top, box.top) > 3;
        }).map((cell) => `${cell.dataset.date} ${el.title.split(' ')[0]}`);
      }).sort()), late.map(([date], i) => `${date} Nr${i}`).sort());
    });
  });

  suite('edit window', (rig) => {
    test('every field can be changed, and only what was changed is sent', async () => {
      const [ava] = await rig.book({ name: 'Ava', service: 'Web Design', date: TUE, time: '10:00' });
      const page = await rig.dashboard();
      const values = { name: 'Ava', email: 'ava@mail.test', service: 'Web Design', date: TUE, time: '10:00' };
      const steps = [
        ['email', 'ava.stone@mail.test', ['email']],
        ['service', 'SEO', ['service']],
        ['date', WED, ['date', 'time']],
        ['time', '14:30', ['date', 'time']],
        ['name', 'Ada', ['name']],
      ];
      for (const [field, value, sent] of steps) {
        await edit(page, 'Ava');
        assert.deepEqual(await formValues(page), Object.values(values));
        assert.equal(await focused(page), 'Name', 'the window starts at the first field');
        if (field === 'name' || field === 'email') await page.type(`#edit-${field}`, value); else await page.set(`#edit-${field}`, value);
        values[field] = value;
        await page.click('#saveBtn');
        await editorCloses(page);
        assert.deepEqual(changesSent(page).at(-1), Object.fromEntries(sent.map((key) => [key, values[key]])));
        assert.deepEqual(await rig.stored(ava), Object.values(values));
        const { name, email, date, time } = values;
        const service = values.service === 'SEO' ? 'SEO & Analytics' : values.service;
        await becomes(() => rows(page), [[date, time, name, email, service, '—']]);
        if (calendarFiles) await shows(page, `${date} ${clock(time)} ${name} – ${service}`);
      }
      const [year, month, date] = WED.split('-').map(Number);
      const day = new Date(Date.UTC(year, month - 1, date)).toLocaleDateString('en-US', { timeZone: 'UTC', weekday: 'short', month: 'short', day: 'numeric', year: 'numeric' });
      assert.equal(await page.text('#adminStatus'), `✅ Saved: Ada – SEO & Analytics, ${day} at 2:30 PM.`);
    });

    test('wrong input is explained and keeps the window open, and nothing changed means nothing is sent', async () => {
      const [ava] = await rig.book({ name: 'Ava', service: 'Web Design', date: TUE, time: '10:00' });
      const spring = nextSpringForward();
      const page = await rig.dashboard();
      await edit(page, 'Ava');
      const refused = async (field, value, message) => {
        const old = (await formValues(page))[['name', 'email', 'service', 'date', 'time'].indexOf(field)];
        await page.set(`#edit-${field}`, value);
        await page.click('#saveBtn');
        await says(page, '#editError', message);
        await page.set(`#edit-${field}`, old);
      };
      await refused('name', '   ', /^Please enter a name\.$/);
      await refused('email', 'ava at mail', /^Please enter a valid email address\.$/);
      await refused('service', '', /^Please select a service\.$/);
      await refused('date', '', /^Please choose a date\.$/);
      await refused('time', '', /^Please choose a time\.$/);
      assert.equal(changesSent(page).length, 0, 'the page finds these itself');

      // The server is stricter: a dot at the end of the domain, and a time that the clocks skip.
      await refused('email', 'ava@mail..test', /^Please enter a valid email address\.$/);
      assert.equal(await focused(page), 'Save');
      await page.set('#edit-date', spring);
      await refused('time', '02:30', /^The clocks change that night and skip this time\. Please choose another time\.$/);
      assert.equal(changesSent(page).length, 2);
      assert.equal(await editorIsOpen(page), true);
      assert.deepEqual(await formValues(page), ['Ava', 'ava@mail.test', 'Web Design', spring, '10:00'], 'what was typed is still there');

      await page.set('#edit-date', TUE);
      await page.click('#saveBtn');
      await editorCloses(page);
      assert.equal(changesSent(page).length, 2);
      assert.deepEqual(await rig.stored(ava), ['Ava', 'ava@mail.test', 'Web Design', TUE, '10:00']);
    });

    // Finding 27
    test('a correction in a tab that is out of date does not undo what was changed elsewhere', async () => {
      const [ava] = await rig.book({ name: 'Ava', service: 'Web Design', date: TUE, time: '10:00' });
      const page = await rig.dashboard();
      const moved = await (await rig.otherDevice()).put(`/api/appointments/${ava}`, { date: FRI, time: '16:00' });
      assert.equal(moved.status, 200);
      await edit(page, 'Ava');
      await page.type('#edit-email', 'new@mail.test');
      await page.key('Enter');
      const text = await announces(page, /^✅ Saved: Ava/);
      assert.match(text, /Fri, .* at 4:00 PM\.$/, 'the message tells where it is now');
      assert.deepEqual(await rig.stored(ava), ['Ava', 'new@mail.test', 'Web Design', FRI, '16:00']);
      await becomes(() => rows(page), [[FRI, '16:00', 'Ava', 'new@mail.test', 'Web Design', '—']]);
    });

    // Finding 27, the same in one tab
    test('a correction made while a drag is still being saved does not undo the drag', needsCalendar, async () => {
      const [ava] = await rig.book({ name: 'Ava', service: 'Web Design', date: TUE, time: '10:00' });
      const page = await rig.dashboard();
      await scrollCalendarTo(page, '08:00');
      const { promise, resolve } = Promise.withResolvers();
      page.answer = (request) => (request.method === 'PUT' && request.postData?.includes('"date"') ? promise : null);
      await dragInWeek(page, [TUE, '10:00'], [THU, '12:00']);
      await shows(page, `${THU} 12:00pm Ava – Web Design`);
      await page.click('.fc-event-start');
      await page.waitFor(() => !document.getElementById('editModal').hidden);
      await page.type('#edit-email', 'new@mail.test');
      await page.click('#saveBtn');
      await becomes(() => changesSent(page).slice(1), [{ email: 'new@mail.test' }]);
      await announces(page, /^✅ Saved: Ava/);
      resolve();
      await announces(page, /^✅ Moved: Ava/);
      assert.deepEqual(await rig.stored(ava), ['Ava', 'new@mail.test', 'Web Design', THU, '12:00']);
      await becomes(() => rows(page), [[THU, '12:00', 'Ava', 'new@mail.test', 'Web Design', '—']]);
      await shows(page, `${THU} 12:00pm Ava – Web Design`);
    });

    // Finding 32
    test('a clash keeps the window open and brings the unknown appointment into the list', async () => {
      const [ava] = await rig.book({ name: 'Ava', service: 'Web Design', date: TUE, time: '10:00' });
      const page = await rig.dashboard();
      await rig.book({ name: 'Mia', service: 'Web Design', date: TUE, time: '13:00' });
      await edit(page, 'Ava');
      await page.set('#edit-time', '13:30');
      await page.click('#saveBtn');
      await says(page, '#editError', /^That time is already booked for this service\.$/);
      await becomes(() => names(page), ['Ava', 'Mia']);
      if (calendarFiles) await shows(page, `${TUE} 10:00am Ava – Web Design`, `${TUE} 1:00pm Mia – Web Design`);
      assert.equal(await editorIsOpen(page), true);
      assert.equal((await formValues(page))[4], '13:30');
      await page.key('Escape');
      assert.equal(await focused(page), `Edit appointment for Ava on ${TUE}`, 'the list was redrawn, but focus is back');

      // Another service may share the time.
      await edit(page, 'Ava');
      await page.set('#edit-time', '13:30');
      await page.set('#edit-service', 'SEO');
      await page.click('#saveBtn');
      await editorCloses(page);
      assert.deepEqual((await rig.stored(ava)).slice(2), ['SEO', TUE, '13:30']);
    });

    test('an appointment that was deleted elsewhere cannot be saved and leaves the list', async () => {
      const [ava] = await rig.book({ name: 'Ava', service: 'Web Design', date: TUE, time: '10:00' }, { name: 'Bob', service: 'SEO', date: TUE, time: '11:00' });
      const page = await rig.dashboard();
      await rig.appointments.deleteOne({ _id: new mongoose.Types.ObjectId(ava) });
      await edit(page, 'Ava');
      await page.type('#edit-name', 'Ada');
      await page.click('#saveBtn');
      await says(page, '#editError', /^Appointment not found\.$/);
      await becomes(() => names(page), ['Bob']);
    });

    test('deleting asks first: "No, keep it" keeps the appointment, "Yes, delete" removes it', async () => {
      await rig.book({ name: 'Ava', service: 'Web Design', date: TUE, time: '10:00' }, { name: 'Bob', service: 'SEO', date: TUE, time: '11:00' });
      const page = await rig.dashboard();
      await edit(page, 'Ava');
      await page.click('#deleteBtn');
      assert.equal(await focused(page), 'No, keep it', 'the harmless answer is the first');
      assert.equal(await page.run(() => document.getElementById('saveBtn').offsetParent), null);
      await page.key('Enter');
      assert.equal(await focused(page), 'Delete');
      assert.equal(await editorIsOpen(page), true);
      assert.equal(await rig.appointments.countDocuments(), 2);

      await page.click('#deleteBtn');
      await page.click('#confirmDeleteBtn');
      await announces(page, /^🗑️ Deleted: Ava – Web Design, Tue, .* at 10:00 AM\.$/);
      await becomes(() => names(page), ['Bob']);
      if (calendarFiles) await shows(page, `${TUE} 11:00am Bob – SEO & Analytics`);
      assert.deepEqual((await rig.appointments.find().toArray()).map((a) => a.name), ['Bob']);

      // Already deleted on another device: that is what was wanted.
      await edit(page, 'Bob');
      await rig.appointments.deleteMany({});
      await page.click('#deleteBtn');
      await page.click('#confirmDeleteBtn');
      await announces(page, /^🗑️ Deleted: Bob/);
      await page.waitFor(() => document.querySelector('#appointmentsTable .empty'));
      assert.equal(await page.text('#appointmentsTable'), 'No appointments yet.');
    });

    test('while a change is being saved it is sent once, and the window cannot be closed', async () => {
      await rig.book({ name: 'Ava', service: 'Web Design', date: TUE, time: '10:00' });
      const page = await rig.dashboard();
      const { promise, resolve } = Promise.withResolvers();
      page.answer = (request) => (request.method === 'PUT' ? promise : null);
      await edit(page, 'Ava');
      await page.type('#edit-name', 'Ada');
      await page.key('Enter');
      await page.waitFor(() => document.getElementById('saveBtn').disabled);
      await page.click('#saveBtn');
      await page.type('#edit-name', 'Ada');
      await page.key('Enter');
      await page.key('Escape');
      await page.clickAt(30, 500);
      assert.equal(await editorIsOpen(page), true);
      resolve();
      await editorCloses(page);
      await becomes(() => names(page), ['Ada']);
      assert.equal(changesSent(page).length, 1);
    });

    // Finding 28
    test('the scrollbar of the window scrolls it; only a press beside the window closes it', async (t) => {
      await rig.book({ name: 'Ava', service: 'Web Design', date: TUE, time: '10:00' });
      const page = await rig.dashboard({ width: 1366, height: 500 });
      await edit(page, 'Ava');
      await page.type('#edit-name', 'Ada');

      // Selecting text with the mouse may end beside the window.
      const name = await page.centreOf('#edit-name');
      await page.drag(name, { x: 100, y: name.y });
      assert.equal(await editorIsOpen(page), true);
      await page.mouse('mousePressed', 100, 250, { button: 'right' });
      await page.mouse('mouseReleased', 100, 250, { button: 'right' });
      assert.equal(await editorIsOpen(page), true, 'the right mouse button does not close it');

      const [start, end] = await page.run(() => {
        const el = document.getElementById('editModal');
        el.scrollTop = 0;
        return [el.clientWidth, el.offsetWidth];
      });
      if (start === end) t.diagnostic('The scrollbars of this system take no room, so there is none to press.');
      else {
        const x = (start + end) / 2;
        await page.drag({ x, y: 60 }, { x, y: 400 });
        assert.equal(await editorIsOpen(page), true);
        await page.waitFor(() => document.getElementById('editModal').scrollTop > 0);
        assert.equal((await formValues(page))[0], 'Ada');
      }
      await page.clickAt(100, 250);
      assert.equal(await editorIsOpen(page), false);
      assert.equal(changesSent(page).length, 0);
    });

    // Finding 29
    test('the keyboard cannot reach the page behind the window', async () => {
      await rig.book(...['Ava', 'Bob', 'Cleo'].map((name, i) => ({ name, service: 'Web Design', date: nextWeek(i + 1), time: '10:00' })));
      const page = await rig.dashboard();
      const isBehind = () => page.run(() => Boolean(document.activeElement.closest('.admin-header, .admin-main')));
      const walk = async (keys, settings) => {
        const stops = [];
        for (let i = 0; i < keys; i += 1) {
          await page.key('Tab', settings);
          assert.equal(await isBehind(), false, `Tab went to "${await focused(page)}" behind the window`);
          stops.push(await focused(page));
        }
        return new Set(stops);
      };
      await edit(page, 'Cleo');
      await page.type('#edit-name', 'Clio');
      // A date and a time field have several stops of their own.
      const all = ['Name', 'Email', 'Service', 'Date', 'Time', 'Save', 'Delete', 'Cancel'];
      for (const settings of [{}, { shift: true }]) {
        const stops = await walk(24, settings);
        assert.deepEqual(all.filter((name) => !stops.has(name)), [], 'every control can be reached');
      }

      // A press on the heading takes the focus out of the fields.
      for (const settings of [{}, { shift: true }]) {
        await page.click('#editTitle');
        await walk(4, settings);
      }
      assert.equal((await formValues(page))[0], 'Clio');

      // So does a refused delete, which disables the button that was pressed.
      page.answer = (request) => (request.method === 'DELETE' ? { status: 503, body: { error: 'Not now.' } } : null);
      await page.click('#deleteBtn');
      await page.click('#confirmDeleteBtn');
      await says(page, '#editError', /^Not now\.$/);
      assert.equal(await focused(page), 'Delete');
      await walk(4);

      await page.key('Escape');
      await page.click('#logoutBtn');
      await page.waitFor(() => window.location.pathname === '/login.html');
    });

    // Finding 35
    test('focus returns to the same place in the list after closing, saving and deleting', async () => {
      await rig.book(...['Ava', 'Bob', 'Cleo'].map((name, i) => ({ name, service: 'Web Design', date: nextWeek(i + 1), time: '10:00' })));
      const page = await rig.dashboard();
      const button = `Edit appointment for Bob on ${TUE}`;
      const closings = {
        Escape: () => page.key('Escape'),
        Cancel: () => page.click('#cancelBtn'),
        'a press beside the window': () => page.clickAt(30, 500),
      };
      for (const [how, close] of Object.entries(closings)) {
        await edit(page, 'Bob');
        await close();
        assert.equal(await editorIsOpen(page), false, how);
        assert.equal(await focused(page), button, how);
      }

      // Saving and deleting redraw the list a moment later.
      await edit(page, 'Bob');
      await page.type('#edit-email', 'new@mail.test');
      await redrawnAfter(page, () => page.key('Enter'));
      assert.equal(await focused(page), button);

      await edit(page, 'Bob');
      await page.click('#deleteBtn');
      await redrawnAfter(page, () => page.click('#confirmDeleteBtn'));
      assert.deepEqual(await names(page), ['Ava', 'Cleo']);
      assert.equal(await focused(page), 'All Appointments');
    });
  });

  // Findings S1 and S20
  suite('keyboard focus after the edit window', (rig) => {
    const places = {
      list: { control: editButton, called: (name) => `Edit appointment for ${name} on ${TUE}` },
      calendar: { control: inCalendar, called: (name) => `${name} – Web Design` },
    };
    for (const [place, { control, called }] of Object.entries(places)) {
      test(`someone who opens appointments from the ${place} with the keyboard stays there`, place === 'calendar' ? needsCalendar : {}, async () => {
        const [ava] = await rig.book({ name: 'Ava', service: 'Web Design', date: TUE, time: '10:00' }, { name: 'Bob', service: 'SEO', date: WED, time: '10:00' });
        const page = await rig.dashboard();

        await openByKeyboard(page, control('Ava'));
        await page.key('Escape');
        assert.equal(await focused(page), called('Ava'), 'closed without a change');

        await page.key('Enter');
        await page.set('#edit-time', '11:00');
        await redrawnAfter(page, () => page.key('Enter'));
        assert.equal((await rig.stored(ava))[4], '11:00');
        assert.equal(await focused(page), called('Ava'), 'a new time');

        // Every time, Enter opens the appointment again: this really is the control for it.
        await page.key('Enter');
        await page.type('#edit-name', 'Ada');
        await redrawnAfter(page, () => page.key('Enter'));
        assert.equal((await rig.stored(ava))[0], 'Ada');
        assert.equal(await focused(page), called('Ada'), 'a new name');

        await rig.book({ name: 'Mia', service: 'Web Design', date: TUE, time: '14:00' });
        await page.key('Enter');
        await page.set('#edit-time', '14:30');
        await refusedThenEscape(page, /^That time is already booked for this service\.$/);
        assert.deepEqual(await names(page), ['Ada', 'Mia', 'Bob']);
        assert.equal(await focused(page), called('Ada'), 'a time that was taken in the meantime');

        await rig.appointments.deleteOne({ name: 'Ada' });
        await page.key('Enter');
        await page.type('#edit-name', 'Ann');
        await refusedThenEscape(page, /^Appointment not found\.$/);
        assert.deepEqual(await names(page), ['Mia', 'Bob']);
        assert.equal(await focused(page), 'All Appointments', 'an appointment that was deleted in the meantime');

        await openByKeyboard(page, control('Mia'));
        await redrawnAfter(page, () => deleteByKeyboard(page));
        assert.deepEqual(await names(page), ['Bob']);
        assert.equal(await focused(page), 'All Appointments', 'deleted');
      });
    }
  });

  // Findings S1 and S20. The month view shows only some appointments of a busy day; the others are
  // in its list "+N more", which can be closed or drawn again while the edit window is open.
  suite('keyboard focus in the "+N more" list', (rig) => {
    const fromMoreList = {
      'closed with Escape': (page) => page.key('Escape'),
      'closed with Cancel': async (page) => {
        await page.key('Tab', { shift: true });
        await page.key('Enter');
      },
      'given a new time': async (page) => {
        await page.set('#edit-time', '19:00');
        await redrawnAfter(page, () => page.key('Enter'));
      },
      'given another day': async (page) => {
        await page.set('#edit-date', FRI);
        await redrawnAfter(page, () => page.key('Enter'));
      },
      'given a new name': async (page) => {
        await page.type('#edit-name', 'Zoe');
        await redrawnAfter(page, () => page.key('Enter'));
      },
      deleted: (page) => redrawnAfter(page, () => deleteByKeyboard(page)),
      'refused because the time is taken': async (page) => {
        await page.set('#edit-time', '10:30');
        await refusedThenEscape(page, /^That time is already booked for this service\.$/);
      },
      'already deleted elsewhere': async (page) => {
        await rig.appointments.deleteOne({ name: 'Nr7' });
        await page.type('#edit-name', 'Zoe');
        await refusedThenEscape(page, /^Appointment not found\.$/);
      },
    };
    for (const [what, act] of Object.entries(fromMoreList)) {
      test(`focus is not lost when an appointment from the "+N more" list is ${what}`, needsCalendar, async () => {
        await rig.book(...Array.from({ length: 8 }, (_, i) => ({ name: `Nr${i}`, service: 'SEO', date: WED, time: `${10 + i}:00` })));
        const page = await rig.dashboard();
        await showMonth(page);
        await page.run(() => document.querySelector('.fc-more-link').focus());
        await page.key('Enter');
        await openByKeyboard(page, '.fc-popover .fc-event[title^="Nr7"]');
        await act(page);
        await editorCloses(page);
        await settled(page);
        assert.notEqual(await focused(page), 'nothing', 'the next Tab would start at the top of the page');
      });
    }
  });

  suite('dragging', (rig) => {
    test('in the week view an appointment moves to another day and time', needsCalendar, async () => {
      const [ava] = await rig.book({ name: 'Ava', service: 'Web Design', date: TUE, time: '10:00' });
      const page = await rig.dashboard();
      await scrollCalendarTo(page, '08:00');
      await dragInWeek(page, [TUE, '10:00'], [FRI, '12:30']);
      await announces(page, /^✅ Moved: Ava – Web Design to Fri, .* at 12:30 PM\.$/);
      assert.deepEqual(changesSent(page), [{ date: FRI, time: '12:30' }]);
      assert.deepEqual(await rig.stored(ava), ['Ava', 'ava@mail.test', 'Web Design', FRI, '12:30']);
      await becomes(() => rows(page), [[FRI, '12:30', 'Ava', 'ava@mail.test', 'Web Design', '—']]);
      await shows(page, `${FRI} 12:30pm Ava – Web Design`);
      assert.equal(await editorIsOpen(page), false, 'a drag is not a click');
    });

    test('in the month view an appointment keeps its time, also in a neighbouring month', needsCalendar, async () => {
      const [ava] = await rig.book({ name: 'Ava', service: 'Web Design', date: TUE, time: '14:30' });
      const page = await rig.dashboard();
      await showMonth(page);
      await dragInMonth(page, 'Ava', TUE, THU);
      await announces(page, /^✅ Moved: Ava – Web Design to Thu, .* at 2:30 PM\.$/);
      assert.deepEqual((await rig.stored(ava)).slice(3), [THU, '14:30']);
      await becomes(() => rows(page), [[THU, '14:30', 'Ava', 'ava@mail.test', 'Web Design', '—']]);

      const otherMonth = await page.run((not) => [...document.querySelectorAll('.fc-day-other')].map((el) => el.dataset.date).filter((date) => date !== not).at(-1), THU);
      await dragInMonth(page, 'Ava', THU, otherMonth);
      await becomes(async () => (await rig.stored(ava)).slice(3), [otherMonth, '14:30']);
      await shows(page, `${otherMonth} 2:30p Ava – Web Design`);
    });

    test('an appointment that runs past midnight is moved as one, whichever part is dragged', needsCalendar, async () => {
      const [ava] = await rig.book({ name: 'Ava', service: 'Web Design', date: TUE, time: '20:00' });
      const page = await rig.dashboard();
      const parts = () => page.run(() => [...document.querySelectorAll('.fc-timegrid-event')]
        .map((el) => `${el.closest('[data-date]').dataset.date} ${el.querySelector('.fc-event-time').textContent}`));
      const isAt = async (date, time) => {
        await becomes(async () => (await rig.stored(ava)).slice(3), [date, time]);
        await becomes(async () => (await rows(page))[0].slice(0, 2), [date, time]);
      };
      await scrollCalendarTo(page, '23:30');
      await dragInWeek(page, [TUE, '20:00'], [TUE, '23:30']);
      await isAt(TUE, '23:30');
      await becomes(parts, [`${TUE} 11:30pm - 12:00am`, `${WED} 12:00am - 12:30am`]);

      // The half hour after midnight, one day further.
      await scrollCalendarTo(page, '00:00');
      await dragInWeek(page, [WED, '00:00'], [THU, '00:00']);
      await isAt(WED, '23:30');
      // And one hour later: the start crosses midnight too.
      await dragInWeek(page, [THU, '00:00'], [THU, '01:00']);
      await isAt(THU, '00:30');
      await becomes(parts, [`${THU} 12:30am - 1:30am`]);

      await rig.appointments.updateOne({}, { $set: { date: TUE, time: '23:30' } });
      await page.click('#exportBtn'); // reads the appointments again
      await isAt(TUE, '23:30');
      await showMonth(page);
      await dragInMonth(page, 'Ava', TUE, THU);
      await isAt(THU, '23:30');
    });

    // Finding 32
    test('a refused drop goes back, and shows the appointment that was in the way', needsCalendar, async () => {
      const [ava] = await rig.book({ name: 'Ava', service: 'Web Design', date: TUE, time: '10:00' });
      const page = await rig.dashboard();
      await rig.book({ name: 'Mia', service: 'Web Design', date: WED, time: '12:00' });
      await scrollCalendarTo(page, '08:00');
      await dragInWeek(page, [TUE, '10:00'], [WED, '12:30']);
      await announces(page, /^❌ Could not move the appointment\. That time is already booked for this service\.$/);
      await shows(page, `${TUE} 10:00am Ava – Web Design`, `${WED} 12:00pm Mia – Web Design`);
      await becomes(() => names(page), ['Ava', 'Mia']);
      assert.deepEqual((await rig.stored(ava)).slice(3), [TUE, '10:00']);
    });

    // Finding 32
    test('dragging an appointment that was deleted elsewhere removes it from the page', needsCalendar, async () => {
      const [ava] = await rig.book({ name: 'Ava', service: 'Web Design', date: TUE, time: '10:00' }, { name: 'Bob', service: 'SEO', date: THU, time: '10:00' });
      const page = await rig.dashboard();
      await shows(page, `${TUE} 10:00am Ava – Web Design`, `${THU} 10:00am Bob – SEO & Analytics`);
      assert.equal((await (await rig.otherDevice()).del(`/api/appointments/${ava}`)).status, 200);
      await scrollCalendarTo(page, '08:00');
      await dragInWeek(page, [TUE, '10:00'], [WED, '12:00']);
      await announces(page, /^❌ Could not move the appointment\. Appointment not found\.$/);
      await shows(page, `${THU} 10:00am Bob – SEO & Analytics`);
      await becomes(() => names(page), ['Bob']);
    });

    test('without a connection the appointment goes back to its place', needsCalendar, async () => {
      const [ava] = await rig.book({ name: 'Ava', service: 'Web Design', date: TUE, time: '10:00' });
      const page = await rig.dashboard();
      page.answer = (request) => (request.method === 'PUT' ? 'fail' : null);
      await scrollCalendarTo(page, '08:00');
      await dragInWeek(page, [TUE, '10:00'], [WED, '12:00']);
      await announces(page, /^❌ Could not move the appointment\. Could not reach the server\./);
      await shows(page, `${TUE} 10:00am Ava – Web Design`);
      assert.deepEqual((await rig.stored(ava)).slice(3), [TUE, '10:00']);
    });
  });

  // Findings 38, S2 and S19. The page keeps a record of every place in which the calendar draws
  // an appointment, while the test decides when the server answers.
  const watch = (page, ...people) => page.run((list) => {
    window.wasAt = Object.fromEntries(list.map((name) => [name, new Set()]));
    const look = () => {
      for (const name of list) {
        const places = [...document.querySelectorAll(`#calendar .fc-event[title^="${name} "]`)]
          .filter((el) => getComputedStyle(el).visibility === 'visible')
          .map((el) => `${el.closest('[data-date]').dataset.date} ${el.querySelector('.fc-event-time').textContent}`);
        if (places.length) window.wasAt[name].add(places.join(' and '));
      }
    };
    look();
    new MutationObserver(look).observe(document.getElementById('calendar'), { childList: true, subtree: true, attributes: true });
  }, people);
  const wasAt = (page, name) => page.run((n) => [...window.wasAt[n]], name);
  const CLASH = /^❌ Could not move the appointment\. That time is already booked for this service\.$/;
  const NO_SERVER = /^❌ Could not move the appointment\. Could not reach the server\./;

  // Dan has been dropped at a new time. His move and that of Eve wait for the test.
  async function dragDanWhileMovesWait(rig) {
    const [dan, eve] = await rig.book({ name: 'Dan', service: 'Web Design', date: TUE, time: '09:00' }, { name: 'Eve', service: 'SEO', date: WED, time: '09:00' });
    const page = await rig.dashboard();
    const answers = { [dan]: Promise.withResolvers(), [eve]: Promise.withResolvers() };
    page.answer = (request) => (request.method === 'PUT' ? answers[request.url.split('/').at(-1)].promise : null);
    await scrollCalendarTo(page, '08:00');
    await dragInWeek(page, [TUE, '09:00'], [TUE, '12:00']);
    await shows(page, `${TUE} 12:00pm Dan – Web Design`, `${WED} 9:00am Eve – SEO & Analytics`);
    return { page, eve, answerDan: answers[dan].resolve, answerEve: answers[eve].resolve };
  }

  suite('dragging while answers are on their way', (rig) => {
    const NEW_PLACE = `${THU} 12:00pm - 1:00pm`;

    test('of two quick drags, the second stays in place when the first has been saved', needsCalendar, async () => {
      const { page, eve, answerDan, answerEve } = await dragDanWhileMovesWait(rig);
      await dragInWeek(page, [WED, '09:00'], [THU, '12:00']);
      await shows(page, `${TUE} 12:00pm Dan – Web Design`, `${THU} 12:00pm Eve – SEO & Analytics`);
      await watch(page, 'Eve');
      answerDan();
      await announces(page, /^✅ Moved: Dan/);
      await sleep(500); // time for a reload that would put Eve back
      answerEve();
      await announces(page, /^✅ Moved: Eve/);
      await becomes(async () => (await rows(page)).map((row) => row.slice(0, 3)), [[TUE, '12:00', 'Dan'], [THU, '12:00', 'Eve']]);
      assert.deepEqual((await rig.stored(eve)).slice(3), [THU, '12:00']);
      assert.deepEqual(await wasAt(page, 'Eve'), [NEW_PLACE], 'every place where Eve was drawn');
      await shows(page, `${TUE} 12:00pm Dan – Web Design`, `${THU} 12:00pm Eve – SEO & Analytics`);
    });

    // In each case the page has seen the answer for Dan when Eve is dropped.
    const answersForDan = {
      saved: {
        message: /^✅ Moved: Dan/,
        arrived: (page) => becomes(async () => (await rows(page)).find((row) => row[2] === 'Dan').slice(0, 2), [TUE, '12:00']),
        danAt: `${TUE} 12:00pm`,
      },
      'refused because the time is taken': {
        prepare: () => rig.book({ name: 'Mia', service: 'Web Design', date: TUE, time: '12:30' }),
        message: CLASH,
        arrived: (page) => becomes(async () => (await names(page)).includes('Mia'), true),
        danAt: `${TUE} 9:00am`,
        others: [`${TUE} 12:30pm Mia – Web Design`],
      },
      'refused because the server cannot be reached': {
        answer: 'fail',
        message: NO_SERVER,
        danAt: `${TUE} 9:00am`,
      },
    };
    for (const [outcome, { prepare, answer, message, arrived, danAt, others = [] }] of Object.entries(answersForDan)) {
      test(`the appointment in hand is drawn once when an earlier move is ${outcome}`, needsCalendar, async () => {
        const { page, eve, answerDan, answerEve } = await dragDanWhileMovesWait(rig);
        await prepare?.();
        const drop = await carryInWeek(page, [WED, '09:00'], [THU, '12:00']);
        await watch(page, 'Dan', 'Eve');
        answerDan(answer);
        await announces(page, message);
        await arrived?.(page);
        await settled(page);
        await drop();
        await becomes(() => changesSent(page).at(-1), { date: THU, time: '12:00' });
        await settled(page);
        assert.deepEqual(await wasAt(page, 'Eve'), [NEW_PLACE], 'every place where Eve was drawn before her move was saved');
        answerEve();
        await announces(page, /^✅ Moved: Eve/);
        await shows(page, `${danAt} Dan – Web Design`, `${THU} 12:00pm Eve – SEO & Analytics`, ...others);
        for (const name of ['Dan', 'Eve']) assert.deepEqual((await wasAt(page, name)).filter((place) => place.includes(' and ')), [], `places where ${name} was drawn at the same time`);
        assert.deepEqual((await rig.stored(eve)).slice(3), [THU, '12:00']);
      });
    }

    for (const moment of ['before', 'after']) {
      test(`an older list that arrives ${moment} the drop does not put the appointment back`, needsCalendar, async () => {
        const { page, eve, answerDan, answerEve } = await dragDanWhileMovesWait(rig);
        const list = Promise.withResolvers();
        const { answer } = page;
        page.answer = (request) => (request.url.endsWith('/api/appointments') ? list.promise : answer(request));
        const listArrives = async () => {
          list.resolve();
          await becomes(async () => (await rows(page)).map((row) => row.slice(0, 3)), [[TUE, '12:00', 'Dan'], [WED, '09:00', 'Eve']]);
          await settled(page);
        };
        answerDan();
        await announces(page, /^✅ Moved: Dan/);
        const drop = await carryInWeek(page, [WED, '09:00'], [THU, '12:00']);
        await watch(page, 'Eve');
        if (moment === 'before') await listArrives();
        await drop();
        await becomes(() => changesSent(page).at(-1), { date: THU, time: '12:00' });
        if (moment === 'after') await listArrives();
        answerEve();
        await announces(page, /^✅ Moved: Eve/);
        await becomes(async () => (await rows(page)).map((row) => row.slice(0, 3)), [[TUE, '12:00', 'Dan'], [THU, '12:00', 'Eve']]);
        await shows(page, `${TUE} 12:00pm Dan – Web Design`, `${THU} 12:00pm Eve – SEO & Analytics`);
        assert.deepEqual(await wasAt(page, 'Eve'), [NEW_PLACE], 'every place where Eve was drawn');
        assert.deepEqual((await rig.stored(eve)).slice(3), [THU, '12:00']);
      });
    }

    // An appointment is taken hold of a moment before it moves (on a touch screen, a second).
    for (const pointer of ['mouse', 'finger']) {
      test(`an earlier move is saved while the next appointment is pressed with the ${pointer}, but not moved yet`, needsCalendar, async () => {
        const { page, eve, answerDan, answerEve } = await dragDanWhileMovesWait(rig);
        const [from, to] = [await slot(page, WED, '09:00'), await slot(page, THU, '12:00')];
        const touch = (type, point) => page.cdp('Input.dispatchTouchEvent', { type, touchPoints: point ? [point] : [] });
        const [press, moveTo, letGo] = pointer === 'mouse'
          ? [() => page.mouse('mousePressed', from.x, from.y), ({ x, y }) => page.mouse('mouseMoved', x, y), () => page.mouse('mouseReleased', to.x, to.y)]
          : [() => touch('touchStart', from), (point) => touch('touchMove', point), () => touch('touchEnd')];
        if (pointer === 'mouse') await page.mouse('hover', from.x, from.y);
        else await page.cdp('Emulation.setTouchEmulationEnabled', { enabled: true });

        await press();
        await watch(page, 'Eve');
        answerDan();
        await announces(page, /^✅ Moved: Dan/);
        await becomes(async () => (await rows(page))[0].slice(0, 3), [TUE, '12:00', 'Dan']);
        await settled(page);
        if (pointer === 'finger') await page.waitFor(() => document.querySelector('.fc-event-selected'));
        for (let step = 1; step <= 5; step += 1) await moveTo({ x: from.x + ((to.x - from.x) * step) / 5, y: from.y + ((to.y - from.y) * step) / 5 });
        await page.waitFor((date) => document.querySelector(`[data-date="${date}"] .fc-event-mirror`), THU);
        await letGo();
        await becomes(() => changesSent(page).at(-1), { date: THU, time: '12:00' });
        await sleep(200); // time for the redrawing that has waited
        await shows(page, `${TUE} 12:00pm Dan – Web Design`, `${THU} 12:00pm Eve – SEO & Analytics`);
        answerEve();
        await announces(page, /^✅ Moved: Eve/);
        assert.deepEqual((await wasAt(page, 'Eve')).filter((place) => place.includes(' and ')), [], 'places where Eve was drawn at the same time');
        assert.deepEqual((await rig.stored(eve)).slice(3), [THU, '12:00']);
      });
    }

    test('an appointment that is dragged again while its first move is being saved ends where it was dropped last', needsCalendar, async () => {
      const [dan] = await rig.book({ name: 'Dan', service: 'Web Design', date: TUE, time: '09:00' });
      const page = await rig.dashboard();
      const answers = [Promise.withResolvers(), Promise.withResolvers()];
      let moves = 0;
      page.answer = (request) => (request.method === 'PUT' ? answers[moves++].promise : null);
      await scrollCalendarTo(page, '08:00');
      await dragInWeek(page, [TUE, '09:00'], [WED, '12:00']);
      await shows(page, `${WED} 12:00pm Dan – Web Design`);
      await dragInWeek(page, [WED, '12:00'], [THU, '14:00']);
      await becomes(() => changesSent(page), [{ date: WED, time: '12:00' }, { date: THU, time: '14:00' }]);
      await watch(page, 'Dan');
      answers[0].resolve();
      await becomes(async () => (await rows(page))[0].slice(0, 2), [WED, '12:00']);
      await settled(page);
      await shows(page, `${THU} 2:00pm Dan – Web Design`);
      answers[1].resolve('fail'); // back to where the first move put him
      await announces(page, NO_SERVER);
      await shows(page, `${WED} 12:00pm Dan – Web Design`);
      assert.deepEqual(await wasAt(page, 'Dan'), [`${THU} 2:00pm - 3:00pm`, `${WED} 12:00pm - 1:00pm`]);
      assert.deepEqual((await rig.stored(dan)).slice(3), [WED, '12:00']);
    });

    test('an appointment that is opened while its move is being saved shows its new time, and keeps it when the date is changed', needsCalendar, async () => {
      const [dan] = await rig.book({ name: 'Dan', service: 'Web Design', date: TUE, time: '09:00' });
      const page = await rig.dashboard();
      const move = Promise.withResolvers();
      page.answer = (request) => (request.method === 'PUT' ? move.promise : null);
      await scrollCalendarTo(page, '08:00');
      await dragInWeek(page, [TUE, '09:00'], [TUE, '12:00']);
      await shows(page, `${TUE} 12:00pm Dan – Web Design`);
      const { x, y } = await slot(page, TUE, '12:00');
      await page.clickAt(x, y);
      await page.waitFor(() => !document.getElementById('editModal').hidden);
      assert.deepEqual((await formValues(page)).slice(3), [TUE, '12:00']);
      move.resolve();
      await announces(page, /^✅ Moved: Dan/);
      await page.set('#edit-date', FRI);
      await page.click('#saveBtn');
      await announces(page, /^✅ Saved: Dan/);
      assert.deepEqual((await rig.stored(dan)).slice(3), [FRI, '12:00']);
    });

    test('with reduced motion, an appointment that is dropped beside the calendar goes back, and the calendar still follows later changes', needsCalendar, async () => {
      const [ava] = await rig.book({ name: 'Ava', service: 'SEO', date: TUE, time: '10:00' });
      const page = await rig.dashboard({ media: { 'prefers-reduced-motion': 'reduce' } });
      await scrollCalendarTo(page, '08:00');
      await page.drag(await slot(page, TUE, '10:00'), { x: 20, y: 500 });
      await page.waitFor(() => !document.querySelector('.fc-event-mirror, .fc-event-dragging'));
      await shows(page, `${TUE} 10:00am Ava – SEO & Analytics`);
      assert.deepEqual(changesSent(page), []);
      assert.equal((await (await rig.otherDevice()).put(`/api/appointments/${ava}`, { date: WED, time: '14:00' })).status, 200);
      await page.click('#exportBtn'); // reads the appointments again
      await shows(page, `${WED} 2:00pm Ava – SEO & Analytics`);
    });

    test('a drag that ends where it began changes nothing, and the calendar still follows later changes', needsCalendar, async () => {
      const { page, answerDan } = await dragDanWhileMovesWait(rig);
      const start = await slot(page, WED, '09:00');
      const away = await slot(page, THU, '12:00');
      await page.mouse('hover', start.x, start.y);
      await page.mouse('mousePressed', start.x, start.y);
      await page.mouse('mouseMoved', (start.x + away.x) / 2, (start.y + away.y) / 2);
      await page.mouse('mouseMoved', away.x, away.y);
      await page.waitFor((date) => document.querySelector(`[data-date="${date}"] .fc-event-mirror`), THU);
      await watch(page, 'Eve');
      await rig.book({ name: 'Mia', service: 'SEO', date: FRI, time: '10:00' });
      answerDan();
      await becomes(() => names(page), ['Dan', 'Eve', 'Mia']);
      await page.mouse('mouseMoved', (start.x + away.x) / 2, (start.y + away.y) / 2);
      await page.mouse('mouseMoved', start.x, start.y);
      await page.mouse('mouseReleased', start.x, start.y);
      await shows(page, `${TUE} 12:00pm Dan – Web Design`, `${WED} 9:00am Eve – SEO & Analytics`, `${FRI} 10:00am Mia – SEO & Analytics`);
      assert.equal(changesSent(page).length, 1, 'only the move of Dan is sent');
      assert.equal(await editorIsOpen(page), false, 'a drag is not a click');
      assert.deepEqual((await wasAt(page, 'Eve')).filter((place) => place.includes(' and ')), [], 'places where Eve was drawn at the same time');

      await rig.appointments.deleteOne({ name: 'Mia' });
      await page.click('#exportBtn'); // reads the appointments again
      await shows(page, `${TUE} 12:00pm Dan – Web Design`, `${WED} 9:00am Eve – SEO & Analytics`);
    });
  });

  suite('turning to another week while a move is being saved', (rig) => {
    async function turnWeek(page, direction) {
      await page.click(`.fc-${direction}-button`);
      await page.waitFor((date, there) => Boolean(document.querySelector(`.fc-timegrid-col[data-date="${date}"]`)) === there, TUE, direction === 'prev');
    }
    async function turnWeekAndBack(page) {
      await turnWeek(page, 'next');
      await turnWeek(page, 'prev');
    }

    const answersAfterTurning = {
      'has been saved': [undefined, /^✅ Moved: /, `${TUE} 12:00pm`, `${THU} 12:00pm`],
      'has been refused because the time is taken': [{ status: 409, body: { error: 'That time is already booked for this service.' } }, CLASH, `${TUE} 9:00am`, `${WED} 9:00am`],
      'could not be sent': ['fail', NO_SERVER, `${TUE} 9:00am`, `${WED} 9:00am`],
    };
    for (const [outcome, [answer, message, danAt, eveAt]] of Object.entries(answersAfterTurning)) {
      test(`the calendar is right once the move ${outcome}`, needsCalendar, async () => {
        const { page, answerDan, answerEve } = await dragDanWhileMovesWait(rig);
        await turnWeekAndBack(page);
        await watch(page, 'Dan');
        answerDan(answer);
        await announces(page, message);
        await shows(page, `${danAt} Dan – Web Design`, `${WED} 9:00am Eve – SEO & Analytics`);
        assert.deepEqual((await wasAt(page, 'Dan')).filter((place) => place.includes(' and ')), [], 'places where Dan was drawn at the same time');

        // For Eve, the answer arrives while the other week is on screen.
        await page.run(() => { document.getElementById('adminStatus').textContent = ''; });
        await scrollCalendarTo(page, '08:00');
        await dragInWeek(page, [WED, '09:00'], [THU, '12:00']);
        await turnWeek(page, 'next');
        answerEve(answer);
        await announces(page, message);
        await turnWeek(page, 'prev');
        await shows(page, `${danAt} Dan – Web Design`, `${eveAt} Eve – SEO & Analytics`);
      });
    }

    test('until then, the appointment stays at its new place', needsCalendar, async () => {
      const { page, answerDan } = await dragDanWhileMovesWait(rig);
      await turnWeekAndBack(page);
      const during = await drawn(page);
      answerDan();
      await announces(page, /^✅ Moved: Dan/);
      assert.deepEqual(during, [`${TUE} 12:00pm Dan – Web Design`, `${WED} 9:00am Eve – SEO & Analytics`]);
    });

    test('a move that is refused while the next appointment is in hand is not drawn twice', needsCalendar, async () => {
      const { page, answerDan } = await dragDanWhileMovesWait(rig);
      await turnWeekAndBack(page);
      await scrollCalendarTo(page, '08:00');
      const drop = await carryInWeek(page, [WED, '09:00'], [THU, '12:00']);
      await watch(page, 'Dan');
      answerDan('fail');
      await announces(page, NO_SERVER);
      await settled(page);
      const places = await wasAt(page, 'Dan');
      await drop();
      assert.deepEqual(places.filter((place) => place.includes(' and ')), [], 'places where Dan was drawn at the same time');
    });
  });

  suite('history and exports', (rig) => {
    const buttonState = (page) => page.run(() => {
      const button = document.getElementById('showLogsBtn');
      return [button.textContent, button.getAttribute('aria-expanded'), document.getElementById('logsTable').childElementCount > 0];
    });

    test('the history is shown, follows every change, and is hidden again', async () => {
      const booking = { name: 'Ava', email: 'ava@mail.test', service: 'SEO', date: TUE, time: '10:00' };
      const { data } = await client(rig.baseUrl).post('/api/appointments', booking);
      const page = await rig.dashboard();
      assert.deepEqual(await buttonState(page), ['Show booking logs', 'false', false]);
      await page.click('#showLogsBtn');
      await becomes(() => buttonState(page), ['Hide booking logs', 'true', true]);
      const entries = async () => (await history(page)).map((row) => row.slice(1));
      assert.deepEqual(await entries(), [['Booked', `Ava – SEO on ${TUE} at 10:00`, data.appointmentId]]);

      await edit(page, 'Ava');
      await page.set('#edit-time', '11:00');
      await page.click('#saveBtn');
      await becomes(async () => (await entries())[0], ['Edited', `Ava – SEO on ${TUE} at 11:00`, data.appointmentId]);
      await edit(page, 'Ava');
      await page.click('#deleteBtn');
      await page.click('#confirmDeleteBtn');
      await becomes(async () => (await entries()).map((entry) => entry[0]), ['Deleted', 'Edited', 'Booked']);

      await page.click('#showLogsBtn');
      assert.deepEqual(await buttonState(page), ['Show booking logs', 'false', false]);
    });

    // Finding 37
    test('a late answer does not bring the history back after Hide', async () => {
      await rig.book({ name: 'Ava', service: 'SEO', date: TUE, time: '10:00' });
      await rig.logs.insertOne({ action: 'create', details: 'Ava', timestamp: new Date().toISOString() });
      const page = await rig.dashboard();
      await page.click('#showLogsBtn');
      await becomes(() => buttonState(page), ['Hide booking logs', 'true', true]);

      const { promise, resolve } = Promise.withResolvers();
      page.answer = (request) => (request.url.endsWith('/api/logs') ? promise : null);
      await edit(page, 'Ava');
      await page.type('#edit-name', 'Ada');
      await page.click('#saveBtn');
      await becomes(() => page.requests.filter((r) => r.url.endsWith('/api/logs')).length, 2);
      await page.click('#showLogsBtn');
      assert.deepEqual(await buttonState(page), ['Show booking logs', 'false', false]);
      resolve();
      await becomes(() => finished(page, '/api/logs'), 2);
      await sleep(200); // time to draw the answer
      assert.deepEqual(await buttonState(page), ['Show booking logs', 'false', false]);
    });

    test('both exports hold everything there is, as plain text and never as a formula', async () => {
      const formula = '=HYPERLINK("http://evil.test","Click, me")';
      const { status, data } = await client(rig.baseUrl).post('/api/appointments', { name: formula, email: '+1+1@mail.test', service: 'SEO', date: MON, time: '10:00' });
      assert.equal(status, 201, 'a visitor can book with these');
      const page = await rig.dashboard();
      // Booked after the page was loaded; the export must have them too.
      await rig.book(
        { name: '@SUM(A1:A9)', service: 'Development', date: TUE, time: '10:00' },
        { name: ' -2+3', service: 'SEO', date: WED, time: '10:00' },
        { name: '\u200B＝1+1', service: 'SEO', date: THU, time: '10:00' },
        { name: 'Zoë; O’Neil', email: 'zoe@mail.test', service: 'Web Design', date: FRI, time: '10:00' },
      );
      const [name, text] = await rig.download(page, '#exportBtn');
      assert.equal(name, 'appointments.csv');
      assert.equal(text, `\uFEFF${[
        '"Name","Email","Service","Date","Time"',
        `"'=HYPERLINK(""http://evil.test"",""Click, me"")","'+1+1@mail.test","SEO & Analytics","${MON}","10:00"`,
        `"'@SUM(A1:A9)","'@sum(a1:a9)@mail.test","Development","${TUE}","10:00"`,
        `"' -2+3","' -2+3@mail.test","SEO & Analytics","${WED}","10:00"`,
        `"'\u200B＝1+1","'\u200B＝1+1@mail.test","SEO & Analytics","${THU}","10:00"`,
        `"Zoë; O’Neil","zoe@mail.test","Web Design","${FRI}","10:00"`,
      ].join('\r\n')}\r\n`);
      await announces(page, /^✅ Exported 5 appointments to appointments\.csv\.$/);

      const [log] = await rig.logs.find().toArray();
      const [logsName, logsText] = await rig.download(page, '#exportLogsBtn');
      assert.equal(logsName, 'booking_logs.csv');
      assert.equal(logsText, `\uFEFF${[
        '"ID","Appointment ID","Action","Details","Timestamp"',
        `"${log._id}","${data.appointmentId}","create","'=HYPERLINK(""http://evil.test"",""Click, me"") – SEO on ${MON} at 10:00","${log.timestamp}"`,
      ].join('\r\n')}\r\n`);
      await announces(page, /^✅ Exported 1 log entry to booking_logs\.csv\.$/);
    });
  });

  suite('messages', (rig) => {
    // Finding 30
    test('a message is in view wherever the button that caused it is', async () => {
      await rig.book(...Array.from({ length: 30 }, (_, i) => ({ name: `Nr${i}`, service: 'SEO', date: addDays(SUN, i), time: '10:00' })));
      const page = await rig.dashboard({ height: 800 });
      const isInView = () => page.run(() => {
        const status = document.getElementById('adminStatus');
        const box = status.getBoundingClientRect();
        return window.scrollY > 500 && box.height > 0 && box.top >= 0 && box.bottom <= window.innerHeight
          && document.elementFromPoint(box.left + 5, box.top + box.height / 2) === status;
      });
      page.answer = (request) => (request.url.endsWith('/api/logs') ? { status: 503, body: { error: 'Not now.' } } : null);
      await page.click('#showLogsBtn');
      await announces(page, /^Booking logs could not be loaded\. Not now\.$/);
      assert.equal(await isInView(), true, 'an error from the history');
      assert.equal(await page.text('#showLogsBtn'), 'Show booking logs');

      page.answer = null;
      await edit(page, 'Nr20');
      await page.type('#edit-email', 'new@mail.test');
      await page.click('#saveBtn');
      await announces(page, /^✅ Saved: Nr20/);
      assert.equal(await isInView(), true, 'a change made from the list');
      assert.equal(await focused(page), `Edit appointment for Nr20 on ${addDays(SUN, 20)}`);
    });

    // Finding 30
    test('good news goes away after about ten seconds, an error stays', async () => {
      const [good, bad] = await Promise.all([rig.dashboard(), rig.dashboard()]);
      // The page itself measures how long its message is there.
      await good.run(() => {
        const line = document.getElementById('adminStatus');
        window.changedAt = [];
        new MutationObserver(() => window.changedAt.push(performance.now())).observe(line, { childList: true });
      });
      const exportsOn = async (page) => {
        await page.click('#exportLogsBtn');
        await announces(page, /^✅ Exported 0 log entries/);
      };
      // On the second page an error replaces good news, whose timer must not remove it.
      await Promise.all([exportsOn(good), exportsOn(bad)]);
      bad.answer = () => 'fail';
      await bad.click('#exportLogsBtn');
      await announces(bad, /^Booking logs could not be loaded\. Could not reach the server\./);

      await sleep(7000);
      await announces(good, /^$/);
      const [shown, gone] = await good.run(() => window.changedAt);
      assert.ok(gone - shown > 9000 && gone - shown < 15000, `the message was gone after ${gone - shown} ms`);
      await sleep(1500);
      assert.match(await bad.text('#adminStatus'), /^Booking logs could not be loaded/);
    });

    test('when the appointments cannot be loaded, the page says so and exports nothing', async () => {
      const page = await rig.open('/login.html', { loggedIn: false });
      page.answer = (request) => (request.url.endsWith('/api/appointments') ? { status: 503, body: { error: 'The booking system is temporarily unavailable.' } } : null);
      await page.type('#password', TEST_ADMIN_PASSWORD);
      await page.key('Enter');
      await announces(page, /^Appointments could not be loaded\. The booking system is temporarily unavailable\.$/);
      await page.waitFor(() => document.readyState === 'complete');
      const before = page.requests.length;
      await page.click('#exportBtn');
      await becomes(() => finished(page, '/api/appointments'), 2);
      await announces(page, /^Appointments could not be loaded\./);
      assert.deepEqual(page.requests.slice(before).filter((r) => r.url.startsWith('blob:')), []);
      page.answer = null;
      await rig.book({ name: 'Ava', service: 'SEO', date: TUE, time: '10:00' });
      assert.match((await rig.download(page, '#exportBtn'))[1], /"Ava"/);
      assert.deepEqual(await names(page), ['Ava']);
    });
  });

  suite('session that ends', (rig) => {
    // Finding 36
    async function isSentToLogin(page) {
      await page.waitFor(() => window.location.pathname === '/login.html' && document.readyState === 'complete');
      assert.equal(await pathOf(page), '/login.html?expired=1');
      assert.equal(await page.text('#loginError'), 'Your session has ended. Please log in again. Your last change may not have been saved.');
    }

    test('during a save: nothing is stored, the login page says so, and leads back', async () => {
      const [ava] = await rig.book({ name: 'Ava', service: 'SEO', date: TUE, time: '10:00' });
      const page = await rig.dashboard();
      await edit(page, 'Ava');
      await page.type('#edit-name', 'Ada');
      await rig.sessions.deleteMany({});
      await page.key('Enter');
      await isSentToLogin(page);
      assert.equal((await rig.stored(ava))[0], 'Ava');
      await page.type('#password', TEST_ADMIN_PASSWORD);
      await page.key('Enter');
      await page.waitFor(() => window.location.pathname === '/admin.html');
      await becomes(() => names(page), ['Ava']);
    });

    test('during a drag', needsCalendar, async () => {
      const [ava] = await rig.book({ name: 'Ava', service: 'SEO', date: TUE, time: '10:00' });
      const page = await rig.dashboard();
      await scrollCalendarTo(page, '08:00');
      await rig.sessions.deleteMany({});
      await dragInWeek(page, [TUE, '10:00'], [WED, '12:00']);
      await isSentToLogin(page);
      assert.deepEqual((await rig.stored(ava)).slice(3), [TUE, '10:00']);
    });

    test('during an export, a delete and a look at the history', async () => {
      await rig.book({ name: 'Ava', service: 'SEO', date: TUE, time: '10:00' });
      const pages = await Promise.all(Array.from({ length: 4 }, () => rig.dashboard()));
      await edit(pages[3], 'Ava');
      await pages[3].click('#deleteBtn');
      await rig.sessions.deleteMany({});
      await Promise.all(['#exportBtn', '#exportLogsBtn', '#showLogsBtn', '#confirmDeleteBtn'].map(async (button, i) => {
        await pages[i].click(button);
        await isSentToLogin(pages[i]);
      }));
      assert.equal(await rig.appointments.countDocuments(), 1);
    });
  });

  suite('calendar server in trouble', (rig) => {
    test('when it refuses, the list says so and does everything', async () => {
      const [ava] = await rig.book({ name: 'Ava', service: 'SEO', date: TUE, time: '10:00' }, { name: 'Bob', service: 'SEO', date: WED, time: '10:00' });
      const page = await rig.dashboard({ calendar: () => 'fail' });
      await announces(page, /^The calendar could not be loaded\. You can still manage every appointment from the list below\.$/);
      assert.equal(await page.run(() => document.getElementById('calendar').offsetParent), null, 'no empty box');
      await edit(page, 'Ava');
      await page.set('#edit-time', '15:00');
      await redrawnAfter(page, () => page.click('#saveBtn'));
      await announces(page, /^✅ Saved: Ava/);
      assert.deepEqual((await rig.stored(ava)).slice(3), [TUE, '15:00']);
      await edit(page, 'Bob');
      await page.click('#deleteBtn');
      await page.click('#confirmDeleteBtn');
      await announces(page, /^🗑️ Deleted: Bob/);
      await becomes(() => names(page), ['Ava']);
    });

    test('while it does not answer, the list and the edit window work; the calendar follows later', async () => {
      const [ava] = await rig.book({ name: 'Ava', service: 'SEO', date: TUE, time: '10:00' });
      const { promise, resolve } = Promise.withResolvers();
      const page = await rig.dashboard({ calendar: (file) => promise.then(() => calendarFiles?.get(file) ?? 'fail'), waitForLoad: false });
      await edit(page, 'Ava');
      await page.set('#edit-time', '15:00');
      await page.click('#saveBtn');
      await announces(page, /^✅ Saved: Ava/);
      await becomes(async () => (await rows(page))[0].slice(0, 2), [TUE, '15:00']);
      assert.deepEqual((await rig.stored(ava)).slice(3), [TUE, '15:00']);
      assert.notEqual(await page.run(() => document.readyState), 'complete', 'the page is still waiting for the calendar');

      resolve();
      if (!calendarFiles) return;
      await page.waitFor(() => document.querySelector('.fc-timegrid-col'));
      await turnToNextWeek(page);
      await shows(page, `${TUE} 3:00pm Ava – SEO & Analytics`);
    });
  });
});
