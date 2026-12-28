// The public page in a real browser, used the way a customer uses it: by typing, by clicking
// and tapping in the calendar, and with the keyboard alone.
//
// The app, its database and its mail server are the throwaway ones of helpers/harness.js.
// The calendar's own files are downloaded once from cdn.jsdelivr.net and then handed to every
// page, so that a slow network cannot disturb the tests. Without a connection the tests that
// need the calendar are skipped.
import { describe, test, before, after } from 'node:test';
import assert from 'node:assert/strict';
import fs from 'node:fs';
import net from 'node:net';
import path from 'node:path';
import {
  ROOT, startStack, startApp, startMailSink, client, dateInDays, sleep, TEST_ADMIN_PASSWORD, TEST_OWNER_INBOX, TEST_TIMEZONE,
} from './helpers/harness.js';
import { findBrowser, launchBrowser, PATIENCE_MS, whyNoBrowser } from './helpers/browser.js';

const CDN = 'https://cdn.jsdelivr.net/';
const BOOKING = '#bookingResponse';
const CONTACT = '#contactResponse';
const CALENDAR = '#calendarMessage';
const TAKEN = '❌ That time is already booked for this service. Please choose another time.';
const OFFLINE = '❌ Could not reach the server. Check your connection and try again.';
const NOT_LOADED = 'Booked times could not be loaded. Please refresh the page.';
const PASSED = 'That time has already passed. Please pick a time in the future.';
const THANKS = "✅ Thank you for your message! We'll get back to you soon.";

const browserFile = findBrowser();
const calendarFiles = browserFile && await downloadCalendar();
const withCalendar = { skip: calendarFiles ? false : 'cdn.jsdelivr.net cannot be reached' };

let stack;
let browser;
let dateOrder;

// Address -> answer, for the calendar files that index.html asks for; null without a connection.
async function downloadCalendar() {
  const html = fs.readFileSync(path.join(ROOT, 'public', 'index.html'), 'utf8');
  const addresses = [...html.matchAll(/(?:href|src)="(https:\/\/cdn\.jsdelivr\.net\/[^"]+)"/g)].map((found) => found[1]);
  try {
    return new Map(await Promise.all(addresses.map(async (address) => {
      const res = await fetch(address, { signal: AbortSignal.timeout(15000) });
      if (!res.ok) throw new Error(`${address} answered ${res.status}`);
      return [address, { type: res.headers.get('content-type'), body: await res.text(), headers: { 'Access-Control-Allow-Origin': '*' } }];
    })));
  } catch {
    return null;
  }
}

const calendarWorks = (request) => calendarFiles.get(request.url);
const calendarRefused = () => 'fail';
const calendarHangs = () => new Promise(() => {});

// Opens a page as a new visitor. `cdn` answers for the calendar's server and `answer` for the
// app itself (see intercept() in helpers/browser.js). When the test ends the page is closed,
// and it must not have had uncaught errors or Content-Security-Policy violations.
async function open(t, { address = '/', app = stack, cdn = calendarWorks, answer, waitForLoad = true, ...visitor } = {}) {
  const page = await browser.newPage({ locale: 'en-US', ...visitor });
  t.after(async () => {
    await page.close();
    assert.deepEqual(page.errors, [], 'the page had no errors');
  });
  await page.intercept((request) => (request.url.startsWith(CDN) ? cdn(request) : answer?.(request)), answer ? '*' : `${CDN}*`);
  await page.goto(app.baseUrl + address, { waitForLoad });
  if (cdn === calendarWorks) await page.waitFor(() => document.querySelector('.fc-next-button'));
  return page;
}

// Repeats a check until it passes. When that takes too long, its own failure is reported.
async function eventually(check) {
  const deadline = Date.now() + PATIENCE_MS;
  for (;;) {
    try {
      return await check();
    } catch (err) {
      if (Date.now() > deadline) throw err;
    }
    await sleep(50);
  }
}

const says = (page, selector, expected) => eventually(async () => assert.equal(await page.text(selector), expected));
const hasClass = (page, selector, name) => page.run((sel, cls) => document.querySelector(sel).classList.contains(cls), selector, name);
const value = (page, selector) => page.run((sel) => document.querySelector(sel).value, selector);
const picked = (page, date, time) => eventually(async () => assert.deepEqual([await value(page, '#booking-date'), await value(page, '#booking-time')], [date, time]));
const focused = (page) => page.run(() => {
  const el = document.activeElement;
  return el === document.body ? 'nothing' : el.id || el.textContent.trim() || el.title;
});
const posts = (page, address) => page.requests.filter((r) => r.method === 'POST' && r.url.endsWith(address));
const stored = (email) => stack.collection('appointments').find({ email }).toArray();
// A promise together with the function that fulfils it.
const promise = () => { let resolve; const waiting = new Promise((done) => { resolve = done; }); return { waiting, resolve }; };

// --- People and dates ------------------------------------------------------------------------
// Every booking gets a day of its own, so that tests running side by side never clash.
// The first two days are kept for the phone tests, which can only turn one day at a time, and
// one weekend for a booking that runs past midnight. Days are counted from when the tests
// started, so a run that goes past midnight does not hand out the same day twice.
const STARTED = new Date();
const day = (n) => dateInDays(n, STARTED);
const saturday = [3, 4, 5, 6, 7, 8, 9].map((days) => day(days)).find((date) => new Date(date).getUTCDay() === 6);
const sunday = new Date(Date.parse(saturday) + 86400000).toISOString().slice(0, 10);
let lastDay = 2;
let people = 0;
function newDay() {
  do lastDay += 1; while ([saturday, sunday].includes(day(lastDay)));
  return day(lastDay);
}
function person(details = {}) {
  people += 1;
  return { name: 'Ann Lee', email: `ann${people}@example.test`, service: 'Web Design', time: '10:00', ...details, date: details.date ?? newDay() };
}
// Two days in a row that are in the same week.
function newNight() {
  for (let day = newDay(); ;) {
    const next = newDay();
    if (Date.parse(next) - Date.parse(day) === 86400000 && new Date(next).getUTCDay() !== 0) return [day, next];
    day = next;
  }
}
// Phones that are turned show one day at a time as well, so they get the next days.
const turningDays = { week: newDay(), month: newDay(), day: newDay(), upright: newDay() };
async function someoneElseBooks(details) {
  const other = person({ name: 'Somebody Else', ...details });
  assert.equal((await client(stack.baseUrl).post('/api/appointments', other)).status, 201);
  return other;
}

const spokenDay = (date) => new Date(`${date}T00:00:00Z`).toLocaleDateString('en-US', { timeZone: 'UTC', weekday: 'short', year: 'numeric', month: 'short', day: 'numeric' });
const confirmation = ({ date, email }, service, clock) => `✅ Appointment booked: ${service} on ${spokenDay(date)} at ${clock}. A confirmation email is on its way to ${email}.`;

// The half hour that began on the business's clock at `hours` from now: ['2026-12-26', '14:30'].
function businessSlot(hours) {
  const [date, clock] = new Date(Date.now() + hours * 3600000).toLocaleString('sv-SE', { timeZone: TEST_TIMEZONE }).split(' ');
  return [date, `${clock.slice(0, 3)}${clock.slice(3, 5) < '30' ? '00' : '30'}`];
}

// --- Filling in the forms ----------------------------------------------------------------------
async function fillBooking(page, { name, email, service, date, time }) {
  if (name !== undefined) await page.type('#booking-name', name);
  if (email !== undefined) await page.type('#booking-email', email);
  if (service !== undefined) await page.set('#booking-service', service);
  if (date !== undefined) await page.set('#booking-date', date);
  if (time !== undefined) await page.set('#booking-time', time);
}
async function book(page, details) {
  await fillBooking(page, details);
  await page.click('#bookingForm button');
}
async function fillMessage(page, { name, email, message }) {
  await page.type('#contact-name', name);
  await page.type('#contact-email', email);
  await page.type('#contact-message', message);
}
async function writeMessage(page, details) {
  await fillMessage(page, details);
  await page.click('#contactForm button');
}

async function pressKeys(page, text) {
  for (const key of text) await page.key(key);
}
async function tabTo(page, selector) {
  for (let presses = 0; presses < 40; presses += 1) {
    if (await page.run((sel) => document.activeElement.matches(sel), selector)) return;
    await page.key('Tab');
  }
  assert.fail(`${selector} was not reached with the Tab key`);
}
// Date fields take year, month and day in the order of the computer's regional settings.
async function findDateOrder() {
  const page = await browser.newPage({ locale: 'en-US' });
  try {
    for (const order of [(y, m, d) => y + m + d, (y, m, d) => m + d + y, (y, m, d) => d + m + y]) {
      await page.run(() => { document.body.innerHTML = '<input type="date" max="2099-12-31">'; document.querySelector('input').focus(); });
      await pressKeys(page, order('2031', '04', '25'));
      if (await value(page, 'input') === '2031-04-25') return order;
    }
  } finally {
    await page.close();
  }
  throw new Error('No order of year, month and day was accepted by the date field');
}

// --- The calendar --------------------------------------------------------------------------------
// Turns the calendar's pages until a day is on screen.
async function showDay(page, date) {
  for (let turns = 0; turns < 70; turns += 1) {
    const direction = await page.waitFor((day) => {
      const days = [...document.querySelectorAll('#calendar td[data-date]')].map((el) => el.dataset.date).sort();
      if (!days.length) return null;
      if (day < days[0]) return 'prev';
      return day > days.at(-1) ? 'next' : 'here';
    }, date);
    if (direction === 'here') return;
    await page.click(`.fc-${direction}-button`);
  }
  assert.fail(`${date} was not found in the calendar`);
}
// Where the half hour that starts at `time` is on the screen, in the week and day views.
async function slot(page, date, time) {
  await showDay(page, date);
  const { y } = await page.centreOf(`#calendar .fc-timegrid-slot-lane[data-time="${time}:00"]`);
  const x = await page.run((day) => {
    const column = document.querySelector(`#calendar .fc-timegrid-col[data-date="${day}"]`).getBoundingClientRect();
    return column.left + column.width / 2;
  }, date);
  return { x, y };
}
async function clickSlot(page, date, time) {
  const { x, y } = await slot(page, date, time);
  await page.clickAt(x, y);
}
const PICKED = 'Date and time filled in from the calendar. Add your details and press Book Now.';
// Clicks a free time and waits until the form has been filled in with it.
async function pickSlot(page, date, time) {
  await clickSlot(page, date, time);
  await says(page, BOOKING, PICKED);
  await picked(page, date, time);
}
// Clicks a day in the month view, beside its number, because bookings may cover the rest.
async function clickDay(page, date) {
  await showDay(page, date);
  await page.click(`#calendar td[data-date="${date}"] .fc-daygrid-day-top`);
}
// What is drawn on a day: ['10:00am - 11:00am Booked – Web Design', ...]
const drawn = (page, date) => page.run((day) => [...document.querySelectorAll(`#calendar td[data-date="${day}"] .fc-event`)]
  .map((el) => `${el.querySelector('.fc-event-time').textContent} ${el.querySelector('.fc-event-title').textContent}`), date);
// The view, its buttons (as a screen reader names them), its title and its days.
const calendarLook = (page) => page.run(() => ({
  view: /fc-(\w+)-view/.exec(document.querySelector('#calendar .fc-view').className)[1],
  buttons: [...document.querySelectorAll('#calendar .fc-toolbar button')].map((el) => el.getAttribute('aria-label') || el.textContent.trim()),
  title: document.querySelector('#calendar .fc-toolbar-title').textContent,
  days: [...document.querySelectorAll('#calendar td[data-date]')].map((el) => el.dataset.date),
}));
// How many times the calendar has asked for booked times, and how many answers it has received.
const asked = (page) => page.requests.filter((r) => r.url.includes('/api/public-appointments')).length;
const answered = (page) => page.run(() => performance.getEntriesByType('resource').filter((e) => e.name.includes('/api/public-appointments')).length);
const shows = (page, date, expected) => eventually(async () => assert.deepEqual(await drawn(page, date), expected));

// --- Looks ----------------------------------------------------------------------------------------
// The contrast between a colour of an element and the background it is seen on (1 to 21).
function contrast(page, selector, property = 'color') {
  return page.run((sel, prop) => {
    const read = (text) => { const [r, g, b, a = 1] = text.match(/[\d.]+/g).map(Number); return { rgb: [r, g, b], a }; };
    const mix = (top, a, below) => below.map((c, i) => top[i] * a + c * (1 - a));
    const light = (rgb) => rgb.map((c) => c / 255).map((c) => (c <= 0.03928 ? c / 12.92 : ((c + 0.055) / 1.055) ** 2.4))
      .reduce((sum, c, i) => sum + c * [0.2126, 0.7152, 0.0722][i], 0);
    const element = document.querySelector(sel);
    const from = prop === 'outlineColor' ? element.parentElement : element; // an outline lies outside its element
    let background = [255, 255, 255];
    let opacity = 1;
    const around = [];
    for (let el = from; el; el = el.parentElement) around.unshift(getComputedStyle(el));
    around.forEach((style) => {
      const { rgb, a } = read(style.backgroundColor);
      background = mix(rgb, a, background);
      opacity *= Number(style.opacity);
    });
    const { rgb, a } = read(getComputedStyle(element)[prop]);
    const [dark, bright] = [light(mix(rgb, a * opacity, background)), light(background)].sort((x, y) => x - y);
    return (bright + 0.05) / (dark + 0.05);
  }, selector, property);
}

describe('the public page in a browser', { skip: browserFile ? false : whyNoBrowser(), concurrency: 8 }, () => {
  before(async () => {
    stack = await startStack();
    browser = await launchBrowser(browserFile);
    dateOrder = await findDateOrder();
  });
  after(async () => {
    await browser?.close();
    await stack?.stop();
  });

  // --- Booking by typing ---------------------------------------------------------------------------
  test('a booking typed into the form is confirmed on the page and by email', async (t) => {
    const page = await open(t, { cdn: calendarRefused });
    const ann = person({ service: 'SEO', time: '15:30' });
    await book(page, { ...ann, name: '  Ann   Lee ' });
    await says(page, BOOKING, confirmation(ann, 'SEO & Analytics', '3:30 PM'));
    assert.ok(await hasClass(page, BOOKING, 'success'));

    const [appointment] = await stored(ann.email);
    assert.deepEqual([appointment.name, appointment.service, appointment.date, appointment.time], ['Ann Lee', 'SEO', ann.date, '15:30']);
    const mail = await stack.mail.waitFor((m) => m.to.includes(ann.email));
    assert.match(mail.text, /Your SEO & Analytics appointment is scheduled for .* at 3:30 PM \(Eastern Time\)/);
    assert.deepEqual(await page.run(() => [...new FormData(document.getElementById('bookingForm')).values()]), ['', '', '', '', ''], 'the form is empty again');
  });

  test('when the confirmation email cannot be sent, the visitor is told that the booking is saved', async (t) => {
    const page = await open(t, { cdn: calendarRefused });
    const ann = person({ email: 'nobody-booking@bounce.test' });
    await book(page, ann);
    await says(page, BOOKING, `✅ Appointment booked: Web Design on ${spokenDay(ann.date)} at 10:00 AM. We could not send the confirmation email, but your appointment is saved.`);
    assert.equal((await stored(ann.email)).length, 1);
  });

  test('the sentence is right for visitors whose language writes "a.m." with a full stop', async (t) => {
    const page = await open(t, { cdn: calendarRefused, locale: 'en-CA' });
    const ann = person({ time: '09:00' });
    await book(page, ann);
    await page.waitFor((sel) => document.querySelector(sel).classList.contains('success'), BOOKING);
    assert.match(await page.text(BOOKING), /at 9:00 a\.m\. A confirmation email is on its way/);
  });

  test('an email address with letters like ü in its domain can be used', async (t) => {
    const page = await open(t, { cdn: calendarRefused });
    await book(page, person({ email: 'jo@müller.test' }));
    await page.waitFor((sel) => document.querySelector(sel).classList.contains('success'), BOOKING);
    assert.equal((await stored('jo@xn--mller-kva.test')).length, 1);
    assert.ok(await stack.mail.waitFor((m) => m.to.includes('jo@xn--mller-kva.test')));
  });

  // --- Validation messages --------------------------------------------------------------------------
  test('the booking form names what is missing, one thing at a time, and sends nothing', async (t) => {
    const page = await open(t, { cdn: calendarRefused });
    const steps = [
      [{}, 'Please enter your name.'],
      [{ name: '   ' }, 'Please enter your name.'],
      [{ name: 'Ann Lee' }, 'Please enter a valid email address.'],
      [{ email: 'ann' }, 'Please enter a valid email address.'],
      [{ email: 'ann@example' }, 'Please enter a valid email address.'],
      [{ email: 'ann@example.test' }, 'Please select a service.'],
      [{ service: 'Development' }, 'Please choose a date.'],
      [{ date: dateInDays(3) }, 'Please choose a time.'],
    ];
    for (const [details, expected] of steps) {
      await book(page, details);
      await says(page, BOOKING, expected);
      assert.ok(await hasClass(page, BOOKING, 'error'));
    }
    assert.deepEqual(posts(page, '/api/appointments'), []);
    assert.equal(await value(page, '#booking-name'), 'Ann Lee', 'what was typed is kept');
  });

  test('the booking form shows why the server refuses a booking, and accepts the corrected one', async (t) => {
    const page = await open(t, { cdn: calendarRefused });
    const passed = 'That date and time has already passed. Please choose a time in the future.';
    const good = person({ date: dateInDays(365) }); // the last day that can be booked
    const refused = [
      [{ date: dateInDays(-1) }, passed],
      [{ date: dateInDays(366) }, 'Appointments can be booked up to one year ahead.'],
      [{ name: 'Ann\u202ELee' }, 'Name contains characters that are not allowed.'],
      [{ name: '\u3164' }, 'Please enter your name.'], // a letter that is drawn as nothing at all
      [{ email: 'ann@example..test' }, 'Please enter a valid email address.'],
      [{ name: 'Ann\u202ELee', date: dateInDays(-1) }, `Name contains characters that are not allowed. ${passed}`],
    ];
    // The night on which the clocks of the business go forward. In a few days of the year the
    // next one is more than a year away.
    const noon = (days) => new Date(`${dateInDays(days)}T17:00:00Z`).toLocaleTimeString('en-GB', { timeZone: TEST_TIMEZONE }).slice(0, 2);
    const night = Array.from({ length: 365 }, (_, i) => i + 1).find((days) => noon(days - 1) === '12' && noon(days) === '13');
    if (night) refused.push([{ date: dateInDays(night), time: '02:30' }, 'The clocks change that night and skip this time. Please choose another time.']);

    for (const [details, expected] of refused) {
      await book(page, { ...good, ...details });
      await says(page, BOOKING, `❌ ${expected}`);
      assert.ok(await hasClass(page, BOOKING, 'error'));
    }
    assert.equal((await stored(good.email)).length, 0);
    await book(page, good);
    await says(page, BOOKING, confirmation(good, 'Web Design', '10:00 AM'));
  });

  test('the contact form names what is missing or wrong', async (t) => {
    const page = await open(t, { cdn: calendarRefused });
    const steps = [
      [{ name: '', email: '', message: '' }, 'Please enter your name.'],
      [{ name: 'Carl', email: 'carl@', message: '' }, 'Please enter a valid email address.'],
      [{ name: 'Carl', email: 'carl@example.test', message: ' ' }, 'Please enter a message.'],
    ];
    for (const [details, expected] of steps) {
      await writeMessage(page, details);
      await says(page, CONTACT, expected);
      assert.ok(await hasClass(page, CONTACT, 'error'));
    }
    assert.deepEqual(posts(page, '/api/contact'), []);
    await page.set('#contact-message', 'ding\u0007');
    await page.click('#contactForm button');
    await says(page, CONTACT, '❌ Message contains characters that are not allowed.');
  });

  test('nobody can type more than the server accepts', async (t) => {
    const page = await open(t, { cdn: calendarRefused });
    await writeMessage(page, { name: 'N'.repeat(150), email: 'long@example.test', message: 'M'.repeat(2100) });
    await says(page, CONTACT, THANKS);
    const mail = await stack.mail.waitFor((m) => m.replyTo.includes('long@example.test'));
    assert.equal(mail.subject, `New website message from ${'N'.repeat(100)}`);
    assert.match(mail.text, /\nM{2000}\s*$/);
  });

  // --- Contact form -----------------------------------------------------------------------------------
  test('a contact message arrives in the business inbox and can be answered', async (t) => {
    const page = await open(t, { cdn: calendarRefused });
    await writeMessage(page, { name: 'Carl Contact', email: 'carl.contact@example.test', message: 'Do you build shops?\n<b>Soon</b> & cheap?' });
    await says(page, CONTACT, THANKS);
    assert.ok(await hasClass(page, CONTACT, 'success'));
    const mail = await stack.mail.waitFor((m) => m.subject === 'New website message from Carl Contact');
    assert.deepEqual([mail.to, mail.replyTo], [[TEST_OWNER_INBOX], ['carl.contact@example.test']]);
    assert.match(mail.text, /Do you build shops\?\r?\n<b>Soon<\/b> & cheap\?/);
    assert.equal(await value(page, '#contact-message'), '');
  });

  // --- Double clicks, limits and outages ----------------------------------------------------------------
  test('a double click sends one message and makes one booking', async (t) => {
    let gate = promise();
    const page = await open(t, { cdn: calendarRefused, answer: async (request) => { if (request.method === 'POST') await gate.waiting; } });
    const button = (form) => page.run((sel) => { const { textContent, disabled } = document.querySelector(`${sel} button`); return [textContent, disabled]; }, form);
    const ann = person();

    // The answer is held back until the second click has been made.
    await writeMessage(page, { name: 'Dora Double', email: 'dora@example.test', message: 'Once, please.' });
    await page.click('#contactForm button');
    assert.deepEqual(await button('#contactForm'), ['Sending…', true]);
    gate.resolve();
    await says(page, CONTACT, THANKS);
    assert.deepEqual(await button('#contactForm'), ['Send Message', false]);
    assert.equal(posts(page, '/api/contact').length, 1);
    assert.equal(stack.mail.messages.filter((m) => m.replyTo.includes('dora@example.test')).length, 1);

    gate = promise();
    await book(page, ann);
    await page.click('#bookingForm button');
    await page.run(() => document.getElementById('booking-name').focus());
    await page.key('Enter');
    assert.deepEqual(await button('#bookingForm'), ['Booking…', true]);
    gate.resolve();
    await says(page, BOOKING, confirmation(ann, 'Web Design', '10:00 AM'));
    assert.deepEqual(await button('#bookingForm'), ['Book Now', false]);
    assert.equal(posts(page, '/api/appointments').length, 1);
    assert.equal((await stored(ann.email)).length, 1);
  });

  test('a visitor over the limit is told how long to wait, and keeps what was typed', async (t) => {
    const app = await startApp({ mongoUri: stack.mongo.uri('browser_limits'), smtpPort: stack.mail.port, env: { BOOKINGS_PER_HOUR: '1', CONTACT_PER_HOUR: '1' } });
    t.after(() => app.stop());
    const page = await open(t, { app, cdn: calendarRefused });
    const first = person();
    const second = person();
    await book(page, first);
    await says(page, BOOKING, confirmation(first, 'Web Design', '10:00 AM'));
    await book(page, second);
    await says(page, BOOKING, '❌ Too many booking requests. Please try again in 60 minutes.');
    assert.equal(await value(page, '#booking-email'), second.email);

    const message = { name: 'Lisa Limit', email: 'lisa@example.test', message: 'Hello' };
    await writeMessage(page, message);
    await says(page, CONTACT, THANKS);
    await writeMessage(page, message);
    await says(page, CONTACT, '❌ Too many messages. Please try again in 60 minutes.');
    assert.equal(await value(page, '#contact-message'), 'Hello');
  });

  test('when the server is gone the visitor is told, and can send the same form again later', async (t) => {
    const settings = { mongoUri: stack.mongo.uri('browser_restart'), smtpPort: stack.mail.port };
    let app = await startApp(settings);
    t.after(() => app.stop());
    const page = await open(t, { app, cdn: calendarRefused });
    const ann = person();
    await app.stop();
    await book(page, ann);
    await says(page, BOOKING, OFFLINE);
    await writeMessage(page, { name: 'Olga Offline', email: 'olga@example.test', message: 'Hello?' });
    await says(page, CONTACT, OFFLINE);

    app = await startApp({ ...settings, port: app.port });
    await page.click('#bookingForm button');
    await says(page, BOOKING, confirmation(ann, 'Web Design', '10:00 AM'));
    await page.click('#contactForm button');
    await says(page, CONTACT, THANKS);
  });

  test('when the database or the mail server is gone the page says so and the rest keeps working', async (t) => {
    // This app reaches the database through a relay, which is cut to cause the outage.
    const sockets = new Set();
    const relay = net.createServer((incoming) => {
      const outgoing = net.connect(Number(new URL(stack.mongoUri).port), '127.0.0.1');
      for (const [from, to] of [[incoming, outgoing], [outgoing, incoming]]) {
        sockets.add(from);
        from.on('error', () => {}).on('close', () => to.destroy()).pipe(to);
      }
    });
    await new Promise((resolve) => relay.listen(0, '127.0.0.1', resolve));
    const cutRelay = () => { relay.close(); sockets.forEach((socket) => socket.destroy()); };
    t.after(cutRelay);
    const mail = await startMailSink();
    t.after(() => mail.stop());
    const app = await startApp({ mongoUri: `mongodb://127.0.0.1:${relay.address().port}/browser_outage`, smtpPort: mail.port });
    t.after(() => app.stop());
    const page = await open(t, { app, cdn: calendarFiles ? calendarWorks : calendarRefused });
    cutRelay();
    await eventually(async () => assert.equal((await client(app.baseUrl).get('/api/health')).status, 503));

    const ann = person();
    await book(page, ann);
    await says(page, BOOKING, '❌ The booking system is temporarily unavailable. Please try again in a few minutes.');
    assert.equal(await value(page, '#booking-email'), ann.email);
    if (calendarFiles) {
      await page.click('.fc-next-button');
      await says(page, CALENDAR, NOT_LOADED);
    }
    const message = { name: 'Olga Outage', email: 'olga.outage@example.test', message: 'Is the calendar broken?' };
    await writeMessage(page, message);
    await says(page, CONTACT, THANKS);

    mail.setDown(true);
    await writeMessage(page, message);
    await says(page, CONTACT, '❌ Your message could not be sent. Please try again later.');
    assert.equal(await value(page, '#contact-message'), message.message);
  });

  // --- The outcome of a form is in sight -----------------------------------------------------------------
  // Scrolls down from the top of the page, no further than needed to see the whole button
  // ('nearest'), or until the button is in the middle ('center').
  const scrollToButton = (page, form, block) => page.run((sel, where) => {
    window.scrollTo({ top: 0, behavior: 'instant' });
    document.querySelector(`${sel} button`).scrollIntoView({ block: where, behavior: 'instant' });
    return document.querySelector(`${sel} button`).getBoundingClientRect().bottom;
  }, form, block);
  // page.click() would scroll the button to the middle first.
  async function pressWhereItIs(page, form) {
    const { x, y } = await page.run((sel) => { const box = document.querySelector(`${sel} button`).getBoundingClientRect(); return { x: box.left + box.width / 2, y: box.top + box.height / 2 }; }, form);
    await page.clickAt(x, y);
  }
  // Waits until the page stands still and a whole message can be seen between the header and
  // the lower edge of the screen.
  async function inSight(page, selector) {
    let last;
    await eventually(async () => {
      const [header, top, bottom, screen] = await page.run((sel) => {
        const box = document.querySelector(sel).getBoundingClientRect();
        return [document.querySelector('header').getBoundingClientRect().bottom, box.top, box.bottom, window.innerHeight];
      }, selector);
      const before = last;
      last = top;
      assert.equal(top, before, 'the page stands still');
      assert.ok(top >= header && bottom <= screen, `the message is at ${top}-${bottom}, and ${header}-${screen} can be seen`);
    });
  }
  // The note about the timezone comes from the server. On a phone it adds a line to the form.
  const settingsShown = (page) => says(page, '#booking .timezone-note', 'All times are in Eastern Time.');
  // Uses each form three times: left empty, refused by the server, and accepted.
  async function everyOutcome(t, visitor, press) {
    let mailWorks = false;
    const answer = (request) => (request.url.endsWith('/api/contact') && !mailWorks ? { status: 502, body: { error: 'Your message could not be sent. Please try again later.' } } : undefined);
    const page = await open(t, { ...visitor, mobile: visitor.width < 768, cdn: calendarRefused, answer });
    await settingsShown(page);
    const ann = person();
    await someoneElseBooks({ date: ann.date, time: '10:30' });

    await press(page, '#contactForm', CONTACT, 'Please enter your name.');
    await fillMessage(page, { name: 'Vera View', email: 'vera@example.test', message: 'Hello' });
    await press(page, '#contactForm', CONTACT, '❌ Your message could not be sent. Please try again later.');
    mailWorks = true;
    await press(page, '#contactForm', CONTACT, THANKS);

    await press(page, '#bookingForm', BOOKING, 'Please enter your name.');
    await fillBooking(page, ann);
    await press(page, '#bookingForm', BOOKING, TAKEN);
    await page.set('#booking-time', '09:30');
    await press(page, '#bookingForm', BOOKING, confirmation(ann, 'Web Design', '9:30 AM'));
  }
  for (const [width, height] of [[1440, 789], [1366, 641], [375, 667], [390, 844]]) {
    test(`${width}x${height}: the outcome of both forms comes into sight when the page was scrolled just far enough to reach the button`, async (t) => {
      await everyOutcome(t, { width, height }, async (page, form, message, expected) => {
        const button = await scrollToButton(page, form, 'nearest');
        assert.ok(Math.abs(button - height) < 1, `the button ends at the lower edge of the screen, not at ${button}`);
        await pressWhereItIs(page, form);
        await says(page, message, expected);
        await inSight(page, message);
      });
    });

    test(`${width}x${height}: nothing moves when the outcome of a form can be seen already`, async (t) => {
      // Without gliding, a movement would be complete by the time the message is there.
      await everyOutcome(t, { width, height, media: { 'prefers-reduced-motion': 'reduce' } }, async (page, form, message, expected) => {
        await scrollToButton(page, form, 'center');
        const before = await page.run(() => window.scrollY);
        await pressWhereItIs(page, form);
        await says(page, message, expected);
        assert.equal(await page.run(() => window.scrollY), before);
        await inSight(page, message);
      });
    });
  }

  test('on a phone the outcome also comes into sight after Enter in the first field, and when the visitor has scrolled on', async (t) => {
    const gate = promise();
    const page = await open(t, { width: 375, height: 667, mobile: true, cdn: calendarRefused, answer: async (request) => { if (request.method === 'POST') await gate.waiting; } });
    await settingsShown(page);
    const ann = person();
    await page.type('#booking-name', ann.name);
    await page.key('Enter');
    await says(page, BOOKING, 'Please enter a valid email address.');
    await inSight(page, BOOKING);

    await book(page, ann);
    const below = await page.run((sel) => {
      document.querySelector('main').style.paddingBottom = '1000px'; // the calendar, which is left out here, makes the page as long
      window.scrollTo({ top: document.body.scrollHeight, behavior: 'instant' });
      return document.querySelector(sel).getBoundingClientRect().bottom;
    }, BOOKING);
    assert.ok(below < 0, 'the form is above the screen');
    gate.resolve();
    await says(page, BOOKING, confirmation(ann, 'Web Design', '10:00 AM'));
    await inSight(page, BOOKING);
  });

  test('on a phone the outcome stays in sight when the note about the timezone arrives after it', async (t) => {
    const gate = promise();
    const page = await open(t, { width: 375, height: 667, mobile: true, cdn: calendarRefused, answer: async (request) => { if (request.url.endsWith('/api/config')) await gate.waiting; } });
    await scrollToButton(page, '#bookingForm', 'nearest');
    await pressWhereItIs(page, '#bookingForm');
    await says(page, BOOKING, 'Please enter your name.');
    await inSight(page, BOOKING);
    gate.resolve();
    await settingsShown(page);
    await inSight(page, BOOKING);
  });

  for (const [width, height] of [[1440, 789], [375, 667]]) {
    test(`${width}x${height}: when a time in the calendar cannot be picked, the reason comes into sight`, withCalendar, async (t) => {
      const page = await open(t, { width, height, mobile: width < 768 });
      await settingsShown(page);
      const clickAtTop = async (date) => { // with the start of the calendar section at the top of the screen
        await showDay(page, date);
        const point = await page.run((day) => {
          document.getElementById('calendar-section').scrollIntoView({ behavior: 'instant' });
          const column = document.querySelector(`#calendar .fc-timegrid-col[data-date="${day}"]`).getBoundingClientRect();
          const scroller = document.querySelector('#calendar .fc-timegrid-body').closest('.fc-scroller').getBoundingClientRect();
          return { x: column.left + column.width / 2, y: scroller.top + 60 };
        }, date);
        await page.clickAt(point.x, point.y);
      };
      await clickAtTop(dateInDays(-1));
      await says(page, CALENDAR, PASSED);
      await inSight(page, CALENDAR);
      if (width < 768) return; // a phone would have to turn 366 days one by one
      await clickAtTop(dateInDays(366));
      await says(page, CALENDAR, 'Appointments can be booked up to one year ahead. Please pick an earlier date.');
      await inSight(page, CALENDAR);
    });
  }

  // --- A slow or missing calendar server -------------------------------------------------------------------
  const slowCases = [
    ['the calendar server hangs', calendarHangs],
    ['only the calendar script hangs', (request) => (request.url.endsWith('.js') ? calendarHangs() : calendarFiles?.get(request.url) ?? 'fail')],
    ['the calendar server refuses the connection', calendarRefused],
  ];
  for (const [situation, cdn] of slowCases) {
    test(`${situation}: the page is drawn and both forms and the theme switch work`, async (t) => {
      const page = await open(t, { cdn, waitForLoad: false });
      await page.waitFor(() => performance.getEntriesByName('first-contentful-paint').length);
      await says(page, '#booking .timezone-note', 'All times are in Eastern Time.');
      await page.click('#darkModeToggle');
      assert.ok(await hasClass(page, 'body', 'dark-mode'));
      const ann = person();
      await book(page, ann);
      await says(page, BOOKING, confirmation(ann, 'Web Design', '10:00 AM'));
      await writeMessage(page, { name: 'Sue Slow', email: 'sue@example.test', message: 'Hello' });
      await says(page, CONTACT, THANKS);
      assert.equal(await page.run(() => location.href), `${stack.baseUrl}/`, 'nothing typed is in the address');
      if (cdn === calendarRefused) await says(page, CALENDAR, 'The calendar could not be loaded. You can still book with the form above.');
    });
  }

  test('without the calendar server only the message is shown: no empty box and no hint to click a free time', async (t) => {
    const page = await open(t, { cdn: calendarRefused });
    const message = 'The calendar could not be loaded. You can still book with the form above.';
    await says(page, CALENDAR, message);
    // innerText leaves out what is hidden.
    const seen = await page.run(() => document.getElementById('calendar-section').innerText.split('\n').map((line) => line.trim()).filter(Boolean));
    assert.deepEqual(seen, ['Booked Slots Calendar', message]);
    assert.equal(await page.run(() => document.getElementById('calendar').getClientRects().length), 0, 'the box is not drawn');
  });

  test('a calendar that arrives late is drawn with the booking made in the meantime', withCalendar, async (t) => {
    const gate = promise();
    const page = await open(t, { cdn: (request) => gate.waiting.then(() => calendarWorks(request)), waitForLoad: false });
    await says(page, '#booking .timezone-note', 'All times are in Eastern Time.');
    const ann = person();
    await book(page, ann);
    await says(page, BOOKING, confirmation(ann, 'Web Design', '10:00 AM'));
    gate.resolve();
    await showDay(page, ann.date);
    await shows(page, ann.date, ['10:00am - 11:00am Booked – Web Design']);
  });

  // --- Booking with the calendar ----------------------------------------------------------------------------
  for (const [view, time, clock, span] of [['week', '14:30', '2:30 PM', '2:30pm - 3:30pm'], ['day', '09:00', '9:00 AM', '9:00am - 10:00am']]) {
    test(`${view} view: clicking a free time fills in the form, and the booking then appears with am or pm`, withCalendar, async (t) => {
      const page = await open(t);
      const ann = person({ service: 'Development' });
      if (view === 'day') {
        await showDay(page, ann.date);
        await page.click('.fc-timeGridDay-button');
      }
      await pickSlot(page, ann.date, time);
      assert.equal(await focused(page), 'booking-name');
      await book(page, { name: ann.name, email: ann.email, service: ann.service });
      await says(page, BOOKING, confirmation(ann, 'Development', clock));
      await shows(page, ann.date, [`${span} Booked – Development`]);
    });
  }

  test('month view: clicking a day fills in the date, and the time is still asked for', withCalendar, async (t) => {
    const page = await open(t);
    const ann = person({ time: '16:00' });
    await page.click('.fc-dayGridMonth-button');
    await clickDay(page, ann.date);
    await says(page, BOOKING, 'Date filled in from the calendar. Choose a time, add your details and press Book Now.');
    assert.deepEqual([await value(page, '#booking-date'), await value(page, '#booking-time')], [ann.date, '']);
    await book(page, { name: ann.name, email: ann.email, service: ann.service });
    await says(page, BOOKING, 'Please choose a time.');
    await book(page, { time: ann.time });
    await says(page, BOOKING, confirmation(ann, 'Web Design', '4:00 PM'));
    await shows(page, ann.date, ['4p Booked – Web Design']);
  });

  test('month view: "+N more" lists all bookings of the day, names nobody and passes underneath the header', withCalendar, async (t) => {
    const [date] = newNight(); // the last booking runs past midnight, so nobody else gets the next day
    const booked = [
      ['09:00', 'Web Design', '9a Booked – Web Design'],
      ['10:30', 'Development', '10:30a Booked – Development'],
      ['12:00', 'SEO', '12p Booked – SEO & Analytics'],
      ['14:00', 'Web Design', '2p Booked – Web Design'],
      ['15:30', 'Development', '3:30p Booked – Development'],
      ['23:30', 'SEO', '11:30p Booked – SEO & Analytics'],
    ];
    const people = await Promise.all(booked.map(([time, service]) => someoneElseBooks({ date, time, service })));
    const page = await open(t, { height: 700 });
    await page.click('.fc-dayGridMonth-button');
    await showDay(page, date);
    const link = `#calendar td[data-date="${date}"] .fc-daygrid-more-link`;
    await page.waitFor((sel) => document.querySelector(sel), link);
    const inCell = await page.run((day) => [...document.querySelectorAll(`#calendar td[data-date="${day}"] .fc-event`)].filter((el) => getComputedStyle(el).visibility === 'visible').length, date);
    assert.equal(await page.text(link), `+${booked.length - inCell} more`);

    await page.click(link);
    await page.waitFor(() => document.querySelector('.fc-popover'));
    assert.equal(await page.text('.fc-popover .fc-popover-title'), new Date(date).toLocaleDateString('en-US', { timeZone: 'UTC', year: 'numeric', month: 'long', day: 'numeric' }));
    assert.deepEqual(await page.run(() => [...document.querySelectorAll('.fc-popover .fc-event')].map((el) => `${el.querySelector('.fc-event-time').textContent} ${el.querySelector('.fc-event-title').textContent}`)), booked.map(([, , line]) => line));
    const source = await page.run(() => document.documentElement.outerHTML);
    for (const { name, email } of people) assert.ok(!source.includes(name) && !source.includes(email));

    // The page is scrolled until the list is partly, and then almost wholly, behind the header.
    await page.run(() => { document.querySelector('main').style.paddingBottom = '1000px'; }); // room to scroll that far
    for (const part of [0.2, 0.5, 0.9]) {
      const onTop = await page.run((share) => {
        const list = document.querySelector('.fc-popover');
        const header = document.querySelector('header');
        window.scrollBy({ top: list.getBoundingClientRect().top + list.offsetHeight * share - header.offsetHeight, behavior: 'instant' });
        const box = list.getBoundingClientRect();
        const edge = header.getBoundingClientRect().bottom;
        const seen = { header: new Set(), below: new Set() };
        for (let x = box.left + 5; x < box.right - 5; x += 10) {
          for (let y = Math.max(box.top, 0) + 5; y < box.bottom - 5; y += 5) {
            if (Math.abs(y - edge) < 2) continue;
            const el = document.elementFromPoint(x, y);
            seen[y < edge ? 'header' : 'below'].add(el.closest('header') ? 'header' : el.closest('.fc-popover') ? 'list' : el.tagName);
          }
        }
        return { header: [...seen.header], below: [...seen.below] };
      }, part);
      assert.deepEqual(onTop, { header: ['header'], below: ['list'] }, `with ${part * 100}% of the list behind the header`);
    }
  });

  test('a booking at 23:30 is one line on its own day in month view, and is shown on both days in week and day view', withCalendar, async (t) => {
    const [evening, morning] = newNight();
    await someoneElseBooks({ date: evening, time: '23:30' });
    const page = await open(t);
    await page.click('.fc-dayGridMonth-button');
    await showDay(page, evening);
    await shows(page, evening, ['11:30p Booked – Web Design']);
    assert.deepEqual(await drawn(page, morning), []);
    const [line, day] = await page.run((date) => [`td[data-date="${date}"] .fc-event`, `td[data-date="${date}"]`]
      .map((sel) => { const box = document.querySelector(`#calendar ${sel}`).getBoundingClientRect(); return { left: box.left, right: box.right }; }), evening);
    assert.ok(line.left >= day.left && line.right <= day.right, `the line is at ${line.left}-${line.right}, the day at ${day.left}-${day.right}`);

    for (const view of ['timeGridWeek', 'timeGridDay']) {
      await page.click(`.fc-${view}-button`);
      await showDay(page, evening);
      await shows(page, evening, ['11:30pm - 12:00am Booked – Web Design']);
      await showDay(page, morning);
      await shows(page, morning, ['12:00am - 12:30am Booked – Web Design']);
    }
  });

  test('times that have passed or are too far ahead cannot be picked', withCalendar, async (t) => {
    const page = await open(t);
    const [date, time] = businessSlot(-2);
    await clickSlot(page, date, time);
    await says(page, CALENDAR, PASSED);
    await page.click('.fc-dayGridMonth-button');
    await clickDay(page, dateInDays(-1));
    await says(page, CALENDAR, PASSED);
    await clickDay(page, dateInDays(366));
    await says(page, CALENDAR, 'Appointments can be booked up to one year ahead. Please pick an earlier date.');
    assert.equal(await value(page, '#booking-date'), '');
    await clickDay(page, dateInDays(365));
    await says(page, CALENDAR, '');
    assert.equal(await value(page, '#booking-date'), dateInDays(365));
  });

  test('after a clash the calendar shows the taken time, without saying who took it', withCalendar, async (t) => {
    const page = await open(t);
    const ann = person({ time: '13:00' });
    await showDay(page, ann.date);
    await eventually(async () => assert.equal(await answered(page), asked(page)));
    const other = await someoneElseBooks({ date: ann.date, time: '13:30' });
    assert.deepEqual(await drawn(page, ann.date), [], 'the page does not know about it yet');

    await pickSlot(page, ann.date, ann.time);
    await book(page, { name: ann.name, email: ann.email, service: ann.service });
    await says(page, BOOKING, TAKEN);
    await shows(page, ann.date, ['1:30pm - 2:30pm Booked – Web Design']);
    const source = await page.run(() => document.documentElement.outerHTML);
    assert.ok(!source.includes(other.name) && !source.includes(other.email));

    // Another service at the same time is free.
    assert.equal(await value(page, '#booking-email'), ann.email);
    await book(page, { service: 'Development' });
    await says(page, BOOKING, confirmation(ann, 'Development', '1:00 PM'));
    await eventually(async () => assert.deepEqual((await drawn(page, ann.date)).sort(), ['1:00pm - 2:00pm Booked – Development', '1:30pm - 2:30pm Booked – Web Design']));
  });

  test('a booking that runs past midnight is also shown on the next day, a Sunday', withCalendar, async (t) => {
    await someoneElseBooks({ service: 'SEO', date: saturday, time: '23:30' });
    const page = await open(t);
    await showDay(page, saturday);
    await shows(page, saturday, ['11:30pm - 12:00am Booked – SEO & Analytics']);
    await showDay(page, sunday);
    await shows(page, sunday, ['12:00am - 12:30am Booked – SEO & Analytics']);
    await page.click('.fc-timeGridDay-button');
    await showDay(page, sunday);
    await shows(page, sunday, ['12:00am - 12:30am Booked – SEO & Analytics']);
    // In month view it is not a second line at the start of the next week.
    await page.click('.fc-dayGridMonth-button');
    await showDay(page, saturday);
    await shows(page, saturday, ['11:30p Booked – SEO & Analytics']);
    await showDay(page, sunday);
    assert.deepEqual(await drawn(page, sunday), []);
    await page.click('.fc-timeGridDay-button');
    await showDay(page, sunday);

    const ann = person({ service: 'SEO', date: sunday });
    await pickSlot(page, sunday, '00:30');
    await book(page, { name: ann.name, email: ann.email, service: ann.service });
    await says(page, BOOKING, confirmation(ann, 'SEO & Analytics', '12:30 AM'));
  });

  // --- Late answers ---------------------------------------------------------------------------------------------
  // The visitor leaves a week before its answer arrives. What the page then says must be about
  // the week on screen.
  for (const [situation, late, onScreen, message] of [
    ['a late failure does not put an error over a week that was loaded', 500, 200, ''],
    ['a late success does not hide that the week on screen was not loaded', 200, 500, NOT_LOADED],
  ]) {
    test(situation, withCalendar, async (t) => {
      const gates = [];
      const answer = async (request) => {
        if (!request.url.includes('/api/public-appointments')) return undefined;
        const gate = promise();
        gates.push(gate);
        return { status: await gate.waiting, body: [] };
      };
      const page = await open(t, { answer });
      const until = (questions, answers) => eventually(async () => assert.deepEqual([gates.length, await answered(page)], [questions, answers]));
      await until(1, 0);
      gates[0].resolve(200);
      await until(1, 1);
      await page.click('.fc-next-button');
      await until(2, 1);
      await page.click('.fc-next-button');
      await until(3, 1);
      gates[2].resolve(onScreen);
      await until(3, 2);
      await says(page, CALENDAR, message);
      gates[1].resolve(late);
      await until(3, 3);
      await page.run(() => fetch('/api/config').then((res) => res.json())); // by now the late answer has been handled
      assert.equal(await page.text(CALENDAR), message);
    });
  }

  // --- Visitors elsewhere ------------------------------------------------------------------------------------------
  for (const [timezone, hours] of [['Pacific/Kiritimati', 2], ['Pacific/Honolulu', -2]]) {
    test(`a visitor in ${timezone} sees and books the business's times`, withCalendar, async (t) => {
      const today = dateInDays(0);
      const page = await open(t, { timezone });
      const marked = await page.run(() => document.querySelector('#calendar td.fc-day-today')?.dataset.date);
      assert.ok([today, dateInDays(0)].includes(marked), `today at the business is marked, not ${marked}`);
      assert.equal(await page.text('#calendar-section .timezone-note'), 'All times are in Eastern Time.');

      // This half hour has passed on one of the two clocks and not on the other.
      const [date, time] = businessSlot(hours);
      if (hours < 0) {
        await clickSlot(page, date, time);
        await says(page, CALENDAR, PASSED);
      } else await pickSlot(page, date, time);

      const taken = await someoneElseBooks({ time: '08:00' });
      await showDay(page, taken.date);
      const ann = person({ date: taken.date, time: '11:00' });
      await pickSlot(page, ann.date, ann.time);
      await book(page, { name: ann.name, email: ann.email, service: ann.service });
      await says(page, BOOKING, confirmation(ann, 'Web Design', '11:00 AM'));
      await shows(page, ann.date, ['8:00am - 9:00am Booked – Web Design', '11:00am - 12:00pm Booked – Web Design']);
      const heights = await page.run((day) => [
        document.querySelector(`#calendar td[data-date="${day}"] .fc-event`),
        document.querySelector('#calendar .fc-timegrid-slot-lane[data-time="08:00:00"]'),
      ].map((el) => el.getBoundingClientRect().top), ann.date);
      assert.ok(Math.abs(heights[0] - heights[1]) < 4, `the booking is drawn beside 8 o'clock: ${heights}`);
      assert.equal((await stored(ann.email))[0].time, '11:00');
    });
  }

  test('without the site settings, a time is not called passed because of the visitor’s own clock', withCalendar, async (t) => {
    // In Kiritimati it is 18 or 19 hours later than at the business.
    const page = await open(t, { timezone: 'Pacific/Kiritimati', answer: (request) => (request.url.endsWith('/api/config') ? { status: 500, body: { error: 'broken' } } : undefined) });
    const [date, time] = businessSlot(2);
    await pickSlot(page, date, time);
    assert.equal(await page.text(CALENDAR), '');
  });

  // --- Theme --------------------------------------------------------------------------------------------------------------
  test('the theme is light at first, is remembered after a reload and is carried to the login page', async (t) => {
    const page = await open(t, { cdn: calendarRefused });
    const look = () => page.run(() => [document.body.className, getComputedStyle(document.body).backgroundColor, document.getElementById('darkModeToggle')?.checked]);
    assert.deepEqual(await look(), ['light-mode', 'rgb(247, 250, 252)', false]);
    await page.click('#darkModeToggle');
    assert.deepEqual(await look(), ['dark-mode', 'rgb(18, 18, 18)', true]);
    await page.goto(`${stack.baseUrl}/`);
    assert.deepEqual(await look(), ['dark-mode', 'rgb(18, 18, 18)', true]);

    const openLogin = async () => {
      await page.click('.hero-actions a[href="./login.html"]');
      await page.waitFor(() => location.pathname === '/login.html' && document.readyState === 'complete');
      return (await look())[0];
    };
    assert.equal(await openLogin(), 'dark-mode');
    await page.goto(`${stack.baseUrl}/`);
    await tabTo(page, '#darkModeToggle');
    await page.key(' ');
    assert.equal(await openLogin(), 'light-mode');
  });

  test('the scrollbar of the page follows the theme, also when the system prefers the other one', async (t) => {
    // Without a colour scheme of its own, a page gets a scrollbar in the system's colours.
    for (const [theme, system] of [['dark', 'light'], ['light', 'dark']]) {
      const page = await open(t, { cdn: calendarRefused, media: { 'prefers-color-scheme': system } });
      if (theme === 'dark') await page.click('#darkModeToggle');
      assert.equal(await page.run(() => getComputedStyle(document.documentElement).colorScheme), theme);
    }
  });

  for (const kept of [true, false]) {
    test(`after Back the switch and the theme follow the choice made on the dashboard (page ${kept ? '' : 'not '}kept by the browser)`, async (t) => {
      const page = await open(t, { address: '/login.html', cdn: calendarRefused });
      // A page that holds a lock is not kept in memory for the Back button.
      await page.cdp('Page.addScriptToEvaluateOnNewDocument', {
        source: `addEventListener('pageshow', (e) => { window.kept = e.persisted; });${kept ? '' : "navigator.locks.request('stay', () => new Promise(() => {}));"}`,
      });
      await page.type('#password', TEST_ADMIN_PASSWORD);
      await page.key('Enter');
      await page.waitFor(() => location.pathname === '/admin.html' && document.readyState === 'complete');
      await page.goto(`${stack.baseUrl}/`);
      assert.ok(!await hasClass(page, 'body', 'dark-mode'));
      await page.click('#darkModeToggle');

      await page.click('.hero-actions a[href="./login.html"]'); // leads straight to the dashboard
      await page.waitFor(() => location.pathname === '/admin.html' && document.readyState === 'complete');
      assert.ok(await hasClass(page, 'body', 'dark-mode'));
      await page.click('#themeSwitch');
      await page.run(() => history.back());
      await page.waitFor(() => location.pathname === '/' && document.readyState === 'complete' && window.kept !== undefined);
      assert.equal(await page.run(() => window.kept), kept);
      assert.deepEqual(await page.run(() => [document.body.className, document.getElementById('darkModeToggle').checked]), ['light-mode', false]);
    });
  }

  // --- Phones -----------------------------------------------------------------------------------------------------------------
  const longEmail = `${'a'.repeat(60)}@${'b'.repeat(60)}.example.test`;
  for (const [index, width] of [320, 375].entries()) {
    test(`${width} pixels wide: nothing scrolls sideways, also with a long email address`, async (t) => {
      const page = await open(t, { width, height: 700, mobile: true, cdn: calendarFiles ? calendarWorks : calendarRefused });
      const fits = async (when) => assert.ok(await page.run(() => document.documentElement.scrollWidth) <= width, `the page is wider than the screen ${when}`);
      await fits('at first');
      const ann = person({ email: 'alexandra.montgomery@northwindtraders.test' });
      await book(page, ann);
      await says(page, BOOKING, confirmation(ann, 'Web Design', '10:00 AM'));
      await fits('after a booking');
      const long = person({ email: `${index}${longEmail}` });
      await book(page, long);
      await says(page, BOOKING, confirmation(long, 'Web Design', '10:00 AM'));
      await fits('after a booking with a very long address');
      await page.goto(`${stack.baseUrl}/login.html?expired=1`);
      await fits('on the login page');
    });

    test(`${width} pixels wide: a free time is booked by tapping it in the day view`, withCalendar, async (t) => {
      const page = await open(t, { width, height: 700, mobile: true });
      await page.cdp('Emulation.setTouchEmulationEnabled', { enabled: true });
      const ann = person({ date: day(index + 1), service: 'SEO', time: '12:00' });
      const { x, y } = await slot(page, ann.date, ann.time);
      await page.cdp('Input.dispatchTouchEvent', { type: 'touchStart', touchPoints: [{ x, y }] });
      await page.cdp('Input.dispatchTouchEvent', { type: 'touchEnd', touchPoints: [] });
      await says(page, BOOKING, PICKED);
      assert.deepEqual([await value(page, '#booking-date'), await value(page, '#booking-time')], [ann.date, ann.time]);
      await book(page, { name: ann.name, email: ann.email, service: ann.service });
      await says(page, BOOKING, confirmation(ann, 'SEO & Analytics', '12:00 PM'));
      await shows(page, ann.date, ['12:00pm - 1:00pm Booked – SEO & Analytics']);
    });
  }

  const upright = (date) => ({
    view: 'timeGridDay',
    buttons: ['Previous day', 'Next day', 'today'],
    title: new Date(date).toLocaleDateString('en-US', { timeZone: 'UTC', year: 'numeric', month: 'short', day: 'numeric' }),
    days: [date],
  });
  const looksLike = (page, expected) => eventually(async () => assert.deepEqual(await calendarLook(page), expected));

  for (const [start, view] of [['week', 'timeGridWeek'], ['month', 'dayGridMonth'], ['day', 'timeGridDay']]) {
    test(`a phone that is turned upright in ${start} view shows one day, and the week again when it is turned back`, withCalendar, async (t) => {
      const date = turningDays[start];
      const booked = ['10:00am - 11:00am Booked – Development'];
      await someoneElseBooks({ date, service: 'Development' });
      const page = await open(t, { width: 844, height: 390, mobile: true });
      await showDay(page, date);
      const sideways = await calendarLook(page);
      assert.equal(sideways.view, 'timeGridWeek');
      assert.equal(sideways.days.length, 7);
      assert.deepEqual(sideways.buttons, ['Previous week', 'Next week', 'today', 'month', 'week', 'day']);
      if (start !== 'week') await page.click(`.fc-${view}-button`);
      await page.waitFor((name) => document.querySelector(`#calendar .fc-${name}-view`), view);
      const { days } = await calendarLook(page);

      await page.resize(390, 844);
      await page.waitFor(() => document.querySelector('#calendar .fc-timeGridDay-view') && !document.querySelector('.fc-timeGridWeek-button'));
      const [shown] = (await calendarLook(page)).days;
      assert.ok(days.includes(shown), `${shown} was on screen before: ${days}`);
      await looksLike(page, upright(shown));
      await showDay(page, date);
      await looksLike(page, upright(date));
      await shows(page, date, booked);
      assert.ok(await page.run(() => document.documentElement.scrollWidth) <= 390, 'nothing scrolls sideways');
      await pickSlot(page, date, '14:00');

      await page.resize(844, 390);
      await looksLike(page, sideways);
      await shows(page, date, booked);
      await clickSlot(page, date, '16:00');
      await picked(page, date, '16:00');
      const ann = person({ date, time: '16:00' });
      await book(page, { name: ann.name, email: ann.email, service: ann.service });
      await says(page, BOOKING, confirmation(ann, 'Web Design', '4:00 PM'));
      await shows(page, date, [...booked, '4:00pm - 5:00pm Booked – Web Design']);

      // The short title of the upright phone is gone from the other views as well.
      const title = (options) => new Date(date).toLocaleDateString('en-US', { timeZone: 'UTC', year: 'numeric', month: 'long', ...options });
      await page.click('.fc-timeGridDay-button');
      await showDay(page, date);
      await says(page, '#calendar .fc-toolbar-title', title({ day: 'numeric' }));
      await page.click('.fc-dayGridMonth-button');
      await says(page, '#calendar .fc-toolbar-title', title());
      assert.deepEqual((await calendarLook(page)).buttons.slice(0, 2), ['Previous month', 'Next month']);
    });
  }

  test('a phone that is opened upright shows the week of the same day when it is turned; up to 768 pixels it is one day', withCalendar, async (t) => {
    const date = turningDays.upright;
    await someoneElseBooks({ date });
    const page = await open(t, { width: 390, height: 844, mobile: true });
    await showDay(page, date);
    await looksLike(page, upright(date));
    for (const width of [844, 390, 769, 768]) {
      await page.resize(width, 600);
      if (width > 768) {
        await eventually(async () => {
          const { view, buttons, days } = await calendarLook(page);
          assert.deepEqual([view, buttons, days.length], ['timeGridWeek', ['Previous week', 'Next week', 'today', 'month', 'week', 'day'], 7]);
          assert.ok(days.includes(date), `${date} is in the week ${days}`);
        });
      } else {
        await page.waitFor(() => document.querySelector('#calendar .fc-timeGridDay-view'));
        await showDay(page, date);
        await looksLike(page, upright(date));
      }
      await shows(page, date, ['10:00am - 11:00am Booked – Web Design']);
    }
  });

  for (const width of [320, 1280]) {
    test(`${width} pixels wide: the menu brings each section into view below the header`, async (t) => {
      const page = await open(t, { width, height: 700, cdn: calendarRefused, media: { 'prefers-reduced-motion': 'reduce' } });
      for (const section of ['services', 'contact', 'booking']) {
        await page.run(() => window.scrollTo(0, 0));
        await page.click(`nav a[href="#${section}"]`);
        await eventually(async () => {
          const [header, heading] = await page.run((id) => [document.querySelector('header'), document.querySelector(`#${id} h3`)]
            .map((el) => { const box = el.getBoundingClientRect(); return { top: box.top, bottom: box.bottom }; }), section);
          assert.ok(heading.top >= header.bottom && heading.bottom < 700, `${section}: heading at ${heading.top}, header ends at ${header.bottom}`);
        });
      }
    });
  }

  // --- Keyboard, screen readers and vision ----------------------------------------------------------------------------------------
  test('a booking can be made with the keyboard alone, and focus stays on the button after an error', async (t) => {
    const ann = person({ service: 'Development', time: '10:30' });
    const page = await open(t, { cdn: calendarRefused });
    await tabTo(page, '#booking-name');
    await page.cdp('Input.insertText', { text: ann.name });
    await tabTo(page, '#booking-email');
    await page.cdp('Input.insertText', { text: ann.email });
    await tabTo(page, '#booking-service');
    await page.key('D');
    await tabTo(page, '#booking-date');
    await pressKeys(page, dateOrder(...ann.date.split('-')));
    await tabTo(page, '#booking-time');
    await pressKeys(page, '1030A');
    await tabTo(page, '#bookingForm button');
    assert.deepEqual(await Promise.all(['name', 'email', 'service', 'date', 'time'].map((field) => value(page, `#booking-${field}`))), [ann.name, ann.email, 'Development', ann.date, '10:30']);

    const other = await someoneElseBooks({ service: 'Development', date: ann.date, time: '10:30' });
    await page.key('Enter');
    await says(page, BOOKING, TAKEN);
    await eventually(async () => assert.equal(await focused(page), 'Book Now'));
    await stack.collection('appointments').deleteOne({ email: other.email }); // the other visitor cancels
    await page.key('Enter');
    await says(page, BOOKING, confirmation(ann, 'Development', '10:30 AM'));
    assert.equal(posts(page, '/api/appointments').length, 2);
    await eventually(async () => assert.equal(await focused(page), 'Book Now'));
  });

  test('focus stays on Send Message after an error, so Enter tries again', async (t) => {
    let broken = true;
    const answer = (request) => (request.method === 'POST' && broken ? { status: 502, body: { error: 'Your message could not be sent. Please try again later.' } } : undefined);
    const page = await open(t, { cdn: calendarRefused, answer });
    await page.type('#contact-name', 'Kim Keys');
    await page.type('#contact-email', 'kim@example.test');
    await page.type('#contact-message', 'Hello');
    await tabTo(page, '#contactForm button');
    await page.key('Enter');
    await says(page, CONTACT, '❌ Your message could not be sent. Please try again later.');
    await eventually(async () => assert.equal(await focused(page), 'Send Message'));
    broken = false;
    await page.key('Enter');
    await says(page, CONTACT, THANKS);
  });

  test('screen readers get a readable name for every field, link and button, also for the calendar arrows', withCalendar, async (t) => {
    const names = async (page) => (await page.cdp('Accessibility.getFullAXTree')).nodes
      .filter((node) => !node.ignored && ['button', 'link', 'textbox', 'combobox', 'switch', 'Date', 'InputTime'].includes(node.role?.value))
      .map((node) => node.name?.value ?? '');
    const page = await open(t);
    for (const view of ['week', 'dayGridMonth', 'timeGridDay']) {
      if (view !== 'week') await page.click(`.fc-${view}-button`);
      const unit = { week: 'week', dayGridMonth: 'month', timeGridDay: 'day' }[view];
      await eventually(async () => {
        const all = await names(page);
        for (const name of [`Previous ${unit}`, `Next ${unit}`, 'Dark mode', 'Full name', 'Email', 'Service', 'Preferred date', 'Preferred time', 'Your message']) {
          assert.ok(all.includes(name), `${name} is missing from: ${all.join(', ')}`);
        }
        assert.deepEqual(all.filter((name) => !/[A-Za-z]/.test(name)), [], 'nothing without a readable name');
      });
    }
    const phone = await open(t, { width: 375, mobile: true });
    await eventually(async () => {
      const all = await names(phone);
      assert.ok(all.includes('Previous day') && all.includes('Next day'), all.join(', '));
    });
  });

  test('keyboard focus on the calendar buttons is clearly visible in both themes', withCalendar, async (t) => {
    const page = await open(t);
    for (const theme of ['light', 'dark']) {
      if (theme === 'dark') await page.click('#darkModeToggle');
      await page.run(() => document.querySelector('#bookingForm button').focus());
      const seen = [];
      await page.key('Tab');
      while (await page.run(() => Boolean(document.activeElement.closest('.fc-toolbar')))) {
        seen.push(await focused(page));
        const [style, thickness] = await page.run(() => { const { outlineStyle, outlineWidth } = getComputedStyle(document.activeElement); return [outlineStyle, parseFloat(outlineWidth)]; });
        assert.ok(style === 'solid' && thickness >= 2, `${theme}, ${seen.at(-1)}: outline is ${style} ${thickness}px`);
        const ratio = await contrast(page, ':focus', 'outlineColor');
        assert.ok(ratio >= 3, `${theme}, ${seen.at(-1)}: contrast ${ratio.toFixed(2)}`);
        await page.key('Tab');
      }
      assert.deepEqual(seen, ['Previous week', 'Next week', 'month', 'week', 'day']);
    }
  });

  test('month view: the days of the neighbouring months can be read in both themes', withCalendar, async (t) => {
    const page = await open(t);
    await page.click('.fc-dayGridMonth-button');
    for (const theme of ['light', 'dark']) {
      if (theme === 'dark') await page.click('#darkModeToggle');
      const ratio = await contrast(page, '#calendar .fc-day-other:not(.fc-day-today) .fc-daygrid-day-number');
      assert.ok(ratio >= 4.5, `${theme}: contrast ${ratio.toFixed(2)}`);
    }
  });

  test('with reduced motion, clicking the calendar jumps to the form without gliding', withCalendar, async (t) => {
    const page = await open(t, { media: { 'prefers-reduced-motion': 'reduce' } });
    const { x, y } = await slot(page, newDay(), '10:00');
    await page.run(() => { window.positions = []; window.addEventListener('scroll', () => window.positions.push(window.scrollY)); });
    await page.clickAt(x, y);
    await page.waitFor(() => {
      const gap = document.getElementById('booking').getBoundingClientRect().top - document.querySelector('header').offsetHeight;
      return gap >= 0 && gap < 20 && window.positions.length; // the scroll event follows a moment later
    });
    assert.equal(await page.run(() => new Set(window.positions).size), 1);
  });

  test('the dark-mode switch can be seen in Windows high-contrast mode', async (t) => {
    const page = await open(t, { cdn: calendarRefused, media: { 'forced-colors': 'active' } });
    const look = () => page.run(() => {
      const track = getComputedStyle(document.querySelector('.slider'));
      const knob = getComputedStyle(document.querySelector('.slider'), ':before');
      return {
        header: getComputedStyle(document.querySelector('header')).backgroundColor,
        border: `${track.borderTopStyle} ${track.borderTopWidth}`,
        borderColour: track.borderTopColor,
        knob: knob.backgroundColor,
        position: knob.transform,
      };
    });
    const off = await look();
    assert.equal(off.border, 'solid 2px');
    assert.notEqual(off.borderColour, off.header);
    assert.notEqual(off.knob, off.header);
    await page.click('#darkModeToggle');
    await eventually(async () => assert.notEqual((await look()).position, off.position, 'on and off look different'));
  });

  // --- No errors anywhere ------------------------------------------------------------------------------------------------------------
  // Here the calendar's files really come from cdn.jsdelivr.net, as they do for a visitor.
  test('no page has uncaught errors or Content-Security-Policy violations', withCalendar, async (t) => {
    const page = await open(t, { cdn: () => undefined });
    await page.waitFor(() => document.querySelector('#calendar .fc-timegrid-slot-lane'));
    await page.click('.fc-dayGridMonth-button');
    for (const address of ['/no-such-page', '/login.html?expired=1', '/login.html']) await page.goto(stack.baseUrl + address);
    await page.type('#password', TEST_ADMIN_PASSWORD);
    await page.key('Enter');
    await page.waitFor(() => location.pathname === '/admin.html' && document.querySelector('.fc-toolbar'));
    assert.deepEqual(page.errors, []);
    assert.deepEqual(page.dialogs, []);
  });
});
