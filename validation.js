// Input validation for everything that arrives from a browser.
// Each validator returns { ok: true, value } or { ok: false, error, fields }.
import { domainToASCII } from 'node:url';
import { SERVICE_VALUES, MAX_DAYS_AHEAD } from './config.js';
import { addDays, existsInZone, isValidDate, normalizeTime, todayIn, zonedToUtc } from './time.js';

const EMAIL_RE = /^[^\s@<>(),;:"[\]\\]{1,64}@[A-Za-z0-9](?:[A-Za-z0-9-]{0,61}[A-Za-z0-9])?(?:\.[A-Za-z0-9](?:[A-Za-z0-9-]{0,61}[A-Za-z0-9])?)+$/;
// Characters that have no place in a name: control characters, and invisible ones that
// reorder or hide text. (Zero-width joiners stay allowed: some scripts need them.)
const UNSAFE_CHARS = /[\p{Cc}\p{Bidi_Control}\u200B\u2060\uFEFF]/u;
// An email address may not contain any invisible or control character at all.
const INVISIBLE_CHARS = /[\p{C}\p{Z}\p{Default_Ignorable_Code_Point}\u2800]/u;
// Tabs and line breaks are fine in a message; other control characters are not.
const CONTROL_CHARS_EXCEPT_NEWLINES = /[^\P{Cc}\t\n\r]/u;
// Some letters and symbols are drawn as nothing at all, such as U+3164 and the blank Braille pattern.
const VISIBLE_CHAR = /[^\p{C}\p{Z}\p{M}\p{Default_Ignorable_Code_Point}\u2800]/u;

export const NAME_MAX = 100;
export const EMAIL_MAX = 254;
export const MESSAGE_MAX = 2000;

function asObject(body) {
  return body && typeof body === 'object' && !Array.isArray(body) ? body : {};
}

function checkName(value, errors) {
  if (typeof value !== 'string' || !VISIBLE_CHAR.test(value)) {
    errors.name = 'Please enter your name.';
    return undefined;
  }
  const name = value.trim().replace(/\s+/g, ' ');
  if (name.length > NAME_MAX) errors.name = `Name must be ${NAME_MAX} characters or fewer.`;
  else if (UNSAFE_CHARS.test(name)) errors.name = 'Name contains characters that are not allowed.';
  return name;
}

// "info@müller.de" -> "info@xn--mller-kva.de", the form mail servers use for such a domain.
function withPlainDomain(email) {
  const at = email.lastIndexOf('@') + 1;
  const domain = email.slice(at);
  if (!at || INVISIBLE_CHARS.test(domain) || /^[\x00-\x7F]*$/.test(domain)) return email;
  // domainToASCII reads a domain as part of a web address: it would cut off "/path" and decode
  // "%2e". A domain with such characters is left as it is, and then refused.
  if (/(?![A-Za-z0-9.-])[\x00-\x7F]/.test(domain)) return email;
  return email.slice(0, at) + domainToASCII(domain);
}

function checkEmail(value, errors) {
  if (typeof value !== 'string' || !value.trim()) {
    errors.email = 'Please enter your email address.';
    return undefined;
  }
  const email = withPlainDomain(value.trim());
  if (email.length > EMAIL_MAX || INVISIBLE_CHARS.test(email) || !EMAIL_RE.test(email)) errors.email = 'Please enter a valid email address.';
  return email;
}

function checkService(value, errors) {
  if (typeof value !== 'string' || !SERVICE_VALUES.includes(value)) {
    errors.service = 'Please choose one of the listed services.';
    return undefined;
  }
  return value;
}

function checkDate(value, errors) {
  if (!isValidDate(value)) {
    errors.date = 'Please choose a valid date.';
    return undefined;
  }
  return value;
}

function checkTime(value, errors) {
  const time = normalizeTime(value);
  if (!time) {
    errors.time = 'Please choose a valid time.';
    return undefined;
  }
  return time;
}

function result(errors, value) {
  const messages = Object.values(errors);
  if (messages.length) return { ok: false, error: messages.join(' '), fields: errors };
  return { ok: true, value };
}

// A new booking from the public form. It must be in the future (in the business
// timezone) and no more than MAX_DAYS_AHEAD days away.
export function validateBooking(body, { now = new Date(), timezone }) {
  const input = asObject(body);
  const errors = {};
  const value = {
    name: checkName(input.name, errors),
    email: checkEmail(input.email, errors),
    service: checkService(input.service, errors),
    date: checkDate(input.date, errors),
    time: checkTime(input.time, errors),
  };
  if (value.date && value.time) {
    const start = zonedToUtc(value.date, value.time, timezone);
    if (start.getTime() <= now.getTime()) {
      errors.date = 'That date and time has already passed. Please choose a time in the future.';
    } else if (value.date > addDays(todayIn(timezone, now), MAX_DAYS_AHEAD)) {
      errors.date = 'Appointments can be booked up to one year ahead.';
    } else if (!existsInZone(value.date, value.time, timezone)) {
      errors.time = 'The clocks change that night and skip this time. Please choose another time.';
    }
  }
  return result(errors, value);
}

// An admin edit. Only the fields that are present are checked and changed
// (drag-and-drop sends just the date and time).
export function validateAppointmentUpdate(body) {
  const input = asObject(body);
  const errors = {};
  const value = {};
  if (input.name !== undefined) value.name = checkName(input.name, errors);
  if (input.email !== undefined) value.email = checkEmail(input.email, errors);
  if (input.service !== undefined) value.service = checkService(input.service, errors);
  if (input.date !== undefined) value.date = checkDate(input.date, errors);
  if (input.time !== undefined) value.time = checkTime(input.time, errors);
  if (!Object.keys(errors).length && !Object.keys(value).length) {
    return { ok: false, error: 'Nothing to update.', fields: {} };
  }
  return result(errors, value);
}

export function validateContact(body) {
  const input = asObject(body);
  const errors = {};
  const value = {
    name: checkName(input.name, errors),
    email: checkEmail(input.email, errors),
    message: undefined,
  };
  if (typeof input.message !== 'string' || !VISIBLE_CHAR.test(input.message)) {
    errors.message = 'Please enter a message.';
  } else {
    const message = input.message.trim();
    if (message.length > MESSAGE_MAX) errors.message = `Message must be ${MESSAGE_MAX} characters or fewer.`;
    else if (CONTROL_CHARS_EXCEPT_NEWLINES.test(message)) errors.message = 'Message contains characters that are not allowed.';
    value.message = message;
  }
  return result(errors, value);
}

export function isValidId(id) {
  return typeof id === 'string' && /^[0-9a-f]{24}$/i.test(id);
}
