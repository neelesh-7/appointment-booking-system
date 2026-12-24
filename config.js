// Central configuration. This is the only file that reads process.env.
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import dotenv from 'dotenv';

// Load .env from the project folder, wherever the server is started from.
// Automated tests supply every setting themselves and never read a developer's .env.
if (process.env.NODE_ENV !== 'test') {
  dotenv.config({ path: path.join(path.dirname(fileURLToPath(import.meta.url)), '.env'), quiet: true });
}

function resolveTimezone(name) {
  const fallback = Intl.DateTimeFormat().resolvedOptions().timeZone || 'UTC';
  if (!name) return fallback;
  try {
    new Intl.DateTimeFormat('en-US', { timeZone: name });
    return name;
  } catch {
    console.warn(`⚠️  Unknown TIMEZONE "${name}", falling back to ${fallback}`);
    return fallback;
  }
}

function positiveInt(value, fallback) {
  const n = Number.parseInt(value, 10);
  return Number.isInteger(n) && n > 0 ? n : fallback;
}

function trustProxy(value) {
  if (!value || value === 'false' || value === '0') return false;
  if (value === 'true') return 1;
  const n = Number(value);
  return Number.isInteger(n) && n > 0 ? n : value;
}

// The services a visitor can book. The value is what gets stored; the label is what people see.
// The pages have their own copies: public/index.html, views/admin.html and public/shared.js.
export const SERVICES = Object.freeze([
  { value: 'Web Design', label: 'Web Design' },
  { value: 'Development', label: 'Development' },
  { value: 'SEO', label: 'SEO & Analytics' },
]);
export const SERVICE_VALUES = Object.freeze(SERVICES.map((s) => s.value));

export function serviceLabel(value) {
  return SERVICES.find((s) => s.value === value)?.label ?? value;
}

// Every appointment lasts this long. The calendars draw this length and
// double-booking prevention treats anything closer than this as a clash.
export const APPOINTMENT_MINUTES = 60;

// How far ahead a visitor may book.
export const MAX_DAYS_AHEAD = 365;

const env = process.env;

export const config = {
  port: positiveInt(env.PORT, 3000),
  // Network address to listen on. Empty means every address of this computer.
  host: env.HOST || '',
  mongoUri: env.MONGO_URI || '',
  adminPassword: env.ADMIN_PASSWORD || '',
  // Appointment dates and times are wall-clock times in this timezone.
  timezone: resolveTimezone(env.TIMEZONE),
  timezoneIsDefault: !env.TIMEZONE,
  trustProxy: trustProxy(env.TRUST_PROXY),
  email: {
    host: env.EMAIL_HOST || '',
    port: positiveInt(env.EMAIL_PORT, 587),
    secure: env.EMAIL_SECURE === 'true',
    user: env.EMAIL_USER || '',
    pass: env.EMAIL_PASS || '',
    // Where contact-form messages are delivered. Defaults to the sending mailbox.
    contactTo: env.CONTACT_EMAIL || env.EMAIL_USER || '',
  },
  sessionHours: positiveInt(env.SESSION_HOURS, 8),
  limits: {
    loginAttempts: positiveInt(env.LOGIN_MAX_ATTEMPTS, 5),
    loginWindowMinutes: positiveInt(env.LOGIN_WINDOW_MINUTES, 15),
    bookingsPerHour: positiveInt(env.BOOKINGS_PER_HOUR, 20),
    contactPerHour: positiveInt(env.CONTACT_PER_HOUR, 5),
  },
};
