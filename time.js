// Date and time helpers.
//
// An appointment is stored as a date ("YYYY-MM-DD") and a time ("HH:MM"): the wall-clock
// time at the business. Questions like "is this in the past?" or "is this 24 hours away?"
// therefore have to be answered in the business's timezone, not the server's.

const DATE_RE = /^(\d{4})-(\d{2})-(\d{2})$/;
const TIME_RE = /^([01]?\d|2[0-3]):([0-5]\d)(?::[0-5]\d(?:\.\d{1,3})?)?$/;

export function isValidDate(value) {
  if (typeof value !== 'string') return false;
  const m = DATE_RE.exec(value);
  if (!m) return false;
  const [y, mo, d] = [Number(m[1]), Number(m[2]), Number(m[3])];
  if (y < 2000 || y > 2100) return false;
  const check = new Date(Date.UTC(y, mo - 1, d));
  return check.getUTCFullYear() === y && check.getUTCMonth() === mo - 1 && check.getUTCDate() === d;
}

// "9:05" / "09:05" / "09:05:00" -> "09:05". Returns null when it is not a time.
export function normalizeTime(value) {
  if (typeof value !== 'string') return null;
  const m = TIME_RE.exec(value.trim());
  if (!m) return null;
  return `${m[1].padStart(2, '0')}:${m[2]}`;
}

export function addDays(dateStr, days) {
  const [y, mo, d] = dateStr.split('-').map(Number);
  return new Date(Date.UTC(y, mo - 1, d + days)).toISOString().slice(0, 10);
}

// Minutes since an arbitrary fixed day, on the wall clock. Only differences are meaningful.
// Used to tell whether two appointments overlap. Returns null for unusable values.
export function wallMinutes(dateStr, timeStr) {
  const time = normalizeTime(timeStr);
  if (!isValidDate(dateStr) || !time) return null;
  const [y, mo, d] = dateStr.split('-').map(Number);
  const [h, mi] = time.split(':').map(Number);
  return Math.round(Date.UTC(y, mo - 1, d) / 60000) + h * 60 + mi;
}

const formatters = new Map();
function partsFormatter(timeZone) {
  let f = formatters.get(timeZone);
  if (!f) {
    f = new Intl.DateTimeFormat('en-US', {
      timeZone,
      hourCycle: 'h23',
      year: 'numeric',
      month: '2-digit',
      day: '2-digit',
      hour: '2-digit',
      minute: '2-digit',
      second: '2-digit',
    });
    formatters.set(timeZone, f);
  }
  return f;
}

function zoneParts(instant, timeZone) {
  const out = {};
  for (const p of partsFormatter(timeZone).formatToParts(instant)) {
    if (p.type !== 'literal') out[p.type] = Number(p.value);
  }
  return out;
}

function offsetMs(instantMs, timeZone) {
  const p = zoneParts(new Date(instantMs), timeZone);
  const asUtc = Date.UTC(p.year, p.month - 1, p.day, p.hour, p.minute, p.second);
  return asUtc - Math.floor(instantMs / 1000) * 1000;
}

// The instant at which the wall clock in `timeZone` shows the given date and time.
// Returns null when the date or time is not usable.
export function zonedToUtc(dateStr, timeStr, timeZone) {
  const time = normalizeTime(timeStr);
  if (!isValidDate(dateStr) || !time) return null;
  const [y, mo, d] = dateStr.split('-').map(Number);
  const [h, mi] = time.split(':').map(Number);
  const wall = Date.UTC(y, mo - 1, d, h, mi);
  let utc = wall - offsetMs(wall, timeZone);
  utc = wall - offsetMs(utc, timeZone); // second pass settles daylight-saving edges
  return new Date(utc);
}

// False for a time the clock skips over when daylight saving starts, such as 2:30 AM
// on that night: no clock at the business ever shows it.
export function existsInZone(dateStr, timeStr, timeZone) {
  const instant = zonedToUtc(dateStr, timeStr, timeZone);
  if (!instant) return false;
  const p = zoneParts(instant, timeZone);
  const [h, mi] = normalizeTime(timeStr).split(':').map(Number);
  return p.hour === h && p.minute === mi && todayIn(timeZone, instant) === dateStr;
}

// Today's date ("YYYY-MM-DD") on the wall clock in `timeZone`.
export function todayIn(timeZone, now = new Date()) {
  const p = zoneParts(now, timeZone);
  return `${p.year}-${String(p.month).padStart(2, '0')}-${String(p.day).padStart(2, '0')}`;
}

// A name people recognise for a timezone, e.g. "Eastern Time".
export function timezoneLabel(timeZone, at = new Date()) {
  try {
    const parts = new Intl.DateTimeFormat('en-US', { timeZone, timeZoneName: 'longGeneric' }).formatToParts(at);
    return parts.find((p) => p.type === 'timeZoneName')?.value || timeZone;
  } catch {
    return timeZone;
  }
}

// "2026-12-26", "14:30" -> "Saturday, December 26, 2026 at 2:30 PM (Eastern Time)"
// The timezone is named when one is given, so nobody has to guess whose clock is meant.
export function formatForPeople(dateStr, timeStr, timeZone) {
  const time = normalizeTime(timeStr);
  if (!isValidDate(dateStr) || !time) return `${dateStr} at ${timeStr}`;
  const [y, mo, d] = dateStr.split('-').map(Number);
  const [h, mi] = time.split(':').map(Number);
  const asUtc = new Date(Date.UTC(y, mo - 1, d, h, mi));
  const day = new Intl.DateTimeFormat('en-US', { timeZone: 'UTC', weekday: 'long', year: 'numeric', month: 'long', day: 'numeric' }).format(asUtc);
  const clock = new Intl.DateTimeFormat('en-US', { timeZone: 'UTC', hour: 'numeric', minute: '2-digit', hour12: true }).format(asUtc);
  const zone = timeZone ? ` (${timezoneLabel(timeZone, zonedToUtc(dateStr, time, timeZone))})` : '';
  return `${day} at ${clock}${zone}`;
}
