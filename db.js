import crypto from 'node:crypto';
import mongoose from 'mongoose';
import { APPOINTMENT_MINUTES, SERVICE_VALUES, config } from './config.js';
import { addDays, existsInZone, isValidDate, normalizeTime, wallMinutes, zonedToUtc } from './time.js';

const appointmentSchema = new mongoose.Schema({
  name: { type: String, required: true },
  email: { type: String, required: true },
  service: { type: String, required: true },
  date: { type: String, required: true }, // "YYYY-MM-DD", business wall-clock date
  time: { type: String, required: true }, // "HH:MM", business wall-clock time
  // Reminder bookkeeping (see reminders.js)
  reminderSentAt: { type: Date, default: null },
  reminderClaimedAt: { type: Date, default: null },
  reminderRetryAt: { type: Date, default: null },
  reminderAttempts: { type: Number, default: 0 },
  reminderError: { type: String, default: null },
}, { timestamps: true });
appointmentSchema.index({ service: 1, date: 1 });
appointmentSchema.index({ date: 1, reminderSentAt: 1 });

const logSchema = new mongoose.Schema({
  appointmentId: mongoose.Types.ObjectId,
  action: String, // "create" | "edit" | "delete"
  details: String, // what the appointment looked like at the time
  timestamp: String,
});

const sessionSchema = new mongoose.Schema({
  tokenHash: { type: String, required: true, unique: true },
  passwordFingerprint: { type: String, required: true },
  expiresAt: { type: Date, required: true, index: { expireAfterSeconds: 0 } },
});

const lockSchema = new mongoose.Schema({
  _id: String,
  owner: String,
  expiresAt: Date,
});

export const Appointment = mongoose.model('Appointment', appointmentSchema);
export const Log = mongoose.model('Log', logSchema);
const Session = mongoose.model('Session', sessionSchema);
const Lock = mongoose.model('Lock', lockSchema);

const { MongoNetworkError, MongoNetworkTimeoutError } = mongoose.mongo;

export class ConflictError extends Error {}
export class NotFoundError extends Error {}
export class BusyError extends Error {}
export class SkippedTimeError extends Error {}

// Notice within a few seconds that the database stopped answering, so that people get an
// error message instead of a page that hangs (the defaults need about a minute).
const CONNECTION = {
  serverSelectionTimeoutMS: 3000,
  // A database that stops answering is noticed after connectTimeoutMS, plus heartbeatFrequencyMS
  // at most. One command may take a little longer than that: this limit is for a single stuck
  // connection, which must not block all bookings.
  // Neither timeout may be less than LOCK_TTL_MS - LOCK_MARGIN_MS, see there.
  connectTimeoutMS: 4000,
  heartbeatFrequencyMS: 2000,
  socketTimeoutMS: 6500,
};

export async function connectDB(uri) {
  // The very first connection can take longer than serverSelectionTimeoutMS, so it gets three tries.
  for (let tries = 1; ; tries += 1) {
    try {
      await mongoose.connect(uri, CONNECTION);
      break;
    } catch (err) {
      if (tries === 3 || !(err instanceof mongoose.Error.MongooseServerSelectionError)) throw err;
    }
  }
  await Promise.all([Appointment.init(), Log.init(), Session.init(), Lock.init()]);
}

export async function disconnectDB() {
  await mongoose.disconnect();
}

export function isDBConnected() {
  return mongoose.connection.readyState === 1;
}

// ---------------------------------------------------------------------------
// Booking lock
//
// "Is the slot free?" followed by "save the appointment" is two steps, so two people
// booking the same slot at the same instant could both pass the check. Every change to
// the schedule therefore runs one at a time: queued inside this process, and guarded by
// a lock document in the database in case more than one copy of the server is running.
//
// The lock's expiry is always set and judged by the database's clock ($$NOW), so it does
// not matter if the clocks of two servers differ.
// ---------------------------------------------------------------------------
const LOCK_ID = 'schedule';
// A lock left behind by a crashed server frees itself after this long. While its holder can
// reach the database it is renewed, so slow work alone does not lose it.
const LOCK_TTL_MS = 6000;
const LOCK_RENEW_MS = 2000;
// How long one request waits for its turn, counted from when it arrived.
const LOCK_WAIT_MS = 10000;
// Nothing is saved any more when the lock has less than this left. The driver gives up on a
// silent connection only after connectTimeoutMS or socketTimeoutMS, so by then the database
// refuses a save that is still on its way, and the lock can safely be released.
const LOCK_MARGIN_MS = 2000;
const BUSY = 'The booking system is busy. Please try again in a moment.';
const sleep = (ms) => new Promise((resolve) => setTimeout(resolve, ms));

let queue = Promise.resolve();

function withScheduleLock(fn) {
  const deadline = Date.now() + LOCK_WAIT_MS;
  const run = queue.then(() => withDatabaseLock(fn, deadline));
  queue = run.catch(() => {});
  return run;
}

async function withDatabaseLock(fn, deadline) {
  const lock = { owner: crypto.randomUUID(), expiresAt: new Date(0) };
  for (;;) {
    if (Date.now() > deadline || !isDBConnected()) throw new BusyError(BUSY);
    try {
      await extendLock(lock, { take: true });
      break;
    } catch (err) {
      if (err?.code !== 11000) throw err;
      // Held by someone else. Clear it if its holder died without releasing it.
      await Lock.deleteOne({ _id: LOCK_ID, $expr: { $lt: ['$expiresAt', '$$NOW'] } });
      await sleep(20 + Math.random() * 40);
    }
  }
  const renewal = setInterval(() => extendLock(lock).catch(() => {}), LOCK_RENEW_MS);
  let release = true;
  try {
    return await fn(lock);
  } catch (err) {
    // A connection that is cut off, instead of falling silent, is reported at once, and what was
    // sent on it may still arrive. So the lock is not released, but left to run out.
    if (err instanceof MongoNetworkError && !(err instanceof MongoNetworkTimeoutError)) release = false;
    throw err;
  } finally {
    clearInterval(renewal);
    const released = release && Lock.deleteOne({ _id: LOCK_ID, owner: lock.owner }).catch(() => {});
    // Nobody waits for this while the database is gone.
    if (isDBConnected()) await released;
  }
}

// Takes the lock, or renews it, and remembers until when it is ours. Taking a lock that
// someone else holds fails with a duplicate-key error (11000).
async function extendLock(lock, { take = false } = {}) {
  const held = await Lock.findOneAndUpdate(
    { _id: LOCK_ID, owner: lock.owner },
    [{ $set: { expiresAt: { $add: ['$$NOW', LOCK_TTL_MS] } } }],
    { upsert: take, returnDocument: 'after', updatePipeline: true },
  ).lean();
  if (held && held.expiresAt > lock.expiresAt) lock.expiresAt = held.expiresAt;
}

// A server whose connection stalls can lose the lock without noticing, and what it was
// saving may reach the database long after someone else took the same time. So the
// database itself checks this condition at the moment it writes.
function whileHeld(lock) {
  return { $lt: ['$$NOW', new Date(lock.expiresAt.getTime() - LOCK_MARGIN_MS)] };
}

// ---------------------------------------------------------------------------
// Appointments
// ---------------------------------------------------------------------------
function toPlain(doc) {
  return {
    id: String(doc._id),
    name: doc.name,
    email: doc.email,
    service: doc.service,
    date: doc.date,
    time: normalizeTime(doc.time) ?? doc.time,
    createdAt: doc.createdAt,
    updatedAt: doc.updatedAt,
    reminderSentAt: doc.reminderSentAt ?? null,
    reminderError: doc.reminderError ?? null,
  };
}

function describe(a) {
  return `${a.name} – ${a.service} on ${a.date} at ${a.time}`;
}

// The appointment (if any) for the same service that overlaps the given start time.
// Appointments last APPOINTMENT_MINUTES, so two clash when they start less than that apart,
// either on the clock or in real time (they differ on the nights the clocks change).
async function findClash({ service, date, time }, excludeId = null) {
  const start = wallMinutes(date, time);
  if (start === null) return null;
  const realStart = zonedToUtc(date, time, config.timezone).getTime();
  const nearby = await Appointment.find({
    service,
    date: { $in: [addDays(date, -1), date, addDays(date, 1)] },
  }).lean();
  return nearby.find((other) => {
    if (excludeId && String(other._id) === String(excludeId)) return false;
    const otherStart = wallMinutes(other.date, other.time);
    if (otherStart === null) return false;
    const otherRealStart = zonedToUtc(other.date, other.time, config.timezone).getTime();
    return Math.abs(otherStart - start) < APPOINTMENT_MINUTES
      || Math.abs(otherRealStart - realStart) < APPOINTMENT_MINUTES * 60000;
  }) ?? null;
}

const NOT_A_DOCUMENT = 40228; // MongoDB's error code for the case below

// Stores a new appointment, unless the lock has run out by the time the database gets to it.
async function insertWhileHeld(details, lock) {
  const now = new Date();
  const appointment = new Appointment({ ...details, createdAt: now, updatedAt: now });
  await appointment.validate();
  const record = { ...appointment.toObject(), __v: 0 };
  try {
    await Appointment.collection.updateOne(
      { _id: record._id },
      // Too late: null is not a document, so the database refuses to store it.
      [{ $replaceWith: { $cond: [whileHeld(lock), { $literal: record }, null] } }],
      { upsert: true },
    );
  } catch (err) {
    if (err?.code === NOT_A_DOCUMENT) throw new BusyError(BUSY);
    throw err;
  }
  return record;
}

export async function createAppointment({ name, email, service, date, time }) {
  const refuseIfTaken = async () => {
    if (await findClash({ service, date, time })) {
      throw new ConflictError('That time is already booked for this service. Please choose another time.');
    }
  };
  // A time that is already taken is refused straight away, without joining the queue.
  // The check that counts is the second one, made while holding the lock.
  await refuseIfTaken();
  return withScheduleLock(async (lock) => {
    await refuseIfTaken();
    const saved = await insertWhileHeld({ name, email, service, date, time }, lock);
    await logAction('create', saved);
    return toPlain(saved);
  });
}

export async function updateAppointment(id, changes) {
  return withScheduleLock(async (lock) => {
    const existing = await Appointment.findById(id);
    if (!existing) throw new NotFoundError('Appointment not found.');

    const next = {
      service: changes.service ?? existing.service,
      date: changes.date ?? existing.date,
      time: changes.time ?? existing.time,
    };
    const moved = next.service !== existing.service || next.date !== existing.date
      || normalizeTime(next.time) !== normalizeTime(existing.time);
    const newAddress = changes.email !== undefined && changes.email !== existing.email;
    if (moved && wallMinutes(next.date, next.time) !== null && !existsInZone(next.date, next.time, config.timezone)) {
      throw new SkippedTimeError('The clocks change that night and skip this time. Please choose another time.');
    }
    if (moved && await findClash(next, existing._id)) {
      throw new ConflictError('That time is already booked for this service.');
    }

    // Old records can lack details that are required today, so check the result as a whole.
    existing.set(changes);
    await existing.validate();

    const update = { ...changes };
    if (moved || newAddress) {
      // A rescheduled appointment (or a corrected address) gets a fresh reminder.
      Object.assign(update, {
        reminderSentAt: null,
        reminderClaimedAt: null,
        reminderRetryAt: null,
        reminderAttempts: 0,
        reminderError: null,
      });
    }
    const saved = await Appointment.findOneAndUpdate(
      { _id: existing._id, $expr: whileHeld(lock) },
      { $set: update },
      { returnDocument: 'after' },
    );
    if (!saved) throw new BusyError(BUSY);
    await logAction('edit', saved);
    return toPlain(saved);
  });
}

export async function deleteAppointment(id) {
  return withScheduleLock(async () => {
    const removed = await Appointment.findByIdAndDelete(id);
    if (!removed) throw new NotFoundError('Appointment not found.');
    await logAction('delete', removed);
    return toPlain(removed);
  });
}

function byStart(a, b) {
  return `${a.date}T${a.time}`.localeCompare(`${b.date}T${b.time}`);
}

export async function getAppointments() {
  const docs = await Appointment.find().lean();
  return docs.map(toPlain).sort(byStart);
}

// What the public calendar may see: when something is booked, never who booked it.
// Only the requested range of days is read, and only the three fields that are shown.
export async function getPublicSlots({ from, to }) {
  const docs = await Appointment.find(
    { date: { $gte: from, $lte: to } },
    { service: 1, date: 1, time: 1, _id: 0 },
  ).lean();
  return docs
    .filter((d) => isValidDate(d.date) && normalizeTime(d.time))
    .map((d) => ({
      // Anything that is not one of the offered services is shown simply as "booked".
      service: SERVICE_VALUES.includes(d.service) ? d.service : 'Other',
      date: d.date,
      time: normalizeTime(d.time),
    }))
    .sort(byStart);
}

// ---------------------------------------------------------------------------
// Booking history
// ---------------------------------------------------------------------------
// The change itself has already been saved when this runs, so a problem writing the
// history must not make it look as if the change failed.
async function logAction(action, appointment) {
  const entry = {
    appointmentId: appointment._id,
    action,
    details: describe(appointment),
    timestamp: new Date().toISOString(),
  };
  try {
    await Log.create(entry);
  } catch (err) {
    console.error(`Booking history: could not record "${action}" for appointment ${appointment._id}:`, err.message);
  }
}

export async function getLogs() {
  const logs = await Log.find().sort({ timestamp: -1, _id: -1 }).lean();
  return logs.map((l) => ({
    id: String(l._id),
    appointmentId: l.appointmentId ? String(l.appointmentId) : '',
    action: l.action,
    details: l.details ?? '',
    timestamp: l.timestamp,
  }));
}

// ---------------------------------------------------------------------------
// Admin sessions (only a hash of the token is stored)
// ---------------------------------------------------------------------------
const hashToken = (token) => crypto.createHash('sha256').update(token).digest('hex');

export async function createSession(hours, passwordFingerprint) {
  const token = crypto.randomBytes(32).toString('hex');
  await Session.create({
    tokenHash: hashToken(token),
    passwordFingerprint,
    expiresAt: new Date(Date.now() + hours * 3600000),
  });
  return token;
}

export async function isSessionValid(token, passwordFingerprint) {
  if (typeof token !== 'string' || !/^[0-9a-f]{64}$/.test(token)) return false;
  const session = await Session.findOne({
    tokenHash: hashToken(token),
    passwordFingerprint,
    expiresAt: { $gt: new Date() },
  }).lean();
  return Boolean(session);
}

export async function deleteSession(token) {
  if (typeof token !== 'string' || !token) return;
  await Session.deleteOne({ tokenHash: hashToken(token) });
}
