// Reminder emails, sent about 24 hours before each appointment.
import { config } from './config.js';
import { Appointment, isDBConnected } from './db.js';
import { isEmailConfigured, sendReminderEmail } from './email.js';
import { addDays, todayIn, zonedToUtc } from './time.js';

const MINUTE_MS = 60 * 1000;
const DAY_MS = 24 * 60 * MINUTE_MS;
// How long one check may hold an appointment while it sends the email.
const CLAIM_MS = 10 * MINUTE_MS;
// One check stops after this long and leaves the rest to the next one, so that the time it
// works with is never far behind the clock.
const MAX_RUN_MS = CLAIM_MS / 2;
// Wait this long after the 1st, 2nd and later failed attempts before trying again.
const RETRY_GAPS_MS = [5 * MINUTE_MS, 15 * MINUTE_MS, 60 * MINUTE_MS];

// Reminders that were delivered but could not be recorded because the database was
// unreachable at that moment. They are recorded by the next check instead of sent again.
const unrecorded = new Set();

const sleep = (ms) => new Promise((resolve) => setTimeout(resolve, ms));
const keyOf = (a) => [a._id, a.service, a.date, a.time, a.email].join('|');

// True when the mail server refused this customer's address, so trying again cannot help.
// Everything else (server down, busy, login problem, "try again later") is temporary.
function isRefusedAddress(err) {
  const code = Number(err?.responseCode) || 0;
  if (!code) return err?.code === 'EENVELOPE';
  if (err.command) return err.command === 'RCPT TO' && code >= 500;
  return code >= 550 && code <= 559;
}

// Records a delivered reminder. What the email said is part of the condition: if the
// appointment was changed while the email was on its way, the reminder that went out was
// for the old details, and the new ones still need their own.
async function recordSent(appointment, now) {
  const { _id, service, date, time, email } = appointment;
  const key = keyOf(appointment);
  unrecorded.add(key);
  for (let attempt = 1; ; attempt += 1) {
    try {
      await Appointment.updateOne(
        { _id, service, date, time, email, reminderSentAt: null },
        { $set: { reminderSentAt: now, reminderClaimedAt: null, reminderRetryAt: null, reminderError: null } },
      );
      unrecorded.delete(key);
      return;
    } catch (err) {
      if (attempt === 3) {
        console.error(`Reminder for appointment ${_id} was sent but could not be recorded yet:`, err.message);
        return;
      }
      await sleep(200 * attempt);
    }
  }
}

async function recordFailure(appointment, err, now, start) {
  const { _id, service, date, time, email, reminderAttempts } = appointment;
  const gap = RETRY_GAPS_MS[Math.min(reminderAttempts, RETRY_GAPS_MS.length) - 1];
  const retryAt = isRefusedAddress(err) ? start : new Date(now.getTime() + gap);
  try {
    await Appointment.updateOne(
      { _id, service, date, time, email, reminderClaimedAt: now },
      { $set: { reminderClaimedAt: null, reminderRetryAt: retryAt, reminderError: String(err?.message ?? err).slice(0, 300) } },
    );
  } catch (dbErr) {
    // The claim runs out by itself, so the reminder is tried again later either way.
    console.error(`Reminder failure for appointment ${_id} could not be recorded:`, dbErr.message);
  }
}

// Sends every reminder that is due at `now` and returns what happened.
//
// A reminder is due once an appointment is 24 hours away or less and has not started.
// Checking a window (rather than "exactly 24 hours") means a reminder still goes out if
// the server was asleep or restarting at the exact moment, and works for any start time.
//
// Each appointment is claimed in the database before its email is sent, so two checks
// (or two servers) never send the same reminder. A failed send is retried later with
// growing gaps until the appointment starts.
//
// `stopping` is asked before each appointment; when it returns true the rest is left for later.
export async function sendDueReminders({ now = new Date(), send = sendReminderEmail, stopping = () => false } = {}) {
  const summary = { sent: 0, failed: 0 };
  if (send === sendReminderEmail && !isEmailConfigured()) return summary;

  const today = todayIn(config.timezone, now);
  const candidates = await Appointment.find({
    reminderSentAt: null,
    date: { $gte: addDays(today, -1), $lte: addDays(today, 2) },
  }).lean();

  const began = Date.now();
  for (const appointment of candidates) {
    if (stopping() || !isDBConnected() || Date.now() - began > MAX_RUN_MS) break;
    const start = zonedToUtc(appointment.date, appointment.time, config.timezone);
    if (!start) continue;
    const msUntil = start.getTime() - now.getTime();
    if (msUntil <= 0 || msUntil > DAY_MS) continue;
    // Booked less than a day ahead: the confirmation they just received is the reminder.
    if (appointment.createdAt && start.getTime() - new Date(appointment.createdAt).getTime() < DAY_MS) continue;

    if (unrecorded.has(keyOf(appointment))) {
      await recordSent(appointment, now);
      continue;
    }

    // Everything checked above is part of the claim, because the appointment may have been
    // moved, or handled by another check, since the list was read.
    let claimed;
    try {
      claimed = await Appointment.findOneAndUpdate(
        {
          _id: appointment._id,
          date: appointment.date,
          time: appointment.time,
          reminderSentAt: null,
          $and: [
            { $or: [{ reminderClaimedAt: null }, { reminderClaimedAt: { $lte: new Date(now.getTime() - CLAIM_MS) } }] },
            { $or: [{ reminderRetryAt: null }, { reminderRetryAt: { $lte: now } }] },
          ],
        },
        { $set: { reminderClaimedAt: now }, $inc: { reminderAttempts: 1 } },
        { returnDocument: 'after' },
      ).lean();
    } catch (err) {
      // A problem with one appointment must not cost the others their reminder.
      console.error(`Reminder for appointment ${appointment._id} could not be prepared:`, err.message);
      continue;
    }
    if (!claimed) continue;

    try {
      await send(claimed);
    } catch (err) {
      summary.failed += 1;
      console.error(`Reminder for appointment ${claimed._id} failed:`, err?.message ?? err);
      await recordFailure(claimed, err, now, start);
      continue;
    }
    summary.sent += 1;
    await recordSent(claimed, now);
  }
  return summary;
}
