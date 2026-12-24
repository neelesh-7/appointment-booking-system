import { config } from './config.js';
import { connectDB, disconnectDB } from './db.js';
import { isEmailConfigured } from './email.js';
import { sendDueReminders } from './reminders.js';
import { createApp } from './app.js';

const REMINDER_CHECK_MS = 5 * 60 * 1000;
// How long a stopping server waits for work that is under way.
const SHUTDOWN_MS = 8000;
const sleep = (ms) => new Promise((resolve) => setTimeout(resolve, ms));

if (!config.mongoUri) {
  console.error('❌ MONGO_URI is not set. Copy .env.example to .env and fill it in.');
  process.exit(1);
}

try {
  await connectDB(config.mongoUri);
  console.log('✅ MongoDB connected');
} catch (err) {
  console.error('❌ Could not connect to MongoDB:', err.message);
  process.exit(1);
}

if (!config.adminPassword) console.warn('⚠️  ADMIN_PASSWORD is not set: admin login is disabled.');
if (!isEmailConfigured()) console.warn('⚠️  Email is not configured: confirmations, reminders and contact messages will not be sent.');
if (config.timezoneIsDefault) console.warn(`⚠️  TIMEZONE is not set: appointment times are treated as ${config.timezone} (this computer's timezone).`);

const app = createApp();
const server = app.listen({ port: config.port, host: config.host || undefined }, (err) => {
  if (err) {
    console.error(err.code === 'EADDRINUSE' ? `❌ Port ${config.port} is already in use.` : `❌ Server error: ${err.message}`);
    process.exit(1);
  }
  console.log(`✅ Server running on http://localhost:${config.port} (appointment times are in ${config.timezone})`);
});

// The answer that is under way on each connection (the last one, if several were asked for at once).
let stopping = false;
const answering = new Map();
const closeAfterwards = (res) => { if (!res.headersSent) res.setHeader('Connection', 'close'); };
server.on('connection', (socket) => socket.on('close', () => answering.delete(socket)));
server.on('request', ({ socket }, res) => {
  answering.set(socket, res);
  res.on('close', () => { if (answering.get(socket) === res) answering.delete(socket); });
  if (stopping) closeAfterwards(res);
});

// 🕓 Reminder check: once at startup, then every five minutes.
// A plain timer is used on purpose: the check works on a time window, so it does not
// matter exactly when it runs, and it never depends on the clock changing for daylight saving.
let runningCheck = null;
async function checkReminders() {
  try {
    const { sent, failed } = await sendDueReminders({ stopping: () => stopping });
    if (sent || failed) console.log(`⏰ Reminders: ${sent} sent, ${failed} failed`);
  } catch (err) {
    console.error('Reminder check failed:', err.message);
  }
}
function startReminderCheck() {
  runningCheck ??= checkReminders().finally(() => { runningCheck = null; });
}
const reminderTimer = setInterval(startReminderCheck, REMINDER_CHECK_MS);
startReminderCheck();

// Requests that are being answered, and a reminder that is being sent, are finished first.
// Otherwise a visitor could see an error for a booking that was saved, or a customer could
// get the same reminder again after the restart.
async function shutdown() {
  if (stopping) return;
  stopping = true;
  clearInterval(reminderTimer);
  // Closes unused connections now, and the others after the answer they are waiting for.
  server.close();
  answering.forEach(closeAfterwards);
  const deadline = Date.now() + SHUTDOWN_MS;
  while ((answering.size || runningCheck) && Date.now() < deadline) await sleep(50);
  await disconnectDB().catch(() => {});
  process.exit(0);
}
process.on('SIGINT', shutdown);
process.on('SIGTERM', shutdown);
