// Runs the whole app on your machine with nothing to set up: an in-memory database,
// a local mail catcher instead of a real mail account, and a few sample bookings.
//
//   npm run demo
//
// Everything is thrown away when you stop it (Ctrl+C).
import http from 'node:http';
import net from 'node:net';
import { startMongo, startMailSink, startApp, client, dateInDays, TEST_ADMIN_PASSWORD } from './harness.js';

const PORT = Number(process.env.DEMO_PORT || 3100);
if (!Number.isInteger(PORT) || PORT < 1 || PORT > 65534) {
  console.error('❌ DEMO_PORT must be a number from 1 to 65534.');
  process.exit(1);
}

// True when a program answers on this address. Asking is needed because Windows lets two
// programs listen on the same port when one of them listens on every address.
const answers = (port, host) => new Promise((resolve) => {
  const probe = net.connect({ port, host });
  const finish = (result) => { probe.destroy(); resolve(result); };
  probe.setTimeout(1000, () => finish(false));
  probe.once('connect', () => finish(true));
  probe.once('error', () => finish(false));
});
const canListen = (port) => new Promise((resolve) => {
  const probe = net.createServer();
  probe.once('error', () => resolve(false));
  probe.listen(port, '127.0.0.1', () => probe.close(() => resolve(true)));
});

// Stop early if something else already uses one of the two ports.
for (const port of [PORT, PORT + 1]) {
  if (await answers(port, '127.0.0.1') || await answers(port, '::1') || !(await canListen(port))) {
    console.error(`❌ Port ${port} is already in use. Is the demo already running? To use other ports, set DEMO_PORT.`);
    process.exit(1);
  }
}

const mongo = await startMongo();
const mail = await startMailSink();
const app = await startApp({
  mongoUri: mongo.uri('appointments_demo'),
  smtpPort: mail.port,
  port: PORT,
  echo: true,
  env: { LOGIN_MAX_ATTEMPTS: '5', BOOKINGS_PER_HOUR: '100000', CONTACT_PER_HOUR: '100000' },
});

const samples = [
  { name: 'Ava Thompson', email: 'ava@example.test', service: 'Web Design', date: dateInDays(1), time: '10:00' },
  { name: 'Liam Chen', email: 'liam@example.test', service: 'Development', date: dateInDays(1), time: '14:30' },
  { name: 'Sofia Martinez', email: 'sofia@example.test', service: 'SEO', date: dateInDays(2), time: '09:00' },
  { name: 'Noah Williams', email: 'noah@example.test', service: 'Web Design', date: dateInDays(3), time: '20:30' },
  { name: 'Mia Patel', email: 'mia@example.test', service: 'Development', date: dateInDays(4), time: '11:15' },
];
const visitor = client(app.baseUrl);
for (const sample of samples) await visitor.post('/api/appointments', sample);

// A small local page to look at the emails the app "sent".
const inbox = http.createServer((req, res) => {
  if (req.url === '/clear') mail.clear();
  res.setHeader('Content-Type', 'application/json; charset=utf-8');
  res.end(JSON.stringify(mail.messages, null, 2));
});
inbox.listen(PORT + 1, '127.0.0.1');

console.log(`
Demo is running.
  Site:            http://localhost:${PORT}
  Admin login:     http://localhost:${PORT}/login.html   (password: ${TEST_ADMIN_PASSWORD})
  Caught emails:   http://localhost:${PORT + 1}
Press Ctrl+C to stop.`);

async function stop() {
  inbox.close();
  await app.stop();
  await mail.stop();
  await mongo.stop();
  process.exit(0);
}
process.on('SIGINT', stop);
process.on('SIGTERM', stop);
