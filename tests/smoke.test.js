// The shortest end-to-end check: the server starts, a visitor books, the email arrives,
// the admin logs in and sees the booking.
import { test, before, after } from 'node:test';
import assert from 'node:assert/strict';
import { startStack, client, dateInDays } from './helpers/harness.js';

let stack;
before(async () => { stack = await startStack(); });
after(async () => { await stack.stop(); });

test('a visitor books and the admin sees it', async () => {
  const visitor = client(stack.baseUrl);
  const booking = { name: 'Jane Doe', email: 'jane@example.test', service: 'Web Design', date: dateInDays(3), time: '10:00' };

  const booked = await visitor.post('/api/appointments', booking);
  assert.equal(booked.status, 201);
  assert.equal(booked.data.success, true);
  assert.equal(booked.data.emailSent, true);

  const mail = await stack.mail.waitFor((m) => m.to.includes('jane@example.test'));
  assert.ok(mail, 'confirmation email was delivered');
  assert.match(mail.subject, /Confirmed/);

  const publicSlots = await visitor.get('/api/public-appointments');
  assert.deepEqual(publicSlots.data, [{ service: 'Web Design', date: booking.date, time: '10:00' }]);

  assert.equal((await visitor.get('/api/appointments')).status, 401);

  const admin = client(stack.baseUrl);
  assert.equal((await admin.login()).status, 200);
  const list = await admin.get('/api/appointments');
  assert.equal(list.status, 200);
  assert.equal(list.data.length, 1);
  assert.equal(list.data[0].id, booked.data.appointmentId);
  assert.equal(list.data[0].email, 'jane@example.test');
});
