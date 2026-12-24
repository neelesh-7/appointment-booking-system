// Starting, stopping and restarting the server.
//
// When the server is told to stop (SIGTERM from a hosting service, SIGINT from Ctrl+C) it
// finishes the requests and the reminder that are under way, for at most 8 seconds, and then
// exits with code 0. Otherwise a visitor could see an error for a booking that was saved, or a
// customer could get the same reminder again after the restart.
//
// The mail server in these tests can hold back its answer. That keeps a booking or a reminder
// under way for exactly as long as a test needs.
import { describe, test, before, after } from 'node:test';
import assert from 'node:assert/strict';
import fs from 'node:fs';
import http from 'node:http';
import net from 'node:net';
import os from 'node:os';
import path from 'node:path';
import mongoose from 'mongoose';
import { SMTPServer } from 'smtp-server';
import { startMongo, startApp, client, dateInDays, sleep, TEST_TIMEZONE } from './helpers/harness.js';

const T = { timeout: 60_000 };
const HOUR = 3600_000;
const AT_ONCE = 4000; // a busy computer needs a moment; a server that waits in vain takes 8 seconds

// Windows cannot send these signals to another program. So the server under test gets a small
// extra that waits for a file with the name of a signal, removes it, and then calls the server's
// own listeners the way Node does when the signal arrives. This works on every system.
const SIGNAL_BY_FILE = `--import=data:text/javascript,${encodeURIComponent(`
  import fs from 'node:fs';
  setInterval(() => {
    for (const signal of fs.readdirSync(process.env.SIGNAL_DIR)) {
      fs.rmSync(process.env.SIGNAL_DIR + '/' + signal);
      process.emit(signal);
    }
  }, 20).unref();
`)}`;

async function until(check, what, timeoutMs = 10_000) {
  const deadline = Date.now() + timeoutMs;
  while (!(await check())) {
    if (Date.now() > deadline) throw new Error(`Timed out waiting for ${what}`);
    await sleep(10);
  }
}

// A mail server that takes in every email at once, but while it is slow it only says so to the
// sender when finish() is called.
async function startSlowMail() {
  const received = []; // the address of every email it has taken in
  const waiting = [];
  let slow = true;
  const server = new SMTPServer({
    disabledCommands: ['STARTTLS'],
    allowInsecureAuth: true,
    logger: false,
    closeTimeout: 100,
    onAuth: (auth, session, callback) => callback(null, { user: auth.username }),
    onData(stream, session, callback) {
      stream.resume();
      stream.on('end', () => {
        const { address } = session.envelope.rcptTo[0];
        received.push(address);
        if (slow) waiting.push({ address, callback }); else callback();
      });
    },
  });
  server.on('error', () => {});
  await new Promise((resolve) => { server.listen(0, '127.0.0.1', resolve); });
  return {
    port: server.server.address().port,
    received,
    finish() {
      slow = false;
      for (const { callback } of waiting.splice(0)) callback();
    },
    finishOne(address) {
      const [{ callback }] = waiting.splice(waiting.findIndex((email) => email.address === address), 1);
      callback();
    },
    stop: () => new Promise((resolve) => { server.close(resolve); }),
  };
}

// A connection to MongoDB that can fall silent: nothing is closed, but nothing arrives any more.
async function startMongoRelay(t, mongoUri) {
  const address = new URL(mongoUri);
  const { hostname, port } = address;
  const sockets = new Set();
  let silent = false;
  const server = net.createServer((app) => {
    const mongo = net.connect(Number(port), hostname);
    for (const [from, to] of [[app, mongo], [mongo, app]]) {
      sockets.add(from);
      from.on('data', (data) => { if (!silent) to.write(data); });
      from.on('error', () => {});
      from.on('close', () => { sockets.delete(from); to.destroy(); });
    }
  });
  await new Promise((resolve) => { server.listen(0, '127.0.0.1', resolve); });
  t.after(() => new Promise((resolve) => {
    server.close(resolve);
    for (const socket of sockets) socket.destroy();
  }));
  address.port = server.address().port;
  return { uri: address.href, goSilent: () => { silent = true; }, speakAgain: () => { silent = false; } };
}

// "refused" when nobody listens on the port any more.
const connect = (port) => new Promise((resolve) => {
  const socket = net.connect(port, '127.0.0.1');
  socket.once('connect', () => { socket.destroy(); resolve('connected'); });
  socket.once('error', (err) => resolve(err.code === 'ECONNREFUSED' ? 'refused' : err.code));
});

describe('starting the server', { concurrency: true }, () => {
  test('a database that only answers after 5 seconds does not keep the server from starting', T, async (t) => {
    const mongo = await startMongo();
    t.after(() => mongo.stop());
    const { uri, goSilent, speakAgain } = await startMongoRelay(t, mongo.uri('slow_start'));
    goSilent();
    const starting = startApp({ mongoUri: uri, smtpPort: 1 });
    await sleep(5000);
    speakAgain();
    const app = await starting;
    t.after(() => app.stop());
    assert.equal((await client(app.baseUrl).get('/api/health')).status, 200);
  });

  test('without a database, the server says so and exits', T, async () => {
    const startedAt = Date.now();
    await assert.rejects(startApp({ mongoUri: 'mongodb://127.0.0.1:1/nothing', smtpPort: 1 }), /exited before it was ready \(code 1\)[^]*Could not connect to MongoDB/);
    assert.ok(Date.now() - startedAt < 20_000, 'within about 10 seconds');
  });
});

describe('stopping the server', { concurrency: true }, () => {
  let mongo;
  before(async () => { mongo = await startMongo(); });
  after(async () => { await mongo?.stop(); });

  // A database and a slow mail server for one test.
  async function prepare(t, name) {
    const mongoUri = mongo.uri(`restart_${name}`);
    const db = await mongoose.createConnection(mongoUri).asPromise();
    const mail = await startSlowMail();
    const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'appointment-restart-'));
    const apps = [];
    t.after(async () => {
      await Promise.all(apps.map((app) => app.stop()));
      await mail.stop();
      await db.close();
      fs.rmSync(dir, { recursive: true, force: true });
    });
    return {
      mail,
      mongoUri,
      appointments: db.collection('appointments'),
      logs: db.collection('logs'),
      locks: db.collection('locks'),
      async start(uri = mongoUri) {
        const signalDir = fs.mkdtempSync(path.join(dir, 'server-'));
        const app = await startApp({ mongoUri: uri, smtpPort: mail.port, env: { NODE_OPTIONS: SIGNAL_BY_FILE, SIGNAL_DIR: signalDir } });
        apps.push(app);
        return {
          port: app.port,
          visitor: client(app.baseUrl),
          async signal(name) {
            const file = path.join(signalDir, name);
            fs.writeFileSync(file, '');
            await until(() => !fs.existsSync(file), `the server to get the ${name}`);
          },
          stopsListening: () => until(async () => await connect(app.port) === 'refused', 'the server to stop listening'),
          // The work under way needs another second, and the server has to wait for it.
          async waitsForWork() {
            await this.stopsListening();
            await sleep(1000);
            assert.equal(await connect(app.port), 'refused', 'nobody new is let in');
            assert.equal(app.exited(), null, 'the server is still finishing its work');
          },
          async hasExited() {
            await until(() => app.exited(), 'the server to exit', 15_000);
            assert.deepEqual(app.exited(), { code: 0, signal: null }, app.logs.join(''));
          },
        };
      },
    };
  }
  const booking = (email) => ({ name: 'Jane Doe', email, service: 'Web Design', date: dateInDays(3), time: '10:00' });

  for (const signal of ['SIGTERM', 'SIGINT']) {
    test(`${signal}: a booking whose confirmation email is slow is finished, but nobody new is let in`, T, async (t) => {
      const { mail, appointments, logs, locks, start } = await prepare(t, signal.toLowerCase());
      const server = await start();
      const answer = server.visitor.post('/api/appointments', booking('slow@example.test'));
      await until(() => mail.received.length === 1, 'the confirmation email');

      await server.signal(signal);
      await server.waitsForWork();
      mail.finish();
      const res = await answer;
      const answeredAt = Date.now();
      assert.equal(res.status, 201);
      assert.equal(res.data.emailSent, true);
      // The visitor's connection stays open for later requests. Nobody waits for those.
      await server.hasExited();
      const ms = Date.now() - answeredAt;
      assert.ok(ms < AT_ONCE, `the server exited ${ms} ms after its last answer`);

      const rows = await appointments.find().toArray();
      assert.deepEqual(rows.map((r) => String(r._id)), [res.data.appointmentId], 'the booking is stored once');
      assert.equal(await logs.countDocuments({ action: 'create' }), 1);
      assert.equal(await locks.countDocuments(), 0);
    });
  }

  test('a reminder that the mail server has already taken in is recorded, so the restarted server does not send it again', T, async (t) => {
    const { mail, appointments, start } = await prepare(t, 'reminder');
    // Two appointments that are due for a reminder, 5 and 6 hours from now.
    const wallClock = new Intl.DateTimeFormat('sv-SE', { timeZone: TEST_TIMEZONE, dateStyle: 'short', timeStyle: 'short' });
    await appointments.insertMany([[5, 'first@example.test'], [6, 'second@example.test']].map(([hours, email]) => {
      const [date, time] = wallClock.format(new Date(Date.now() + hours * HOUR)).split(' ');
      return { name: 'Jane Doe', email, service: 'SEO', date, time, createdAt: new Date(Date.now() - 120 * HOUR), reminderSentAt: null, reminderAttempts: 0 };
    }));
    const recorded = async () => (await appointments.find({ reminderSentAt: { $ne: null } }).toArray()).map((a) => a.email).sort();

    const server = await start();
    await until(() => mail.received.length === 1, 'the first reminder');
    await server.signal('SIGTERM');
    await server.waitsForWork();
    mail.finish();
    await server.hasExited();
    assert.deepEqual(await recorded(), ['first@example.test'], 'the reminder that went out is recorded');
    assert.deepEqual(mail.received, ['first@example.test'], 'a stopping server does not start on the next one');

    // If the reminder had been left half done, it would be tried again after 10 minutes.
    await appointments.updateMany({ reminderClaimedAt: { $ne: null } }, { $set: { reminderClaimedAt: new Date(Date.now() - HOUR) } });
    await start();
    await until(async () => (await recorded()).length === 2, 'the second reminder');
    assert.deepEqual(mail.received, ['first@example.test', 'second@example.test'], 'each customer got one reminder');
  });

  test('idle connections that browsers keep open do not delay the exit', T, async (t) => {
    const { start } = await prepare(t, 'idle');
    const server = await start();
    const agent = new http.Agent({ keepAlive: true });
    t.after(() => agent.destroy());
    const closed = [];
    await Promise.all(Array.from({ length: 5 }, () => new Promise((resolve, reject) => {
      http.get({ host: '127.0.0.1', port: server.port, path: '/api/health', agent }, (res) => {
        assert.equal(res.headers.connection, 'keep-alive');
        closed.push(new Promise((done) => { res.socket.once('close', done); }));
        res.resume();
        res.on('end', resolve);
      }).on('error', reject);
    })));
    assert.equal(closed.length, 5);

    const signalledAt = Date.now();
    await server.signal('SIGTERM');
    await server.hasExited();
    const ms = Date.now() - signalledAt;
    assert.ok(ms < AT_ONCE, `the server exited after ${ms} ms`);
    await Promise.all(closed);
  });

  test('a connection that a browser opened in advance, without sending a request, does not delay the exit', T, async (t) => {
    const { start } = await prepare(t, 'unused');
    const server = await start();
    const socket = net.connect(server.port, '127.0.0.1');
    socket.on('error', () => {});
    t.after(() => socket.destroy());
    await new Promise((resolve) => { socket.once('connect', resolve); });
    assert.equal((await server.visitor.get('/api/health')).status, 200, 'the server has seen the connections made so far');

    const signalledAt = Date.now();
    await server.signal('SIGTERM');
    await server.hasExited();
    const ms = Date.now() - signalledAt;
    assert.ok(ms < AT_ONCE, `the server exited after ${ms} ms, although nothing was under way`);
  });

  test('a request that hangs is given up after about 8 seconds', T, async (t) => {
    const { mail, appointments, start } = await prepare(t, 'hang');
    const server = await start();
    // The mail server never answers, so this booking never finishes.
    const answer = server.visitor.post('/api/appointments', booking('hangs@example.test')).then((res) => res.status, () => 'no answer');
    await until(() => mail.received.length === 1, 'the confirmation email');

    const signalledAt = Date.now();
    await server.signal('SIGTERM');
    await server.hasExited();
    const ms = Date.now() - signalledAt;
    t.diagnostic(`exited after ${ms} ms`);
    assert.ok(ms > 7500 && ms < 11_000, `the server exited after ${ms} ms (expected about 8 s)`);
    assert.equal(await answer, 'no answer');
    assert.equal(await appointments.countDocuments(), 1, 'what was saved stays saved');
  });

  test('a booking of which only half has arrived when the stop begins is still taken in and answered', T, async (t) => {
    const { mail, appointments, start } = await prepare(t, 'half');
    mail.finish();
    const server = await start();
    const socket = net.connect(server.port, '127.0.0.1');
    t.after(() => socket.destroy());
    socket.on('error', () => {});
    let answer = '';
    socket.on('data', (data) => { answer += data; });
    const closed = new Promise((resolve) => { socket.once('close', resolve); });

    const body = JSON.stringify(booking('half@example.test'));
    // The server says "100 Continue" when it has read the first part and waits for the rest.
    socket.write(`POST /api/appointments HTTP/1.1\r\nHost: 127.0.0.1\r\nContent-Type: application/json\r\nContent-Length: ${body.length}\r\nExpect: 100-continue\r\n\r\n${body.slice(0, 40)}`);
    await until(() => answer.startsWith('HTTP/1.1 100 Continue'), 'the server to start on the request');

    await server.signal('SIGTERM');
    await server.waitsForWork();
    socket.write(body.slice(40));
    await server.hasExited();
    await closed;
    assert.match(answer, /^HTTP\/1\.1 201 /m, answer);
    assert.match(answer, /"emailSent":true/);
    assert.deepEqual((await appointments.find().toArray()).map((a) => a.email), ['half@example.test']);
    assert.deepEqual(mail.received, ['half@example.test']);
  });

  test('requests that were sent together and then abandoned do not delay a later stop', T, async (t) => {
    const { mail, appointments, start } = await prepare(t, 'abandoned');
    const server = await start();
    const socket = net.connect(server.port, '127.0.0.1');
    socket.on('error', () => {});
    const body = JSON.stringify(booking('gone@example.test'));
    // The second request has to wait until the first has been answered, which never happens.
    socket.write(`POST /api/appointments HTTP/1.1\r\nHost: 127.0.0.1\r\nContent-Type: application/json\r\nContent-Length: ${body.length}\r\n\r\n${body}GET /api/config HTTP/1.1\r\nHost: 127.0.0.1\r\n\r\n`);
    await until(() => mail.received.length === 1, 'the confirmation email');
    socket.destroy();
    mail.finish();
    assert.equal((await server.visitor.get('/api/health')).status, 200);
    await sleep(200);

    const signalledAt = Date.now();
    await server.signal('SIGTERM');
    await server.hasExited();
    const ms = Date.now() - signalledAt;
    assert.ok(ms < AT_ONCE, `the server exited after ${ms} ms, although nothing was under way`);
    assert.equal(await appointments.countDocuments(), 1);
  });

  test('two bookings sent together on one connection are both answered before the server stops', T, async (t) => {
    const { mail, appointments, start } = await prepare(t, 'together');
    const server = await start();
    const socket = net.connect(server.port, '127.0.0.1');
    t.after(() => socket.destroy());
    socket.on('error', () => {});
    let answers = '';
    socket.on('data', (data) => { answers += data; });
    const closed = new Promise((resolve) => { socket.once('close', resolve); });
    socket.write(['first', 'second'].map((who, i) => {
      const body = JSON.stringify({ ...booking(`${who}@example.test`), time: `1${i}:00` });
      return `POST /api/appointments HTTP/1.1\r\nHost: 127.0.0.1\r\nContent-Type: application/json\r\nContent-Length: ${body.length}\r\n\r\n${body}`;
    }).join(''));
    await until(() => mail.received.length === 2, 'both confirmation emails');

    await server.signal('SIGTERM');
    await server.waitsForWork();
    mail.finishOne('first@example.test');
    await until(() => answers.includes('HTTP/1.1 201'), 'the first answer');
    await sleep(500); // the server must not take this for the end of its work
    mail.finish();
    await server.hasExited();
    await closed;
    assert.equal(answers.split('HTTP/1.1 201').length - 1, 2, answers);
    assert.equal(await appointments.countDocuments(), 2);
  });

  test('visitors who go on booking on open connections do not delay the stop, and every stored booking was answered', T, async (t) => {
    const { mail, appointments, start } = await prepare(t, 'busy');
    mail.finish();
    const server = await start();
    const answered = [];
    let failed = 0;
    async function keepBooking(service) {
      const agent = new http.Agent({ keepAlive: true, maxSockets: 1 });
      t.after(() => agent.destroy());
      for (let n = 0; ; n += 1) {
        const body = JSON.stringify({ ...booking(`v${n}@example.test`), service, date: dateInDays(3 + Math.floor(n / 24)), time: `${String(n % 24).padStart(2, '0')}:00` });
        const id = await new Promise((resolve) => {
          const req = http.request({ host: '127.0.0.1', port: server.port, path: '/api/appointments', method: 'POST', agent, headers: { 'Content-Type': 'application/json', 'Content-Length': body.length } }, async (res) => {
            let text = '';
            for await (const part of res) text += part;
            resolve(JSON.parse(text).appointmentId);
          });
          req.on('error', () => resolve(null));
          req.end(body);
        });
        if (!id) { failed += 1; return; }
        answered.push(id);
      }
    }
    const visitors = Promise.all(['Web Design', 'Development', 'SEO'].map(keepBooking));
    await until(() => answered.length >= 9, 'the first bookings');
    const signalledAt = Date.now();
    await server.signal('SIGTERM');
    await server.hasExited();
    const ms = Date.now() - signalledAt;
    await visitors;
    t.diagnostic(`exited after ${ms} ms, ${answered.length} bookings`);
    assert.ok(ms < AT_ONCE, `the server exited after ${ms} ms`);
    assert.equal(failed, 3, 'each visitor went on until the server had stopped');
    const stored = (await appointments.find().toArray()).map((a) => String(a._id));
    assert.deepEqual(stored.sort(), answered.sort());
  });

  test('a second SIGINT during a stop changes nothing: the booking under way is still finished', T, async (t) => {
    const { mail, appointments, start } = await prepare(t, 'twice');
    const server = await start();
    const answer = server.visitor.post('/api/appointments', booking('twice@example.test'));
    await until(() => mail.received.length === 1, 'the confirmation email');

    await server.signal('SIGINT');
    await server.stopsListening();
    await server.signal('SIGINT');
    await server.waitsForWork();
    mail.finish();
    const res = await answer;
    assert.equal(res.status, 201, res.text);
    assert.equal(res.data.emailSent, true);
    await server.hasExited();
    assert.equal(await appointments.countDocuments(), 1);
  });

  test('the database is silent, but nothing is under way: the server exits at once', T, async (t) => {
    const { mongoUri, start } = await prepare(t, 'silent_idle');
    const relay = await startMongoRelay(t, mongoUri);
    const server = await start(relay.uri);
    assert.equal((await server.visitor.get('/api/public-appointments')).status, 200);

    relay.goSilent();
    const signalledAt = Date.now();
    await server.signal('SIGTERM');
    await server.hasExited();
    const ms = Date.now() - signalledAt;
    t.diagnostic(`exited after ${ms} ms`);
    assert.ok(ms < AT_ONCE, `the server exited after ${ms} ms`);
  });

  test('the database is silent during a booking: the visitor gets an answer or the server gives up, within about 8 seconds', T, async (t) => {
    const { mail, mongoUri, appointments, start } = await prepare(t, 'silent_busy');
    mail.finish();
    const relay = await startMongoRelay(t, mongoUri);
    const server = await start(relay.uri);
    assert.equal((await server.visitor.get('/api/public-appointments')).status, 200);

    relay.goSilent();
    const answer = server.visitor.post('/api/appointments', booking('silent@example.test')).then((res) => res.status, () => 'no answer');
    assert.equal((await server.visitor.get('/api/config')).status, 200, 'the server has seen the requests made so far');
    const signalledAt = Date.now();
    await server.signal('SIGTERM');
    await server.stopsListening();
    await server.hasExited();
    const ms = Date.now() - signalledAt;
    t.diagnostic(`exited after ${ms} ms, the visitor got: ${await answer}`);
    assert.ok(ms < 11_000, `the server exited after ${ms} ms`);
    assert.ok([503, 'no answer'].includes(await answer), `the visitor got: ${await answer}`);
    assert.equal(await appointments.countDocuments(), 0);
    assert.deepEqual(mail.received, []);
  });
});
