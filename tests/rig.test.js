// The test rig itself (helpers/harness.js and helpers/browser.js) and the demo (npm run demo),
// which is built on it.
//
// The rig must end with an error, and leave nothing running, when the server cannot start. It
// must never take another program on the same port for the server. A test browser that crashes
// must make tests fail, not wait for ever. The demo writes sample bookings, so it must never
// send them to anything but its own server.
import { describe, test, before, after } from 'node:test';
import assert from 'node:assert/strict';
import { spawn } from 'node:child_process';
import fs from 'node:fs';
import net from 'node:net';
import os from 'node:os';
import path from 'node:path';
import { pathToFileURL } from 'node:url';
import {
  ROOT, startMongo, startMailSink, startApp, client, dateInDays, sleep, TEST_TIMEZONE,
} from './helpers/harness.js';
import { findBrowser, launchBrowser, whyNoBrowser } from './helpers/browser.js';

const T = { timeout: 90_000 };
const DAY = 24 * 3600_000;

async function until(check, what, timeoutMs = 10_000) {
  const deadline = Date.now() + timeoutMs;
  while (!(await check())) {
    if (Date.now() > deadline) throw new Error(`Timed out waiting for ${what}`);
    await sleep(20);
  }
}

// Loaded into every program these tests start. It keeps a list of the programs that one
// starts in turn ("+123") and of those that ended ("-123"). When a file called "stop" appears
// it calls the listeners for Ctrl+C, because Windows cannot send that to another program.
const OBSERVER = `--import=data:text/javascript,${encodeURIComponent(`
  import childProcess from 'node:child_process';
  import fs from 'node:fs';
  import { syncBuiltinESMExports } from 'node:module';
  const dir = process.env.OBSERVER_DIR;
  const note = (text) => fs.appendFileSync(dir + '/children', text + '\\n');
  for (const name of ['spawn', 'fork']) {
    const start = childProcess[name];
    childProcess[name] = (...args) => {
      const child = start(...args);
      note('+' + child.pid);
      child.once('exit', () => note('-' + child.pid));
      return child;
    };
  }
  syncBuiltinESMExports();
  const timer = setInterval(() => {
    if (!fs.existsSync(dir + '/stop')) return;
    clearInterval(timer);
    process.emit('SIGINT');
  }, 20);
  timer.unref();
`)}`;

const isRunning = (pid) => {
  try { process.kill(pid, 0); return true; } catch { return false; }
};

// Starts `node ...args` in the project folder. Whatever is left of it is stopped after the test.
function startProgram(t, args, env = {}) {
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'appointment-rig-'));
  const child = spawn(process.execPath, args, {
    cwd: ROOT,
    env: { ...process.env, NODE_OPTIONS: OBSERVER, OBSERVER_DIR: dir, ...env },
    stdio: ['ignore', 'pipe', 'pipe'],
  });
  const program = {
    output: '',
    exitCode: null,
    pressCtrlC: () => fs.writeFileSync(path.join(dir, 'stop'), ''),
    children(sign) {
      const list = fs.existsSync(path.join(dir, 'children')) ? fs.readFileSync(path.join(dir, 'children'), 'utf8') : '';
      return list.split('\n').filter((line) => line.startsWith(sign)).map((line) => Number(line.slice(1)));
    },
    // Programs it started and never saw end, and that are still there.
    leftRunning() {
      const ended = program.children('-');
      return program.children('+').filter((pid) => !ended.includes(pid) && isRunning(pid));
    },
  };
  for (const stream of [child.stdout, child.stderr]) stream.on('data', (d) => { program.output += d; });
  child.on('close', (code) => { program.exitCode = code; });
  t.after(async () => {
    if (program.exitCode === null) {
      program.pressCtrlC();
      await until(() => program.exitCode !== null, 'the program to stop', 12_000).catch(() => child.kill('SIGKILL'));
    }
    for (const pid of program.leftRunning()) process.kill(pid, 'SIGKILL');
    fs.rmSync(dir, { recursive: true, force: true, maxRetries: 10 });
  });
  return program;
}

// Some other program. It answers every request with a friendly 200 and remembers what it was sent.
async function startOtherProgram(t, port, host) {
  const got = [];
  const server = net.createServer((socket) => {
    socket.on('error', () => {});
    socket.on('data', (data) => {
      got.push(data.toString());
      socket.end('HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: 15\r\n\r\n{"status":"ok"}');
    });
  });
  await new Promise((resolve, reject) => {
    server.once('error', reject);
    server.listen(port, host, resolve);
  });
  t.after(() => new Promise((resolve) => { server.close(resolve); }));
  return got;
}

// Two free ports next to each other, which is what the demo needs. They come from a range that
// systems do not hand out by themselves, so that no other test running now gets the same ones.
let nextPort = 20_000 + 2 * Math.floor(Math.random() * 5000);
const isFree = (port) => new Promise((resolve) => {
  const probe = net.createServer();
  probe.once('error', () => resolve(false));
  probe.listen(port, '127.0.0.1', () => probe.close(() => resolve(true)));
});
async function freePortPair() {
  for (;;) {
    const port = nextPort;
    nextPort += 2;
    if (await isFree(port) && await isFree(port + 1)) return port;
  }
}

describe('the test rig', { concurrency: true }, () => {
  test('startStack with a server that cannot start ends with an error and leaves nothing running', T, async (t) => {
    const harness = pathToFileURL(path.join(ROOT, 'tests', 'helpers', 'harness.js')).href;
    const program = startProgram(t, ['--input-type=module', '--eval', `
      const { startStack } = await import('${harness}');
      await startStack({ env: { MONGO_URI: '' } }).then(() => console.log('no error'), (err) => console.log('error:', err.message));
    `]);
    await until(() => program.exitCode !== null, 'the program to end by itself', 60_000);
    assert.equal(program.exitCode, 0, program.output);
    assert.match(program.output, /error: Server exited before it was ready \(code 1\)/);
    assert.match(program.output, /MONGO_URI is not set/, 'the error says why');
    assert.ok(program.children('+').length >= 2, 'a database and a server had been started');
    await until(() => program.leftRunning().length === 0, 'everything it started to end', 5000);
  });

  describe('startApp when another program already uses the port', { concurrency: true }, () => {
    let mongo;
    let mail;
    before(async () => { [mongo, mail] = await Promise.all([startMongo(), startMailSink()]); });
    after(async () => { await mail?.stop(); await mongo?.stop(); });

    for (const host of ['127.0.0.1', '0.0.0.0']) {
      test(`on ${host}: its answers are not taken for those of the server`, T, async (t) => {
        const port = await freePortPair();
        const got = await startOtherProgram(t, port, host);
        let app;
        let error;
        try {
          app = await startApp({ mongoUri: mongo.uri('rig'), smtpPort: mail.port, port });
        } catch (err) { error = err; }
        t.after(() => app?.stop());
        assert.deepEqual(got, [], 'nothing was sent to the other program');
        // Some systems let both listen when the other one uses every address (0.0.0.0). The
        // more exact address then wins, so what startApp returns has to be the real server.
        if (app && host === '0.0.0.0') {
          const res = await client(app.baseUrl).get('/api/config');
          assert.equal(res.data?.timezone, TEST_TIMEZONE);
        } else {
          assert.match(String(error?.message), /is already in use/);
        }
      });
    }
  });

  describe('startApp when another program takes the port just before the server does', { concurrency: true }, () => {
    let mongo;
    let mail;
    before(async () => { [mongo, mail] = await Promise.all([startMongo(), startMailSink()]); });
    after(async () => { await mail?.stop(); await mongo?.stop(); });

    // Loaded into each server that startApp starts. It writes down the port the server was given,
    // and for the first `times` servers it takes that port first.
    async function start(t, times, options = {}) {
      const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'appointment-rig-'));
      const list = path.join(dir, 'ports');
      fs.writeFileSync(list, '');
      const thief = `--import=data:text/javascript,${encodeURIComponent(`
        import fs from 'node:fs';
        import net from 'node:net';
        fs.appendFileSync(process.env.PORT_LIST, process.env.PORT + '\\n');
        const started = fs.readFileSync(process.env.PORT_LIST, 'utf8').trim().split('\\n').length;
        if (started <= ${times}) {
          await new Promise((resolve) => { net.createServer().listen(Number(process.env.PORT), '127.0.0.1', resolve).unref(); });
        }
      `)}`;
      let app;
      t.after(async () => {
        await app?.stop();
        fs.rmSync(dir, { recursive: true, force: true, maxRetries: 10 });
      });
      const { env, ...rest } = options;
      const error = await startApp({
        mongoUri: mongo.uri('rig_ports'), smtpPort: mail.port, env: { NODE_OPTIONS: thief, PORT_LIST: list, ...env }, ...rest,
      }).then((started) => { app = started; }, (err) => err);
      return { app, error, ports: fs.readFileSync(list, 'utf8').trim().split('\n').map(Number) };
    }

    test('it tries again with another port', T, async (t) => {
      const { app, error, ports } = await start(t, 2);
      assert.equal(error, undefined);
      assert.equal(ports.length, 3, `the ports it tried: ${ports}`);
      assert.equal(new Set(ports).size, 3);
      assert.equal(app.port, ports[2]);
      assert.equal((await client(app.baseUrl).get('/api/config')).data?.timezone, TEST_TIMEZONE);
    });

    test('it gives up after five ports', T, async (t) => {
      const { error, ports } = await start(t, Infinity);
      assert.match(String(error?.message), /is already in use/);
      assert.equal(ports.length, 5);
    });

    test('a port that was asked for is not replaced by another one', T, async (t) => {
      const port = await freePortPair();
      const { error, ports } = await start(t, 1, { port });
      assert.match(String(error?.message), new RegExp(`Port ${port} is already in use`));
      assert.deepEqual(ports, [port]);
    });

    test('a server that cannot start for another reason is not started again', T, async (t) => {
      const { error, ports } = await start(t, 0, { env: { MONGO_URI: '' } });
      assert.match(String(error?.message), /MONGO_URI is not set/);
      assert.equal(ports.length, 1);
    });
  });

  test('without WebSocket (Node.js 20) the page tests say that this is the reason, also when a browser is installed', T, async (t) => {
    const helper = pathToFileURL(path.join(ROOT, 'tests', 'helpers', 'browser.js')).href;
    const reasons = await Promise.all(['', 'delete globalThis.WebSocket;'].map(async (first) => {
      const program = startProgram(t, ['--input-type=module', '--eval', `
        ${first}
        const { findBrowser, whyNoBrowser } = await import('${helper}');
        console.log(JSON.stringify({ found: findBrowser(), why: whyNoBrowser() }));
      `], { BROWSER_PATH: process.execPath }); // any file that exists will do
      await until(() => program.exitCode !== null, 'the program to end', 40_000);
      assert.equal(program.exitCode, 0, program.output);
      return JSON.parse(program.output);
    }));
    assert.equal(reasons[0].found, process.execPath);
    assert.match(reasons[0].why, /^no Chrome, Edge or Chromium was found/);
    assert.deepEqual(reasons[1], { found: null, why: 'the page tests need Node.js 22 or newer' });
  });

  test('a browser that crashes makes the commands under way and waitFor fail, instead of waiting for ever', { ...T, skip: findBrowser() ? false : whyNoBrowser() }, async (t) => {
    const browser = await launchBrowser();
    t.after(() => browser.close());
    const page = await browser.newPage();
    // How something ended, or that it had not ended after 20 seconds.
    const outcome = (promise) => {
      let timer;
      const never = new Promise((resolve) => { timer = setTimeout(resolve, 20_000, 'still waiting'); });
      return Promise.race([promise.then(() => 'done', (err) => err.message), never]).finally(() => clearTimeout(timer));
    };
    await page.run(() => { window.never = new Promise(() => {}); });
    const underWay = [
      outcome(page.run('window.never')),
      outcome(page.waitFor(() => document.querySelector('h1'))),
      outcome(browser.newPage().then(() => page.cdp('Browser.crash'))),
    ];
    const [command, waiting, crash] = await Promise.all(underWay);
    assert.equal(command, 'The browser has stopped');
    assert.equal(waiting, 'The browser has stopped');
    assert.equal(crash, 'The browser has stopped');
    assert.equal(await outcome(page.run('1')), 'The browser has stopped', 'a command sent later');
    assert.equal(await outcome(browser.newPage()), 'The browser has stopped', 'a new page');
  });

  test('dateInDays counts calendar days, also around both clock changes', () => {
    // In Toronto the clocks go forward on 14 March 2027 and back on 7 November 2027.
    const cases = [
      ['2027-03-14T04:30:00Z', 1, '2027-03-14'], // 11:30 PM on the 13th
      ['2027-03-14T04:30:00Z', 2, '2027-03-15'],
      ['2027-03-15T04:30:00Z', -1, '2027-03-14'], // 12:30 AM on the 15th
      ['2027-02-13T04:00:00Z', 30, '2027-03-14'], // 11 PM on 12 February
      ['2027-11-07T04:30:00Z', 1, '2027-11-08'], // 12:30 AM on the 7th
      ['2027-11-08T04:30:00Z', -1, '2027-11-06'], // 11:30 PM on the 7th
      ['2026-12-31T17:00:00Z', 1, '2027-01-01'],
      ['2026-12-31T17:00:00Z', 365, '2027-12-31'],
      ['2028-02-28T17:00:00Z', 1, '2028-02-29'],
    ];
    for (const [now, days, expected] of cases) {
      assert.equal(dateInDays(days, new Date(now)), expected, `${days} day(s) from ${now}`);
    }

    const wallDate = new Intl.DateTimeFormat('sv-SE', { timeZone: TEST_TIMEZONE, dateStyle: 'short' });
    for (const change of ['2027-03-14T07:00:00Z', '2027-11-07T06:00:00Z']) {
      for (let at = Date.parse(change) - 2 * DAY; at < Date.parse(change) + 2 * DAY; at += 15 * 60_000) {
        const today = Date.parse(wallDate.format(at));
        for (const days of [-2, -1, 0, 1, 2, 30]) {
          const apart = Date.parse(dateInDays(days, new Date(at))) - today;
          assert.equal(apart / DAY, days, `${days} day(s) from ${new Date(at).toISOString()}`);
        }
      }
    }
  });
});

describe('the demo', { concurrency: true }, () => {
  // What `npm run demo` runs.
  const [command, ...demoArgs] = JSON.parse(fs.readFileSync(path.join(ROOT, 'package.json'), 'utf8')).scripts.demo.split(' ');
  assert.equal(command, 'node');
  const startDemo = (t, port) => startProgram(t, demoArgs, { DEMO_PORT: String(port) });
  const decided = (demo) => until(() => demo.exitCode !== null || demo.output.includes('Demo is running'), 'the demo to start or refuse', 60_000);

  for (const host of ['0.0.0.0', '127.0.0.1', '::1']) {
    for (const [use, offset] of [['the site', 0], ['the caught emails', 1]]) {
      test(`refuses to start when a program on ${host} uses the port for ${use}, and sends it nothing`, T, async (t) => {
        const port = await freePortPair();
        let got;
        try {
          got = await startOtherProgram(t, port + offset, host);
        } catch (err) {
          if (host === '::1' && err.code !== 'EADDRINUSE') return t.skip('this computer has no IPv6');
          throw err;
        }
        const demo = startDemo(t, port);
        await decided(demo);
        assert.deepEqual(got, [], 'nothing was sent to the other program');
        assert.equal(demo.exitCode, 1, demo.output);
        assert.ok(demo.output.includes(`Port ${port + offset} is already in use`), demo.output);
        assert.deepEqual(demo.children('+'), [], 'it refused before starting anything');
      });
    }
  }

  test('refuses a DEMO_PORT that is not usable', T, async (t) => {
    // The caught emails are shown on the next port, so 65535 is one too many.
    await Promise.all(['0', '-1', '65535', '70000', '3100.5', 'abc'].map(async (value) => {
      const demo = startDemo(t, value);
      await decided(demo);
      assert.equal(demo.exitCode, 1, `DEMO_PORT=${value}: ${demo.output}`);
      assert.match(demo.output, /DEMO_PORT must be a number from 1 to 65534/, `DEMO_PORT=${value}`);
      assert.deepEqual(demo.children('+'), [], `DEMO_PORT=${value}: it refused before starting anything`);
    }));
  });

  test('works: site, sample bookings, admin login with the printed password, caught emails, Ctrl+C', T, async (t) => {
    const port = await freePortPair();
    const demo = startDemo(t, port);
    await decided(demo);
    const printed = /Site:\s+(\S+)\s+Admin login:\s+(\S+)\s+\(password: (\S+)\)\s+Caught emails:\s+(\S+)/.exec(demo.output);
    assert.ok(printed, demo.output);
    const [, site, loginPage, password, inbox] = printed;
    assert.deepEqual([site, inbox], [`http://localhost:${port}`, `http://localhost:${port + 1}`]);

    const visitor = client(site);
    const home = await visitor.get('/');
    assert.equal(home.status, 200);
    assert.match(home.text, /<form/);
    const samples = ['Web Design 10:00', 'Development 14:30', 'SEO 09:00', 'Web Design 20:30', 'Development 11:15'];
    const slots = (await visitor.get('/api/public-appointments')).data;
    assert.deepEqual(slots.map((s) => `${s.service} ${s.time}`), samples, 'the sample bookings are in the calendar');
    assert.ok(slots.every((s) => s.date >= dateInDays(0)), 'on days to come');

    const admin = client(site);
    assert.match((await admin.get(new URL(loginPage).pathname)).text, /type="password"/);
    assert.equal((await admin.login(password)).status, 200, 'the printed password works');
    assert.equal((await admin.get('/admin.html')).status, 200);
    const names = (await admin.get('/api/appointments')).data.map((a) => a.name);
    assert.deepEqual(names, ['Ava Thompson', 'Liam Chen', 'Sofia Martinez', 'Noah Williams', 'Mia Patel']);

    const emails = async () => (await client(inbox).get('/')).data.map((m) => m.to[0]);
    const sampleEmails = ['ava', 'liam', 'sofia', 'noah', 'mia'].map((name) => `${name}@example.test`);
    assert.deepEqual(await emails(), sampleEmails);
    const booked = await visitor.post('/api/appointments', { name: 'Jane Doe', email: 'jane@example.test', service: 'SEO', date: dateInDays(5), time: '10:00' });
    assert.equal(booked.status, 201, booked.text);
    assert.equal(booked.data.emailSent, true);
    assert.deepEqual(await emails(), [...sampleEmails, 'jane@example.test'], 'a new booking adds its email');

    assert.ok(demo.children('+').length >= 2, 'it runs a database and a server');
    demo.pressCtrlC();
    await until(() => demo.exitCode !== null, 'the demo to stop', 15_000);
    assert.equal(demo.exitCode, 0, demo.output);
    await until(() => demo.leftRunning().length === 0, 'everything it started to end', 5000);
    await assert.rejects(fetch(site), 'the site is gone');
  });
});
