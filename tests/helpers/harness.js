// Test harness: runs the real server against throwaway local services.
//
// Nothing here ever touches a real database or a real mail account:
//   - MongoDB is an in-memory instance started by mongodb-memory-server-core
//   - SMTP is a local catch-all server that stores messages in an array
//   - the app runs as a child process whose environment is fully overridden,
//     so the values in a developer's local .env file are never used
import { spawn } from 'node:child_process';
import net from 'node:net';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { MongoMemoryServer } from 'mongodb-memory-server-core';
import { SMTPServer } from 'smtp-server';
import PostalMime from 'postal-mime';
import mongoose from 'mongoose';

const HERE = path.dirname(fileURLToPath(import.meta.url));
export const ROOT = path.resolve(HERE, '..', '..');

export const TEST_ADMIN_PASSWORD = 'test-admin-password-do-not-use';
export const TEST_SENDER = 'bookings@stellar.test';
export const TEST_OWNER_INBOX = 'owner@stellar.test';
export const TEST_TIMEZONE = 'America/Toronto';
const MONGO_VERSION = '7.0.14';

export function sleep(ms) {
  return new Promise((resolve) => setTimeout(resolve, ms));
}

export function freePort() {
  return new Promise((resolve, reject) => {
    const srv = net.createServer();
    srv.unref();
    srv.on('error', reject);
    srv.listen(0, '127.0.0.1', () => {
      const { port } = srv.address();
      srv.close(() => resolve(port));
    });
  });
}

// `args`: extra options for the MongoDB program.
export async function startMongo({ args = [] } = {}) {
  const server = await MongoMemoryServer.create({
    binary: { version: MONGO_VERSION },
    instance: { args, launchTimeout: 30000 }, // a busy computer can need more than the usual 10 seconds
  });
  return {
    uri: (dbName = 'appointments_test') => server.getUri(dbName),
    stop: () => server.stop(),
  };
}

// A local SMTP server that accepts everything and keeps parsed messages.
// Any recipient at the domain "bounce.test" is rejected, to simulate a failed delivery.
export async function startMailSink() {
  const messages = [];
  const state = { down: false };
  const server = new SMTPServer({
    disabledCommands: ['STARTTLS'],
    allowInsecureAuth: true,
    authOptional: true,
    disableReverseLookup: true, // no questions to a DNS server outside this computer
    logger: false,
    onAuth(auth, session, callback) {
      callback(null, { user: auth.username || 'anonymous' });
    },
    onConnect(session, callback) {
      if (state.down) return callback(new Error('Mail server unavailable (simulated)'));
      callback();
    },
    onRcptTo(address, session, callback) {
      if (/@bounce\.test$/i.test(address.address)) {
        const err = new Error('Mailbox unavailable (simulated)');
        err.responseCode = 550;
        return callback(err);
      }
      callback();
    },
    onData(stream, session, callback) {
      const chunks = [];
      stream.on('data', (c) => chunks.push(c));
      stream.on('error', callback);
      stream.on('end', () => PostalMime.parse(Buffer.concat(chunks))
        .then((mail) => {
          messages.push({
            from: mail.from?.address || '',
            to: (mail.to || []).map((a) => a.address),
            replyTo: (mail.replyTo || []).map((a) => a.address),
            subject: mail.subject || '',
            html: mail.html || '',
            text: mail.text || '',
            receivedAt: new Date(),
          });
          callback();
        })
        .catch(callback));
    },
  });
  server.on('error', () => {});
  const port = await freePort();
  await new Promise((resolve, reject) => {
    server.once('error', reject);
    server.listen(port, '127.0.0.1', resolve);
  });
  return {
    port,
    messages,
    clear: () => { messages.length = 0; },
    to: (address) => messages.filter((m) => m.to.includes(address.toLowerCase()) || m.to.includes(address)),
    setDown: (down) => { state.down = down; },
    async waitFor(predicate, timeoutMs = 5000) {
      const deadline = Date.now() + timeoutMs;
      for (;;) {
        const found = messages.find(predicate);
        if (found) return found;
        if (Date.now() > deadline) return null;
        await sleep(25);
      }
    },
    stop: () => new Promise((resolve) => server.close(resolve)),
  };
}

// The environment the app under test runs with. NODE_ENV=test makes the app skip the
// local .env file entirely, and every setting it reads is given here.
export function testEnv({ port, mongoUri, smtpPort, extra = {} }) {
  if (!/^mongodb:\/\/127\.0\.0\.1[:/]/.test(mongoUri)) {
    throw new Error(`Refusing to run tests against a non-local database: ${mongoUri.replace(/\/\/.*@/, '//***@')}`);
  }
  const env = {
    PATH: process.env.PATH,
    SystemRoot: process.env.SystemRoot,
    TEMP: process.env.TEMP,
    TMP: process.env.TMP,
    HOME: process.env.HOME,
    USERPROFILE: process.env.USERPROFILE,
    NODE_ENV: 'test',
    PORT: String(port),
    HOST: '127.0.0.1', // never reachable from other devices
    MONGO_URI: mongoUri,
    EMAIL_HOST: '127.0.0.1',
    EMAIL_PORT: String(smtpPort),
    EMAIL_SECURE: 'false',
    EMAIL_USER: TEST_SENDER,
    EMAIL_PASS: 'test-smtp-password',
    CONTACT_EMAIL: TEST_OWNER_INBOX,
    ADMIN_PASSWORD: TEST_ADMIN_PASSWORD,
    TIMEZONE: TEST_TIMEZONE,
    TRUST_PROXY: '',
    SESSION_HOURS: '8',
    LOGIN_MAX_ATTEMPTS: '5',
    LOGIN_WINDOW_MINUTES: '15',
    // High enough that ordinary tests never hit the limits; the limit tests lower them.
    BOOKINGS_PER_HOUR: '100000',
    CONTACT_PER_HOUR: '100000',
    ...extra,
  };
  // Leave out variables this computer does not have, instead of passing the text "undefined".
  return Object.fromEntries(Object.entries(env).filter(([, value]) => value !== undefined));
}

// For tests that import the app's modules directly instead of starting the server:
// puts the same test settings into this process. Call it BEFORE importing any app module
// (use a dynamic import afterwards), because config.js reads the environment when loaded.
export function applyTestEnv({ mongoUri = 'mongodb://127.0.0.1:1/unused', smtpPort = 1, extra = {} } = {}) {
  Object.assign(process.env, testEnv({ port: 0, mongoUri, smtpPort, extra }));
}

// Starts `node server.js` as a child process and waits until it answers HTTP.
export async function startApp({ port, ...options }) {
  if (port) return startAppOn(port, options);
  // Another program can take a free port before the server listens on it. Then try a new one.
  for (let attempt = 1; ; attempt += 1) {
    try {
      return await startAppOn(await freePort(), options);
    } catch (err) {
      if (attempt === 5 || !/is already in use/.test(err.message)) throw err;
    }
  }
}

async function startAppOn(port, { mongoUri, smtpPort, env = {}, echo = false }) {
  const childEnv = testEnv({ port, mongoUri, smtpPort, extra: env });
  const child = spawn(process.execPath, ['server.js'], { cwd: ROOT, env: childEnv, stdio: ['ignore', 'pipe', 'pipe'] });
  const logs = [];
  const keep = (d) => {
    logs.push(d.toString());
    if (echo) process.stdout.write(d);
  };
  child.stdout.on('data', keep);
  child.stderr.on('data', keep);
  let exited = null;
  child.on('exit', (code, signal) => { exited = { code, signal }; });

  const baseUrl = `http://127.0.0.1:${port}`;
  const deadline = Date.now() + 30000;
  for (;;) {
    if (exited) throw new Error(`Server exited before it was ready (code ${exited.code}):\n${logs.join('')}`);
    // Ask only once this server says it is listening: before that, an answer would come
    // from some other program on the same port.
    if (logs.join('').includes('Server running on')) {
      try {
        const res = await fetch(`${baseUrl}/api/health`);
        if (res.status < 500) break;
      } catch { /* try again */ }
    }
    if (Date.now() > deadline) {
      child.kill();
      throw new Error(`Server did not become ready in 30s:\n${logs.join('')}`);
    }
    await sleep(100);
  }

  return {
    baseUrl,
    port,
    logs,
    child,
    exited: () => exited,
    async stop() {
      if (exited) return;
      child.kill();
      const until = Date.now() + 10000; // the server gives work that is under way 8 seconds
      while (!exited && Date.now() < until) await sleep(25);
      if (!exited) child.kill('SIGKILL');
    },
  };
}

// One call that brings up MongoDB + mail sink + app, for the common case.
export async function startStack({ env = {}, dbName } = {}) {
  const mongo = await startMongo();
  let mail;
  let app;
  let db;
  const mongoUri = mongo.uri(dbName);
  try {
    mail = await startMailSink();
    app = await startApp({ mongoUri, smtpPort: mail.port, env });
    db = await mongoose.createConnection(mongoUri).asPromise();
  } catch (err) {
    // Whatever was started would keep the test run alive for ever.
    await app?.stop();
    await mail?.stop();
    await mongo.stop();
    throw err;
  }
  return {
    mongo, mail, app, db, mongoUri,
    baseUrl: app.baseUrl,
    collection: (name) => db.collection(name),
    async restartApp(extraEnv = {}) {
      await this.app.stop();
      this.app = await startApp({ mongoUri, smtpPort: mail.port, env: { ...env, ...extraEnv } });
      this.baseUrl = this.app.baseUrl;
      return this.app;
    },
    async stop() {
      await this.app.stop();
      await db.close();
      await mail.stop();
      await mongo.stop();
    },
  };
}

// A tiny HTTP client that remembers cookies, like a browser tab.
export function client(baseUrl) {
  const jar = new Map();
  async function request(method, urlPath, { json, body, headers = {} } = {}) {
    const h = { ...headers };
    if (jar.size) h.cookie = [...jar].map(([k, v]) => `${k}=${v}`).join('; ');
    let payload = body;
    if (json !== undefined) {
      h['content-type'] = 'application/json';
      payload = JSON.stringify(json);
    }
    const res = await fetch(baseUrl + urlPath, { method, headers: h, body: payload, redirect: 'manual' });
    for (const line of res.headers.getSetCookie?.() || []) {
      const [pair, ...attrs] = line.split(';');
      const eq = pair.indexOf('=');
      const name = pair.slice(0, eq).trim();
      const value = pair.slice(eq + 1).trim();
      const expired = attrs.some((a) => /^\s*max-age=0\s*$/i.test(a)) || value === '';
      if (expired) jar.delete(name); else jar.set(name, value);
    }
    const text = await res.text();
    let data = null;
    try { data = text ? JSON.parse(text) : null; } catch { /* not JSON */ }
    return { status: res.status, ok: res.ok, headers: res.headers, text, data };
  }
  return {
    jar,
    get: (p, o) => request('GET', p, o),
    post: (p, json, o = {}) => request('POST', p, { json, ...o }),
    put: (p, json, o = {}) => request('PUT', p, { json, ...o }),
    del: (p, o) => request('DELETE', p, o),
    request,
    login: (password = TEST_ADMIN_PASSWORD) => request('POST', '/api/login', { json: { password } }),
  };
}

// Dates relative to "now" in the business timezone used by the tests.
export function dateInDays(days, base = new Date()) {
  // en-CA formats as YYYY-MM-DD
  const today = new Intl.DateTimeFormat('en-CA', { timeZone: TEST_TIMEZONE, year: 'numeric', month: '2-digit', day: '2-digit' }).format(base);
  const [y, m, d] = today.split('-').map(Number);
  return new Date(Date.UTC(y, m - 1, d + days)).toISOString().slice(0, 10);
}

// Small deterministic PRNG so simulations are reproducible from a seed.
export function prng(seed) {
  let s = seed >>> 0;
  const next = () => {
    s += 0x6d2b79f5;
    let t = s;
    t = Math.imul(t ^ (t >>> 15), t | 1);
    t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
  return {
    next,
    int: (min, max) => min + Math.floor(next() * (max - min + 1)),
    pick: (arr) => arr[Math.floor(next() * arr.length)],
    chance: (p) => next() < p,
  };
}
