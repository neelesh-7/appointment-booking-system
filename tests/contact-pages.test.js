// The contact form, the small public endpoints (/api/health, /api/config), the static pages
// and what the server does when it is started with missing or broken settings.
//
// Everything runs against the rig in tests/helpers/harness.js: an in-memory MongoDB, local
// catch-all mail servers and the real `node server.js` as a child process. No real database,
// mailbox or outside host is ever contacted, and the local .env file is never read.
import { test, describe, before, after } from 'node:test';
import assert from 'node:assert/strict';
import { spawn } from 'node:child_process';
import fs from 'node:fs';
import http from 'node:http';
import net from 'node:net';
import os from 'node:os';
import path from 'node:path';
import vm from 'node:vm';
import PostalMime from 'postal-mime';
import { SMTPServer } from 'smtp-server';
import {
  ROOT, startStack, startApp, startMailSink, client, applyTestEnv, testEnv, freePort, sleep, dateInDays,
  TEST_ADMIN_PASSWORD, TEST_SENDER, TEST_OWNER_INBOX, TEST_TIMEZONE,
} from './helpers/harness.js';

const DAY_MS = 86400000;
const PUBLIC_DIR = path.join(ROOT, 'public');
// Every page and where its file is kept. The dashboard is not in public/, so that no address
// can reach it without a session.
const PAGE_FILES = {
  'index.html': path.join(PUBLIC_DIR, 'index.html'),
  'login.html': path.join(PUBLIC_DIR, 'login.html'),
  'admin.html': path.join(ROOT, 'views', 'admin.html'),
};
const PAGES = Object.keys(PAGE_FILES);
const UNREACHABLE_DB = 'mongodb://127.0.0.1:1/x';
const DB_PASSWORD_THAT_MUST_NOT_BE_PRINTED = 'Sup3rS3cretDbPw';
const VICTIM = 'victim@elsewhere.test';

// What the specification says the three services are.
const SERVICES = [
  { value: 'Web Design', label: 'Web Design' },
  { value: 'Development', label: 'Development' },
  { value: 'SEO', label: 'SEO & Analytics' },
];
const NAME_MAX = 100;
const EMAIL_MAX = 254;
const MESSAGE_MAX = 2000;

// ---------------------------------------------------------------------------------------
// Fixtures (started once in before(), stopped in after())
// ---------------------------------------------------------------------------------------
let stack; // everything configured: the common case
let noEmail; // the same app started with EMAIL_HOST: ''
let limited; // CONTACT_PER_HOUR=2
let farZone; // another business timezone, CONTACT_PER_HOUR=1
let farZoneName;
let wire; // an app whose mail server records exactly what was sent on the wire
let wireSink;
let stalled; // an app whose mail server, and later its database, accepts connections and then says nothing
let blackHole;
let stalledContact; // requests sent to `stalled` in before(), awaited in their tests
let stalledDatabase;
let outageMail; // a mail server of their own for the next two, because they send while other tests count emails
let outage; // an app whose database is cut off in before() and stays away
let recovery; // the same for another app, whose database then comes back (awaited in its test)
let unreachableDb; // `node server.js` pointed at a database that is not there (started in before())
let unreachableDbWithPassword;
let appConfig; // config.js imported into this process (with the test settings applied first)
const ownServers = new Set();
let ownDbCounter = 0;

// Everything with a stop() that is started below is listed here the moment it exists, so
// after() can stop it even when before() fails half-way. Anything left listening would keep
// this process (and with it the whole test run) alive for ever.
const running = [];
const track = (thing) => { running.push(thing); return thing; };

process.on('exit', () => {
  for (const server of ownServers) server.child.kill();
});

// The last resort, so that this file always ends by itself: the timers do not keep the process
// alive, they only fire when something else does, and then the run ends as a failure that says why.
function endBySelf(ms, why) {
  setTimeout(() => {
    console.error(`contact-pages.test.js: ${why}. Still open: ${process.getActiveResourcesInfo().join(', ')}`);
    process.exit(1);
  }, ms).unref();
}
endBySelf(240000, 'still running after four minutes');

// ---------------------------------------------------------------------------------------
// Small helpers
// ---------------------------------------------------------------------------------------
const contentType = (res) => res.headers.get('content-type') || '';
const normalizeNewlines = (text) => text.replace(/\r\n/g, '\n');

function addDays(dateStr, days) {
  const [y, m, d] = dateStr.split('-').map(Number);
  return new Date(Date.UTC(y, m - 1, d + days)).toISOString().slice(0, 10);
}

function todayIn(timeZone, at = new Date()) {
  return new Intl.DateTimeFormat('en-CA', { timeZone, year: 'numeric', month: '2-digit', day: '2-digit' }).format(at);
}

// A timezone whose calendar date differs from the test timezone's right now, so that
// "today in the business timezone" can be told apart from "today on this computer".
function pickFarZone(now = new Date()) {
  const here = todayIn(TEST_TIMEZONE, now);
  return ['Pacific/Kiritimati', 'Pacific/Pago_Pago'].find((zone) => todayIn(zone, now) !== here) ?? 'Pacific/Kiritimati';
}

const TIMED_OUT = Symbol('timed out');
function withTimeout(promise, ms) {
  let timer;
  const timeout = new Promise((resolve) => { timer = setTimeout(() => resolve(TIMED_OUT), ms); });
  return Promise.race([promise, timeout]).finally(() => clearTimeout(timer));
}

async function timed(fn) {
  const startedAt = Date.now();
  try {
    return { result: await fn(), ms: Date.now() - startedAt };
  } catch (error) {
    return { error, ms: Date.now() - startedAt };
  }
}

function decodeEntities(text) {
  const named = { amp: '&', lt: '<', gt: '>', quot: '"', apos: "'", nbsp: '\u00a0', copy: '\u00a9' };
  return text.replace(/&(#x[0-9a-f]+|#\d+|[a-z]+);/gi, (whole, code) => {
    if (code[0] === '#') {
      const n = code[1].toLowerCase() === 'x' ? Number.parseInt(code.slice(2), 16) : Number.parseInt(code.slice(1), 10);
      return String.fromCodePoint(n);
    }
    return named[code.toLowerCase()] ?? whole;
  });
}

// What a person reading the HTML email would see: markup removed, entities decoded.
const renderedText = (html) => normalizeNewlines(decodeEntities(html.replace(/<[^>]*>/g, '')));

function assertNoInternals(text, label = 'response') {
  assert.doesNotMatch(text, /\n\s+at\s|\(.*:\d+:\d+\)|node_modules|file:\/\//, `${label} must not contain a stack trace`);
  assert.doesNotMatch(text, /\b[\w-]+\.js:\d+/, `${label} must not mention source files`);
  for (const root of [ROOT, ROOT.replaceAll('\\', '/'), ROOT.replaceAll('\\', '\\\\')]) {
    assert.ok(!text.includes(root), `${label} must not contain a file path`);
  }
}

function assertJsonError(res, status, label = 'response') {
  assert.equal(res.status, status, `${label}: expected HTTP ${status}, got ${res.status} ${res.text.slice(0, 200)}`);
  assert.match(contentType(res), /^application\/json\b/, `${label}: errors are JSON`);
  assert.ok(res.data && typeof res.data === 'object' && !Array.isArray(res.data), `${label}: body is a JSON object`);
  assert.equal(typeof res.data.error, 'string', `${label}: has an "error" message`);
  assert.ok(res.data.error.trim().length > 0, `${label}: the error message is not empty`);
  assert.notEqual(res.data.success, true, `${label}: an error must not say success`);
  assertNoInternals(res.text, label);
}

function cspDirectives(res) {
  const directives = {};
  for (const part of (res.headers.get('content-security-policy') || '').split(';')) {
    const [name, ...values] = part.trim().split(/\s+/);
    if (name) directives[name.toLowerCase()] = values;
  }
  return directives;
}

function assertSecurityHeaders(res, label) {
  const csp = cspDirectives(res);
  const scriptSources = csp['script-src'] ?? csp['default-src'];
  assert.ok(scriptSources, `${label}: Content-Security-Policy must restrict scripts`);
  assert.ok(!scriptSources.includes("'unsafe-inline'"), `${label}: scripts must not be allowed 'unsafe-inline'`);
  assert.equal(res.headers.get('x-content-type-options'), 'nosniff', `${label}: X-Content-Type-Options`);
  assert.equal((res.headers.get('x-frame-options') || '').toUpperCase(), 'DENY', `${label}: X-Frame-Options`);
  assert.ok((res.headers.get('referrer-policy') || '').trim(), `${label}: Referrer-Policy`);
  assert.equal(res.headers.get('x-powered-by'), null, `${label}: no X-Powered-By`);
  assert.equal(res.headers.get('access-control-allow-origin'), null, `${label}: no Access-Control-Allow-Origin`);
}

// A request whose path is sent exactly as written (fetch() would tidy up "..", "%2e" and "//").
function rawRequest(baseUrl, rawPath, { method = 'GET', headers = {}, json } = {}) {
  return new Promise((resolve, reject) => {
    const { hostname, port } = new URL(baseUrl);
    const body = json === undefined ? undefined : JSON.stringify(json);
    const allHeaders = body === undefined ? headers : { 'content-type': 'application/json', 'content-length': Buffer.byteLength(body), ...headers };
    const req = http.request({ host: hostname.replace(/^\[|\]$/g, ''), port, path: rawPath, method, headers: allHeaders, agent: false }, (res) => {
      const chunks = [];
      res.on('data', (chunk) => chunks.push(chunk));
      res.on('end', () => resolve({ status: res.statusCode, headers: res.headers, body: Buffer.concat(chunks).toString('utf8') }));
    });
    req.on('error', reject);
    req.end(body);
  });
}

// The same answer in the shape client() gives, for the shared checks above.
async function rawApiRequest(baseUrl, rawPath, options) {
  const res = await rawRequest(baseUrl, rawPath, options);
  let data = null;
  try { data = JSON.parse(res.body); } catch { /* not JSON */ }
  const headers = new Headers();
  for (const [name, value] of Object.entries(res.headers)) headers.set(name, String(value));
  return { status: res.status, headers, text: res.body, data };
}

// "Host: port" answered, refused the connection, or did neither.
function canConnect(host, port) {
  return new Promise((resolve) => {
    const socket = net.connect({ host, port });
    socket.setTimeout(3000);
    const done = (answer) => { socket.destroy(); resolve(answer); };
    socket.once('connect', () => done(true));
    socket.once('timeout', () => done(false));
    socket.once('error', () => done(false));
  });
}

// Resolves with the port. (An SMTPServer has no address() of its own: it wraps a net.Server.)
function listen(server, ...args) {
  return new Promise((resolve, reject) => {
    server.once('error', reject);
    server.listen(...args, () => {
      server.removeListener('error', reject);
      resolve((server.server ?? server).address().port);
    });
  });
}

// --- Mail servers the rig does not have --------------------------------------------------

// Like the rig's mail sink, but it keeps the SMTP envelope (who the message was really
// delivered to, Bcc included) and the raw message, and each SMTP step can be made to fail.
async function startWireSink() {
  const received = [];
  const fail = { auth: false, mailFrom: false, rcptTo: false, data: false };
  const refuse = (code, text) => Object.assign(new Error(text), { responseCode: code });
  const server = new SMTPServer({
    disabledCommands: ['STARTTLS'],
    allowInsecureAuth: true,
    authOptional: true,
    disableReverseLookup: true,
    logger: false,
    closeTimeout: 500,
    onAuth(auth, session, callback) {
      if (fail.auth) return callback(refuse(535, 'Authentication refused (simulated)'));
      callback(null, { user: auth.username || 'anonymous' });
    },
    onMailFrom(address, session, callback) {
      callback(fail.mailFrom ? refuse(550, 'Sender refused (simulated)') : undefined);
    },
    onRcptTo(address, session, callback) {
      callback(fail.rcptTo ? refuse(550, 'Mailbox unavailable (simulated)') : undefined);
    },
    onData(stream, session, callback) {
      const chunks = [];
      stream.on('data', (chunk) => chunks.push(chunk));
      stream.on('error', callback);
      stream.on('end', () => {
        if (fail.data) return callback(refuse(554, 'Message rejected (simulated)'));
        received.push({
          mailFrom: session.envelope.mailFrom ? session.envelope.mailFrom.address : '',
          rcptTo: session.envelope.rcptTo.map((r) => r.address),
          raw: Buffer.concat(chunks).toString('utf8'),
        });
        callback();
      });
    },
  });
  server.on('error', () => {});
  const port = await freePort();
  await listen(server, port, '127.0.0.1');
  let stopped = false;
  return {
    port,
    received,
    fail,
    clear: () => { received.length = 0; },
    stop() {
      if (stopped) return Promise.resolve();
      stopped = true;
      return new Promise((resolve) => server.close(() => resolve()));
    },
  };
}

// Header lines of a raw message, unfolded: [{ name, value }]
function wireHeaders(raw) {
  const head = raw.split(/\r?\n\r?\n/)[0];
  return head.replace(/\r?\n[ \t]+/g, ' ').split(/\r?\n/).map((line) => {
    const colon = line.indexOf(':');
    return { line, name: colon === -1 ? '' : line.slice(0, colon).trim().toLowerCase(), value: line.slice(colon + 1).trim() };
  });
}

// A TCP server that accepts connections and never sends a byte: a mail server that hangs.
async function startBlackHole() {
  const sockets = new Set();
  const server = net.createServer((socket) => {
    sockets.add(socket);
    socket.on('error', () => {});
    socket.on('close', () => sockets.delete(socket));
  });
  const port = await freePort();
  await listen(server, port, '127.0.0.1');
  return {
    port,
    stop: () => new Promise((resolve) => {
      for (const socket of sockets) socket.destroy();
      server.close(() => resolve());
    }),
  };
}

// A plain TCP relay in front of the test database, so the database can "go away" for one app:
//   cut()     connections are closed and new ones refused, as when the database is stopped
//   restore() it is back at the same address
//   freeze()  connections stay open but nothing gets through, as when the network drops packets
async function startDatabaseRelay(mongoUri) {
  const uri = new URL(mongoUri);
  const database = { host: uri.hostname, port: Number(uri.port) };
  const sockets = new Set();
  let frozen = false;
  const server = net.createServer((incoming) => {
    const outgoing = net.connect(database);
    for (const [from, to] of [[incoming, outgoing], [outgoing, incoming]]) {
      sockets.add(from);
      from.on('error', () => {});
      from.on('data', (chunk) => { if (!frozen) to.write(chunk); });
      from.on('close', () => { sockets.delete(from); to.destroy(); });
    }
  });
  const port = await listen(server, 0, '127.0.0.1');
  uri.port = String(port);
  const cut = () => new Promise((resolve) => {
    if (!server.listening) return resolve();
    server.close(() => resolve());
    for (const socket of sockets) socket.destroy();
  });
  return { uri: uri.href, cut, restore: () => listen(server, port, '127.0.0.1'), freeze: () => { frozen = true; }, stop: cut };
}

// --- Starting `node server.js` ourselves (for the startup tests) --------------------------

// The environment is always built by the rig's testEnv(): NODE_ENV=test, so the app never
// reads a local .env file, and every address in it is on this machine.
async function ownEnv({ port, mongoUri, extra } = {}) {
  ownDbCounter += 1;
  return testEnv({
    port: port ?? await freePort(),
    mongoUri: mongoUri ?? stack.mongo.uri(`cp_own_${ownDbCounter}`),
    smtpPort: stack.mail.port,
    extra,
  });
}

function spawnOwnServer(env) {
  assert.equal(env.NODE_ENV, 'test', 'a test server must never load the local .env file');
  assert.ok(env.HOST, 'a test server listens on one address of this computer, never on the network');
  const startedAt = Date.now();
  const child = spawn(process.execPath, ['server.js'], { cwd: ROOT, env, stdio: ['ignore', 'pipe', 'pipe'] });
  child.stdout.setEncoding('utf8');
  child.stderr.setEncoding('utf8');
  const server = {
    child,
    baseUrl: `http://${net.isIPv6(env.HOST) ? `[${env.HOST}]` : env.HOST}:${env.PORT}`,
    stdout: '',
    stderr: '',
    exit: null,
    output: () => server.stdout + server.stderr,
  };
  child.stdout.on('data', (text) => { server.stdout += text; });
  child.stderr.on('data', (text) => { server.stderr += text; });
  const closed = new Promise((resolve) => {
    child.once('close', (code, signal) => {
      server.exit = { code, signal, ms: Date.now() - startedAt };
      ownServers.delete(server);
      resolve(server.exit);
    });
  });
  ownServers.add(server);

  // Resolves with { code, signal, ms }. A server still running after timeoutMs is killed and
  // reported with timedOut: true.
  server.waitForExit = async (timeoutMs) => {
    const result = await withTimeout(closed, timeoutMs);
    if (result !== TIMED_OUT) return result;
    child.kill();
    await closed;
    return { ...server.exit, timedOut: true };
  };
  server.waitUntilReady = async (timeoutMs = 30000) => {
    const deadline = Date.now() + timeoutMs;
    while (!server.exit && Date.now() < deadline) {
      try {
        const res = await fetch(`${server.baseUrl}/api/health`);
        await res.arrayBuffer();
        if (res.status === 200) return true;
      } catch { /* not listening yet */ }
      await sleep(100);
    }
    return false;
  };
  server.stop = async () => {
    if (server.exit) return;
    child.kill();
    await withTimeout(closed, 5000);
  };
  return server;
}

// Starts a server that is expected to come up. Another program can grab the free port
// between choosing it and using it, so that one (rare) case is retried.
async function startOwnServer(makeEnv) {
  for (let attempt = 1; ; attempt += 1) {
    const server = spawnOwnServer(await makeEnv());
    const ready = await server.waitUntilReady();
    const lostPortRace = !ready && server.exit && /already in use/i.test(server.output());
    if (!lostPortRace || attempt === 3) return { server, ready };
  }
}

function assertStartupFailure(server, exit, label) {
  assert.notEqual(exit.timedOut, true, `${label}: the server was still running and had to be killed\n${server.output()}`);
  assert.equal(exit.code, 1, `${label}: exit code\n${server.output()}`);
  assert.doesNotMatch(server.stdout, /Server running/, `${label}: must never announce that it is running`);
  assert.doesNotMatch(server.output(), /\n\s+at\s.+:\d+:\d+/, `${label}: a clear message, not a stack trace`);
}

// --- Reading the pages in public/ ---------------------------------------------------------

const readPublic = (name) => fs.readFileSync(path.join(PUBLIC_DIR, name), 'utf8');
const readPage = (name) => fs.readFileSync(PAGE_FILES[name], 'utf8');
const isExternal = (url) => /^(?:[a-z][a-z0-9+.-]*:)?\/\//i.test(url);
const localName = (url) => url.replace(/[?#].*$/, '').replace(/^\.?\//, '');

function attributesOf(source) {
  const attrs = {};
  const re = /([^\s"'<>/=]+)(?:\s*=\s*(?:"([^"]*)"|'([^']*)'|([^\s"'=<>`]+)))?/g;
  for (const m of source.matchAll(re)) attrs[m[1].toLowerCase()] = m[2] ?? m[3] ?? m[4] ?? '';
  return attrs;
}

// Every start tag: [{ name, attrs }]
function tagsOf(html) {
  const re = /<([a-zA-Z][a-zA-Z0-9-]*)((?:"[^"]*"|'[^']*'|[^'">])*)>/g;
  return [...html.matchAll(re)].map((m) => ({ name: m[1].toLowerCase(), attrs: attributesOf(m[2]), raw: m[0] }));
}

// Every <tag ...>body</tag>: [{ attrs, body }]
function elementsOf(html, tag) {
  const re = new RegExp(`<${tag}\\b((?:"[^"]*"|'[^']*'|[^'">])*)>([\\s\\S]*?)</${tag}\\s*>`, 'gi');
  return [...html.matchAll(re)].map((m) => ({ attrs: attributesOf(m[1]), body: m[2] }));
}

const FORM_CONTROLS = ['input', 'select', 'textarea'];

function loadPage(file) {
  const source = readPage(file);
  const html = source.replace(/<!--[\s\S]*?-->/g, '');
  const tags = tagsOf(html);
  const scripts = elementsOf(html, 'script');
  return {
    file,
    source,
    html,
    tags,
    scripts,
    ids: tags.filter((t) => Object.hasOwn(t.attrs, 'id')).map((t) => t.attrs.id),
    classes: new Set(tags.flatMap((t) => (t.attrs.class || '').split(/\s+/).filter(Boolean))),
    stylesheets: tags.filter((t) => t.name === 'link' && /\bstylesheet\b/i.test(t.attrs.rel || '')),
    localScripts: scripts.filter((s) => s.attrs.src && !isExternal(s.attrs.src)).map((s) => localName(s.attrs.src)),
    forms: elementsOf(html, 'form').map((form) => ({
      id: form.attrs.id,
      controlNames: tagsOf(form.body).filter((t) => [...FORM_CONTROLS, 'button'].includes(t.name) && t.attrs.name).map((t) => t.attrs.name),
    })),
    selects: elementsOf(html, 'select').map((select) => ({
      id: select.attrs.id,
      options: elementsOf(select.body, 'option').map((o) => ({ value: o.attrs.value ?? '', label: decodeEntities(o.body).trim() })),
    })),
  };
}

const pages = Object.fromEntries(PAGES.map((file) => [file, loadPage(file)]));
const publicScripts = fs.readdirSync(PUBLIC_DIR).filter((f) => f.endsWith('.js')).sort();
const pagesLoading = (script) => PAGES.filter((file) => pages[file].localScripts.includes(script));

// A script without its comments, for tests about what it really uses.
const codeOf = (js) => js.replace(/\/\*[\s\S]*?\*\//g, '').replace(/(^|[^:'"`\\])\/\/.*$/gm, '$1');

// The string selectors a script hands to querySelector / querySelectorAll.
function selectorsUsedBy(js) {
  return [...js.matchAll(/querySelector(?:All)?\(\s*(['"`])((?:(?!\1)[^\\])*)\1\s*\)/g)]
    .map((m) => m[2].replace(/\[[^\]]*\]/g, ''));
}

function idsUsedBy(js) {
  const ids = new Set();
  for (const m of js.matchAll(/getElementById\(\s*(['"`])([^'"`$]+)\1\s*\)/g)) ids.add(m[2]);
  for (const selector of selectorsUsedBy(js)) {
    for (const m of selector.matchAll(/#([A-Za-z_][\w-]*)/g)) ids.add(m[1]);
  }
  return [...ids];
}

function classesUsedBy(js) {
  const classes = new Set();
  for (const selector of selectorsUsedBy(js)) {
    for (const m of selector.matchAll(/\.([A-Za-z_][\w-]*)/g)) classes.add(m[1]);
  }
  return [...classes];
}

// Runs public/shared.js the way a browser would, with just enough of a page around it.
function loadSharedJs() {
  const sandbox = {
    document: { body: { dataset: {}, classList: { toggle() {} } } },
    localStorage: { getItem: () => null, setItem() {} },
    fetch: async () => { throw new Error('no network in this test'); },
  };
  sandbox.window = sandbox;
  vm.createContext(sandbox);
  vm.runInContext(readPublic('shared.js'), sandbox, { filename: 'shared.js' });
  return sandbox.App;
}

// --- Taking the database away from an app that startBehindRelay() started -----------------

// "A request waits at most about 10 seconds in total", with a margin for a busy computer.
const DATABASE_WAIT_MS = 15000;

async function healthBecomes(app, status, withinMs) {
  const deadline = Date.now() + withinMs;
  for (;;) {
    const res = await client(app.baseUrl).get('/api/health');
    if (res.status === status) return res;
    assert.ok(Date.now() < deadline, `/api/health still answers ${res.status} instead of ${status} after ${withinMs} ms`);
    await sleep(50);
  }
}

// Logs in, makes one booking, then cuts the database off.
async function goOffline(app) {
  app.admin = client(app.baseUrl);
  assert.equal((await app.admin.login()).status, 200);
  app.kept = { name: 'Before Outage', email: 'before-outage@example.test', service: 'SEO', date: dateInDays(9), time: '09:00' };
  const booked = await app.admin.post('/api/appointments', app.kept);
  assert.equal(booked.status, 201, booked.text);
  app.keptId = booked.data.appointmentId;
  await app.relay.cut();
  app.healthWhenDown = await healthBecomes(app, 503, 15000);
}

async function comeBack(app) {
  await goOffline(app);
  const during = await client(app.baseUrl).post('/api/appointments', { ...app.kept, email: 'during-outage@example.test', time: '15:00' });
  await app.relay.restore();
  const health = await healthBecomes(app, 200, 45000);
  const list = await app.admin.get('/api/appointments');
  const booked = await client(app.baseUrl).post('/api/appointments', { ...app.kept, email: 'after-outage@example.test', time: '11:00' });
  return { app, during, health, list, booked };
}

// ---------------------------------------------------------------------------------------
// Start / stop
// ---------------------------------------------------------------------------------------
before(async () => {
  // In-process pieces first: the test settings must be in place before config.js is loaded.
  applyTestEnv();
  appConfig = await import('../config.js');

  stack = track(await startStack());

  // These take about ten seconds to give up, so they run in the background from the start.
  unreachableDb = spawnOwnServer(await ownEnv({ mongoUri: UNREACHABLE_DB }));
  unreachableDb.result = unreachableDb.waitForExit(40000);
  const withPassword = await ownEnv({ mongoUri: UNREACHABLE_DB });
  withPassword.MONGO_URI = `mongodb://appuser:${DB_PASSWORD_THAT_MUST_NOT_BE_PRINTED}@127.0.0.1:1/x`;
  unreachableDbWithPassword = spawnOwnServer(withPassword);
  unreachableDbWithPassword.result = unreachableDbWithPassword.waitForExit(40000);

  wireSink = track(await startWireSink());
  blackHole = track(await startBlackHole());
  outageMail = track(await startMailSink());
  farZoneName = pickFarZone();

  const start = async (db, smtpPort, env) => track(await startApp({ mongoUri: stack.mongo.uri(db), smtpPort, env }));
  const startBehindRelay = async (db, smtpPort) => {
    const relay = track(await startDatabaseRelay(stack.mongo.uri(db)));
    return Object.assign(track(await startApp({ mongoUri: relay.uri, smtpPort })), { relay });
  };
  const started = await Promise.allSettled([
    start('cp_noemail', stack.mail.port, { EMAIL_HOST: '' }),
    start('cp_limited', stack.mail.port, { CONTACT_PER_HOUR: '2' }),
    start('cp_farzone', stack.mail.port, { TIMEZONE: farZoneName, CONTACT_PER_HOUR: '1' }),
    start('cp_wire', wireSink.port, {}),
    startBehindRelay('cp_stalled', blackHole.port),
    startBehindRelay('cp_outage', outageMail.port),
    startBehindRelay('cp_recovery', outageMail.port),
  ]);
  const failed = started.find((s) => s.status === 'rejected');
  if (failed) throw failed.reason;
  let recovering;
  [noEmail, limited, farZone, wire, stalled, outage, recovering] = started.map((s) => s.value);

  stalledContact = timed(() => client(stalled.baseUrl).post('/api/contact', {
    name: 'Patient Visitor', email: 'patient@example.test', message: 'Is anybody there?',
  }));
  stalled.relay.freeze();
  stalledDatabase = Promise.all([
    ['GET', '/api/public-appointments'],
    ['POST', '/api/appointments', { name: 'Patient Visitor', email: 'patient@example.test', service: 'SEO', date: dateInDays(8), time: '10:00' }],
    ['POST', '/api/login', { password: TEST_ADMIN_PASSWORD }],
  ].map(async ([method, url, json]) => ({
    label: `${method} ${url}`,
    outcome: await withTimeout(timed(() => client(stalled.baseUrl).request(method, url, json ? { json } : {})), DATABASE_WAIT_MS),
  })));

  await goOffline(outage);
  recovery = comeBack(recovering).then((result) => ({ result }), (error) => ({ error }));
}, { timeout: 90000 });

after(async () => {
  endBySelf(20000, 'something is still open 20 seconds after the clean-up began');
  await Promise.allSettled([...ownServers].map((server) => server.stop()));
  // The stack was started first and holds the database the others use, so it goes last.
  const [first, ...others] = running;
  await Promise.allSettled(others.map((thing) => thing.stop()));
  await first?.stop();
});

// =======================================================================================
// Contact form
// =======================================================================================
describe('contact form: a valid message', () => {
  test('answers 200 {success:true} and emails the message once, to the owner inbox, with Reply-To set to the visitor', async () => {
    stack.mail.clear();
    const appointmentsBefore = await stack.collection('appointments').countDocuments({});
    const logsBefore = await stack.collection('logs').countDocuments({});
    const body = { name: 'Jane Visitor', email: 'jane.visitor@example.test', message: 'Hello, I would like a quote for a new website.' };

    const res = await client(stack.baseUrl).post('/api/contact', body);
    assert.equal(res.status, 200, res.text);
    assert.match(contentType(res), /^application\/json\b/);
    assert.deepEqual(res.data, { success: true });
    assert.deepEqual(res.headers.getSetCookie(), [], 'sending a message does not set cookies');
    assertSecurityHeaders(res, 'POST /api/contact');

    const mail = await stack.mail.waitFor((m) => m.replyTo.includes(body.email));
    assert.ok(mail, 'the message was delivered');
    assert.deepEqual(mail.to, [TEST_OWNER_INBOX], 'delivered to the owner inbox only');
    assert.deepEqual(mail.replyTo, [body.email], 'Reply-To is the visitor');
    assert.equal(mail.from, TEST_SENDER, 'sent from the configured mailbox');
    assert.ok(mail.subject.includes(body.name), `subject names the visitor: ${mail.subject}`);
    assert.ok(mail.text.includes(body.message), 'plain-text part contains the message');
    assert.ok(mail.html.includes(body.message), 'HTML part contains the message');
    assert.ok(mail.text.includes(body.email) || mail.html.includes(body.email), 'the owner can see who wrote');

    await sleep(150);
    assert.equal(stack.mail.messages.length, 1, 'exactly one email is sent');
    assert.deepEqual(stack.mail.to(body.email), [], 'nothing is sent to the visitor');
    assert.equal(await stack.collection('appointments').countDocuments({}), appointmentsBefore, 'a message is not an appointment');
    assert.equal(await stack.collection('logs').countDocuments({}), logsBefore, 'a message is not logged as a booking');
  });

  test('the HTML part shows exactly what was typed: markup in the name and message is escaped', async () => {
    stack.mail.clear();
    const body = {
      name: '<b>Bold</b> & "Co" <img src=x onerror=alert(1)>',
      email: 'escape.me@example.test',
      message: '<script>alert("x")</script>\n<img src=x onerror=alert(1)> & \'single\' "double"\n</p><h1>big</h1>\nTom &amp; Jerry &lt;3',
    };
    const res = await client(stack.baseUrl).post('/api/contact', body);
    assert.equal(res.status, 200, res.text);
    const mail = await stack.mail.waitFor((m) => m.replyTo.includes(body.email));
    assert.ok(mail, 'the message was delivered');

    assert.doesNotMatch(mail.html, /<script/i, 'no <script> element from the visitor');
    assert.doesNotMatch(mail.html, /<img/i, 'no <img> element from the visitor');
    assert.doesNotMatch(mail.html, /<h1/i, 'no <h1> element from the visitor');
    assert.doesNotMatch(mail.html, /<b>Bold/i, 'no <b> element from the visitor');
    assert.doesNotMatch(mail.html, /onerror=alert\(1\)>/, 'no live event handler');
    assert.ok(mail.html.includes('&lt;script&gt;'), 'angle brackets are written as entities');
    assert.ok(mail.html.includes('&lt;b&gt;Bold&lt;/b&gt; &amp; '), 'the name is escaped too');
    assert.ok(mail.html.includes('Tom &amp;amp; Jerry &amp;lt;3'), 'text that already looks like an entity is escaped again');

    const seen = renderedText(mail.html);
    assert.ok(seen.includes(body.message), `the rendered HTML shows the message as typed:\n${seen}`);
    assert.ok(seen.includes(body.name), 'the rendered HTML shows the name as typed');
    assert.ok(normalizeNewlines(mail.text).includes(body.message), 'the plain-text part carries the message unchanged');
    assert.ok(mail.subject.includes(body.name), 'the subject carries the name unchanged');
    assert.deepEqual(mail.replyTo, [body.email]);
  });

  test('line breaks, lone dots, very long lines and non-English text arrive unchanged', async () => {
    stack.mail.clear();
    const body = {
      name: 'Zoë Müller 张伟',
      email: 'multiline@example.test',
      message: [
        'First line',
        '',
        '.',
        '..two dots',
        'L'.repeat(1200),
        'Tab\there, accents: çàé ñ ü, CJK: 预约, emoji: 🚀✅',
        '-- ',
        'Last line',
      ].join('\n'),
    };
    const res = await client(stack.baseUrl).post('/api/contact', body);
    assert.equal(res.status, 200, res.text);
    const mail = await stack.mail.waitFor((m) => m.replyTo.includes(body.email));
    assert.ok(mail, 'the message was delivered');
    assert.ok(normalizeNewlines(mail.text).includes(body.message), 'plain text is complete and unchanged');
    assert.ok(renderedText(mail.html).includes(body.message), 'HTML is complete and unchanged');
    assert.ok(mail.subject.includes(body.name), `subject: ${mail.subject}`);
  });

  test('Windows line breaks (CRLF) in a message are accepted', async () => {
    stack.mail.clear();
    const body = { name: 'Carrie Return', email: 'crlf@example.test', message: 'one\r\ntwo\r\n\r\nfour' };
    const res = await client(stack.baseUrl).post('/api/contact', body);
    assert.equal(res.status, 200, res.text);
    const mail = await stack.mail.waitFor((m) => m.replyTo.includes(body.email));
    assert.ok(mail, 'the message was delivered');
    assert.ok(normalizeNewlines(mail.text).includes('one\ntwo\n\nfour'), JSON.stringify(mail.text));
  });

  test('spaces around the name are removed and runs of spaces inside it are collapsed', async () => {
    stack.mail.clear();
    const body = { name: '   Anna    Maria   Smith  ', email: 'spaces@example.test', message: 'Hello' };
    const res = await client(stack.baseUrl).post('/api/contact', body);
    assert.equal(res.status, 200, res.text);
    const mail = await stack.mail.waitFor((m) => m.replyTo.includes(body.email));
    assert.ok(mail, 'the message was delivered');
    assert.ok(mail.subject.includes('Anna Maria Smith'), `subject: ${JSON.stringify(mail.subject)}`);
    assert.doesNotMatch(mail.subject, /\s{2,}/, 'no runs of spaces in the subject');
  });

  test('spaces around the email address never break the Reply-To', async () => {
    stack.mail.clear();
    const res = await client(stack.baseUrl).post('/api/contact', { name: 'Padded', email: '  padded@example.test  ', message: 'Hello' });
    assert.ok(res.status === 200 || res.status === 400, `expected 200 or 400, got ${res.status}`);
    if (res.status === 200) {
      const mail = await stack.mail.waitFor((m) => m.subject.includes('Padded'));
      assert.ok(mail, 'the message was delivered');
      assert.deepEqual(mail.replyTo, ['padded@example.test']);
    } else {
      assert.equal(stack.mail.messages.length, 0);
    }
  });

  const longEmail = `${'a'.repeat(64)}@${'b'.repeat(61)}.${'c'.repeat(61)}.${'d'.repeat(60)}.test`;
  const longMessage = `${'The quick brown fox jumps over the lazy dog. '.repeat(50).slice(0, MESSAGE_MAX - 1)}!`;
  const ACCEPTED = [
    ['a one-character name', { name: 'A', email: 'edge-1@example.test' }],
    [`a name of exactly ${NAME_MAX} characters`, { name: 'N'.repeat(NAME_MAX), email: 'edge-2@example.test' }],
    [`a name of ${NAME_MAX} characters with spaces around it`, { name: `  ${'M'.repeat(NAME_MAX)}  `, email: 'edge-3@example.test' }],
    ['a one-character message', { message: '?', email: 'edge-4@example.test' }],
    [`a message of exactly ${MESSAGE_MAX} characters`, { message: longMessage, email: 'edge-5@example.test' }],
    [`an email address of exactly ${EMAIL_MAX} characters`, { email: longEmail }],
    ['an address with dots, a plus tag and a subdomain', { email: 'first.last+tag@mail.example.co.test' }],
    ['a name written with a zero-width non-joiner, as Persian needs', { name: 'علی\u200cرضا', email: 'edge-7@example.test' }],
    ['an apostrophe and a hyphen in the name', { name: "Séamus O'Brien-Smith", email: 'edge-6@example.test' }],
  ];
  assert.equal(longEmail.length, EMAIL_MAX);
  assert.equal(longMessage.length, MESSAGE_MAX);

  for (const [label, overrides] of ACCEPTED) {
    test(`accepts ${label}`, async () => {
      stack.mail.clear();
      const body = { name: 'Edge Case', email: 'edge@example.test', message: 'A boundary value.', ...overrides };
      const res = await client(stack.baseUrl).post('/api/contact', body);
      assert.equal(res.status, 200, res.text.slice(0, 300));
      assert.deepEqual(res.data, { success: true });
      const mail = await stack.mail.waitFor((m) => m.replyTo.includes(body.email));
      assert.ok(mail, 'the message was delivered');
      assert.deepEqual(mail.to, [TEST_OWNER_INBOX]);
      assert.deepEqual(mail.replyTo, [body.email]);
      assert.ok(mail.subject.includes(body.name.trim()), `subject: ${mail.subject}`);
      assert.ok(normalizeNewlines(mail.text).includes(body.message), 'the whole message arrived');
      assert.equal(stack.mail.messages.length, 1);
    });
  }

  test('fifteen visitors writing at the same moment each get their own correct email', async () => {
    stack.mail.clear();
    const visitors = Array.from({ length: 15 }, (_, i) => ({
      name: `Crowd Member ${i}`, email: `crowd-${i}@example.test`, message: `Message body number ${i} from the crowd.`,
    }));
    const responses = await Promise.all(visitors.map((v) => client(stack.baseUrl).post('/api/contact', v)));
    for (const [i, res] of responses.entries()) assert.equal(res.status, 200, `visitor ${i}: ${res.text}`);
    await stack.mail.waitFor(() => stack.mail.messages.length >= visitors.length);
    assert.equal(stack.mail.messages.length, visitors.length, 'one email per message');
    for (const v of visitors) {
      const mine = stack.mail.messages.filter((m) => m.replyTo.includes(v.email));
      assert.equal(mine.length, 1, `one email for ${v.email}`);
      assert.deepEqual(mine[0].to, [TEST_OWNER_INBOX]);
      assert.ok(mine[0].subject.includes(v.name), 'the right name');
      assert.ok(mine[0].text.includes(v.message), 'the right message');
    }
  });
});

describe('contact form: invalid input is refused with 400 and nothing is sent', () => {
  const MISSING = Symbol('missing');
  const ALL = ['email', 'message', 'name'];
  const tooLongEmail = `${'a'.repeat(64)}@${'b'.repeat(61)}.${'c'.repeat(61)}.${'d'.repeat(61)}.test`;
  assert.equal(tooLongEmail.length, EMAIL_MAX + 1);

  const REJECTED = [
    // --- name ---
    ['name missing', { name: MISSING }, ['name']],
    ['name empty', { name: '' }, ['name']],
    ['name made of spaces', { name: '     ' }, ['name']],
    ['name made of tabs and line breaks', { name: '\t\r\n ' }, ['name']],
    [`name of ${NAME_MAX + 1} characters`, { name: 'N'.repeat(NAME_MAX + 1) }, ['name']],
    [`name of ${NAME_MAX + 1} characters with a space inside`, { name: `${'A'.repeat(50)} ${'B'.repeat(50)}` }, ['name']],
    ['name of 5,000 characters', { name: 'N'.repeat(5000) }, ['name']],
    ['name is a number', { name: 12345 }, ['name']],
    ['name is true', { name: true }, ['name']],
    ['name is null', { name: null }, ['name']],
    ['name is an array', { name: ['Val', 'Idator'] }, ['name']],
    ['name is an object', { name: { first: 'Val' } }, ['name']],
    ['name with a NUL character', { name: 'Val\u0000Idator' }, ['name']],
    ['name with a bell character', { name: 'Val\u0007Idator' }, ['name']],
    ['name with a terminal escape sequence', { name: 'Val\u001b[31mIdator' }, ['name']],
    ['name with a DEL character', { name: 'Val\u007fIdator' }, ['name']],
    ['name with a C1 control character', { name: 'Val\u009b31mIdator' }, ['name']],
    ['name with a next-line character (U+0085)', { name: 'Val\u0085Idator' }, ['name']],
    ['name with a right-to-left override', { name: 'Val\u202eIdator' }, ['name']],
    ['name with a left-to-right mark', { name: 'Val\u200eIdator' }, ['name']],
    ['name with a bidi isolate', { name: 'Val\u2066Idator' }, ['name']],
    ['name with a zero-width space', { name: 'Val\u200bIdator' }, ['name']],
    ['name made of zero-width characters', { name: '\u200b\u200d\u200c' }, ['name']],
    ['name made of a zero-width joiner and an accent without a letter', { name: ' \u200d\u0301 ' }, ['name']],
    // --- email ---
    ['email missing', { email: MISSING }, ['email']],
    ['email empty', { email: '' }, ['email']],
    ['email made of spaces', { email: '   ' }, ['email']],
    ['email without @', { email: 'plainaddress' }, ['email']],
    ['email without @ but with a dot', { email: 'val.example.test' }, ['email']],
    ['email without a name before @', { email: '@example.test' }, ['email']],
    ['email without a domain', { email: 'val@' }, ['email']],
    ['email with two @', { email: 'val@@example.test' }, ['email']],
    ['email with a space in the name', { email: 'val idator@example.test' }, ['email']],
    ['email with a space in the domain', { email: 'val@exam ple.test' }, ['email']],
    ['email with an empty domain part', { email: 'val@example..test' }, ['email']],
    ['email whose domain starts with a dot', { email: 'val@.example.test' }, ['email']],
    ['email in angle brackets', { email: '<val@example.test>' }, ['email']],
    ['email with a display name', { email: 'Val <val@example.test>' }, ['email']],
    ['two addresses separated by a comma', { email: 'val@example.test, other@example.test' }, ['email']],
    ['two addresses separated by a semicolon', { email: 'val@example.test;other@example.test' }, ['email']],
    ['email with a zero-width space', { email: 'val\u200b@example.test' }, ['email']],
    ['email with a soft hyphen', { email: 'val\u00adidator@example.test' }, ['email']],
    ['email with a right-to-left override', { email: 'val\u202e@example.test' }, ['email']],
    ['email with a NUL character', { email: 'val\u0000@example.test' }, ['email']],
    ['email with a C1 control character', { email: 'val\u0085@example.test' }, ['email']],
    ['email followed by a line break and a Bcc header', { email: `val@example.test\r\nBcc: ${VICTIM}` }, ['email']],
    [`email of ${EMAIL_MAX + 1} characters`, { email: tooLongEmail }, ['email']],
    ['email is a number', { email: 42 }, ['email']],
    ['email is false', { email: false }, ['email']],
    ['email is null', { email: null }, ['email']],
    ['email is an array', { email: ['val@example.test'] }, ['email']],
    ['email is an object', { email: { address: 'val@example.test' } }, ['email']],
    // --- message ---
    ['message missing', { message: MISSING }, ['message']],
    ['message empty', { message: '' }, ['message']],
    ['message made of spaces', { message: '      ' }, ['message']],
    ['message made of line breaks and tabs', { message: '\n\n\t\r\n' }, ['message']],
    [`message of ${MESSAGE_MAX + 1} characters`, { message: 'm'.repeat(MESSAGE_MAX + 1) }, ['message']],
    ['message of 9,000 characters', { message: 'm'.repeat(9000) }, ['message']],
    ['message is a number', { message: 42 }, ['message']],
    ['message is false', { message: false }, ['message']],
    ['message is null', { message: null }, ['message']],
    ['message is an array', { message: ['hello'] }, ['message']],
    ['message is an object', { message: { text: 'hello' } }, ['message']],
    // --- several at once ---
    ['an empty object', { name: MISSING, email: MISSING, message: MISSING }, ALL],
    ['name and message empty, email fine', { name: '', message: '' }, ['message', 'name']],
    ['email and message wrong, name fine', { email: 'nope', message: 'm'.repeat(MESSAGE_MAX + 1) }, ['email', 'message']],
    ['name and email wrong, message fine', { name: ' ', email: 'nope@' }, ['email', 'name']],
    ['all three of the wrong type', { name: 1, email: 2, message: 3 }, ALL],
  ];

  for (const [label, overrides, expectedFields] of REJECTED) {
    test(label, async () => {
      const body = { name: 'Val Idator', email: 'val.idator@example.test', message: 'A perfectly reasonable message.' };
      for (const [key, value] of Object.entries(overrides)) {
        if (value === MISSING) delete body[key]; else body[key] = value;
      }
      const sentBefore = stack.mail.messages.length;
      const res = await client(stack.baseUrl).post('/api/contact', body);
      assertJsonError(res, 400, label);
      assert.ok(res.data.fields && typeof res.data.fields === 'object' && !Array.isArray(res.data.fields), 'has a "fields" object');
      assert.deepEqual(Object.keys(res.data.fields).sort(), expectedFields, `fields: ${JSON.stringify(res.data.fields)}`);
      for (const [field, message] of Object.entries(res.data.fields)) {
        assert.equal(typeof message, 'string', `fields.${field} is a message`);
        assert.ok(message.trim().length > 0, `fields.${field} is not empty`);
      }
      assert.equal(stack.mail.messages.length, sentBefore, 'nothing was emailed');
    });
  }

  // A line break inside a name is white space (runs of it become one space) and a control
  // character (never allowed through). The message may be refused or sent with the name on one
  // line, but no line break or tab from a name may ever reach the email.
  test('a line break or tab inside a name is refused, or arrives as one plain space', async () => {
    for (const [i, name] of ['Jane\nDoe', 'Jane\r\nDoe', 'Jane\rDoe', 'Jane\tDoe', 'Jane\u000bDoe', 'Jane\u000cDoe', 'Jane\u2028Doe', 'Jane \r\n\t Doe'].entries()) {
      wireSink.clear();
      const label = JSON.stringify(name);
      const email = `linebreak-${i}@example.test`;
      const res = await client(wire.baseUrl).post('/api/contact', { name, email, message: 'Hello' });
      if (res.status === 400) {
        assertJsonError(res, 400, label);
        assert.deepEqual(Object.keys(res.data.fields), ['name'], label);
        assert.equal(wireSink.received.length, 0, `${label}: refused, so nothing is emailed`);
        continue;
      }
      assert.equal(res.status, 200, `${label}: ${res.text}`);
      assert.equal(wireSink.received.length, 1, label);
      const parsed = await PostalMime.parse(wireSink.received[0].raw);
      assert.equal(parsed.subject, 'New website message from Jane Doe', `${label}: subject`);
      assert.deepEqual(parsed.replyTo.map((a) => ({ name: a.name, address: a.address })), [{ name: 'Jane Doe', address: email }], `${label}: Reply-To`);
      assert.equal(normalizeNewlines(parsed.text).split('\n')[0], `From: Jane Doe <${email}>`, `${label}: plain text`);
      assert.ok(renderedText(parsed.html).includes(`From: Jane Doe <${email}>`), `${label}: HTML`);
    }
  });

  test('a message with other control characters never causes a server error', async () => {
    stack.mail.clear();
    const res = await client(stack.baseUrl).post('/api/contact', { name: 'Ctrl Char', email: 'ctrl@example.test', message: 'before\u0000after\u0007' });
    assert.ok(res.status === 400 || res.status === 200, `expected 400 (or 200), got ${res.status} ${res.text}`);
    if (res.status === 400) {
      assertJsonError(res, 400);
      assert.equal(stack.mail.messages.length, 0);
    }
  });

  const BAD_BODIES = [
    ['malformed JSON', '{"name": "Val", "email": ', 'application/json', 400],
    ['JSON that stops in the middle of a string', '{"name": "Val', 'application/json', 400],
    ['a JSON string instead of an object', '"hello"', 'application/json', 400],
    ['JSON null', 'null', 'application/json', 400],
    ['a JSON number', '42', 'application/json', 400],
    ['a JSON array', '[{"name":"Val","email":"val@example.test","message":"hi"}]', 'application/json', 400],
    ['no body at all', undefined, undefined, 400],
    ['an empty JSON body', '', 'application/json', 400],
    ['a form post (urlencoded)', 'name=Val&email=val%40example.test&message=hi', 'application/x-www-form-urlencoded', 400],
    ['JSON sent as text/plain', '{"name":"Val","email":"val@example.test","message":"hi"}', 'text/plain', 400],
    ['a body over 10kb', JSON.stringify({ name: 'Val', email: 'val@example.test', message: 'm'.repeat(11000) }), 'application/json', 413],
    ['a body of 200kb', JSON.stringify({ name: 'Val', email: 'val@example.test', message: 'm'.repeat(200000) }), 'application/json', 413],
  ];
  for (const [label, body, type, expectedStatus] of BAD_BODIES) {
    test(`${label} -> ${expectedStatus} JSON`, async () => {
      const sentBefore = stack.mail.messages.length;
      const res = await client(stack.baseUrl).request('POST', '/api/contact', { body, headers: type ? { 'content-type': type } : {} });
      assertJsonError(res, expectedStatus, label);
      assertSecurityHeaders(res, label);
      assert.equal(stack.mail.messages.length, sentBefore, 'nothing was emailed');
    });
  }

  test('a body just under the size limit is still judged by the form rules (400, not 413)', async () => {
    const res = await client(stack.baseUrl).post('/api/contact', { name: 'Val', email: 'val@example.test', message: 'm'.repeat(9500) });
    assertJsonError(res, 400);
    assert.deepEqual(Object.keys(res.data.fields), ['message']);
  });

  test('only POST is offered: other methods on /api/contact are refused with JSON and send nothing', async () => {
    const sentBefore = stack.mail.messages.length;
    for (const method of ['GET', 'PUT', 'PATCH', 'DELETE']) {
      const res = await client(stack.baseUrl).request(method, '/api/contact', method === 'GET' ? {} : {
        json: { name: 'Val', email: 'val@example.test', message: 'hi' },
      });
      assert.ok(res.status === 404 || res.status === 405, `${method}: expected 404 or 405, got ${res.status}`);
      assertJsonError(res, res.status, `${method} /api/contact`);
    }
    assert.equal(stack.mail.messages.length, sentBefore);
  });
});

describe('contact form: a visitor cannot redirect or forge the email', () => {
  // Checked on the wire: the SMTP envelope shows every real recipient, Bcc included.
  const INJECTIONS = [
    ['CRLF + Bcc in the name', { name: `Eve\r\nBcc: ${VICTIM}` }],
    ['LF + Bcc in the name', { name: `Eve\nBcc: ${VICTIM}` }],
    ['CR + Cc in the name', { name: `Eve\rCc: ${VICTIM}` }],
    ['CRLF + To in the name', { name: `Eve\r\nTo: ${VICTIM}` }],
    ['a blank line and a forged body in the name', { name: 'Eve\r\n\r\nForged body text' }],
    ['a Unicode line separator in the name', { name: `Eve\u2028Bcc: ${VICTIM}` }],
    ['a next-line character in the name', { name: `Eve\u0085Bcc: ${VICTIM}` }],
    ['an extra header after the email address', { email: `eve@example.test\r\nBcc: ${VICTIM}` }],
    ['an extra header after the email address (LF only)', { email: `eve@example.test\nX-Injected: yes` }],
    ['a second recipient inside the email address', { email: `eve@example.test>,<${VICTIM}` }],
  ];

  for (const [label, overrides] of INJECTIONS) {
    test(`${label} cannot add recipients or headers`, async () => {
      wireSink.clear();
      const body = { name: 'Eve', email: 'eve@example.test', message: 'Just a message.', ...overrides };
      const res = await client(wire.baseUrl).post('/api/contact', body);
      assert.ok(res.status === 200 || res.status === 400, `expected the message to be sent safely or refused, got ${res.status} ${res.text}`);
      await sleep(50);
      if (res.status === 400) {
        assert.equal(wireSink.received.length, 0, 'a refused message is not sent');
        return;
      }
      assert.equal(wireSink.received.length, 1, 'one message');
      const [sent] = wireSink.received;
      assert.deepEqual(sent.rcptTo, [TEST_OWNER_INBOX], 'delivered to the owner inbox and nobody else');
      assert.equal(sent.mailFrom, TEST_SENDER);

      const headers = wireHeaders(sent.raw);
      for (const header of headers) assert.match(header.line, /^[A-Za-z0-9-]+:/, `every header line is a real header: ${JSON.stringify(header.line)}`);
      const count = (name) => headers.filter((h) => h.name === name).length;
      for (const name of ['from', 'to', 'subject', 'reply-to']) assert.equal(count(name), 1, `exactly one ${name} header`);
      for (const name of ['cc', 'bcc', 'x-injected']) assert.equal(count(name), 0, `no ${name} header`);
      assert.ok(!headers.find((h) => h.name === 'to').value.includes(VICTIM), 'the To header is untouched');

      const parsed = await PostalMime.parse(sent.raw);
      assert.deepEqual((parsed.to || []).map((a) => a.address), [TEST_OWNER_INBOX]);
      assert.deepEqual((parsed.replyTo || []).map((a) => a.address), ['eve@example.test'], 'replies go to the visitor only');
      assert.ok(normalizeNewlines(parsed.text || '').includes('Just a message.'), 'the real message is still there');
      assert.ok(!normalizeNewlines(parsed.text || '').startsWith('Forged body text'), 'the body was not replaced');
    });
  }

  test('extra fields in the request (to, cc, bcc, subject, from, replyTo, html) are ignored', async () => {
    wireSink.clear();
    const res = await client(wire.baseUrl).post('/api/contact', {
      name: 'Extra Fields',
      email: 'extra@example.test',
      message: 'The real message.',
      to: VICTIM,
      cc: VICTIM,
      bcc: VICTIM,
      from: 'ceo@stellar.test',
      replyTo: VICTIM,
      subject: 'You have won a prize',
      html: '<a href="https://evil.test">click</a>',
      text: 'Replaced text',
      attachments: [{ path: '/etc/passwd' }],
    });
    assert.equal(res.status, 200, res.text);
    assert.equal(wireSink.received.length, 1);
    const [sent] = wireSink.received;
    assert.deepEqual(sent.rcptTo, [TEST_OWNER_INBOX]);
    assert.equal(sent.mailFrom, TEST_SENDER);
    const parsed = await PostalMime.parse(sent.raw);
    assert.equal(parsed.from.address, TEST_SENDER);
    assert.deepEqual((parsed.replyTo || []).map((a) => a.address), ['extra@example.test']);
    assert.ok(parsed.subject.includes('Extra Fields'));
    assert.ok(!parsed.subject.includes('prize'));
    assert.ok(parsed.text.includes('The real message.'));
    assert.ok(!parsed.text.includes('Replaced text'));
    assert.ok(!(parsed.html || '').includes('evil.test'));
    assert.deepEqual(parsed.attachments || [], [], 'no attachments');
    assert.ok(!sent.raw.includes(VICTIM), 'the other address appears nowhere in the email');
  });

  test('a name that looks like an address list cannot change where replies go', async () => {
    stack.mail.clear();
    for (const [i, name] of ['Mallory <mallory@evil.test>', 'a@evil.test, b@evil.test', 'Smith, "Bob" <bob@evil.test>;'].entries()) {
      const email = `honest-${i}@example.test`;
      const res = await client(stack.baseUrl).post('/api/contact', { name, email, message: 'Hello' });
      assert.equal(res.status, 200, res.text);
      const mail = await stack.mail.waitFor((m) => m.replyTo.includes(email));
      assert.ok(mail, `delivered for ${JSON.stringify(name)}`);
      assert.deepEqual(mail.replyTo, [email], `Reply-To for ${JSON.stringify(name)}`);
      assert.deepEqual(mail.to, [TEST_OWNER_INBOX]);
      assert.equal(mail.from, TEST_SENDER);
    }
  });

  test('a request from another website (foreign Origin) is refused with 403 and sends nothing', async () => {
    stack.mail.clear();
    const body = { name: 'Cross Site', email: 'cross@example.test', message: 'Sent by a page on another site.' };
    const otherPort = new URL(stack.baseUrl).port === '1' ? '2' : '1';
    for (const origin of ['https://evil.test', `http://127.0.0.1:${otherPort}`, 'http://localhost', 'null']) {
      const res = await client(stack.baseUrl).post('/api/contact', body, { headers: { origin } });
      assertJsonError(res, 403, `Origin: ${origin}`);
      assertSecurityHeaders(res, `Origin: ${origin}`);
    }
    await sleep(150);
    assert.equal(stack.mail.messages.length, 0, 'nothing was emailed');
  });

  test('the site itself (same Origin, or the public host named in X-Forwarded-Host) may send', async () => {
    stack.mail.clear();
    const own = await client(stack.baseUrl).post('/api/contact',
      { name: 'Same Origin', email: 'same@example.test', message: 'From the site.' },
      { headers: { origin: stack.baseUrl } });
    assert.equal(own.status, 200, own.text);
    const proxied = await client(stack.baseUrl).post('/api/contact',
      { name: 'Behind Proxy', email: 'proxied@example.test', message: 'From the site behind a proxy.' },
      { headers: { origin: 'https://booking.example.test', 'x-forwarded-host': 'booking.example.test' } });
    assert.equal(proxied.status, 200, proxied.text);
    assert.equal(stack.mail.messages.length, 2);
  });

  test('Sec-Fetch-Site decides when a browser sends it: "same-origin" and "none" pass, anything else is refused', async () => {
    stack.mail.clear();
    const host = new URL(stack.baseUrl).host;
    const send = (n, headers) => rawApiRequest(stack.baseUrl, '/api/contact', {
      method: 'POST', headers, json: { name: 'Fetch Site', email: `fetch-site-${n}@example.test`, message: 'Hello' },
    });
    // Even an Origin that does not look like this site (a proxy that rewrites Host) is fine then.
    const allowed = [
      { 'sec-fetch-site': 'same-origin' },
      { 'sec-fetch-site': 'same-origin', origin: stack.baseUrl },
      { 'sec-fetch-site': 'same-origin', origin: 'https://booking.example.test' },
      { 'sec-fetch-site': 'none' },
    ];
    for (const [i, headers] of allowed.entries()) {
      const res = await send(i, headers);
      assert.equal(res.status, 200, `${JSON.stringify(headers)}: ${res.text}`);
    }
    assert.equal(stack.mail.messages.length, allowed.length);
    // And an Origin that looks right does not help a request the browser calls cross-site.
    const refused = [
      { 'sec-fetch-site': 'cross-site' },
      { 'sec-fetch-site': 'cross-site', origin: 'https://evil.test' },
      { 'sec-fetch-site': 'cross-site', origin: `http://${host}` },
      { 'sec-fetch-site': 'same-site' },
      { 'sec-fetch-site': 'same-site', origin: `http://${host}` },
      { 'sec-fetch-site': 'something-new', origin: `http://${host}` },
      { 'sec-fetch-site': 'same-origin, cross-site', origin: `http://${host}` },
    ];
    for (const headers of refused) {
      const res = await send('refused', headers);
      assertJsonError(res, 403, JSON.stringify(headers));
    }
    await sleep(150);
    assert.equal(stack.mail.messages.length, allowed.length, 'nothing was emailed for the refused requests');
  });
});

describe('contact form: when the email cannot be delivered', () => {
  const NO_MAIL_DETAILS = /smtp|ECONN|ETIMEDOUT|EAUTH|EENVELOPE|simulated|refused|greeting|127\.0\.0\.1|\b[45]\d\d\b/i;

  function assertNotDelivered(res, label) {
    assertJsonError(res, 502, label);
    assert.deepEqual(Object.keys(res.data), ['error'], `${label}: only an error message`);
    assert.doesNotMatch(res.text, NO_MAIL_DETAILS, `${label}: no mail-server details for the visitor`);
    assertSecurityHeaders(res, label);
  }

  test('mail server down -> 502 JSON, the visitor is not told it worked, and it works again afterwards', async () => {
    stack.mail.clear();
    const visitor = client(stack.baseUrl);
    stack.mail.setDown(true);
    let res;
    try {
      res = await visitor.post('/api/contact', { name: 'Unlucky', email: 'unlucky@example.test', message: 'Sent while the mail server was down.' });
    } finally {
      stack.mail.setDown(false);
    }
    assertNotDelivered(res, 'mail server down');
    assert.equal(res.ok, false);
    assert.equal(stack.mail.messages.length, 0, 'nothing was delivered');

    const retry = await visitor.post('/api/contact', { name: 'Unlucky', email: 'unlucky@example.test', message: 'Second try.' });
    assert.equal(retry.status, 200, retry.text);
    assert.deepEqual(retry.data, { success: true });
    const mail = await stack.mail.waitFor((m) => m.replyTo.includes('unlucky@example.test'));
    assert.ok(mail.text.includes('Second try.'));
    assert.equal(stack.mail.messages.length, 1, 'the failed message is not delivered later by surprise');
  });

  const SMTP_FAILURES = [
    ['the owner address is refused (550 at RCPT TO)', 'rcptTo'],
    ['the sender is refused (550 at MAIL FROM)', 'mailFrom'],
    ['the message is rejected after it was transmitted (554)', 'data'],
    ['the mail account login is refused (535)', 'auth'],
  ];
  for (const [label, step] of SMTP_FAILURES) {
    test(`${label} -> 502 JSON, then normal service resumes`, async () => {
      wireSink.clear();
      const visitor = client(wire.baseUrl);
      wireSink.fail[step] = true;
      let res;
      try {
        res = await visitor.post('/api/contact', { name: 'Failure Mode', email: `fail-${step}@example.test`, message: 'This one cannot be delivered.' });
      } finally {
        wireSink.fail[step] = false;
      }
      assertNotDelivered(res, label);
      assert.equal(wireSink.received.length, 0, 'nothing was delivered');

      const retry = await visitor.post('/api/contact', { name: 'Failure Mode', email: `fail-${step}@example.test`, message: 'This one can.' });
      assert.equal(retry.status, 200, retry.text);
      assert.equal(wireSink.received.length, 1);
    });
  }

  test('a mail server that accepts the connection and then says nothing does not hang the form: 502 within 20 s', { timeout: 60000 }, async () => {
    const outcome = await stalledContact;
    assert.equal(outcome.error, undefined, `the request failed outright: ${outcome.error}`);
    assertNotDelivered(outcome.result, 'stalled mail server');
    assert.ok(outcome.ms < 20000, `answered after ${outcome.ms} ms`);
  });

  // Keep this one last among the tests that use the wire sink: it switches that mail server off.
  test('nothing listening on the mail port (connection refused) -> 502 JSON', async () => {
    await wireSink.stop();
    const res = await client(wire.baseUrl).post('/api/contact', { name: 'Nobody Home', email: 'nobody@example.test', message: 'The mail server is gone.' });
    assertNotDelivered(res, 'mail server gone');
  });
});

describe('contact form: email not configured (EMAIL_HOST empty)', () => {
  test('a valid message -> 503 JSON and nothing is sent', async () => {
    stack.mail.clear();
    const res = await client(noEmail.baseUrl).post('/api/contact', { name: 'No Mail', email: 'nomail-contact@example.test', message: 'Is this thing on?' });
    assertJsonError(res, 503, 'email not configured');
    assert.deepEqual(Object.keys(res.data), ['error']);
    assertSecurityHeaders(res, 'email not configured');
    await sleep(200);
    assert.equal(stack.mail.messages.length, 0);
  });

  test('every attempt is answered the same way (it is not a one-off)', async () => {
    const visitor = client(noEmail.baseUrl);
    for (let i = 0; i < 3; i += 1) {
      const res = await visitor.post('/api/contact', { name: 'No Mail', email: 'nomail-contact@example.test', message: `Attempt ${i}` });
      assertJsonError(res, 503, `attempt ${i}`);
    }
  });

  test('the rest of the public site still works', async () => {
    const visitor = client(noEmail.baseUrl);
    assert.deepEqual((await visitor.get('/api/health')).data, { status: 'ok' });
    assert.equal((await visitor.get('/api/config')).status, 200);
    assert.equal((await visitor.get('/')).status, 200);
  });
});

describe('contact form: rate limit (CONTACT_PER_HOUR)', () => {
  test('with CONTACT_PER_HOUR=2 the third message from one address gets 429 with Retry-After', async () => {
    stack.mail.clear();
    const visitor = client(limited.baseUrl);
    const send = (n, options) => visitor.post('/api/contact',
      { name: `Limit Tester ${n}`, email: `limit-${n}@example.test`, message: `Message number ${n}` }, options);

    const first = await send(1);
    assert.equal(first.status, 200, first.text);
    const second = await send(2);
    assert.equal(second.status, 200, second.text);

    const third = await send(3);
    assertJsonError(third, 429, 'third message');
    assert.deepEqual(Object.keys(third.data), ['error']);
    assertSecurityHeaders(third, 'third message');
    const retryAfter = third.headers.get('retry-after');
    assert.match(String(retryAfter), /^\d+$/, `Retry-After is a number of seconds: ${retryAfter}`);
    assert.ok(Number(retryAfter) >= 1 && Number(retryAfter) <= 3600, `Retry-After within the hour: ${retryAfter}`);

    const fourth = await send(4);
    assertJsonError(fourth, 429, 'fourth message');
    assert.match(String(fourth.headers.get('retry-after')), /^\d+$/);

    // The limit is per address: a new browser session or a made-up X-Forwarded-For header
    // (the app is not behind a trusted proxy here) does not get a fresh allowance.
    const otherTab = await client(limited.baseUrl).post('/api/contact', { name: 'Limit Tester 5', email: 'limit-5@example.test', message: 'Message number 5' });
    assertJsonError(otherTab, 429, 'another session from the same address');
    const spoofed = await send(6, { headers: { 'x-forwarded-for': '203.0.113.9' } });
    assertJsonError(spoofed, 429, 'spoofed X-Forwarded-For');

    await sleep(200);
    const delivered = stack.mail.messages.map((m) => m.replyTo[0]).sort();
    assert.deepEqual(delivered, ['limit-1@example.test', 'limit-2@example.test'], 'only the first two were emailed');
  });

  test('being over the contact limit does not block the rest of the site', async () => {
    const visitor = client(limited.baseUrl);
    assert.equal((await visitor.post('/api/contact', { name: 'Still Limited', email: 'limit-7@example.test', message: 'x' })).status, 429);
    assert.deepEqual((await visitor.get('/api/health')).data, { status: 'ok' });
    assert.equal((await visitor.get('/api/config')).status, 200);
    assert.equal((await visitor.get('/')).status, 200);
    const booking = await visitor.post('/api/appointments', { name: 'Limited But Booking', email: 'limit-booking@example.test', service: 'SEO', date: dateInDays(6), time: '15:00' });
    assert.equal(booking.status, 201, booking.text);
  });

  test('messages refused for invalid input do not use up the allowance (CONTACT_PER_HOUR=1)', async () => {
    stack.mail.clear();
    const visitor = client(farZone.baseUrl);
    for (const bad of [{}, { name: 'Typo', email: 'typo@', message: 'Hello' }, { name: 'Typo', email: 'typo@example.test', message: '' }, { name: '', email: 'typo@example.test', message: 'Hello' }]) {
      const res = await visitor.post('/api/contact', bad);
      assertJsonError(res, 400, 'invalid message');
    }
    const ok = await visitor.post('/api/contact', { name: 'Typo Fixed', email: 'typo@example.test', message: 'Hello' });
    assert.equal(ok.status, 200, `a correct message after four refused ones should be accepted: ${ok.text}`);
    const again = await visitor.post('/api/contact', { name: 'Typo Fixed', email: 'typo@example.test', message: 'Hello again' });
    assertJsonError(again, 429, 'second valid message with CONTACT_PER_HOUR=1');
    assert.match(String(again.headers.get('retry-after')), /^\d+$/);
    const invalidWhileLimited = await visitor.post('/api/contact', {});
    assert.ok([400, 429].includes(invalidWhileLimited.status), `expected 400 or 429, got ${invalidWhileLimited.status}`);
    await sleep(150);
    assert.equal(stack.mail.messages.length, 1);
  });
});

// =======================================================================================
// /api/health and /api/config
// =======================================================================================
describe('GET /api/health', () => {
  test('answers 200 with exactly {status:"ok"} as JSON', async () => {
    const res = await client(stack.baseUrl).get('/api/health');
    assert.equal(res.status, 200);
    assert.match(contentType(res), /^application\/json\b/);
    assert.deepEqual(res.data, { status: 'ok' });
    assertSecurityHeaders(res, '/api/health');
  });

  test('needs no login and answers the same every time, on every server in this file', async () => {
    for (const app of [stack, noEmail, limited, farZone, wire]) {
      for (let i = 0; i < 3; i += 1) {
        const res = await client(app.baseUrl).get('/api/health');
        assert.equal(res.status, 200);
        assert.deepEqual(res.data, { status: 'ok' });
      }
    }
  });

  test('ignores a query string and a foreign Origin (it is a plain GET)', async () => {
    const res = await client(stack.baseUrl).get('/api/health?verbose=1&debug=true', { headers: { origin: 'https://evil.test' } });
    assert.equal(res.status, 200);
    assert.deepEqual(res.data, { status: 'ok' });
    assert.equal(res.headers.get('access-control-allow-origin'), null);
  });
});

describe('GET /api/config', () => {
  const DATE = /^\d{4}-\d{2}-\d{2}$/;

  test('has exactly the documented fields', async () => {
    const res = await client(stack.baseUrl).get('/api/config');
    assert.equal(res.status, 200);
    assert.match(contentType(res), /^application\/json\b/);
    assert.deepEqual(Object.keys(res.data).sort(), ['appointmentMinutes', 'lastBookableDate', 'services', 'timezone', 'timezoneLabel', 'today']);
    assertSecurityHeaders(res, '/api/config');
  });

  test('lists exactly the three services, in order, with their labels', async () => {
    const { data } = await client(stack.baseUrl).get('/api/config');
    assert.deepEqual(data.services, SERVICES);
    assert.deepEqual(data.services, appConfig.SERVICES.map((s) => ({ ...s })), 'the same list config.js defines');
  });

  test('says appointments last 60 minutes', async () => {
    const { data } = await client(stack.baseUrl).get('/api/config');
    assert.equal(data.appointmentMinutes, 60);
    assert.equal(appConfig.APPOINTMENT_MINUTES, 60);
  });

  test('reports the business timezone and a readable name for it', async () => {
    const { data } = await client(stack.baseUrl).get('/api/config');
    assert.equal(data.timezone, TEST_TIMEZONE);
    assert.equal(typeof data.timezoneLabel, 'string');
    assert.match(data.timezoneLabel, /Eastern/i, `a name people recognise for ${TEST_TIMEZONE}: ${data.timezoneLabel}`);
  });

  test('"today" is today in the business timezone', async () => {
    const before = dateInDays(0);
    const { data } = await client(stack.baseUrl).get('/api/config');
    const after = dateInDays(0);
    assert.match(data.today, DATE);
    assert.ok([before, after].includes(data.today), `today is ${data.today}, expected ${before}`);
  });

  test('"lastBookableDate" is today + 365 days', async () => {
    const { data } = await client(stack.baseUrl).get('/api/config');
    assert.match(data.lastBookableDate, DATE);
    assert.equal(data.lastBookableDate, addDays(data.today, 365));
    assert.equal(appConfig.MAX_DAYS_AHEAD, 365);
    assert.equal(Math.round((Date.parse(data.lastBookableDate) - Date.parse(data.today)) / DAY_MS), 365);
  });

  test('is public, sets no cookie and contains nothing but settings', async () => {
    const res = await client(stack.baseUrl).get('/api/config', { headers: { origin: 'https://evil.test' } });
    assert.equal(res.status, 200);
    assert.deepEqual(res.headers.getSetCookie(), []);
    assert.equal(res.headers.get('access-control-allow-origin'), null);
    for (const secret of [TEST_ADMIN_PASSWORD, TEST_SENDER, TEST_OWNER_INBOX, 'test-smtp-password', 'mongodb://', stack.mongoUri]) {
      assert.ok(!res.text.includes(secret), `the public settings must not contain ${secret}`);
    }
  });

  test(`follows the TIMEZONE setting: a server set to another zone reports that zone's date`, async () => {
    const zoneBefore = todayIn(farZoneName);
    const hereBefore = todayIn(TEST_TIMEZONE);
    const { status, data } = await client(farZone.baseUrl).get('/api/config');
    const zoneAfter = todayIn(farZoneName);
    const hereAfter = todayIn(TEST_TIMEZONE);
    assert.equal(status, 200);
    assert.equal(data.timezone, farZoneName);
    assert.ok([zoneBefore, zoneAfter].includes(data.today), `today in ${farZoneName} is ${zoneBefore}, the server said ${data.today}`);
    if (zoneBefore === zoneAfter && hereBefore === hereAfter && zoneBefore !== hereBefore) {
      assert.notEqual(data.today, hereBefore, `must be the date in ${farZoneName}, not the date in ${TEST_TIMEZONE}`);
    }
    assert.equal(data.lastBookableDate, addDays(data.today, 365));
    assert.equal(typeof data.timezoneLabel, 'string');
    assert.ok(data.timezoneLabel.trim().length > 0, 'a label for the zone');
    assert.doesNotMatch(data.timezoneLabel, /Eastern/i);
    assert.deepEqual(data.services, SERVICES);
    assert.equal(data.appointmentMinutes, 60);
  });

  test('the whole last bookable date it advertises can be booked, from 00:00 to 23:59, and the day after cannot', async () => {
    const visitor = client(stack.baseUrl);
    const services = ['SEO', 'Development', 'Web Design'];
    for (let attempt = 0; attempt < services.length; attempt += 1) {
      const { data: cfg } = await visitor.get('/api/config');
      const book = (date, time) => visitor.post('/api/appointments', {
        name: 'Edge Of Year', email: `edge-of-year-${attempt}@example.test`, service: services[attempt], date, time,
      });
      const firstMinute = await book(cfg.lastBookableDate, '00:00');
      const lastMinute = await book(cfg.lastBookableDate, '23:59');
      const dayAfter = addDays(cfg.lastBookableDate, 1);
      const refused = [await book(dayAfter, '00:00'), await book(dayAfter, '12:00')];
      if ((await visitor.get('/api/config')).data.today !== cfg.today) continue; // midnight passed meanwhile: try again
      assert.equal(firstMinute.status, 201, `booking ${cfg.lastBookableDate} 00:00 should work: ${firstMinute.text}`);
      assert.equal(lastMinute.status, 201, `booking ${cfg.lastBookableDate} 23:59 should work: ${lastMinute.text}`);
      for (const res of refused) {
        assertJsonError(res, 400, `the day after ${cfg.lastBookableDate}`);
        assert.deepEqual(Object.keys(res.data.fields), ['date'], 'the refusal is about the date');
      }
      const stored = await stack.collection('appointments').find({ email: `edge-of-year-${attempt}@example.test` }).toArray();
      assert.deepEqual(stored.map((a) => `${a.date} ${a.time}`).sort(), [`${cfg.lastBookableDate} 00:00`, `${cfg.lastBookableDate} 23:59`]);
      return;
    }
    assert.fail('the business day changed every time the test ran');
  });
});

// =======================================================================================
// Static pages
// =======================================================================================
describe('static pages: served by the app', () => {
  test('GET / and GET /index.html -> 200 text/html, the file in public/', async () => {
    const onDisk = readPublic('index.html');
    for (const url of ['/', '/index.html']) {
      const res = await client(stack.baseUrl).get(url);
      assert.equal(res.status, 200, url);
      assert.match(contentType(res), /^text\/html\b/, url);
      assert.match(contentType(res), /charset=utf-8/i, `${url}: served as UTF-8`);
      assert.equal(res.text, onDisk, `${url} is public/index.html`);
      assertSecurityHeaders(res, url);
      assert.deepEqual(res.headers.getSetCookie(), [], `${url}: no cookies for visitors`);
    }
  });

  test('GET /login.html -> 200 text/html, the file in public/ (no session)', async () => {
    const res = await client(stack.baseUrl).get('/login.html');
    assert.equal(res.status, 200);
    assert.match(contentType(res), /^text\/html\b/);
    assert.equal(res.text, readPublic('login.html'));
    assertSecurityHeaders(res, '/login.html');
  });

  test('HEAD / -> 200 text/html without a body', async () => {
    const res = await client(stack.baseUrl).request('HEAD', '/');
    assert.equal(res.status, 200);
    assert.match(contentType(res), /^text\/html\b/);
    assert.equal(res.text, '');
  });

  test('/admin.html: 302 to /login.html without a session, 200 text/html with one; /login.html then goes to /admin.html', async () => {
    const visitor = client(stack.baseUrl);
    const refused = await visitor.get('/admin.html');
    assert.equal(refused.status, 302);
    assert.equal(new URL(refused.headers.get('location'), stack.baseUrl).pathname, '/login.html');
    assert.ok(!refused.text.includes('Appointment Dashboard'), 'the redirect does not carry the dashboard');
    assertSecurityHeaders(refused, '/admin.html redirect');

    const admin = client(stack.baseUrl);
    assert.equal((await admin.login()).status, 200);
    const dashboard = await admin.get('/admin.html');
    assert.equal(dashboard.status, 200);
    assert.match(contentType(dashboard), /^text\/html\b/);
    assert.equal(dashboard.text, readPage('admin.html'));
    assertSecurityHeaders(dashboard, '/admin.html');

    const loginPage = await admin.get('/login.html');
    assert.equal(loginPage.status, 302);
    assert.equal(new URL(loginPage.headers.get('location'), stack.baseUrl).pathname, '/admin.html');

    assert.equal((await admin.post('/api/logout', {})).status, 200);
    assert.equal((await admin.get('/admin.html')).status, 302, 'after logging out the dashboard is closed again');
    assert.equal((await admin.get('/login.html')).status, 200);
  });

  test('the usual spellings of the dashboard address all redirect to the login page without a session', async () => {
    for (const rawPath of ['/admin.html', '/ADMIN.HTML', '/Admin.Html', '/admin.html?x=1', '/admin.html/', '/admin', '/admin/', '/ADMIN']) {
      const res = await rawRequest(stack.baseUrl, rawPath);
      assert.equal(res.status, 302, rawPath);
      assert.equal(new URL(res.headers.location, stack.baseUrl).pathname, '/login.html', rawPath);
    }
  });

  test('the dashboard page is kept outside public/, so no static address leads to it', () => {
    assert.deepEqual(fs.readdirSync(PUBLIC_DIR).filter((name) => /admin.*\.html?$/i.test(name)), []);
    const inPublic = fs.readdirSync(PUBLIC_DIR, { recursive: true, withFileTypes: true }).filter((entry) => entry.isFile() && /\.html?$/i.test(entry.name));
    assert.deepEqual(inPublic.map((entry) => entry.name).sort(), ['index.html', 'login.html']);
    for (const entry of inPublic) {
      assert.ok(!fs.readFileSync(path.join(entry.parentPath, entry.name), 'utf8').includes('Appointment Dashboard'), `${entry.name} is not the dashboard`);
    }
  });

  // Only /admin.html is the dashboard's address, and only with a session. Every other spelling
  // is a redirect to a page of this site or a 404, whether or not the visitor is logged in.
  test('every other spelling of the dashboard address is a redirect or 404, with and without a session', async () => {
    const dashboard = readPage('admin.html');
    const admin = client(stack.baseUrl);
    assert.equal((await admin.login()).status, 200);
    const cookie = [...admin.jar].map(([name, value]) => `${name}=${value}`).join('; ');
    const control = await rawRequest(stack.baseUrl, '/admin.html', { headers: { cookie } });
    assert.equal(control.status, 200, 'the session used here is valid');
    assert.equal(control.body, dashboard);
    assert.match(control.headers['cache-control'] || '', /no-store/, 'the dashboard is not kept in a cache');

    const problems = [];
    for (const rawPath of [
      '/admin', '/ADMIN', '/admin/', '/ADMIN.HTML', '/Admin.Html', '/admin.html/', '/admin?x=1',
      '/%61dmin.html', '/admin%2Ehtml', '/admin%2ehtml', '/admin.htm%6C', '/%41DMIN.HTML', '/admin.htm', '/admin.html.', '/admin.html%20', '/admin.html%00',
      '//admin.html', '///admin.html', '/./admin.html', '/x/../admin.html', '/%2Fadmin.html', '/%2e/admin.html', '/admin.html;x', '/admin.html::$DATA', '/admin.html%3A%3A$DATA',
      '/views/admin.html', '/views%2fadmin.html', '/../views/admin.html', '/..%2fviews%2fadmin.html', '/%2e%2e/views/admin.html', '/..%5cviews%5cadmin.html',
      '/public/admin.html', '/public/../views/admin.html', '/index.html/../../views/admin.html', '/api/admin.html', '/api/../admin.html', '/api/../views/admin.html',
    ]) {
      for (const [who, headers] of [['a visitor', {}], ['a logged-in admin', { cookie }]]) {
        const res = await rawRequest(stack.baseUrl, rawPath, { headers });
        const label = `${rawPath} for ${who}: HTTP ${res.status}`;
        if (res.body === dashboard || res.body.includes('Appointment Dashboard')) problems.push(`${label} with the dashboard page`);
        if ([301, 302, 303, 307, 308].includes(res.status)) {
          if (!['/admin.html', '/login.html'].includes(res.headers.location)) problems.push(`${label} to ${res.headers.location}`);
          if (who === 'a visitor' && res.headers.location !== '/login.html') problems.push(`${label} to ${res.headers.location}, not to the login page`);
        } else if (res.status !== 404) problems.push(label);
      }
    }
    assert.deepEqual(problems, []);
    assert.equal((await admin.post('/api/logout', {})).status, 200);
  });

  test('an old or invented session cookie does not open the dashboard', async () => {
    const admin = client(stack.baseUrl);
    assert.equal((await admin.login()).status, 200);
    const [[cookieName, token]] = [...admin.jar];
    assert.equal((await admin.post('/api/logout', {})).status, 200);
    for (const value of [token, token.toUpperCase(), '0'.repeat(64), '', 'undefined', '[object Object]']) {
      const res = await rawRequest(stack.baseUrl, '/admin.html', { headers: { cookie: `${cookieName}=${value}` } });
      assert.equal(res.status, 302, `cookie ${JSON.stringify(value.slice(0, 12))}`);
      assert.equal(res.headers.location, '/login.html');
      assert.ok(!res.body.includes('Appointment Dashboard'));
    }
  });

  test('the icon: every page links to favicon.svg, which is served as an SVG image without scripts', async () => {
    for (const file of PAGES) {
      const icons = pages[file].tags.filter((t) => t.name === 'link' && /\bicon\b/i.test(t.attrs.rel || ''));
      assert.equal(icons.length, 1, `${file} names one icon`);
      assert.equal(localName(icons[0].attrs.href), 'favicon.svg', file);
      assert.equal(icons[0].attrs.type, 'image/svg+xml', file);
    }
    const res = await client(stack.baseUrl).get('/favicon.svg');
    assert.equal(res.status, 200);
    assert.match(contentType(res), /^image\/svg\+xml\b/);
    assert.equal(res.text, readPublic('favicon.svg'));
    assertSecurityHeaders(res, '/favicon.svg');
    assert.match(res.text, /^<svg\b[^>]*\bxmlns="http:\/\/www\.w3\.org\/2000\/svg"[^>]*>[\s\S]*<\/svg>\s*$/, 'a complete SVG file');
    assert.match(res.text, /\bviewBox="[\d. ]+"/, 'it scales');
    assert.doesNotMatch(res.text, /<script|\son[a-z]+\s*=|javascript:|<foreignObject|\b(?:xlink:)?href\s*=/i, 'only shapes');
    const imageSources = cspDirectives(res)['img-src'] ?? cspDirectives(res)['default-src'];
    assert.ok(imageSources.includes("'self'"), 'the pages may show it');
  });

  for (const file of PAGES) {
    test(`${file}: every local script and stylesheet it references exists and is served with the right type`, async () => {
      const page = pages[file];
      const assets = [
        ...page.scripts.filter((s) => s.attrs.src && !isExternal(s.attrs.src)).map((s) => ({ url: s.attrs.src, type: /^(?:text|application)\/javascript\b/ })),
        ...page.stylesheets.filter((l) => l.attrs.href && !isExternal(l.attrs.href)).map((l) => ({ url: l.attrs.href, type: /^text\/css\b/ })),
      ];
      assert.ok(assets.length >= 2, `${file} references local scripts and styles (found ${assets.length})`);
      for (const { url, type } of assets) {
        const name = localName(url);
        assert.doesNotMatch(name, /\.\./, `${file}: ${url} stays inside public/`);
        const onDisk = path.join(PUBLIC_DIR, name);
        assert.ok(fs.existsSync(onDisk), `${file}: ${url} exists in public/`);
        const res = await client(stack.baseUrl).get(`/${name}`);
        assert.equal(res.status, 200, `${file}: GET /${name}`);
        assert.match(contentType(res), type, `${file}: content type of /${name}`);
        assert.ok(res.text.length > 0, `/${name} is not empty`);
        assert.equal(res.text, fs.readFileSync(onDisk, 'utf8'), `/${name} is the file in public/`);
        assertSecurityHeaders(res, `/${name}`);
      }
    });
  }

  const NOT_FOUND = [
    '/nope', '/nope.html', '/index.htm', '/index.html.bak', '/index.html/', '/login.html/extra', '/style.css/x',
    '/a/b/c/d.html', '/admin.js.map', '/.git/config', '/robots.txt.php', '/wp-login.php', '/%E0%A4%A', '/%', '/index.html%00',
  ];
  test('an unknown page -> 404 without any internals', async () => {
    for (const rawPath of NOT_FOUND) {
      const res = await rawRequest(stack.baseUrl, rawPath);
      assert.equal(res.status, 404, rawPath);
      assertNoInternals(res.body, rawPath);
      assert.ok(res.body.length < 500, `${rawPath}: a short answer`);
      assert.equal(res.headers['x-content-type-options'], 'nosniff', rawPath);
      assert.equal(res.headers['x-powered-by'], undefined, rawPath);
    }
    const viaFetch = await client(stack.baseUrl).get('/definitely-not-here.html');
    assert.equal(viaFetch.status, 404);
    assertSecurityHeaders(viaFetch, '404 page');
  });

  test('POST, PUT and DELETE on a page address change nothing and are not server errors', async () => {
    for (const method of ['POST', 'PUT', 'DELETE']) {
      for (const url of ['/', '/index.html', '/style.css']) {
        const res = await client(stack.baseUrl).request(method, url, { json: { anything: true } });
        assert.ok(res.status >= 400 && res.status < 500, `${method} ${url}: ${res.status}`);
        assertNoInternals(res.text, `${method} ${url}`);
      }
    }
    assert.equal((await client(stack.baseUrl).get('/index.html')).text, readPublic('index.html'));
  });

  test('only files under public/ are served: project files are 404', async () => {
    const projectFiles = fs.readdirSync(ROOT, { withFileTypes: true })
      .filter((entry) => entry.isFile() && !entry.name.startsWith('.env') && !fs.existsSync(path.join(PUBLIC_DIR, entry.name)))
      .map((entry) => `/${entry.name}`);
    assert.ok(projectFiles.includes('/server.js') && projectFiles.includes('/package.json'), 'the project root was listed');
    const nested = [
      '/.env', '/.env.example', '/tests/helpers/harness.js', '/tests/smoke.test.js', '/node_modules/express/package.json',
      '/public/index.html', '/public/style.css', '/public/', '/public', '/views/admin.html', '/views/', '/views',
    ];
    for (const url of [...projectFiles, ...nested]) {
      const res = await rawRequest(stack.baseUrl, url);
      // Only the status is looked at: nothing from these files is read by the test.
      assert.equal(res.status, 404, `${url} must not be served`);
    }
  });

  test('path tricks cannot reach files outside public/', async () => {
    const serverSource = fs.readFileSync(path.join(ROOT, 'server.js'), 'utf8');
    for (const rawPath of [
      '/../server.js', '/../../server.js', '/..%2fserver.js', '/..%2Fserver.js', '/%2e%2e/server.js', '/%2e%2e%2fserver.js',
      '/.%2e/server.js', '/..%5cserver.js', '/%5c..%5cserver.js', '/..\\server.js', '/....//server.js', '/..;/server.js',
      '/public/../../server.js', '/style.css/../../server.js', '/%c0%ae%c0%ae/server.js', '/..%252fserver.js',
      '/..%00/server.js', '//../server.js', '/index.html/../../package.json', '/..%2fpackage.json', '/..%2fconfig.js',
    ]) {
      const res = await rawRequest(stack.baseUrl, rawPath);
      assert.ok([400, 403, 404].includes(res.status), `${rawPath}: expected 400/403/404, got ${res.status}`);
      assert.ok(!res.body.includes('connectDB') && res.body !== serverSource, `${rawPath}: server source was returned`);
      assert.doesNotMatch(res.body, /"dependencies"|process\.env/, `${rawPath}: project file contents were returned`);
      assertNoInternals(res.body, rawPath);
    }
  });
});

describe('static pages: unknown /api paths', () => {
  const UNKNOWN = [
    ['GET', '/api/nope'], ['POST', '/api/nope'], ['PUT', '/api/nope'], ['DELETE', '/api/nope'], ['PATCH', '/api/nope'],
    ['GET', '/api'], ['GET', '/api/'], ['GET', '/api/health/extra'], ['GET', '/api/config.json'], ['GET', '/api/contacts'],
    ['GET', '/api/v1/health'], ['GET', '/api/index.html'], ['GET', '/api/../server.js'], ['GET', '/api/%E0%A4%A'],
    ['POST', '/api/contact/send'], ['GET', '/api/admin'], ['GET', '/api/.env'],
  ];
  for (const [method, url] of UNKNOWN) {
    test(`${method} ${url} -> 404 JSON {error}`, async () => {
      // Sent as written: fetch() would turn "/api/../server.js" into "/server.js".
      const res = await rawApiRequest(stack.baseUrl, url, { method, ...(['GET', 'DELETE'].includes(method) ? {} : { json: {} }) });
      assertJsonError(res, 404, `${method} ${url}`);
      assertSecurityHeaders(res, `${method} ${url}`);
    });
  }

  test('a known path with the wrong method is refused as JSON too', async () => {
    for (const [method, url] of [['POST', '/api/health'], ['DELETE', '/api/health'], ['POST', '/api/config'], ['PUT', '/api/config']]) {
      const res = await client(stack.baseUrl).request(method, url, { json: {} });
      assert.ok(res.status === 404 || res.status === 405, `${method} ${url}: ${res.status}`);
      assertJsonError(res, res.status, `${method} ${url}`);
    }
    assert.deepEqual((await client(stack.baseUrl).get('/api/health')).data, { status: 'ok' });
  });
});

describe('static pages: the HTML files themselves', () => {
  for (const file of PAGES) {
    const page = pages[file];

    test(`${file}: has a doctype, a language, a charset, a viewport and a title`, () => {
      assert.match(page.source, /^\uFEFF?\s*<!doctype html>/i, 'starts with <!DOCTYPE html>');
      const html = page.tags.find((t) => t.name === 'html');
      assert.ok(html, '<html> element');
      assert.match(html.attrs.lang || '', /^[a-z]{2,3}(-[A-Za-z0-9]+)*$/, '<html lang="...">');
      const metas = page.tags.filter((t) => t.name === 'meta');
      const charset = metas.find((m) => m.attrs.charset !== undefined);
      assert.ok(charset, '<meta charset>');
      assert.match(charset.attrs.charset, /^utf-?8$/i);
      const viewport = metas.find((m) => (m.attrs.name || '').toLowerCase() === 'viewport');
      assert.ok(viewport, '<meta name="viewport">');
      assert.match(viewport.attrs.content || '', /width=device-width/);
      const [title] = elementsOf(page.html, 'title');
      assert.ok(title && title.body.trim().length > 0, '<title> with text');
      assert.equal(page.tags.filter((t) => t.name === 'html').length, 1);
      assert.equal(page.tags.filter((t) => t.name === 'head').length, 1);
      assert.equal(page.tags.filter((t) => t.name === 'body').length, 1);
      assert.match(page.html, /<\/body>\s*<\/html>\s*$/i, 'the document is closed properly');
    });

    test(`${file}: no inline <script> body (the CSP would block it)`, () => {
      assert.ok(page.scripts.length > 0, 'the page loads scripts');
      assert.equal(page.scripts.length, (page.html.match(/<script\b/gi) || []).length, 'every <script> tag was understood');
      for (const script of page.scripts) {
        assert.ok(script.attrs.src, `every <script> has a src: ${JSON.stringify(script.attrs)}`);
        assert.equal(script.body.trim(), '', `no code inside <script src="${script.attrs.src}">`);
        assert.ok(!script.attrs.type || /^(module|text\/javascript)$/i.test(script.attrs.type), 'a script type browsers run');
      }
    });

    test(`${file}: no inline event handlers (onclick= etc.) and no javascript: URLs`, () => {
      const handlers = page.tags.flatMap((t) => Object.keys(t.attrs).filter((a) => /^on[a-z]+$/.test(a)).map((a) => `<${t.name} ${a}=...>`));
      assert.deepEqual(handlers, [], 'inline event handlers');
      assert.doesNotMatch(page.html, /\son[a-z]+\s*=\s*["']/i, 'nothing that looks like an inline handler');
      assert.doesNotMatch(page.html, /javascript\s*:/i, 'no javascript: URL');
      const urls = page.tags.flatMap((t) => ['href', 'src', 'action', 'formaction'].map((a) => t.attrs[a]).filter((v) => v !== undefined));
      for (const url of urls) assert.doesNotMatch(url.trim(), /^(javascript|vbscript|data):/i, `URL ${url}`);
      assert.equal(page.tags.filter((t) => ['iframe', 'object', 'embed', 'base'].includes(t.name)).length, 0, 'no frames, plugins or <base>');
    });

    test(`${file}: every CDN <script>/<link> uses https, has integrity and crossorigin, and is allowed by the CSP`, async () => {
      const res = await client(stack.baseUrl).get('/');
      const csp = cspDirectives(res);
      const external = [
        ...page.scripts.filter((s) => s.attrs.src && isExternal(s.attrs.src)).map((s) => ({ url: s.attrs.src, attrs: s.attrs, directive: 'script-src' })),
        ...page.tags.filter((t) => t.name === 'link' && t.attrs.href && isExternal(t.attrs.href)).map((t) => ({ url: t.attrs.href, attrs: t.attrs, directive: 'style-src' })),
      ];
      for (const { url, attrs, directive } of external) {
        assert.match(url, /^https:\/\//, `${url} is loaded over https`);
        assert.match(attrs.integrity || '', /^sha(256|384|512)-[A-Za-z0-9+/]{43,}={0,2}$/, `${url} has an integrity hash`);
        assert.ok(['anonymous', 'use-credentials', ''].includes(attrs.crossorigin) && attrs.crossorigin !== undefined, `${url} has crossorigin`);
        assert.match(url, /@\d+\.\d+\.\d+\//, `${url} pins an exact version`);
        const allowed = csp[directive] ?? csp['default-src'] ?? [];
        assert.ok(allowed.includes(new URL(url).origin), `${url} is allowed by the page's ${directive}: ${allowed.join(' ')}`);
      }
      if (file !== 'login.html') assert.ok(external.length >= 2, 'the calendar library and its stylesheet come from the CDN');
    });

    test(`${file}: ids are unique`, () => {
      assert.ok(page.ids.length > 0, 'the page has ids');
      const repeated = page.ids.filter((id, i) => page.ids.indexOf(id) !== i);
      assert.deepEqual(repeated, [], 'ids used more than once');
      for (const id of page.ids) assert.match(id, /^\S+$/, `id "${id}" has no spaces`);
    });

    test(`${file}: every label[for], aria reference and #anchor points to an element that exists`, () => {
      const ids = new Set(page.ids);
      const labels = page.tags.filter((t) => t.name === 'label' && t.attrs.for !== undefined);
      assert.ok(labels.length > 0, 'the page has labels');
      for (const label of labels) {
        assert.ok(ids.has(label.attrs.for), `label for="${label.attrs.for}" has a target`);
        const target = page.tags.find((t) => t.attrs.id === label.attrs.for);
        assert.ok(FORM_CONTROLS.includes(target.name), `label for="${label.attrs.for}" points at a form control (<${target.name}>)`);
      }
      for (const attr of ['aria-labelledby', 'aria-describedby', 'aria-controls']) {
        for (const tag of page.tags.filter((t) => t.attrs[attr] !== undefined)) {
          for (const id of tag.attrs[attr].split(/\s+/).filter(Boolean)) assert.ok(ids.has(id), `${attr}="${id}" has a target`);
        }
      }
      for (const link of page.tags.filter((t) => t.name === 'a' && t.attrs.href !== undefined)) {
        const href = link.attrs.href;
        if (href.startsWith('#')) {
          assert.ok(href.length > 1 && ids.has(href.slice(1)), `link ${href} has a target on the page`);
        } else if (!isExternal(href) && !/^(mailto|tel):/i.test(href)) {
          assert.ok(fs.existsSync(path.join(PUBLIC_DIR, localName(href))), `link ${href} leads to a file in public/`);
        }
      }
    });

    test(`${file}: every visible form control has a label`, () => {
      const labelled = new Set(page.tags.filter((t) => t.name === 'label' && t.attrs.for).map((t) => t.attrs.for));
      const controls = page.tags.filter((t) => FORM_CONTROLS.includes(t.name) && !['hidden', 'submit', 'button', 'reset'].includes(t.attrs.type));
      assert.ok(controls.length > 0, 'the page has form controls');
      for (const control of controls) {
        const named = (control.attrs.id && labelled.has(control.attrs.id)) || control.attrs['aria-label'] || control.attrs['aria-labelledby'];
        assert.ok(named, `${control.raw} has no label`);
      }
    });
  }

  test('the same CDN file carries the same integrity hash on every page', () => {
    const hashes = new Map();
    for (const file of PAGES) {
      for (const tag of pages[file].tags.filter((t) => t.attrs.integrity)) {
        const url = tag.attrs.src || tag.attrs.href;
        if (hashes.has(url)) assert.equal(tag.attrs.integrity, hashes.get(url), `${url} in ${file}`);
        hashes.set(url, tag.attrs.integrity);
      }
    }
    assert.ok(hashes.size >= 2, 'CDN files with integrity hashes were found');
  });

  test('shared.js is loaded on every page, before the scripts that use it', () => {
    for (const file of PAGES) {
      const order = pages[file].localScripts;
      assert.ok(order.includes('shared.js'), `${file} loads shared.js`);
      for (const script of order) {
        if (script === 'shared.js') continue;
        if (/window\.App\b/.test(readPublic(script))) {
          assert.ok(order.indexOf('shared.js') < order.indexOf(script), `${file}: shared.js comes before ${script}`);
        }
      }
      assert.equal(new Set(order).size, order.length, `${file}: no script is loaded twice`);
    }
  });

  test('a page that uses window.Admin or FullCalendar also loads what provides it', () => {
    for (const file of PAGES) {
      const page = pages[file];
      const sources = page.localScripts.map((s) => codeOf(readPublic(s))).join('\n');
      if (/window\.Admin\b/.test(sources.replace(/window\.Admin\s*=/g, ''))) {
        assert.ok(page.localScripts.includes('admin.js'), `${file} uses window.Admin and loads admin.js`);
      }
      if (/\bFullCalendar\b/.test(sources)) {
        assert.ok(page.scripts.some((s) => /fullcalendar/i.test(s.attrs.src || '')), `${file} uses FullCalendar and loads it`);
        assert.ok(page.ids.includes('calendar'), `${file} has the element the calendar is drawn in`);
      }
      assert.equal(/\bFullCalendar\b/.test(sources), file !== 'login.html', `${file}: ${file === 'login.html' ? 'has no calendar' : 'draws a calendar'}`);
    }
  });
});

describe('static pages: scripts and pages agree with each other', () => {
  test('each page loads the scripts written for it', () => {
    assert.deepEqual(pages['index.html'].localScripts, ['shared.js', 'script.js', 'calendar-public.js']);
    assert.deepEqual(pages['login.html'].localScripts, ['shared.js', 'login.js']);
    assert.deepEqual(pages['admin.html'].localScripts, ['shared.js', 'admin.js', 'calendar.js']);
    for (const script of publicScripts) assert.ok(pagesLoading(script).length > 0, `${script} is loaded by at least one page`);
  });

  for (const script of publicScripts) {
    test(`${script}: every getElementById / '#id' it uses exists in a page that loads it`, () => {
      const js = readPublic(script);
      const ids = idsUsedBy(js);
      const loadedBy = pagesLoading(script);
      const missing = ids.filter((id) => !loadedBy.some((file) => pages[file].ids.includes(id)));
      assert.deepEqual(missing, [], `ids used by ${script} but missing from ${loadedBy.join(', ') || '(no page loads it)'}`);
      // A script written for a single page must find its elements on that page.
      if (loadedBy.length === 1) {
        for (const id of ids) assert.ok(pages[loadedBy[0]].ids.includes(id), `#${id} in ${loadedBy[0]}`);
      }
    });

    test(`${script}: every '.class' selector it uses exists in a page that loads it`, () => {
      const loadedBy = pagesLoading(script);
      const missing = classesUsedBy(readPublic(script)).filter((name) => !loadedBy.some((file) => pages[file].classes.has(name)));
      assert.deepEqual(missing, [], `classes selected by ${script} but missing from ${loadedBy.join(', ')}`);
    });

    test(`${script}: every form field it reads (form.elements.x) exists in that form`, () => {
      const js = readPublic(script);
      const formOf = new Map([...js.matchAll(/(?:const|let|var)\s+(\w+)\s*=\s*document\.getElementById\(\s*['"]([^'"]+)['"]\s*\)/g)].map((m) => [m[1], m[2]]));
      const uses = [
        ...js.matchAll(/\b(\w+)\.elements\.(\w+)/g),
        ...js.matchAll(/\b(\w+)\.elements\[\s*['"]([^'"]+)['"]\s*\]/g),
      ].map((m) => ({ variable: m[1], field: m[2] }));
      for (const { variable, field } of uses) {
        const formId = formOf.get(variable);
        assert.ok(formId, `${script}: which form is "${variable}"?`);
        const forms = pagesLoading(script).flatMap((file) => pages[file].forms.filter((f) => f.id === formId));
        assert.ok(forms.length > 0, `${script}: form #${formId} exists`);
        assert.ok(forms.every((f) => f.controlNames.includes(field)), `${script}: form #${formId} has a field named "${field}"`);
      }
    });
  }

  test('the id checks above really looked at something', () => {
    const counts = Object.fromEntries(publicScripts.map((script) => [script, idsUsedBy(readPublic(script)).length]));
    assert.ok(counts['script.js'] >= 5, JSON.stringify(counts));
    assert.ok(counts['admin.js'] >= 15, JSON.stringify(counts));
    assert.ok(counts['login.js'] >= 3, JSON.stringify(counts));
    assert.ok(counts['calendar-public.js'] >= 4, JSON.stringify(counts));
    assert.ok(counts['calendar.js'] >= 1, JSON.stringify(counts));
    assert.ok(idsUsedBy(readPublic('script.js')).includes('contactForm'));
    assert.ok(classesUsedBy(readPublic('script.js')).includes('timezone-note'));
  });

  test('the page scripts never build HTML from strings or evaluate code', () => {
    for (const script of publicScripts) {
      const js = readPublic(script);
      assert.doesNotMatch(js, /\.innerHTML\b|\.outerHTML\b|insertAdjacentHTML|document\.write/, `${script}: text must be inserted as text`);
      assert.doesNotMatch(js, /\beval\s*\(|new\s+Function\s*\(|set(?:Timeout|Interval)\(\s*['"`]/, `${script}: no eval (the CSP forbids it)`);
    }
  });

  test('public/shared.js: APPOINTMENT_MINUTES and the service labels match config.js', () => {
    const App = loadSharedJs();
    assert.ok(App, 'shared.js defines window.App');
    assert.equal(App.APPOINTMENT_MINUTES, 60);
    assert.equal(App.APPOINTMENT_MINUTES, appConfig.APPOINTMENT_MINUTES);

    const labels = JSON.parse(JSON.stringify(App.SERVICE_LABELS));
    assert.deepEqual(Object.entries(labels), appConfig.SERVICES.map((s) => [s.value, s.label]), 'same services, same order, same labels');
    assert.deepEqual(Object.entries(labels), SERVICES.map((s) => [s.value, s.label]));
    assert.deepEqual(Object.keys(labels), [...appConfig.SERVICE_VALUES]);
    for (const { value, label } of appConfig.SERVICES) {
      assert.equal(App.serviceLabel(value), label);
      assert.equal(App.serviceLabel(value), appConfig.serviceLabel(value));
    }
    // The length is really used: an appointment drawn on the calendar ends 60 minutes after it starts.
    // The calendars run in UTC so that times are drawn as written, hence the "Z".
    assert.deepEqual(JSON.parse(JSON.stringify(App.eventTimes('2027-06-15', '09:30'))), { start: '2027-06-15T09:30:00Z', end: '2027-06-15T10:30:00Z' });
    assert.deepEqual(JSON.parse(JSON.stringify(App.eventTimes('2027-06-15', '23:30'))), { start: '2027-06-15T23:30:00Z', end: '2027-06-16T00:30:00Z' });
  });

  test('the service menus in index.html and admin.html offer exactly the services in config.js', () => {
    const expected = appConfig.SERVICES.map((s) => ({ value: s.value, label: s.label }));
    for (const [file, id] of [['index.html', 'booking-service'], ['admin.html', 'edit-service']]) {
      const select = pages[file].selects.find((s) => s.id === id);
      assert.ok(select, `${file} has <select id="${id}">`);
      const [placeholder, ...options] = select.options;
      assert.equal(placeholder.value, '', `${file}: the first option is the empty "choose one" entry`);
      assert.deepEqual(options, expected, `${file}: options of #${id}`);
    }
  });

  test('maxlength on the form fields matches what the server accepts', () => {
    const expected = {
      'contact-name': NAME_MAX, 'contact-email': EMAIL_MAX, 'contact-message': MESSAGE_MAX,
      'booking-name': NAME_MAX, 'booking-email': EMAIL_MAX, 'edit-name': NAME_MAX, 'edit-email': EMAIL_MAX,
    };
    let checked = 0;
    for (const [id, limit] of Object.entries(expected)) {
      const control = PAGES.flatMap((file) => pages[file].tags).find((t) => t.attrs.id === id);
      assert.ok(control, `#${id} exists`);
      if (control.attrs.maxlength === undefined) continue;
      assert.equal(Number(control.attrs.maxlength), limit, `maxlength of #${id}`);
      checked += 1;
    }
    assert.ok(checked > 0, 'at least one field declares maxlength');
  });

  test('the contact and booking forms are wired for the script: field names and submit buttons', () => {
    const index = pages['index.html'];
    const contact = index.forms.find((f) => f.id === 'contactForm');
    const booking = index.forms.find((f) => f.id === 'bookingForm');
    assert.deepEqual(contact.controlNames, ['name', 'email', 'message']);
    assert.deepEqual(booking.controlNames, ['fullname', 'email', 'service', 'date', 'time']);
    for (const formId of ['contactForm', 'bookingForm']) {
      const [form] = elementsOf(index.html, 'form').filter((f) => f.attrs.id === formId);
      assert.ok(tagsOf(form.body).some((t) => t.name === 'button' && t.attrs.type === 'submit'), `#${formId} has a submit button`);
      assert.equal(form.attrs.action, undefined, `#${formId} is sent by the script, not to another address`);
    }
  });
});

// =======================================================================================
// The database goes away
// =======================================================================================
describe('while the database is unreachable', () => {
  const QUICK_MS = 2000;

  test('/api/health says so: 503 and not "ok"', () => {
    const res = outage.healthWhenDown;
    assert.equal(res.status, 503);
    assert.match(contentType(res), /^application\/json\b/);
    assert.notEqual(res.data.status, 'ok');
    assertNoInternals(res.text, '/api/health');
  });

  test('everything that needs the database answers 503 {error} at once instead of hanging', async () => {
    const slot = { name: 'During Outage', email: 'during-outage@example.test', service: 'Development', date: dateInDays(9), time: '09:00' };
    const requests = [
      ['GET', '/api/public-appointments'], ['POST', '/api/appointments', slot], ['POST', '/api/login', { password: TEST_ADMIN_PASSWORD }], ['GET', '/api/session'],
      ['GET', '/api/appointments'], ['PUT', `/api/appointments/${outage.keptId}`, { time: '10:00' }], ['DELETE', `/api/appointments/${outage.keptId}`], ['GET', '/api/logs'],
    ];
    await Promise.all(requests.map(async ([method, url, json]) => {
      const { result: res, error, ms } = await timed(() => outage.admin.request(method, url, json ? { json } : {}));
      assert.equal(error, undefined, `${method} ${url}: ${error}`);
      assertJsonError(res, 503, `${method} ${url}`);
      assert.deepEqual(Object.keys(res.data), ['error'], `${method} ${url}`);
      assert.doesNotMatch(res.text, /mongo|ECONN|127\.0\.0\.1|topology/i, `${method} ${url}: no technical details`);
      assertSecurityHeaders(res, `${method} ${url}`);
      assert.ok(ms < QUICK_MS, `${method} ${url}: answered after ${ms} ms`);
    }));
  });

  test('the dashboard page is not handed out while sessions cannot be checked', async () => {
    for (const visitor of [outage.admin, client(outage.baseUrl)]) {
      const { result: res, ms } = await timed(() => visitor.get('/admin.html'));
      assert.equal(res.status, 503);
      assert.ok(!res.text.includes('Appointment Dashboard'));
      assertNoInternals(res.text, '/admin.html');
      assert.ok(ms < QUICK_MS, `answered after ${ms} ms`);
    }
  });

  test('what does not need the database still works: pages, settings and the contact form', async () => {
    const visitor = client(outage.baseUrl);
    for (const [url, onDisk] of [['/', 'index.html'], ['/login.html', 'login.html'], ['/style.css', 'style.css'], ['/shared.js', 'shared.js']]) {
      const { result: res, ms } = await timed(() => visitor.get(url));
      assert.equal(res.status, 200, url);
      assert.equal(res.text, readPublic(onDisk), url);
      assert.ok(ms < QUICK_MS, `${url}: answered after ${ms} ms`);
    }
    assert.equal((await visitor.get('/api/config')).data?.timezone, TEST_TIMEZONE);
    const sent = await visitor.post('/api/contact', { name: 'Outage Writer', email: 'outage@example.test', message: 'Your calendar is down.' });
    assert.equal(sent.status, 200, sent.text);
    assert.ok(await outageMail.waitFor((m) => m.replyTo.includes('outage@example.test')), 'the message was delivered');
  });

  test('when the database is back the server recovers by itself and nothing was lost or half-done', { timeout: 80000 }, async () => {
    const { result, error } = await recovery;
    if (error) throw error;
    const { app, during, health, list, booked } = result;
    assertJsonError(during, 503, 'a booking during the outage');
    assert.deepEqual(health.data, { status: 'ok' });
    assert.equal(list.status, 200, 'the session from before the outage is still valid');
    assert.deepEqual(list.data.map((a) => [a.id, a.email, a.date, a.time]), [[app.keptId, app.kept.email, app.kept.date, app.kept.time]]);
    assert.equal(booked.status, 201, booked.text);
  });

  // The connections stay open but nothing comes back, as when a firewall or a failing network
  // drops the packets. Nobody should wait much longer than the 10 seconds a busy schedule may take.
  test('a database that stops answering without closing the connection: 503 within about 10 seconds, no hanging', { timeout: 60000 }, async () => {
    const problems = [];
    for (const { label, outcome } of await stalledDatabase) {
      if (outcome === TIMED_OUT) problems.push(`${label}: no answer after ${DATABASE_WAIT_MS / 1000} s`);
      else if (outcome.error) problems.push(`${label}: ${outcome.error}`);
      else if (outcome.result.status !== 503 || typeof outcome.result.data?.error !== 'string') problems.push(`${label}: ${outcome.result.status} ${outcome.result.text}`);
    }
    assert.deepEqual(problems, []);
  });
});

// =======================================================================================
// Startup
// =======================================================================================
// Every test in this group starts its own server and looks at nothing else, so they run at the same time.
describe('startup: settings that stop the server, and HOST', { concurrency: 7 }, () => {
  for (const [label, mutate] of [
    ['is not set at all', (env) => { delete env.MONGO_URI; }],
    ['is an empty string', (env) => { env.MONGO_URI = ''; }],
  ]) {
    test(`MONGO_URI ${label}: exits with code 1 and a message that mentions MONGO_URI`, { timeout: 60000 }, async () => {
      const env = await ownEnv();
      mutate(env);
      const server = spawnOwnServer(env);
      const exit = await server.waitForExit(20000);
      assertStartupFailure(server, exit, 'MONGO_URI missing');
      assert.match(server.output(), /MONGO_URI/);
      assert.doesNotMatch(server.output(), /MongoDB connected/);
      await assert.rejects(fetch(`${server.baseUrl}/api/health`), 'nothing is listening on its port');
    });
  }

  test('MONGO_URI is not a database address at all: exits with code 1 and a clear message', { timeout: 60000 }, async () => {
    const env = await ownEnv();
    env.MONGO_URI = 'not-a-database-address';
    const server = spawnOwnServer(env);
    const exit = await server.waitForExit(20000);
    assertStartupFailure(server, exit, 'unusable MONGO_URI');
    assert.match(server.output(), /mongo/i);
  });

  test('port already in use by another copy of the app: exits with code 1 and never says "Server running"', { timeout: 60000 }, async () => {
    const env = await ownEnv({ port: stack.app.port });
    const server = spawnOwnServer(env);
    const exit = await server.waitForExit(30000);
    assertStartupFailure(server, exit, 'port in use');
    assert.match(server.output(), /port/i);
    assert.match(server.output(), /in use/i);
    assert.ok(server.output().includes(String(stack.app.port)), 'the message names the port');

    // The server that owns the port is unharmed.
    const res = await client(stack.baseUrl).get('/api/health');
    assert.deepEqual(res.data, { status: 'ok' });
    assert.equal(stack.app.exited(), null);
  });

  test('port already in use by some other program: exits with code 1 and never says "Server running"', { timeout: 60000 }, async () => {
    const blocker = net.createServer((socket) => socket.destroy());
    const port = await listen(blocker, 0, '127.0.0.1'); // the address the rig's HOST setting makes the app use
    try {
      const server = spawnOwnServer(await ownEnv({ port }));
      const exit = await server.waitForExit(30000);
      assertStartupFailure(server, exit, 'port in use');
      assert.match(server.output(), /in use/i);
    } finally {
      await new Promise((resolve) => blocker.close(resolve));
    }
  });

  // HOST empty means every address of the computer. No test starts a server like that, because it
  // could be reached from other devices; what is checked is that HOST is really obeyed.
  test('HOST: the server listens on that address only', { timeout: 90000 }, async (t) => {
    const lanAddresses = Object.values(os.networkInterfaces()).flat().filter((a) => a && !a.internal && a.family === 'IPv4').map((a) => a.address);
    assert.equal(await canConnect('127.0.0.1', stack.app.port), true, 'the rig sets HOST=127.0.0.1');
    const reachable = await Promise.all(lanAddresses.map((address) => canConnect(address, stack.app.port)));
    assert.deepEqual(lanAddresses.filter((_, i) => reachable[i]), [], 'with HOST=127.0.0.1 the server is not reachable on the network');

    let other = null;
    for (const address of ['::1', '127.0.0.2']) {
      const probe = net.createServer();
      if (await listen(probe, 0, address).then(() => true, () => false)) other ??= address;
      if (probe.listening) await new Promise((resolve) => probe.close(resolve));
    }
    if (!other) return t.skip('this computer has only one loopback address');
    for (let attempt = 1; ; attempt += 1) {
      const { server, ready } = await startOwnServer(() => ownEnv({ extra: { HOST: other } }));
      try {
        assert.ok(ready, `HOST=${other}: reachable on that address\n${server.output()}`);
        assert.match(server.stdout, /Server running/);
        // Another program may happen to use the same port number on 127.0.0.1: try another port then.
        if (await canConnect('127.0.0.1', new URL(server.baseUrl).port) && attempt < 3) continue;
        assert.equal(await canConnect('127.0.0.1', new URL(server.baseUrl).port), false, `HOST=${other} is not reachable on 127.0.0.1`);
        return;
      } finally {
        await server.stop();
      }
    }
  });

  test('HOST is not an address of this computer: exits with code 1 and never says "Server running"', { timeout: 60000 }, async () => {
    const server = spawnOwnServer(await ownEnv({ extra: { HOST: '192.0.2.1' } })); // reserved for documentation, never assigned
    const exit = await server.waitForExit(20000);
    assertStartupFailure(server, exit, 'unusable HOST');
    assert.match(server.stderr, /error/i, 'says that the server could not start');
  });
});

describe('startup', () => {
  test('with every setting present the server starts without warnings', () => {
    const log = stack.app.logs.join('');
    assert.match(log, /MongoDB connected/);
    assert.match(log, /Server running/);
    assert.ok(log.includes(String(stack.app.port)), 'the log names the port');
    assert.doesNotMatch(log, /⚠|warn|not set|not configured|error/i, log);
  });

  test('unreachable database (mongodb://127.0.0.1:1/x): exits with code 1 within about 15 s', { timeout: 90000 }, async () => {
    const exit = await unreachableDb.result;
    assertStartupFailure(unreachableDb, exit, 'unreachable database');
    assert.ok(exit.ms <= 17000, `gave up after ${exit.ms} ms`);
    assert.match(unreachableDb.output(), /mongo|database/i, 'the message says what could not be reached');
    assert.doesNotMatch(unreachableDb.output(), /MongoDB connected/);
    await assert.rejects(fetch(`${unreachableDb.baseUrl}/api/health`), 'nothing is listening on its port');
  });

  test('unreachable database with a password in MONGO_URI: the password is not printed', { timeout: 90000 }, async () => {
    const exit = await unreachableDbWithPassword.result;
    assertStartupFailure(unreachableDbWithPassword, exit, 'unreachable database');
    assert.ok(exit.ms <= 17000, `gave up after ${exit.ms} ms`);
    assert.ok(!unreachableDbWithPassword.output().includes(DB_PASSWORD_THAT_MUST_NOT_BE_PRINTED), 'the database password must not appear in the output');
  });

  test('ADMIN_PASSWORD missing: starts with a warning, the site works and nobody can log in', { timeout: 90000 }, async () => {
    const { server, ready } = await startOwnServer(async () => {
      const env = await ownEnv();
      delete env.ADMIN_PASSWORD;
      return env;
    });
    try {
      assert.ok(ready, `the server should start:\n${server.output()}`);
      assert.match(server.stdout, /Server running/);
      assert.match(server.output(), /ADMIN_PASSWORD/, 'a warning that names the missing setting');
      assert.doesNotMatch(server.output(), /Email is not configured|TIMEZONE is not set/i, 'no warnings about settings that are present');
      assert.equal(server.exit, null, 'still running');

      const visitor = client(server.baseUrl);
      assert.deepEqual((await visitor.get('/api/health')).data, { status: 'ok' });
      assert.equal((await visitor.get('/')).status, 200);

      for (const body of [{ password: '' }, { password: TEST_ADMIN_PASSWORD }, { password: 'undefined' }, {}, { password: null }]) {
        const res = await visitor.post('/api/login', body);
        assertJsonError(res, 503, `login with ${JSON.stringify(body)}`);
        assert.deepEqual(res.headers.getSetCookie().filter((c) => /^admin_session=[^;]/.test(c)), [], 'no session cookie');
      }
      assert.deepEqual((await visitor.get('/api/session')).data, { authenticated: false });
      assert.equal((await visitor.get('/api/appointments')).status, 401);
      assert.equal((await visitor.get('/api/logs')).status, 401);
      assert.equal((await visitor.get('/admin.html')).status, 302);

      const booking = await visitor.post('/api/appointments', { name: 'No Admin', email: 'no-admin@example.test', service: 'Web Design', date: dateInDays(5), time: '13:00' });
      assert.equal(booking.status, 201, booking.text);
      assert.equal(booking.data.emailSent, true, 'email still works');
    } finally {
      await server.stop();
    }
  });

  test('email not configured (EMAIL_HOST empty): starts with a warning', () => {
    const log = noEmail.logs.join('');
    assert.match(log, /Server running/);
    assert.match(log, /email/i);
    assert.match(log, /not configured|not set|disabled/i, 'a warning that email is off');
    assert.doesNotMatch(log, /ADMIN_PASSWORD/, 'no warning about settings that are present');
    assert.equal(noEmail.exited(), null, 'still running');
  });

  test('email not configured (EMAIL_HOST empty): bookings succeed with emailSent:false and nothing is sent', async () => {
    stack.mail.clear();
    const visitor = client(noEmail.baseUrl);
    const booking = { name: 'No Mail Booker', email: 'nomail-booking@example.test', service: 'Development', date: dateInDays(4), time: '11:00' };
    const res = await visitor.post('/api/appointments', booking);
    assert.equal(res.status, 201, res.text);
    assert.deepEqual(Object.keys(res.data).sort(), ['appointmentId', 'emailSent', 'success']);
    assert.equal(res.data.success, true);
    assert.equal(res.data.emailSent, false);
    assert.match(res.data.appointmentId, /^[0-9a-f]{24}$/);

    const slots = await visitor.get(`/api/public-appointments?from=${booking.date}&to=${booking.date}`);
    assert.deepEqual(slots.data, [{ service: 'Development', date: booking.date, time: '11:00' }], 'the booking was saved');

    const admin = client(noEmail.baseUrl);
    assert.equal((await admin.login()).status, 200, 'the admin can still log in');
    const list = await admin.get('/api/appointments');
    assert.equal(list.data.length, 1);
    assert.equal(list.data[0].id, res.data.appointmentId);
    assert.equal(list.data[0].email, booking.email);

    await sleep(300);
    assert.equal(stack.mail.messages.length, 0, 'no email was attempted');
  });

  test('only the required settings present: starts, warns about the admin password and email, and the site works', { timeout: 90000 }, async () => {
    const { server, ready } = await startOwnServer(async () => {
      const env = await ownEnv();
      for (const key of ['ADMIN_PASSWORD', 'EMAIL_HOST', 'EMAIL_PORT', 'EMAIL_SECURE', 'EMAIL_USER', 'EMAIL_PASS', 'CONTACT_EMAIL', 'TIMEZONE',
        'TRUST_PROXY', 'SESSION_HOURS', 'LOGIN_MAX_ATTEMPTS', 'LOGIN_WINDOW_MINUTES', 'BOOKINGS_PER_HOUR', 'CONTACT_PER_HOUR']) delete env[key];
      return env;
    });
    try {
      assert.ok(ready, `the server should start:\n${server.output()}`);
      assert.match(server.stdout, /Server running/);
      assert.match(server.output(), /ADMIN_PASSWORD/);
      assert.match(server.output(), /email/i);
      assert.equal(server.exit, null, 'still running');

      const visitor = client(server.baseUrl);
      assert.deepEqual((await visitor.get('/api/health')).data, { status: 'ok' });
      const cfg = await visitor.get('/api/config');
      assert.equal(cfg.status, 200);
      assert.doesNotThrow(() => new Intl.DateTimeFormat('en-US', { timeZone: cfg.data.timezone }), 'a usable timezone was chosen');
      assert.deepEqual(cfg.data.services, SERVICES);

      stack.mail.clear();
      const booking = await visitor.post('/api/appointments', { name: 'Bare Minimum', email: 'bare@example.test', service: 'SEO', date: dateInDays(5), time: '10:00' });
      assert.equal(booking.status, 201, booking.text);
      assert.equal(booking.data.emailSent, false);
      assertJsonError(await visitor.post('/api/contact', { name: 'Bare Minimum', email: 'bare@example.test', message: 'Hello' }), 503, 'contact without email settings');
      assertJsonError(await visitor.post('/api/login', { password: '' }), 503, 'login without ADMIN_PASSWORD');
      await sleep(200);
      assert.equal(stack.mail.messages.length, 0);
    } finally {
      await server.stop();
    }
  });

  test('an unknown TIMEZONE never leaves the site with an unusable timezone', { timeout: 90000 }, async () => {
    const { server, ready } = await startOwnServer(() => ownEnv({ extra: { TIMEZONE: 'Not/A_Real_Zone' } }));
    try {
      if (!ready) {
        // Refusing to start is acceptable, as long as it says why.
        const exit = server.exit ?? await server.waitForExit(1000);
        assert.equal(exit.code, 1, server.output());
        assert.match(server.output(), /TIMEZONE/);
        return;
      }
      assert.match(server.output(), /TIMEZONE/, 'a warning that names the setting');
      const cfg = await client(server.baseUrl).get('/api/config');
      assert.equal(cfg.status, 200);
      assert.notEqual(cfg.data.timezone, 'Not/A_Real_Zone');
      assert.doesNotThrow(() => new Intl.DateTimeFormat('en-US', { timeZone: cfg.data.timezone }));
      assert.match(cfg.data.today, /^\d{4}-\d{2}-\d{2}$/);
      assert.equal(cfg.data.today, todayIn(cfg.data.timezone));
    } finally {
      await server.stop();
    }
  });
});
