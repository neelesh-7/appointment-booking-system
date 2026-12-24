// Admin authentication: password login, a server-side session behind an HttpOnly cookie,
// and small in-memory rate limiters.
import crypto from 'node:crypto';
import net from 'node:net';
import { config } from './config.js';
import { createSession, deleteSession, isSessionValid } from './db.js';

const SESSION_COOKIE = 'admin_session';

// Compares in constant time. Always false when no admin password is configured.
export function isCorrectPassword(candidate) {
  if (!config.adminPassword || typeof candidate !== 'string') return false;
  const a = crypto.createHash('sha256').update(candidate).digest();
  const b = crypto.createHash('sha256').update(config.adminPassword).digest();
  return crypto.timingSafeEqual(a, b);
}

function readCookie(req, name) {
  const header = req.headers.cookie;
  if (!header) return null;
  for (const part of header.split(';')) {
    const eq = part.indexOf('=');
    if (eq === -1) continue;
    if (part.slice(0, eq).trim() === name) return part.slice(eq + 1).trim();
  }
  return null;
}

// True when the visitor reached the site over HTTPS, directly or through a proxy.
export function isHttps(req) {
  const forwarded = String(req.headers['x-forwarded-proto'] || '').split(',')[0].trim();
  return req.secure || forwarded === 'https';
}

function cookieAttributes(req, maxAgeSeconds) {
  const attrs = ['Path=/', 'HttpOnly', 'SameSite=Strict', `Max-Age=${maxAgeSeconds}`];
  if (isHttps(req)) attrs.push('Secure');
  return attrs.join('; ');
}

// Sessions remember which password created them, so changing ADMIN_PASSWORD logs everyone out.
function passwordFingerprint() {
  return crypto.createHash('sha256').update(`session:${config.adminPassword}`).digest('hex').slice(0, 32);
}

export async function startSession(req, res) {
  const token = await createSession(config.sessionHours, passwordFingerprint());
  res.setHeader('Set-Cookie', `${SESSION_COOKIE}=${token}; ${cookieAttributes(req, config.sessionHours * 3600)}`);
}

export async function endSession(req, res) {
  await deleteSession(readCookie(req, SESSION_COOKIE));
  res.setHeader('Set-Cookie', `${SESSION_COOKIE}=; ${cookieAttributes(req, 0)}`);
}

export function isLoggedIn(req) {
  if (!config.adminPassword) return Promise.resolve(false);
  return isSessionValid(readCookie(req, SESSION_COOKIE), passwordFingerprint());
}

export async function requireAdmin(req, res, next) {
  if (await isLoggedIn(req)) return next();
  res.status(401).json({ error: 'Please log in.' });
}

// Counts events per key (an IP address) inside a sliding window.
export function createRateLimiter({ max, windowMs }) {
  const hits = new Map();

  function recent(key, now) {
    const list = (hits.get(key) || []).filter((t) => now - t < windowMs);
    if (list.length) hits.set(key, list); else hits.delete(key);
    return list;
  }

  const sweep = setInterval(() => {
    const now = Date.now();
    for (const key of hits.keys()) recent(key, now);
  }, Math.min(windowMs, 60000));
  sweep.unref();

  return {
    // Seconds until the key may try again, or 0 when it is under the limit.
    retryAfter(key) {
      const now = Date.now();
      const list = recent(key, now);
      if (list.length < max) return 0;
      return Math.max(1, Math.ceil((list[0] + windowMs - now) / 1000));
    },
    record(key) {
      const now = Date.now();
      const list = recent(key, now);
      list.push(now);
      hits.set(key, list);
    },
    // Takes back the latest record, for an event that turned out not to count.
    undo(key) {
      const list = recent(key, Date.now());
      list.pop();
      if (!list.length) hits.delete(key);
    },
    reset(key) {
      hits.delete(key);
    },
  };
}

// Who a request counts for. An IPv6 connection normally comes with a whole block of
// addresses (a /64), so all of them count as one visitor; otherwise every request could
// use a new address and never reach a limit.
export function clientKey(req) {
  const ip = req.ip || req.socket?.remoteAddress || 'unknown';
  if (!net.isIPv6(ip) || ip.toLowerCase().startsWith('::ffff:')) return ip;
  const [head, tail] = ip.split('%')[0].split('::');
  const groups = (part) => (part ? part.split(':') : []);
  const missing = tail === undefined ? 0 : 8 - groups(head).length - groups(tail).length;
  return [...groups(head), ...Array(Math.max(0, missing)).fill('0'), ...groups(tail)]
    .slice(0, 4)
    .map((group) => Number.parseInt(group, 16).toString(16))
    .join(':');
}
