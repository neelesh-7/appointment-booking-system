import path from 'node:path';
import { fileURLToPath } from 'node:url';
import express from 'express';
import mongoose from 'mongoose';

import { config, SERVICES, APPOINTMENT_MINUTES, MAX_DAYS_AHEAD } from './config.js';
import {
  createAppointment,
  updateAppointment,
  deleteAppointment,
  getAppointments,
  getPublicSlots,
  getLogs,
  isDBConnected,
  ConflictError,
  NotFoundError,
  BusyError,
  SkippedTimeError,
} from './db.js';
import { isEmailConfigured, sendConfirmationEmail, sendContactEmail } from './email.js';
import {
  requireAdmin,
  isCorrectPassword,
  isLoggedIn,
  isHttps,
  startSession,
  endSession,
  createRateLimiter,
  clientKey,
} from './auth.js';
import { validateBooking, validateAppointmentUpdate, validateContact, isValidId } from './validation.js';
import { addDays, isValidDate, timezoneLabel, todayIn } from './time.js';

const ROOT_DIR = path.dirname(fileURLToPath(import.meta.url));
const PUBLIC_DIR = path.join(ROOT_DIR, 'public');
// The dashboard page lives outside the public folder, so no address can reach it without logging in.
const VIEWS_DIR = path.join(ROOT_DIR, 'views');
const HOUR_MS = 60 * 60 * 1000;
const UNAVAILABLE = 'The booking system is temporarily unavailable. Please try again in a few minutes.';

const CONTENT_SECURITY_POLICY = [
  "default-src 'self'",
  "script-src 'self' https://cdn.jsdelivr.net",
  "style-src 'self' 'unsafe-inline' https://cdn.jsdelivr.net",
  "font-src 'self' data: https://cdn.jsdelivr.net",
  "img-src 'self' data:",
  "connect-src 'self'",
  "object-src 'none'",
  "base-uri 'self'",
  "form-action 'self'",
  "frame-ancestors 'none'",
].join('; ');

function securityHeaders(req, res, next) {
  res.setHeader('Content-Security-Policy', CONTENT_SECURITY_POLICY);
  res.setHeader('X-Content-Type-Options', 'nosniff');
  res.setHeader('X-Frame-Options', 'DENY');
  res.setHeader('Referrer-Policy', 'strict-origin-when-cross-origin');
  if (isHttps(req)) res.setHeader('Strict-Transport-Security', 'max-age=15552000');
  next();
}

// The site only talks to its own API. A browser request that changes something and
// comes from another site is refused. Browsers say where a request comes from in
// Sec-Fetch-Site, which pages cannot forge and proxies do not change. For browsers that
// do not send it, the Origin header is compared with this site's own host name.
function sameOriginOnly(req, res, next) {
  if (['GET', 'HEAD', 'OPTIONS'].includes(req.method)) return next();
  const fetchSite = req.headers['sec-fetch-site'];
  if (fetchSite === 'same-origin' || fetchSite === 'none') return next();
  const origin = req.headers.origin;
  if (origin || fetchSite) {
    let originHost = null;
    try { originHost = new URL(origin).host; } catch { /* missing or malformed Origin header */ }
    const forwardedHost = String(req.headers['x-forwarded-host'] || '').split(',')[0].trim();
    const ownHosts = [req.headers.host, forwardedHost].filter(Boolean);
    if (fetchSite || !originHost || !ownHosts.includes(originHost)) {
      return res.status(403).json({ error: 'Cross-site requests are not allowed.' });
    }
  }
  next();
}

// While the database is unreachable, answer at once instead of leaving people waiting.
function requireDatabase(req, res, next) {
  if (isDBConnected()) return next();
  res.status(503).json({ error: UNAVAILABLE });
}

function tooManyRequests(res, seconds, what) {
  res.setHeader('Retry-After', String(seconds));
  const minutes = Math.ceil(seconds / 60);
  res.status(429).json({ error: `Too many ${what}. Please try again in ${minutes} minute${minutes === 1 ? '' : 's'}.` });
}

export function createApp() {
  const app = express();
  app.disable('x-powered-by');
  if (config.trustProxy) app.set('trust proxy', config.trustProxy);

  const loginFailures = createRateLimiter({ max: config.limits.loginAttempts, windowMs: config.limits.loginWindowMinutes * 60000 });
  const bookingLimiter = createRateLimiter({ max: config.limits.bookingsPerHour, windowMs: HOUR_MS });
  const contactLimiter = createRateLimiter({ max: config.limits.contactPerHour, windowMs: HOUR_MS });

  // Rate limits are per visitor address. Behind a reverse proxy that only works when
  // TRUST_PROXY is set, so say so once instead of silently treating everyone as one visitor.
  let warnedAboutProxy = false;
  app.use((req, res, next) => {
    if (!warnedAboutProxy && !config.trustProxy && req.headers['x-forwarded-for']) {
      warnedAboutProxy = true;
      console.warn('⚠️  Requests are arriving through a proxy but TRUST_PROXY is not set. Set TRUST_PROXY=1 so rate limits apply per visitor.');
    }
    next();
  });

  app.use(securityHeaders);
  app.use('/api', (req, res, next) => {
    res.setHeader('Cache-Control', 'no-store');
    next();
  });
  app.use('/api', sameOriginOnly);
  app.use(express.json({ limit: '10kb' }));

  app.get('/api/health', (req, res) => {
    const up = isDBConnected();
    res.status(up ? 200 : 503).json({ status: up ? 'ok' : 'unavailable' });
  });

  app.use(['/api/appointments', '/api/public-appointments', '/api/login', '/api/logout', '/api/session', '/api/logs'], requireDatabase);

  // 🟢 Public: site settings (the pages use the timezone and the bookable dates)
  app.get('/api/config', (req, res) => {
    const today = todayIn(config.timezone);
    res.json({
      services: SERVICES,
      appointmentMinutes: APPOINTMENT_MINUTES,
      timezone: config.timezone,
      timezoneLabel: timezoneLabel(config.timezone),
      today,
      lastBookableDate: addDays(today, MAX_DAYS_AHEAD),
    });
  });

  // 🟢 Public: booked slots without any personal information.
  // Optional ?from=YYYY-MM-DD&to=YYYY-MM-DD limits the range (the calendar asks for what it shows).
  app.get('/api/public-appointments', async (req, res) => {
    const today = todayIn(config.timezone);
    const from = isValidDate(req.query.from) ? req.query.from : addDays(today, -31);
    const to = isValidDate(req.query.to) ? req.query.to : addDays(today, MAX_DAYS_AHEAD + 1);
    res.json(await getPublicSlots({ from, to }));
  });

  // 🟢 Public: book an appointment
  app.post('/api/appointments', async (req, res) => {
    const check = validateBooking(req.body, { timezone: config.timezone });
    if (!check.ok) return res.status(400).json({ error: check.error, fields: check.fields });

    const key = clientKey(req);
    const wait = bookingLimiter.retryAfter(key);
    if (wait) return tooManyRequests(res, wait, 'booking requests');

    // Counted before the booking is made, so a burst of simultaneous requests cannot slip
    // past the limit, and taken back if no booking comes of it.
    bookingLimiter.record(key);
    let appointment;
    try {
      appointment = await createAppointment(check.value);
    } catch (err) {
      bookingLimiter.undo(key);
      throw err;
    }

    let emailSent = false;
    if (isEmailConfigured()) {
      try {
        await sendConfirmationEmail(appointment);
        emailSent = true;
      } catch (err) {
        console.error(`Confirmation email for appointment ${appointment.id} failed:`, err.message);
      }
    }
    res.status(201).json({ success: true, appointmentId: appointment.id, emailSent });
  });

  // 🟢 Public: contact form
  app.post('/api/contact', async (req, res) => {
    const check = validateContact(req.body);
    if (!check.ok) return res.status(400).json({ error: check.error, fields: check.fields });

    const key = clientKey(req);
    const wait = contactLimiter.retryAfter(key);
    if (wait) return tooManyRequests(res, wait, 'messages');

    if (!isEmailConfigured() || !config.email.contactTo) {
      return res.status(503).json({ error: 'Messages cannot be sent right now. Please try again later.' });
    }
    contactLimiter.record(key);
    try {
      await sendContactEmail(check.value);
    } catch (err) {
      console.error('Contact message could not be delivered:', err.message);
      return res.status(502).json({ error: 'Your message could not be sent. Please try again later.' });
    }
    res.json({ success: true });
  });

  // 🔐 Admin login / logout
  app.post('/api/login', async (req, res) => {
    const key = clientKey(req);
    const wait = loginFailures.retryAfter(key);
    if (wait) return tooManyRequests(res, wait, 'failed login attempts');

    if (!config.adminPassword) {
      return res.status(503).json({ error: 'Admin login is not set up.' });
    }
    if (!isCorrectPassword(req.body?.password)) {
      loginFailures.record(key);
      return res.status(401).json({ error: 'Incorrect password' });
    }
    loginFailures.reset(key);
    await startSession(req, res);
    res.json({ success: true });
  });

  app.post('/api/logout', async (req, res) => {
    await endSession(req, res);
    res.json({ success: true });
  });

  app.get('/api/session', async (req, res) => {
    res.json({ authenticated: await isLoggedIn(req) });
  });

  // 🔐 Admin: view, edit and delete appointments
  app.get('/api/appointments', requireAdmin, async (req, res) => {
    res.json(await getAppointments());
  });

  app.put('/api/appointments/:id', requireAdmin, async (req, res) => {
    if (!isValidId(req.params.id)) return res.status(400).json({ error: 'Invalid appointment id.' });
    const check = validateAppointmentUpdate(req.body);
    if (!check.ok) return res.status(400).json({ error: check.error, fields: check.fields });
    const appointment = await updateAppointment(req.params.id, check.value);
    res.json({ success: true, appointment });
  });

  app.delete('/api/appointments/:id', requireAdmin, async (req, res) => {
    if (!isValidId(req.params.id)) return res.status(400).json({ error: 'Invalid appointment id.' });
    await deleteAppointment(req.params.id);
    res.json({ success: true });
  });

  // 🔐 Admin: booking history
  app.get('/api/logs', requireAdmin, async (req, res) => {
    res.json(await getLogs());
  });

  app.use('/api', (req, res) => {
    res.status(404).json({ error: 'Not found' });
  });

  // The dashboard page is only served to a logged-in admin, and the login page sends
  // an admin who is already logged in straight to the dashboard.
  app.get(['/admin', '/admin.html'], async (req, res) => {
    res.setHeader('Cache-Control', 'no-store');
    if (!isDBConnected()) return res.status(503).type('text/plain').send(UNAVAILABLE);
    if (!(await isLoggedIn(req))) return res.redirect('/login.html');
    if (req.path !== '/admin.html') return res.redirect('/admin.html');
    res.sendFile('admin.html', { root: VIEWS_DIR });
  });
  app.get(['/login', '/login.html'], async (req, res, next) => {
    res.setHeader('Cache-Control', 'no-store');
    if (isDBConnected() && await isLoggedIn(req)) return res.redirect('/admin.html');
    if (req.path === '/login') return res.redirect('/login.html');
    next();
  });

  // No automatic "add a slash" redirects: a crafted address could turn one into a link off the site.
  app.use(express.static(PUBLIC_DIR, { redirect: false }));
  app.use((req, res) => {
    res.status(404).type('text/plain').send('Page not found');
  });

  // Every error ends up here and is answered as JSON without internal details.
  app.use((err, req, res, next) => {
    if (res.headersSent) return next(err);
    res.type('json');
    if (err instanceof ConflictError) return res.status(409).json({ error: err.message });
    if (err instanceof NotFoundError) return res.status(404).json({ error: err.message });
    if (err instanceof BusyError) return res.status(503).json({ error: err.message });
    if (err instanceof SkippedTimeError) return res.status(400).json({ error: err.message, fields: { time: err.message } });
    if (err instanceof mongoose.Error.ValidationError) {
      return res.status(400).json({ error: 'This appointment has missing details. Open it and fill in every field.' });
    }
    if (err?.type === 'entity.parse.failed') return res.status(400).json({ error: 'The request was not valid JSON.' });
    if (err?.type === 'entity.too.large') return res.status(413).json({ error: 'The request is too large.' });
    if (err?.status >= 400 && err?.status < 500) return res.status(err.status).json({ error: 'Bad request' });
    if (!isDBConnected() || /^(Mongo)?(ServerSelection|Network|NotConnected|TopologyClosed|PoolCleared)/.test(err?.name)) {
      console.error('Database unreachable:', err.message);
      return res.status(503).json({ error: UNAVAILABLE });
    }
    console.error('Unexpected error:', err);
    res.status(500).json({ error: 'Something went wrong on our side. Please try again.' });
  });

  return app;
}
