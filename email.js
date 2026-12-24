import nodemailer from 'nodemailer';
import { config, serviceLabel } from './config.js';
import { formatForPeople } from './time.js';

const BRAND = 'Stellar Web';

export function isEmailConfigured() {
  return Boolean(config.email.host && config.email.user);
}

let transporter = null;
function getTransporter() {
  if (!isEmailConfigured()) {
    throw new Error('Email is not configured (set EMAIL_HOST, EMAIL_PORT, EMAIL_USER and EMAIL_PASS).');
  }
  if (!transporter) {
    transporter = nodemailer.createTransport({
      host: config.email.host,
      port: config.email.port,
      secure: config.email.secure,
      auth: { user: config.email.user, pass: config.email.pass },
      // Fail quickly instead of leaving a visitor's booking request hanging.
      connectionTimeout: 10000,
      greetingTimeout: 10000,
      socketTimeout: 20000,
    });
  }
  return transporter;
}

// Anything typed by a visitor is escaped before it goes into an HTML email.
export function escapeHtml(value) {
  return String(value ?? '')
    .replace(/&/g, '&amp;')
    .replace(/</g, '&lt;')
    .replace(/>/g, '&gt;')
    .replace(/"/g, '&quot;')
    .replace(/'/g, '&#39;');
}

const from = () => `"${BRAND}" <${config.email.user}>`;

export async function sendConfirmationEmail({ name, email, service, date, time }) {
  const what = serviceLabel(service);
  const when = formatForPeople(date, time, config.timezone);
  await getTransporter().sendMail({
    from: from(),
    to: email,
    subject: 'Your Appointment is Confirmed ✅',
    text: `Thanks for booking, ${name}!\n\nYour ${what} appointment is scheduled for ${when}.\n\nWe'll see you then 🚀\n\n${BRAND}`,
    html: `
      <h2>Thanks for booking, ${escapeHtml(name)}!</h2>
      <p>Your <b>${escapeHtml(what)}</b> appointment is scheduled for <b>${escapeHtml(when)}</b>.</p>
      <p>We'll see you then 🚀</p>
    `,
  });
}

export async function sendReminderEmail({ name, email, service, date, time }) {
  const what = serviceLabel(service);
  const when = formatForPeople(date, time, config.timezone);
  await getTransporter().sendMail({
    from: from(),
    to: email,
    subject: `Reminder: Your ${what} Appointment`,
    text: `Hi ${name},\n\nThis is a friendly reminder that your ${what} appointment is scheduled for ${when}.\n\nSee you soon!\n\n${BRAND}`,
    html: `
      <p>Hi ${escapeHtml(name)},</p>
      <p>This is a friendly reminder that your <strong>${escapeHtml(what)}</strong> appointment is scheduled for <strong>${escapeHtml(when)}</strong>.</p>
      <p>See you soon!</p>
    `,
  });
}

// A message from the public contact form, delivered to the business inbox.
export async function sendContactEmail({ name, email, message }) {
  await getTransporter().sendMail({
    from: from(),
    to: config.email.contactTo,
    replyTo: { name, address: email },
    subject: `New website message from ${name}`,
    text: `From: ${name} <${email}>\n\n${message}`,
    html: `
      <p><strong>From:</strong> ${escapeHtml(name)} &lt;${escapeHtml(email)}&gt;</p>
      <p style="white-space: pre-wrap;">${escapeHtml(message)}</p>
    `,
  });
}
