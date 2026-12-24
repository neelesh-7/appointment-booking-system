# 🗓️ Appointment Booking System

A full-stack booking system for a small business. Visitors pick an open time on a live calendar and book it; they get an email confirmation straight away and a reminder the day before. The owner manages every appointment from a password-protected dashboard.

Built with Node.js, Express, MongoDB (Mongoose), Nodemailer and FullCalendar. The frontend is plain HTML, CSS and JavaScript.

---

## 🔧 Features

**For visitors**

- 📅 Book an appointment with a short form, or click a free time on the calendar to fill it in
- 👀 Live calendar of booked times that never shows who booked them
- 🚫 Double-booking prevention: two appointments for the same service can never overlap, even when requests arrive at the same instant
- 📧 Confirmation email on booking and a reminder about 24 hours before
- ✉️ Contact form that delivers the message to the business inbox
- 🌗 Light and dark mode, remembered between visits

**For the owner**

- 🔐 Password login with a server-side session (HttpOnly cookie) and lockout after repeated wrong passwords
- 🗂️ Dashboard calendar: click to edit or delete, drag and drop to reschedule
- 📋 List of every appointment, with reminder status
- 🧾 Booking history (every booking, edit and delete) and CSV export of appointments and history

**Under the hood**

- 🛡️ Server-side validation of every field, JSON error messages, rate limits on booking, contact and login
- 🌍 Appointment times are wall-clock times in one configurable business timezone
- 🧪 Automated tests that run against an in-memory database and a local mail catcher

---

## 🚀 Getting started

You need [Node.js](https://nodejs.org) 20.19 or newer.

### Try it with nothing to set up

```bash
npm install
npm run demo
```

This starts the app at <http://localhost:3100> with an in-memory database, a few sample bookings and a local mail catcher (emails the app "sends" are listed at <http://localhost:3101>). The admin password is printed in the terminal. Everything is discarded when you stop it. The first run downloads a MongoDB test binary (about 600 MB on Windows, under 100 MB on macOS and Linux), which is cached for later runs.

### Run it for real

1. Install dependencies:

   ```bash
   npm install
   ```

2. Copy `.env.example` to `.env` and fill it in. You need a MongoDB connection string (a free [MongoDB Atlas](https://www.mongodb.com/atlas) cluster works) and, for emails, the SMTP details of a mail account.

3. Start the server:

   ```bash
   npm start
   ```

4. Open <http://localhost:3000>. The dashboard is at `/login.html`.

### Settings

| Variable | Required | What it does |
| --- | --- | --- |
| `MONGO_URI` | yes | MongoDB connection string |
| `ADMIN_PASSWORD` | for the dashboard | Password for the admin login. Without it, login is disabled |
| `EMAIL_HOST`, `EMAIL_PORT`, `EMAIL_SECURE`, `EMAIL_USER`, `EMAIL_PASS` | for emails | SMTP account used to send confirmations, reminders and contact messages. Without them the app still takes bookings, but sends nothing |
| `CONTACT_EMAIL` | no | Where contact-form messages go (defaults to `EMAIL_USER`) |
| `TIMEZONE` | recommended | Business timezone, e.g. `America/Toronto`. Defaults to the server computer's timezone |
| `PORT`, `HOST` | no | Port (default `3000`) and network address to listen on. `HOST=127.0.0.1` keeps it on this computer only |
| `TRUST_PROXY` | when hosted | Set to `1` behind one reverse proxy (Render, Railway, Heroku, nginx) so rate limits apply per visitor |
| `SESSION_HOURS`, `LOGIN_MAX_ATTEMPTS`, `LOGIN_WINDOW_MINUTES`, `BOOKINGS_PER_HOUR`, `CONTACT_PER_HOUR` | no | Limits; the defaults are in `.env.example` |

Never commit your `.env` file. Serve the site over HTTPS when it is public, so the admin password and session cookie are encrypted in transit.

---

## 🧪 Tests

```bash
npm test
```

The tests start the real server against an in-memory MongoDB and a local mail catcher, so they never touch a real database or mailbox. The first run downloads the same test database as the demo. The page tests also drive a real browser: they need Node.js 22 or newer, an installed Chrome, Edge or Chromium, and an internet connection (for FullCalendar). Without these they are skipped. They cover the booking rules, the admin API, reminders (with a controlled clock), security checks, and large simulations of customer and admin behaviour, including many simultaneous requests for the same time.

---

## 📁 Project structure

```
server.js        Starts everything: database, web server, reminder check
app.js           Routes and security headers
config.js        Settings (the only file that reads environment variables)
db.js            Database models, booking rules, sessions, booking history
validation.js    Input validation
auth.js          Admin login, sessions, rate limiting
email.js         Confirmation, reminder and contact emails
reminders.js     Finds and sends the reminders that are due
time.js          Date, time and timezone helpers
public/          The website: public page, login page, scripts and styles
views/           The dashboard page (only sent to a logged-in admin)
tests/           Automated tests and the demo server
```

## 📌 How the main rules work

- **Appointments last one hour.** A booking is refused if another appointment for the same service starts less than an hour before or after it. Different services can share a time.
- **Bookings must be in the future** (in the business timezone) and at most a year ahead. The admin can move an appointment to any date. Times that do not exist, because the clocks skip them when daylight saving starts, are refused.
- **Reminders** go out once an appointment is 24 hours away or less. The check runs every five minutes, so nothing is missed if the server was restarting at the exact moment, and a failed email is retried later. Appointments booked less than a day ahead get the confirmation only.

## 🛠️ Technologies

- **Frontend**: HTML, CSS, JavaScript, [FullCalendar](https://fullcalendar.io)
- **Backend**: Node.js, Express
- **Database**: MongoDB with Mongoose
- **Email**: Nodemailer
