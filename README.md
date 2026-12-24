# Appointment Booking System

A booking website for a small business. Customers pick a time on a calendar and get a confirmation email, and the owner manages everything from an admin dashboard.

## Features

- Live calendar that shows which times are taken
- No double bookings for the same service
- Confirmation email, plus a reminder about 24 hours before
- Contact form
- Admin dashboard to edit, delete or drag appointments to a new time
- Booking history and CSV export
- Light and dark mode

## Tech Stack

- **Frontend:** HTML, CSS, JavaScript, FullCalendar
- **Backend:** Node.js, Express
- **Database:** MongoDB (Mongoose)
- **Emails:** Nodemailer

## How to Run

Needs Node.js 20.19 or newer.

**Quick demo (no setup):**

```bash
npm install
npm run demo
```

Runs at http://localhost:3100 with some sample bookings. The admin password is printed in the terminal. The first run downloads a test database (up to 600 MB), so it takes a bit.

**With your own database and email:**

1. Run `npm install`
2. Copy `.env.example` to `.env` and fill in `MONGO_URI`, `ADMIN_PASSWORD` and the email settings
3. Run `npm start` and go to http://localhost:3000 (admin login is at `/login.html`)

## Tests

```bash
npm test
```

Uses an in-memory database and a fake mail server, so no real data gets touched. The browser tests need Node.js 22+ and Chrome or Edge.
