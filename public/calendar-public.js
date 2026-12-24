// Public calendar: shows which times are already booked (never who booked them)
// and lets a visitor click a free time to start a booking.
document.addEventListener('DOMContentLoaded', async function () {
  const { api, showStatus, showResult, businessNow, eventTimes, nameCalendarArrows, calendarLayout, followScreenWidth, loadConfig, SERVICE_LABELS } = window.App;
  const calendarEl = document.getElementById('calendar');
  const messageEl = document.getElementById('calendarMessage');

  if (!window.FullCalendar) {
    calendarEl.hidden = true;
    document.querySelector('.calendar-hint').hidden = true;
    showStatus(messageEl, 'The calendar could not be loaded. You can still book with the form above.', 'error');
    return;
  }

  const dayBefore = (date) => new Date(Date.parse(`${date}T00:00:00Z`) - 86400000).toISOString().slice(0, 10);

  const settings = await loadConfig();
  let latestRequest = 0;

  const calendar = new FullCalendar.Calendar(calendarEl, {
    // Show times exactly as the business writes them, with "now" on the business's clock.
    timeZone: 'UTC',
    now: () => businessNow(settings.timezone),
    ...calendarLayout(),
    height: 650,
    allDaySlot: false,
    nowIndicator: true,
    scrollTime: '08:00:00',
    dayMaxEvents: true,
    nextDayThreshold: '01:00:00', // running less than an hour past midnight does not fill a second day
    views: { timeGrid: { eventTimeFormat: { hour: 'numeric', minute: '2-digit', meridiem: 'short' } } },
    datesSet: () => nameCalendarArrows(calendarEl),

    // Only the days on screen are requested, and the day before them: a booking late that
    // evening can run past midnight into the first day.
    events: async function (info, success, failure) {
      latestRequest += 1;
      const thisRequest = latestRequest;
      // The visitor may have moved on to other days before the answer arrives.
      const showMessage = (...args) => { if (thisRequest === latestRequest) showStatus(messageEl, ...args); };
      const from = dayBefore(info.startStr.slice(0, 10));
      const to = info.endStr.slice(0, 10);
      const res = await api('GET', `/api/public-appointments?from=${from}&to=${to}`);
      if (!res.ok || !Array.isArray(res.data)) {
        showMessage('Booked times could not be loaded. Please refresh the page.', 'error');
        failure(new Error(res.error || 'Could not load appointments'));
        return;
      }
      showMessage('');
      success(res.data
        .filter((a) => a && /^\d{4}-\d{2}-\d{2}$/.test(a.date) && /^\d{2}:\d{2}$/.test(a.time))
        .map((a) => ({
          title: SERVICE_LABELS[a.service] ? `Booked – ${SERVICE_LABELS[a.service]}` : 'Booked',
          ...eventTimes(a.date, a.time),
          allDay: false,
        })));
    },

    // The full text is also available on hover, in case a narrow column cuts it short.
    eventDidMount: function (info) {
      info.el.title = info.event.title;
    },

    // Clicking a free time fills in the booking form.
    dateClick: function (info) {
      const form = document.getElementById('bookingForm');
      const response = document.getElementById('bookingResponse');
      const hasTime = !info.allDay;
      const date = info.dateStr.slice(0, 10);
      const now = businessNow(settings.timezone);
      // Without the business's timezone we cannot be sure, and leave it to the server.
      const passed = settings.timezone
        && (hasTime ? info.dateStr.slice(0, 19) <= now : date < now.slice(0, 10));
      const problem = (passed && 'That time has already passed. Please pick a time in the future.')
        || (date > settings.lastBookableDate && 'Appointments can be booked up to one year ahead. Please pick an earlier date.');
      if (problem) {
        showResult(messageEl, problem, 'error');
        return;
      }
      showStatus(messageEl, '');
      form.elements.date.value = date;
      if (hasTime) form.elements.time.value = info.dateStr.slice(11, 16);
      showStatus(response, hasTime
        ? 'Date and time filled in from the calendar. Add your details and press Book Now.'
        : 'Date filled in from the calendar. Choose a time, add your details and press Book Now.');
      document.getElementById('booking').scrollIntoView(); // smooth or not: see scroll-behavior in style.css
      form.elements.fullname.focus({ preventScroll: true });
    },
  });

  calendar.render();
  followScreenWidth(calendar);

  // The booking form announces new bookings so the calendar can show them straight away.
  window.addEventListener('appointments:changed', () => calendar.refetchEvents());
});
