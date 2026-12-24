// Admin calendar: the same appointments as the list, drawn on a calendar.
// Click an appointment to edit it; drag it to reschedule. The data and the edit
// window belong to admin.js (window.Admin).
document.addEventListener('DOMContentLoaded', async function () {
  const { businessNow, eventTimes, nameCalendarArrows, calendarLayout, followScreenWidth, loadConfig } = window.App;
  const Admin = window.Admin;
  const calendarEl = document.getElementById('calendar');

  if (!window.FullCalendar) {
    calendarEl.hidden = true;
    Admin.announce('The calendar could not be loaded. You can still manage every appointment from the list below.', 'error');
    return;
  }

  // Dark enough for white text to stay readable.
  const SERVICE_COLORS = {
    'Web Design': '#5b4bd6',
    'Development': '#0b6bcb',
    'SEO': '#0a7f62',
  };
  const colorFor = (service) => SERVICE_COLORS[service] || '#59636b';

  const settings = await loadConfig();

  // The new places of appointments that were just dropped and are still being saved, by id.
  // The list of appointments does not know them yet.
  const moving = new Map();

  // Redrawing the calendar while an appointment is pressed or dragged would show it twice,
  // so that waits until it has been let go.
  let inHand = false;
  let outdated = false;
  let letGo = null;
  function redraw() {
    outdated = inHand;
    if (!outdated) calendar.refetchEvents();
  }
  calendarEl.addEventListener('pointerdown', (e) => {
    if (e.button !== 0) return;
    clearTimeout(letGo);
    letGo = null;
    inHand = true;
  });
  ['pointerup', 'pointercancel'].forEach((type) => window.addEventListener(type, () => {
    if (!inHand || letGo) return;
    // The calendar handles a drop shortly after the button is released, so give it a moment.
    letGo = setTimeout(() => {
      letGo = null;
      inHand = false;
      if (outdated) redraw();
    }, 50);
  }));

  const calendar = new FullCalendar.Calendar(calendarEl, {
    // Show times exactly as they are stored, with "now" on the business's clock.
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

    // Appointments can be moved but not stretched: every appointment has the same length.
    editable: true,
    eventDurationEditable: false,
    dragRevertDuration: 0, // gliding back needs a CSS transition, which reduced motion switches off

    events: function (info, success) {
      success(Admin.appointments()
        .filter(Admin.hasUsableTime)
        .map((a) => ({ ...a, ...moving.get(a.id) }))
        .map((a) => ({
          id: a.id,
          title: Admin.describe(a),
          ...eventTimes(a.date, a.time),
          allDay: false,
          backgroundColor: colorFor(a.service),
          borderColor: colorFor(a.service),
          textColor: '#ffffff',
        })));
    },

    // The full text is also available on hover, in case a narrow column cuts it short.
    eventDidMount: function (info) {
      info.el.title = info.event.title;
      info.el.dataset.id = info.event.id; // admin.js looks for it to give back the keyboard focus
    },

    eventClick: function (info) {
      info.jsEvent.preventDefault();
      info.el.focus({ preventScroll: true }); // a mouse click does not do this here by itself
      Admin.openEditor(info.event.id, moving.get(info.event.id));
    },

    // The new day and time are saved exactly as shown on screen.
    eventDrop: async function (info) {
      const { id, startStr } = info.event;
      const place = { date: startStr.slice(0, 10), time: startStr.slice(11, 16) };
      moving.set(id, place);
      const moved = await Admin.move(id, place.date, place.time);
      if (moving.get(id) === place) moving.delete(id); // unless it was dragged again meanwhile
      if (!moved) redraw(); // puts it back
    },
  });

  calendar.render();
  followScreenWidth(calendar);

  window.addEventListener('appointments:loaded', redraw);
});
