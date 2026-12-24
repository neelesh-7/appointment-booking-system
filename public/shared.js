// Helpers shared by every page.
(function () {
  // Keep these two in step with config.js on the server.
  const APPOINTMENT_MINUTES = 60;
  const SERVICE_LABELS = {
    'Web Design': 'Web Design',
    'Development': 'Development',
    'SEO': 'SEO & Analytics',
  };

  const pad = (n) => String(n).padStart(2, '0');
  const localDate = (d) => `${d.getFullYear()}-${pad(d.getMonth() + 1)}-${pad(d.getDate())}`;

  function serviceLabel(value) {
    return SERVICE_LABELS[value] || value || '';
  }

  // Appointment dates and times are wall-clock times at the business. They are handled as
  // plain text ("2026-12-26", "14:30") and never converted to the visitor's own timezone,
  // so everyone sees the same time the business does, wherever they are.
  function wallClock(date, time, addMinutes) {
    const [y, mo, d] = date.split('-').map(Number);
    const [h, mi] = time.split(':').map(Number);
    return new Date(Date.UTC(y, mo - 1, d, h, mi + (addMinutes || 0)));
  }

  // Start and end of an appointment, for a calendar whose timezone is set to 'UTC'
  // (which makes FullCalendar draw the times exactly as they are written).
  function eventTimes(date, time) {
    return {
      start: `${date}T${time}:00Z`,
      end: `${wallClock(date, time, APPOINTMENT_MINUTES).toISOString().slice(0, 19)}Z`,
    };
  }

  // What the clock at the business shows right now: "2026-12-26T14:30:00".
  // Without a known timezone, the visitor's own clock is the best guess.
  function businessNow(timezone) {
    const now = new Date();
    try {
      const parts = {};
      new Intl.DateTimeFormat('en-US', {
        timeZone: timezone || undefined,
        hourCycle: 'h23',
        year: 'numeric',
        month: '2-digit',
        day: '2-digit',
        hour: '2-digit',
        minute: '2-digit',
        second: '2-digit',
      }).formatToParts(now).forEach((p) => { parts[p.type] = p.value; });
      return `${parts.year}-${parts.month}-${parts.day}T${parts.hour}:${parts.minute}:${parts.second}`;
    } catch (err) {
      return `${localDate(now)}T${pad(now.getHours())}:${pad(now.getMinutes())}:${pad(now.getSeconds())}`;
    }
  }

  // "2026-12-26", "14:30" -> "Sat, Dec 26, 2026 at 2:30 PM"
  function formatWhen(date, time) {
    const when = wallClock(date, time);
    if (Number.isNaN(when.getTime())) return `${date} at ${time}`;
    const day = when.toLocaleDateString(undefined, { timeZone: 'UTC', weekday: 'short', year: 'numeric', month: 'short', day: 'numeric' });
    const clock = when.toLocaleTimeString(undefined, { timeZone: 'UTC', hour: 'numeric', minute: '2-digit' });
    return `${day} at ${clock}`;
  }

  // Ends a text with a full stop, unless it already has one ("9:00 a.m." in some languages).
  function asSentence(text) {
    return text.endsWith('.') ? text : `${text}.`;
  }

  // FullCalendar draws its previous and next buttons as icons, which screen readers cannot
  // read. Their tooltip ("Previous week") says what they do, so use it as their name.
  function nameCalendarArrows(calendarEl) {
    calendarEl.querySelectorAll('button[title^="Previous"], button[title^="Next"]').forEach((button) => {
      button.setAttribute('aria-label', button.title);
    });
  }

  // What the calendars show depends on the width: a phone has room for one day and few buttons.
  const narrowScreen = () => window.matchMedia('(max-width: 768px)');
  function calendarLayout() {
    const narrow = narrowScreen().matches;
    return {
      initialView: narrow ? 'timeGridDay' : 'timeGridWeek',
      headerToolbar: narrow
        ? { left: 'prev,next', center: 'title', right: 'today' }
        : { left: 'prev,next today', center: 'title', right: 'dayGridMonth,timeGridWeek,timeGridDay' },
      titleFormat: narrow ? { month: 'short', day: 'numeric', year: 'numeric' } : undefined,
    };
  }
  // Turning a phone changes the width while the page is open.
  function followScreenWidth(calendar) {
    narrowScreen().addEventListener('change', () => {
      const { initialView, headerToolbar, titleFormat } = calendarLayout();
      calendar.setOption('headerToolbar', headerToolbar);
      calendar.setOption('titleFormat', titleFormat);
      calendar.changeView(initialView);
      nameCalendarArrows(calendar.el);
    });
  }

  // fetch() wrapper: always resolves, with a readable error message when something fails.
  async function api(method, url, body) {
    let res;
    try {
      res = await fetch(url, {
        method,
        credentials: 'same-origin',
        headers: body === undefined ? {} : { 'Content-Type': 'application/json' },
        body: body === undefined ? undefined : JSON.stringify(body),
      });
    } catch (err) {
      return { ok: false, status: 0, data: null, error: 'Could not reach the server. Check your connection and try again.' };
    }
    let data = null;
    try {
      data = await res.json();
    } catch (err) {
      // not JSON
    }
    const error = res.ok ? null : (data && data.error) || `Request failed (${res.status}).`;
    return { ok: res.ok, status: res.status, data, error };
  }

  // localStorage can be unavailable (private browsing, blocked cookies).
  const storage = {
    get(key) {
      try {
        return window.localStorage.getItem(key);
      } catch (err) {
        return null;
      }
    },
    set(key, value) {
      try {
        window.localStorage.setItem(key, value);
      } catch (err) {
        // the preference just will not be remembered
      }
    },
  };

  // --- Theme ---------------------------------------------------------------
  // One preference ("light" or "dark") shared by every page. A page that has never been
  // given a preference uses its own default (<body data-default-theme="dark">).
  function currentTheme() {
    const saved = storage.get('theme');
    if (saved === 'dark' || saved === 'light') return saved;
    if (storage.get('darkMode') === 'true') return 'dark'; // preference saved by an older version
    return (document.body && document.body.dataset.defaultTheme) || 'light';
  }

  function applyTheme(theme) {
    if (!document.body) return;
    document.body.classList.toggle('dark-mode', theme === 'dark');
    document.body.classList.toggle('light-mode', theme !== 'dark');
  }

  // Wires a checkbox so that "on" means dark.
  function bindThemeToggle(input) {
    if (!input) return;
    const sync = () => {
      applyTheme(currentTheme());
      input.checked = currentTheme() === 'dark';
    };
    sync();
    // After "Back", browsers restore the page as it was, including an outdated switch.
    window.addEventListener('pageshow', sync);
    input.addEventListener('change', () => {
      const theme = input.checked ? 'dark' : 'light';
      storage.set('theme', theme);
      applyTheme(theme);
    });
  }

  // This file is loaded at the top of <body>, so the theme is in place before anything is drawn.
  applyTheme(currentTheme());

  // --- Site settings from the server (timezone, bookable dates) ---------------
  let configPromise = null;
  function loadConfig() {
    if (!configPromise) {
      configPromise = api('GET', '/api/config').then((res) => {
        if (res.ok && res.data) return res.data;
        const today = new Date();
        const last = new Date(today.getFullYear(), today.getMonth(), today.getDate() + 365);
        return { timezone: '', timezoneLabel: '', today: localDate(today), lastBookableDate: localDate(last) };
      });
    }
    return configPromise;
  }

  // Shows a message in a status element, styled as success, error or neutral.
  function showStatus(el, message, kind) {
    if (!el) return;
    el.textContent = message || '';
    el.classList.remove('success', 'error');
    if (kind) el.classList.add(kind);
  }

  // The answer to something the visitor just did: also scrolls to the message when it is out of sight.
  function showResult(el, message, kind) {
    showStatus(el, message, kind);
    el.scrollIntoView({ block: 'nearest' });
  }

  window.App = {
    APPOINTMENT_MINUTES,
    SERVICE_LABELS,
    serviceLabel,
    businessNow,
    eventTimes,
    formatWhen,
    asSentence,
    nameCalendarArrows,
    calendarLayout,
    followScreenWidth,
    api,
    showStatus,
    showResult,
    bindThemeToggle,
    loadConfig,
  };
})();
