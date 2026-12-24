// Admin dashboard: loads the appointments, lists them, and handles the edit window,
// booking history, CSV exports, theme and logout. The calendar view lives in calendar.js
// and talks to this file through window.Admin.
(function () {
  const { api, showStatus, serviceLabel, formatWhen, asSentence, businessNow, bindThemeToggle, loadConfig } = window.App;
  const EMAIL_RE = /^[^\s@]+@[^\s@]+\.[^\s@]+$/;
  const DATE_RE = /^\d{4}-\d{2}-\d{2}$/;
  const TIME_RE = /^([01]\d|2[0-3]):[0-5]\d$/;

  const statusEl = document.getElementById('adminStatus');
  const tableEl = document.getElementById('appointmentsTable');
  const logsEl = document.getElementById('logsTable');
  const listTitle = document.getElementById('listTitle');
  const showLogsBtn = document.getElementById('showLogsBtn');

  const modal = document.getElementById('editModal');
  const pageBehind = document.querySelectorAll('.admin-header, .admin-main');
  const form = document.getElementById('editForm');
  const fields = {
    id: document.getElementById('edit-id'),
    name: document.getElementById('edit-name'),
    email: document.getElementById('edit-email'),
    service: document.getElementById('edit-service'),
    date: document.getElementById('edit-date'),
    time: document.getElementById('edit-time'),
  };
  const editError = document.getElementById('editError');
  const editButtons = document.getElementById('editButtons');
  const deleteConfirm = document.getElementById('deleteConfirm');
  const saveBtn = document.getElementById('saveBtn');
  const deleteBtn = document.getElementById('deleteBtn');

  let appointments = [];
  let settings = { timezone: '' };
  let latestLoad = 0;
  let latestLogs = 0;
  let busy = false;
  let opened = null; // what the edit window showed when it was opened
  let returnFocusTo = null;
  let returnArea = null;
  let clearMessage = null;

  // Every request goes through here: an expired session sends the admin back to the login page.
  async function call(method, url, body) {
    const res = await api(method, url, body);
    if (res.status === 401) window.location.href = './login.html?expired=1';
    return res;
  }

  // The message line stays in view while it has text, so good news is taken away again
  // after a while. Problems stay until the next message.
  function announce(message, kind) {
    clearTimeout(clearMessage);
    showStatus(statusEl, message, kind);
    if (kind === 'success') clearMessage = setTimeout(() => showStatus(statusEl, ''), 10000);
  }

  // Old records can hold a date or time that does not exist, such as "2026-02-30" or "25:61".
  const isRealDate = (date) => DATE_RE.test(date) && !Number.isNaN(Date.parse(date))
    && new Date(date).toISOString().slice(0, 10) === date;
  const hasUsableTime = (a) => isRealDate(a.date || '') && TIME_RE.test(a.time || '');
  // Moments, such as when a reminder was sent, are shown on the business's clock like everything else.
  const momentText = (when) => when.toLocaleString(undefined, { timeZone: settings.timezone || undefined });
  const describe = (a) => `${a.name || 'Unnamed'} – ${serviceLabel(a.service) || 'No service'}`;
  const whenText = (a) => (hasUsableTime(a) ? formatWhen(a.date, a.time) : `${a.date || 'no date'} ${a.time || 'no time'}`);

  // --- Data ----------------------------------------------------------------
  async function load() {
    latestLoad += 1;
    const thisLoad = latestLoad;
    settings = await loadConfig();
    const res = await call('GET', '/api/appointments');
    if (thisLoad !== latestLoad) return res.ok; // a newer request is already bringing fresher data
    if (!res.ok || !Array.isArray(res.data)) {
      announce(`Appointments could not be loaded. ${res.error || ''}`.trim(), 'error');
      return false;
    }
    appointments = res.data;
    renderAppointments();
    window.dispatchEvent(new Event('appointments:loaded'));
    if (!logsEl.hidden && logsEl.childElementCount) loadLogs();
    return true;
  }

  // --- Table helpers (text is always inserted as text, never as HTML) -------
  function element(tag, text, className) {
    const el = document.createElement(tag);
    if (text !== undefined) el.textContent = text;
    if (className) el.className = className;
    return el;
  }

  function buildTable(headings, rows, emptyText) {
    if (!rows.length) return element('p', emptyText, 'empty');
    const table = element('table');
    const headRow = element('tr');
    headings.forEach((h) => {
      const th = element('th', h);
      th.scope = 'col';
      headRow.appendChild(th);
    });
    const thead = element('thead');
    thead.appendChild(headRow);
    table.appendChild(thead);
    const tbody = element('tbody');
    rows.forEach((row) => tbody.appendChild(row));
    table.appendChild(tbody);
    return table;
  }

  function reminderText(a) {
    if (a.reminderSentAt) return `Sent ${momentText(new Date(a.reminderSentAt))}`;
    if (a.reminderError) return `Failed: ${a.reminderError}`;
    return '—';
  }

  function renderAppointments() {
    const now = businessNow(settings.timezone);
    const rows = appointments.map((a) => {
      const tr = element('tr');
      if (hasUsableTime(a) && `${a.date}T${a.time}:00` < now) tr.className = 'past';
      [a.date || '—', a.time || '—', a.name || '—', a.email || '—', serviceLabel(a.service) || '—', reminderText(a)]
        .forEach((text) => tr.appendChild(element('td', text)));
      const actions = element('td');
      const edit = element('button', 'Edit', 'btn btn-small');
      edit.type = 'button';
      edit.dataset.id = a.id;
      edit.setAttribute('aria-label', `Edit appointment for ${a.name || 'unnamed customer'} on ${a.date || 'unknown date'}`);
      edit.addEventListener('click', () => openEditor(a.id));
      actions.appendChild(edit);
      tr.appendChild(actions);
      return tr;
    });
    tableEl.replaceChildren(buildTable(
      ['Date', 'Time', 'Name', 'Email', 'Service', 'Reminder', ''],
      rows,
      'No appointments yet.',
    ));
  }

  // --- Edit window ---------------------------------------------------------
  function setBusy(value) {
    busy = value;
    form.querySelectorAll('button').forEach((b) => { b.disabled = value; });
  }

  function showDeleteConfirm(show) {
    deleteConfirm.hidden = !show;
    editButtons.hidden = show;
  }

  function readForm() {
    return {
      name: fields.name.value.trim(),
      email: fields.email.value.trim(),
      service: fields.service.value,
      date: fields.date.value,
      time: fields.time.value,
    };
  }

  // `place`: the new { date, time } of an appointment whose move is still being saved.
  function openEditor(id, place) {
    const found = appointments.find((x) => x.id === id);
    if (!found) return;
    const a = { ...found, ...place };
    returnFocusTo = document.activeElement;
    returnArea = areaOf(returnFocusTo);
    fields.id.value = a.id;
    fields.name.value = a.name || '';
    fields.email.value = a.email || '';
    fields.service.value = a.service || '';
    if (fields.service.value !== (a.service || '')) fields.service.value = '';
    fields.date.value = DATE_RE.test(a.date || '') ? a.date : '';
    fields.time.value = TIME_RE.test(a.time || '') ? a.time : '';
    opened = readForm();
    showStatus(editError, '');
    showDeleteConfirm(false);
    setBusy(false);
    modal.hidden = false;
    // Neither the keyboard nor a screen reader can reach the page behind the window.
    pageBehind.forEach((el) => { el.inert = true; });
    fields.name.focus();
  }

  // The list and the calendar are redrawn by every reload, and the control that opened an
  // appointment with them. So the new one is looked up: in the same place, or else in the list.
  const areaOf = (el) => el.closest('#appointmentsTable, #calendar');
  const openerOf = (id, area) => [area || tableEl, tableEl]
    .flatMap((el) => [...el.querySelectorAll('[data-id]')])
    // On a busy day the month view also holds invisible copies.
    .find((el) => el.dataset.id === id && getComputedStyle(el).visibility !== 'hidden') || listTitle;

  function closeEditor() {
    if (busy) return;
    modal.hidden = true;
    pageBehind.forEach((el) => { el.inert = false; });
    const target = document.contains(returnFocusTo) ? returnFocusTo : openerOf(fields.id.value, returnArea);
    target.focus();
    returnFocusTo = null;
  }

  // Reloads the data after a change made in the edit window, and puts someone who uses the
  // keyboard back in the same place.
  async function reloadAndRefocus(id) {
    const area = areaOf(document.activeElement);
    await load();
    if (area && document.activeElement === document.body) openerOf(id, area).focus({ preventScroll: true });
  }

  form.addEventListener('submit', async (e) => {
    e.preventDefault();
    if (busy) return;
    const entered = readForm();
    if (!entered.name) return showStatus(editError, 'Please enter a name.', 'error');
    if (!EMAIL_RE.test(entered.email)) return showStatus(editError, 'Please enter a valid email address.', 'error');
    if (!entered.service) return showStatus(editError, 'Please select a service.', 'error');
    if (!entered.date) return showStatus(editError, 'Please choose a date.', 'error');
    if (!entered.time) return showStatus(editError, 'Please choose a time.', 'error');

    // Only what was changed here is sent. The rest may have been changed somewhere else since
    // this page was loaded, and must not be put back. Date and time belong together.
    const changes = Object.fromEntries(Object.entries(entered).filter(([key, value]) => value !== opened[key]));
    if (changes.date || changes.time) Object.assign(changes, { date: entered.date, time: entered.time });
    if (!Object.keys(changes).length) return closeEditor();

    const id = fields.id.value;
    setBusy(true);
    showStatus(editError, '');
    const res = await call('PUT', `/api/appointments/${id}`, changes);
    setBusy(false);
    if (!res.ok) {
      saveBtn.focus();
      if (isOutdated(res)) load(); // refresh the calendar and list behind the window
      return showStatus(editError, res.error, 'error');
    }
    closeEditor();
    const saved = res.data.appointment;
    announce(`✅ Saved: ${asSentence(`${describe(saved)}, ${whenText(saved)}`)}`, 'success');
    reloadAndRefocus(id);
  });

  deleteBtn.addEventListener('click', () => {
    showDeleteConfirm(true);
    document.getElementById('keepBtn').focus();
  });
  document.getElementById('keepBtn').addEventListener('click', () => {
    showDeleteConfirm(false);
    deleteBtn.focus();
  });
  document.getElementById('confirmDeleteBtn').addEventListener('click', async () => {
    if (busy) return;
    const a = appointments.find((x) => x.id === fields.id.value);
    setBusy(true);
    showStatus(editError, '');
    const res = await call('DELETE', `/api/appointments/${fields.id.value}`);
    setBusy(false);
    // Someone else already removed it: the result the admin wanted, so treat it as done.
    if (!res.ok && res.status !== 404) {
      showDeleteConfirm(false);
      deleteBtn.focus();
      return showStatus(editError, res.error, 'error');
    }
    closeEditor();
    announce(`🗑️ Deleted: ${asSentence(a ? `${describe(a)}, ${whenText(a)}` : 'appointment')}`, 'success');
    reloadAndRefocus(fields.id.value);
  });

  document.getElementById('cancelBtn').addEventListener('click', closeEditor);
  modal.addEventListener('mousedown', (e) => {
    e.stopPropagation(); // the calendar would close its "+N more" list, where the focus goes back to
    // Only a press beside the window closes it, not one on its own scrollbar.
    if (e.target !== modal || e.button !== 0 || e.clientX >= modal.clientWidth) return;
    e.preventDefault(); // keeps the browser from taking the focus away again
    closeEditor();
  });
  document.addEventListener('keydown', (e) => {
    if (modal.hidden) return;
    if (e.key === 'Escape') {
      e.preventDefault();
      e.stopImmediatePropagation(); // the calendar would close its "+N more" list as well
      closeEditor();
      return;
    }
    // Keep keyboard focus inside the window while it is open.
    if (e.key === 'Tab') {
      const focusable = [...form.querySelectorAll('input:not([type="hidden"]), select, button')]
        .filter((el) => !el.disabled && el.offsetParent !== null);
      if (!focusable.length) return;
      const first = focusable[0];
      const last = focusable[focusable.length - 1];
      if (e.shiftKey && document.activeElement === first) {
        e.preventDefault();
        last.focus();
      } else if (!e.shiftKey && document.activeElement === last) {
        e.preventDefault();
        first.focus();
      }
    }
  });

  // True when the server refused a change because this page shows outdated information:
  // the appointment is gone, or the time has been taken.
  const isOutdated = (res) => res.status === 404 || res.status === 409;

  // Used by the calendar when an appointment is dragged to a new day or time.
  async function move(id, date, time) {
    const res = await call('PUT', `/api/appointments/${id}`, { date, time });
    if (res.ok) {
      const moved = res.data.appointment;
      appointments = appointments.map((a) => (a.id === id ? moved : a));
      announce(`✅ Moved: ${asSentence(`${describe(moved)} to ${whenText(moved)}`)}`, 'success');
    } else {
      announce(`❌ Could not move the appointment. ${res.error}`, 'error');
    }
    if (res.ok || isOutdated(res)) load();
    return res.ok;
  }

  // --- CSV export ----------------------------------------------------------
  // Every value is quoted, so it stays in one cell whichever separator the spreadsheet uses,
  // and anything a spreadsheet would run as a formula is turned into plain text.
  function csvCell(value) {
    let text = value === null || value === undefined ? '' : String(value);
    if (/^[\s\p{C}]*[=+\-@\uFF1D\uFF0B\uFF0D\uFF20]/u.test(text)) text = `'${text}`;
    return `"${text.replace(/"/g, '""')}"`;
  }

  function downloadCsv(filename, headings, rows) {
    const lines = [headings, ...rows].map((row) => row.map(csvCell).join(','));
    const blob = new Blob([`\uFEFF${lines.join('\r\n')}\r\n`], { type: 'text/csv;charset=utf-8' });
    const url = URL.createObjectURL(blob);
    const link = document.createElement('a');
    link.href = url;
    link.download = filename;
    document.body.appendChild(link);
    link.click();
    link.remove();
    setTimeout(() => URL.revokeObjectURL(url), 60000); // a slow computer may need a while to save it
  }

  document.getElementById('exportBtn').addEventListener('click', async () => {
    if (!(await load())) return;
    downloadCsv(
      'appointments.csv',
      ['Name', 'Email', 'Service', 'Date', 'Time'],
      appointments.map((a) => [a.name, a.email, serviceLabel(a.service), a.date, a.time]),
    );
    announce(`✅ Exported ${appointments.length} appointment${appointments.length === 1 ? '' : 's'} to appointments.csv.`, 'success');
  });

  // --- Booking history -----------------------------------------------------
  async function fetchLogs() {
    const res = await call('GET', '/api/logs');
    if (!res.ok || !Array.isArray(res.data)) {
      announce(`Booking logs could not be loaded. ${res.error || ''}`.trim(), 'error');
      return null;
    }
    return res.data;
  }

  const ACTION_LABELS = { create: 'Booked', edit: 'Edited', delete: 'Deleted' };

  async function loadLogs() {
    latestLogs += 1;
    const thisLoad = latestLogs;
    const logs = await fetchLogs();
    if (!logs || thisLoad !== latestLogs) return false; // failed, hidden again, or overtaken
    const rows = logs.map((log) => {
      const tr = element('tr');
      const time = new Date(log.timestamp);
      [
        Number.isNaN(time.getTime()) ? (log.timestamp || '—') : momentText(time),
        ACTION_LABELS[log.action] || log.action || '—',
        log.details || '—',
        log.appointmentId || '—',
      ].forEach((text) => tr.appendChild(element('td', text)));
      return tr;
    });
    logsEl.replaceChildren(buildTable(['When', 'Action', 'Appointment', 'Appointment ID'], rows, 'No booking history yet.'));
    return true;
  }

  showLogsBtn.addEventListener('click', async () => {
    const showing = showLogsBtn.getAttribute('aria-expanded') === 'true';
    if (showing) {
      latestLogs += 1; // an answer that is still on its way must not bring the history back
      logsEl.replaceChildren();
      showLogsBtn.textContent = 'Show booking logs';
      showLogsBtn.setAttribute('aria-expanded', 'false');
      return;
    }
    if (await loadLogs()) {
      showLogsBtn.textContent = 'Hide booking logs';
      showLogsBtn.setAttribute('aria-expanded', 'true');
    }
  });
  showLogsBtn.setAttribute('aria-expanded', 'false');

  document.getElementById('exportLogsBtn').addEventListener('click', async () => {
    const logs = await fetchLogs();
    if (!logs) return;
    downloadCsv(
      'booking_logs.csv',
      ['ID', 'Appointment ID', 'Action', 'Details', 'Timestamp'],
      logs.map((log) => [log.id, log.appointmentId, log.action, log.details, log.timestamp]),
    );
    announce(`✅ Exported ${logs.length} log entr${logs.length === 1 ? 'y' : 'ies'} to booking_logs.csv.`, 'success');
  });

  // --- Theme, timezone note, logout ----------------------------------------
  bindThemeToggle(document.getElementById('themeSwitch'));

  loadConfig().then(({ timezoneLabel }) => {
    if (timezoneLabel) document.getElementById('timezoneNote').textContent = `All times are in ${timezoneLabel}.`;
  });

  document.getElementById('logoutBtn').addEventListener('click', async () => {
    const res = await api('POST', '/api/logout', {});
    if (res.ok || res.status === 401) {
      window.location.href = './login.html';
    } else {
      announce(`❌ Could not log out. ${res.error}`, 'error');
    }
  });

  window.Admin = {
    appointments: () => appointments,
    hasUsableTime,
    describe,
    openEditor,
    move,
    announce,
  };

  load();
})();
