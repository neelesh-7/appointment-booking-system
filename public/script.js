// Public page: dark mode, contact form and booking form.
(function () {
  const { api, showStatus, showResult, formatWhen, asSentence, serviceLabel, bindThemeToggle, loadConfig } = window.App;
  const EMAIL_RE = /^[^\s@]+@[^\s@]+\.[^\s@]+$/;

  bindThemeToggle(document.getElementById('darkModeToggle'));
  document.getElementById('year').textContent = String(new Date().getFullYear());

  // The header stays at the top while scrolling, so links to a section must stop
  // just below it. Its height changes with the screen width, so measure it.
  const header = document.querySelector('header');
  function reserveHeaderSpace() {
    document.documentElement.style.setProperty('--header-height', `${header.offsetHeight}px`);
  }
  reserveHeaderSpace();
  window.addEventListener('resize', reserveHeaderSpace);

  // Runs a form submission once at a time and gives the button a busy state.
  async function submitOnce(form, busyLabel, work) {
    const button = form.querySelector('button[type="submit"]');
    if (button.disabled) return;
    const label = button.textContent;
    const hadFocus = document.activeElement === button;
    button.disabled = true;
    button.textContent = busyLabel;
    try {
      await work();
    } finally {
      button.disabled = false;
      button.textContent = label;
      // A disabled button loses keyboard focus, so give it back for the next key press.
      if (hadFocus && document.activeElement === document.body) button.focus({ preventScroll: true });
    }
  }

  // --- Contact form --------------------------------------------------------
  const contactForm = document.getElementById('contactForm');
  const contactResponse = document.getElementById('contactResponse');

  contactForm.addEventListener('submit', (e) => {
    e.preventDefault();
    const name = contactForm.elements.name.value.trim();
    const email = contactForm.elements.email.value.trim();
    const message = contactForm.elements.message.value.trim();

    if (!name) return showResult(contactResponse, 'Please enter your name.', 'error');
    if (!EMAIL_RE.test(email)) return showResult(contactResponse, 'Please enter a valid email address.', 'error');
    if (!message) return showResult(contactResponse, 'Please enter a message.', 'error');

    submitOnce(contactForm, 'Sending…', async () => {
      showStatus(contactResponse, '');
      const res = await api('POST', '/api/contact', { name, email, message });
      if (res.ok) {
        contactForm.reset();
        showResult(contactResponse, "✅ Thank you for your message! We'll get back to you soon.", 'success');
      } else {
        showResult(contactResponse, `❌ ${res.error}`, 'error');
      }
    });
  });

  // --- Booking form --------------------------------------------------------
  const bookingForm = document.getElementById('bookingForm');
  const bookingResponse = document.getElementById('bookingResponse');

  // Only days that can actually be booked are offered, and visitors are told whose clock is meant.
  loadConfig().then((settings) => {
    bookingForm.elements.date.min = settings.today;
    bookingForm.elements.date.max = settings.lastBookableDate;
    if (settings.timezoneLabel) {
      document.querySelectorAll('.timezone-note').forEach((el) => {
        el.textContent = `All times are in ${settings.timezoneLabel}.`;
      });
    }
  });

  bookingForm.addEventListener('submit', (e) => {
    e.preventDefault();
    const name = bookingForm.elements.fullname.value.trim();
    const email = bookingForm.elements.email.value.trim();
    const service = bookingForm.elements.service.value;
    const date = bookingForm.elements.date.value;
    const time = bookingForm.elements.time.value;

    if (!name) return showResult(bookingResponse, 'Please enter your name.', 'error');
    if (!EMAIL_RE.test(email)) return showResult(bookingResponse, 'Please enter a valid email address.', 'error');
    if (!service) return showResult(bookingResponse, 'Please select a service.', 'error');
    if (!date) return showResult(bookingResponse, 'Please choose a date.', 'error');
    if (!time) return showResult(bookingResponse, 'Please choose a time.', 'error');

    submitOnce(bookingForm, 'Booking…', async () => {
      showStatus(bookingResponse, '');
      const res = await api('POST', '/api/appointments', { name, email, service, date, time });
      if (res.ok) {
        const summary = asSentence(`${serviceLabel(service)} on ${formatWhen(date, time)}`);
        const emailNote = res.data && res.data.emailSent
          ? `A confirmation email is on its way to ${email}.`
          : 'We could not send the confirmation email, but your appointment is saved.';
        bookingForm.reset();
        showResult(bookingResponse, `✅ Appointment booked: ${summary} ${emailNote}`, 'success');
        // Tell the calendar on this page to show the new booking.
        window.dispatchEvent(new Event('appointments:changed'));
      } else {
        showResult(bookingResponse, `❌ ${res.error}`, 'error');
        // Someone else took this time after the calendar was loaded, so show that.
        if (res.status === 409) window.dispatchEvent(new Event('appointments:changed'));
      }
    });
  });
})();
