// Admin login form. On success the server sets a session cookie and we move to the dashboard.
(function () {
  const { api, showStatus } = window.App;
  const form = document.getElementById('loginForm');
  const input = document.getElementById('password');
  const errorEl = document.getElementById('loginError');
  const button = form.querySelector('button[type="submit"]');

  // The dashboard sends an admin here when their session ran out while they were working.
  if (new URLSearchParams(window.location.search).has('expired')) {
    showStatus(errorEl, 'Your session has ended. Please log in again. Your last change may not have been saved.', 'error');
  }

  form.addEventListener('submit', async (e) => {
    e.preventDefault();
    if (button.disabled) return;
    if (!input.value) {
      showStatus(errorEl, 'Please enter the admin password.', 'error');
      input.focus();
      return;
    }

    button.disabled = true;
    button.textContent = 'Logging in…';
    showStatus(errorEl, '');

    const res = await api('POST', '/api/login', { password: input.value });
    if (res.ok) {
      window.location.href = './admin.html';
      return;
    }
    button.disabled = false;
    button.textContent = 'Login';
    showStatus(errorEl, res.error, 'error');
    input.select();
  });
})();
