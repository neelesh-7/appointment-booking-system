// Drives a real browser (Chrome, Edge or Chromium, without a window) for the page tests.
//
// It talks to the browser over the Chrome DevTools Protocol, so no extra package is needed.
// The browser runs with an empty temporary profile that is deleted afterwards; the tests
// never touch your own browser profile. Set BROWSER_PATH to use a particular browser.
import { spawn } from 'node:child_process';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';

const sleep = (ms) => new Promise((resolve) => setTimeout(resolve, ms));

// How long the page tests wait for something before they fail. Normally it takes a moment, but
// a computer that runs many tests at once can come to a halt for seconds.
export const PATIENCE_MS = 30000;

// The path of an installed browser, or null (the page tests are skipped then).
// Node.js has had the WebSocket this needs since version 22.
export function findBrowser() {
  if (typeof WebSocket === 'undefined') return null;
  const { BROWSER_PATH, LOCALAPPDATA = '', PROGRAMFILES = '', 'PROGRAMFILES(X86)': X86 = '' } = process.env;
  const candidates = [
    BROWSER_PATH,
    ...[PROGRAMFILES, X86, LOCALAPPDATA].filter(Boolean).flatMap((dir) => [
      path.join(dir, 'Google', 'Chrome', 'Application', 'chrome.exe'),
      path.join(dir, 'Microsoft', 'Edge', 'Application', 'msedge.exe'),
    ]),
    '/Applications/Google Chrome.app/Contents/MacOS/Google Chrome',
    '/Applications/Microsoft Edge.app/Contents/MacOS/Microsoft Edge',
    '/Applications/Chromium.app/Contents/MacOS/Chromium',
    '/usr/bin/google-chrome',
    '/usr/bin/google-chrome-stable',
    '/usr/bin/chromium',
    '/usr/bin/chromium-browser',
    '/usr/bin/microsoft-edge',
    '/snap/bin/chromium',
  ];
  return candidates.find((file) => file && fs.existsSync(file)) || null;
}

// Why findBrowser() found nothing, for the message of the skipped tests.
export const whyNoBrowser = () => (typeof WebSocket === 'undefined'
  ? 'the page tests need Node.js 22 or newer'
  : 'no Chrome, Edge or Chromium was found (BROWSER_PATH can name one)');

export async function launchBrowser(file = findBrowser()) {
  const profile = fs.mkdtempSync(path.join(os.tmpdir(), 'appointment-app-browser-'));
  const child = spawn(file, [
    '--headless=new',
    '--remote-debugging-port=0',
    `--user-data-dir=${profile}`,
    '--no-first-run',
    '--no-default-browser-check',
    '--disable-extensions',
    '--disable-background-networking',
    '--disable-component-update',
    '--disable-sync',
    '--mute-audio',
    '--lang=en-US',
    'about:blank',
  ], { stdio: ['ignore', 'ignore', 'pipe'] });

  // Windows keeps the files locked for a while after the browser has closed, so this tries again.
  const removeProfile = () => fs.promises.rm(profile, { recursive: true, force: true, maxRetries: 12, retryDelay: 100 }).catch(() => {});

  let address;
  try {
    address = await new Promise((resolve, reject) => {
      let output = '';
      const timer = setTimeout(() => reject(new Error(`The browser did not start:\n${output}`)), 30000);
      child.stderr.on('data', (chunk) => {
        output += chunk;
        const found = /DevTools listening on (ws:\/\/\S+)/.exec(output);
        if (found) { clearTimeout(timer); resolve(found[1]); }
      });
      child.once('error', (err) => { clearTimeout(timer); reject(err); });
      child.once('exit', () => { clearTimeout(timer); reject(new Error(`The browser stopped at once:\n${output}`)); });
    });
  } catch (err) {
    child.kill();
    await removeProfile();
    throw err;
  }

  const socket = new WebSocket(address);
  await new Promise((resolve, reject) => { socket.onopen = resolve; socket.onerror = reject; });
  const waiting = new Map(); // command id -> { resolve, reject }
  const pages = new Map(); // session id -> function that receives its events
  let lastId = 0;
  socket.onmessage = ({ data }) => {
    const message = JSON.parse(data);
    if (message.id) {
      const { resolve, reject } = waiting.get(message.id);
      waiting.delete(message.id);
      if (message.error) reject(new Error(message.error.message)); else resolve(message.result);
    } else {
      pages.get(message.sessionId)?.(message.method, message.params);
    }
  };
  // Without this, a browser that crashes would leave the tests waiting for ever.
  socket.onclose = () => {
    for (const { reject } of waiting.values()) reject(new Error('The browser has stopped'));
    waiting.clear();
  };
  function send(method, params = {}, sessionId = undefined) {
    if (socket.readyState !== WebSocket.OPEN) return Promise.reject(new Error('The browser has stopped'));
    lastId += 1;
    const id = lastId;
    return new Promise((resolve, reject) => {
      waiting.set(id, { resolve, reject });
      socket.send(JSON.stringify({ id, method, params, sessionId }));
    });
  }

  // Opens a tab. Each one has its own cookies and storage, like a separate person, unless
  // the `context` of another page is given.
  // `timezone`, `locale` and `media` ({ 'prefers-reduced-motion': 'reduce' }) imitate a visitor's settings.
  async function newPage({ width = 1280, height = 900, mobile = false, timezone, locale, media, context } = {}) {
    const browserContextId = context ?? (await send('Target.createBrowserContext')).browserContextId;
    const { targetId } = await send('Target.createTarget', { url: 'about:blank', browserContextId });
    const { sessionId } = await send('Target.attachToTarget', { targetId, flatten: true });
    const cdp = (method, params) => send(method, params, sessionId);

    const errors = []; // uncaught exceptions and Content-Security-Policy violations
    const requests = []; // { method, url, body }
    const dialogs = [];
    let intercept = null;
    let loaded = () => {};
    pages.set(sessionId, async (method, params) => {
      if (method === 'Page.loadEventFired') loaded();
      if (method === 'Network.requestWillBeSent') requests.push({ method: params.request.method, url: params.request.url, body: params.request.postData });
      if (method === 'Runtime.exceptionThrown') errors.push(params.exceptionDetails.exception?.description || params.exceptionDetails.text);
      if (method === 'Log.entryAdded' && /Content Security Policy|integrity/i.test(params.entry.text)) errors.push(params.entry.text);
      if (method === 'Page.javascriptDialogOpening') {
        dialogs.push(params.message);
        cdp('Page.handleJavaScriptDialog', { accept: true }).catch(() => {});
      }
      if (method === 'Fetch.requestPaused') {
        const { requestId, request } = params;
        try {
          const answer = await intercept?.(request);
          if (answer === 'fail') await cdp('Fetch.failRequest', { requestId, errorReason: 'ConnectionRefused' });
          else if (answer) {
            await cdp('Fetch.fulfillRequest', {
              requestId,
              responseCode: answer.status ?? 200,
              responseHeaders: Object.entries({ 'Content-Type': answer.type ?? 'application/json', ...answer.headers }).map(([name, value]) => ({ name, value })),
              body: Buffer.from(typeof answer.body === 'string' ? answer.body : JSON.stringify(answer.body ?? {})).toString('base64'),
            });
          } else await cdp('Fetch.continueRequest', { requestId });
        } catch { /* the page has gone in the meantime */ }
      }
    });
    await Promise.all(['Page', 'Runtime', 'Network', 'Log'].map((domain) => cdp(`${domain}.enable`)));
    const resize = (w, h, asPhone = mobile) => cdp('Emulation.setDeviceMetricsOverride', { width: w, height: h, deviceScaleFactor: 1, mobile: asPhone });
    await resize(width, height);
    if (timezone) await cdp('Emulation.setTimezoneOverride', { timezoneId: timezone });
    if (locale) await cdp('Emulation.setLocaleOverride', { locale });
    if (media) await cdp('Emulation.setEmulatedMedia', { features: Object.entries(media).map(([name, value]) => ({ name, value })) });

    const page = {
      context: browserContextId,
      cdp,
      errors,
      requests,
      dialogs,
      resize,

      // Runs code in the page: either text, or a function with its (JSON) arguments.
      async run(code, ...args) {
        const expression = typeof code === 'function' ? `(${code})(...${JSON.stringify(args)})` : code;
        const { result, exceptionDetails } = await cdp('Runtime.evaluate', { expression, awaitPromise: true, returnByValue: true, userGesture: true });
        if (exceptionDetails) throw new Error(exceptionDetails.exception?.description || exceptionDetails.text);
        return result.value;
      },

      // Waits until the code returns something truthy, and returns that.
      async waitFor(code, ...args) {
        const deadline = Date.now() + PATIENCE_MS;
        for (;;) {
          if (socket.readyState !== WebSocket.OPEN) throw new Error('The browser has stopped');
          const value = await page.run(code, ...args).catch(() => null); // the page may be changing
          if (value) return value;
          if (Date.now() > deadline) throw new Error(`Waited in vain for: ${code} ${args.length ? JSON.stringify(args) : ''}`);
          await sleep(50);
        }
      },

      async goto(url, { waitForLoad = true } = {}) {
        const done = new Promise((resolve) => { loaded = resolve; });
        await cdp('Page.navigate', { url });
        if (!waitForLoad) return;
        let timer; // stopped afterwards: a running timer would keep the tests from ending
        const tooLong = new Promise((resolve, reject) => { timer = setTimeout(() => reject(new Error(`${url} did not finish loading`)), PATIENCE_MS); });
        await Promise.race([done, tooLong]).finally(() => clearTimeout(timer));
      },

      // Answers requests in place of the server. `answer(request)` returns nothing (let it
      // through), 'fail' (no connection) or { status, body, type, headers }; it may take its time.
      async intercept(answer, urlPattern = '*') {
        intercept = answer;
        if (answer) await cdp('Fetch.enable', { patterns: [{ urlPattern }] }); else await cdp('Fetch.disable');
      },

      // --- Real mouse and keyboard ---
      async mouse(type, x, y, { button = 'left' } = {}) {
        const pressed = type !== 'mouseReleased' && type !== 'hover';
        await cdp('Input.dispatchMouseEvent', {
          type: type === 'hover' ? 'mouseMoved' : type, x, y, button: type === 'hover' ? 'none' : button, buttons: pressed ? 1 : 0, clickCount: 1,
        });
      },
      async clickAt(x, y) {
        await page.mouse('hover', x, y);
        await page.mouse('mousePressed', x, y);
        await page.mouse('mouseReleased', x, y);
      },
      // The middle of an element on screen, after scrolling to it. A smooth scroll can still be
      // under way (focusing a field starts one), so this waits until the element stands still.
      async centreOf(selector) {
        const point = await page.run(async (sel) => {
          const el = document.querySelector(sel);
          if (!el) return null;
          const centre = () => { const box = el.getBoundingClientRect(); return { x: box.left + box.width / 2, y: box.top + box.height / 2 }; };
          const nextFrame = () => new Promise((resolve) => { requestAnimationFrame(resolve); setTimeout(resolve, 100); });
          let last = {};
          for (let still = 0; still < 3; await nextFrame()) {
            const now = centre();
            if (now.x === last.x && now.y === last.y) { still += 1; continue; }
            still = 0;
            el.scrollIntoView({ block: 'center', inline: 'center', behavior: 'instant' });
            last = centre();
          }
          return last;
        }, selector);
        if (!point) throw new Error(`There is no ${selector} on the page`);
        return point;
      },
      async click(selector) {
        const { x, y } = await page.centreOf(selector);
        await page.clickAt(x, y);
      },
      async drag(from, to) {
        await page.mouse('hover', from.x, from.y);
        await page.mouse('mousePressed', from.x, from.y);
        for (let step = 1; step <= 10; step += 1) {
          await page.mouse('mouseMoved', from.x + ((to.x - from.x) * step) / 10, from.y + ((to.y - from.y) * step) / 10);
          await sleep(20);
        }
        await page.mouse('mouseReleased', to.x, to.y);
      },
      // key('Tab'), key('Tab', { shift: true }), key('Enter'), key('Escape'), key(' '), key('7')
      async key(key, { shift = false } = {}) {
        const codes = { Tab: 9, Enter: 13, Escape: 27, ' ': 32, Backspace: 8 };
        const code = codes[key] ?? key.toUpperCase().charCodeAt(0);
        const event = { key, code: key === ' ' ? 'Space' : key, windowsVirtualKeyCode: code, nativeVirtualKeyCode: code, modifiers: shift ? 8 : 0 };
        const text = key === 'Enter' ? '\r' : key.length === 1 ? key : undefined;
        await cdp('Input.dispatchKeyEvent', { type: text ? 'keyDown' : 'rawKeyDown', ...event, text });
        await cdp('Input.dispatchKeyEvent', { type: 'keyUp', ...event });
      },
      // Replaces the text of a field the way a person would. Use set() for dates, times and lists.
      async type(selector, text) {
        await page.run((sel) => {
          const el = document.querySelector(sel);
          // Focusing a field that is out of sight starts a smooth scroll, which would still be
          // moving the page during the next click. So the field is brought into sight first.
          el.scrollIntoView({ block: 'center', behavior: 'instant' });
          el.focus();
          el.select?.();
        }, selector);
        if (text) await cdp('Input.insertText', { text }); else await page.key('Backspace');
      },
      async set(selector, value) {
        await page.run((sel, v) => {
          const el = document.querySelector(sel);
          el.value = v;
          el.dispatchEvent(new Event('input', { bubbles: true }));
          el.dispatchEvent(new Event('change', { bubbles: true }));
        }, selector, value);
      },

      text: (selector) => page.run((sel) => document.querySelector(sel)?.textContent.trim().replace(/\s+/g, ' ') ?? null, selector),
      async screenshot(file) {
        const { data } = await cdp('Page.captureScreenshot', { format: 'png' });
        fs.writeFileSync(file, Buffer.from(data, 'base64'));
      },
      async close() {
        pages.delete(sessionId);
        await send('Target.closeTarget', { targetId }).catch(() => {});
      },
    };
    return page;
  }

  return {
    newPage,
    async close() {
      const gone = new Promise((resolve) => { if (child.exitCode !== null) resolve(); else child.once('exit', resolve); });
      send('Browser.close').catch(() => {});
      await Promise.race([gone, new Promise((resolve) => setTimeout(resolve, 5000).unref())]); // unref: do not keep the tests from ending
      socket.close();
      child.kill();
      await removeProfile();
    },
  };
}
