// Focused W1 behavioral regression test: drives createCoalescedEvaluator,
// createWorkerPlaygroundRunner, and initApp with a stand-in Worker to verify
// which evaluations abort vs complete across edits, sliders, check fallbacks,
// queued requests, and lesson navigation (zero fragile app.js string searches).
import assert from 'node:assert/strict';

import {
  EDITOR_DEBOUNCE_MS,
  PLAYGROUND_TIMEOUT_MS,
  createCoalescedEvaluator,
  createWorkerPlaygroundRunner,
  init as initApp,
} from '../app.js';

function makeMockEl(id = '', docRef = null) {
  const listeners = new Map();
  const attrs = new Map();
  const classes = new Set();
  const queryCache = new Map();
  return {
    id,
    hidden: false,
    disabled: false,
    value: '',
    textContent: '',
    innerHTML: '',
    style: {},
    scrollHeight: 100,
    scrollTop: 0,
    scrollLeft: 0,
    children: [],
    isConnected: true,
    get ownerDocument() {
      return docRef || globalThis.document;
    },
    focus() {},
    remove() {
      this.isConnected = false;
    },
    contains(other) {
      return other === this || this.children.includes(other);
    },
    getBoundingClientRect() {
      return { left: 0, top: 0, right: 100, bottom: 20, width: 100, height: 20 };
    },
    closest() {
      return null;
    },
    classList: {
      add: (c) => classes.add(c),
      remove: (c) => classes.delete(c),
      toggle(c, force) {
        if (force === undefined) {
          if (classes.has(c)) {
            classes.delete(c);
            return false;
          }
          classes.add(c);
          return true;
        }
        if (force) classes.add(c);
        else classes.delete(c);
        return Boolean(force);
      },
      contains: (c) => classes.has(c),
    },
    setAttribute: (k, v) => attrs.set(k, String(v)),
    getAttribute: (k) => attrs.get(k) ?? null,
    addEventListener(ev, fn) {
      if (!listeners.has(ev)) listeners.set(ev, []);
      listeners.get(ev).push(fn);
    },
    dispatch(ev, payload = {}) {
      for (const fn of listeners.get(ev) || []) fn(payload);
    },
    querySelector(sel) {
      if (!queryCache.has(sel)) {
        const child = makeMockEl(sel, docRef);
        queryCache.set(sel, child);
        this.children.push(child);
      }
      return queryCache.get(sel);
    },
    querySelectorAll: () => [],
    appendChild(c) {
      this.children.push(c);
      return c;
    },
  };
}

// 1. Behavioral scheduler + worker runner tests (no fragile source-string searches on app.js).
{
  let moduleLoads = 0;
  let workerSpawns = 0;
  let workerTerminates = 0;
  const posted = [];
  const completed = [];
  const canceled = [];

  const runner = createWorkerPlaygroundRunner({
    timeoutMs: PLAYGROUND_TIMEOUT_MS,
    moduleLoader: async () => {
      moduleLoads += 1;
      return { __cachedWasmMod: true };
    },
    workerFactory() {
      workerSpawns += 1;
      let alive = true;
      const listeners = new Map();
      return {
        addEventListener(type, fn) {
          if (!listeners.has(type)) listeners.set(type, []);
          listeners.get(type).push(fn);
        },
        postMessage(msg) {
          if (!alive) return;
          if (msg?.type === 'init') {
            setTimeout(() => {
              if (!alive) return;
              for (const fn of listeners.get('message') || []) {
                fn({ data: { type: 'ready', ok: true } });
              }
            }, 1);
            return;
          }
          posted.push({ op: msg.op, source: msg.source });
          if (msg.source.includes('hang_')) {
            return;
          }
          const delay = msg.source.includes('medium_') ? 35 : 5;
          setTimeout(() => {
            if (!alive) return;
            for (const fn of listeners.get('message') || []) {
              fn({
                data: {
                  id: msg.id,
                  ok: true,
                  result: { ok: true, value: msg.source.trim(), fields: {}, symbols: [], lines: [], inlays: [] },
                },
              });
            }
          }, delay);
        },
        terminate() {
          alive = false;
          workerTerminates += 1;
        },
      };
    },
  });

  try {
    const scheduler = createCoalescedEvaluator(
      async (source, { signal } = {}) => {
        const res = await runner.evaluate(source, { signal, terminateOnAbort: true });
        if (res?.canceled) {
          canceled.push(source);
        } else if (res?.ok) {
          completed.push(source);
        }
      },
      { debounceMs: 15 },
    );

    // 1A: abortInFlight: true immediately aborts a hung evaluation and completes the newest one.
    const t0 = Date.now();
    scheduler.schedule('hang_first', { immediate: true, abortInFlight: true });
    await new Promise((r) => setTimeout(r, 20));
    assert.equal(workerSpawns, 1, 'W1-1A: first hung eval spawns worker 1');
    assert.equal(workerTerminates, 0, 'W1-1A: worker 1 still active before replacement');

    scheduler.schedule('fast_second', { immediate: true, abortInFlight: true });
    await new Promise((r) => setTimeout(r, 40));
    const dt = Date.now() - t0;
    assert.ok(dt < 500, `W1-1A: replacement eval must abort hung worker immediately, took ${dt}ms`);
    assert.equal(workerTerminates, 1, 'W1-1A: hung worker must be terminated once');
    assert.equal(workerSpawns, 2, 'W1-1A: replacement eval respawns worker 2');
    assert.equal(moduleLoads, 1, 'W1-1A: cached WASM module must not reload');
    assert.deepEqual(canceled, ['hang_first'], 'W1-1A: hung eval must be recorded as canceled');
    assert.deepEqual(completed, ['fast_second'], 'W1-1A: only replacement eval must complete');

    // 1B: Slider-style updates (abortInFlight: false) let in-flight finish and coalesce intermediate values.
    completed.length = 0;
    canceled.length = 0;
    posted.length = 0;
    const termsBeforeSlider = workerTerminates;
    scheduler.schedule('medium_s1', { immediate: true, abortInFlight: false });
    await new Promise((r) => setTimeout(r, 10));
    scheduler.schedule('slider_s2', { delayMs: 5, abortInFlight: false });
    scheduler.schedule('slider_s3', { delayMs: 5, abortInFlight: false });
    scheduler.schedule('slider_s4', { delayMs: 5, abortInFlight: false });
    await new Promise((r) => setTimeout(r, 90));
    assert.equal(
      workerTerminates,
      termsBeforeSlider,
      'W1-1B: slider updates (abortInFlight: false) must not terminate an in-flight worker',
    );
    assert.deepEqual(
      completed,
      ['medium_s1', 'slider_s4'],
      'W1-1B: in-flight eval and final coalesced slider value must complete; intermediates dropped',
    );
    assert.equal(
      posted.some((p) => p.source === 'slider_s2' || p.source === 'slider_s3'),
      false,
      'W1-1B: superseded intermediate slider values must never be posted to the worker',
    );

    // 1C: cancelPending() + scheduler.cancel() aborts hung eval and cancels queued work cleanly.
    completed.length = 0;
    canceled.length = 0;
    scheduler.schedule('hang_before_nav', { immediate: true, abortInFlight: true });
    await new Promise((r) => setTimeout(r, 20));
    const queuedFmt = runner.format('queued_before_nav');
    scheduler.schedule('debounced_after_nav', { delayMs: 25, abortInFlight: true });
    runner.cancelPending();
    scheduler.cancel();
    await new Promise((r) => setTimeout(r, 50));
    const fmtRes = await queuedFmt;
    assert.equal(fmtRes.canceled, true, 'W1-1C: queued format request must be canceled');
    assert.equal(workerTerminates, termsBeforeSlider + 1, 'W1-1C: cancel must terminate hung worker');
    assert.deepEqual(canceled, ['hang_before_nav'], 'W1-1C: hung eval must abort on cancel');
    assert.deepEqual(completed, [], 'W1-1C: neither hung nor debounced eval may complete after cancel');
  } finally {
    runner.terminate();
  }
}

// 2. End-to-end navigation & new-evaluation abort tests against real createWorkerPlaygroundRunner.
{
  const prevDoc = globalThis.document;
  const prevWin = globalThis.window;
  const prevFetch = globalThis.fetch;

  let moduleLoads = 0;
  let workerSpawns = 0;
  let workerTerminates = 0;
  const postedSources = [];

  const runner = createWorkerPlaygroundRunner({
    timeoutMs: PLAYGROUND_TIMEOUT_MS,
    moduleLoader: async () => {
      moduleLoads += 1;
      return { __cachedWasmMod: true };
    },
    workerFactory() {
      workerSpawns += 1;
      const listeners = new Map();
      return {
        addEventListener(type, fn) {
          if (!listeners.has(type)) listeners.set(type, []);
          listeners.get(type).push(fn);
        },
        postMessage(msg) {
          if (msg?.type === 'init') {
            setTimeout(() => {
              for (const fn of listeners.get('message') || []) {
                fn({ data: { type: 'ready', ok: true } });
              }
            }, 1);
            return;
          }
          postedSources.push(`${msg.op}:${msg.source}`);
          if (msg.op === 'evaluate' && msg.source.includes('hang_eval')) {
            return;
          }
          if (msg.op === 'evaluate' && msg.source.includes('hang_check')) {
            setTimeout(() => {
              for (const fn of listeners.get('message') || []) {
                fn({
                  data: {
                    id: msg.id,
                    ok: true,
                    result: { ok: false, error: 'runtime failure', diagnostics: [] },
                  },
                });
              }
            }, 3);
            return;
          }
          if (msg.op === 'check' && msg.source.includes('hang_check')) {
            return;
          }
          const value = msg.source.includes('99')
            ? '99'
            : msg.source.includes('77')
              ? '77'
              : '42';
          setTimeout(() => {
            for (const fn of listeners.get('message') || []) {
              fn({
                data: {
                  id: msg.id,
                  ok: true,
                  result: { ok: true, value, fields: {}, symbols: [], lines: [], inlays: [] },
                },
              });
            }
          }, 5);
        },
        terminate() {
          workerTerminates += 1;
        },
      };
    },
  });

  try {
    const byId = new Map();
    const docRoot = makeMockEl('html');
    const bodyEl = makeMockEl('body');
    const layoutEl = makeMockEl('layout');
    docRoot.setAttribute('data-theme', 'dark');

    const mockDoc = {
      documentElement: docRoot,
      body: bodyEl,
      defaultView: { innerWidth: 1024, innerHeight: 768 },
      getElementById: (id) => byId.get(id) || null,
      querySelector: (sel) => (sel === '.layout' ? layoutEl : null),
      querySelectorAll: () => [],
      createElement: (tag) => makeMockEl(tag, mockDoc),
    };
    for (const id of [
      'runner-badge',
      'topic-view',
      'toc-tree',
      'toc-filter',
      'expand-all',
      'collapse-all',
      'prev-topic',
      'next-topic',
      'bfs-progress',
      'sidebar-toggle',
      'theme-toggle',
      'landing-view',
      'docs-layout',
      'nav-home',
      'nav-docs',
    ]) {
      byId.set(id, makeMockEl(id, mockDoc));
    }

    globalThis.document = mockDoc;
    globalThis.window = {
      ZedPlayground: runner,
      location: { hash: '#lesson-hung' },
      history: {
        replaceState: (_s, _t, url) => {
          globalThis.window.location.hash = url;
        },
      },
      addEventListener() {},
    };
    globalThis.fetch = async (url) => {
      if (url === 'toc.json') {
        return {
          ok: true,
          status: 200,
          json: async () => ({
            tiers: [
              {
                id: 't0',
                title: 'Tier 0',
                badge: 'T0',
                anchor: '#t0',
                expandedByDefault: true,
                topics: [
                  { id: 'lesson-hung', title: 'Hung', summary: 'Hung', anchor: '#lesson-hung' },
                  { id: 'lesson-fast', title: 'Fast', summary: 'Fast', anchor: '#lesson-fast' },
                ],
              },
            ],
          }),
        };
      }
      if (url === 'pages/lesson-hung.json') {
        return {
          ok: true,
          status: 200,
          json: async () => ({
            highlights: [],
            sections: [],
            examples: [{ title: 'Slow', description: 'Hangs', code: 'hang_eval_one();\n' }],
            experiment: {
              mode: 'executable',
              prompt: 'Load fast challenge',
              hint: 'Runs fast',
              tryCode: '.ans = 77;\n',
            },
          }),
        };
      }
      if (url === 'pages/lesson-fast.json') {
        return {
          ok: true,
          status: 200,
          json: async () => ({
            highlights: [],
            sections: [],
            examples: [{ title: 'Fast', description: 'Quick', code: '.ans = 42;\n' }],
          }),
        };
      }
      return { ok: false, status: 404, json: async () => ({}) };
    };

    await initApp({ forceRebind: true });
    await new Promise((r) => setTimeout(r, 25));
    assert.equal(workerSpawns, 1, 'W1: initial hung lesson spawns worker 1');
    assert.equal(workerTerminates, 0, 'W1: hung worker still active before abort');

    // A: Starting a new evaluation inside the SAME lesson (Load Challenge) immediately aborts the hung worker.
    const tNew0 = Date.now();
    byId.get('topic-view').querySelector('[data-load-exp]').dispatch('click', {});
    await new Promise((r) => setTimeout(r, 40));
    const newEvalMs = Date.now() - tNew0;
    assert.equal(workerTerminates, 1, 'W1: starting a new eval must immediately terminate the hung worker');
    assert.ok(newEvalMs < 500, `W1: new eval must not wait for 2000ms timeout, took ${newEvalMs}ms`);
    assert.equal(workerSpawns, 2, 'W1: new eval must respawn a fresh worker');
    assert.equal(moduleLoads, 1, 'W1: respawned worker must reuse cached WASM module');
    assert.ok(
      byId.get('topic-view').querySelector('[data-output-panel]').innerHTML.includes('77'),
      'W1: new eval must render 77 immediately',
    );

    // B: Trigger a hung playground.check() fallback, then abort it via an editor edit (debounced abortInFlight).
    const textarea = byId
      .get('topic-view')
      .querySelector('[data-editor-host]')
      .querySelector('.zed-editor-input');
    assert.ok(textarea, 'W1: mounted editor must expose .zed-editor-input textarea');
    textarea.value = 'hang_check_code();\n';
    byId.get('topic-view').querySelector('[data-run]').dispatch('click', {});
    await new Promise((r) => setTimeout(r, 30));
    assert.ok(
      postedSources.some((s) => s.startsWith('check:hang_check_code')),
      'W1: failed evaluate without diagnostics must fall through to playground.check',
    );
    const termsBeforeCheckAbort = workerTerminates;
    const tEdit0 = Date.now();
    textarea.value = '.ans = 99;\n';
    textarea.dispatch('input', {});
    await new Promise((r) => setTimeout(r, EDITOR_DEBOUNCE_MS + 50));
    const editMs = Date.now() - tEdit0;
    assert.equal(
      workerTerminates,
      termsBeforeCheckAbort + 1,
      'W1: editing while playground.check is hung must terminate the hung worker immediately',
    );
    assert.ok(editMs < 600, `W1: edit abort of hung check must not wait for 2000ms timeout, took ${editMs}ms`);
    assert.ok(
      byId.get('topic-view').querySelector('[data-output-panel]').innerHTML.includes('99'),
      'W1: edited evaluation must render 99 cleanly after aborting hung check',
    );

    // A formatter reply belongs to the editor revision that requested it.
    const formatButton = byId.get('topic-view').querySelector('[data-format]');
    const format = runner.format;
    let finishFormat;
    runner.format = () => new Promise((resolve) => { finishFormat = resolve; });
    textarea.value = 'main()->int=41;';
    textarea.dispatch('input', {});
    formatButton.dispatch('click', {});
    finishFormat({ ok: true, formatted: 'main() -> int = 41;\n' });
    await Promise.resolve();
    assert.equal(textarea.value, 'main() -> int = 41;\n', 'Format applies to the current revision');

    formatButton.dispatch('click', {});
    textarea.value = 'main()->int=42;';
    textarea.dispatch('input', {});
    finishFormat({ ok: true, formatted: 'main() -> int = 41;\n' });
    await Promise.resolve();
    assert.equal(textarea.value, 'main()->int=42;', 'A delayed format must preserve newer edits');
    formatButton.dispatch('click', {});
    byId.get('topic-view').querySelector('[data-load-exp]').dispatch('click', {});
    const output = byId.get('topic-view').querySelector('[data-output-panel]');
    const beforeFailure = output.innerHTML;
    finishFormat({ ok: false, error: 'Old source failed to format' });
    await Promise.resolve();
    assert.equal(output.innerHTML, beforeFailure, 'A stale format error must preserve the new example output');
    runner.format = format;
    await new Promise((r) => setTimeout(r, 25));

    // C: Reset back to hung code, queue a stray format request, then navigate away to Lesson 2.
    const termsBeforeNav = workerTerminates;
    byId.get('topic-view').querySelector('[data-reset]').dispatch('click', {});
    await new Promise((r) => setTimeout(r, 25));
    assert.equal(workerTerminates, termsBeforeNav, 'W1: fast eval finished cleanly before reset');
    const strayFormatPromise = runner.format('queued_format();\n');

    const tNav0 = Date.now();
    byId.get('next-topic').dispatch('click', {});
    await new Promise((r) => setTimeout(r, 40));
    const navMs = Date.now() - tNav0;

    const strayFormatRes = await strayFormatPromise;
    assert.equal(strayFormatRes.canceled, true, 'W1: cleanupTopic must cancel queued requests via cancelPending');
    assert.equal(workerTerminates, termsBeforeNav + 1, 'W1: navigating away must immediately terminate hung worker');
    assert.ok(navMs < 500, `W1: navigation must abort hung worker immediately (<500ms), took ${navMs}ms`);
    assert.equal(moduleLoads, 1, 'W1: navigation respawn must reuse cached WASM module');
    assert.ok(
      byId.get('topic-view').querySelector('[data-output-panel]').innerHTML.includes('42'),
      'W1: Lesson 2 must render 42 cleanly after aborting Lesson 1',
    );
  } finally {
    runner.terminate();
    globalThis.document = prevDoc;
    globalThis.window = prevWin;
    globalThis.fetch = prevFetch;
  }
}

console.log('W1_ABORT_ON_NAV_TESTS_OK');
