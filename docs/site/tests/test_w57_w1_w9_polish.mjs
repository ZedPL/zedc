// Focused unit tests for CLAUDE_AUDIT W1, W2, W4, W5, W7, and W9 in docs/site/.
import assert from 'node:assert/strict';
import fs from 'node:fs/promises';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

import {
  CONTROL_DEBOUNCE_MS,
  EDITOR_DEBOUNCE_MS,
  PLAYGROUND_TIMEOUT_MS,
  createCoalescedEvaluator,
  createWorkerPlaygroundRunner,
  init as initApp,
} from '../app.js';
import { parseZedNumericLiteral, snapNumericLiteral } from '../runtime/directives.js';
import { computeDbspLiveRowTotal, renderDbspWaveSvg } from '../visualizers/dag_viz.js';

const here = path.dirname(fileURLToPath(import.meta.url));
const siteRoot = path.resolve(here, '..');

// ---------------------------------------------------------------------------
// 1. W1: Debouncing, latest-wins coalescing, AbortSignal cancellation, and
//    worker timeout budget protection with zero re-download on respawn.
// ---------------------------------------------------------------------------
{
  assert.equal(EDITOR_DEBOUNCE_MS, 140);
  assert.equal(CONTROL_DEBOUNCE_MS, 50);
  assert.equal(PLAYGROUND_TIMEOUT_MS, 2000);

  // Rapid typing burst must debounce into one eval; cancel() must abort in-flight signal.
  const seen = [];
  const abortedSignals = [];
  const scheduler = createCoalescedEvaluator(
    async (src, { signal } = {}) => {
      seen.push(src);
      await new Promise((resolve) => {
        const t = setTimeout(resolve, 40);
        signal?.addEventListener(
          'abort',
          () => {
            clearTimeout(t);
            abortedSignals.push(src);
            resolve();
          },
          { once: true },
        );
      });
    },
    { debounceMs: 20 },
  );

  for (let i = 1; i <= 8; i += 1) {
    scheduler.schedule(`.x = ${i};`, { delayMs: 20 });
  }
  await new Promise((r) => setTimeout(r, 30));
  assert.deepEqual(seen, ['.x = 8;'], 'W1: rapid keystrokes must debounce into latest source');
  scheduler.cancel();
  assert.deepEqual(
    abortedSignals,
    ['.x = 8;'],
    'W1: cancel() must abort the in-flight evaluation AbortSignal',
  );

  // Worker runner: AbortSignal cancels queued requests without posting to worker,
  // and terminateOnAbort cancels active hung requests & respawns without re-downloading.
  let moduleLoads = 0;
  let workerSpawns = 0;
  let workerTerminates = 0;
  const postedSources = [];

  const runner = createWorkerPlaygroundRunner({
    timeoutMs: 120,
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
          postedSources.push(msg.source);
          if (msg.source.includes('hang')) {
            // Never replies (simulates runaway evaluation).
            return;
          }
          setTimeout(() => {
            for (const fn of listeners.get('message') || []) {
              fn({ data: { id: msg.id, ok: true, result: { ok: true, value: msg.source } } });
            }
          }, 10);
        },
        terminate() {
          workerTerminates += 1;
        },
      };
    },
  });

  // Pre-aborted signal resolves canceled immediately without spawning a worker.
  const preAborted = new AbortController();
  preAborted.abort();
  const preRes = await runner.evaluate('.x = 0;', { signal: preAborted.signal });
  assert.equal(preRes.ok, false);
  assert.equal(preRes.canceled, true);
  assert.equal(workerSpawns, 0);

  // Queue a second request behind an active hung request, then abort the queued one.
  const activeCtrl = new AbortController();
  const queuedCtrl = new AbortController();
  const activePromise = runner.evaluate('hang()', {
    signal: activeCtrl.signal,
    terminateOnAbort: true,
  });
  const queuedPromise = runner.evaluate('.stale = 1;', { signal: queuedCtrl.signal });
  queuedCtrl.abort();
  const queuedRes = await queuedPromise;
  assert.equal(queuedRes.canceled, true, 'W1: aborted queued request must resolve canceled');

  // Wait briefly for worker init + post, then abort the active hung evaluation.
  await new Promise((r) => setTimeout(r, 15));
  activeCtrl.abort();
  const activeRes = await activePromise;
  assert.equal(activeRes.canceled, true, 'W1: terminateOnAbort must cancel active hung worker');
  assert.equal(workerTerminates, 1);
  assert.ok(!postedSources.includes('.stale = 1;'), 'W1: canceled queued request must never reach worker');

  // Follow-up evaluation respawns worker cleanly using cached module (zero re-download).
  const okRes = await runner.evaluate('.ok = 42;');
  assert.equal(okRes.ok, true);
  assert.equal(okRes.value, '.ok = 42;');
  assert.equal(moduleLoads, 1, 'W1: worker respawn must reuse cached WASM module (zero re-download)');
  assert.equal(workerSpawns, 2);

  // cancelPending() flushes queued requests cleanly.
  const pSlow = runner.evaluate('hang()');
  const pQueued = runner.evaluate('.dropped = 1;');
  await new Promise((r) => setTimeout(r, 10));
  runner.cancelPending({ abortActive: true });
  assert.equal((await pQueued).canceled, true);
  assert.equal((await pSlow).canceled, true);

  runner.terminate();
}

// ---------------------------------------------------------------------------
// 2. W2: Confirm dead duplicate JS evaluator remains absent & tests use WASM.
// ---------------------------------------------------------------------------
{
  const deadFiles = [
    'workbench.js',
    'runtime/reactive_runner.js',
    'runtime/reactive_parser.js',
    'runtime/zed0_runner.js',
  ];
  for (const rel of deadFiles) {
    await assert.rejects(() => fs.access(path.join(siteRoot, rel)), `W2: ${rel} must not exist`);
  }
  const toc = JSON.parse(await fs.readFile(path.join(siteRoot, 'toc.json'), 'utf8'));
  assert.equal(toc.runnerContract.wasmEntry, 'runtime/playground_wasm.js');
  const workbenchTest = await fs.readFile(path.join(siteRoot, 'test_workbench.mjs'), 'utf8');
  assert.ok(workbenchTest.includes('./runtime/playground_wasm.js'));
}

// ---------------------------------------------------------------------------
// 3. W4: snapNumericLiteral strict [min, max] clamping & precision preservation.
// ---------------------------------------------------------------------------
{
  // Strict [min, max] even when rounding would push formatted literal above max.
  const roundedEdge = snapNumericLiteral(0.8999999999999, { min: 0, max: 0.8999999999999, step: 0.3 });
  assert.equal(roundedEdge, '0.6');
  assert.ok(Number(roundedEdge) <= 0.8999999999999, 'W4: formatted value must stay <= max');

  // Empty/whitespace strings must fall back to min (not coerce to 0 when min < 0).
  assert.equal(snapNumericLiteral('', { min: -10, max: 10, step: 1 }), '-10');
  assert.equal(snapNumericLiteral('   ', { min: -5, max: 5, step: 0.5 }), '-5.0');
  assert.equal(snapNumericLiteral('not-a-number', { min: 2.5, max: 10, step: 0.5 }), '2.5');
  assert.equal(snapNumericLiteral(42, null), '0');

  // Underscore literals and significant-digit / scientific notation precision.
  assert.equal(parseZedNumericLiteral('1_250.5'), 1250.5);
  assert.ok(Number.isNaN(parseZedNumericLiteral('   ')));
  assert.equal(snapNumericLiteral('1_500', { min: 0, max: 2000, step: 250 }), '1500');
  assert.equal(snapNumericLiteral(3e-7, { min: 0, max: 1e-6, step: 1e-7 }), '0.0000003');
  assert.equal(snapNumericLiteral(2.5e-6, { min: 0, max: 1e-5, step: 2.5e-6 }), '0.0000025');
  assert.equal(snapNumericLiteral(1.25, { min: 0.25, max: 5.25, step: 1 }), '1.25');
}

// ---------------------------------------------------------------------------
// 4. W5: Changing-rows DBSP diagram total always matches sum of rows.
// ---------------------------------------------------------------------------
{
  assert.equal(computeDbspLiveRowTotal([]), 0);
  assert.equal(computeDbspLiveRowTotal([1, 1, -1]), 1);
  assert.equal(
    computeDbspLiveRowTotal([
      { key: 'a', weight: 1 },
      { key: 'b', weight: 2 },
      { key: 'a', weight: -1 },
      { key: 'c', weight: 1 },
    ]),
    3,
  );
  assert.equal(computeDbspLiveRowTotal([1, -1, -1]), 0, 'W5: live row cardinality floors at 0');

  for (let w = 0; w <= 10; w += 1) {
    const svg = renderDbspWaveSvg({ waveIndex: w });
    assert.ok(svg.includes('data-total-rows="1"'), `W5: wave ${w} data-total-rows must be 1`);
    assert.ok(svg.includes('Total: 1 row'), `W5: wave ${w} label must show Total: 1 row`);
  }

  const customBatch = renderDbspWaveSvg({
    waveIndex: 3,
    deltas: [
      { key: 'k0', weight: 1 },
      { key: 'k1', weight: 1 },
      { key: 'k2', weight: 1 },
      { key: 'k0', weight: -1 },
    ],
  });
  assert.ok(customBatch.includes('data-total-rows="2"'));
  assert.ok(customBatch.includes('Total: 2 rows'));

  const emptyBatch = renderDbspWaveSvg({ waveIndex: 2, deltas: [1, -1] });
  assert.ok(emptyBatch.includes('data-total-rows="0"'));
  assert.ok(emptyBatch.includes('Total: 0 rows'));
}

// ---------------------------------------------------------------------------
// 5. W7: Per-lesson fetch failure (404, network error, malformed JSON) isolates
//    the error to a fallback card with Retry recovery without breaking the page.
// ---------------------------------------------------------------------------
{
  const makeEl = (id = '', docRef = null) => {
    const listeners = new Map();
    const attrs = new Map();
    const classes = new Set();
    const queryCache = new Map();
    const el = {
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
        toggle: (c, force) => {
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
          const child = makeEl(sel, docRef);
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
    return el;
  };

  const prevDoc = globalThis.document;
  const prevWin = globalThis.window;
  const prevFetch = globalThis.fetch;
  const prevWarn = console.warn;
  const warnings = [];
  let flakyAttempts = 0;

  try {
    console.warn = (...args) => warnings.push(args.join(' '));
    const byId = new Map();
    const docRoot = makeEl('html');
    const bodyEl = makeEl('body');
    const layoutEl = makeEl('layout');
    docRoot.setAttribute('data-theme', 'dark');

    const mockDoc = {
      documentElement: docRoot,
      body: bodyEl,
      defaultView: { innerWidth: 1024, innerHeight: 768 },
      getElementById: (id) => byId.get(id) || null,
      querySelector: (sel) => (sel === '.layout' ? layoutEl : null),
      querySelectorAll: () => [],
      createElement: (tag) => makeEl(tag, mockDoc),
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
      byId.set(id, makeEl(id, mockDoc));
    }

    globalThis.document = mockDoc;
    globalThis.window = {
      location: { hash: '#flaky-lesson' },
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
                  { id: 'flaky-lesson', title: 'Flaky', summary: 'Transient', anchor: '#flaky-lesson' },
                  { id: 'bad-json', title: 'Bad JSON', summary: 'Malformed', anchor: '#bad-json' },
                  { id: 'ok-lesson', title: 'Healthy', summary: 'OK', anchor: '#ok-lesson' },
                ],
              },
            ],
          }),
        };
      }
      if (url === 'pages/flaky-lesson.json') {
        flakyAttempts += 1;
        if (flakyAttempts === 1) {
          throw new TypeError('Failed to fetch');
        }
        return {
          ok: true,
          status: 200,
          json: async () => ({
            highlights: [],
            sections: [],
            examples: [{ title: 'Recovered', description: 'Now works', code: '.x = 7;\n' }],
          }),
        };
      }
      if (url === 'pages/bad-json.json') {
        return { ok: true, status: 200, json: async () => null };
      }
      if (url === 'pages/ok-lesson.json') {
        return {
          ok: true,
          status: 200,
          json: async () => ({
            highlights: [],
            sections: [],
            examples: [{ title: 'OK', description: 'Fine', code: '.y = 1;\n' }],
          }),
        };
      }
      return { ok: false, status: 404, json: async () => ({}) };
    };

    await initApp({ forceRebind: true });
    const view = byId.get('topic-view');
    assert.ok(view.innerHTML.includes('Lesson Unavailable'), 'W7: network error must render fallback card');
    assert.ok(view.innerHTML.includes('data-retry-lesson'), 'W7: fallback card must offer Retry button');
    assert.ok(warnings.some((w) => w.includes('flaky-lesson') && w.includes('Failed to fetch')));

    // Clicking Retry recovers the lesson cleanly once fetch succeeds.
    view.querySelector('[data-retry-lesson]').dispatch('click', {});
    await new Promise((r) => setTimeout(r, 25));
    assert.ok(
      !view.innerHTML.includes('Lesson Unavailable') && view.innerHTML.includes('Interactive Playground'),
      'W7: Retry button must recover lesson after transient failure',
    );

    // Navigating to malformed-JSON lesson renders fallback without poisoning sibling navigation.
    byId.get('next-topic').dispatch('click', {});
    await new Promise((r) => setTimeout(r, 25));
    assert.ok(view.innerHTML.includes('Lesson Unavailable'), 'W7: malformed JSON payload must render fallback card');
    assert.ok(warnings.some((w) => w.includes('bad-json') && w.includes('Invalid lesson JSON payload')));

    // Navigating onward to healthy lesson succeeds cleanly.
    byId.get('next-topic').dispatch('click', {});
    await new Promise((r) => setTimeout(r, 25));
    assert.ok(
      !view.innerHTML.includes('Lesson Unavailable') && view.innerHTML.includes('Interactive Playground'),
      'W7: sibling lesson after malformed lesson must still load cleanly',
    );
  } finally {
    console.warn = prevWarn;
    globalThis.document = prevDoc;
    globalThis.window = prevWin;
    globalThis.fetch = prevFetch;
  }
}

// ---------------------------------------------------------------------------
// 6. W1 residual: Navigating away from a lesson with a running evaluation in
//    renderTopic/runEval passes terminateOnAbort: true so the hung worker is
//    cancelled immediately (not after 2s) and the next lesson runs cleanly.
// ---------------------------------------------------------------------------
{
  const makeNavEl = (id = '', docRef = null) => {
    const listeners = new Map();
    const attrs = new Map();
    const classes = new Set();
    const queryCache = new Map();
    const el = {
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
        toggle: (c, force) => {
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
          const child = makeNavEl(sel, docRef);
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
    return el;
  };

  const prevDoc = globalThis.document;
  const prevWin = globalThis.window;
  const prevFetch = globalThis.fetch;

  let navModuleLoads = 0;
  let navWorkerSpawns = 0;
  let navWorkerTerminates = 0;
  const navPosted = [];

  const navRunner = createWorkerPlaygroundRunner({
    timeoutMs: PLAYGROUND_TIMEOUT_MS,
    moduleLoader: async () => {
      navModuleLoads += 1;
      return { __cachedNavMod: true };
    },
    workerFactory() {
      navWorkerSpawns += 1;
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
          navPosted.push(msg.source);
          if (msg.source.includes('hang_lesson_one')) {
            // Never replies — simulates runaway evaluation on Lesson 1.
            return;
          }
          setTimeout(() => {
            for (const fn of listeners.get('message') || []) {
              fn({
                data: {
                  id: msg.id,
                  ok: true,
                  result: { ok: true, value: '42', fields: {}, symbols: [], lines: [], inlays: [] },
                },
              });
            }
          }, 5);
        },
        terminate() {
          navWorkerTerminates += 1;
        },
      };
    },
  });

  try {
    const byId = new Map();
    const docRoot = makeNavEl('html');
    const bodyEl = makeNavEl('body');
    const layoutEl = makeNavEl('layout');
    docRoot.setAttribute('data-theme', 'dark');

    const mockDoc = {
      documentElement: docRoot,
      body: bodyEl,
      defaultView: { innerWidth: 1024, innerHeight: 768 },
      getElementById: (id) => byId.get(id) || null,
      querySelector: (sel) => (sel === '.layout' ? layoutEl : null),
      querySelectorAll: () => [],
      createElement: (tag) => makeNavEl(tag, mockDoc),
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
      byId.set(id, makeNavEl(id, mockDoc));
    }

    globalThis.document = mockDoc;
    globalThis.window = {
      ZedPlayground: navRunner,
      location: { hash: '#hang-lesson' },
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
                  { id: 'hang-lesson', title: 'Hung Eval', summary: 'Slow', anchor: '#hang-lesson' },
                  { id: 'fast-lesson', title: 'Fast Eval', summary: 'Fast', anchor: '#fast-lesson' },
                ],
              },
            ],
          }),
        };
      }
      if (url === 'pages/hang-lesson.json') {
        return {
          ok: true,
          status: 200,
          json: async () => ({
            highlights: [],
            sections: [],
            examples: [{ title: 'Slow', description: 'Hangs', code: 'hang_lesson_one();\n' }],
          }),
        };
      }
      if (url === 'pages/fast-lesson.json') {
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
    // Wait briefly so Lesson 1's hung eval is in-flight inside the worker.
    await new Promise((r) => setTimeout(r, 25));
    assert.equal(navWorkerSpawns, 1, 'W1: Lesson 1 must spawn worker 1');
    assert.equal(navWorkerTerminates, 0, 'W1: worker 1 still running before navigation');
    assert.ok(navPosted.some((s) => s.includes('hang_lesson_one')));

    // Navigate away to Lesson 2: must immediately terminate hung worker (NOT wait 2000ms).
    const tNav0 = Date.now();
    byId.get('next-topic').dispatch('click', {});
    await new Promise((r) => setTimeout(r, 40));
    const navElapsed = Date.now() - tNav0;

    assert.equal(
      navWorkerTerminates,
      1,
      'W1: navigating away from lesson must pass terminateOnAbort: true and terminate hung worker immediately',
    );
    assert.ok(
      navElapsed < 500,
      `W1: lesson navigation must cancel in-flight worker immediately (<500ms, not 2000ms), took ${navElapsed}ms`,
    );
    assert.equal(navModuleLoads, 1, 'W1: respawned worker must reuse cached WASM module');
    assert.equal(navWorkerSpawns, 2, 'W1: Lesson 2 must run on fresh respawned worker');
    assert.ok(navPosted.some((s) => s.includes('.ans = 42;')));
    const outPanel = byId.get('topic-view').querySelector('[data-output-panel]');
    assert.ok(
      outPanel.innerHTML.includes('42'),
      `W1: Lesson 2 output panel must render result 42, got: ${outPanel.innerHTML}`,
    );
  } finally {
    navRunner.terminate();
    globalThis.document = prevDoc;
    globalThis.window = prevWin;
    globalThis.fetch = prevFetch;
  }
}

console.log('W57_W1_W9_POLISH_TESTS_OK');
