// Focused W1 residual regression test: leaving a lesson or starting a new
// evaluation in docs/site/app.js immediately cancels & terminates any running
// slow/hung worker evaluation via { signal, terminateOnAbort: true }.
import assert from 'node:assert/strict';
import fs from 'node:fs/promises';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

import {
  PLAYGROUND_TIMEOUT_MS,
  createWorkerPlaygroundRunner,
  init as initApp,
} from '../app.js';

const here = path.dirname(fileURLToPath(import.meta.url));
const siteRoot = path.resolve(here, '..');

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

// 1. Source check: runEval passes terminateOnAbort: true and cleanupTopic calls cancelPending.
{
  const appSrc = await fs.readFile(path.join(siteRoot, 'app.js'), 'utf8');
  assert.ok(
    appSrc.includes('playground.evaluate(sourceCode, { signal, terminateOnAbort: true })'),
    'W1: runEval must pass { signal, terminateOnAbort: true } to playground.evaluate',
  );
  assert.ok(
    appSrc.includes('playground.check(sourceCode, { signal, terminateOnAbort: true })'),
    'W1: runEval must pass { signal, terminateOnAbort: true } to playground.check',
  );
  assert.ok(
    appSrc.includes('cancelPending?.()'),
    'W1: cleanupTopic must invoke cancelPending so no queued requests linger across lessons',
  );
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
          postedSources.push(msg.source);
          if (msg.source.includes('hang_eval')) {
            return;
          }
          const value = msg.source.includes('77') ? '77' : '42';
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

    // B: Reset back to hung code, queue a stray format request, then navigate away to Lesson 2.
    byId.get('topic-view').querySelector('[data-reset]').dispatch('click', {});
    await new Promise((r) => setTimeout(r, 25));
    assert.equal(workerTerminates, 1, 'W1: fast eval finished cleanly before reset');
    const strayFormatPromise = runner.format('queued_format();\n');

    const tNav0 = Date.now();
    byId.get('next-topic').dispatch('click', {});
    await new Promise((r) => setTimeout(r, 40));
    const navMs = Date.now() - tNav0;

    const strayFormatRes = await strayFormatPromise;
    assert.equal(strayFormatRes.canceled, true, 'W1: cleanupTopic must cancel queued requests via cancelPending');
    assert.equal(workerTerminates, 2, 'W1: navigating away must immediately terminate hung worker');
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
