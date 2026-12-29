// RED-THEN-GREEN regression tests for CLAUDE_AUDIT.md W10 (slow WASM download
// must not trigger 2s eval timeout; compile once & pass WebAssembly.Module to
// workers) and W11 (strict CSP in firebase.json + zero inline scripts + all
// external script/img origins allowed, including benchmarks.js & charts).
import assert from 'node:assert/strict';
import fs from 'node:fs/promises';
import http from 'node:http';
import path from 'node:path';
import vm from 'node:vm';
import { fileURLToPath } from 'node:url';

import {
  PLAYGROUND_DOWNLOAD_TIMEOUT_MS,
  PLAYGROUND_TIMEOUT_MESSAGE,
  PLAYGROUND_TIMEOUT_MS,
  createWorkerPlaygroundRunner,
} from '../app.js';
import { isFailureAtom, isFailureUnionAtom, renderOutputPanel } from '../runtime/controls_ui.js';
import * as playgroundWasm from '../runtime/playground_wasm.js';
import * as playgroundWorker from '../playground_worker.js';

const here = path.dirname(fileURLToPath(import.meta.url));
const siteRoot = path.resolve(here, '..');
const repoRoot = path.resolve(here, '../../..');

// ============================================================================
// W10: Shared single-compile WebAssembly.Module + worker ready handshake +
//      3-second simulated WASM loader succeeds (no E_TIMEOUT) while genuine
//      infinite recursion still times out in <= 2s without re-downloading.
// ============================================================================
{
  assert.equal(
    typeof playgroundWasm.compilePlaygroundWasmModule,
    'function',
    'W10: playground_wasm.js must export compilePlaygroundWasmModule',
  );
  assert.equal(
    typeof playgroundWasm.instantiatePlaygroundCompiler,
    'function',
    'W10: playground_wasm.js must export instantiatePlaygroundCompiler',
  );
  assert.equal(
    typeof playgroundWorker.createWorkerMessageHandler,
    'function',
    'W10: playground_worker.js must export createWorkerMessageHandler',
  );

  // Verify compilePlaygroundWasmModule compiles the real playground WASM into a
  // WebAssembly.Module and that a worker init handshake instantiates it once.
  const realMod = await playgroundWasm.compilePlaygroundWasmModule();
  assert.ok(realMod instanceof WebAssembly.Module, 'W10: expected compiled WebAssembly.Module');

  // Verify browser compileStreaming path + fetch fallback when compileStreaming fails.
  {
    const wasmBytes = await fs.readFile(path.join(siteRoot, 'wasm/zed_playground.wasm'));
    const prevFetch = globalThis.fetch;
    const prevCompileStreaming = WebAssembly.compileStreaming;
    let streamingCalls = 0;
    let fetchCalls = 0;
    try {
      globalThis.fetch = async () => {
        fetchCalls += 1;
        return {
          ok: true,
          status: 200,
          headers: { get: (k) => (k.toLowerCase() === 'content-type' ? 'application/wasm' : null) },
          arrayBuffer: async () => wasmBytes.buffer.slice(wasmBytes.byteOffset, wasmBytes.byteOffset + wasmBytes.byteLength),
        };
      };
      WebAssembly.compileStreaming = async () => {
        streamingCalls += 1;
        return realMod;
      };
      const mod1 = await playgroundWasm.compilePlaygroundWasmModule(new URL('https://example.test/zed_playground.wasm'));
      assert.equal(mod1, realMod);
      assert.equal(streamingCalls, 1, 'W10: must prefer WebAssembly.compileStreaming when available');
      assert.equal(fetchCalls, 1);

      // Fallback when compileStreaming rejects (e.g. non-WASM MIME)
      WebAssembly.compileStreaming = async () => {
        throw new TypeError('Incorrect response MIME type');
      };
      const mod2 = await playgroundWasm.compilePlaygroundWasmModule(new URL('https://example.test/fallback.wasm'));
      assert.ok(mod2 instanceof WebAssembly.Module, 'W10: must fall back to ArrayBuffer compile');
      // Malformed / duplicate content-type header must skip compileStreaming directly
      // and use ArrayBuffer compile with only ONE fetch (no wasted streaming re-fetch).
      streamingCalls = 0;
      fetchCalls = 0;
      globalThis.fetch = async () => {
        fetchCalls += 1;
        return {
          ok: true,
          status: 200,
          headers: {
            get: (k) =>
              k.toLowerCase() === 'content-type' ? 'application/wasm, application/wasm' : null,
          },
          arrayBuffer: async () =>
            wasmBytes.buffer.slice(wasmBytes.byteOffset, wasmBytes.byteOffset + wasmBytes.byteLength),
        };
      };
      WebAssembly.compileStreaming = async () => {
        streamingCalls += 1;
        return realMod;
      };
      const mod3 = await playgroundWasm.compilePlaygroundWasmModule(
        new URL('https://example.test/dup-mime.wasm'),
      );
      assert.ok(mod3 instanceof WebAssembly.Module, 'W10: duplicate MIME must compile via ArrayBuffer');
      assert.equal(streamingCalls, 0, 'W10: malformed MIME essence must not invoke compileStreaming');
      assert.equal(fetchCalls, 1, 'W10: malformed MIME essence must not double-fetch WASM');
    } finally {
      globalThis.fetch = prevFetch;
      WebAssembly.compileStreaming = prevCompileStreaming;
    }
  }

  // Simulated 3-second WASM loader (exceeds PLAYGROUND_TIMEOUT_MS = 2000ms!).
  // Must SUCCEED without E_TIMEOUT, report "Loading compiler…" then ready,
  // time out genuine infinite recursion in <= 2s, and respawn with ZERO re-download.
  const statuses = [];
  let loadCount = 0;
  let spawnedWorkers = 0;
  let terminatedWorkers = 0;
  let receivedModules = 0;

  const slowRunner = createWorkerPlaygroundRunner({
    timeoutMs: PLAYGROUND_TIMEOUT_MS,
    onStatusChange(status) {
      statuses.push(status);
    },
    async moduleLoader() {
      loadCount += 1;
      await new Promise((r) => setTimeout(r, 3000));
      return realMod;
    },
    workerFactory() {
      spawnedWorkers += 1;
      const listeners = new Map();
      let closed = false;
      const handleMsg = playgroundWorker.createWorkerMessageHandler();
      return {
        addEventListener(type, fn) {
          if (!listeners.has(type)) listeners.set(type, []);
          listeners.get(type).push(fn);
        },
        postMessage(msg) {
          if (closed) return;
          if (msg?.type === 'init') {
            assert.ok(
              msg.module instanceof WebAssembly.Module,
              'W10: main thread must pass compiled WebAssembly.Module via postMessage',
            );
            receivedModules += 1;
          }
          if (msg?.op === 'evaluate' && String(msg.source || '').includes('f(n + 1)')) {
            // Simulate genuine non-terminating recursion in the worker (never replies)
            return;
          }
          setTimeout(() => {
            if (closed) return;
            void handleMsg(msg, (reply) => {
              if (closed) return;
              for (const fn of listeners.get('message') || []) {
                fn({ data: reply });
              }
            });
          }, 5);
        },
        terminate() {
          closed = true;
          terminatedWorkers += 1;
        },
      };
    },
  });

  const t0 = Date.now();
  const slowOk = await slowRunner.evaluate('.x = 20 + 22;\n');
  const slowElapsed = Date.now() - t0;
  assert.equal(slowOk.ok, true, `W10: 3s WASM load must succeed without E_TIMEOUT, got: ${JSON.stringify(slowOk)}`);
  assert.equal(slowOk.fields?.x?.surface, '42');
  assert.ok(slowElapsed >= 2900, `W10: expected >= 2.9s simulated load duration, got ${slowElapsed}ms`);
  assert.equal(loadCount, 1, 'W10: WASM module must be compiled once');
  assert.equal(spawnedWorkers, 1);
  assert.equal(receivedModules, 1);
  assert.ok(
    statuses.some((s) => s.state === 'loading' && /Loading compiler/i.test(s.message || '')),
    `W10: must report "Loading compiler…" while loading, got: ${JSON.stringify(statuses)}`,
  );
  assert.ok(
    statuses.some((s) => s.state === 'ready'),
    `W10: must report ready after worker initializes, got: ${JSON.stringify(statuses)}`,
  );

  // Genuine infinite recursion MUST still time out in <= 2s (allow small scheduling jitter)
  const tHang0 = Date.now();
  const hangRes = await slowRunner.evaluate('f(n: int) -> int = f(n + 1); .x = f(0);');
  const hangElapsed = Date.now() - tHang0;
  assert.equal(hangRes.ok, false);
  assert.equal(hangRes.timedOut, true);
  assert.equal(hangRes.diagnostics?.[0]?.code, 'E_TIMEOUT');
  assert.equal(hangRes.error, PLAYGROUND_TIMEOUT_MESSAGE);
  assert.ok(
    hangElapsed >= 1900 && hangElapsed <= 2600,
    `W10: infinite recursion must time out around 2s, got ${hangElapsed}ms`,
  );
  assert.equal(terminatedWorkers, 1, 'W10: timed-out worker must be terminated');

  // Restart after timeout MUST reuse the cached WebAssembly.Module (ZERO re-download!)
  const tRecover0 = Date.now();
  const recoverRes = await slowRunner.evaluate('.x = 6 * 7;\n');
  const recoverElapsed = Date.now() - tRecover0;
  assert.equal(recoverRes.ok, true, `W10: recovery eval failed: ${JSON.stringify(recoverRes)}`);
  assert.equal(recoverRes.fields?.x?.surface, '42');
  assert.equal(loadCount, 1, 'W10: restarting timed-out worker must NOT re-download WASM');
  assert.equal(spawnedWorkers, 2, 'W10: must spawn a fresh worker after timeout');
  assert.equal(receivedModules, 2, 'W10: respawned worker must receive cached WebAssembly.Module');
  assert.ok(
    recoverElapsed < 1500,
    `W10: restart with cached WebAssembly.Module must be fast (no 3s re-download), got ${recoverElapsed}ms`,
  );
  slowRunner.terminate();

  // Failed WASM download must report a clean load error (NOT E_TIMEOUT) and allow retry.
  let failAttempts = 0;
  const errStatuses = [];
  const failingRunner = createWorkerPlaygroundRunner({
    timeoutMs: 100,
    onStatusChange(status) {
      errStatuses.push(status);
    },
    async moduleLoader() {
      failAttempts += 1;
      if (failAttempts === 1) {
        await new Promise((r) => setTimeout(r, 150));
        throw new Error('Unable to load Zed compiler WebAssembly (HTTP 503)');
      }
      return realMod;
    },
    workerFactory() {
      const listeners = new Map();
      const handleMsg = playgroundWorker.createWorkerMessageHandler();
      return {
        addEventListener(type, fn) {
          if (!listeners.has(type)) listeners.set(type, []);
          listeners.get(type).push(fn);
        },
        postMessage(msg) {
          setTimeout(() => {
            void handleMsg(msg, (reply) => {
              for (const fn of listeners.get('message') || []) fn({ data: reply });
            });
          }, 5);
        },
        terminate() {},
      };
    },
  });

  const loadErrRes = await failingRunner.evaluate('.x = 1;\n');
  assert.equal(loadErrRes.ok, false);
  assert.equal(loadErrRes.loadFailed, true);
  assert.equal(loadErrRes.retryable, true, 'W10: HTTP 503 load failure must be retryable');
  assert.notEqual(loadErrRes.timedOut, true, 'W10: download failure must not be misreported as E_TIMEOUT');
  assert.equal(loadErrRes.diagnostics?.[0]?.code, 'E_WASM_LOAD');
  assert.match(loadErrRes.error, /HTTP 503/);
  assert.ok(errStatuses.some((s) => s.state === 'error' && /HTTP 503/.test(s.message || '')));

  // Retry succeeds once download recovers
  const retryRes = await failingRunner.evaluate('.x = 99;\n');
  assert.equal(retryRes.ok, true);
  assert.equal(retryRes.fields?.x?.surface, '99');
  failingRunner.terminate();

  // W10 residual: stalled zed_playground.wasm download must hit AbortController
  // download timeout (default 30s), abort the in-flight fetch, report a clear
  // retryable E_WASM_LOAD error, and succeed on retry once the network recovers.
  assert.equal(PLAYGROUND_DOWNLOAD_TIMEOUT_MS, 30_000, 'W10: default download timeout must be 30s');
  assert.equal(playgroundWasm.WASM_DOWNLOAD_TIMEOUT_MS, 30_000);
  {
    const prevFetch = globalThis.fetch;
    const prevCompileStreaming = WebAssembly.compileStreaming;
    let fetchSignal = null;
    let fetchAttempt = 0;
    try {
      globalThis.fetch = (_url, init) => {
        fetchAttempt += 1;
        fetchSignal = init?.signal ?? null;
        if (fetchAttempt === 1) {
          return new Promise((_resolve, reject) => {
            init?.signal?.addEventListener('abort', () => {
              const e = new Error('The operation was aborted.');
              e.name = 'AbortError';
              reject(e);
            });
          });
        }
        return Promise.resolve({
          ok: true,
          status: 200,
          headers: { get: (k) => (k.toLowerCase() === 'content-type' ? 'application/wasm' : null) },
          arrayBuffer: async () => {
            const bytes = await fs.readFile(path.join(siteRoot, 'wasm/zed_playground.wasm'));
            return bytes.buffer.slice(bytes.byteOffset, bytes.byteOffset + bytes.byteLength);
          },
        });
      };
      WebAssembly.compileStreaming = async () => realMod;

      await assert.rejects(
        () =>
          playgroundWasm.compilePlaygroundWasmModule(
            new URL('https://example.test/stalled.wasm'),
            { timeoutMs: 60 },
          ),
        (err) => {
          assert.equal(err?.downloadTimedOut, true, 'W10: stalled fetch must mark downloadTimedOut');
          assert.equal(err?.retryable, true, 'W10: stalled fetch timeout must be retryable');
          assert.match(err?.message || '', /timed out.*retry/i);
          return true;
        },
      );
      assert.ok(fetchSignal instanceof AbortSignal, 'W10: fetch must receive an AbortSignal');
      assert.equal(fetchSignal.aborted, true, 'W10: stalled fetch AbortSignal must be aborted on timeout');

      // Retry after stall recovers cleanly.
      const recoveredMod = await playgroundWasm.compilePlaygroundWasmModule(
        new URL('https://example.test/stalled.wasm'),
        { timeoutMs: 5000 },
      );
      assert.equal(recoveredMod, realMod);
    } finally {
      globalThis.fetch = prevFetch;
      WebAssembly.compileStreaming = prevCompileStreaming;
    }

    // Runner-level AbortController download timeout in app.js + retry recovery.
    let stallAttempts = 0;
    let runnerSignal = null;
    const stallStatuses = [];
    const stalledRunner = createWorkerPlaygroundRunner({
      timeoutMs: 2000,
      downloadTimeoutMs: 70,
      onStatusChange(status) {
        stallStatuses.push(status);
      },
      async moduleLoader({ signal } = {}) {
        stallAttempts += 1;
        runnerSignal = signal ?? null;
        if (stallAttempts === 1) {
          return new Promise(() => {});
        }
        return realMod;
      },
      workerFactory() {
        const listeners = new Map();
        const handleMsg = playgroundWorker.createWorkerMessageHandler();
        return {
          addEventListener(type, fn) {
            if (!listeners.has(type)) listeners.set(type, []);
            listeners.get(type).push(fn);
          },
          postMessage(msg) {
            setTimeout(() => {
              void handleMsg(msg, (reply) => {
                for (const fn of listeners.get('message') || []) fn({ data: reply });
              });
            }, 5);
          },
          terminate() {},
        };
      },
    });

    const stallRes = await stalledRunner.evaluate('.x = 7;\n');
    assert.equal(stallRes.ok, false);
    assert.equal(stallRes.loadFailed, true);
    assert.equal(stallRes.downloadTimedOut, true);
    assert.equal(stallRes.retryable, true);
    assert.notEqual(stallRes.timedOut, true, 'W10: download stall must not be reported as eval E_TIMEOUT');
    assert.equal(stallRes.diagnostics?.[0]?.code, 'E_WASM_LOAD');
    assert.match(stallRes.error, /timed out.*retry/i);
    assert.ok(runnerSignal instanceof AbortSignal, 'W10: app.js must pass AbortSignal to moduleLoader');
    assert.equal(runnerSignal.aborted, true, 'W10: app.js must abort AbortController on download stall');
    assert.ok(stallStatuses.some((s) => s.state === 'error' && /timed out/i.test(s.message || '')));

    // Output panel must render a recoverable error with a working Retry button for stalled downloads.
    let retryClicks = 0;
    const retryBtnListeners = new Map();
    const retryBtn = {
      addEventListener(ev, fn) {
        if (!retryBtnListeners.has(ev)) retryBtnListeners.set(ev, []);
        retryBtnListeners.get(ev).push(fn);
      },
      click() {
        for (const fn of retryBtnListeners.get('click') || []) fn();
      },
    };
    const stallHost = {
      innerHTML: '',
      querySelector(sel) {
        return sel === '[data-retry-playground]' ? retryBtn : null;
      },
    };
    renderOutputPanel(stallHost, stallRes, [], {
      onRetry() {
        retryClicks += 1;
      },
    });
    assert.ok(
      stallHost.innerHTML.includes('data-retry-playground') && stallHost.innerHTML.includes('Retry'),
      `W10: stalled download error must render Retry button, got: ${stallHost.innerHTML}`,
    );
    retryBtn.click();
    assert.equal(retryClicks, 1, 'W10: clicking Retry button must trigger onRetry callback');

    // Stalled WebAssembly.compileStreaming (after fetch resolves) must also hit download/compile timeout.
    {
      const prevFetch = globalThis.fetch;
      const prevCompileStreaming = WebAssembly.compileStreaming;
      try {
        globalThis.fetch = async () => ({
          ok: true,
          status: 200,
          headers: { get: (k) => (k.toLowerCase() === 'content-type' ? 'application/wasm' : null) },
          arrayBuffer: async () => new ArrayBuffer(0),
        });
        WebAssembly.compileStreaming = () => new Promise(() => {});
        await assert.rejects(
          () =>
            playgroundWasm.compilePlaygroundWasmModule(
              new URL('https://example.test/stalled-compile.wasm'),
              { timeoutMs: 60 },
            ),
          (err) => {
            assert.equal(err?.downloadTimedOut, true, 'W10: stalled compileStreaming must mark downloadTimedOut');
            assert.equal(err?.retryable, true, 'W10: stalled compileStreaming timeout must be retryable');
            assert.match(err?.message || '', /timed out.*retry/i);
            return true;
          },
        );
      } finally {
        globalThis.fetch = prevFetch;
        WebAssembly.compileStreaming = prevCompileStreaming;
      }
    }

    const stallRetry = await stalledRunner.evaluate('.x = 77;\n');
    assert.equal(stallRetry.ok, true, `W10: retry after download stall failed: ${JSON.stringify(stallRetry)}`);
    assert.equal(stallRetry.fields?.x?.surface, '77');
    assert.equal(stallAttempts, 2);
    stalledRunner.terminate();
  }
  console.log('PASS: W10 shared WASM compile, 3s slow loader, <=2s recursion timeout, download stall AbortController timeout, zero re-download restart, & load error');
}

// ============================================================================
// W11: Strict CSP in firebase.json, ZERO inline <script> in index.html and
//      benchmarks.html, external benchmarks.js, and EVERY external <script src>
//      and <img src> origin in docs/site/*.html & benchmarks.js permitted!
// ============================================================================
{
  const firebaseCfg = JSON.parse(await fs.readFile(path.join(repoRoot, 'firebase.json'), 'utf8'));
  const wildcardBlock = (firebaseCfg.hosting?.headers || []).find((h) => h.source === '**');
  assert.ok(wildcardBlock, 'W11: firebase.json must define a "**" headers rule');
  const cspHeader = (wildcardBlock.headers || []).find((h) => h.key === 'Content-Security-Policy');
  assert.ok(cspHeader && typeof cspHeader.value === 'string', 'W11: firebase.json must define Content-Security-Policy');

  function parseCsp(policy) {
    const map = new Map();
    for (const part of policy.split(';')) {
      const trimmed = part.trim();
      if (!trimmed) continue;
      const tokens = trimmed.split(/\s+/);
      const name = tokens[0].toLowerCase();
      map.set(name, tokens.slice(1));
    }
    return map;
  }

  const csp = parseCsp(cspHeader.value);
  const scriptSrc = csp.get('script-src') || csp.get('default-src') || [];
  const imgSrc = csp.get('img-src') || csp.get('default-src') || [];

  assert.ok(scriptSrc.includes("'self'"), "W11: script-src must include 'self'");
  assert.ok(scriptSrc.includes("'wasm-unsafe-eval'"), "W11: script-src must include 'wasm-unsafe-eval'");
  assert.ok(!scriptSrc.includes("'unsafe-inline'"), "W11: script-src must NOT permit 'unsafe-inline'");
  assert.ok(!scriptSrc.includes("'unsafe-eval'"), "W11: script-src must NOT permit 'unsafe-eval'");

  function isSourceAllowed(urlStr, allowedTokens, label) {
    const trimmed = String(urlStr || '').trim();
    assert.ok(trimmed.length > 0, `W11: empty src attribute in ${label}`);
    if (trimmed.startsWith('data:')) {
      assert.ok(allowedTokens.includes('data:'), `W11: data: URL not permitted by CSP for ${label}`);
      return;
    }
    if (/^https?:\/\//i.test(trimmed)) {
      const origin = new URL(trimmed).origin;
      const permitted = allowedTokens.some((tok) => {
        if (tok === '*') return true;
        if (tok === 'https:' && trimmed.startsWith('https://')) return true;
        return tok === origin;
      });
      assert.ok(
        permitted,
        `W11: external origin ${origin} (${trimmed}) in ${label} is BLOCKED by CSP tokens [${allowedTokens.join(' ')}]`,
      );
      return;
    }
    // Relative / same-origin path requires 'self'
    assert.ok(allowedTokens.includes("'self'"), `W11: same-origin asset ${trimmed} in ${label} requires 'self'`);
  }

  async function collectHtmlFiles(dir, relPrefix = '') {
    const out = [];
    for (const ent of await fs.readdir(dir, { withFileTypes: true })) {
      const rel = relPrefix ? `${relPrefix}/${ent.name}` : ent.name;
      if (ent.isDirectory()) {
        if (ent.name === 'tests' || ent.name === 'node_modules') continue;
        out.push(...(await collectHtmlFiles(path.join(dir, ent.name), rel)));
      } else if (ent.isFile() && ent.name.endsWith('.html')) {
        out.push(rel);
      }
    }
    return out.sort();
  }

  const allHtmlFiles = await collectHtmlFiles(siteRoot);
  assert.ok(allHtmlFiles.includes('index.html'), 'W11: missing docs/site/index.html');
  assert.ok(allHtmlFiles.includes('benchmarks.html'), 'W11: missing docs/site/benchmarks.html');
  assert.ok(allHtmlFiles.includes('api/index.html'), 'W11: missing docs/site/api/index.html');

  for (const htmlFile of allHtmlFiles) {
    const htmlAbs = path.join(siteRoot, htmlFile);
    const htmlDir = path.dirname(htmlAbs);
    const html = await fs.readFile(htmlAbs, 'utf8');

    // (a) ZERO inline <script> tags across ALL served HTML pages (including docs/site/api/*.html!)
    const scriptTagRe = /<script\b([^>]*)>([\s\S]*?)<\/script>/gi;
    for (const m of html.matchAll(scriptTagRe)) {
      const attrs = m[1] || '';
      const body = (m[2] || '').trim();
      const srcMatch = /\bsrc\s*=\s*(?:"([^"]*)"|'([^']*)')/i.exec(attrs);
      assert.ok(
        srcMatch && (srcMatch[1] || srcMatch[2]),
        `W11: inline <script> tag found in docs/site/${htmlFile} (blocked by strict CSP)`,
      );
      assert.equal(
        body,
        '',
        `W11: <script src=...> tag in docs/site/${htmlFile} must have empty inline body`,
      );
      const srcVal = srcMatch[1] || srcMatch[2];
      isSourceAllowed(srcVal, scriptSrc, `${htmlFile} <script src="${srcVal}">`);
      if (!/^https?:\/\//i.test(srcVal)) {
        await fs.access(path.resolve(htmlDir, srcVal));
      }
    }

    // Also forbid inline DOM event handler attributes (onclick=..., onload=..., etc.)
    assert.ok(
      !/<[a-z][^>]*\son[a-z]+\s*=/i.test(html),
      `W11: inline event handler attribute found in docs/site/${htmlFile}`,
    );

    // (b) Every <img src="..."> origin must be permitted by img-src
    const imgTagRe = /<img\b([^>]*)>/gi;
    for (const m of html.matchAll(imgTagRe)) {
      const attrs = m[1] || '';
      const srcMatch = /\bsrc\s*=\s*(?:"([^"]*)"|'([^']*)')/i.exec(attrs);
      if (!srcMatch) continue;
      const srcVal = srcMatch[1] ?? srcMatch[2] ?? '';
      isSourceAllowed(srcVal, imgSrc, `${htmlFile} <img src="${srcVal}">`);
      if (!/^https?:\/\//i.test(srcVal) && !srcVal.startsWith('data:')) {
        await fs.access(path.resolve(htmlDir, srcVal));
      }
    }
  }

  // Live local HTTP check serving docs/site with exact firebase.json headers.
  {
    const headerRules = firebaseCfg.hosting?.headers || [];
    const srv = http.createServer(async (req, res) => {
      const reqPath = (req.url || '/').split('?')[0];
      const rel = reqPath === '/' ? 'index.html' : reqPath.replace(/^\/+/, '');
      const full = path.resolve(siteRoot, rel);
      if (!full.startsWith(siteRoot)) {
        res.writeHead(403);
        res.end();
        return;
      }
      try {
        const buf = await fs.readFile(full);
        const hdrs = {};
        if (full.endsWith('.html')) hdrs['Content-Type'] = 'text/html; charset=utf-8';
        else if (full.endsWith('.js')) hdrs['Content-Type'] = 'application/javascript; charset=utf-8';
        else if (full.endsWith('.css')) hdrs['Content-Type'] = 'text/css; charset=utf-8';
        for (const rule of headerRules) {
          if (rule.source === '**' || (rule.source === '**/*.wasm' && full.endsWith('.wasm'))) {
            for (const h of rule.headers || []) hdrs[h.key] = h.value;
          }
        }
        res.writeHead(200, hdrs);
        res.end(buf);
      } catch {
        res.writeHead(404);
        res.end();
      }
    });
    await new Promise((r) => srv.listen(0, '127.0.0.1', r));
    const { port } = srv.address();
    try {
      for (const route of ['/index.html', '/benchmarks.html', '/api/index.html', '/api/api.js']) {
        const resp = await fetch(`http://127.0.0.1:${port}${route}`);
        assert.equal(resp.status, 200, `W11: expected HTTP 200 for ${route}`);
        assert.equal(resp.headers.get('content-security-policy'), cspHeader.value);
        assert.equal(resp.headers.get('x-content-type-options'), 'nosniff');
      }
      const wasmResp = await fetch(`http://127.0.0.1:${port}/wasm/zed_playground.wasm`, { method: 'GET' });
      assert.equal(wasmResp.status, 200);
      assert.equal(wasmResp.headers.get('content-type'), 'application/wasm');
      await wasmResp.body?.cancel();
    } finally {
      await new Promise((r) => srv.close(r));
    }
  }

  // Verify benchmarks.html loads external benchmarks.js with defer and zero inline script
  const benchHtml = await fs.readFile(path.join(siteRoot, 'benchmarks.html'), 'utf8');
  assert.ok(
    /<script\s+src="benchmarks\.js"\s+defer><\/script>/i.test(benchHtml),
    'W11: benchmarks.html must load external benchmarks.js via <script src="benchmarks.js" defer></script>',
  );

  // Verify benchmarks.js exists and every image URL origin it uses is allowed by img-src
  const benchJsPath = path.join(siteRoot, 'benchmarks.js');
  const benchJs = await fs.readFile(benchJsPath, 'utf8');
  const imgUrlMatches = [...benchJs.matchAll(/['"](https?:\/\/[^'"]+(?:charts\/|\.svg|\.png|\.webp|\.jpg))['"]/gi)];
  assert.ok(imgUrlMatches.length > 0, 'W11: benchmarks.js must define chart image base URL');
  for (const m of imgUrlMatches) {
    isSourceAllowed(m[1], imgSrc, `benchmarks.js image URL ${m[1]}`);
  }

  // Smoke-execute benchmarks.js in a lightweight sandbox DOM to verify cards render & theme toggles.
  const makeEl = (tag = 'div') => {
    const listeners = new Map();
    const attrs = new Map();
    const classes = new Set();
    const el = {
      tagName: tag.toUpperCase(),
      hidden: false,
      complete: false,
      naturalWidth: 0,
      src: '',
      alt: '',
      textContent: '',
      innerHTML: '',
      dataset: {},
      children: [],
      className: '',
      classList: {
        add: (c) => classes.add(c),
        remove: (c) => classes.delete(c),
        contains: (c) => classes.has(c),
      },
      setAttribute: (k, v) => attrs.set(k, String(v)),
      getAttribute: (k) => attrs.get(k) ?? null,
      addEventListener: (ev, fn) => {
        if (!listeners.has(ev)) listeners.set(ev, []);
        listeners.get(ev).push(fn);
      },
      dispatch: (ev, payload = {}) => {
        for (const fn of listeners.get(ev) || []) fn(payload);
      },
      appendChild: (c) => { el.children.push(c); return c; },
      querySelector: (sel) => (sel === 'img' ? makeEl('img') : null),
      showModal: () => { el.open = true; },
      close: () => { el.open = false; },
    };
    return el;
  };
  const docRoot = makeEl('html');
  docRoot.setAttribute('data-theme', 'dark');
  const themeBtn = makeEl('button');
  const benchGrid = makeEl('div');
  const scalingSection = makeEl('section');
  const scalingImg = makeEl('img');
  const lightbox = makeEl('dialog');
  const lightboxImg = makeEl('img');
  const lightboxTitle = makeEl('strong');
  const lightboxClose = makeEl('button');
  const byId = new Map([
    ['theme-toggle', themeBtn],
    ['bench-grid', benchGrid],
    ['scaling-section', scalingSection],
    ['scaling-chart-img', scalingImg],
    ['chart-lightbox', lightbox],
    ['lightbox-img', lightboxImg],
    ['lightbox-title', lightboxTitle],
    ['lightbox-close', lightboxClose],
  ]);
  const mockDoc = {
    documentElement: docRoot,
    getElementById: (id) => byId.get(id) || null,
    createElement: (tag) => makeEl(tag),
    querySelectorAll: () => [],
  };
  vm.runInNewContext(benchJs, { document: mockDoc });
  assert.ok(benchGrid.children.length >= 8, `W11: expected benchmarks.js to render benchmark cards, got ${benchGrid.children.length}`);
  for (const card of benchGrid.children) {
    for (const m of card.innerHTML.matchAll(/<img\b[^>]*\bsrc="([^"]+)"/gi)) {
      isSourceAllowed(m[1], imgSrc, `rendered benchmark card <img src="${m[1]}">`);
    }
  }
  themeBtn.dispatch('click');
  assert.equal(docRoot.getAttribute('data-theme'), 'light', 'W11: benchmarks.js theme toggle must work');
  console.log('PASS: W11 strict CSP, zero inline scripts, benchmarks.js externalized, & all image/script origins permitted');
}

// ============================================================================
// W6 residual: isFailureUnionAtom must NOT classify optional `#none` as a
// failure badge, while genuine failure atoms (`#outOfBounds`, `#divByZero`,
// `#rejected`, `#invalidArg`, etc.) remain failure badges (`tone-warn`).
// ============================================================================
{
  assert.equal(isFailureUnionAtom('#none', 'int | #none'), false);
  assert.equal(isFailureUnionAtom('#none', 'Utf8String | #none'), false);
  assert.equal(isFailureUnionAtom('#none', 'int | #none | #outOfBounds'), false);
  assert.equal(isFailureUnionAtom(' #none ', '(int | #none)'), false);
  assert.equal(isFailureUnionAtom('#none', '(#none) | int'), false);
  assert.equal(isFailureUnionAtom('#empty', 'int | #empty'), true);
  assert.equal(isFailureUnionAtom('#empty', 'int | #empty | #outOfBounds'), true);
  assert.equal(isFailureAtom('#empty'), true);
  assert.equal(isFailureUnionAtom('#ok', 'int | #ok'), false);
  assert.equal(isFailureUnionAtom('#ok', 'int | #ok | #rejected'), false);

  assert.equal(isFailureUnionAtom('#outOfBounds', 'int | #outOfBounds'), true);
  assert.equal(isFailureUnionAtom('#divByZero', 'int | #divByZero'), true);
  assert.equal(isFailureUnionAtom('#rejected', 'int | #rejected'), true);
  assert.equal(isFailureUnionAtom('#rejected', 'int | #none | #rejected'), true);
  assert.equal(isFailureUnionAtom('#emptySlot', 'int | #emptySlot | #noSuchSlot'), true);
  assert.equal(isFailureUnionAtom('#invalidArg', 'int | #invalidArg'), true);
  assert.equal(isFailureUnionAtom('#invalidArg', '(#invalidArg) | int'), true);

  const badgeHost = { innerHTML: '' };
  const badgeSpec = { name: 'status', display: 'badge', label: 'Status', unit: '' };
  renderOutputPanel(
    badgeHost,
    {
      ok: true,
      fields: { status: { surface: '#none', kind: 'atom' } },
      symbols: [{ name: 'status', kind: 'binding', type: 'int | #none | #rejected', value: '#none' }],
      stdout: '',
    },
    [badgeSpec],
  );
  assert.ok(
    badgeHost.innerHTML.includes('tone-info') && !badgeHost.innerHTML.includes('tone-warn'),
    `W6: #none in int | #none | #rejected must render tone-info, got: ${badgeHost.innerHTML}`,
  );
  renderOutputPanel(
    badgeHost,
    {
      ok: true,
      fields: { status: { surface: '#rejected', kind: 'atom' } },
      symbols: [{ name: 'status', kind: 'binding', type: 'int | #none | #rejected', value: '#rejected' }],
      stdout: '',
    },
    [badgeSpec],
  );
  assert.ok(
    badgeHost.innerHTML.includes('tone-warn'),
    `W6: #rejected in int | #none | #rejected must render tone-warn, got: ${badgeHost.innerHTML}`,
  );
  renderOutputPanel(
    badgeHost,
    {
      ok: true,
      fields: { status: { surface: '#empty', kind: 'atom' } },
      symbols: [{ name: 'status', kind: 'binding', type: 'int | #empty | #outOfBounds', value: '#empty' }],
      stdout: '',
    },
    [badgeSpec],
  );
  assert.ok(
    badgeHost.innerHTML.includes('tone-warn') && !badgeHost.innerHTML.includes('tone-info'),
    `W6: #empty in int | #empty | #outOfBounds must render tone-warn, got: ${badgeHost.innerHTML}`,
  );
  renderOutputPanel(
    badgeHost,
    {
      ok: true,
      fields: { status: { surface: '#ok', kind: 'atom' } },
      symbols: [{ name: 'status', kind: 'binding', type: 'int | #ok | #rejected', value: '#ok' }],
      stdout: '',
    },
    [badgeSpec],
  );
  assert.ok(
    badgeHost.innerHTML.includes('tone-ok') && !badgeHost.innerHTML.includes('tone-warn'),
    `W6: #ok in int | #ok | #rejected must render tone-ok, got: ${badgeHost.innerHTML}`,
  );
  console.log('PASS: W6 isFailureUnionAtom keeps #none neutral (tone-info), #ok positive (tone-ok), and marks #empty & genuine failure atoms (tone-warn)');
}

// ============================================================================
// B4: firebase.json routes /arch/** and /omarchy/** cleanly to ZedPL/zedpl.github.io
//     (avoiding split-brain 404s when zedpl.github.io CNAME redirects to zedpl.org,
//      and pinning zedpl.db / zedpl.files directly to .tar.gz archives).
// ============================================================================
{
  const firebaseCfg = JSON.parse(await fs.readFile(path.join(repoRoot, 'firebase.json'), 'utf8'));
  const redirects = firebaseCfg.hosting?.redirects || [];
  const bySource = new Map(redirects.map((r) => [r.source, r]));
  const expectedRedirects = [
    [
      '/arch/:arch/zedpl.db',
      'https://raw.githubusercontent.com/ZedPL/zedpl.github.io/main/arch/:arch/zedpl.db.tar.gz',
    ],
    [
      '/arch/:arch/zedpl.files',
      'https://raw.githubusercontent.com/ZedPL/zedpl.github.io/main/arch/:arch/zedpl.files.tar.gz',
    ],
    [
      '/arch/:path*',
      'https://raw.githubusercontent.com/ZedPL/zedpl.github.io/main/arch/:path*',
    ],
    [
      '/omarchy/:path*',
      'https://raw.githubusercontent.com/ZedPL/zedpl.github.io/main/omarchy/:path*',
    ],
  ];
  for (const [src, dst] of expectedRedirects) {
    const rule = bySource.get(src);
    assert.ok(rule, `B4: firebase.json missing redirect rule for ${src}`);
    assert.equal(rule.destination, dst, `B4: unexpected destination for ${src}`);
    assert.equal(rule.type, 302, `B4: redirect ${src} must use HTTP 302`);
  }
  const idxDb = redirects.findIndex((r) => r.source === '/arch/:arch/zedpl.db');
  const idxFiles = redirects.findIndex((r) => r.source === '/arch/:arch/zedpl.files');
  const idxArchWild = redirects.findIndex((r) => r.source === '/arch/:path*');
  assert.ok(
    idxDb < idxArchWild && idxFiles < idxArchWild,
    'B4: specific /arch/:arch/zedpl.{db,files} redirects must precede /arch/:path* catch-all',
  );
  console.log('PASS: B4 firebase.json routes /arch/** and /omarchy/** to ZedPL/zedpl.github.io');
}

console.log('W10_W11_REGRESSIONS_OK');
