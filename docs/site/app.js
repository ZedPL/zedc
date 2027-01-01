import {
  MAP_PRESETS,
  escapeHtml,
  parseKeypathInput,
  renderNestedMapTable,
  renderPivotMapTable,
} from './visualizers/map_table.js';
import {
  renderDbspWaveSvg,
  renderDdgSvg,
  renderFrameRingSvg,
  renderWavefrontSvg,
} from './visualizers/dag_viz.js';
import {
  renderPersistentTreeSvg,
  renderTensorLayoutSvg,
  renderTypeLatticeSvg,
  renderUnitsSvg,
} from './visualizers/data_viz.js';
import { highlightZed } from './highlight.js';
import { initLandingShowcase } from './landing.js';
import { mountCodeEditor } from './runtime/code_editor.js';
import { renderControlsBar, renderOutputPanel } from './runtime/controls_ui.js';
import { parseDirectives, writeBindingValue } from './runtime/directives.js';
import {
  WASM_DOWNLOAD_TIMEOUT_MS,
  compilePlaygroundWasmModule,
  createPlaygroundRunner,
} from './runtime/playground_wasm.js';

/** Escapes prose and renders `inline code` spans as <code> for friendlier lesson text. */
function richText(value) {
  return escapeHtml(value).replace(/`([^`]+)`/g, '<code>$1</code>');
}

const state = {
  toc: null,
  flatTopics: [],
  activeIndex: 0,
  expandedTiers: new Set(),
  showValues: false,
  cleanupTopic: null,
  topicLoadSeq: 0,
};

export const PLAYGROUND_TIMEOUT_MS = 2000;
export const PLAYGROUND_TIMEOUT_MESSAGE =
  'Evaluation timed out (> 2s) — check for non-terminating recursion';
export const PLAYGROUND_DOWNLOAD_TIMEOUT_MS = WASM_DOWNLOAD_TIMEOUT_MS;
export const PLAYGROUND_DOWNLOAD_TIMEOUT_MESSAGE =
  'Compiler download timed out (> 30s) — check your connection and click Run to retry';
export const PLAYGROUND_LOADING_STATUS = 'Loading compiler…';
export const PLAYGROUND_READY_STATUS = 'Live Zed Compiler';
export const PLAYGROUND_ERROR_STATUS = 'Compiler failed to load';
export const CONTROL_DEBOUNCE_MS = 50;
export const EDITOR_DEBOUNCE_MS = 140;
export const THEME_STORAGE_KEY = 'zed-docs-theme';

/**
 * Coalesces rapid playground evaluation requests (e.g. slider drags) using a
 * light debounce plus single in-flight latest-wins scheduling so continuous
 * input never piles up an unbounded backlog in the Web Worker.
 */
export function createCoalescedEvaluator(evalFn, { debounceMs = CONTROL_DEBOUNCE_MS } = {}) {
  let timer = null;
  let inFlight = false;
  let hasQueued = false;
  let queuedSource = '';
  let generation = 0;
  let activeController = null;

  async function drain(source, gen) {
    inFlight = true;
    const controller = typeof AbortController !== 'undefined' ? new AbortController() : null;
    activeController = controller;
    try {
      await evalFn(source, { signal: controller?.signal });
    } finally {
      if (activeController === controller) {
        activeController = null;
      }
      inFlight = false;
    }
    if (gen === generation && hasQueued) {
      const next = queuedSource;
      hasQueued = false;
      queuedSource = '';
      drain(next, gen);
    }
  }

  function trigger(source, { abortInFlight = false } = {}) {
    const gen = generation;
    if (inFlight) {
      hasQueued = true;
      queuedSource = source;
      if (abortInFlight && activeController) {
        activeController.abort();
        activeController = null;
      }
      return;
    }
    drain(source, gen);
  }

  return {
    schedule(source, { immediate = false, delayMs = debounceMs, abortInFlight = false } = {}) {
      clearTimeout(timer);
      timer = null;
      if (immediate || delayMs <= 0) {
        trigger(source, { abortInFlight });
      } else {
        timer = setTimeout(() => {
          timer = null;
          trigger(source, { abortInFlight });
        }, delayMs);
      }
    },
    cancel() {
      generation += 1;
      clearTimeout(timer);
      timer = null;
      hasQueued = false;
      queuedSource = '';
      if (activeController) {
        activeController.abort();
        activeController = null;
      }
    },
  };
}

export function createWorkerPlaygroundRunner({
  workerFactory,
  moduleLoader = compilePlaygroundWasmModule,
  timeoutMs = PLAYGROUND_TIMEOUT_MS,
  downloadTimeoutMs = PLAYGROUND_DOWNLOAD_TIMEOUT_MS,
  fallbackRunner,
  onStatusChange,
} = {}) {
  const getFallback = () => fallbackRunner || createPlaygroundRunner();
  if (!workerFactory && typeof Worker === 'undefined') {
    return getFallback();
  }

  let worker = null;
  let workerReady = false;
  let workerInitPending = null;
  let sharedModulePromise = null;
  let activeDownloadController = null;
  let activeDownloadTimer = null;
  let status = { state: 'idle', message: PLAYGROUND_LOADING_STATUS };
  let nextId = 1;
  let active = null;
  let disposed = false;
  let workerGen = 0;
  const queue = [];

  function setStatus(nextState, message) {
    status = { state: nextState, message };
    try {
      onStatusChange?.(status);
    } catch {
      // Ignore UI observer errors.
    }
  }

  function makeLoadError(message, err) {
    return {
      ok: false,
      loadFailed: true,
      downloadTimedOut: err?.downloadTimedOut === true,
      retryable: err?.retryable !== false,
      error: message,
      diagnostics: [
        {
          severity: 'error',
          code: 'E_WASM_LOAD',
          line: 1,
          col: 1,
          message,
        },
      ],
    };
  }

  function makeDownloadTimeoutError() {
    const secs = Math.max(1, Math.round(downloadTimeoutMs / 1000));
    const message =
      downloadTimeoutMs === PLAYGROUND_DOWNLOAD_TIMEOUT_MS
        ? PLAYGROUND_DOWNLOAD_TIMEOUT_MESSAGE
        : `Compiler download timed out (> ${secs}s) — check your connection and click Run to retry`;
    const err = new Error(message);
    err.code = 'E_WASM_LOAD_TIMEOUT';
    err.downloadTimedOut = true;
    err.retryable = true;
    return err;
  }

  function disposeWorker() {
    workerGen += 1;
    workerReady = false;
    if (workerInitPending) {
      const pending = workerInitPending;
      workerInitPending = null;
      pending.reject(new Error('Playground worker terminated during initialization'));
    }
    if (worker) {
      try {
        worker.terminate();
      } catch {
        // Ignore terminate errors on already-closed workers.
      }
      worker = null;
    }
  }

  function ensureModule() {
    if (!sharedModulePromise) {
      setStatus('loading', PLAYGROUND_LOADING_STATUS);
      const controller = new AbortController();
      activeDownloadController = controller;
      let timedOut = false;
      sharedModulePromise = new Promise((resolve, reject) => {
        if (Number.isFinite(downloadTimeoutMs) && downloadTimeoutMs > 0) {
          activeDownloadTimer = setTimeout(() => {
            timedOut = true;
            controller.abort();
            reject(makeDownloadTimeoutError());
          }, downloadTimeoutMs);
        }
        Promise.resolve()
          .then(() => moduleLoader({ signal: controller.signal, timeoutMs: downloadTimeoutMs }))
          .then(resolve, (err) => {
            reject(timedOut ? makeDownloadTimeoutError() : err);
          });
      })
        .catch((err) => {
          sharedModulePromise = null;
          throw err;
        })
        .finally(() => {
          if (activeDownloadTimer !== null) {
            clearTimeout(activeDownloadTimer);
            activeDownloadTimer = null;
          }
          if (activeDownloadController === controller) {
            activeDownloadController = null;
          }
        });
    }
    return sharedModulePromise;
  }

  function ensureWorkerReady() {
    if (worker && workerReady) {
      return Promise.resolve(worker);
    }
    if (worker && workerInitPending) {
      return workerInitPending.promise;
    }
    return ensureModule().then((mod) => {
      if (disposed) {
        throw new Error('Playground runner terminated');
      }
      if (worker && workerReady) return worker;
      if (worker && workerInitPending) return workerInitPending.promise;

      const gen = ++workerGen;
      let w;
      try {
        w = workerFactory
          ? workerFactory()
          : new Worker(new URL('./playground_worker.js', import.meta.url), { type: 'module' });
      } catch (spawnErr) {
        if (!workerFactory) {
          return { __fallback: true };
        }
        throw spawnErr;
      }

      let resolveInit;
      let rejectInit;
      const readyPromise = new Promise((res, rej) => {
        resolveInit = res;
        rejectInit = rej;
      });
      workerInitPending = { promise: readyPromise, resolve: resolveInit, reject: rejectInit };

      const onMessage = (event) => {
        if (gen !== workerGen) return;
        const data = event && 'data' in event ? event.data : event;
        if (data?.type === 'ready') {
          const pending = workerInitPending;
          workerInitPending = null;
          if (data.ok) {
            workerReady = true;
            setStatus('ready', PLAYGROUND_READY_STATUS);
            pending?.resolve(w);
          } else {
            const msg = String(data.error || 'Failed to initialize Zed compiler worker');
            disposeWorker();
            pending?.reject(new Error(msg));
          }
          return;
        }
        if (!active || data?.id !== active.id) return;
        const req = active;
        active = null;
        clearTimeout(req.timer);
        if (data.ok) {
          if (data.result?.trapped) {
            // Dispose worker after a WASM trap so the next run starts with fresh linear memory.
            disposeWorker();
          }
          req.resolve(data.result);
        } else {
          req.reject(new Error(data.error || 'Playground worker evaluation failed'));
        }
        pump();
      };
      const onError = (event) => {
        if (gen !== workerGen) return;
        const message = String(event?.message || 'Playground worker crashed');
        if (workerInitPending) {
          const pending = workerInitPending;
          workerInitPending = null;
          disposeWorker();
          pending.reject(new Error(message));
          return;
        }
        disposeWorker();
        if (active) {
          const req = active;
          active = null;
          clearTimeout(req.timer);
          req.resolve({
            ok: false,
            trapped: true,
            error: message,
            diagnostics: [
              {
                severity: 'error',
                code: 'E_WASM_TRAP',
                line: 1,
                col: 1,
                message,
              },
            ],
          });
        }
        pump();
      };
      if (typeof w.addEventListener === 'function') {
        w.addEventListener('message', onMessage);
        w.addEventListener('error', onError);
      } else {
        w.onmessage = onMessage;
        w.onerror = onError;
      }
      worker = w;
      w.postMessage({ type: 'init', module: mod });
      return readyPromise;
    });
  }

  function pump() {
    if (disposed || active || queue.length === 0) return;
    const req = queue.shift();
    active = req;

    ensureWorkerReady().then(
      (w) => {
        if (disposed || active !== req) return;
        if (w?.__fallback) {
          active = null;
          setStatus('ready', PLAYGROUND_READY_STATUS);
          getFallback()[req.op](req.source).then(req.resolve, req.reject);
          pump();
          return;
        }
        // Start the 2-second execution watchdog ONLY AFTER the worker reports ready,
        // never while downloading or compiling zed_playground.wasm.
        req.timer = setTimeout(() => {
          if (active !== req) return;
          active = null;
          disposeWorker();
          req.resolve({
            ok: false,
            timedOut: true,
            error: PLAYGROUND_TIMEOUT_MESSAGE,
            diagnostics: [
              {
                severity: 'error',
                code: 'E_TIMEOUT',
                line: 1,
                col: 1,
                message: PLAYGROUND_TIMEOUT_MESSAGE,
              },
            ],
          });
          pump();
        }, timeoutMs);
        w.postMessage({ id: req.id, op: req.op, source: req.source });
      },
      (err) => {
        if (disposed || active !== req) return;
        active = null;
        const message = String(err?.message || err || PLAYGROUND_ERROR_STATUS);
        setStatus('error', message);
        req.resolve(makeLoadError(message, err));
        pump();
      },
    );
  }

  function makeCanceledResult() {
    return { ok: false, canceled: true, diagnostics: [] };
  }

  function detachAbortListener(req) {
    if (req?.signal && req?.onAbort) {
      req.signal.removeEventListener('abort', req.onAbort);
      req.onAbort = null;
    }
  }

  function invoke(op, source, { signal, terminateOnAbort = false } = {}) {
    return new Promise((resolve, reject) => {
      if (disposed) {
        reject(new Error('Playground runner terminated'));
        return;
      }
      if (signal?.aborted) {
        resolve(makeCanceledResult());
        return;
      }
      const req = {
        id: nextId++,
        op,
        source,
        signal: signal || null,
        onAbort: null,
        resolve(val) {
          detachAbortListener(req);
          resolve(val);
        },
        reject(err) {
          detachAbortListener(req);
          reject(err);
        },
        timer: null,
      };
      if (signal) {
        req.onAbort = () => {
          const qIdx = queue.indexOf(req);
          if (qIdx >= 0) {
            queue.splice(qIdx, 1);
            req.resolve(makeCanceledResult());
            return;
          }
          if (active === req && terminateOnAbort) {
            active = null;
            clearTimeout(req.timer);
            disposeWorker();
            req.resolve(makeCanceledResult());
            pump();
          }
        };
        signal.addEventListener('abort', req.onAbort, { once: true });
      }
      queue.push(req);
      pump();
    });
  }

  return {
    __isWorkerRunner: true,
    getStatus() {
      return status;
    },
    evaluate(source, options) {
      return invoke('evaluate', source, options);
    },
    check(source, options) {
      return invoke('check', source, options);
    },
    format(source, options) {
      return invoke('format', source, options);
    },
    cancelPending({ abortActive = false } = {}) {
      while (queue.length > 0) {
        const queued = queue.shift();
        queued.resolve(makeCanceledResult());
      }
      if (abortActive && active) {
        const req = active;
        active = null;
        clearTimeout(req.timer);
        disposeWorker();
        req.resolve(makeCanceledResult());
      }
    },
    terminate() {
      disposed = true;
      if (activeDownloadTimer !== null) {
        clearTimeout(activeDownloadTimer);
        activeDownloadTimer = null;
      }
      if (activeDownloadController) {
        activeDownloadController.abort();
        activeDownloadController = null;
      }
      sharedModulePromise = null;
      disposeWorker();
      if (active) {
        clearTimeout(active.timer);
        active = null;
      }
      queue.length = 0;
    },
  };
}

let cachedWorkerPlayground = null;

function getPlayground() {
  if (typeof window !== 'undefined' && window.ZedPlayground && window.ZedPlayground.__isWorkerRunner) {
    return window.ZedPlayground;
  }
  if (typeof Worker !== 'undefined') {
    if (!cachedWorkerPlayground) {
      cachedWorkerPlayground = createWorkerPlaygroundRunner({
        onStatusChange: updateRunnerBadge,
      });
    }
    if (typeof window !== 'undefined') window.ZedPlayground = cachedWorkerPlayground;
    return cachedWorkerPlayground;
  }
  if (typeof window !== 'undefined' && window.ZedPlayground && typeof window.ZedPlayground.evaluate === 'function') {
    return window.ZedPlayground;
  }
  const runner = createPlaygroundRunner();
  if (typeof window !== 'undefined') window.ZedPlayground = runner;
  return runner;
}

function updateRunnerBadge(status) {
  const el = document.getElementById('runner-badge');
  if (!el) return;
  const effective = status || cachedWorkerPlayground?.getStatus?.();
  if (!effective) {
    el.textContent = typeof Worker !== 'undefined' ? PLAYGROUND_LOADING_STATUS : PLAYGROUND_READY_STATUS;
    return;
  }
  if (effective.state === 'loading' || effective.state === 'idle') {
    el.textContent = PLAYGROUND_LOADING_STATUS;
    el.title = 'Downloading and compiling the in-browser Zed compiler';
    if (el.dataset) el.dataset.status = 'loading';
  } else if (effective.state === 'error') {
    el.textContent = PLAYGROUND_ERROR_STATUS;
    el.title = effective.message || PLAYGROUND_ERROR_STATUS;
    if (el.dataset) el.dataset.status = 'error';
  } else {
    el.textContent = PLAYGROUND_READY_STATUS;
    el.title = 'In-browser Zed compiler ready';
    if (el.dataset) el.dataset.status = 'ready';
  }
}

function buildFlatTopics(toc) {
  const flat = [];
  for (const tier of toc.tiers) {
    if (tier.expandedByDefault) state.expandedTiers.add(tier.id);
    for (const topic of tier.topics) {
      flat.push({ tier, topic });
    }
  }
  return flat;
}

function renderTree(filterText = '') {
  const nav = document.getElementById('toc-tree');
  if (!nav || !state.toc) return;
  const query = filterText.trim().toLowerCase();
  const activeId = state.flatTopics[state.activeIndex]?.topic.id ?? '';
  let html = '';

  for (const tier of state.toc.tiers) {
    const matched = tier.topics.filter((t) => {
      if (!query) return true;
      return (
        t.title.toLowerCase().includes(query) ||
        t.summary.toLowerCase().includes(query) ||
        tier.title.toLowerCase().includes(query)
      );
    });
    if (matched.length === 0) continue;
    const isOpen = query.length > 0 || state.expandedTiers.has(tier.id);
    const listId = `tier-list-${tier.id}`;
    html += `<section class="toc-tier" data-tier="${escapeHtml(tier.id)}">`;
    html += `<button class="tier-toggle" type="button" data-toggle-tier="${escapeHtml(tier.id)}" aria-expanded="${isOpen}" aria-controls="${escapeHtml(listId)}">`;
    html += `<span>${isOpen ? '&#9662;' : '&#9699;'} ${escapeHtml(tier.title)}</span>`;
    html += `<span class="tier-badge">${escapeHtml(tier.badge)}</span>`;
    html += `</button>`;
    html += `<ul id="${escapeHtml(listId)}" class="tier-list"${isOpen ? '' : ' hidden'}>`;
    for (const t of matched) {
      const isActive = t.id === activeId;
      const cls = isActive ? 'topic-link active' : 'topic-link';
      html += `<li><a class="${cls}" href="${escapeHtml(t.anchor)}" data-topic-id="${escapeHtml(t.id)}"${isActive ? ' aria-current="page"' : ''}>${escapeHtml(t.title.replaceAll('`', ''))}</a></li>`;
    }
    html += `</ul></section>`;
  }
  nav.innerHTML = html || '<p class="topic-summary">No matching topics.</p>';
}

function wireMapTableHover(stageEl, readoutEl) {
  stageEl.addEventListener('mouseover', (ev) => {
    const cell = ev.target.closest('td[data-keypath], th[data-keypath]');
    for (const el of stageEl.querySelectorAll('.is-hovered')) el.classList.remove('is-hovered');
    if (!cell) return;
    const kp = cell.getAttribute('data-keypath') || '';
    cell.classList.add('is-hovered');
    if (readoutEl) readoutEl.textContent = `Keypath: ${kp}`;
    const parts = kp.split('][').map((s) => s.replace(/^\[|\]$/g, ''));
    let prefix = '';
    for (const part of parts) {
      prefix += `[${part}]`;
      for (const anc of stageEl.querySelectorAll(`th[data-keypath="${CSS.escape(prefix)}"]`)) {
        anc.classList.add('is-hovered');
      }
    }
  });
  stageEl.addEventListener('mouseleave', () => {
    for (const el of stageEl.querySelectorAll('.is-hovered')) el.classList.remove('is-hovered');
    if (readoutEl) readoutEl.textContent = 'Hover any header or cell to inspect its hierarchical keypath.';
  });
}

function mountVisualizer(container, vizSpec) {
  if (!vizSpec) return;
  const card = document.createElement('section');
  card.className = 'card';
  card.innerHTML = `
    <div class="card-head">
      <h2>${escapeHtml(vizSpec.title)} <small>(illustration)</small></h2>
      <div class="viz-toolbar" data-viz-controls></div>
    </div>
    <div class="viz-stage" data-viz-stage></div>
    <div class="keypath-readout" data-viz-readout></div>
  `;
  container.appendChild(card);

  const controls = card.querySelector('[data-viz-controls]');
  const stage = card.querySelector('[data-viz-stage]');
  const readout = card.querySelector('[data-viz-readout]');

  if (vizSpec.kind === 'map_table') {
    let presetKey = 'regionalSales';
    let mode = 'nested';
    controls.innerHTML = `
      <select class="mini-btn" data-preset aria-label="Choose nested map dataset">
        <option value="regionalSales">3-Level Regional Sales</option>
        <option value="benchMatrix">4-Level Benchmark Matrix</option>
        <option value="raggedTelemetry">Mixed-Depth Sensor Metrics</option>
      </select>
      <button class="mini-btn" type="button" data-mode>Switch to pivot view</button>
    `;
    const input = document.createElement('textarea');
    input.className = 'code-editor';
    input.style.minHeight = '105px';
    input.style.marginBottom = '0.7rem';
    input.setAttribute('aria-label', 'Nested map JSON input');
    input.value = JSON.stringify(MAP_PRESETS[presetKey], null, 2);
    stage.before(input);

    const redraw = () => {
      try {
        const parsed = parseKeypathInput(input.value);
        stage.innerHTML = mode === 'nested' ? renderNestedMapTable(parsed) : renderPivotMapTable(parsed);
        readout.textContent = 'Hover any header or cell to inspect its hierarchical keypath.';
      } catch (err) {
        stage.innerHTML = `<p style="color:var(--err)">${escapeHtml(String(err.message || err))}</p>`;
      }
    };
    controls.querySelector('[data-preset]').addEventListener('change', (e) => {
      presetKey = e.target.value;
      input.value = JSON.stringify(MAP_PRESETS[presetKey], null, 2);
      redraw();
    });
    controls.querySelector('[data-mode]').addEventListener('click', (e) => {
      mode = mode === 'nested' ? 'pivot' : 'nested';
      e.target.textContent = mode === 'nested' ? 'Switch to pivot view' : 'Switch to nested headers';
      redraw();
    });
    input.addEventListener('input', redraw);
    wireMapTableHover(stage, readout);
    redraw();
    return;
  }

  if (vizSpec.kind === 'dag') {
    let parallelBool = true;
    controls.innerHTML = `<button class="mini-btn" type="button" data-toggle>Mode: parallel</button>`;
    const redraw = () => {
      stage.innerHTML = renderDdgSvg({ parallelBool });
      readout.textContent = parallelBool
        ? 'Independent expressions run side by side in parallel, and &&& cancels the other branch as soon as either side returns false.'
        : 'One at a time: each step waits for the previous one to finish.';
    };
    controls.querySelector('[data-toggle]').addEventListener('click', (e) => {
      parallelBool = !parallelBool;
      e.target.textContent = parallelBool ? 'Mode: parallel' : 'Mode: one at a time';
      redraw();
    });
    redraw();
    return;
  }

  if (vizSpec.kind === 'wavefront') {
    let step = 3;
    controls.innerHTML = `<label class="mini-btn">Step <input type="range" min="0" max="6" step="1" value="3" data-step></label>`;
    const redraw = () => {
      stage.innerHTML = renderWavefrontSvg({ rows: 4, cols: 4, activeStep: step });
      readout.textContent = `Step ${step}: every highlighted cell (row + column == ${step}) depends only on earlier steps, so they can all be computed at once.`;
    };
    controls.querySelector('[data-step]').addEventListener('input', (e) => {
      step = Number(e.target.value);
      redraw();
    });
    redraw();
    return;
  }

  if (vizSpec.kind === 'frame_ring') {
    let tick = 5;
    controls.innerHTML = `<label class="mini-btn">Step <input type="range" min="0" max="12" step="1" value="5" data-tick></label>`;
    const redraw = () => {
      stage.innerHTML = `${renderFrameRingSvg({ capacity: 4, windowDepth: 3, currentTick: tick })}<div style="height:0.8rem"></div>${renderDbspWaveSvg({ waveIndex: tick })}`;
      readout.textContent = `Step ${tick}: the newest value lives in slot ${tick % 4}; older slots are reused, so memory stays fixed. Below, only the changed rows (+1 / -1) flow through the stream.`;
    };
    controls.querySelector('[data-tick]').addEventListener('input', (e) => {
      tick = Number(e.target.value);
      redraw();
    });
    redraw();
    return;
  }

  if (vizSpec.kind === 'dbsp') {
    let wave = 2;
    controls.innerHTML = `<label class="mini-btn">Update # <input type="range" min="1" max="8" step="1" value="2" data-wave></label>`;
    const redraw = () => {
      stage.innerHTML = renderDbspWaveSvg({ waveIndex: wave });
      readout.textContent = `Update #${wave}: only the rows that changed (+1 added / -1 removed) flow through the pipeline, instead of recomputing everything.`;
    };
    controls.querySelector('[data-wave]').addEventListener('input', (e) => {
      wave = Number(e.target.value);
      redraw();
    });
    redraw();
    return;
  }

  if (vizSpec.kind === 'persistent_tree') {
    let inserted = 14;
    controls.innerHTML = `<label class="mini-btn">Insert <select data-key><option value="14">14 (Right Path)</option><option value="3">3 (Left Path)</option></select></label>`;
    const redraw = () => {
      stage.innerHTML = renderPersistentTreeSvg({ insertKey: inserted });
      readout.textContent = `Inserting ${inserted} copies only the few nodes on its path; every other subtree is shared with the old version.`;
    };
    controls.querySelector('[data-key]').addEventListener('change', (e) => {
      inserted = Number(e.target.value);
      redraw();
    });
    redraw();
    return;
  }

  if (vizSpec.kind === 'type_lattice') {
    let focus = vizSpec.defaultConfig?.focus === 'domain' ? 'domain' : 'narrow';
    controls.innerHTML = `<select class="mini-btn" data-focus><option value="narrow"${focus === 'narrow' ? ' selected' : ''}>Handling a failure: int | #divByZero → int</option><option value="domain"${focus === 'domain' ? ' selected' : ''}>u8 is the range int[0..=255]</option></select>`;
    const redraw = () => {
      stage.innerHTML = renderTypeLatticeSvg({ focus });
      readout.textContent = focus === 'narrow'
        ? 'Handling the failure with else removes #divByZero, leaving a plain int.'
        : 'Machine integer types like u8 are exact ranges inside the mathematical integers.';
    };
    controls.querySelector('[data-focus]').addEventListener('change', (e) => {
      focus = e.target.value;
      redraw();
    });
    redraw();
    return;
  }

  if (vizSpec.kind === 'tensor_layout') {
    let layoutMode = 'row_major';
    controls.innerHTML = `<select class="mini-btn" data-layout><option value="row_major">Row-Major</option><option value="col_major">Column-Major</option><option value="xor_swizzle">Swizzled (no bank conflicts)</option></select>`;
    const redraw = () => {
      stage.innerHTML = renderTensorLayoutSvg({ rows: 4, cols: 4, mode: layoutMode });
      readout.textContent = `A 4 × 4 tensor stored ${layoutMode === 'row_major' ? 'row by row' : layoutMode === 'col_major' ? 'column by column' : 'with a swizzle that spreads each column across memory banks'}.`;
    };
    controls.querySelector('[data-layout]').addEventListener('change', (e) => {
      layoutMode = e.target.value;
      redraw();
    });
    redraw();
    return;
  }

  if (vizSpec.kind === 'units') {
    const validScenarios = new Set(['affine_ok', 'affine_err', 'velocity', 'kinetic_energy']);
    let scenario = validScenarios.has(vizSpec.defaultConfig?.scenario) ? vizSpec.defaultConfig.scenario : 'affine_ok';
    controls.innerHTML = `
      <select class="mini-btn" data-scenario>
        <option value="affine_ok"${scenario === 'affine_ok' ? ' selected' : ''}>20 °C (reading) + 5 K (change) -> Valid</option>
        <option value="affine_err"${scenario === 'affine_err' ? ' selected' : ''}>20 °C (reading) + 10 °C (reading) -> Rejected</option>
        <option value="velocity"${scenario === 'velocity' ? ' selected' : ''}>100 m / 9.58 s -> Velocity (m/s)</option>
        <option value="kinetic_energy"${scenario === 'kinetic_energy' ? ' selected' : ''}>0.5 * 2 kg * (3 m/s)^2 -> 9 J (kg*m^2/s^2)</option>
      </select>
    `;
    const redraw = () => {
      stage.innerHTML = renderUnitsSvg({ scenario });
      readout.textContent = scenario === 'affine_err'
        ? 'Adding two temperature readings has no physical meaning, so it is rejected before the program runs.'
        : 'Units are checked and cancelled while compiling, then erased: zero runtime cost.';
    };
    controls.querySelector('[data-scenario]').addEventListener('change', (e) => {
      scenario = e.target.value;
      redraw();
    });
    redraw();
  }
}

async function ensureTopicLoaded(topic) {
  if (topic._loaded) return;
  try {
    const response = await fetch('pages/' + topic.id + '.json');
    if (!response.ok) {
      const msg = `Cannot load ${topic.id} (HTTP ${response.status})`;
      topic.loadError = msg;
      console.warn(`[Zed Docs] ${msg}`);
      return;
    }
    const payload = await response.json();
    if (!payload || typeof payload !== 'object' || Array.isArray(payload)) {
      throw new Error('Invalid lesson JSON payload');
    }
    Object.assign(topic, payload);
    delete topic.loadError;
    topic._loaded = true;
  } catch (lessonErr) {
    const msg = `Cannot load ${topic.id}: ${String(lessonErr?.message || lessonErr)}`;
    topic.loadError = msg;
    console.warn(`[Zed Docs] ${msg}`);
  }
}

async function renderTopic(index, { unknownHash = '' } = {}) {
  if (index < 0 || index >= state.flatTopics.length) return;
  const loadTicket = ++state.topicLoadSeq;
  state.cleanupTopic?.();
  state.cleanupTopic = null;
  state.activeIndex = index;
  const { tier, topic } = state.flatTopics[index];
  state.expandedTiers.add(tier.id);

  const view = document.getElementById('topic-view');
  if (!view) return;

  if (!topic._loaded) {
    await ensureTopicLoaded(topic);
    if (loadTicket !== state.topicLoadSeq) return;
  }

  const unknownNoticeHtml = unknownHash
    ? `<div class="card notice-banner" role="status" data-unknown-hash-notice><p>Unknown lesson <code>${escapeHtml(unknownHash)}</code> &mdash; showing the first lesson instead.</p></div>`
    : '';

  if (topic.loadError || (!topic.example && (!Array.isArray(topic.examples) || topic.examples.length === 0))) {
    view.innerHTML = `
      ${unknownNoticeHtml}
      <header class="topic-header">
        <span class="topic-kicker">${escapeHtml(tier.badge)} &middot; ${escapeHtml(tier.title)}</span>
        <h1>${richText(topic.title)}</h1>
        <p class="topic-summary">${richText(topic.summary || '')}</p>
      </header>
      <section class="card" data-lesson-error-card>
        <div class="card-head">
          <h2>Lesson Unavailable</h2>
          <button class="mini-btn" type="button" data-retry-lesson>Retry</button>
        </div>
        <p style="color:var(--err)">${escapeHtml(topic.loadError || 'Unable to load this lesson.')}</p>
      </section>
    `;
    view.querySelector('[data-retry-lesson]')?.addEventListener('click', () => {
      delete topic.loadError;
      topic._loaded = false;
      void renderTopic(index);
    });
    const prevBtn = document.getElementById('prev-topic');
    const nextBtn = document.getElementById('next-topic');
    const progress = document.getElementById('bfs-progress');
    if (prevBtn) prevBtn.disabled = index === 0;
    if (nextBtn) nextBtn.disabled = index === state.flatTopics.length - 1;
    if (progress) progress.textContent = `Lesson ${index + 1} of ${state.flatTopics.length}`;
    if (window.location.hash !== topic.anchor) {
      window.history.replaceState(null, '', topic.anchor);
    }
    renderTree(document.getElementById('toc-filter')?.value ?? '');
    return;
  }
  const highlights = (topic.highlights || [])
    .map((h) => `<li>${richText(h)}</li>`)
    .join('');
  const examples = Array.isArray(topic.examples) && topic.examples.length > 0
    ? topic.examples
    : [topic.example];
  const hasMultipleExamples = examples.length > 1;
  const experiments = Array.isArray(topic.experiments) && topic.experiments.length > 0
    ? topic.experiments
    : [topic.experiment].filter(Boolean);
  const runnableExp = experiments.find((e) => e.mode === 'executable') || experiments[0];
  const errorExps = experiments.filter((e) => e.mode === 'expected_error');

  view.innerHTML = `
    ${unknownNoticeHtml}
    <header class="topic-header">
      <span class="topic-kicker">${escapeHtml(tier.badge)} &middot; ${escapeHtml(tier.title)}</span>
      <h1>${richText(topic.title)}</h1>
      <p class="topic-summary">${richText(topic.summary)}</p>
    </header>
    ${highlights ? `<ul class="highlight-list">${highlights}</ul>` : ''}
    <section class="card" data-example-card>
      <div class="card-head">
        <h2>Interactive Playground</h2>
        <div class="viz-toolbar">
          <button class="mini-btn" type="button" data-run title="Evaluate code (Ctrl+Enter)">Run</button>
          <button class="mini-btn show-values-btn${state.showValues ? ' is-active' : ''}" type="button" data-show-values aria-pressed="${state.showValues}" title="Unfold computed values and checker types beneath each line">Show values</button>
          <button class="mini-btn" type="button" data-format title="Format Zed code canonically">Format</button>
          <button class="mini-btn" type="button" data-reset title="Reset example to initial code">Reset</button>
        </div>
      </div>
      ${hasMultipleExamples ? `<div class="example-tabs" role="tablist" aria-label="Examples" data-example-tabs>${examples.map((e, i) => `<button id="example-tab-${i}" type="button" role="tab" class="example-tab${i === 0 ? ' is-active' : ''}" aria-selected="${i === 0}" aria-controls="example-tabpanel" tabindex="${i === 0 ? 0 : -1}" data-example-idx="${i}">${escapeHtml(e.title)}</button>`).join('')}</div>` : ''}
      <div id="example-tabpanel"${hasMultipleExamples ? ' role="tabpanel" aria-labelledby="example-tab-0"' : ''} data-example-tabpanel>
        <p class="lesson-desc" data-description></p>
        <div class="controls-bar" data-controls hidden></div>
        <div data-editor-host></div>
        <div class="output-pane">
          <div class="output-label">Live Output</div>
          <div data-output-panel></div>
          <details class="types-details" data-types-wrap hidden>
            <summary>Inferred types</summary>
            <div class="types-list" data-inlays></div>
          </details>
        </div>
      </div>
    </section>
    ${(topic.sections || []).map((s) => `<section class="card"><h2>${richText(s.heading)}</h2><p>${richText(s.body)}</p><ul>${s.keyPoints.map((k) => `<li>${richText(k)}</li>`).join('')}</ul>${s.surfaceCode ? `<p class="surface-note">Illustration (read-only):</p><pre class="lesson-code-block"><code>${highlightZed(s.surfaceCode)}</code></pre>` : ''}</section>`).join('')}
    ${errorExps.map((e, i) => `<details class="card"><summary>${richText(e.title)} &mdash; <code>${escapeHtml(e.expectedErrorCode)}</code></summary><p>${richText(e.prompt)}</p><pre class="lesson-code-block"><code>${highlightZed(parseDirectives(e.tryCode).visibleCode)}</code></pre><p class="experiment-hint"><strong>Why Zed catches this:</strong> ${richText(e.hint)}</p><button class="mini-btn" type="button" data-load-err="${i}">Try in Playground</button></details>`).join('')}
    ${runnableExp ? `<section class="card experiment-card">
      <div class="card-head">
        <h2>Try It Yourself</h2>
        <button class="mini-btn" type="button" data-load-exp>Load Challenge into Editor</button>
      </div>
      <p>${richText(runnableExp.prompt)}</p>
      <p class="experiment-hint"><strong>Hint:</strong> ${richText(runnableExp.hint)}</p>
    </section>` : ''}
  `;

  const controlsEl = view.querySelector('[data-controls]');
  const editorHost = view.querySelector('[data-editor-host]');
  const outputPanel = view.querySelector('[data-output-panel]');
  const typesWrap = view.querySelector('[data-types-wrap]');
  const inlaysEl = view.querySelector('[data-inlays]');
  const description = view.querySelector('[data-description]');
  const exampleTabsEl = view.querySelector('[data-example-tabs]');
  const examplePanelEl = view.querySelector('[data-example-tabpanel]');

  let activeExampleIdx = 0;
  let activeSpec = parseDirectives(examples[0].code);
  let activeCtrlHandle = { syncFromCode() {} };
  let requestSeq = 0;
  let formatRevision = 0;

  async function runEval(sourceCode = editor.getValue(), { signal } = {}) {
    const ticket = ++requestSeq;
    try {
      const playground = getPlayground();
      const st = playground.getStatus?.();
      if (st && (st.state === 'idle' || st.state === 'loading' || st.state === 'error')) {
        outputPanel.innerHTML = `<div class="out-empty" data-compiler-loading>${escapeHtml(PLAYGROUND_LOADING_STATUS)}</div>`;
      }
      const res = await playground.evaluate(sourceCode, { signal, terminateOnAbort: true });
      if (ticket !== requestSeq || res?.canceled) return;
      const retryEval = () =>
        evalScheduler.schedule(editor.getValue(), { immediate: true, abortInFlight: true });
      renderOutputPanel(outputPanel, res, activeSpec.outputs, { onRetry: retryEval });
      if (res.ok) {
        editor.setInspection(res.symbols || [], res.lines || []);
      } else if (
        (!Array.isArray(res.diagnostics) || res.diagnostics.length === 0) &&
        typeof playground.check === 'function'
      ) {
        const chk = await playground.check(sourceCode, { signal, terminateOnAbort: true });
        if (ticket !== requestSeq || chk?.canceled) return;
        editor.setInspection(chk.ok ? chk.symbols || [] : [], chk.ok ? chk.lines || [] : []);
      } else {
        editor.setInspection([], []);
      }
      const inlays = Array.isArray(res.inlays) ? res.inlays : [];
      if (res.ok && inlays.length > 0) {
        typesWrap.hidden = false;
        inlaysEl.innerHTML = inlays.map((t) => `<span class="type-chip">${escapeHtml(t)}</span>`).join('');
      } else {
        typesWrap.hidden = true;
        inlaysEl.innerHTML = '';
      }
    } catch (err) {
      if (ticket !== requestSeq) return;
      editor.setInspection([], []);
      renderOutputPanel(
        outputPanel,
        {
          ok: false,
          error: String(err?.message || err),
          retryable: err?.retryable === true || err?.downloadTimedOut === true,
          downloadTimedOut: err?.downloadTimedOut === true,
        },
        [],
        { onRetry: () => evalScheduler.schedule(editor.getValue(), { immediate: true, abortInFlight: true }) },
      );
      typesWrap.hidden = true;
    }
  }

  const evalScheduler = createCoalescedEvaluator((code, opts) => runEval(code, opts), {
    debounceMs: CONTROL_DEBOUNCE_MS,
  });

  state.cleanupTopic = () => {
    if (typeof window !== 'undefined') window.ZedPlayground?.cancelPending?.();
    evalScheduler.cancel();
    requestSeq += 1;
    formatRevision += 1;
  };

  const editor = mountCodeEditor(editorHost, activeSpec.visibleCode, {
    ariaLabel: 'Editable Zed code example',
    showValues: state.showValues,
    onChange(code) {
      formatRevision += 1;
      activeCtrlHandle.syncFromCode(code);
      evalScheduler.schedule(code, { delayMs: EDITOR_DEBOUNCE_MS, abortInFlight: true });
    },
    onRun() {
      evalScheduler.schedule(editor.getValue(), { immediate: true, abortInFlight: true });
    },
  });

  function loadRawSource(rawCode, descText) {
    formatRevision += 1;
    activeSpec = parseDirectives(rawCode);
    description.innerHTML = richText(descText || '');
    editor.setValue(activeSpec.visibleCode, { silent: true });
    activeCtrlHandle = renderControlsBar(controlsEl, activeSpec.controls, {
      onControlChange(varName, literal, ctrl) {
        formatRevision += 1;
        const updated = writeBindingValue(editor.getValue(), varName, literal);
        editor.setValue(updated, { silent: true });
        const continuous = !ctrl || ctrl.kind === 'slider' || ctrl.kind === 'number' || ctrl.kind === 'text';
        evalScheduler.schedule(updated, { immediate: !continuous, delayMs: CONTROL_DEBOUNCE_MS });
      },
    });
    evalScheduler.schedule(activeSpec.visibleCode, { immediate: true, abortInFlight: true });
  }

  function selectExample(idx, { focusTab = false } = {}) {
    activeExampleIdx = ((idx % examples.length) + examples.length) % examples.length;
    let activeBtn = null;
    for (const btn of view.querySelectorAll('[data-example-idx]')) {
      const isCur = Number(btn.getAttribute('data-example-idx')) === activeExampleIdx;
      btn.classList.toggle('is-active', isCur);
      btn.setAttribute('aria-selected', String(isCur));
      btn.setAttribute('tabindex', isCur ? '0' : '-1');
      if (isCur) activeBtn = btn;
    }
    if (hasMultipleExamples && examplePanelEl) {
      examplePanelEl.setAttribute('aria-labelledby', `example-tab-${activeExampleIdx}`);
    }
    if (focusTab && activeBtn && typeof activeBtn.focus === 'function') {
      activeBtn.focus();
    }
    loadRawSource(examples[activeExampleIdx].code, examples[activeExampleIdx].description);
  }

  selectExample(0);

  for (const btn of view.querySelectorAll('[data-example-idx]')) {
    btn.addEventListener('click', () => selectExample(Number(btn.getAttribute('data-example-idx'))));
  }
  exampleTabsEl?.addEventListener('keydown', (ev) => {
    const count = examples.length;
    if (ev.key === 'ArrowRight') {
      ev.preventDefault();
      selectExample((activeExampleIdx + 1) % count, { focusTab: true });
    } else if (ev.key === 'ArrowLeft') {
      ev.preventDefault();
      selectExample((activeExampleIdx - 1 + count) % count, { focusTab: true });
    } else if (ev.key === 'Home') {
      ev.preventDefault();
      selectExample(0, { focusTab: true });
    } else if (ev.key === 'End') {
      ev.preventDefault();
      selectExample(count - 1, { focusTab: true });
    }
  });
  view.querySelector('[data-run]')?.addEventListener('click', () => {
    evalScheduler.schedule(editor.getValue(), { immediate: true, abortInFlight: true });
  });
  const showValuesBtn = view.querySelector('[data-show-values]');
  showValuesBtn?.addEventListener('click', () => {
    state.showValues = !state.showValues;
    showValuesBtn.setAttribute('aria-pressed', String(state.showValues));
    showValuesBtn.classList.toggle('is-active', state.showValues);
    editor.setShowValues(state.showValues);
  });
  view.querySelector('[data-format]')?.addEventListener('click', async () => {
    const revision = ++formatRevision;
    const retryFormat = () => {
      view.querySelector('[data-format]')?.click();
    };
    try {
      const playground = getPlayground();
      const st = playground.getStatus?.();
      if (st && (st.state === 'idle' || st.state === 'loading' || st.state === 'error')) {
        outputPanel.innerHTML = `<div class="out-empty" data-compiler-loading>${escapeHtml(PLAYGROUND_LOADING_STATUS)}</div>`;
      }
      const res = await playground.format(editor.getValue());
      if (revision !== formatRevision || res?.canceled) return;
      if (res.ok && typeof res.formatted === 'string') {
        editor.setValue(res.formatted, { silent: true });
        activeCtrlHandle.syncFromCode(res.formatted);
        evalScheduler.schedule(res.formatted, { immediate: true, abortInFlight: true });
      } else {
        renderOutputPanel(outputPanel, res, [], { onRetry: retryFormat });
      }
    } catch (err) {
      if (revision !== formatRevision) return;
      renderOutputPanel(
        outputPanel,
        {
          ok: false,
          error: String(err?.message || err),
          retryable: err?.retryable === true || err?.downloadTimedOut === true,
          downloadTimedOut: err?.downloadTimedOut === true,
        },
        [],
        { onRetry: retryFormat },
      );
    }
  });
  view.querySelector('[data-reset]')?.addEventListener('click', () => selectExample(activeExampleIdx));
  view.querySelector('[data-load-exp]')?.addEventListener('click', () => {
    loadRawSource(runnableExp.tryCode, runnableExp.prompt);
    editor.focus();
  });
  for (const btn of view.querySelectorAll('[data-load-err]')) {
    btn.addEventListener('click', () => {
      const errExp = errorExps[Number(btn.getAttribute('data-load-err'))];
      if (!errExp) return;
      loadRawSource(errExp.tryCode, `${errExp.title}: ${errExp.prompt}`);
      editor.focus();
      view.querySelector('[data-example-card]')?.scrollIntoView({ behavior: 'smooth', block: 'start' });
    });
  }
  if (topic.visualizer) mountVisualizer(view, topic.visualizer);

  const prevBtn = document.getElementById('prev-topic');
  const nextBtn = document.getElementById('next-topic');
  const progress = document.getElementById('bfs-progress');
  if (prevBtn) prevBtn.disabled = index === 0;
  if (nextBtn) nextBtn.disabled = index === state.flatTopics.length - 1;
  if (progress) progress.textContent = `Lesson ${index + 1} of ${state.flatTopics.length}`;

  if (window.location.hash !== topic.anchor) {
    window.history.replaceState(null, '', topic.anchor);
  }
  renderTree(document.getElementById('toc-filter')?.value ?? '');
}

function setViewMode(mode) {
  const isHome = mode === 'home';
  if (isHome) {
    state.cleanupTopic?.();
    state.cleanupTopic = null;
  }
  for (const tip of document.querySelectorAll('.zed-hover-tooltip')) tip.hidden = true;
  const landing = document.getElementById('landing-view');
  const layout = document.getElementById('docs-layout');
  const sidebarToggle = document.getElementById('sidebar-toggle');
  const navHome = document.getElementById('nav-home');
  const navDocs = document.getElementById('nav-docs');
  if (landing) landing.hidden = !isHome;
  if (layout) layout.hidden = isHome;
  if (sidebarToggle) sidebarToggle.hidden = isHome;
  if (navHome) navHome.classList.toggle('is-active', isHome);
  if (navDocs) navDocs.classList.toggle('is-active', !isHome);
}

function readSavedTheme() {
  try {
    const val = typeof localStorage !== 'undefined' ? localStorage.getItem(THEME_STORAGE_KEY) : null;
    return val === 'light' || val === 'dark' ? val : null;
  } catch {
    return null;
  }
}

function saveTheme(theme) {
  try {
    if (typeof localStorage !== 'undefined') {
      localStorage.setItem(THEME_STORAGE_KEY, theme);
    }
  } catch {
    // Ignore storage errors in private browsing or restricted contexts.
  }
}

function applyTheme(theme) {
  const root = document.documentElement;
  if (root) root.setAttribute('data-theme', theme);
  const btn = document.getElementById('theme-toggle');
  if (btn) btn.textContent = theme === 'dark' ? 'Light Mode' : 'Dark Mode';
}

async function selectByHash() {
  const hash = window.location.hash || '';
  if (!hash || hash === '#home' || hash === '#intro') {
    setViewMode('home');
    return;
  }
  setViewMode('docs');
  if (state.flatTopics.length === 0) return;
  const idx = state.flatTopics.findIndex(({ topic, tier }) => topic.anchor === hash || tier.anchor === hash);
  if (idx >= 0) {
    await renderTopic(idx);
  } else {
    await renderTopic(0, { unknownHash: hash });
  }
}

let globalHandlersAttached = false;

function attachGlobalHandlers(forceRebind = false) {
  if (globalHandlersAttached && !forceRebind) return;
  globalHandlersAttached = true;

  document.getElementById('toc-tree')?.addEventListener('click', (ev) => {
    const toggle = ev.target.closest('[data-toggle-tier]');
    if (toggle) {
      const id = toggle.getAttribute('data-toggle-tier');
      if (state.expandedTiers.has(id)) state.expandedTiers.delete(id);
      else state.expandedTiers.add(id);
      renderTree(document.getElementById('toc-filter')?.value ?? '');
      return;
    }
    const link = ev.target.closest('[data-topic-id]');
    if (link) {
      ev.preventDefault();
      const idx = state.flatTopics.findIndex(({ topic }) => topic.id === link.getAttribute('data-topic-id'));
      if (idx >= 0) void renderTopic(idx);
    }
  });

  document.getElementById('toc-filter')?.addEventListener('input', (e) => renderTree(e.target.value));
  document.getElementById('expand-all')?.addEventListener('click', () => {
    if (!state.toc) return;
    for (const tier of state.toc.tiers) state.expandedTiers.add(tier.id);
    renderTree(document.getElementById('toc-filter')?.value ?? '');
  });
  document.getElementById('collapse-all')?.addEventListener('click', () => {
    state.expandedTiers.clear();
    renderTree(document.getElementById('toc-filter')?.value ?? '');
  });
  document.getElementById('prev-topic')?.addEventListener('click', () => {
    void renderTopic(state.activeIndex - 1);
  });
  document.getElementById('next-topic')?.addEventListener('click', () => {
    void renderTopic(state.activeIndex + 1);
  });
  document.getElementById('sidebar-toggle')?.addEventListener('click', (e) => {
    const layout = document.querySelector('.layout');
    const hidden = layout?.classList.toggle('sidebar-hidden');
    e.currentTarget.setAttribute('aria-expanded', String(!hidden));
  });
  document.getElementById('theme-toggle')?.addEventListener('click', () => {
    const root = document.documentElement;
    const next = root.getAttribute('data-theme') === 'dark' ? 'light' : 'dark';
    applyTheme(next);
    saveTheme(next);
  });

  window.addEventListener('hashchange', () => {
    void selectByHash();
  });
  window.addEventListener('zed-runner-ready', () => updateRunnerBadge());
}

export async function init({ forceRebind = false } = {}) {
  state.toc = null;
  state.flatTopics = [];
  state.topicLoadSeq += 1;
  const savedTheme = readSavedTheme();
  if (savedTheme) applyTheme(savedTheme);
  updateRunnerBadge();
  attachGlobalHandlers(forceRebind);
  try {
    initLandingShowcase(getPlayground);
  } catch (showcaseErr) {
    console.warn(`[Zed Docs] Landing showcase init failed: ${String(showcaseErr?.message || showcaseErr)}`);
  }
  try {
    const resp = await fetch('toc.json');
    if (!resp.ok) {
      throw new Error(`HTTP ${resp.status} loading toc.json`);
    }
    const toc = await resp.json();
    if (!toc || typeof toc !== 'object' || !Array.isArray(toc.tiers)) {
      throw new Error('Invalid toc.json payload');
    }
    state.toc = toc;
    state.flatTopics = buildFlatTopics(toc);
  } catch (err) {
    console.warn(`[Zed Docs] Failed to load curriculum: ${String(err?.message || err)}`);
    const view = document.getElementById('topic-view');
    if (view) {
      view.innerHTML = `<section class="card"><h2>Curriculum Unavailable</h2><p style="color:var(--err)">${escapeHtml(String(err?.message || err))}</p></section>`;
    }
    await selectByHash();
    return;
  }

  await selectByHash();
}

if (typeof document !== 'undefined') {
  init();
}
