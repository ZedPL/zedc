// Regression tests for the live Zed WASM playground bridge, Web Worker
// watchdog, directive tokenizer, widgets, ARIA patterns, and BOOTSTRAP.md.
import assert from 'node:assert/strict';
import { highlightZed } from '../highlight.js';
import fs from 'node:fs/promises';
import os from 'node:os';
import path from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

import {
  REQUIRED_PLAYGROUND_EXPORTS,
  createPlaygroundRunner,
  formatWasmTrapDiagnostic,
  isWasmTrapError,
  loadPlaygroundCompiler,
  validatePlaygroundWasmArtifact,
  validatePlaygroundWasmModule,
} from './playground_wasm.js';

const here = path.dirname(fileURLToPath(import.meta.url));
const siteRoot = path.resolve(here, '..');
const repoRoot = path.resolve(here, '../../..');
import {
  decodeZedStringLiteral,
  encodeZedStringLiteral,
  parseDirectives,
  readBindingValue,
  snapNumericLiteral,
  writeBindingValue,
} from './directives.js';
import {
  extractSparklineNumbers,
  isFailureAtom,
  isFailureUnionAtom,
  isOptionalAtom,
  renderOutputPanel,
  renderSingleOutputWidget,
  renderSparklineWidget,
} from './controls_ui.js';
import { renderDbspWaveSvg } from '../visualizers/dag_viz.js';
import { handleWorkerMessage } from '../playground_worker.js';
import {
  CONTROL_DEBOUNCE_MS,
  PLAYGROUND_TIMEOUT_MESSAGE,
  PLAYGROUND_TIMEOUT_MS,
  THEME_STORAGE_KEY,
  createCoalescedEvaluator,
  createWorkerPlaygroundRunner,
  init as initApp,
} from '../app.js';
import { initLandingShowcase } from '../landing.js';
import { attachHoverInspector, renderInspectorCard, renderUnfoldedLinesView } from './inspector_ui.js';

// 1. W2: Unused second JS shadow-evaluator files must stay deleted and toc.json
//    must point directly at the real live WASM playground bridge.
{
  const retiredFiles = [
    'workbench.js',
    'runtime/reactive_runner.js',
    'runtime/reactive_parser.js',
    'runtime/unit_algebra.js',
    'runtime/zed0_runner.js',
    'runtime/lesson_wasm.js',
    'runtime/min_heap.js',
    'runtime/diff_driver.mjs',
    'runtime/bench_wave_scaling.mjs',
    'runtime/test_reactive_runner.mjs',
    'runtime/test_reactive_regressions.mjs',
  ];
  for (const rel of retiredFiles) {
    await assert.rejects(
      () => fs.access(path.join(siteRoot, rel)),
      `W2: dead shadow-evaluator file must be removed: ${rel}`,
    );
  }
  const toc = JSON.parse(await fs.readFile(path.join(siteRoot, 'toc.json'), 'utf8'));
  assert.equal(toc.runnerContract.globalHook, 'window.ZedPlayground');
  assert.equal(toc.runnerContract.wasmEntry, 'runtime/playground_wasm.js');
}

// 2. W1 + WASM bridge cleanup: a WASM trap (`RuntimeError: unreachable`) must
//    both deallocate `inPtr` in `finally` AND return a clean structured
//    `E_WASM_TRAP` diagnostic instead of crashing the UI.
{
  // Minimal valid Wasm module:
  // - memory (1 page) exported as "memory"
  // - mutable i32 global 0 = live_allocs (starts at 0)
  // - alloc(len: i32) -> i32: if live_allocs != 0 return 0; else live_allocs = 1; return 1024
  // - dealloc(ptr: i32, len: i32): live_allocs = 0
  // - eval_zed(ptr: i32, len: i32) -> i64: unreachable (simulates Wasm trap)
  // - check_zed(ptr: i32, len: i32) -> i64: writes "{}" at 2048 and returns (2048 << 32) | 2
  const sec = (id, payload) => [id, payload.length, ...payload];
  const str = (s) => [s.length, ...Array.from(s, (c) => c.charCodeAt(0))];
  const typeSec = sec(1, [
    3, // 3 function types
    0x60, 1, 0x7f, 1, 0x7f,       // type 0: (i32) -> i32
    0x60, 2, 0x7f, 0x7f, 0,       // type 1: (i32, i32) -> ()
    0x60, 2, 0x7f, 0x7f, 1, 0x7e, // type 2: (i32, i32) -> i64
  ]);
  const funcSec = sec(3, [4, 0, 1, 2, 2]); // alloc, dealloc, eval_zed, check_zed
  const memSec = sec(5, [1, 0, 1]);        // 1 memory, min 1 page
  const globSec = sec(6, [1, 0x7f, 1, 0x41, 0, 0x0b]); // mut i32 = 0
  const expSec = sec(7, [
    6,
    ...str('memory'), 0x02, 0,
    ...str('alloc'), 0x00, 0,
    ...str('dealloc'), 0x00, 1,
    ...str('eval_zed'), 0x00, 2,
    ...str('check_zed'), 0x00, 3,
    ...str('format_zed'), 0x00, 3,
  ]);
  // Body 0 (alloc): if (global.get 0) { return 0 } global.set 0 (1); return 1024 (LEB128: 0x80, 0x08)
  const b0 = [0, 0x23, 0, 0x04, 0x40, 0x41, 0, 0x0f, 0x0b, 0x41, 1, 0x24, 0, 0x41, 0x80, 0x08, 0x0b];
  // Body 1 (dealloc): global.set 0 (0)
  const b1 = [0, 0x41, 0, 0x24, 0, 0x0b];
  // Body 2 (eval_zed): unreachable
  const b2 = [0, 0x00, 0x0b];
  // Body 3 (check_zed): store '{' (123) at 2048, '}' (125) at 2049, return (2048n << 32n) | 2n
  // 2048 in signed LEB128 = 0x80, 0x10; 2049 = 0x81, 0x10
  // (2048 << 32) | 2 = 8796093022210 = 0x800_0000_0002 -> signed LEB128: 0x82, 0x80, 0x80, 0x80, 0x80, 0x80, 0x02
  const b3 = [
    0,
    0x41, 0x80, 0x10, 0x41, 0xfb, 0x00, 0x3a, 0, 0, // i32.store8 (2048, 123 '{')
    0x41, 0x81, 0x10, 0x41, 0xfd, 0x00, 0x3a, 0, 0, // i32.store8 (2049, 125 '}')
    0x42, 0x82, 0x80, 0x80, 0x80, 0x80, 0x80, 0x02, // i64.const (2048 << 32) | 2
    0x0b,
  ];
  const codeSec = sec(10, [4, b0.length, ...b0, b1.length, ...b1, b2.length, ...b2, b3.length, ...b3]);
  const wasmBytes = new Uint8Array([0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00, ...typeSec, ...funcSec, ...memSec, ...globSec, ...expSec, ...codeSec]);

  const tmpPath = path.join(os.tmpdir(), `zed_pg_leak_test_${process.pid}.wasm`);
  await fs.writeFile(tmpPath, wasmBytes);
  try {
    const compiler = await loadPlaygroundCompiler(pathToFileURL(tmpPath));
    const trapped = compiler.evaluate('trigger trap');
    assert.equal(trapped.ok, false);
    assert.equal(trapped.trapped, true);
    assert.match(trapped.error, /unreachable/i);
    assert.equal(trapped.diagnostics[0].code, 'E_WASM_TRAP');
    assert.equal(trapped.diagnostics[0].severity, 'error');
    // If `evaluate` freed `inPtr` in `finally`, `alloc` succeeds for `check`.
    const res = compiler.check('ok');
    assert.deepEqual(res, {});

    // createPlaygroundRunner also turns raw WebAssembly.RuntimeError throws into clean diagnostics.
    const throwingRunner = createPlaygroundRunner(async () => ({
      evaluate() { throw new WebAssembly.RuntimeError('unreachable'); },
      check() { return { ok: true }; },
      format() { return { ok: true }; },
    }));
    const runnerTrap = await throwingRunner.evaluate('f(n: int) -> int = 1 + f(n);');
    assert.equal(runnerTrap.ok, false);
    assert.equal(runnerTrap.trapped, true);
    assert.equal(runnerTrap.diagnostics[0].code, 'E_WASM_TRAP');
    assert.equal(isWasmTrapError(new WebAssembly.RuntimeError('unreachable')), true);
    assert.equal(formatWasmTrapDiagnostic(new WebAssembly.RuntimeError('unreachable')).diagnostics[0].code, 'E_WASM_TRAP');

    // handleWorkerMessage also turns raw WebAssembly.RuntimeError throws into structured diagnostics.
    const trapReplies = [];
    await handleWorkerMessage(
      { id: 9, op: 'evaluate', source: 'f(n: int) -> int = 1 + f(n);' },
      (payload) => trapReplies.push(payload),
      async () => ({
        evaluate() { throw new WebAssembly.RuntimeError('unreachable'); },
      }),
    );
    assert.equal(trapReplies.length, 1);
    assert.equal(trapReplies[0].ok, true);
    assert.equal(trapReplies[0].result.ok, false);
    assert.equal(trapReplies[0].result.trapped, true);
    assert.equal(trapReplies[0].result.diagnostics[0].code, 'E_WASM_TRAP');
  } finally {
    await fs.rm(tmpPath, { force: true });
  }

  // Missing format_zed or check_zed must fail ABI validation in loadPlaygroundCompiler.
  const incompleteExpSec = sec(7, [
    5,
    ...str('memory'), 0x02, 0,
    ...str('alloc'), 0x00, 0,
    ...str('dealloc'), 0x00, 1,
    ...str('eval_zed'), 0x00, 2,
    ...str('check_zed'), 0x00, 3,
  ]);
  const incompleteWasm = new Uint8Array([
    0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00,
    ...typeSec, ...funcSec, ...memSec, ...globSec, ...incompleteExpSec, ...codeSec,
  ]);
  const tmpBadPath = path.join(os.tmpdir(), `zed_pg_missing_export_${process.pid}.wasm`);
  await fs.writeFile(tmpBadPath, incompleteWasm);
  try {
    await assert.rejects(
      () => loadPlaygroundCompiler(pathToFileURL(tmpBadPath)),
      /Invalid zed_playground\.wasm ABI exports/,
    );
  } finally {
    await fs.rm(tmpBadPath, { force: true });
  }
}

// 3. Text control directives & bar/table/sparkline output widgets must parse,
//    round-trip, snap integer sliders cleanly, and escape HTML safely.
{
  const src = [
    '//@control greeting text label="Greeting"',
    '//@control count slider min=1 max=10 step=1 label="Count"',
    '//@output score bar min=0 max=100 label="Score" unit="%"',
    '//@output summary table label="Summary"',
    '//@output series sparkline label="Trend"',
    'main() -> int = { greeting = "Hello"; count = 3; count };',
  ].join('\n');
  const parsed = parseDirectives(src);
  assert.equal(parsed.controls.length, 2);
  assert.equal(parsed.controls[0].kind, 'text');
  assert.equal(decodeZedStringLiteral(parsed.controls[0].initialValue), 'Hello');
  const encoded = encodeZedStringLiteral('Hi "Zed"\\ok');
  assert.equal(encoded, '"Hi \\"Zed\\"\\\\ok"');
  assert.equal(decodeZedStringLiteral(encoded), 'Hi "Zed"\\ok');
  assert.equal(encodeZedStringLiteral('${label}'), '"\\${label}"');
  assert.equal(decodeZedStringLiteral('"\\u{1F680}\\0\\$"'), '🚀\0$');
  const updated = writeBindingValue(parsed.visibleCode, 'greeting', encoded);
  assert.ok(updated.includes(`greeting = ${encoded};`));
  assert.equal(snapNumericLiteral(4.6, parsed.controls[1]), '5');

  const barHtml = renderSingleOutputWidget(parsed.outputs[0], { surface: '75', number: 75 }, '');
  assert.ok(barHtml.includes('role="meter"') && barHtml.includes('width:75.0%'));

  const tableHtml = renderSingleOutputWidget(
    parsed.outputs[1],
    { surface: '{ user = "<script>", score = 95 }' },
    '',
  );
  assert.ok(tableHtml.includes('<table class="out-table">'));
  assert.ok(!tableHtml.includes('<script>'));
  assert.ok(tableHtml.includes('&lt;script&gt;'));

  const sparkHtml = renderSingleOutputWidget(
    parsed.outputs[2],
    { surface: '[2, 5, 3, 9, 7]' },
    '',
  );
  assert.ok(sparkHtml.includes('<svg class="out-sparkline"') && sparkHtml.includes('<polyline'));
}


// 4. Hover inspector must reset overTooltip on hide() (e.g. toggling Show values while
//    the cursor is over the tooltip), so tooltips never get stuck open afterward.
{
  const makeEl = (tag) => {
    const listeners = new Map();
    const classes = new Set();
    const attrs = new Map();
    const el = {
      tagName: tag.toUpperCase(),
      hidden: false,
      style: {},
      children: [],
      isConnected: true,
      _html: '',
      get innerHTML() { return this._html; },
      set innerHTML(v) { this._html = String(v); },
      classList: {
        add: (c) => classes.add(c),
        remove: (c) => classes.delete(c),
        contains: (c) => classes.has(c),
      },
      setAttribute: (k, v) => attrs.set(k, String(v)),
      getAttribute: (k) => attrs.get(k) ?? null,
      addEventListener: (ev, fn, opts) => {
        if (!listeners.has(ev)) listeners.set(ev, []);
        listeners.get(ev).push(fn);
        opts?.signal?.addEventListener('abort', () => {
          listeners.set(ev, listeners.get(ev).filter((listener) => listener !== fn));
        }, { once: true });
      },
      dispatch: (ev, payload = {}) => {
        for (const fn of listeners.get(ev) || []) fn(payload);
      },
      appendChild: (c) => { el.children.push(c); return c; },
      remove: () => { el.isConnected = false; },
      contains: (c) => c === el || el.children.includes(c),
      querySelectorAll: (sel) => (sel.includes('sym-inspectable') ? el.children : []),
      getBoundingClientRect: () => ({ left: 10, right: 60, top: 10, bottom: 30, width: 50, height: 20 }),
      closest: () => null,
    };
    return el;
  };

  const doc = {
    body: makeEl('body'),
    defaultView: { innerWidth: 1024, innerHeight: 768 },
    createElement: (tag) => makeEl(tag),
    querySelectorAll: () => [],
  };
  const container = makeEl('div');
  container.ownerDocument = doc;
  const preEl = makeEl('pre');
  const symSpan = makeEl('span');
  symSpan.setAttribute('data-sym-idx', '0');
  symSpan.closest = (sel) => (sel.includes('sym-inspectable') ? symSpan : null);
  preEl.appendChild(symSpan);
  container.appendChild(preEl);

  const syms = [{ name: 'speed', kind: 'binding', type: 'f64', units: 'm s^-1', value: '10.0' }];
  let showVals = false;
  const hover = attachHoverInspector(container, {
    preEl,
    getSymbols: () => syms,
    isShowValues: () => showVals,
  });

  // Hover symbol -> tooltip becomes visible
  container.dispatch('mousemove', { target: symSpan, clientX: 20, clientY: 20 });
  assert.equal(hover.isVisible(), true);
  // Move cursor onto tooltip -> overTooltip = true
  hover.tooltipEl.dispatch('mouseenter');
  // Toggle Show values -> hides tooltip and must reset overTooltip
  showVals = true;
  hover.setShowValues(true);
  assert.equal(hover.isVisible(), false);
  // Toggle Show values back off -> hover symbol -> move to empty space -> must hide cleanly
  showVals = false;
  hover.setShowValues(false);
  container.dispatch('mousemove', { target: symSpan, clientX: 20, clientY: 20 });
  assert.equal(hover.isVisible(), true);
  container.dispatch('mousemove', { target: container, clientX: 500, clientY: 500 });
  assert.equal(hover.isVisible(), false, 'tooltip must not stay stuck open after overTooltip reset');
  hover.destroy();
  container.dispatch('mousemove', { target: symSpan, clientX: 20, clientY: 20 });
  assert.equal(hover.isVisible(), false, 'destroyed inspector must ignore further pointer events');
}

// 5. Read-only unfolded "Show values" view (landing showcase) must ignore line clicks
//    and never convert lines into dead <input> fields or clear inspection state.
{
  let startEditCalled = false;
  const container = {
    _html: '',
    get innerHTML() { return this._html; },
    set innerHTML(v) { this._html = String(v); },
    classList: {
      classes: new Set(),
      add(c) { this.classes.add(c); },
      contains(c) { return this.classes.has(c); },
    },
    querySelector: () => { startEditCalled = true; return null; },
    querySelectorAll: () => [],
  };
  const view = renderUnfoldedLinesView(container, {
    source: 'x = 10;\nx + 5',
    symbols: [{ name: 'x', kind: 'binding', type: 'int', value: '10', line: 1, start: 0, end: 1 }],
    lines: [{ line: 1, entries: [{ name: 'x', kind: 'binding', type: 'int', value: '10' }] }],
    readOnly: true,
  });
  assert.equal(container.classList.contains('zed-unfolded-readonly'), true);
  container.onclick({
    target: { closest: () => ({ getAttribute: () => '1' }), classList: { contains: () => false } },
  });
  view.focus();
  assert.equal(startEditCalled, false, 'readOnly unfolded view must not start inline editing on click or focus');
}

// Enter replaces the selected text in the unfolded editor, preserving indentation.
{
  let input;
  const cell = { appendChild(el) { input = el; } };
  const container = {
    querySelector: () => cell,
    ownerDocument: {
      createElement: () => ({
        setAttribute() {}, focus() {},
        addEventListener(type, fn) { this[type] = fn; },
      }),
    },
  };
  const view = renderUnfoldedLinesView(container, { source: '  old value', onChange() {} });
  view.focus();
  input.selectionStart = 2;
  input.selectionEnd = 6;
  input.keydown({ key: 'Enter', preventDefault() {} });
  assert.equal(view.getSource(), '  \n  value');
}

// Returning to a cached showcase tab must invalidate the inspection of the previous tab.
{
  const oldDocument = globalThis.document;
  const keys = new Map();
  const tabs = { querySelectorAll: () => [], addEventListener: (type, fn) => keys.set(type, fn) };
  const code = {};
  const panel = {
    setAttribute() {},
    querySelector: (selector) => selector === '[data-showcase-code]' ? code : null,
  };
  globalThis.document = { getElementById: (id) => id === 'showcase-tabs' ? tabs : panel };
  try {
    const pending = [];
    initLandingShowcase(() => ({
      evaluate: () => new Promise((resolve) => pending.push(resolve)),
    }));
    pending.shift()({ ok: true });
    await Promise.resolve();
    const firstTab = code.innerHTML;
    keys.get('keydown')({ key: 'ArrowRight', preventDefault() {} });
    keys.get('keydown')({ key: 'Home', preventDefault() {} });
    pending.shift()({ ok: true });
    await Promise.resolve();
    assert.equal(code.innerHTML, firstTab);
  } finally {
    if (oldDocument === undefined) delete globalThis.document;
    else globalThis.document = oldDocument;
  }
}

// 6. D1: Shared playground WASM validator checks memory + all 5 functions with exact kinds
//    and performs a format + check + evaluate round-trip (design-doc hygiene runs separately
//    in runtime/test_design_hygiene.mjs so JS/widget regressions never die early on doc length).
{
  const realWasmUrl = pathToFileURL(path.join(siteRoot, 'wasm/zed_playground.wasm'));
  const summary = await validatePlaygroundWasmArtifact(realWasmUrl);
  assert.equal(summary.ok, true);
  assert.deepEqual(summary.exports, Object.keys(REQUIRED_PLAYGROUND_EXPORTS));
  assert.equal(summary.value, '3');

  // Negative D1 check: exporting eval_zed as a global (wrong export kind) must fail closed.
  const sec = (id, payload) => [id, payload.length, ...payload];
  const str = (s) => [s.length, ...Array.from(s, (c) => c.charCodeAt(0))];
  const typeSec = sec(1, [
    3,
    0x60, 1, 0x7f, 1, 0x7f,
    0x60, 2, 0x7f, 0x7f, 0,
    0x60, 2, 0x7f, 0x7f, 1, 0x7e,
  ]);
  const funcSec = sec(3, [4, 0, 1, 2, 2]);
  const memSec = sec(5, [1, 0, 1]);
  const globSec = sec(6, [1, 0x7f, 0, 0x41, 0, 0x0b]);
  const wrongKindExpSec = sec(7, [
    6,
    ...str('memory'), 0x02, 0,
    ...str('alloc'), 0x00, 0,
    ...str('dealloc'), 0x00, 1,
    ...str('eval_zed'), 0x03, 0, // WRONG KIND: global (0x03) instead of function (0x00)
    ...str('check_zed'), 0x00, 2,
    ...str('format_zed'), 0x00, 3,
  ]);
  const b0 = [0, 0x41, 0, 0x0b];
  const b1 = [0, 0x0b];
  const b2 = [0, 0x42, 0, 0x0b];
  const codeSec = sec(10, [4, b0.length, ...b0, b1.length, ...b1, b2.length, ...b2, b2.length, ...b2]);
  const wrongKindBytes = new Uint8Array([
    0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00,
    ...typeSec, ...funcSec, ...memSec, ...globSec, ...wrongKindExpSec, ...codeSec,
  ]);
  const wrongKindMod = new WebAssembly.Module(wrongKindBytes);
  assert.throws(
    () => validatePlaygroundWasmModule(wrongKindMod),
    /Invalid zed_playground\.wasm ABI exports.*"eval_zed" expected function, got global/,
  );
  const tmpWrongKind = path.join(os.tmpdir(), `zed_pg_wrong_kind_${process.pid}.wasm`);
  await fs.writeFile(tmpWrongKind, wrongKindBytes);
  try {
    await assert.rejects(
      () => validatePlaygroundWasmArtifact(pathToFileURL(tmpWrongKind)),
      /Invalid zed_playground\.wasm ABI exports/,
    );
  } finally {
    await fs.rm(tmpWrongKind, { force: true });
  }
}

// 7. renderTableWidget must split Zed record surfaces (`key: val`) and ignore
//    separators inside quoted string values while escaping HTML safely.
{
  const spec = { name: 'stats', display: 'table', label: 'Stats', unit: '' };
  const recHtml = renderSingleOutputWidget(
    spec,
    { surface: '{ count: 5, msg: "a -> b: c", xss: "<img src=x>" }' },
    '',
  );
  assert.ok(recHtml.includes('<th>count</th><td>5</td>'), 'record field must split on top-level colon');
  assert.ok(
    recHtml.includes('<th>msg</th><td>&quot;a -&gt; b: c&quot;</td>'),
    'must not split on -> inside quoted string',
  );
  assert.ok(!recHtml.includes('<th>item</th>'), 'record fields must not fall back to item');
  assert.ok(!recHtml.includes('<img '), 'HTML tags in record values must be escaped');

  const cardHtml = renderInspectorCard({
    name: "acc'",
    kind: 'loopVar',
    type: "int' <script>",
    value: "'ok'",
  });
  assert.ok(cardHtml.includes('&#39;'), 'inspector card must escape single quotes');
  assert.ok(!cardHtml.includes('<script>'), 'inspector card must escape script tags');
}

// 8. benchmarks.html and landing.js static security & eager-loading checks.
{
  const benchHtml = await fs.readFile(path.join(siteRoot, 'benchmarks.html'), 'utf8');
  assert.ok(
    !/<img[^>]*id="lightbox-img"[^>]*\bsrc=""/i.test(benchHtml),
    'lightbox-img must not have empty src="" attribute',
  );
  assert.ok(
    /<img[^>]*id="scaling-chart-img"[^>]*loading="eager"/i.test(benchHtml),
    'hidden scaling-chart-img must use loading="eager" so browsers actually fetch it',
  );
  assert.ok(
    /<script\s+src="benchmarks\.js"\s+defer><\/script>/i.test(benchHtml),
    'benchmarks.html must load external benchmarks.js',
  );
  const benchJs = await fs.readFile(path.join(siteRoot, 'benchmarks.js'), 'utf8');
  assert.ok(benchJs.includes('escapeHtml(b.title)'), 'benchmarks.js must escape card titles');

  const landingJs = await fs.readFile(path.join(siteRoot, 'landing.js'), 'utf8');
  assert.ok(landingJs.includes('escapeHtml(ex.tab)'), 'landing.js must escape showcase tab labels');
}

// 9. Syntax highlighter parity with `zed/selfhost/syntax/token.zed` & `zed.tmLanguage.json`.
{
  const reserved = [
    'as', 'asc', 'break', 'desc', 'div', 'else', 'emit', 'false', 'for', 'grammar',
    'if', 'import', 'in', 'initial', 'interface', 'into', 'is', 'law', 'local',
    'loop', 'match', 'matching', 'mod', 'not', 'proof', 'return', 'struct', 'test',
    'this', 'true', 'type', 'unordered', 'until', 'while', 'with', 'without',
  ];
  for (const kw of reserved) {
    assert.ok(
      highlightZed(kw).includes(`<span class="tok-kw">${kw}</span>`),
      `highlightZed must highlight reserved keyword '${kw}'`,
    );
  }
  assert.ok(!highlightZed('pub').includes('tok-kw'), "'pub' is not a Zed keyword");
  for (const num of ['0b1010_01', '0o755', '0xDEAD_BEEFu32', '1.5f8e4m3fnuz', '2.0bf16', '3r']) {
    assert.ok(
      highlightZed(num).includes(`<span class="tok-num">${num}</span>`),
      `highlightZed must highlight numeric literal '${num}'`,
    );
  }
  for (const ty of ['char32', 'f8e8m0', 't1_58', 'i7', 'u24', 'i128', 'Never']) {
    assert.ok(
      highlightZed(ty).includes(`<span class="tok-type">${ty}</span>`),
      `highlightZed must highlight type '${ty}'`,
    );
  }
  assert.ok(highlightZed('//> probe').includes('tok-watch'), 'watch probe must highlight as tok-watch');
  assert.equal(
    highlightZed('/* outer /* inner */ outer */'),
    '<span class="tok-comment">/* outer /* inner */ outer */</span>',
    'nested block comments must highlight as a single comment span',
  );
  assert.ok(highlightZed('a ~plus~ b').includes('<span class="tok-op">~plus~</span>'));
  assert.ok(highlightZed('"""multi\nline"""').includes('tok-string'));
  assert.ok(highlightZed('a ++ b').includes('<span class="tok-op">++</span>'));
  assert.ok(highlightZed('@dense [bool]').includes('<span class="tok-ann">@dense</span>'));
  for (const h of ['complex', 'Complex', 'quat', 'Quat', 'quaternion', 'oct', 'Oct', 'octonion', 'f4']) {
    assert.ok(
      highlightZed(`${h}(f64)`).includes(`<span class="tok-type">${h}</span>`),
      `highlightZed must highlight Option A / Hurwitz type '${h}'`,
    );
  }
  assert.equal(highlightZed("s\n    .replace()"), 's\n    .<span class="tok-fn">replace</span>()');
  assert.ok(highlightZed(".acc' = .acc + 1;").includes('<span class="tok-primed">.acc\'</span>'));
  assert.equal(highlightZed("s\n    .replace()"), 's\n    .<span class="tok-fn">replace</span>()');
  assert.ok(highlightZed(".acc' = .acc + 1;").includes('<span class="tok-dotfield">.acc</span>'));
  assert.ok(highlightZed('xs >< (+)').includes('<span class="tok-op">&gt;&lt;</span>'));
  assert.ok(highlightZed('x |> f').includes('<span class="tok-op">|&gt;</span>'));
}


// 10. W1: Playground Web Worker off-thread evaluation, 2s hang timeout, clean
//     worker terminate & recreate on timeout/trap, slider debounce + in-flight
//     coalescing, and Node/no-Worker graceful fallback.
{
  assert.equal(PLAYGROUND_TIMEOUT_MS, 2000);
  assert.equal(CONTROL_DEBOUNCE_MS, 50);
  assert.equal(
    PLAYGROUND_TIMEOUT_MESSAGE,
    'Evaluation timed out (> 2s) — check for non-terminating recursion',
  );

  // Direct worker message handler backed by real zed_playground.wasm
  const replies = [];
  await handleWorkerMessage(
    { id: 1, op: 'evaluate', source: '.x = 20 + 22;\n' },
    (msg) => replies.push(msg),
  );
  assert.equal(replies.length, 1);
  assert.equal(replies[0].ok, true);
  assert.equal(replies[0].result.ok, true);
  assert.equal(replies[0].result.fields.x.surface, '42');

  // Watchdog timeout terminates hung worker and recreates a fresh worker cleanly;
  // WASM trap also disposes the worker and returns a structured diagnostic.
  let created = 0;
  let terminated = 0;
  const runner = createWorkerPlaygroundRunner({
    timeoutMs: 40,
    moduleLoader: async () => ({ __mockModule: true }),
    workerFactory() {
      created += 1;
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
          if (msg.source.includes('f(n + 1)')) {
            // Simulate non-terminating recursion (never replies)
            return;
          }
          if (msg.source.includes('1 + f(n)')) {
            setTimeout(() => {
              for (const fn of listeners.get('message') || []) {
                fn({
                  data: {
                    id: msg.id,
                    ok: true,
                    result: formatWasmTrapDiagnostic(new WebAssembly.RuntimeError('unreachable')),
                  },
                });
              }
            }, 5);
            return;
          }
          setTimeout(() => {
            for (const fn of listeners.get('message') || []) {
              fn({ data: { id: msg.id, ok: true, result: { ok: true, value: '42' } } });
            }
          }, 5);
        },
        terminate() {
          terminated += 1;
        },
      };
    },
  });

  const hung = await runner.evaluate('f(n: int) -> int = f(n + 1); .x = f(0);');
  assert.equal(hung.ok, false);
  assert.equal(hung.timedOut, true);
  assert.equal(hung.error, PLAYGROUND_TIMEOUT_MESSAGE);
  assert.equal(hung.diagnostics[0].code, 'E_TIMEOUT');
  assert.equal(hung.diagnostics[0].message, PLAYGROUND_TIMEOUT_MESSAGE);
  assert.equal(created, 1);
  assert.equal(terminated, 1);

  const trapped = await runner.evaluate('f(n: int) -> int = 1 + f(n); .x = f(0);');
  assert.equal(trapped.ok, false);
  assert.equal(trapped.trapped, true);
  assert.equal(trapped.diagnostics[0].code, 'E_WASM_TRAP');
  assert.equal(created, 2, 'must recreate worker after timeout');
  assert.equal(terminated, 2, 'must dispose worker after WASM trap for clean recovery');

  const recovered = await runner.evaluate('.x = 42;');
  assert.equal(recovered.ok, true);
  assert.equal(recovered.value, '42');
  assert.equal(created, 3, 'must recreate a fresh worker after trap');
  runner.terminate();

  // Slider debounce (~50ms) + single in-flight coalescing prevents unbounded worker backlogs.
  const seenSources = [];
  const coalesced = createCoalescedEvaluator(
    async (src) => {
      seenSources.push(src);
      await new Promise((r) => setTimeout(r, 25));
    },
    { debounceMs: 15 },
  );
  // Rapid burst of 10 slider moves must coalesce into a single debounced eval of the latest value.
  for (let k = 1; k <= 10; k += 1) {
    coalesced.schedule(`n = ${k};`);
  }
  await new Promise((r) => setTimeout(r, 20));
  // While `n = 10;` is in-flight, push 5 more immediate updates -> only the latest (`n = 15;`) runs next.
  for (let k = 11; k <= 15; k += 1) {
    coalesced.schedule(`n = ${k};`, { immediate: true });
  }
  await new Promise((r) => setTimeout(r, 80));
  assert.deepEqual(seenSources, ['n = 10;', 'n = 15;'], 'slider burst must debounce and coalesce in-flight updates');
  coalesced.cancel();

  // Graceful fallback when global Worker is unavailable (Node tests)
  const fallbackRunner = createWorkerPlaygroundRunner();
  const fallbackRes = await fallbackRunner.evaluate('.x = 6 * 7;\n');
  assert.equal(fallbackRes.ok, true);
  assert.equal(fallbackRes.fields.x.surface, '42');
}

// 11. W3: Tokenizer-based directive binding read/write skips comments & strings.
{
  const withSemicolonInStr = 'name = "a; b";\n.out = name;\n';
  assert.equal(readBindingValue(withSemicolonInStr, 'name'), '"a; b"');
  const editedStr = writeBindingValue(withSemicolonInStr, 'name', '"Zoe"');
  assert.equal(editedStr, 'name = "Zoe";\n.out = name;\n');

  const withEscapedQuote = 'name = "a\\" ; b";\n';
  assert.equal(readBindingValue(withEscapedQuote, 'name'), '"a\\" ; b"');
  assert.equal(writeBindingValue(withEscapedQuote, 'name', '"clean"'), 'name = "clean";\n');

  const withLineComment = '// n = 5; default\nn = 5;\n';
  assert.equal(readBindingValue(withLineComment, 'n'), '5');
  assert.equal(writeBindingValue(withLineComment, 'n', '42'), '// n = 5; default\nn = 42;\n');

  const withNestedBlockComment = '/* n = 5; /* n = 6; */ n = 7; */\n.n = 10;\n';
  assert.equal(readBindingValue(withNestedBlockComment, 'n'), '10');
  assert.equal(
    writeBindingValue(withNestedBlockComment, 'n', '99'),
    '/* n = 5; /* n = 6; */ n = 7; */\n.n = 99;\n',
  );

  const withFakeInString = 'msg = "n = 5;";\nn = 10;\n';
  assert.equal(readBindingValue(withFakeInString, 'n'), '10');
  assert.equal(writeBindingValue(withFakeInString, 'n', '12'), 'msg = "n = 5;";\nn = 12;\n');

  const withInlineComments = 'n = /* lead */ 5 /* trail */;\n';
  assert.equal(readBindingValue(withInlineComments, 'n'), '5');
  assert.equal(
    writeBindingValue(withInlineComments, 'n', '8'),
    'n = /* lead */ 8 /* trail */;\n',
  );

  const withPrimedAndMember = "n' = n + 1;\nok = n == 5;\nobj.n = 1;\ntag = #n;\nn = 2;\n";
  assert.equal(readBindingValue(withPrimedAndMember, 'n'), '2');
  assert.equal(
    writeBindingValue(withPrimedAndMember, 'n', '8'),
    "n' = n + 1;\nok = n == 5;\nobj.n = 1;\ntag = #n;\nn = 8;\n",
  );

  // W3 remaining case: brace-nesting depth tracking so `with { n = 1; }` or any
  // nested `{ n = 1; }` never shadows top-level `.n = 5;` (depth 0).
  const withRecordUpdate = 'q = p with { n = 1; }; .n = 5;';
  assert.equal(readBindingValue(withRecordUpdate, 'n'), '5', 'W3: must read top-level .n = 5, not n = 1 inside with { ... }');
  assert.equal(
    writeBindingValue(withRecordUpdate, 'n', '9'),
    'q = p with { n = 1; }; .n = 9;',
    'W3: must edit top-level .n = 5, never n = 1 inside with { ... }',
  );
  const withNestedBlockBeforeTop = 'helper() -> int = { n = 1; n };\n.n = 5;\n';
  assert.equal(readBindingValue(withNestedBlockBeforeTop, 'n'), '5', 'W3: top-level depth-0 binding must beat nested block binding');
  assert.equal(
    writeBindingValue(withNestedBlockBeforeTop, 'n', '42'),
    'helper() -> int = { n = 1; n };\n.n = 42;\n',
  );
  const onlyWithUpdate = 'q = p with { n = 1; };';
  assert.equal(readBindingValue(onlyWithUpdate, 'n'), null, 'W3: record-update field inside with { ... } is not a binding');
  assert.equal(writeBindingValue(onlyWithUpdate, 'n', '9'), onlyWithUpdate);
}

// 12. W4: snapNumericLiteral clamps to [min, lastValidStep <= max] and derives
//     decimal precision from both min and step including scientific notation.
{
  assert.equal(snapNumericLiteral(11, { min: 0, max: 11, step: 3 }), '9');
  assert.equal(snapNumericLiteral(100, { min: 0, max: 11, step: 3 }), '9');
  assert.equal(snapNumericLiteral(-5, { min: 0, max: 11, step: 3 }), '0');
  assert.equal(snapNumericLiteral(0.5, { min: 0, max: 1, step: 1e-7 }), '0.5000000');
  assert.equal(snapNumericLiteral(3e-7, { min: 0, max: 1e-6, step: 1e-7 }), '0.0000003');
  assert.equal(snapNumericLiteral(2.5e-6, { min: 0, max: 1e-5, step: 2.5e-6 }), '0.0000025');
  assert.equal(snapNumericLiteral(1.25, { min: 0.25, max: 5.25, step: 1 }), '1.25');
  assert.equal(snapNumericLiteral(0.3, { min: 0, max: 0.3, step: 0.1 }), '0.3');
  assert.equal(snapNumericLiteral('1_000', { min: 0, max: 2000, step: 100 }), '1000');
  assert.equal(snapNumericLiteral(1e-6, { min: 0, max: 1e-6, step: 3e-7 }), '0.0000009');
  assert.equal(snapNumericLiteral(-0, { min: -1, max: 1, step: 1 }), '0');
}

// 13. W5: renderDbspWaveSvg must report live row count accounting for -1 retractions.
{
  const wave0 = renderDbspWaveSvg({ waveIndex: 0 });
  assert.ok(wave0.includes('Total: 1 row'), 'wave 0 must show Total: 1 row');
  const wave5 = renderDbspWaveSvg({ waveIndex: 5 });
  assert.ok(wave5.includes('+1 (&quot;k5&quot;)'), 'wave 5 must insert k5');
  assert.ok(wave5.includes('-1 (&quot;k4&quot;)'), 'wave 5 must retract k4');
  assert.ok(wave5.includes('Total: 1 row'), 'wave 5 must show Total: 1 row after retraction');
  assert.ok(!wave5.includes('Total: 6 rows'), 'wave 5 must not ignore retractions');
}

// 14. W6: renderSparklineWidget parses real signed/multi-digit/float/scientific
//     numbers (not individual digits), supports structured arrays, ignores
//     identifier digits, and badge tones classify atoms accurately.
{
  const spec = { name: 'series', display: 'sparkline', label: 'Series', unit: '' };
  assert.deepEqual(extractSparklineNumbers('[-12.5, -3, 0, 4.25, 100]'), [-12.5, -3, 0, 4.25, 100]);
  assert.deepEqual(extractSparklineNumbers('[1_000, 2_500.5, -3_000]'), [1000, 2500.5, -3000]);
  assert.deepEqual(extractSparklineNumbers('[1.5e-7, 2.5e-7, 4.0e-7]'), [1.5e-7, 2.5e-7, 4e-7]);
  assert.deepEqual(extractSparklineNumbers('{ x1: 5 }'), [5]);
  assert.deepEqual(extractSparklineNumbers('{ x1: 5, x2: 10, x3: 15 }'), [5, 10, 15]);
  assert.deepEqual(
    extractSparklineNumbers('ignored 999', { values: [10, 20, 30] }),
    [10, 20, 30],
  );

  const negHtml = renderSparklineWidget('Temp', '[-12.5, 0, 15.75]', '');
  assert.ok(negHtml.includes('-12.5..15.75'), 'negative/decimal sparkline range must be preserved');
  assert.ok(negHtml.includes('<svg class="out-sparkline"'));

  const structuredHtml = renderSingleOutputWidget(
    spec,
    { surface: 'ignored 999', values: [10, 20, 30] },
    '',
  );
  assert.ok(structuredHtml.includes('10..30'), 'structured numeric array must drive sparkline range');

  const sciHtml = renderSingleOutputWidget(spec, { surface: '[1.5e-7, 2.5e-7]' }, '');
  assert.ok(sciHtml.includes('1.5e-7..2.5e-7'), 'scientific notation must stay a single number');
  assert.ok(!sciHtml.includes('>-7..'), 'exponent must not be parsed as separate negative number');

  const identHtml = renderSingleOutputWidget(spec, { surface: '{ x1: 5 }' }, '');
  assert.ok(
    !identHtml.includes('<svg class="out-sparkline"'),
    'single field { x1: 5 } must not turn identifier digit 1 into a 2-point sparkline',
  );

  // Badge tones: #ok -> tone-ok, failure atoms (including #rejected and any
  // non-positive atom in a `Value | #atom` failure union) -> tone-warn,
  // ordinary symbolic atoms -> tone-info.
  const badgeSpec = { name: 'status', display: 'badge', label: 'Status', unit: '' };
  assert.ok(renderSingleOutputWidget(badgeSpec, { surface: '#ok' }, '').includes('tone-ok'));
  assert.ok(renderSingleOutputWidget(badgeSpec, { surface: '#divByZero' }, '').includes('tone-warn'));
  assert.ok(renderSingleOutputWidget(badgeSpec, { surface: '#noSuchSlot' }, '').includes('tone-warn'));
  assert.ok(renderSingleOutputWidget(badgeSpec, { surface: '#rejected' }, '').includes('tone-warn'), 'W6: #rejected must render as failure badge');
  assert.ok(renderSingleOutputWidget(badgeSpec, { surface: '#customFailed' }, '').includes('tone-warn'), 'W6: *Failed atom must render as failure badge');
  assert.ok(renderSingleOutputWidget(badgeSpec, { surface: '#north' }, '').includes('tone-info'));
  assert.ok(!renderSingleOutputWidget(badgeSpec, { surface: '#north' }, '').includes('tone-warn'));

  // W6: renderOutputPanel uses inferred union type from compiler symbols so ANY
  // failure atom (e.g. `int | #teapot`) renders as tone-warn without fixed prefix lists,
  // while pure atom enums (`#north | #south`) stay tone-info.
  const panelHost = { innerHTML: '' };
  renderOutputPanel(
    panelHost,
    {
      ok: true,
      fields: { status: { surface: '#teapot', kind: 'atom' } },
      symbols: [{ name: 'status', kind: 'binding', type: 'int | #teapot', value: '#teapot' }],
      stdout: '',
    },
    [badgeSpec],
  );
  assert.ok(
    panelHost.innerHTML.includes('tone-warn'),
    `W6: atom in Value | #atom failure union must render tone-warn, got: ${panelHost.innerHTML}`,
  );
  renderOutputPanel(
    panelHost,
    {
      ok: true,
      fields: { status: { surface: '#north', kind: 'atom' } },
      symbols: [{ name: 'status', kind: 'binding', type: '#north | #south', value: '#north' }],
      stdout: '',
    },
    [badgeSpec],
  );
  assert.ok(
    panelHost.innerHTML.includes('tone-info') && !panelHost.innerHTML.includes('tone-warn'),
    `W6: pure atom enum must render tone-info, got: ${panelHost.innerHTML}`,
  );

  // W3/W6 residual: isFailureUnionAtom must distinguish optional `#none` (and similar
  // neutral option sentinels) from genuine failure atoms (`#outOfBounds`, `#divByZero`,
  // `#notFound`, `#err`, `#invalid`, etc.).
  assert.equal(isOptionalAtom('#none'), true);
  assert.equal(isOptionalAtom('#nil'), true);
  assert.equal(isOptionalAtom('#nothing'), true);
  assert.equal(isOptionalAtom('#outOfBounds'), false);

  assert.equal(
    isFailureUnionAtom('#none', 'int | #none'),
    false,
    'W3-residual: #none in int | #none must NOT be treated as a failure atom',
  );
  assert.equal(
    isFailureUnionAtom('#none', 'Utf8String | #none'),
    false,
    'W3-residual: #none in Utf8String | #none must NOT be treated as a failure atom',
  );
  assert.equal(
    isFailureUnionAtom('#none', 'int | #none | #outOfBounds'),
    false,
    'W3-residual: #none in mixed optional+failure union must NOT be treated as a failure atom',
  );
  assert.equal(isFailureUnionAtom('#nil', 'int | #nil'), false);
  assert.equal(isFailureUnionAtom('#null', 'int | #null'), false);
  assert.equal(isFailureUnionAtom('#absent', 'int | #absent'), false);
  assert.equal(isFailureUnionAtom('#pending', 'int | #pending'), false);
  assert.equal(isFailureUnionAtom('#ok', 'int | #ok'), false);
  assert.equal(isFailureUnionAtom('#north', 'int | #err'), false, 'atom not present in union must not match');

  assert.equal(isFailureUnionAtom('#outOfBounds', 'int | #outOfBounds'), true);
  assert.equal(isFailureUnionAtom('#outOfBounds', 'int | #none | #outOfBounds'), true);
  assert.equal(isFailureUnionAtom('#divByZero', 'int | #divByZero'), true);
  assert.equal(isFailureUnionAtom('#notFound', 'Utf8String | #notFound'), true);
  assert.equal(isFailureUnionAtom('#err', 'int | #err'), true);
  assert.equal(isFailureUnionAtom('#err("boom")', 'int | #err(Utf8String)'), true);
  assert.equal(isFailureUnionAtom('#invalid', 'int | #invalid'), true);
  assert.equal(isFailureUnionAtom('#teapot', 'int | #teapot'), true);

  // W6 residual: `#empty` is a failure atom in the Zed compiler (`lower_display_s53.zed`),
  // NOT a neutral option sentinel like `#none`.
  assert.equal(isOptionalAtom('#empty'), false, 'W6: #empty must NOT be classified as a neutral optional atom');
  assert.equal(isFailureAtom('#empty'), true, 'W6: #empty must be classified as a failure atom');
  assert.equal(isFailureUnionAtom('#empty', 'int | #empty'), true, 'W6: #empty in int | #empty is a failure');
  assert.equal(
    isFailureUnionAtom('#empty', 'int | #empty | #outOfBounds'),
    true,
    'W6: #empty in int | #empty | #outOfBounds is a failure',
  );
  assert.ok(
    renderSingleOutputWidget(badgeSpec, { surface: '#empty' }, '').includes('tone-warn'),
    'W6: standalone #empty badge must render tone-warn',
  );

  renderOutputPanel(
    panelHost,
    {
      ok: true,
      fields: { status: { surface: '#empty', kind: 'atom' } },
      symbols: [{ name: 'status', kind: 'binding', type: 'int | #empty | #outOfBounds', value: '#empty' }],
      stdout: '',
    },
    [badgeSpec],
  );
  assert.ok(
    panelHost.innerHTML.includes('tone-warn') && !panelHost.innerHTML.includes('tone-info'),
    `W6: #empty in int | #empty | #outOfBounds must render tone-warn, got: ${panelHost.innerHTML}`,
  );

  // W6/W1 check-abort hygiene: app.js must pass `{ signal, terminateOnAbort: true }` to playground.check.
  const appSource = await fs.readFile(path.join(siteRoot, 'app.js'), 'utf8');
  assert.match(
    appSource,
    /playground\.check\s*\(\s*sourceCode\s*,\s*\{\s*signal\s*,\s*terminateOnAbort:\s*true\s*\}\s*\)/,
    'W6: app.js must pass { signal, terminateOnAbort: true } to playground.check',
  );

  renderOutputPanel(
    panelHost,
    {
      ok: true,
      fields: { status: { surface: '#none', kind: 'atom' } },
      symbols: [{ name: 'status', kind: 'binding', type: 'int | #none', value: '#none' }],
      stdout: '',
    },
    [badgeSpec],
  );
  assert.ok(
    panelHost.innerHTML.includes('tone-info') && !panelHost.innerHTML.includes('tone-warn'),
    `W3-residual: #none in int | #none must render tone-info (never tone-warn), got: ${panelHost.innerHTML}`,
  );
  renderOutputPanel(
    panelHost,
    {
      ok: true,
      fields: { status: { surface: '#none', kind: 'atom' } },
      symbols: [{ name: 'status', kind: 'binding', type: 'int | #none | #outOfBounds', value: '#none' }],
      stdout: '',
    },
    [badgeSpec],
  );
  assert.ok(
    panelHost.innerHTML.includes('tone-info') && !panelHost.innerHTML.includes('tone-warn'),
    `W3-residual: #none in int | #none | #outOfBounds must render tone-info, got: ${panelHost.innerHTML}`,
  );
  renderOutputPanel(
    panelHost,
    {
      ok: true,
      fields: { status: { surface: '#outOfBounds', kind: 'atom' } },
      symbols: [{ name: 'status', kind: 'binding', type: 'int | #none | #outOfBounds', value: '#outOfBounds' }],
      stdout: '',
    },
    [badgeSpec],
  );
  assert.ok(
    panelHost.innerHTML.includes('tone-warn'),
    `W3-residual: #outOfBounds in int | #none | #outOfBounds must render tone-warn, got: ${panelHost.innerHTML}`,
  );
}

// 15. W7 + W9: app.js attaches handlers first, loads lessons lazily on demand,
//     logs a warning and renders fallback on missing lesson, reports unknown hash,
//     persists theme choice in localStorage, and uses valid semantic nav/tab ARIA.
{
  const makeMockEl = (id = '', docRef = null) => {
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
      scrollHeight: 120,
      scrollTop: 0,
      scrollLeft: 0,
      children: [],
      isConnected: true,
      attrs,
      classes,
      focused: false,
      get ownerDocument() { return docRef || globalThis.document; },
      focus() { this.focused = true; },
      remove() { this.isConnected = false; },
      contains(other) { return other === this || this.children.includes(other); },
      getBoundingClientRect() { return { left: 0, top: 0, right: 100, bottom: 20, width: 100, height: 20 }; },
      closest() { return null; },
      classList: {
        add: (c) => classes.add(c),
        remove: (c) => classes.delete(c),
        toggle: (c, force) => {
          if (force === undefined) {
            if (classes.has(c)) { classes.delete(c); return false; }
            classes.add(c); return true;
          }
          if (force) classes.add(c); else classes.delete(c);
          return Boolean(force);
        },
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
      querySelector(sel) {
        if (!queryCache.has(sel)) {
          const child = makeMockEl(sel, docRef);
          queryCache.set(sel, child);
          this.children.push(child);
        }
        return queryCache.get(sel);
      },
      querySelectorAll: () => [],
      appendChild: (c) => { el.children.push(c); return c; },
    };
    return el;
  };

  const prevDoc = globalThis.document;
  const prevWin = globalThis.window;
  const prevFetch = globalThis.fetch;
  const prevStorage = globalThis.localStorage;
  const prevWarn = console.warn;
  const warnings = [];
  const fetchedUrls = [];
  const storageMap = new Map();
  try {
    console.warn = (...args) => warnings.push(args.join(' '));
    globalThis.localStorage = {
      getItem: (k) => (storageMap.has(k) ? storageMap.get(k) : null),
      setItem: (k, v) => { storageMap.set(k, String(v)); },
    };

    const byId = new Map();
    const layoutEl = makeMockEl('layout');
    const docRoot = makeMockEl('html');
    const bodyEl = makeMockEl('body');
    docRoot.setAttribute('data-theme', 'dark');
    const winListeners = new Map();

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
      'runner-badge', 'topic-view', 'toc-tree', 'toc-filter', 'expand-all',
      'collapse-all', 'prev-topic', 'next-topic', 'bfs-progress', 'sidebar-toggle',
      'theme-toggle', 'landing-view', 'docs-layout', 'nav-home', 'nav-docs',
    ]) {
      byId.set(id, makeMockEl(id, mockDoc));
    }

    globalThis.document = mockDoc;
    globalThis.window = {
      location: { hash: '#missing-topic' },
      history: { replaceState: (_s, _t, url) => { globalThis.window.location.hash = url; } },
      addEventListener: (ev, fn) => {
        if (!winListeners.has(ev)) winListeners.set(ev, []);
        winListeners.get(ev).push(fn);
      },
    };
    globalThis.fetch = async (url) => {
      fetchedUrls.push(url);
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
                  { id: 'good-topic', title: 'Good', summary: 'Works', anchor: '#good-topic' },
                  { id: 'missing-topic', title: 'Missing', summary: '404s', anchor: '#missing-topic' },
                ],
              },
            ],
          }),
        };
      }
      if (url === 'pages/good-topic.json') {
        return {
          ok: true,
          status: 200,
          json: async () => ({
            highlights: [],
            sections: [],
            examples: [
              { title: 'Ex 1', description: 'First', code: '.x = 1;\n' },
              { title: 'Ex 2', description: 'Second', code: '.x = 2;\n' },
            ],
          }),
        };
      }
      return { ok: false, status: 404, json: async () => ({}) };
    };

    await initApp({ forceRebind: true });

    assert.ok(winListeners.has('hashchange'), 'hashchange handler must be attached');
    assert.deepEqual(
      fetchedUrls,
      ['toc.json', 'pages/missing-topic.json'],
      'W7: lessons must load lazily on demand rather than eagerly fetching every page upfront',
    );
    assert.ok(
      warnings.some((w) => w.includes('missing-topic') && w.includes('404')),
      'W7: missing lesson must log a warning via console.warn',
    );
    assert.ok(
      byId.get('topic-view').innerHTML.includes('Lesson Unavailable'),
      'W7: missing individual lesson must render a graceful Lesson Unavailable card',
    );

    // W7: navigating via Prev button from a missing lesson to an existing lesson succeeds cleanly.
    byId.get('prev-topic').dispatch('click', {});
    await new Promise((r) => setTimeout(r, 20));
    assert.ok(
      !byId.get('topic-view').innerHTML.includes('Lesson Unavailable') &&
        byId.get('topic-view').innerHTML.includes('Interactive Playground'),
      'W7: navigating from a 404 lesson to a healthy lesson must render its playground cleanly',
    );

    // W9: sidebar TOC must not emit invalid role="treeitem" / role="group" without an ARIA tree.
    const tocHtml = byId.get('toc-tree').innerHTML;
    assert.ok(!tocHtml.includes('role="treeitem"') && !tocHtml.includes('role="group"'));
    assert.ok(tocHtml.includes('aria-current="page"'), 'active sidebar link must carry aria-current="page"');
    assert.ok(tocHtml.includes('aria-controls="tier-list-t0"'), 'tier toggle must link to its list via aria-controls');

    // W7: theme toggle persists to localStorage and restores on reload.
    const themeBtn = byId.get('theme-toggle');
    themeBtn.dispatch('click', { currentTarget: themeBtn });
    assert.equal(docRoot.getAttribute('data-theme'), 'light', 'theme toggle must work despite 404 lesson');
    assert.equal(storageMap.get(THEME_STORAGE_KEY), 'light', 'theme choice must be saved in localStorage');

    const sidebarBtn = byId.get('sidebar-toggle');
    sidebarBtn.dispatch('click', { currentTarget: sidebarBtn });
    assert.equal(layoutEl.classList.contains('sidebar-hidden'), true, 'sidebar toggle must work');
    assert.equal(sidebarBtn.getAttribute('aria-expanded'), 'false');

    // W7 + W9: unknown hash opens lesson 1 with a clear status banner, restores saved theme,
    // and renders complete WAI-ARIA tablist/tabpanel markup with arrow-key navigation.
    docRoot.setAttribute('data-theme', 'dark');
    globalThis.window.location.hash = '#no-such-lesson';
    await initApp({ forceRebind: true });
    assert.equal(docRoot.getAttribute('data-theme'), 'light', 'saved theme must restore on init');
    const topicView = byId.get('topic-view');
    assert.ok(
      topicView.innerHTML.includes('data-unknown-hash-notice') &&
        topicView.innerHTML.includes('#no-such-lesson'),
      'unknown hash must show an explicit notice banner',
    );
    assert.ok(
      topicView.innerHTML.includes('role="tabpanel"') &&
        topicView.innerHTML.includes('aria-controls="example-tabpanel"'),
      'multi-example lesson must render tabpanel linked via aria-controls',
    );
    const exampleTabs = topicView.querySelector('[data-example-tabs]');
    const examplePanel = topicView.querySelector('[data-example-tabpanel]');
    assert.equal(examplePanel.getAttribute('aria-labelledby'), 'example-tab-0');
    exampleTabs.dispatch('keydown', { key: 'ArrowRight', preventDefault() {} });
    assert.equal(examplePanel.getAttribute('aria-labelledby'), 'example-tab-1');
    exampleTabs.dispatch('keydown', { key: 'ArrowLeft', preventDefault() {} });
    assert.equal(examplePanel.getAttribute('aria-labelledby'), 'example-tab-0');

    // W9: landing showcase tabs support complete ARIA tablist/tabpanel + ArrowRight/ArrowLeft/Home/End.
    const tabsRoot = makeMockEl('showcase-tabs', mockDoc);
    const tabBtns = [];
    Object.defineProperty(tabsRoot, 'innerHTML', {
      get() { return this._html || ''; },
      set(val) {
        this._html = String(val);
        tabBtns.length = 0;
        for (const m of this._html.matchAll(/id="(showcase-tab-(\d+))"/g)) {
          const b = makeMockEl(m[1], mockDoc);
          b.setAttribute('data-showcase-idx', m[2]);
          b.setAttribute('aria-selected', m[2] === '0' ? 'true' : 'false');
          b.setAttribute('tabindex', m[2] === '0' ? '0' : '-1');
          tabBtns.push(b);
        }
      },
    });
    tabsRoot.querySelectorAll = () => tabBtns;
    const panelEl = makeMockEl('showcase-panel', mockDoc);
    byId.set('showcase-tabs', tabsRoot);
    byId.set('showcase-panel', panelEl);
    initLandingShowcase(() => null);
    assert.equal(panelEl.getAttribute('aria-labelledby'), 'showcase-tab-0');
    assert.ok(tabsRoot.innerHTML.includes('aria-controls="showcase-panel"'));
    tabsRoot.dispatch('keydown', { key: 'ArrowRight', preventDefault() {} });
    assert.equal(panelEl.getAttribute('aria-labelledby'), 'showcase-tab-1');
    assert.equal(tabBtns[1].getAttribute('tabindex'), '0');
    assert.equal(tabBtns[0].getAttribute('tabindex'), '-1');
    assert.equal(tabBtns[1].focused, true);
    tabsRoot.dispatch('keydown', { key: 'End', preventDefault() {} });
    assert.equal(panelEl.getAttribute('aria-labelledby'), `showcase-tab-${tabBtns.length - 1}`);
    tabsRoot.dispatch('keydown', { key: 'Home', preventDefault() {} });
    assert.equal(panelEl.getAttribute('aria-labelledby'), 'showcase-tab-0');

    // Even on a fresh load where toc.json fails completely, theme & sidebar handlers work
    const freshThemeBtn = makeMockEl('theme-toggle', mockDoc);
    byId.set('theme-toggle', freshThemeBtn);
    storageMap.clear();
    docRoot.setAttribute('data-theme', 'dark');
    globalThis.fetch = async () => ({ ok: false, status: 500, json: async () => ({}) });
    await initApp({ forceRebind: true });
    freshThemeBtn.dispatch('click', { currentTarget: freshThemeBtn });
    assert.equal(docRoot.getAttribute('data-theme'), 'light', 'theme toggle must still work when toc.json fails');
  } finally {
    console.warn = prevWarn;
    globalThis.document = prevDoc;
    globalThis.window = prevWin;
    globalThis.fetch = prevFetch;
    globalThis.localStorage = prevStorage;
  }
}

// 16. W9: index.html has no broken ARIA tree roles, app.js completes example
//     tabs ARIA pattern, and firebase.json sets a WASM+Worker-compatible CSP.
{
  const indexHtml = await fs.readFile(path.join(siteRoot, 'index.html'), 'utf8');
  assert.ok(!indexHtml.includes('role="tree"'), 'index.html sidebar must not use incomplete role="tree"');
  const appJs = await fs.readFile(path.join(siteRoot, 'app.js'), 'utf8');
  assert.ok(
    appJs.includes('role="tabpanel"') && appJs.includes('aria-controls="example-tabpanel"') && appJs.includes("ev.key === 'ArrowRight'"),
    'app.js example tabs must implement tabpanel linkage and arrow-key navigation',
  );

  const firebaseCfg = JSON.parse(await fs.readFile(path.join(repoRoot, 'firebase.json'), 'utf8'));
  const wildcardBlock = (firebaseCfg.hosting?.headers || []).find((h) => h.source === '**');
  assert.ok(wildcardBlock, 'firebase.json must have a "**" headers block');
  const csp = (wildcardBlock.headers || []).find((h) => h.key === 'Content-Security-Policy');
  assert.ok(csp && typeof csp.value === 'string', 'firebase.json must define Content-Security-Policy');
  assert.ok(csp.value.includes("'wasm-unsafe-eval'"), 'CSP must allow wasm-unsafe-eval');
  assert.ok(csp.value.includes("worker-src 'self'"), "CSP must allow worker-src 'self'");
  assert.ok(csp.value.includes("script-src 'self'"), "CSP must allow script-src 'self'");
  assert.ok(!/(^|[;\s])'unsafe-eval'/.test(csp.value), 'CSP must not allow arbitrary unsafe-eval');
}

// 17. M1 + M2: BOOTSTRAP.md has zero Rust/Cargo verification contradictions,
//     zero broken references to retired legacy C shims, clear git tag vs
//     manifest label wording, and accurate zero-C-shim pure-Zed runtime docs.
{
  const bootMd = await fs.readFile(path.join(repoRoot, 'BOOTSTRAP.md'), 'utf8');
  assert.ok(!/cargo\s+(?:test|build|run|check)/i.test(bootMd), 'M1: BOOTSTRAP.md must not contain stale cargo commands');
  assert.ok(!/remains active on `main`/i.test(bootMd), 'M1: BOOTSTRAP.md must not claim stage0 remains active on main');
  assert.ok(!/658-line/i.test(bootMd), 'M2: BOOTSTRAP.md must not have stale 658-line count');
  assert.ok(!/13,932/.test(bootMd), 'M2: BOOTSTRAP.md must not have stale 13,932-line count');
  assert.ok(
    !/~\d+(?:\.\d+)?K[- ]lines?/i.test(bootMd),
    'W20: BOOTSTRAP.md must not hardcode a brittle ~NN.NK line count',
  );
  assert.ok(
    !bootMd.includes('zed/selfhost/stage1_driver/' + 'rt_shim.' + 'c') &&
      !bootMd.includes('zed/selfhost/zedc_full/' + 'mcp_tty_bridge.' + 'c'),
    'Zero-C-Shim: BOOTSTRAP.md must not contain broken links to retired C runtime shims',
  );
  assert.ok(
    bootMd.includes('libzed_rt_pure.a') && bootMd.includes('zed_start.o'),
    'Zero-C-Shim: BOOTSTRAP.md must document pure-Zed runtime bundle libzed_rt_pure.a + zed_start.o',
  );
  assert.ok(
    !/multicall\s+(?:CLI|links|staging)/i.test(bootMd),
    'M2/P17: BOOTSTRAP.md must not describe stale multicall symlinks',
  );
  for (const bin of ['zedc', 'zedc-cross', 'zedi', 'zedsh']) {
    assert.ok(bootMd.includes(`\`${bin}\``), `M2/P17: BOOTSTRAP.md must document standalone binary ${bin}`);
  }
  assert.ok(
    bootMd.includes('scripts/build_pure_zed_release.sh') &&
      bootMd.includes('logical lineage labels') &&
      bootMd.includes('zed/bootstrap/manifest.zed') &&
      bootMd.includes('--backend pure-zed'),
    'M1/M2: BOOTSTRAP.md must clearly document pure-Zed release flow, logical lineage labels in manifest.zed, and --backend pure-zed caveat',
  );
}

// 18. D3: Keep JS/WASM/widget runtime regressions decoupled from design-doc LOC checks
//     (which run standalone in runtime/test_design_hygiene.mjs via `npm run test:docs`),
//     and verify docs/site/package.json wires both suites separately under `npm test`.
{
  const pkgJson = JSON.parse(await fs.readFile(path.join(siteRoot, 'package.json'), 'utf8'));
  const scripts = pkgJson.scripts || {};
  const testScript = String(scripts.test || '');
  const auditScript = String(scripts['test:audit'] || '');
  const docsScript = String(scripts['test:docs'] || '');
  assert.ok(
    testScript.includes('test_audit_regressions.mjs') ||
      (testScript.includes('test:audit') && auditScript.includes('test_audit_regressions.mjs')),
    'D3: docs/site/package.json test script must run runtime/test_audit_regressions.mjs',
  );
  assert.ok(
    testScript.includes('test_design_hygiene.mjs') ||
      (testScript.includes('test:docs') && docsScript.includes('test_design_hygiene.mjs')),
    'D3: docs/site/package.json test script must run standalone runtime/test_design_hygiene.mjs',
  );
  const hygieneSrc = await fs.readFile(path.join(here, 'test_design_hygiene.mjs'), 'utf8');
  assert.ok(
    hygieneSrc.includes('fileURLToPath') && hygieneSrc.includes('path.relative(repoRoot'),
    'D3: standalone runtime/test_design_hygiene.mjs must use fileURLToPath and normalized relative paths',
  );
}

console.log('AUDIT_JS_REGRESSIONS_OK');
