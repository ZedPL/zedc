// Focused regression tests for CLAUDE_AUDIT W3, W4, W5, W6, and W7
// across docs/site/runtime/{directives.js, controls_ui.js} and docs/site/app.js.
import assert from 'node:assert/strict';
import fs from 'node:fs/promises';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

import { init as initApp } from '../app.js';
import { computeDbspLiveRowTotal, renderDbspWaveSvg } from '../visualizers/dag_viz.js';
import {
  extractSparklineNumbers,
  renderControlsBar,
  renderSingleOutputWidget,
  renderSparklineWidget,
} from './controls_ui.js';
import {
  encodeZedStringLiteral,
  parseDirectives,
  parseZedNumericLiteral,
  readBindingValue,
  snapNumericLiteral,
  writeBindingValue,
} from './directives.js';

const here = path.dirname(fileURLToPath(import.meta.url));

// ---------------------------------------------------------------------------
// 1. W3: directives.js uses highlight.js tokenizer and replaces ONLY the
//    target binding's token span outside comments and strings.
// ---------------------------------------------------------------------------
{
  const directivesSrc = await fs.readFile(path.join(here, 'directives.js'), 'utf8');
  assert.ok(
    directivesSrc.includes("from '../highlight.js'"),
    'W3: directives.js must import the tokenizer from highlight.js',
  );

  // Comments (line, watch, nested block) and strings (single & triple-quoted) must stay untouched.
  const tricky = [
    '// rate = 1;',
    '//> rate = 2;',
    '/* rate = 3; /* rate = 4; */ rate = 5; */',
    'doc = "rate = 6; /* fake */";',
    'multi = """',
    'rate = 7;',
    '""";',
    'obj.rate = 8;',
    'arr[0].rate = 9;',
    "rate' = 10;",
    'tag = #rate;',
    'cmp = rate == 11;',
    'upd = rec with { rate = 12; };',
    'test "guard" {',
    '  assert(true);',
    '}',
    '.rate = /* lead */ 15 /* trail */;',
  ].join('\n');

  assert.equal(readBindingValue(tricky, 'rate'), '15');
  const updated = writeBindingValue(tricky, 'rate', '42');
  assert.ok(updated.includes('// rate = 1;'));
  assert.ok(updated.includes('//> rate = 2;'));
  assert.ok(updated.includes('/* rate = 3; /* rate = 4; */ rate = 5; */'));
  assert.ok(updated.includes('doc = "rate = 6; /* fake */";'));
  assert.ok(updated.includes('multi = """\nrate = 7;\n""";'));
  assert.ok(updated.includes('obj.rate = 8;'));
  assert.ok(updated.includes('arr[0].rate = 9;'));
  assert.ok(updated.includes("rate' = 10;"));
  assert.ok(updated.includes('tag = #rate;'));
  assert.ok(updated.includes('upd = rec with { rate = 12; };'));
  assert.ok(updated.includes('.rate = /* lead */ 42 /* trail */;'));

  // Text control with semicolons, quotes, and identifier-like text inside string value.
  const textSnippet = [
    '//@control label text label="Label"',
    '// label = "comment";',
    'other = "label = \\"inner\\";";',
    'label = "a; b \\"c\\"";',
  ].join('\n');
  const parsedText = parseDirectives(textSnippet);
  assert.equal(parsedText.controls.length, 1);
  assert.equal(parsedText.controls[0].initialValue, '"a; b \\"c\\""');
  const nextText = writeBindingValue(
    parsedText.visibleCode,
    'label',
    encodeZedStringLiteral('hello; "world"'),
  );
  assert.ok(nextText.includes('// label = "comment";'));
  assert.ok(nextText.includes('other = "label = \\"inner\\";";'));
  assert.ok(nextText.includes('label = "hello; \\"world\\"";'));

  // Contextual keyword variable names (tokenized as tok-kw by highlight.js) still bind cleanly.
  const kwVar = '// step = 99;\nstep = 2;\n.out = step;\n';
  assert.equal(readBindingValue(kwVar, 'step'), '2');
  assert.equal(writeBindingValue(kwVar, 'step', '5'), '// step = 99;\nstep = 5;\n.out = step;\n');
}

// ---------------------------------------------------------------------------
// 2. W4: snapNumericLiteral clamps to last valid step in [min, max] after
//    rounding and preserves decimal places from BOTH min and step.
// ---------------------------------------------------------------------------
{
  assert.equal(snapNumericLiteral(1.25, { min: 0.25, max: 5.25, step: 1 }), '1.25');
  assert.equal(snapNumericLiteral(4.9, { min: 0.25, max: 5, step: 1 }), '4.25');
  assert.equal(snapNumericLiteral(11, { min: 0, max: 11, step: 3 }), '9');
  assert.equal(snapNumericLiteral(100, { min: 0, max: 11, step: 3 }), '9');
  assert.equal(snapNumericLiteral(-5, { min: 0, max: 11, step: 3 }), '0');
  assert.equal(snapNumericLiteral(0.8999999999999, { min: 0, max: 0.8999999999999, step: 0.3 }), '0.6');
  assert.equal(snapNumericLiteral(3e-7, { min: 0, max: 1e-6, step: 1e-7 }), '0.0000003');
  assert.equal(snapNumericLiteral(-0, { min: -1, max: 1, step: 1 }), '0');
  assert.equal(snapNumericLiteral('', { min: 0.25, max: 5.25, step: 1 }), '0.25');
  assert.equal(parseZedNumericLiteral('1_250.25'), 1250.25);

  // Verify number input `change` event snaps value in controls_ui.js as well.
  const prevDoc = globalThis.document;
  try {
    const listeners = new Map();
    const inputEl = {
      value: '999',
      addEventListener(ev, fn) {
        if (!listeners.has(ev)) listeners.set(ev, []);
        listeners.get(ev).push(fn);
      },
      dispatch(ev) {
        for (const fn of listeners.get(ev) || []) fn();
      },
    };
    const fieldEl = {
      className: '',
      innerHTML: '',
      querySelector: () => inputEl,
    };
    const containerEl = {
      innerHTML: '',
      hidden: false,
      appendChild() {},
    };
    globalThis.document = {
      activeElement: null,
      createElement: () => fieldEl,
    };
    const emitted = [];
    renderControlsBar(
      containerEl,
      [{ name: 'x', kind: 'number', label: 'X', unit: '', min: 0.25, max: 5, step: 1, initialValue: '1.25' }],
      { onControlChange: (name, val) => emitted.push([name, val]) },
    );
    inputEl.value = '4.9';
    inputEl.dispatch('change');
    assert.equal(inputEl.value, '4.25');
    assert.deepEqual(emitted, [['x', '4.25']]);
  } finally {
    globalThis.document = prevDoc;
  }
}

// ---------------------------------------------------------------------------
// 3. W5: Changing-rows diagram Total: computed directly from rendered row list
//    with accurate singular/plural formatting.
// ---------------------------------------------------------------------------
{
  assert.equal(computeDbspLiveRowTotal([]), 0);
  assert.equal(computeDbspLiveRowTotal([1, -1]), 0);
  assert.equal(computeDbspLiveRowTotal([1, 1, -1]), 1);
  assert.equal(computeDbspLiveRowTotal([1, 1, 1, -1]), 2);
  assert.equal(computeDbspLiveRowTotal([1, -1, -1]), 0);

  const svg0 = renderDbspWaveSvg({ waveIndex: 0 });
  assert.ok(svg0.includes('Total: 1 row') && svg0.includes('data-total-rows="1"'));
  const svg5 = renderDbspWaveSvg({ waveIndex: 5 });
  assert.ok(svg5.includes('Total: 1 row') && !svg5.includes('Total: 6 rows'));

  const svgZero = renderDbspWaveSvg({ waveIndex: 1, deltas: [1, -1] });
  assert.ok(svgZero.includes('Total: 0 rows') && svgZero.includes('data-total-rows="0"'));

  const svgPlural = renderDbspWaveSvg({
    waveIndex: 2,
    deltas: [
      { key: 'a', weight: 1 },
      { key: 'b', weight: 1 },
      { key: 'c', weight: 1 },
      { key: 'a', weight: -1 },
    ],
  });
  assert.ok(svgPlural.includes('Total: 2 rows') && svgPlural.includes('data-total-rows="2"'));
}

// ---------------------------------------------------------------------------
// 4. W6: renderSparklineWidget parses actual numeric values (scientific
//    notation, typed Zed suffixes, underscores) and ignores digits in field
//    names, atoms, and strings (including triple-quoted strings).
// ---------------------------------------------------------------------------
{
  assert.deepEqual(extractSparklineNumbers('[1.5e-7, 2.5e-7, 4.0e-7]'), [1.5e-7, 2.5e-7, 4e-7]);
  assert.deepEqual(extractSparklineNumbers('[-1.2E+3, 0, 3.4e-2]'), [-1200, 0, 0.034]);
  assert.deepEqual(extractSparklineNumbers('{ x1: 5 }'), [5]);
  assert.deepEqual(extractSparklineNumbers('{ x1: 5, x2: 10, x3: 15 }'), [5, 10, 15]);
  assert.deepEqual(extractSparklineNumbers('[10i32, 20i32, 30i32]'), [10, 20, 30]);
  assert.deepEqual(extractSparklineNumbers('[1.5e-7f64, 2.5e-7f64]'), [1.5e-7, 2.5e-7]);
  assert.deepEqual(
    extractSparklineNumbers('{ msg1: """say "999" ok""", code2: #err404, val: 7, rank: 2nd }'),
    [7],
  );

  const sciHtml = renderSparklineWidget('Tiny', '[1.5e-7, 2.5e-7]', '');
  assert.ok(sciHtml.includes('1.5e-7..2.5e-7'));
  assert.ok(!sciHtml.includes('>-7..'));

  const singleFieldHtml = renderSingleOutputWidget(
    { name: 'rec', display: 'sparkline', label: 'Rec', unit: '' },
    { surface: '{ x1: 5 }' },
    '',
  );
  assert.ok(!singleFieldHtml.includes('<svg class="out-sparkline"'));
}

// ---------------------------------------------------------------------------
// 5. W7: app.js init attaches UI handlers FIRST and loads lessons resiliently
//    on demand so one missing lesson or bad toc never disables the page.
// ---------------------------------------------------------------------------
{
  const makeEl = (id = '', docRef = null) => {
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
  };

  const prevDoc = globalThis.document;
  const prevWin = globalThis.window;
  const prevFetch = globalThis.fetch;
  const prevWarn = console.warn;

  try {
    console.warn = () => {};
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
      location: { hash: '#missing-lesson' },
      history: {
        replaceState: (_s, _t, url) => {
          globalThis.window.location.hash = url;
        },
      },
      addEventListener() {},
    };

    // Case A: malformed toc.json (missing `tiers`) still leaves UI controls wired and safe.
    globalThis.fetch = async () => ({
      ok: true,
      status: 200,
      json: async () => ({ unexpected: true }),
    });
    await initApp({ forceRebind: true });
    assert.ok(byId.get('topic-view').innerHTML.includes('Curriculum Unavailable'));
    // Theme toggle & expand-all must still work without throwing.
    byId.get('theme-toggle').dispatch('click', {});
    assert.equal(docRoot.getAttribute('data-theme'), 'light');
    assert.doesNotThrow(() => byId.get('expand-all').dispatch('click', {}));

    // Case B: one missing lesson (404) does NOT break navigation to healthy sibling lessons.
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
                  { id: 'missing-lesson', title: 'Missing', summary: '404', anchor: '#missing-lesson' },
                  { id: 'working-lesson', title: 'Working', summary: 'OK', anchor: '#working-lesson' },
                ],
              },
            ],
          }),
        };
      }
      if (url === 'pages/working-lesson.json') {
        return {
          ok: true,
          status: 200,
          json: async () => ({
            highlights: [],
            sections: [],
            examples: [{ title: 'OK', description: 'Works', code: '.x = 1;\n' }],
          }),
        };
      }
      return { ok: false, status: 404, json: async () => ({}) };
    };

    await initApp({ forceRebind: true });
    const view = byId.get('topic-view');
    assert.ok(view.innerHTML.includes('Lesson Unavailable'));
    byId.get('next-topic').dispatch('click', {});
    await new Promise((r) => setTimeout(r, 25));
    assert.ok(
      !view.innerHTML.includes('Lesson Unavailable') && view.innerHTML.includes('Interactive Playground'),
      'W7: healthy sibling lesson must load cleanly after 404 lesson',
    );
  } finally {
    console.warn = prevWarn;
    globalThis.document = prevDoc;
    globalThis.window = prevWin;
    globalThis.fetch = prevFetch;
  }
}

console.log('W3_W7_AUDIT_REGRESSIONS_OK');
