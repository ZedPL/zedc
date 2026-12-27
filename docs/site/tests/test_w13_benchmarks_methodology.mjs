// Strict RED->GREEN regression test for CLAUDE_AUDIT W13:
// Ensures docs/site/benchmarks.html and docs/site/benchmarks.js publish transparent
// methodology + scope disclosure right alongside the 8 core benchmarks (curated 8-kernel
// shootout vs broader 370-program benchmarks/c_vs_zed repository suite, exact processor,
// compiler revision, and honest note that general-purpose programs are under active
// optimization toward parity with C), strictly version-free and CSP-compliant.
import assert from 'node:assert/strict';
import fs from 'node:fs/promises';
import path from 'node:path';
import vm from 'node:vm';
import { fileURLToPath } from 'node:url';

const here = path.dirname(fileURLToPath(import.meta.url));
const siteRoot = path.resolve(here, '..');

const benchHtml = await fs.readFile(path.join(siteRoot, 'benchmarks.html'), 'utf8');
const benchJs = await fs.readFile(path.join(siteRoot, 'benchmarks.js'), 'utf8');

const VERSION_RE = /\bv0\.\d+\.\d+\b/i;

// 1. Version-free rule across both benchmarks.html and benchmarks.js.
assert.equal(VERSION_RE.test(benchHtml), false, 'W13: benchmarks.html must stay version-free');
assert.equal(VERSION_RE.test(benchJs), false, 'W13: benchmarks.js must stay version-free');

// 2. Processor, compiler revision, date, and full 370-program suite audit disclosures in benchmarks.html.
assert.ok(
  benchHtml.includes('AMD Ryzen 9 5950X'),
  'W13: benchmarks.html must disclose the exact processor model (AMD Ryzen 9 5950X)',
);
assert.ok(
  benchHtml.includes('5d930f53'),
  'W13: benchmarks.html must disclose the compiler revision (5d930f53)',
);
assert.ok(
  benchHtml.includes('benchmarks/c_vs_zed') && benchHtml.includes('370-program'),
  'W13: benchmarks.html must contrast the curated 8 benchmarks with the broader 370-program benchmarks/c_vs_zed suite',
);
assert.ok(
  /under active optimization toward parity with C/i.test(benchHtml),
  'W13: benchmarks.html must honestly state that general-purpose programs are under active optimization toward parity with C',
);
assert.ok(
  benchHtml.includes('id="bench-methodology-note"'),
  'W13: benchmarks.html must include a #bench-methodology-note disclosure alongside the 8 core benchmarks',
);

// 3. Execute benchmarks.js in a sandbox DOM and verify methodology disclosure + curated scope labels.
function makeEl(tag, id = '') {
  const listeners = new Map();
  const attrs = new Map();
  return {
    tagName: tag.toUpperCase(),
    id,
    hidden: false,
    className: '',
    dataset: {},
    textContent: '',
    innerHTML: '',
    children: [],
    setAttribute: (k, v) => attrs.set(k, String(v)),
    getAttribute: (k) => attrs.get(k) ?? null,
    addEventListener(ev, fn) {
      if (!listeners.has(ev)) listeners.set(ev, []);
      listeners.get(ev).push(fn);
    },
    appendChild(c) {
      this.children.push(c);
      return c;
    },
    querySelector: () => null,
    querySelectorAll: () => [],
    classList: { add() {}, remove() {} },
  };
}

const byId = new Map([
  ['theme-toggle', makeEl('button', 'theme-toggle')],
  ['bench-grid', makeEl('div', 'bench-grid')],
  ['bench-methodology-note', makeEl('div', 'bench-methodology-note')],
  ['scaling-section', makeEl('section', 'scaling-section')],
  ['scaling-chart-img', makeEl('img', 'scaling-chart-img')],
  ['chart-lightbox', makeEl('dialog', 'chart-lightbox')],
  ['lightbox-img', makeEl('img', 'lightbox-img')],
  ['lightbox-title', makeEl('strong', 'lightbox-title')],
  ['lightbox-close', makeEl('button', 'lightbox-close')],
]);

const docRoot = makeEl('html');
docRoot.setAttribute('data-theme', 'dark');

const sandbox = {
  document: {
    documentElement: docRoot,
    getElementById: (id) => byId.get(id) || null,
    createElement: (tag) => makeEl(tag),
    querySelectorAll: () => [],
  },
  console,
};

vm.runInNewContext(benchJs, sandbox, { filename: 'benchmarks.js' });

const noteHtml = byId.get('bench-methodology-note').innerHTML;
assert.ok(
  noteHtml.includes('AMD Ryzen 9 5950X'),
  'W13: benchmarks.js #bench-methodology-note must disclose processor AMD Ryzen 9 5950X',
);
assert.ok(
  noteHtml.includes('5d930f53'),
  'W13: benchmarks.js #bench-methodology-note must disclose compiler commit 5d930f53',
);
assert.ok(
  noteHtml.includes('benchmarks/c_vs_zed') && noteHtml.includes('370'),
  'W13: benchmarks.js #bench-methodology-note must explain curated 8-kernel shootout vs 370-program benchmarks/c_vs_zed suite',
);
assert.ok(
  /under active optimization toward parity with C/i.test(noteHtml),
  'W13: benchmarks.js #bench-methodology-note must state general-purpose programs are under active optimization toward parity with C',
);
assert.equal(VERSION_RE.test(noteHtml), false, 'W13: rendered methodology note must be version-free');

const cards = byId.get('bench-grid').children;
assert.equal(cards.length, 8, `W13: expected 8 curated benchmark cards, got ${cards.length}`);
for (const card of cards) {
  assert.ok(
    /curated shootout/i.test(card.innerHTML),
    `W13: each rendered card in #bench-grid must explicitly disclose curated shootout scope:\n${card.innerHTML}`,
  );
}

console.log('W13_BENCHMARKS_METHODOLOGY_OK');
