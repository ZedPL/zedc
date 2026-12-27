// Strict RED->GREEN regression test for CLAUDE_AUDIT W13, W58, and W59:
// Ensures docs/site/benchmarks_audit_data.json is the single source of truth for
// docs/site/benchmarks.html and docs/site/benchmarks.js, every measured figure and
// sweep count in the page and script matches the JSON, historical statements are
// accurately scoped to compiler revision 5d930f53 (no stale directory count, no
// "currently average"), and the page remains version-free and CSP-compliant.
import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import fs from 'node:fs/promises';
import path from 'node:path';
import vm from 'node:vm';
import { fileURLToPath } from 'node:url';

const here = path.dirname(fileURLToPath(import.meta.url));
const siteRoot = path.resolve(here, '..');
const repoRoot = path.resolve(siteRoot, '..', '..');

const auditJson = JSON.parse(
  await fs.readFile(path.join(siteRoot, 'benchmarks_audit_data.json'), 'utf8'),
);
const audit = auditJson.audit;
const sweep = audit.sweep;
const sm = audit.summary_medians;

const benchHtml = await fs.readFile(path.join(siteRoot, 'benchmarks.html'), 'utf8');
const benchJs = await fs.readFile(path.join(siteRoot, 'benchmarks.js'), 'utf8');

const VERSION_RE = /\bv0\.\d+\.\d+\b/i;

// 0. Internal arithmetic consistency of benchmarks_audit_data.json (W59).
assert.equal(
  sweep.finished_within_limit +
    sweep.did_not_compile +
    sweep.timed_out_total +
    sweep.failed_growth_check +
    sweep.no_c_reference,
  sweep.total_audited,
  'W59: sweep breakdown must sum to total_audited',
);
assert.equal(
  sweep.timed_out_after_complete_pair + sweep.timed_out_incomplete,
  sweep.timed_out_total,
  'W59: timed_out_after_complete_pair + timed_out_incomplete must equal timed_out_total',
);
assert.equal(
  sweep.finished_within_limit +
    sweep.failed_growth_check +
    sweep.timed_out_after_complete_pair,
  sweep.complete_measurements,
  'W59: finished + failed_growth_check + timed_out_after_complete_pair must equal complete_measurements (191)',
);
assert.equal(audit.metrics.length, 6, 'W58: expected 6 full-suite metric rows in JSON');

// 1. Version-free rule across JSON, HTML, and JS.
assert.equal(VERSION_RE.test(benchHtml), false, 'W13: benchmarks.html must stay version-free');
assert.equal(VERSION_RE.test(benchJs), false, 'W13: benchmarks.js must stay version-free');
assert.equal(
  VERSION_RE.test(JSON.stringify(auditJson)),
  false,
  'W58: benchmarks_audit_data.json must stay version-free',
);

// 2. W59 historical accuracy & stale-claim guards in benchmarks.html and benchmarks.js.
assert.equal(
  benchHtml.includes('544'),
  false,
  'W59: benchmarks.html must not claim stale 544 directory count in benchmarks/c_vs_zed',
);
assert.equal(
  /currently average/i.test(benchHtml),
  false,
  'W59: benchmarks.html must not say "currently average" (figures are medians at 5d930f53)',
);
assert.equal(
  /currently average/i.test(benchJs),
  false,
  'W59: benchmarks.js must not say "currently average" (figures are medians at 5d930f53)',
);
assert.ok(
  benchHtml.includes('had a median of') && benchHtml.includes(`<code>${audit.compiler_revision}</code>`),
  'W59: benchmarks.html must state "had a median of ... at 5d930f53"',
);
assert.ok(
  benchHtml.includes(`${sweep.output_mismatches} / ${sweep.complete_measurements} mismatches at <code>${audit.compiler_revision}</code>`),
  'W59: benchmarks.html must scope 0 / 191 mismatches to revision 5d930f53',
);
assert.ok(
  benchHtml.includes(`${sweep.finished_within_limit} + ${sweep.failed_growth_check} + ${sweep.timed_out_after_complete_pair} = ${sweep.complete_measurements}`),
  'W59: benchmarks.html must explicitly explain how 178 + 5 + 8 = 191 complete measurements arise',
);
assert.ok(
  benchHtml.includes('href="benchmarks_audit_data.json"'),
  'W59: benchmarks.html must link to benchmarks_audit_data.json so readers can inspect raw figures',
);

// 3. W13 + W58: Processor, compiler revision, sweep counts, and hero medians in benchmarks.html.
assert.ok(
  benchHtml.includes(audit.processor),
  `W13: benchmarks.html must disclose processor (${audit.processor})`,
);
assert.ok(
  benchHtml.includes(audit.compiler_revision),
  `W13: benchmarks.html must disclose compiler revision (${audit.compiler_revision})`,
);
assert.ok(
  benchHtml.includes(audit.suite) && benchHtml.includes(`${sweep.total_audited}-program`),
  `W13: benchmarks.html must reference ${sweep.total_audited}-program ${audit.suite} suite`,
);
assert.ok(
  /under active optimization toward parity with C/i.test(benchHtml),
  'W13: benchmarks.html must honestly state that general-purpose programs are under active optimization toward parity with C',
);
assert.ok(
  benchHtml.includes('id="bench-methodology-note"'),
  'W13: benchmarks.html must include #bench-methodology-note',
);
assert.ok(
  benchHtml.includes(`${sm.cycles_size_1}&times; / ${sm.cycles_size_8}&times; C cyc`),
  `W58: benchmarks.html metrics strip must match JSON cycles medians (${sm.cycles_size_1}x / ${sm.cycles_size_8}x)`,
);
assert.ok(
  benchHtml.includes(`${sm.instructions_size_1}&times; / ${sm.instructions_size_8}&times; C insns`),
  `W58: benchmarks.html metrics strip must match JSON instruction medians (${sm.instructions_size_1}x / ${sm.instructions_size_8}x)`,
);
assert.ok(
  benchHtml.includes(`<strong>${sweep.finished_within_limit}</strong> finished`),
  `W58: benchmarks.html must report exact finished count (${sweep.finished_within_limit})`,
);
assert.ok(
  benchHtml.includes(`<strong>${sweep.did_not_compile}</strong> did not compile`),
  `W58: benchmarks.html must report exact did_not_compile count (${sweep.did_not_compile})`,
);
assert.ok(
  benchHtml.includes(`<strong>${sweep.timed_out_total}</strong> hit the ${audit.timeout_seconds}&nbsp;s timeout`),
  `W58: benchmarks.html must report exact timeout count (${sweep.timed_out_total})`,
);
assert.ok(
  benchHtml.includes(`<strong>${sweep.failed_growth_check}</strong> finished both sizes`),
  `W58: benchmarks.html must report exact failed_growth_check count (${sweep.failed_growth_check})`,
);
assert.ok(
  benchHtml.includes(`<strong>${sweep.no_c_reference}</strong> had no C reference`),
  `W58: benchmarks.html must report exact no_c_reference count (${sweep.no_c_reference})`,
);

// 4. W58: Parse the full-suite results table in benchmarks.html and verify EVERY cell against JSON.
const tbodyMatch = benchHtml.match(
  /<table[^>]*id="full-suite-audit-table"[^>]*>[\s\S]*?<tbody[^>]*id="full-suite-audit-tbody"[^>]*>([\s\S]*?)<\/tbody>[\s\S]*?<\/table>/,
);
assert.ok(tbodyMatch, 'W58: benchmarks.html must contain #full-suite-audit-table with #full-suite-audit-tbody');

function stripTagsAndDecode(s) {
  return s
    .replace(/<[^>]+>/g, '')
    .replaceAll('&times;', 'x')
    .replaceAll('&nbsp;', ' ')
    .replaceAll('&amp;', '&')
    .trim();
}

const trMatches = [...tbodyMatch[1].matchAll(/<tr>([\s\S]*?)<\/tr>/g)];
assert.equal(
  trMatches.length,
  audit.metrics.length,
  `W58: expected ${audit.metrics.length} rows in #full-suite-audit-table, got ${trMatches.length}`,
);

for (let i = 0; i < audit.metrics.length; i += 1) {
  const m = audit.metrics[i];
  const cells = [...trMatches[i][1].matchAll(/<td>([\s\S]*?)<\/td>/g)].map((c) =>
    stripTagsAndDecode(c[1]),
  );
  assert.deepEqual(
    cells,
    [m.label, m.median, m.smallest, m.p90, m.largest, `${m.zed_below_c} of ${m.measured}`],
    `W58: row ${i} (${m.id}) in benchmarks.html table disagrees with benchmarks_audit_data.json`,
  );
}

// 5. Execute benchmarks.js in a sandbox DOM and verify ALL figures match JSON.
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
  ['full-suite-audit-tbody', makeEl('tbody', 'full-suite-audit-tbody')],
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
assert.ok(noteHtml.includes(audit.processor), 'W13: #bench-methodology-note must disclose processor');
assert.ok(
  noteHtml.includes(`<code>${audit.compiler_revision}</code>`),
  'W13: #bench-methodology-note must disclose compiler commit 5d930f53',
);
assert.ok(
  noteHtml.includes(audit.suite) && noteHtml.includes(`${sweep.total_audited}-program`),
  'W13: #bench-methodology-note must disclose 370-program benchmarks/c_vs_zed suite',
);
assert.ok(
  noteHtml.includes(`${sweep.complete_measurements} measured`),
  `W58: #bench-methodology-note must match complete_measurements (${sweep.complete_measurements})`,
);
assert.ok(
  noteHtml.includes(`had a median of ${sm.cycles_size_1}x-${sm.cycles_size_8}x C cycles`),
  `W58/W59: #bench-methodology-note must state exact median cycles (${sm.cycles_size_1}x-${sm.cycles_size_8}x C)`,
);
assert.ok(
  noteHtml.includes(`${sm.instructions_size_1}x-${sm.instructions_size_8}x C instructions at <code>${audit.compiler_revision}</code>`),
  `W58/W59: #bench-methodology-note must state exact median instructions (${sm.instructions_size_1}x-${sm.instructions_size_8}x C) at ${audit.compiler_revision}`,
);
assert.ok(
  noteHtml.includes(`${sweep.output_mismatches} / ${sweep.complete_measurements} output mismatches`),
  'W58/W59: #bench-methodology-note must report exact mismatch count scoped to audit',
);
assert.equal(
  /currently average/i.test(noteHtml),
  false,
  'W59: rendered #bench-methodology-note must not say "currently average"',
);
assert.ok(
  /under active optimization toward parity with C/i.test(noteHtml),
  'W13: #bench-methodology-note must state general-purpose programs are under active optimization toward parity with C',
);
assert.equal(VERSION_RE.test(noteHtml), false, 'W13: rendered methodology note must be version-free');

// Verify JS-hydrated #full-suite-audit-tbody also matches JSON cell-for-cell.
const jsTbodyHtml = byId.get('full-suite-audit-tbody').innerHTML;
const jsRows = [...jsTbodyHtml.matchAll(/<tr>([\s\S]*?)<\/tr>/g)];
assert.equal(jsRows.length, audit.metrics.length, 'W58: JS-rendered audit table row count mismatch');
for (let i = 0; i < audit.metrics.length; i += 1) {
  const m = audit.metrics[i];
  const cells = [...jsRows[i][1].matchAll(/<td>([\s\S]*?)<\/td>/g)].map((c) =>
    stripTagsAndDecode(c[1]),
  );
  assert.deepEqual(
    cells,
    [m.label, m.median, m.smallest, m.p90, m.largest, `${m.zed_below_c} of ${m.measured}`],
    `W58: JS-rendered row ${i} (${m.id}) disagrees with benchmarks_audit_data.json`,
  );
}

const cards = byId.get('bench-grid').children;
assert.equal(cards.length, audit.curated_count, `W13: expected ${audit.curated_count} curated cards, got ${cards.length}`);
for (const card of cards) {
  assert.ok(
    /curated shootout/i.test(card.innerHTML),
    `W13: each rendered card in #bench-grid must explicitly disclose curated shootout scope:\n${card.innerHTML}`,
  );
}

// 6. Verify generator script reports zero drift (when repo scripts/ is present).
const syncScript = path.join(repoRoot, 'scripts', 'sync_benchmarks_page.mjs');
try {
  await fs.access(syncScript);
  execFileSync(process.execPath, [syncScript, '--check'], { stdio: 'pipe' });
} catch (err) {
  if (err && err.code !== 'ENOENT') {
    throw new Error(`W58: sync_benchmarks_page.mjs --check failed: ${err.message}`);
  }
}

console.log('W13_W58_W59_BENCHMARKS_METHODOLOGY_OK');
