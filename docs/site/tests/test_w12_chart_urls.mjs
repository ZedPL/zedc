// Static manifest + live HTTP verification for CLAUDE_AUDIT.md W12:
// Ensures every chart image URL referenced in docs/site/benchmarks.html and
// rendered by docs/site/benchmarks.js is well-formed, locally present or in
// the published ZedPL/zed-benchmarks/charts/ manifest, and returns HTTP 200
// (never 404) when online.
import assert from 'node:assert/strict';
import fs from 'node:fs/promises';
import path from 'node:path';
import vm from 'node:vm';
import { fileURLToPath } from 'node:url';

const here = path.dirname(fileURLToPath(import.meta.url));
const siteRoot = path.resolve(here, '..');

const REMOTE_CHART_PREFIX =
  'https://raw.githubusercontent.com/ZedPL/zed-benchmarks/main/charts/';
const PUBLISHED_CHARTS = new Set([
  'binary_size.svg',
  'binary_trees.svg',
  'c_parity_shootout.svg',
  'fannkuch_redux.svg',
  'geomean_summary.svg',
  'graph_dijkstra.svg',
  'http_arena_latency_pmu.svg',
  'http_arena_protocols.svg',
  'http_arena_throughput.svg',
  'json_escape_scan.svg',
  'lang_suite_shootout.svg',
  'mandelbrot.svg',
  'ml_jax_vmap_scan.svg',
  'ml_llama_q4_gemv.svg',
  'ml_torch_autograd.svg',
  'multicore_efficiency_pmu.svg',
  'multicore_speedup_curves.svg',
  'nbody.svg',
  'overview_vs_c.svg',
  'scaling_1to16.svg',
  'spectral_norm.svg',
  'ump_elf_sizes.svg',
  'ump_heap_headroom.svg',
  'ump_vs_c.svg',
  'word_freq_hash.svg',
]);

const benchHtml = await fs.readFile(path.join(siteRoot, 'benchmarks.html'), 'utf8');
const benchJs = await fs.readFile(path.join(siteRoot, 'benchmarks.js'), 'utf8');

// 1. Collect static <img src="..."> URLs from benchmarks.html.
const htmlChartUrls = [];
for (const m of benchHtml.matchAll(/<img\b([^>]*)>/gi)) {
  const attrs = m[1] || '';
  const srcMatch = /\bsrc\s*=\s*(?:"([^"]*)"|'([^']*)')/i.exec(attrs);
  if (!srcMatch) continue;
  const src = (srcMatch[1] ?? srcMatch[2] ?? '').trim();
  assert.ok(src.length > 0, 'W12: empty <img src> in benchmarks.html');
  htmlChartUrls.push(src);
}
assert.ok(
  htmlChartUrls.length >= 3,
  `W12: expected >= 3 static chart <img> URLs in benchmarks.html, got ${htmlChartUrls.length}`,
);

// 2. Render benchmarks.js in a minimal DOM harness and collect all dynamic chart URLs.
function makeStubEl(tag = 'div') {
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
    addEventListener: () => {},
    appendChild: (c) => {
      el.children.push(c);
      return c;
    },
    querySelector: (sel) => (sel === 'img' ? makeStubEl('img') : null),
    showModal: () => {},
    close: () => {},
  };
  return el;
}

const benchGrid = makeStubEl('div');
const elementsById = new Map([
  ['theme-toggle', makeStubEl('button')],
  ['bench-grid', benchGrid],
  ['scaling-section', makeStubEl('section')],
  ['scaling-chart-img', makeStubEl('img')],
  ['chart-lightbox', makeStubEl('dialog')],
  ['lightbox-img', makeStubEl('img')],
  ['lightbox-title', makeStubEl('strong')],
  ['lightbox-close', makeStubEl('button')],
]);

const docRoot = makeStubEl('html');
docRoot.setAttribute('data-theme', 'dark');
vm.runInNewContext(benchJs, {
  document: {
    documentElement: docRoot,
    getElementById: (id) => elementsById.get(id) ?? null,
    createElement: (tag) => makeStubEl(tag),
    querySelectorAll: () => [],
  },
});

const jsChartUrls = [];
for (const card of benchGrid.children) {
  const imgs = [...card.innerHTML.matchAll(/<img\b[^>]*\bsrc="([^"]+)"/gi)];
  assert.ok(imgs.length >= 1, 'W12: benchmark card rendered without an <img src>');
  for (const m of imgs) {
    const src = m[1].trim();
    assert.ok(src.length > 0, 'W12: benchmark card rendered empty <img src>');
    jsChartUrls.push(src);
  }
}
assert.ok(
  jsChartUrls.length >= 8,
  `W12: expected >= 8 benchmark card chart URLs from benchmarks.js, got ${jsChartUrls.length}`,
);

// 3. Static manifest & local-file validation (zero duplicates, zero missing entries).
const allUrls = [...htmlChartUrls, ...jsChartUrls];
const uniqueUrls = new Set(allUrls);
assert.equal(
  uniqueUrls.size,
  allUrls.length,
  'W12: duplicate chart URL found across benchmarks.html and benchmarks.js',
);

const remoteUrls = [];
let localVerified = 0;

for (const url of uniqueUrls) {
  assert.ok(
    !/levenshtein_dp(?:\.svg)?/i.test(url),
    `W12: removed/404 chart URL must not appear: ${url}`,
  );
  if (/^https?:\/\//i.test(url)) {
    assert.ok(
      url.startsWith(REMOTE_CHART_PREFIX),
      `W12: chart URL ${url} must use prefix ${REMOTE_CHART_PREFIX}`,
    );
    const name = url.slice(REMOTE_CHART_PREFIX.length);
    assert.ok(
      /^[a-z0-9_]+\.svg$/.test(name),
      `W12: invalid chart filename ${name} in ${url}`,
    );
    assert.ok(
      PUBLISHED_CHARTS.has(name),
      `W12: chart ${name} (${url}) is missing from published ZedPL/zed-benchmarks/charts/ manifest`,
    );
    remoteUrls.push(url);
  } else if (!url.startsWith('data:')) {
    const localFile = path.join(siteRoot, url);
    const stat = await fs.stat(localFile);
    assert.ok(stat.isFile() && stat.size > 0, `W12: local chart missing or empty: ${localFile}`);
    localVerified += 1;
  }
}

// 4. Optional live HTTP HEAD verification when online (fails closed on 404).
let liveVerified = 0;
let offlineSkipped = false;

async function headCheck(url) {
  for (const delay of [0, 300, 900]) {
    if (delay > 0) await new Promise((r) => setTimeout(r, delay));
    const ctrl = new AbortController();
    const timer = setTimeout(() => ctrl.abort(), 8000);
    try {
      const res = await fetch(url, { method: 'HEAD', signal: ctrl.signal });
      if (res.status === 200) return { ok: true, status: 200 };
      if (res.status === 404) return { ok: false, status: 404 };
      if (res.status !== 429 && res.status !== 502 && res.status !== 503) {
        return { ok: false, status: res.status };
      }
    } finally {
      clearTimeout(timer);
    }
  }
  return { ok: false, status: 503, transient: true };
}

if (process.env.ZED_OFFLINE !== '1' && remoteUrls.length > 0) {
  for (const url of remoteUrls) {
    try {
      const res = await headCheck(url);
      if (res.ok) {
        liveVerified += 1;
      } else if (res.status === 404) {
        assert.fail(`W12: chart URL returned HTTP 404: ${url}`);
      } else if (!res.transient) {
        assert.fail(`W12: chart URL returned HTTP ${res.status}: ${url}`);
      }
    } catch (err) {
      if (err?.name === 'AssertionError') throw err;
      offlineSkipped = true;
      break;
    }
  }
}

console.log(
  `W12_SITE_CHART_URLS_OK (total=${uniqueUrls.size}, html=${htmlChartUrls.length}, ` +
    `js=${jsChartUrls.length}, local=${localVerified}, remote=${remoteUrls.length}, ` +
    `live_verified=${liveVerified}, offline_skipped=${offlineSkipped})`,
);
