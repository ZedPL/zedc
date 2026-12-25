// Regression test for CLAUDE_AUDIT.md W12: verify every chart image referenced
// by docs/site/benchmarks.html and docs/site/benchmarks.js exists (no 404 or
// unpublished chart path such as the removed levenshtein_dp.svg).
import assert from 'node:assert/strict';
import fs from 'node:fs/promises';
import path from 'node:path';
import vm from 'node:vm';
import { fileURLToPath } from 'node:url';

const here = path.dirname(fileURLToPath(import.meta.url));
const siteRoot = path.resolve(here, '..');

const benchHtmlPath = path.join(siteRoot, 'benchmarks.html');
const benchJsPath = path.join(siteRoot, 'benchmarks.js');
const benchHtml = await fs.readFile(benchHtmlPath, 'utf8');
const benchJs = await fs.readFile(benchJsPath, 'utf8');

// 1. Explicitly reject the broken 404 levenshtein_dp.svg chart reference.
assert.ok(
  !/levenshtein_dp(?:\.svg)?/i.test(benchHtml),
  'W12: benchmarks.html must not reference missing chart levenshtein_dp.svg',
);
assert.ok(
  !/levenshtein_dp(?:\.svg)?/i.test(benchJs),
  'W12: benchmarks.js must not reference missing chart levenshtein_dp.svg',
);

// 2. Collect every chart <img src="..."> from benchmarks.html AND rendered by benchmarks.js.
const chartUrls = new Set();
for (const m of benchHtml.matchAll(/<img\b([^>]*)>/gi)) {
  const attrs = m[1] || '';
  const srcMatch = /\bsrc\s*=\s*(?:"([^"]*)"|'([^']*)')/i.exec(attrs);
  if (!srcMatch) continue;
  const src = (srcMatch[1] ?? srcMatch[2] ?? '').trim();
  if (src) chartUrls.add(src);
}

const makeEl = (tag = 'div') => {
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
    appendChild: (c) => { el.children.push(c); return c; },
    querySelector: (sel) => (sel === 'img' ? makeEl('img') : null),
    showModal: () => {},
    close: () => {},
  };
  return el;
};

const docRoot = makeEl('html');
docRoot.setAttribute('data-theme', 'dark');
const benchGrid = makeEl('div');
const byId = new Map([
  ['theme-toggle', makeEl('button')],
  ['bench-grid', benchGrid],
  ['scaling-section', makeEl('section')],
  ['scaling-chart-img', makeEl('img')],
  ['chart-lightbox', makeEl('dialog')],
  ['lightbox-img', makeEl('img')],
  ['lightbox-title', makeEl('strong')],
  ['lightbox-close', makeEl('button')],
]);
const mockDoc = {
  documentElement: docRoot,
  getElementById: (id) => byId.get(id) || null,
  createElement: (tag) => makeEl(tag),
  querySelectorAll: () => [],
};
vm.runInNewContext(benchJs, { document: mockDoc });

assert.ok(
  benchGrid.children.length >= 8,
  `W12: expected at least 8 benchmark cards rendered by benchmarks.js, got ${benchGrid.children.length}`,
);

for (const card of benchGrid.children) {
  for (const m of card.innerHTML.matchAll(/<img\b[^>]*\bsrc="([^"]+)"/gi)) {
    const src = m[1].trim();
    assert.ok(src.length > 0, 'W12: benchmark card rendered empty <img src>');
    chartUrls.add(src);
  }
}

assert.ok(
  chartUrls.size >= 11,
  `W12: expected at least 11 chart URLs across benchmarks.html + benchmarks.js, got ${chartUrls.size}`,
);

// 3. Verify every local chart asset exists on disk, and every remote chart URL
//    is a published SVG (and returns HTTP 200 when online; never 404!).
const PUBLISHED_REMOTE_CHARTS = new Set([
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

const REMOTE_PREFIX = 'https://raw.githubusercontent.com/ZedPL/zed-benchmarks/main/charts/';
const remoteUrls = [];

for (const src of chartUrls) {
  if (/^https?:\/\//i.test(src)) {
    assert.ok(
      src.startsWith(REMOTE_PREFIX),
      `W12: unexpected external chart URL ${src} (expected prefix ${REMOTE_PREFIX})`,
    );
    const filename = src.slice(REMOTE_PREFIX.length);
    assert.ok(
      PUBLISHED_REMOTE_CHARTS.has(filename),
      `W12: chart ${filename} (${src}) is not in the published ZedPL/zed-benchmarks/charts/ set`,
    );
    remoteUrls.push({ src, filename });
  } else if (!src.startsWith('data:')) {
    const localPath = path.join(siteRoot, src);
    const stat = await fs.stat(localPath);
    assert.ok(stat.isFile() && stat.size > 0, `W12: local chart asset missing or empty: ${localPath}`);
  }
}

// 4. Live HTTP verification (fails closed on 404; handles transient 503/429 bursts via backoff
//    + GitHub contents API fallback, and skips cleanly if ZED_OFFLINE=1 or network unreachable).
async function probeUrl(url) {
  const delays = [0, 300, 900];
  let lastStatus = 0;
  for (const delay of delays) {
    if (delay > 0) await new Promise((r) => setTimeout(r, delay));
    const ctrl = new AbortController();
    const timer = setTimeout(() => ctrl.abort(), 8000);
    try {
      const res = await fetch(url, { method: 'HEAD', signal: ctrl.signal });
      lastStatus = res.status;
      if (res.status === 200) return { ok: true, status: 200 };
      if (res.status === 404) return { ok: false, status: 404 };
      if (res.status !== 429 && res.status !== 502 && res.status !== 503) {
        return { ok: false, status: res.status };
      }
    } finally {
      clearTimeout(timer);
    }
  }
  return { ok: false, status: lastStatus, transient: true };
}

let liveChecked = 0;
let liveSkippedOffline = false;
if (process.env.ZED_OFFLINE !== '1' && remoteUrls.length > 0) {
  let manifestSet = null;
  const transientUrls = [];
  for (const { src, filename } of remoteUrls) {
    try {
      const res = await probeUrl(src);
      if (res.ok) {
        liveChecked += 1;
      } else if (res.status === 404) {
        assert.fail(`W12: chart URL returned HTTP 404: ${src}`);
      } else if (res.transient) {
        transientUrls.push({ src, filename, status: res.status });
      } else {
        assert.fail(`W12: chart URL returned unexpected HTTP ${res.status}: ${src}`);
      }
    } catch (err) {
      if (err?.name === 'AssertionError') throw err;
      liveSkippedOffline = true;
      break;
    }
  }

  if (!liveSkippedOffline && transientUrls.length > 0) {
    try {
      const ctrl = new AbortController();
      const timer = setTimeout(() => ctrl.abort(), 8000);
      try {
        const res = await fetch('https://api.github.com/repos/ZedPL/zed-benchmarks/contents/charts', {
          headers: { Accept: 'application/vnd.github+json', 'User-Agent': 'zed-site-test' },
          signal: ctrl.signal,
        });
        if (res.ok) {
          const items = await res.json();
          if (Array.isArray(items)) {
            manifestSet = new Set(items.map((x) => x.name));
          }
        }
      } finally {
        clearTimeout(timer);
      }
    } catch {
      // Network unavailable during fallback.
    }
    if (manifestSet) {
      for (const { src, filename } of transientUrls) {
        assert.ok(
          manifestSet.has(filename),
          `W12: chart ${filename} (${src}) is missing from live ZedPL/zed-benchmarks/charts/`,
        );
        liveChecked += 1;
      }
    }
  }
}

console.log(
  `W12_BENCHMARKS_CHARTS_OK (total=${chartUrls.size}, remote=${remoteUrls.length}, ` +
    `live_verified=${liveChecked}, offline_skip=${liveSkippedOffline})`,
);
