// Strict RED->GREEN unit test for CLAUDE_AUDIT W17 (`scripts/build_api_docs.sh` link resolver):
//   (a) Negative lookbehind before `[` in `tok_re` preserves `xs[i]`, `steps[n]`, `f()[i]`, `m[0][i]`
//       verbatim while still linking real `[i]` and `([n])` parameter references.
//   (b) Module-local declarations (`local helper(...)`) resolve directly after item parameters
//       (before other modules' public symbols of the same name).
//   (c) `BUILTINS["int"]` describes `int` as an arbitrary-precision signed integer (not 64-bit fixed).
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

const here = path.dirname(fileURLToPath(import.meta.url));
const repoRoot = path.resolve(here, '../..');
const buildApiScript = path.join(repoRoot, 'scripts/build_api_docs.sh');

const tmp = fs.mkdtempSync(path.join(os.tmpdir(), 'zed_w17_rtg_'));

try {
  const srcDir = path.join(tmp, 'src');
  const outDir = path.join(tmp, 'out');
  fs.mkdirSync(srcDir, { recursive: true });
  fs.mkdirSync(outDir, { recursive: true });

  const modASrc = path.join(srcDir, 'mod_a.zed');
  const modBSrc = path.join(srcDir, 'mod_b.zed');
  const modCSrc = path.join(srcDir, 'mod_c.zed');
  fs.writeFileSync(
    modASrc,
    'local helper(n: int) -> int = n + 1;\nread_idx(xs: [int], i: int, steps: [int], n: int) -> int = helper(i + n);\n',
  );
  fs.writeFileSync(modBSrc, 'helper(s: Utf8String) -> int = s.byte_len;\n');
  fs.writeFileSync(modCSrc, 'caller(s: Utf8String) -> int = helper(s);\n');

  const manifestPath = path.join(tmp, 'manifest.txt');
  fs.writeFileSync(
    manifestPath,
    `mod_a\t${modASrc}\nmod_b\t${modBSrc}\nmod_c\t${modCSrc}\n`,
  );

  // Minimal CSP-compliant CSS satisfying build_api_docs.sh theme checks.
  fs.writeFileSync(
    path.join(outDir, 'style.css'),
    ':root{--bg:#0c111b;--accent:#38bdf8;--muted:#94a3b8;--border:#334155;}'
      + 'html[data-theme="light"]{--bg:#f6f8fc;}'
      + '.doc-sym{color:var(--accent);}.doc-sym:hover{text-decoration:underline;}\n',
  );

  fs.writeFileSync(
    path.join(outDir, 'index.html'),
    '<!doctype html><html><head><link rel="stylesheet" href="style.css"></head>'
      + '<body><header><a class="nav-pill" href="../index.html">Zed Docs</a></header>'
      + '<main><a href="mod_a.html">mod_a</a><a href="mod_b.html">mod_b</a><a href="mod_c.html">mod_c</a></main>'
      + '</body></html>\n',
  );

  fs.writeFileSync(
    path.join(outDir, 'mod_a.html'),
    '<!doctype html><html><head><link rel="stylesheet" href="style.css"></head><body><main>'
      + '<header class="topic-header"><h1><code>mod_a</code></h1><div class="doc-body">Module A</div></header>'
      + '<article class="card api-item" id="fn-read_idx">'
      + '<pre class="sig-block"><code>read_idx(xs: [int], i: int, steps: [int], n: int) -&gt; int</code></pre>'
      + '<code class="param-chip" id="fn-read_idx-param-xs">xs</code>'
      + '<code class="param-chip" id="fn-read_idx-param-i">i</code>'
      + '<code class="param-chip" id="fn-read_idx-param-steps">steps</code>'
      + '<code class="param-chip" id="fn-read_idx-param-n">n</code>'
      + '<div class="doc-body">Reads xs[i] then steps[n], also f()[i] and m[0][i], using [i], ([n]), [helper], and [int].</div>'
      + '</article></main></body></html>\n',
  );

  fs.writeFileSync(
    path.join(outDir, 'mod_b.html'),
    '<!doctype html><html><head><link rel="stylesheet" href="style.css"></head><body><main>'
      + '<header class="topic-header"><h1><code>mod_b</code></h1><div class="doc-body">Module B</div></header>'
      + '<article class="card api-item" id="fn-helper">'
      + '<pre class="sig-block"><code>helper(s: Utf8String) -&gt; int</code></pre>'
      + '<code class="param-chip" id="fn-helper-param-s">s</code>'
      + '<div class="doc-body">Public helper taking [s] and returning [int].</div>'
      + '</article></main></body></html>\n',
  );

  fs.writeFileSync(
    path.join(outDir, 'mod_c.html'),
    '<!doctype html><html><head><link rel="stylesheet" href="style.css"></head><body><main>'
      + '<header class="topic-header"><h1><code>mod_c</code></h1><div class="doc-body">Module C</div></header>'
      + '<article class="card api-item" id="fn-caller">'
      + '<pre class="sig-block"><code>caller(s: Utf8String) -&gt; int</code></pre>'
      + '<code class="param-chip" id="fn-caller-param-s">s</code>'
      + '<div class="doc-body">Delegates to [helper] with [s].</div>'
      + '</article></main></body></html>\n',
  );

  const res = spawnSync(
    'bash',
    [buildApiScript, '--postprocess-only', '--strict-links', '--out', outDir, '--manifest', manifestPath],
    { cwd: repoRoot, encoding: 'utf8' },
  );
  assert.equal(res.status, 0, `build_api_docs.sh --postprocess-only failed:\n${res.stdout}\n${res.stderr}`);

  const modAHtml = fs.readFileSync(path.join(outDir, 'mod_a.html'), 'utf8');
  const modCHtml = fs.readFileSync(path.join(outDir, 'mod_c.html'), 'utf8');
  const indexHtml = fs.readFileSync(path.join(outDir, 'index.html'), 'utf8');

  // Case (a): Indexing expressions xs[i], steps[n], f()[i], m[0][i] must NOT be rewritten into links.
  assert.ok(
    modAHtml.includes('Reads xs[i] then steps[n], also f()[i] and m[0][i],'),
    `W17(a) FAIL: indexing brackets were corrupted in mod_a.html:\n${modAHtml}`,
  );
  assert.ok(
    modAHtml.includes('href="#fn-read_idx-param-i"') && modAHtml.includes('(<code>') === false,
    'W17(a): real [i] param link must still resolve',
  );
  assert.ok(
    modAHtml.includes('href="#fn-read_idx-param-n"'),
    'W17(a): real ([n]) param link inside parens must still resolve',
  );

  // Case (b): Module-local `local helper` in mod_a must beat mod_b's public `helper`.
  assert.ok(
    modAHtml.includes('<code class="doc-local-sym" title="local fn helper">helper</code>'),
    `W17(b) FAIL: [helper] in mod_a did not resolve to local fn helper:\n${modAHtml}`,
  );
  assert.ok(
    !modAHtml.includes('mod_b.html#fn-helper'),
    `W17(b) FAIL: [helper] in mod_a wrongly linked to mod_b.html#fn-helper:\n${modAHtml}`,
  );
  assert.ok(
    modCHtml.includes('href="mod_b.html#fn-helper"'),
    `W17(b): [helper] in mod_c (no local helper) must still link to mod_b.html#fn-helper`,
  );

  // Case (c): BUILTINS["int"] must describe arbitrary-precision signed integer, not fixed 64-bit.
  const wantIntDesc =
    'Built-in arbitrary-precision signed integer (inline 64-bit fast path with transparent BigInt promotion).';
  assert.ok(
    indexHtml.includes(wantIntDesc),
    `W17(c) FAIL: index.html missing accurate arbitrary-precision int description:\n${indexHtml}`,
  );
  assert.ok(
    !indexHtml.includes('Built-in signed 64-bit integer.'),
    'W17(c) FAIL: stale "Built-in signed 64-bit integer." still present in index.html',
  );
  assert.ok(
    modAHtml.includes(`title="${wantIntDesc}"`),
    `W17(c) FAIL: [int] anchor tooltip missing updated description:\n${modAHtml}`,
  );

  console.log('W17_API_DOC_LINKS_RTG_PASS');
} finally {
  fs.rmSync(tmp, { recursive: true, force: true });
}
