// Fast regression suite for docs/site/api/ libzed HTML API docs, LSP-parity
// [symbol] hyperlink generation, Playground <-> API Docs navigation,
// scripts/update_docs_site_release.sh release automation, and version-free copy.
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

const here = path.dirname(fileURLToPath(import.meta.url));
const siteDir = path.resolve(here, '..');
const repoRoot = path.resolve(siteDir, '../..');
const apiDir = path.join(siteDir, 'api');
const buildApiScript = path.join(repoRoot, 'scripts/build_api_docs.sh');
const updateReleaseScript = path.join(repoRoot, 'scripts/update_docs_site_release.sh');
const realPlaygroundWasm = path.join(siteDir, 'wasm/zed_playground.wasm');

const STALE_VERSION_RE = /\bv0\.\d+\.\d+\b/i;
const STALE_HOST_OR_RUST_RE = /(?:crates\/zed(?:c|-)|target\/(?:release|debug)\/|cargo\s+(?:build|run|test)|\/(?:home|working_dir)\/)/i;

function runSync(cmd, args, opts = {}) {
  return spawnSync(cmd, args, {
    cwd: opts.cwd || repoRoot,
    env: opts.env || process.env,
    encoding: 'utf8',
  });
}

function assertBashSyntax(scriptPath) {
  const res = runSync('bash', ['-n', scriptPath]);
  assert.equal(res.status, 0, `bash -n failed for ${scriptPath}: ${res.stderr}`);
}

// ============================================================================
// 1. Bash syntax checks (no compiler builds)
// ============================================================================
assertBashSyntax(buildApiScript);
assertBashSyntax(updateReleaseScript);

// ============================================================================
// 2. docs/site/index.html: prominent direct api/index.html links next to the
//    Playground + strict version-free landing copy
// ============================================================================
{
  const indexHtml = fs.readFileSync(path.join(siteDir, 'index.html'), 'utf8');

  // Top navigation bar: #nav-api links directly to api/index.html right after #nav-docs (Playground)
  const navMatch = indexHtml.match(/<nav\b[^>]*class="topbar-nav"[^>]*>([\s\S]*?)<\/nav>/i);
  assert.ok(navMatch, 'docs/site/index.html must contain topbar-nav');
  const navHtml = navMatch[1];
  const docsIdx = navHtml.indexOf('id="nav-docs"');
  const apiIdx = navHtml.indexOf('id="nav-api"');
  assert.ok(docsIdx >= 0 && apiIdx > docsIdx, 'topbar-nav must place #nav-api right next to #nav-docs (Playground)');
  assert.match(
    navHtml,
    /<a\b[^>]*id="nav-api"[^>]*\bhref="(?:\.\/)?api\/index\.html"[^>]*>[^<]*API Docs[^<]*<\/a>/i,
    'topbar-nav #nav-api must link directly to api/index.html',
  );

  // Hero CTA: API Docs link right next to the primary Playground CTA
  const heroCtaMatch = indexHtml.match(/<div\b[^>]*class="hero-cta"[^>]*>([\s\S]*?)<\/div>/i);
  assert.ok(heroCtaMatch, 'docs/site/index.html must contain hero-cta');
  const heroCta = heroCtaMatch[1];
  const playCtaIdx = heroCta.indexOf('href="#showcase-overview"');
  const apiCtaIdx = heroCta.search(/href="(?:\.\/)?api\/index\.html"/);
  assert.ok(
    playCtaIdx >= 0 && apiCtaIdx > playCtaIdx,
    'hero-cta must link to api/index.html directly alongside the Playground CTA',
  );

  // Playground sidebar also exposes a direct link to api/index.html
  const sidebarMatch = indexHtml.match(/<aside\b[^>]*id="sidebar"[^>]*>([\s\S]*?)<\/aside>/i);
  assert.ok(sidebarMatch, 'docs/site/index.html must contain playground #sidebar');
  assert.match(
    sidebarMatch[1],
    /href="(?:\.\/)?api\/index\.html"/,
    'playground sidebar must provide a direct link to api/index.html',
  );

  // Version-free rule: no stale v0.x.y version numbers in non-changelog landing copy
  for (const rel of ['index.html', 'benchmarks.html', 'landing.js', 'app.js']) {
    const txt = fs.readFileSync(path.join(siteDir, rel), 'utf8');
    assert.ok(
      !STALE_VERSION_RE.test(txt),
      `version-free rule violated: stale version token found in docs/site/${rel}`,
    );
    assert.ok(
      !STALE_HOST_OR_RUST_RE.test(txt),
      `hygiene rule violated: host/Rust path found in docs/site/${rel}`,
    );
  }
}

// ============================================================================
// 3. Existing docs/site/api/ validation: index, zed/lib pages, [symbol] links,
//    zero broken local hrefs/anchors, and version-free chrome
// ============================================================================
{
  const apiIndexPath = path.join(apiDir, 'index.html');
  const apiCssPath = path.join(apiDir, 'style.css');
  assert.ok(fs.existsSync(apiIndexPath) && fs.statSync(apiIndexPath).size > 0, 'docs/site/api/index.html must exist and be non-empty');
  assert.ok(fs.existsSync(apiCssPath) && fs.statSync(apiCssPath).size > 0, 'docs/site/api/style.css must exist and be non-empty');

  const htmlFiles = fs.readdirSync(apiDir).filter((f) => f.endsWith('.html')).sort();
  const zedLibPages = htmlFiles.filter((f) => f.startsWith('zed_lib_'));
  assert.ok(zedLibPages.length >= 100, `expected >= 100 zed/lib API HTML pages, found ${zedLibPages.length}`);

  const idsByFile = new Map();
  const refsByFile = new Map();
  const idRe = /\bid="([^"]+)"/g;
  const hrefRe = /<(?:a|link)\b[^>]*\bhref="([^"]*)"/gi;
  const srcRe = /<(?:script|img)\b[^>]*\bsrc="([^"]*)"/gi;
  const symAnchorRe = /<a\b[^>]*\bclass="[^"]*\bdoc-sym-link\b[^"]*"[^>]*\bhref="([^"]+)"/gi;
  const paramAnchorRe = /<a\b[^>]*\bclass="[^"]*\bdoc-param\b[^"]*"[^>]*\bhref="#[^"]+-param-[^"]+"/gi;

  let totalSymLinks = 0;
  let totalParamLinks = 0;

  for (const fname of htmlFiles) {
    const full = path.join(apiDir, fname);
    const txt = fs.readFileSync(full, 'utf8');
    assert.ok(!STALE_HOST_OR_RUST_RE.test(txt), `docs/site/api/${fname}: stale Rust or host path leaked`);
    if (fname === 'index.html') {
      const chrome = (txt.match(/<title>[\s\S]*?<\/title>|<header\b[^>]*>[\s\S]*?<\/header>/gi) || []).join('\n');
      assert.ok(!STALE_VERSION_RE.test(chrome), 'docs/site/api/index.html chrome must be version-free');
    }

    const ids = new Set();
    for (const m of txt.matchAll(idRe)) {
      assert.ok(!ids.has(m[1]), `docs/site/api/${fname}: duplicate HTML id="${m[1]}"`);
      ids.add(m[1]);
    }
    idsByFile.set(fname, ids);

    const refs = [];
    for (const m of txt.matchAll(hrefRe)) refs.push(m[1]);
    for (const m of txt.matchAll(srcRe)) refs.push(m[1]);
    refsByFile.set(fname, refs);

    for (const m of txt.matchAll(symAnchorRe)) {
      if (m[1]) totalSymLinks += 1;
    }
    for (const _m of txt.matchAll(paramAnchorRe)) {
      totalParamLinks += 1;
    }
  }

  assert.ok(totalSymLinks >= 100, `expected >= 100 clickable [symbol] <a href> links, got ${totalSymLinks}`);
  assert.ok(totalParamLinks >= 100, `expected >= 100 clickable [param] <a href> links, got ${totalParamLinks}`);

  // Index links back to Playground/Docs (../index.html) and forward to zed_lib_*.html pages
  const idxRefs = refsByFile.get('index.html') || [];
  assert.ok(
    idxRefs.some((r) => r === '../index.html' || r.startsWith('../index.html#')),
    'docs/site/api/index.html must link back to ../index.html',
  );
  const linkedZedLib = new Set(idxRefs.map((r) => r.split('#')[0]).filter((r) => r.startsWith('zed_lib_') && r.endsWith('.html')));
  assert.equal(
    linkedZedLib.size,
    zedLibPages.length,
    `docs/site/api/index.html linked ${linkedZedLib.size} zed_lib pages, expected all ${zedLibPages.length}`,
  );

  // Verify ZERO broken local links or anchors across every page in docs/site/api/
  let verifiedLocalRefs = 0;
  const existsCache = new Map();
  const extIdsCache = new Map();
  for (const [fname, refs] of refsByFile.entries()) {
    for (const rawRef of refs) {
      const low = rawRef.trim().toLowerCase();
      assert.ok(low.length > 0, `docs/site/api/${fname}: empty href/src`);
      assert.ok(
        !low.startsWith('javascript:') && !low.startsWith('vbscript:') && !low.startsWith('data:'),
        `docs/site/api/${fname}: unsafe URI scheme in ${rawRef}`,
      );
      if (low.startsWith('http://') || low.startsWith('https://') || low.startsWith('mailto:')) {
        continue;
      }
      verifiedLocalRefs += 1;
      const hashIdx = rawRef.indexOf('#');
      const pathPart = hashIdx >= 0 ? rawRef.slice(0, hashIdx) : rawRef;
      const fragPart = hashIdx >= 0 ? rawRef.slice(hashIdx + 1) : '';
      if (!pathPart) {
        assert.ok(idsByFile.get(fname).has(fragPart), `docs/site/api/${fname}: broken same-page anchor #${fragPart}`);
      } else if (idsByFile.has(pathPart)) {
        if (fragPart) {
          assert.ok(
            idsByFile.get(pathPart).has(fragPart),
            `docs/site/api/${fname}: broken cross-page anchor ${rawRef}`,
          );
        }
      } else {
        const target = path.resolve(apiDir, pathPart);
        let exists = existsCache.get(target);
        if (exists === undefined) {
          exists = fs.existsSync(target);
          existsCache.set(target, exists);
        }
        assert.ok(exists, `docs/site/api/${fname}: broken local link ${rawRef} (missing ${target})`);
        if (fragPart && target.endsWith('.html')) {
          if (path.dirname(target) === apiDir) {
            const tbase = path.basename(target);
            assert.ok(
              idsByFile.get(tbase)?.has(fragPart),
              `docs/site/api/${fname}: broken cross-page anchor ${rawRef}`,
            );
          } else {
            let extIds = extIdsCache.get(target);
            if (!extIds) {
              const extTxt = fs.readFileSync(target, 'utf8');
              extIds = new Set([...extTxt.matchAll(idRe)].map((m) => m[1]));
              extIdsCache.set(target, extIds);
            }
            assert.ok(extIds.has(fragPart), `docs/site/api/${fname}: broken external anchor ${rawRef}`);
          }
        }
      }
    }
  }
  assert.ok(verifiedLocalRefs > 1000, `expected > 1000 verified local API refs, got ${verifiedLocalRefs}`);
}

// ============================================================================
// 4. scripts/build_api_docs.sh: manifest discovery (zed/lib/** + libzed) &
//    LSP-parity [symbol] link wiring + fail-closed broken-link checks
// ============================================================================
const tmpRoot = fs.mkdtempSync(path.join(os.tmpdir(), '39u_api_docs_test_'));
try {
  // 4a. --list-manifest --no-libzed covers ALL non-test zed/lib/** modules with zero test/host leaks
  const zedLibManifestRes = runSync(buildApiScript, ['--list-manifest', '--no-libzed']);
  assert.equal(zedLibManifestRes.status, 0, `build_api_docs.sh --list-manifest failed: ${zedLibManifestRes.stderr}`);
  const zedLibMods = zedLibManifestRes.stdout.trim().split('\n').filter(Boolean);
  assert.ok(zedLibMods.length >= 500, `expected >= 500 zed/lib modules, got ${zedLibMods.length}`);
  assert.ok(zedLibMods.every((p) => p.startsWith('zed/lib/') && p.endsWith('.zed')), 'all --no-libzed entries must be zed/lib/**/*.zed');
  assert.ok(!zedLibMods.some((p) => p.includes('/tests/') || /_(?:test|tests|pmu|bench|parity)\.zed$/.test(p)), 'manifest must exclude test/pmu/parity files');

  // 4b. --list-manifest --libzed-dir <fixture> discovers BOTH zed/lib/** and libzed/** with zero host paths
  const mockLibzed = path.join(tmpRoot, 'mock_libzed');
  fs.mkdirSync(path.join(mockLibzed, 'src/dsp/tests'), { recursive: true });
  fs.mkdirSync(path.join(mockLibzed, 'src/ml'), { recursive: true });
  fs.writeFileSync(path.join(mockLibzed, 'src/dsp/fft.zed'), '/// FFT helper.\nfft(x: [f64]) -> [f64] = x;\n');
  fs.writeFileSync(path.join(mockLibzed, 'src/dsp/tests/fft_tests.zed'), 'main() -> int = 0;\n');
  fs.writeFileSync(path.join(mockLibzed, 'src/ml/parity_driver.zed'), 'main() -> int = 0;\n');
  fs.writeFileSync(path.join(mockLibzed, 'src/ml/test_smoke.zed'), 'main() -> int = 0;\n');
  fs.writeFileSync(path.join(mockLibzed, 'src/ml/linear.zed'), '/// Linear model.\nfit(xs: [f64]) -> f64 = 0.0;\n');

  const combinedRes = runSync(buildApiScript, ['--list-manifest', '--libzed-dir', mockLibzed]);
  assert.equal(combinedRes.status, 0, `build_api_docs.sh --libzed-dir failed: ${combinedRes.stderr}`);
  const combinedMods = combinedRes.stdout.trim().split('\n').filter(Boolean);
  assert.ok(combinedMods.includes('libzed/dsp/fft.zed'), 'manifest must include libzed/dsp/fft.zed');
  assert.ok(combinedMods.includes('libzed/ml/linear.zed'), 'manifest must include libzed/ml/linear.zed');
  assert.ok(!combinedMods.some((p) => p.includes('fft_tests') || p.includes('parity_driver') || p.includes('test_smoke')), 'libzed manifest must exclude test and parity driver files');
  assert.ok(!combinedMods.some((p) => p.startsWith('/')), 'manifest must emit clean relative paths (zero host paths)');

  // If external /home/luke/Work/libzed exists on this host, default auto-discovery includes it too!
  if (fs.existsSync('/home/luke/Work/libzed/src')) {
    const autoRes = runSync(buildApiScript, ['--list-manifest']);
    assert.equal(autoRes.status, 0, `default --list-manifest failed: ${autoRes.stderr}`);
    const autoMods = autoRes.stdout.trim().split('\n').filter(Boolean);
    assert.ok(autoMods.some((p) => p.startsWith('zed/lib/')), 'default manifest must include zed/lib/**');
    assert.ok(autoMods.some((p) => p.startsWith('libzed/')), 'default manifest must auto-discover external libzed when present');
    assert.ok(!autoMods.some((p) => p.startsWith('/home/')), 'default manifest must never leak /home/ host paths');
  }

  // 4c. --postprocess-only --strict-links verifies LSP-parity [symbol] link resolution, hover titles,
  //     code/fence preservation, CSP api.js externalization, and builtin anchors!
  const synthOut = path.join(tmpRoot, 'synth_api');
  fs.mkdirSync(synthOut, { recursive: true });
  const baseCss = ':root{--bg:#0c111b;--accent:#38bdf8;}html[data-theme="light"]{--bg:#f6f8fc;}.doc-sym{color:#38bdf8;}.doc-sym:hover{opacity:.8;}';
  fs.writeFileSync(path.join(synthOut, 'style.css'), baseCss);

  const inlineJs = '<script>(function(){window.__apiInit=true;})();</script>';
  fs.writeFileSync(
    path.join(synthOut, 'index.html'),
    [
      '<!doctype html><html lang="en"><head><link rel="stylesheet" href="style.css"><title>Zed API</title></head><body>',
      '<header class="topbar"><a class="nav-pill" href="../index.html">Zed Docs</a><a class="nav-pill" href="index.html">API Index</a></header>',
      '<main><a class="doc-sym" href="zed_lib_alpha.html"><code>zed.lib.alpha</code></a>',
      '<a class="doc-sym" href="libzed_beta.html"><code>libzed.beta</code></a></main>',
      inlineJs,
      '</body></html>',
    ].join(''),
  );

  // Module 1: defines duplicate Config + function referencing [cfg], [Config], [Config.limit],
  // [cfg.limit], [beta.Config], [beta::helper], [Utf8String], inline `[NoLink]`, fenced `[NoLink]`,
  // and markdown [Zed](https://zedpl.org/).
  fs.writeFileSync(
    path.join(synthOut, 'zed_lib_alpha.html'),
    [
      '<!doctype html><html lang="en"><head><link rel="stylesheet" href="style.css"></head><body>',
      '<header class="topic-header"><h1><code>zed.lib.alpha</code></h1>',
      '<div class="doc-body">See [libzed.beta] and [Config] for options.</div></header>',
      '<article class="card api-item" id="struct-Config"><pre class="sig-block"><code>struct Config { limit: int }</code></pre>',
      '<div class="param-list"><code class="param-chip" id="struct-Config-param-limit">limit</code></div>',
      '<div class="doc-body">Alpha config with [limit] cap.</div></article>',
      '<article class="card api-item" id="fn-run"><pre class="sig-block"><code>run(cfg: Config, name: Utf8String) -&gt; int</code></pre>',
      '<div class="param-list"><code class="param-chip" id="fn-run-param-cfg">cfg</code><code class="param-chip" id="fn-run-param-name">name</code></div>',
      '<div class="doc-body">Uses [cfg], [Config], [Config::limit], [cfg.limit], [beta.Config], [beta::helper], and [Utf8String]. ',
      'Ignore `[FakeInline]` and ```zed\n[FakeFence]\n``` and <a href="https://zedpl.org/">Zed</a>.</div></article>',
      inlineJs,
      '</body></html>',
    ].join(''),
  );

  // Module 2: also defines Config (testing same-module precedence vs qualified disambiguation!) and helper()
  fs.writeFileSync(
    path.join(synthOut, 'libzed_beta.html'),
    [
      '<!doctype html><html lang="en"><head><link rel="stylesheet" href="style.css"></head><body>',
      '<header class="topic-header"><h1><code>libzed.beta</code></h1></header>',
      '<article class="card api-item" id="struct-Config"><pre class="sig-block"><code>struct Config { mode: int }</code></pre>',
      '<div class="param-list"><code class="param-chip" id="struct-Config-param-mode">mode</code></div>',
      '<div class="doc-body">Beta config [Config] with [mode] and [Bytes].</div></article>',
      '<article class="card api-item" id="fn-helper"><pre class="sig-block"><code>helper(x: int) -&gt; int</code></pre>',
      '<div class="param-list"><code class="param-chip" id="fn-helper-param-x">x</code></div>',
      '<div class="doc-body">Doubles [x].</div></article>',
      inlineJs,
      '</body></html>',
    ].join(''),
  );

  const postOk = runSync(buildApiScript, ['--postprocess-only', '--strict-links', '--out', synthOut]);
  assert.equal(postOk.status, 0, `postprocess-only --strict-links failed: ${postOk.stderr}\n${postOk.stdout}`);

  const alphaAfter = fs.readFileSync(path.join(synthOut, 'zed_lib_alpha.html'), 'utf8');
  const idxAfter = fs.readFileSync(path.join(synthOut, 'index.html'), 'utf8');
  assert.ok(fs.existsSync(path.join(synthOut, 'api.js')), 'build_api_docs.sh must externalize inline script into api.js');
  assert.ok(alphaAfter.includes('<script src="api.js" defer></script>'), 'pages must load externalized api.js');
  assert.ok(!/<script>/.test(alphaAfter), 'pages must have zero inline <script> tags');
  assert.ok(alphaAfter.includes('href="#fn-run-param-cfg"'), '[cfg] must link to owning param anchor');
  assert.ok(alphaAfter.includes('href="#struct-Config" title="struct Config { limit: int }"'), 'same-module [Config] must win with LSP hover signature tooltip');
  assert.ok(alphaAfter.includes('href="#struct-Config-param-limit"'), '[Config::limit] and [cfg.limit] must link to struct field anchor');
  assert.ok(alphaAfter.includes('href="libzed_beta.html#struct-Config" title="struct Config { mode: int }"'), '[beta.Config] must link cross-module to libzed_beta.html#struct-Config');
  assert.ok(alphaAfter.includes('href="libzed_beta.html#fn-helper" title="helper(x: int) -&gt; int"'), '[beta::helper] must link cross-module with hover signature');
  assert.ok(alphaAfter.includes('href="index.html#builtin-Utf8String"'), '[Utf8String] must link to index.html#builtin-Utf8String');
  assert.ok(idxAfter.includes('id="builtin-Utf8String"') && idxAfter.includes('id="builtin-Bytes"'), 'index.html must emit #builtin-* anchors for used builtins');
  assert.ok(alphaAfter.includes('`[FakeInline]`') && alphaAfter.includes('[FakeFence]'), 'inline code and fenced code blocks must NOT be turned into links');

  // 4d. Negative control: unresolved [NoSuchSym] MUST fail under --strict-links!
  const synthBadSym = path.join(tmpRoot, 'synth_bad_sym');
  fs.cpSync(synthOut, synthBadSym, { recursive: true });
  fs.writeFileSync(
    path.join(synthBadSym, 'zed_lib_alpha.html'),
    alphaAfter.replace('Doubles', 'Missing [NoSuchSym]').replace('Alpha config', 'Alpha config [NoSuchSym]'),
  );
  const badSymRes = runSync(buildApiScript, ['--postprocess-only', '--strict-links', '--out', synthBadSym]);
  assert.notEqual(badSymRes.status, 0, 'unresolved [NoSuchSym] must fail closed under --strict-links');
  assert.match(badSymRes.stderr, /unresolved doc link \[NoSuchSym\]/);

  // 4e. Negative control: broken local href MUST fail even without --strict-links!
  const synthBrokenHref = path.join(tmpRoot, 'synth_broken_href');
  fs.cpSync(synthOut, synthBrokenHref, { recursive: true });
  fs.writeFileSync(
    path.join(synthBrokenHref, 'zed_lib_alpha.html'),
    alphaAfter.replace('</body>', '<a href="does_not_exist.html">broken</a></body>'),
  );
  const brokenHrefRes = runSync(buildApiScript, ['--postprocess-only', '--out', synthBrokenHref]);
  assert.notEqual(brokenHrefRes.status, 0, 'broken relative href must fail closed');
  assert.match(brokenHrefRes.stderr, /broken relative link/);

  // ==========================================================================
  // 5. scripts/update_docs_site_release.sh: invokes build_api_docs.sh with
  //    --libzed-dir, updates playground Wasm, and keeps API landing version-free
  // ==========================================================================
  const updaterSrc = fs.readFileSync(updateReleaseScript, 'utf8');
  assert.ok(updaterSrc.includes('build_api_docs.sh'), 'update_docs_site_release.sh must invoke build_api_docs.sh');
  assert.ok(updaterSrc.includes('--libzed-dir'), 'update_docs_site_release.sh must forward --libzed-dir');
  assert.ok(updaterSrc.includes('zed_playground.wasm') && updaterSrc.includes('zedc-wasm32-wasi.wasm'), 'update_docs_site_release.sh must update playground & WASI Wasm');
  assert.ok(!updaterSrc.includes('ZedPL API Documentation (${SAFE_TAG})'), 'update_docs_site_release.sh must NOT leak release version tags into API landing HTML');

  // Behavioral check: delegated build_api_docs.sh receives --libzed-dir AND commits both API docs + WASM!
  const relSite = path.join(tmpRoot, 'rel_site');
  fs.mkdirSync(path.join(relSite, 'api'), { recursive: true });
  fs.mkdirSync(path.join(relSite, 'wasm'), { recursive: true });
  fs.writeFileSync(path.join(relSite, 'index.html'), '<!doctype html><html><body><a href="api/index.html">API</a></body></html>\n');
  fs.writeFileSync(path.join(relSite, 'styles.css'), 'body{}\n');
  fs.copyFileSync(path.join(repoRoot, 'packaging/install.sh'), path.join(relSite, 'install.sh'));
  fs.copyFileSync(path.join(repoRoot, 'packaging/install.ps1'), path.join(relSite, 'install.ps1'));
  fs.copyFileSync(realPlaygroundWasm, path.join(relSite, 'wasm/zed_playground.wasm'));
  fs.writeFileSync(path.join(relSite, 'wasm/playground_main.zed'), 'main() -> int = 0;\n');
  fs.writeFileSync(path.join(relSite, 'api/index.html'), '<!doctype html><html><body><a href="../index.html">Docs</a><a class="doc-sym-link" href="old.html#fn-old">old</a></body></html>\n');
  fs.writeFileSync(path.join(relSite, 'api/old.html'), '<!doctype html><html><body><article id="fn-old">OLD</article></body></html>\n');

  const candidateWasi = path.join(tmpRoot, 'cand_wasi.wasm');
  const candidateWasiBytes = Buffer.from([0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00, 0x00, 0x04, 0x02, 0x33, 0x39, 0x75]);
  fs.writeFileSync(candidateWasi, candidateWasiBytes);

  const mockZedc = path.join(tmpRoot, 'mock_zedc.sh');
  fs.writeFileSync(
    mockZedc,
    [
      '#!/usr/bin/env sh',
      'set -eu',
      'if [ "${1:-}" = "doc" ]; then',
      '  printf \'%s\\n\' "unknown flag \\`--out\\` for \\`doc\\`" >&2',
      '  exit 2',
      'fi',
      'if [ "${1:-}" = "build" ]; then',
      '  out=""; prev=""',
      '  for a in "$@"; do if [ "$prev" = "-o" ]; then out="$a"; fi; prev="$a"; done',
      `  cp "${realPlaygroundWasm}" "$out"`,
      '  exit 0',
      'fi',
      'exit 1',
      '',
    ].join('\n'),
    { mode: 0o755 },
  );

  const spyLog = path.join(tmpRoot, 'build_api_spy.log');
  const spyBuildApi = path.join(tmpRoot, 'spy_build_api_docs.sh');
  fs.writeFileSync(
    spyBuildApi,
    [
      '#!/usr/bin/env sh',
      'set -eu',
      `printf '%s\\n' "$*" > "${spyLog}"`,
      'out=""; prev=""',
      'for a in "$@"; do if [ "$prev" = "--out" ]; then out="$a"; fi; prev="$a"; done',
      'mkdir -p "$out"',
      'echo "body{}" > "$out/style.css"',
      'printf \'<!doctype html><html><head><title>Zed &amp; libzed API</title></head><body><a href="../index.html">Docs</a><a class="doc-sym-link" href="libzed_dsp_fft.html#fn-fft"><code>fft</code></a></body></html>\\n\' > "$out/index.html"',
      'printf \'<!doctype html><html><body><article id="fn-fft">FFT_UPDATED</article></body></html>\\n\' > "$out/libzed_dsp_fft.html"',
      '',
    ].join('\n'),
    { mode: 0o755 },
  );

  const relRes = runSync(
    updateReleaseScript,
    [
      '--tag', 'v0.9.9',
      '--site-dir', relSite,
      '--zedc-bin', mockZedc,
      '--wasi-wasm', candidateWasi,
      '--libzed-dir', mockLibzed,
      '--skip-npm-test',
    ],
    { env: { ...process.env, ZED_BUILD_API_DOCS_SCRIPT: spyBuildApi } },
  );
  assert.equal(relRes.status, 0, `update_docs_site_release.sh delegated run failed: ${relRes.stderr}`);
  const spyArgs = fs.readFileSync(spyLog, 'utf8');
  assert.ok(spyArgs.includes('--strict-links'), 'must pass --strict-links to build_api_docs.sh');
  assert.ok(spyArgs.includes(`--libzed-dir ${mockLibzed}`), `must forward --libzed-dir to build_api_docs.sh; got: ${spyArgs}`);
  assert.ok(fs.readFileSync(path.join(relSite, 'api/libzed_dsp_fft.html'), 'utf8').includes('FFT_UPDATED'), 'updated libzed API page must be swapped in');
  assert.equal(Buffer.compare(fs.readFileSync(path.join(relSite, 'wasm/zedc-wasm32-wasi.wasm')), candidateWasiBytes), 0, 'WASI wasm must be atomically updated');
  assert.equal(Buffer.compare(fs.readFileSync(path.join(relSite, 'wasm/zed_playground.wasm')), fs.readFileSync(realPlaygroundWasm)), 0, 'playground wasm must be atomically updated');

  // Negative check: leaking a version tag into API index <title>/<h1> must fail closed pre-swap!
  const leakyBuildApi = path.join(tmpRoot, 'leaky_build_api_docs.sh');
  fs.writeFileSync(
    leakyBuildApi,
    [
      '#!/usr/bin/env sh',
      'set -eu',
      'out=""; prev=""',
      'for a in "$@"; do if [ "$prev" = "--out" ]; then out="$a"; fi; prev="$a"; done',
      'mkdir -p "$out"',
      'echo "body{}" > "$out/style.css"',
      'printf \'<!doctype html><html><head><title>Zed API (v0.9.0)</title></head><body><a href="../index.html">Docs</a><a class="doc-sym-link" href="libzed_dsp_fft.html#fn-fft">fft</a></body></html>\\n\' > "$out/index.html"',
      'printf \'<!doctype html><html><body><article id="fn-fft">LEAK</article></body></html>\\n\' > "$out/libzed_dsp_fft.html"',
      '',
    ].join('\n'),
    { mode: 0o755 },
  );
  const leakyRes = runSync(
    updateReleaseScript,
    ['--tag', 'v0.9.9', '--site-dir', relSite, '--zedc-bin', mockZedc, '--libzed-dir', mockLibzed, '--skip-npm-test'],
    { env: { ...process.env, ZED_BUILD_API_DOCS_SCRIPT: leakyBuildApi } },
  );
  assert.notEqual(leakyRes.status, 0, 'version number leaked into API landing title/heading must be rejected');
  assert.match(leakyRes.stderr, /stale version number leaked|failed validation/);
  assert.ok(fs.readFileSync(path.join(relSite, 'api/libzed_dsp_fft.html'), 'utf8').includes('FFT_UPDATED'), 'prior API site must remain intact on version-leak rejection');

  // Verify staged zedc doc --out fallback index.html is version-free!
  const docOutZedc = path.join(tmpRoot, 'doc_out_zedc.sh');
  fs.writeFileSync(
    docOutZedc,
    [
      '#!/usr/bin/env sh',
      'set -eu',
      'if [ "${1:-}" = "doc" ]; then',
      '  out=""; prev=""',
      '  for a in "$@"; do if [ "$prev" = "--out" ]; then out="$a"; fi; prev="$a"; done',
      '  mkdir -p "$out"',
      '  printf \'<!doctype html><html><body><a href="../index.html">Back</a><a class="doc-sym-link" href="#fn-ok"><code>ok</code></a><article id="fn-ok">OK</article></body></html>\\n\' > "$out/index.html"',
      '  exit 0',
      'fi',
      'exit 1',
      '',
    ].join('\n'),
    { mode: 0o755 },
  );
  const stagedRes = runSync(updateReleaseScript, [
    '--tag', 'v0.9.9',
    '--site-dir', relSite,
    '--zedc-bin', docOutZedc,
    '--playground-wasm', realPlaygroundWasm,
    '--libzed-dir', mockLibzed,
    '--skip-npm-test',
  ]);
  assert.equal(stagedRes.status, 0, `staged zedc doc run failed: ${stagedRes.stderr}`);
  const stagedIndex = fs.readFileSync(path.join(relSite, 'api/index.html'), 'utf8');
  assert.ok(!STALE_VERSION_RE.test(stagedIndex), `staged api/index.html must be version-free, got: ${stagedIndex}`);
  assert.ok(stagedIndex.includes('./libzed/index.html'), 'staged api/index.html must link ./libzed/index.html when libzed is present');
  assert.ok(stagedIndex.includes('../index.html'), 'staged api/index.html must link back to ../index.html');

  // S4 negative control: drifted TextMate <-> VS Code extension assets must fail closed BEFORE swapping.
  const driftExtRoot = path.join(tmpRoot, 'ext_drift_root');
  fs.mkdirSync(path.join(driftExtRoot, 'editors/textmate/snippets'), { recursive: true });
  fs.mkdirSync(path.join(driftExtRoot, 'zed/tooling/vscode_ext/syntaxes'), { recursive: true });
  fs.mkdirSync(path.join(driftExtRoot, 'zed/tooling/vscode_ext/snippets'), { recursive: true });
  fs.copyFileSync(
    path.join(repoRoot, 'editors/textmate/zed.tmLanguage.json'),
    path.join(driftExtRoot, 'editors/textmate/zed.tmLanguage.json'),
  );
  fs.copyFileSync(
    path.join(repoRoot, 'editors/textmate/language-configuration.json'),
    path.join(driftExtRoot, 'editors/textmate/language-configuration.json'),
  );
  fs.copyFileSync(
    path.join(repoRoot, 'editors/textmate/snippets/zed.json'),
    path.join(driftExtRoot, 'editors/textmate/snippets/zed.json'),
  );
  fs.copyFileSync(
    path.join(repoRoot, 'zed/tooling/vscode_ext/syntaxes/zed.tmLanguage.json'),
    path.join(driftExtRoot, 'zed/tooling/vscode_ext/syntaxes/zed.tmLanguage.json'),
  );
  fs.copyFileSync(
    path.join(repoRoot, 'zed/tooling/vscode_ext/language-configuration.json'),
    path.join(driftExtRoot, 'zed/tooling/vscode_ext/language-configuration.json'),
  );
  // Drift snippets/zed.json so the pre-swap S4 gate must reject the release update.
  fs.writeFileSync(path.join(driftExtRoot, 'zed/tooling/vscode_ext/snippets/zed.json'), '{}\n');
  const driftRes = runSync(
    updateReleaseScript,
    [
      '--tag', 'v0.9.9',
      '--site-dir', relSite,
      '--zedc-bin', docOutZedc,
      '--playground-wasm', realPlaygroundWasm,
      '--libzed-dir', mockLibzed,
      '--skip-npm-test',
    ],
    { env: { ...process.env, ZED_EXT_ASSET_ROOT: driftExtRoot } },
  );
  assert.notEqual(
    driftRes.status,
    0,
    'S4: update_docs_site_release.sh must fail closed when VS Code extension assets drift from editors/textmate/',
  );
} finally {
  fs.rmSync(tmpRoot, { recursive: true, force: true });
}

console.log('API_DOCS_AND_LINKS_TESTS_OK');
