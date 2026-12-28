// Behavioral regression suite for CODEX_AUDIT.md D2 (P1 — Atomic Docs Site Regeneration):
// Verifies that scripts/update_docs_site_release.sh:
//   1. Never references unsupported `wasm32-unknown-unknown` and uses compatible WASM targets
//      (`wasm32-standalone` / `wasm32-wasi`) + compatible doc generation (`build_api_docs.sh`).
//   2. Stages BOTH WASM and API docs into temporary locations and validates ABI, indexes,
//      relative links, and anchors BEFORE touching the live site.
//   3. Preserves the previous site (BOTH `api/` AND `wasm/*`) byte-for-byte unchanged on any
//      generator failure, link-validation failure, or WASM ABI failure, leaving zero temp files.
//   4. Delegates cleanly to `scripts/build_api_docs.sh` when `zedc` rejects `doc --out <dir>`
//      (matching pure-Zed `zedc_full` single-file `doc` parser behavior) and atomically commits
//      only on full success.
import assert from 'node:assert/strict';
import fs from 'node:fs/promises';
import os from 'node:os';
import path from 'node:path';
import { spawn } from 'node:child_process';
import { fileURLToPath } from 'node:url';

const here = path.dirname(fileURLToPath(import.meta.url));
const repoRoot = path.resolve(here, '../..');
const updateScript = path.join(repoRoot, 'scripts/update_docs_site_release.sh');
const realPlaygroundWasm = path.join(repoRoot, 'docs/site/wasm/zed_playground.wasm');

function runCmd(cmd, args, opts = {}) {
  return new Promise((resolve, reject) => {
    const child = spawn(cmd, args, { env: opts.env, stdio: ['ignore', 'pipe', 'pipe'] });
    let stdout = '';
    let stderr = '';
    child.stdout.on('data', (d) => { stdout += d.toString(); });
    child.stderr.on('data', (d) => { stderr += d.toString(); });
    child.on('error', reject);
    child.on('close', (status) => resolve({ status, stdout, stderr }));
  });
}

async function createIsolatedSite(rootDir) {
  const siteDir = path.join(rootDir, 'site');
  const apiDir = path.join(siteDir, 'api');
  const wasmDir = path.join(siteDir, 'wasm');
  await fs.mkdir(apiDir, { recursive: true });
  await fs.mkdir(wasmDir, { recursive: true });

  await fs.writeFile(path.join(siteDir, 'index.html'), '<!doctype html><html><body>Playground</body></html>\n');
  await fs.writeFile(path.join(siteDir, 'styles.css'), 'body { color: #fff; }\n');
  await fs.copyFile(path.join(repoRoot, 'packaging/install.sh'), path.join(siteDir, 'install.sh'));
  await fs.copyFile(path.join(repoRoot, 'packaging/install.ps1'), path.join(siteDir, 'install.ps1'));
  await fs.copyFile(realPlaygroundWasm, path.join(wasmDir, 'zed_playground.wasm'));
  await fs.chmod(path.join(wasmDir, 'zed_playground.wasm'), 0o644);
  await fs.writeFile(path.join(wasmDir, 'playground_main.zed'), 'main() -> int = 0;\n');

  const sentinelWasi = Buffer.from([0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00]);
  await fs.writeFile(path.join(wasmDir, 'zedc-wasm32-wasi.wasm'), sentinelWasi);
  await fs.chmod(path.join(wasmDir, 'zedc-wasm32-wasi.wasm'), 0o644);

  const sentinelApiIndex = [
    '<!doctype html><html lang="en"><body>',
    '<a href="../index.html">Back</a>',
    '<a class="doc-sym-link" href="sentinel_mod.html#fn-keep">keep</a>',
    '</body></html>\n',
  ].join('');
  const sentinelApiMod = '<!doctype html><html><body><article id="fn-keep">SENTINEL_PREVIOUS_SITE</article></body></html>\n';
  await fs.writeFile(path.join(apiDir, 'index.html'), sentinelApiIndex);
  await fs.writeFile(path.join(apiDir, 'sentinel_mod.html'), sentinelApiMod);

  return { siteDir, apiDir, wasmDir, sentinelApiIndex, sentinelApiMod, sentinelWasi };
}

async function assertNoTempLeftovers(siteDir) {
  const top = await fs.readdir(siteDir);
  assert.ok(
    !top.some((n) => n.startsWith('.api-stage.') || n.startsWith('.api-old.')),
    `D2: leftover API temp entries in ${siteDir}: ${top.join(', ')}`,
  );
  const wasm = await fs.readdir(path.join(siteDir, 'wasm'));
  assert.ok(
    !wasm.some((n) => n.startsWith('.zed_playground.') || n.startsWith('.zedc-wasm32-wasi.')),
    `D2: leftover WASM temp entries in ${siteDir}/wasm: ${wasm.join(', ')}`,
  );
}

// 1. Static contract assertions on scripts/update_docs_site_release.sh
{
  const src = await fs.readFile(updateScript, 'utf8');
  assert.ok(!src.includes('wasm32-unknown-unknown'), 'D2: must never reference unsupported wasm32-unknown-unknown');
  assert.ok(src.includes('--target wasm32-wasi'), 'D2: must support compatible wasm32-wasi target');
  assert.ok(src.includes('--target wasm32-standalone'), 'D2: must keep wasm32-standalone target');
  assert.ok(src.includes('build_api_docs.sh'), 'D2: must integrate compatible scripts/build_api_docs.sh generator');
  assert.ok(!/rm\s+-rf\s+"\$API_DIR"/.test(src.split('# 4. Atomic commit phase')[0]), 'D2: must never delete $API_DIR before atomic commit');
}

const tmpDir = await fs.mkdtemp(path.join(os.tmpdir(), 'zed-d2-test-'));
try {
  const realWasmBuf = await fs.readFile(realPlaygroundWasm);

  // 2. Simulated generator failure preserves BOTH previous API docs AND previous WASM files unchanged.
  {
    const { siteDir, apiDir, wasmDir, sentinelApiIndex, sentinelApiMod, sentinelWasi } =
      await createIsolatedSite(path.join(tmpDir, 'case_gen_fail'));
    const newWasi = path.join(tmpDir, 'candidate_wasi.wasm');
    // Minimal valid empty WASM module with custom section so it differs from sentinelWasi
    const newWasiBuf = Buffer.from([
      0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00,
      0x00, 0x04, 0x02, 0x64, 0x32, 0x01,
    ]);
    await fs.writeFile(newWasi, newWasiBuf);

    const failingZedc = path.join(tmpDir, 'failing_zedc.sh');
    await fs.writeFile(
      failingZedc,
      '#!/usr/bin/env sh\necho "simulated generator crash" >&2\nexit 17\n',
      { mode: 0o755 },
    );

    const res = await runCmd(updateScript, [
      '--tag', 'v0.9.1',
      '--site-dir', siteDir,
      '--wasi-wasm', newWasi,
      '--playground-wasm', realPlaygroundWasm,
      '--zedc-bin', failingZedc,
      '--skip-npm-test',
    ]);
    assert.notEqual(res.status, 0, 'D2: simulated generator crash must exit non-zero');
    assert.equal(await fs.readFile(path.join(apiDir, 'index.html'), 'utf8'), sentinelApiIndex);
    assert.equal(await fs.readFile(path.join(apiDir, 'sentinel_mod.html'), 'utf8'), sentinelApiMod);
    assert.equal(
      Buffer.compare(await fs.readFile(path.join(wasmDir, 'zedc-wasm32-wasi.wasm')), sentinelWasi),
      0,
      'D2: previous WASI WASM must survive generator failure unchanged',
    );
    assert.equal(
      Buffer.compare(await fs.readFile(path.join(wasmDir, 'zed_playground.wasm')), realWasmBuf),
      0,
      'D2: previous playground WASM must survive generator failure unchanged',
    );
    await assertNoTempLeftovers(siteDir);
  }

  // 3. Pure-Zed `zedc_full` rejects `doc --out` -> delegates to `build_api_docs.sh`:
  //    (a) failing build_api_docs.sh leaves previous site intact,
  //    (b) broken-link build_api_docs.sh output is rejected pre-swap and leaves previous site intact,
  //    (c) valid build_api_docs.sh output atomically swaps into place!
  {
    const { siteDir, apiDir, wasmDir, sentinelApiIndex, sentinelApiMod, sentinelWasi } =
      await createIsolatedSite(path.join(tmpDir, 'case_fallback'));

    // Mimics real `zed/selfhost/zedc_full/cli_parse.zed:466`: rejects `--out` for `doc`,
    // and builds playground WASM on `--target wasm32-wasi` (while failing `wasm32-standalone`).
    const pureZedMock = path.join(tmpDir, 'mock_zedc_full.sh');
    await fs.writeFile(
      pureZedMock,
      [
        '#!/usr/bin/env sh',
        'set -eu',
        'cmd="${1:-}"',
        'if [ "$cmd" = "doc" ]; then',
        '  printf \'%s\\n\' "unknown flag \\`--out\\` for \\`doc\\`" >&2',
        '  exit 2',
        'fi',
        'if [ "$cmd" = "build" ]; then',
        '  tgt=""; out=""; prev=""',
        '  for a in "$@"; do',
        '    if [ "$prev" = "--target" ]; then tgt="$a"; fi',
        '    if [ "$prev" = "-o" ]; then out="$a"; fi',
        '    prev="$a"',
        '  done',
        '  if [ "$tgt" = "wasm32-standalone" ]; then',
        '    echo "(module)" > "$out"',
        '    exit 0',
        '  fi',
        '  if [ "$tgt" = "wasm32-wasi" ]; then',
        `    cp "${realPlaygroundWasm}" "$out"`,
        '    exit 0',
        '  fi',
        'fi',
        'exit 1',
        '',
      ].join('\n'),
      { mode: 0o755 },
    );

    const newWasi = path.join(tmpDir, 'candidate_wasi_ok.wasm');
    const newWasiBuf = Buffer.from([
      0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00,
      0x00, 0x04, 0x02, 0x6f, 0x6b, 0x01,
    ]);
    await fs.writeFile(newWasi, newWasiBuf);

    // 3a: build_api_docs.sh fails mid-generation
    const failingDocScript = path.join(tmpDir, 'fail_build_api_docs.sh');
    await fs.writeFile(
      failingDocScript,
      [
        '#!/usr/bin/env sh',
        'set -eu',
        'out=""; prev=""',
        'for a in "$@"; do',
        '  if [ "$prev" = "--out" ]; then out="$a"; fi',
        '  prev="$a"',
        'done',
        'mkdir -p "$out"',
        'echo "partial corrupt html" > "$out/index.html"',
        'echo "simulated build_api_docs failure" >&2',
        'exit 1',
        '',
      ].join('\n'),
      { mode: 0o755 },
    );
    const res3a = await runCmd(
      updateScript,
      ['--tag', 'v0.9.1', '--site-dir', siteDir, '--wasi-wasm', newWasi, '--zedc-bin', pureZedMock, '--skip-npm-test'],
      { env: { ...process.env, ZED_BUILD_API_DOCS_SCRIPT: failingDocScript } },
    );
    assert.notEqual(res3a.status, 0, 'D2: delegated build_api_docs.sh failure must exit non-zero');
    assert.equal(await fs.readFile(path.join(apiDir, 'index.html'), 'utf8'), sentinelApiIndex);
    assert.equal(await fs.readFile(path.join(apiDir, 'sentinel_mod.html'), 'utf8'), sentinelApiMod);
    assert.equal(Buffer.compare(await fs.readFile(path.join(wasmDir, 'zedc-wasm32-wasi.wasm')), sentinelWasi), 0);
    await assertNoTempLeftovers(siteDir);

    // 3b: build_api_docs.sh succeeds but emits a broken link -> validator must block swap!
    const brokenDocScript = path.join(tmpDir, 'broken_build_api_docs.sh');
    await fs.writeFile(
      brokenDocScript,
      [
        '#!/usr/bin/env sh',
        'set -eu',
        'out=""; prev=""',
        'for a in "$@"; do',
        '  if [ "$prev" = "--out" ]; then out="$a"; fi',
        '  prev="$a"',
        'done',
        'mkdir -p "$out"',
        'echo "body{}" > "$out/style.css"',
        'printf \'<a href="../index.html">Docs</a><a class="doc-sym-link" href="missing.html">broken</a>\\n\' > "$out/index.html"',
        '',
      ].join('\n'),
      { mode: 0o755 },
    );
    const res3b = await runCmd(
      updateScript,
      ['--tag', 'v0.9.1', '--site-dir', siteDir, '--wasi-wasm', newWasi, '--zedc-bin', pureZedMock, '--skip-npm-test'],
      { env: { ...process.env, ZED_BUILD_API_DOCS_SCRIPT: brokenDocScript } },
    );
    assert.notEqual(res3b.status, 0, 'D2: broken link in delegated build_api_docs.sh output must be rejected');
    assert.match(res3b.stderr, /broken relative link|failed validation/);
    assert.equal(await fs.readFile(path.join(apiDir, 'index.html'), 'utf8'), sentinelApiIndex);
    assert.equal(Buffer.compare(await fs.readFile(path.join(wasmDir, 'zedc-wasm32-wasi.wasm')), sentinelWasi), 0);
    await assertNoTempLeftovers(siteDir);

    // 3c: build_api_docs.sh emits valid site AND wasm32-wasi fallback builds valid playground WASM -> atomic swap!
    const validDocScript = path.join(tmpDir, 'valid_build_api_docs.sh');
    await fs.writeFile(
      validDocScript,
      [
        '#!/usr/bin/env sh',
        'set -eu',
        'out=""; prev=""',
        'for a in "$@"; do',
        '  if [ "$prev" = "--out" ]; then out="$a"; fi',
        '  prev="$a"',
        'done',
        'mkdir -p "$out"',
        'echo "body{color:#fff}" > "$out/style.css"',
        'printf \'<!doctype html><html><body><a href="../index.html">Docs</a><a class="doc-sym-link" href="zed_lib_demo.html#fn-ok">ok</a></body></html>\\n\' > "$out/index.html"',
        'printf \'<!doctype html><html><body><article id="fn-ok">FRESH_ATOMIC_SITE</article></body></html>\\n\' > "$out/zed_lib_demo.html"',
        '',
      ].join('\n'),
      { mode: 0o755 },
    );
    const res3c = await runCmd(
      updateScript,
      ['--tag', 'v0.9.1', '--site-dir', siteDir, '--wasi-wasm', newWasi, '--zedc-bin', pureZedMock, '--skip-npm-test'],
      { env: { ...process.env, ZED_BUILD_API_DOCS_SCRIPT: validDocScript } },
    );
    assert.equal(res3c.status, 0, `D2: valid delegated run must succeed, stderr=${res3c.stderr}`);
    const swappedMod = await fs.readFile(path.join(apiDir, 'zed_lib_demo.html'), 'utf8');
    assert.ok(swappedMod.includes('FRESH_ATOMIC_SITE'), 'D2: atomic swap must install newly validated API docs');
    await assert.rejects(
      () => fs.access(path.join(apiDir, 'sentinel_mod.html')),
      'D2: stale sentinel page must be atomically replaced on success',
    );
    assert.equal(
      Buffer.compare(await fs.readFile(path.join(wasmDir, 'zedc-wasm32-wasi.wasm')), newWasiBuf),
      0,
      'D2: staged WASI WASM must commit atomically on full success',
    );
    const pgMode = (await fs.stat(path.join(wasmDir, 'zed_playground.wasm'))).mode & 0o777;
    assert.equal(pgMode, 0o644, 'D2: committed playground WASM must preserve 0644 permissions');
    await assertNoTempLeftovers(siteDir);
  }

  // 4. Default 4-binary `--mode bins` release layout: host-only `zedc` rejects `doc` with
  //    "subcommand 'doc' is not available in host-only `zedc`" and rejects `--target`, while sibling
  //    `zedc-cross` compiles `playground_main.zed` -> must auto-delegate docs & use sibling `zedc-cross`.
  {
    const { siteDir, apiDir, wasmDir } =
      await createIsolatedSite(path.join(tmpDir, 'case_4bin_host_cross'));
    const binDir = path.join(tmpDir, 'mock_4bin');
    await fs.mkdir(binDir, { recursive: true });
    const hostZedc = path.join(binDir, 'zedc');
    const crossZedc = path.join(binDir, 'zedc-cross');
    await fs.writeFile(
      hostZedc,
      [
        '#!/usr/bin/env sh',
        'set -eu',
        'cmd="${1:-}"',
        'if [ "$cmd" = "doc" ]; then',
        '  printf \'%s\\n\' "error: subcommand \'doc\' is not available in host-only \\`zedc\\`" >&2',
        '  exit 2',
        'fi',
        'if [ "$cmd" = "build" ]; then',
        '  printf \'%s\\n\' "error: unrecognized option \'--target\'" >&2',
        '  exit 2',
        'fi',
        'exit 0',
        '',
      ].join('\n'),
      { mode: 0o755 },
    );
    await fs.writeFile(
      crossZedc,
      [
        '#!/usr/bin/env sh',
        'set -eu',
        'cmd="${1:-}"',
        'if [ "$cmd" = "build" ]; then',
        '  tgt=""; out=""; prev=""',
        '  for a in "$@"; do',
        '    if [ "$prev" = "--target" ]; then tgt="$a"; fi',
        '    if [ "$prev" = "-o" ]; then out="$a"; fi',
        '    prev="$a"',
        '  done',
        '  if [ "$tgt" = "wasm32-standalone" ]; then',
        `    cp "${realPlaygroundWasm}" "$out"`,
        '    exit 0',
        '  fi',
        'fi',
        'exit 1',
        '',
      ].join('\n'),
      { mode: 0o755 },
    );
    const validDoc4Bin = path.join(tmpDir, 'valid_build_api_docs_4bin.sh');
    await fs.writeFile(
      validDoc4Bin,
      [
        '#!/usr/bin/env sh',
        'set -eu',
        'out=""; prev=""',
        'for a in "$@"; do',
        '  if [ "$prev" = "--out" ]; then out="$a"; fi',
        '  prev="$a"',
        'done',
        'mkdir -p "$out"',
        'echo "body{color:#fff}" > "$out/style.css"',
        'printf \'<!doctype html><html><body><a href="../index.html">Docs</a><a class="doc-sym-link" href="m.html#fn-x">x</a></body></html>\\n\' > "$out/index.html"',
        'printf \'<!doctype html><html><body><article id="fn-x">FOUR_BIN_DELEGATED_OK</article></body></html>\\n\' > "$out/m.html"',
        '',
      ].join('\n'),
      { mode: 0o755 },
    );
    const res4 = await runCmd(
      updateScript,
      ['--tag', 'v0.9.1', '--site-dir', siteDir, '--zedc-bin', hostZedc, '--skip-npm-test'],
      { env: { ...process.env, ZED_BUILD_API_DOCS_SCRIPT: validDoc4Bin } },
    );
    assert.equal(res4.status, 0, `D2 4-bin host+cross run must succeed, stderr=${res4.stderr}`);
    const body4 = await fs.readFile(path.join(apiDir, 'm.html'), 'utf8');
    assert.ok(body4.includes('FOUR_BIN_DELEGATED_OK'), 'D2 4-bin auto-delegation must commit staged docs');
    assert.ok(res4.stdout.includes('zedc-cross'), 'D2 4-bin must use sibling zedc-cross for playground WASM');
    await assertNoTempLeftovers(siteDir);
  }
} finally {
  await fs.rm(tmpDir, { recursive: true, force: true });
}

console.log('DOCS_SITE_RELEASE_D2_TESTS_OK');
