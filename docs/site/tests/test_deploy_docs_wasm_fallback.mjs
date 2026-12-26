// Regression suite for Deploy Docs CI (51950663971) WASM validation & legacy v0.9.0
// bootstrap fallback in scripts/update_docs_site_release.sh & scripts/update_playground_wasm.sh.
//
// Verifies:
//   1. Fresh compilation via --target wasm32-standalone (pure-Zed v0.9.1+) is ALWAYS
//      preferred when supported by the host zedc binary (even when --wasi-wasm is present).
//   2. When an older v0.9.0 bootstrap host zedc lacks wasm32-standalone (and fails
//      wasm32-wasi/wasm32-wasip1/wasm due to pe_coff_tables.zed or missing wat2wasm),
//      a valid \0asm\1\0\0\0 release zedc-wasm32-wasi.wasm is validated (header + section
//      framing + WebAssembly.Module) and staged cleanly, while ABI-verified playground
//      and API assets are preserved (or upgraded from unified pure-Zed WASM).
//   3. Invalid/corrupt .wasm artifacts (bad magic, truncated section, bad section id,
//      invalid bytecode), missing --wasi-wasm, corrupt existing zed_playground.wasm, and
//      genuine modern-compiler errors all FAIL CLOSED leaving the existing site untouched
//      and zero temp files behind — even without wasm-validate/wat2wasm on PATH.
import assert from 'node:assert/strict';
import fs from 'node:fs/promises';
import os from 'node:os';
import path from 'node:path';
import { spawn } from 'node:child_process';
import { fileURLToPath, pathToFileURL } from 'node:url';

import { validatePlaygroundWasmArtifact } from '../runtime/playground_wasm.js';

const here = path.dirname(fileURLToPath(import.meta.url));
const siteRoot = path.resolve(here, '..');
const repoRoot = path.resolve(siteRoot, '../..');
const updateScript = path.join(repoRoot, 'scripts/update_docs_site_release.sh');
const wrapperScript = path.join(repoRoot, 'scripts/update_playground_wasm.sh');
const deployWorkflow = path.join(repoRoot, '.github/workflows/deploy-docs-firebase.yml');
const realPlaygroundWasm = path.join(siteRoot, 'wasm/zed_playground.wasm');

function runCmd(cmd, args, opts = {}) {
  return new Promise((resolve, reject) => {
    const child = spawn(cmd, args, {
      cwd: opts.cwd || repoRoot,
      env: opts.env || process.env,
      stdio: ['ignore', 'pipe', 'pipe'],
    });
    let stdout = '';
    let stderr = '';
    child.stdout.on('data', (d) => { stdout += d.toString(); });
    child.stderr.on('data', (d) => { stderr += d.toString(); });
    child.on('error', reject);
    child.on('close', (status, signal) => resolve({ status, signal, stdout, stderr }));
  });
}

function lebU32(n) {
  const out = [];
  let v = n >>> 0;
  do {
    let b = v & 0x7f;
    v >>>= 7;
    if (v !== 0) b |= 0x80;
    out.push(b);
  } while (v !== 0);
  return out;
}

function sec(id, payload) {
  return [id, ...lebU32(payload.length), ...payload];
}

function wasmStr(s) {
  const bytes = Array.from(Buffer.from(s, 'utf8'));
  return [...lebU32(bytes.length), ...bytes];
}

// Builds a valid minimal WASI CLI module matching v0.9.0's zedc-wasm32-wasi.wasm shape:
// imports wasi_snapshot_preview1.fd_write, exports memory, main, and _start.
function buildMinimalWasiCliWasm(tagName = 'wasi-v090') {
  // Type 0: (i32, i32, i32, i32) -> i32  [fd_write]
  // Type 1: () -> ()                     [_start, main]
  const typeSec = sec(1, [
    2,
    0x60, 4, 0x7f, 0x7f, 0x7f, 0x7f, 1, 0x7f,
    0x60, 0, 0,
  ]);
  const importSec = sec(2, [
    1,
    ...wasmStr('wasi_snapshot_preview1'),
    ...wasmStr('fd_write'),
    0x00, 0,
  ]);
  const funcSec = sec(3, [2, 1, 1]);
  const memSec = sec(5, [1, 0x00, 1]);
  const expSec = sec(7, [
    3,
    ...wasmStr('memory'), 0x02, 0,
    ...wasmStr('main'), 0x00, 1,
    ...wasmStr('_start'), 0x00, 2,
  ]);
  const codeSec = sec(10, [
    2,
    2, 0, 0x0b,
    2, 0, 0x0b,
  ]);
  const customPayload = [...wasmStr(tagName), 0x40, 0x0f];
  const customSec = sec(0, customPayload);
  return Buffer.from([
    0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00,
    ...typeSec,
    ...importSec,
    ...funcSec,
    ...memSec,
    ...expSec,
    ...codeSec,
    ...customSec,
  ]);
}

// Builds a valid standalone WASM module exporting only memory + main (no playground ABI),
// matching what legacy v0.9.0 produces even if wat2wasm is installed.
function buildMinimalMainOnlyWasm() {
  const typeSec = sec(1, [1, 0x60, 0, 1, 0x7f]);
  const funcSec = sec(3, [1, 0]);
  const memSec = sec(5, [1, 0x00, 1]);
  const expSec = sec(7, [
    2,
    ...wasmStr('memory'), 0x02, 0,
    ...wasmStr('main'), 0x00, 0,
  ]);
  const codeSec = sec(10, [1, 4, 0, 0x41, 0, 0x0b]);
  return Buffer.from([
    0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00,
    ...typeSec,
    ...funcSec,
    ...memSec,
    ...expSec,
    ...codeSec,
  ]);
}

// Appends a valid custom section to a real playground WASM so tests can prove
// byte-level replacement while preserving the full real playground ABI.
function appendCustomSection(wasmBuf, secName, payloadByte = 0x42) {
  const payload = [...wasmStr(secName), payloadByte];
  return Buffer.concat([wasmBuf, Buffer.from(sec(0, payload))]);
}

// Creates a PATH directory containing standard shell utilities + Node.js,
// explicitly OMITTING wasm-validate and wat2wasm to match ubuntu-latest CI.
async function createNoWabtBinDir(baseDir) {
  const binDir = path.join(baseDir, 'no_wabt_bin');
  await fs.mkdir(binDir, { recursive: true });
  await fs.symlink(process.execPath, path.join(binDir, 'node'));

  const tools = [
    'awk', 'bash', 'cat', 'chmod', 'cmp', 'cp', 'cut', 'diff', 'dirname',
    'env', 'getent', 'grep', 'id', 'ls', 'mkdir', 'mktemp', 'mv', 'rm',
    'sed', 'sh', 'tr',
  ];
  const searchDirs = (process.env.PATH || '/usr/bin:/bin').split(':').filter(Boolean);
  for (const tool of tools) {
    for (const dir of searchDirs) {
      const cand = path.join(dir, tool);
      try {
        await fs.access(cand, fs.constants.X_OK);
        await fs.symlink(cand, path.join(binDir, tool));
        break;
      } catch {
        // continue
      }
    }
  }
  return binDir;
}

async function createIsolatedSite(rootDir, realWasmBuf) {
  const siteDir = path.join(rootDir, 'site');
  const apiDir = path.join(siteDir, 'api');
  const wasmDir = path.join(siteDir, 'wasm');
  await fs.mkdir(apiDir, { recursive: true });
  await fs.mkdir(wasmDir, { recursive: true });

  await fs.writeFile(path.join(siteDir, 'index.html'), '<!doctype html><html><body>Playground</body></html>\n');
  await fs.writeFile(path.join(siteDir, 'styles.css'), 'body { color: #fff; }\n');
  await fs.copyFile(path.join(repoRoot, 'packaging/install.sh'), path.join(siteDir, 'install.sh'));
  await fs.copyFile(path.join(repoRoot, 'packaging/install.ps1'), path.join(siteDir, 'install.ps1'));
  await fs.writeFile(path.join(wasmDir, 'zed_playground.wasm'), realWasmBuf);
  await fs.chmod(path.join(wasmDir, 'zed_playground.wasm'), 0o644);
  await fs.writeFile(path.join(wasmDir, 'playground_main.zed'), 'main() -> int = 0;\n');

  const sentinelWasi = buildMinimalWasiCliWasm('sentinel-old-wasi');
  await fs.writeFile(path.join(wasmDir, 'zedc-wasm32-wasi.wasm'), sentinelWasi);
  await fs.chmod(path.join(wasmDir, 'zedc-wasm32-wasi.wasm'), 0o644);

  const sentinelApiIndex = [
    '<!doctype html><html lang="en"><head><title>Zed API</title></head><body>',
    '<a href="../index.html">Back</a>',
    '<a class="doc-sym-link" href="sentinel_mod.html#fn-keep">keep</a>',
    '</body></html>\n',
  ].join('');
  const sentinelApiMod = '<!doctype html><html><body><article id="fn-keep">SENTINEL_API</article></body></html>\n';
  await fs.writeFile(path.join(apiDir, 'index.html'), sentinelApiIndex);
  await fs.writeFile(path.join(apiDir, 'sentinel_mod.html'), sentinelApiMod);

  return { siteDir, apiDir, wasmDir, sentinelWasi, sentinelApiIndex, sentinelApiMod };
}

async function assertNoTempLeftovers(siteDir) {
  const top = await fs.readdir(siteDir);
  assert.ok(
    !top.some((n) => n.startsWith('.api-stage.') || n.startsWith('.api-old.') || n.startsWith('.api-failed.')),
    `leftover API temp entries in ${siteDir}: ${top.join(', ')}`,
  );
  const wasm = await fs.readdir(path.join(siteDir, 'wasm'));
  assert.ok(
    !wasm.some((n) => n.startsWith('.zed_playground.') || n.startsWith('.zedc-wasm32-wasi.')),
    `leftover WASM temp entries in ${siteDir}/wasm: ${wasm.join(', ')}`,
  );
}

// ============================================================================
// 0. Static syntax & zero-dependency workflow checks
// ============================================================================
{
  for (const script of [updateScript, wrapperScript]) {
    const r = await runCmd('bash', ['-n', script]);
    assert.equal(r.status, 0, `bash -n failed for ${script}: ${r.stderr}`);
  }
  const wfSrc = await fs.readFile(deployWorkflow, 'utf8');
  assert.ok(
    wfSrc.includes('scripts/update_docs_site_release.sh'),
    'deploy-docs-firebase.yml must invoke scripts/update_docs_site_release.sh',
  );
  assert.ok(
    !wfSrc.includes('apt-get install') && !wfSrc.includes('apt-get update'),
    'deploy-docs-firebase.yml must preserve zero-dependency pure-Zed path without apt-get wabt install',
  );
}

const tmpDir = await fs.mkdtemp(path.join(os.tmpdir(), 'zed-40f-wasm-fallback-'));
try {
  const noWabtBinDir = await createNoWabtBinDir(tmpDir);
  const noWabtEnv = { ...process.env, PATH: noWabtBinDir };

  // Confirm wasm-validate and wat2wasm are genuinely absent from noWabtEnv PATH.
  {
    const checkNoWabt = await runCmd('bash', ['-c', 'command -v wasm-validate || command -v wat2wasm'], { env: noWabtEnv });
    assert.notEqual(checkNoWabt.status, 0, 'test harness noWabtEnv must hide wasm-validate and wat2wasm');
  }

  const realWasmBuf = await fs.readFile(realPlaygroundWasm);
  const freshCompiledPgBuf = appendCustomSection(realWasmBuf, 'fresh-v091-compile', 0x91);
  const freshCompiledPgPath = path.join(tmpDir, 'fresh_compiled_pg.wasm');
  await fs.writeFile(freshCompiledPgPath, freshCompiledPgBuf);

  const unifiedReleasePgBuf = appendCustomSection(realWasmBuf, 'unified-release-wasm', 0x77);
  const unifiedReleasePgPath = path.join(tmpDir, 'unified_release.wasm');
  await fs.writeFile(unifiedReleasePgPath, unifiedReleasePgBuf);

  const releaseWasiBuf = buildMinimalWasiCliWasm('release-v090-wasi-cli');
  const releaseWasiPath = path.join(tmpDir, 'release_v090_wasi.wasm');
  await fs.writeFile(releaseWasiPath, releaseWasiBuf);

  const mainOnlyWasmPath = path.join(tmpDir, 'v090_main_only.wasm');
  await fs.writeFile(mainOnlyWasmPath, buildMinimalMainOnlyWasm());

  // Reusable valid build_api_docs mock for pure-Zed v0.9.1+ tests.
  const validBuildApiScript = path.join(tmpDir, 'valid_build_api_docs.sh');
  await fs.writeFile(
    validBuildApiScript,
    [
      '#!/usr/bin/env sh',
      'set -eu',
      'out=""; prev=""',
      'for a in "$@"; do if [ "$prev" = "--out" ]; then out="$a"; fi; prev="$a"; done',
      'mkdir -p "$out"',
      'echo "body{color:#fff}" > "$out/style.css"',
      'printf \'<!doctype html><html><head><title>Zed API</title></head><body><a href="../index.html">Docs</a><a class="doc-sym-link" href="zed_lib_fresh.html#fn-ok">ok</a></body></html>\\n\' > "$out/index.html"',
      'printf \'<!doctype html><html><body><article id="fn-ok">FRESH_V091_API</article></body></html>\\n\' > "$out/zed_lib_fresh.html"',
      '',
    ].join('\n'),
    { mode: 0o755 },
  );

  // ============================================================================
  // 1. Fresh compile PREFERRED when host zedc supports wasm32-standalone (v0.9.1+)
  //    (tested both with standard WASI CLI --wasi-wasm AND with unified --wasi-wasm!)
  // ============================================================================
  for (const [label, wasiCandidatePath, wasiCandidateBuf] of [
    ['wasi_cli', releaseWasiPath, releaseWasiBuf],
    ['unified_wasi', unifiedReleasePgPath, unifiedReleasePgBuf],
  ]) {
    const caseDir = path.join(tmpDir, `fresh_preferred_${label}`);
    const { siteDir, apiDir, wasmDir } = await createIsolatedSite(caseDir, realWasmBuf);
    const buildLog = path.join(caseDir, 'v091_calls.log');

    const mockV091Zedc = path.join(caseDir, 'mock_zedc_v091.sh');
    await fs.writeFile(
      mockV091Zedc,
      [
        '#!/usr/bin/env sh',
        'set -eu',
        `printf '%s\\n' "$*" >> "${buildLog}"`,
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
        `    cp "${freshCompiledPgPath}" "$out"`,
        '    exit 0',
        '  fi',
        'fi',
        'exit 1',
        '',
      ].join('\n'),
      { mode: 0o755 },
    );

    const res = await runCmd(
      'bash',
      [
        updateScript,
        '--tag', 'v0.9.1',
        '--site-dir', siteDir,
        '--zedc-bin', mockV091Zedc,
        '--wasi-wasm', wasiCandidatePath,
        '--skip-npm-test',
      ],
      { env: { ...noWabtEnv, ZED_BUILD_API_DOCS_SCRIPT: validBuildApiScript } },
    );
    assert.equal(res.status, 0, `fresh compile (${label}) must succeed; stderr=${res.stderr}`);
    assert.match(res.stdout, /Built & verified playground WASM via --target wasm32-standalone/);

    const calls = await fs.readFile(buildLog, 'utf8');
    assert.ok(calls.includes('--target wasm32-standalone'), `fresh compile (${label}) must invoke wasm32-standalone first`);

    const installedPg = await fs.readFile(path.join(wasmDir, 'zed_playground.wasm'));
    assert.equal(
      Buffer.compare(installedPg, freshCompiledPgBuf),
      0,
      `fresh compile (${label}) must install freshly compiled playground WASM over existing/WASI copies`,
    );
    const installedWasi = await fs.readFile(path.join(wasmDir, 'zedc-wasm32-wasi.wasm'));
    assert.equal(
      Buffer.compare(installedWasi, wasiCandidateBuf),
      0,
      `fresh compile (${label}) must install validated release zedc-wasm32-wasi.wasm`,
    );
    assert.ok(
      (await fs.readFile(path.join(apiDir, 'zed_lib_fresh.html'), 'utf8')).includes('FRESH_V091_API'),
      `fresh compile (${label}) must regenerate API docs via build_api_docs.sh`,
    );
    await assertNoTempLeftovers(siteDir);
  }

  // ============================================================================
  // 2. Legacy v0.9.0 bootstrap fallback (exact CI 51950663971 failure sequence):
  //    - wasm32-standalone -> E_TARGET_BLOCKED unknown target
  //    - wasm32-wasi / wasm32-wasip1 -> E_RES_UNKNOWN_UNIT pe_coff_tables.zed
  //    - wasm -> wat2wasm missing (and also sub-case where wat2wasm emits main-only)
  //    - emit-obj -> unrecognized subcommand
  //    Verified release zedc-wasm32-wasi.wasm is staged cleanly, ABI-verified
  //    zed_playground.wasm and validated api/ are preserved (zero-dependency CI!).
  // ============================================================================
  const makeLegacyV090Mock = async (destPath, { emitMainOnlyOnWasm = false } = {}) => {
    await fs.writeFile(
      destPath,
      [
        '#!/usr/bin/env sh',
        'set -eu',
        'cmd="${1:-}"',
        'if [ "$cmd" = "emit-obj" ]; then',
        '  printf \'%s\\n\' "error: unrecognized subcommand \'emit-obj\'" >&2',
        '  exit 2',
        'fi',
        'if [ "$cmd" = "build" ]; then',
        '  tgt=""; out=""; prev=""',
        '  for a in "$@"; do',
        '    if [ "$prev" = "--target" ]; then tgt="$a"; fi',
        '    if [ "$prev" = "-o" ]; then out="$a"; fi',
        '    prev="$a"',
        '  done',
        '  case "$tgt" in',
        '    wasm32-standalone)',
        '      printf \'%s\\n\' "Error: error[E_TARGET_BLOCKED]: target \\`wasm32-standalone\\` with backend \\`auto\\` blocked at target-selection: \\`unknown target \\`wasm32-standalone\\` (expected cpu, wasm, gpu, cluster, hdl, c-library, mcu)\\` is unsupported" >&2',
        '      exit 1 ;;',
        '    wasm32-wasi|wasm32-wasip1)',
        '      printf \'%s\\n\' "Error: pure-zed native link failed: error[E_RES_UNKNOWN_UNIT]: unknown imported unit \\`abi.seh_arm64\\` (pe_coff_tables.zed)" >&2',
        '      exit 1 ;;',
        '    wasm)',
        emitMainOnlyOnWasm
          ? `      cp "${mainOnlyWasmPath}" "$out"\n      exit 0 ;;`
          : '      printf \'%s\\n\' "Error: wat2wasm: No such file or directory (os error 2)" >&2\n      exit 1 ;;',
        '  esac',
        'fi',
        'exit 1',
        '',
      ].join('\n'),
      { mode: 0o755 },
    );
  };

  // 2a. Exact CI 51950663971 failure sequence (no wat2wasm/wasm-validate on PATH) + wrapper check
  for (const [label, useWrapper, emitMainOnlyOnWasm] of [
    ['ci_exact_no_wat2wasm', false, false],
    ['wrapper_script_no_wat2wasm', true, false],
    ['legacy_main_only_wasm_output', false, true],
  ]) {
    const caseDir = path.join(tmpDir, `legacy_v090_${label}`);
    const { siteDir, apiDir, wasmDir, sentinelApiIndex } = await createIsolatedSite(caseDir, realWasmBuf);
    const mockV090 = path.join(caseDir, 'mock_v090_zedc.sh');
    await makeLegacyV090Mock(mockV090, { emitMainOnlyOnWasm });

    const args = useWrapper
      ? [wrapperScript, 'v0.9.0', '--site-dir', siteDir, '--zedc-bin', mockV090, '--wasi-wasm', releaseWasiPath, '--skip-npm-test']
      : [updateScript, '--tag', 'v0.9.0', '--site-dir', siteDir, '--zedc-bin', mockV090, '--wasi-wasm', releaseWasiPath, '--skip-npm-test'];

    const res = await runCmd('bash', args, { env: noWabtEnv });
    assert.equal(res.status, 0, `legacy v0.9.0 fallback (${label}) must succeed; stderr=${res.stderr}\nstdout=${res.stdout}`);
    assert.match(res.stdout, /staging verified release zedc-wasm32-wasi\.wasm directly/);

    const committedWasi = await fs.readFile(path.join(wasmDir, 'zedc-wasm32-wasi.wasm'));
    assert.equal(
      Buffer.compare(committedWasi, releaseWasiBuf),
      0,
      `legacy v0.9.0 (${label}) must atomically commit verified release zedc-wasm32-wasi.wasm`,
    );
    const committedPg = await fs.readFile(path.join(wasmDir, 'zed_playground.wasm'));
    assert.equal(
      Buffer.compare(committedPg, realWasmBuf),
      0,
      `legacy v0.9.0 (${label}) must retain ABI-verified zed_playground.wasm intact`,
    );
    const abiSummary = await validatePlaygroundWasmArtifact(pathToFileURL(path.join(wasmDir, 'zed_playground.wasm')));
    assert.equal(abiSummary.ok, true);
    assert.equal(await fs.readFile(path.join(apiDir, 'index.html'), 'utf8'), sentinelApiIndex);
    await assertNoTempLeftovers(siteDir);
  }

  // 2b. Legacy v0.9.0 fallback when --wasi-wasm IS a unified pure-Zed playground-ABI WASM
  {
    const caseDir = path.join(tmpDir, 'legacy_v090_unified_wasi');
    const { siteDir, wasmDir } = await createIsolatedSite(caseDir, realWasmBuf);
    const mockV090 = path.join(caseDir, 'mock_v090_zedc.sh');
    await makeLegacyV090Mock(mockV090);

    const res = await runCmd(
      'bash',
      [updateScript, '--tag', 'v0.9.0', '--site-dir', siteDir, '--zedc-bin', mockV090, '--wasi-wasm', unifiedReleasePgPath, '--skip-npm-test'],
      { env: noWabtEnv },
    );
    assert.equal(res.status, 0, `legacy v0.9.0 unified WASM fallback must succeed; stderr=${res.stderr}`);
    assert.equal(
      Buffer.compare(await fs.readFile(path.join(wasmDir, 'zedc-wasm32-wasi.wasm')), unifiedReleasePgBuf),
      0,
      'unified WASM must be committed to zedc-wasm32-wasi.wasm',
    );
    assert.equal(
      Buffer.compare(await fs.readFile(path.join(wasmDir, 'zed_playground.wasm')), unifiedReleasePgBuf),
      0,
      'unified WASM passing playground ABI must also be committed to zed_playground.wasm',
    );
    await assertNoTempLeftovers(siteDir);
  }

  // ============================================================================
  // 3. Fail-closed negative controls (all run with noWabtEnv so Node validator
  //    alone catches every corruption/invalid case!)
  // ============================================================================
  const corruptCases = [
    {
      name: 'bad_magic_header',
      bytes: Buffer.from('NOT_A_WASM_BINARY_FILE'),
      re: /WASM_BINARY_VALIDATION_FAIL|invalid WebAssembly header|failed WebAssembly header\/section validation/,
    },
    {
      name: 'too_short_file',
      bytes: Buffer.from([0x00, 0x61, 0x73, 0x6d]),
      re: /WASM_BINARY_VALIDATION_FAIL|file too small|failed WebAssembly header\/section validation/,
    },
    {
      name: 'wrong_version_header',
      bytes: Buffer.from([0x00, 0x61, 0x73, 0x6d, 0x02, 0x00, 0x00, 0x00]),
      re: /WASM_BINARY_VALIDATION_FAIL|invalid WebAssembly header/,
    },
    {
      name: 'truncated_section_payload',
      bytes: Buffer.from([0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00, 0x00, 0x32, 0x02, 0x61, 0x62]),
      re: /WASM_BINARY_VALIDATION_FAIL|truncated section/,
    },
    {
      name: 'invalid_section_id',
      bytes: Buffer.from([0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00, 0x7f, 0x00]),
      re: /WASM_BINARY_VALIDATION_FAIL|invalid WebAssembly section id/,
    },
    {
      name: 'invalid_bytecode_fails_webassembly_validate',
      // Valid framing (type + func + code section), but function body has bogus opcode 0xff (fails WebAssembly.validate)
      bytes: Buffer.from([
        0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00,
        ...sec(1, [1, 0x60, 0, 0]),
        ...sec(3, [1, 0]),
        ...sec(10, [1, 3, 0, 0xff, 0x0b]),
      ]),
      re: /WASM_BINARY_VALIDATION_FAIL|WebAssembly\.validate/,
    },
  ];

  for (const tc of corruptCases) {
    const caseDir = path.join(tmpDir, `corrupt_${tc.name}`);
    const { siteDir, apiDir, wasmDir, sentinelWasi, sentinelApiIndex } = await createIsolatedSite(caseDir, realWasmBuf);
    const mockV090 = path.join(caseDir, 'mock_v090_zedc.sh');
    await makeLegacyV090Mock(mockV090);

    const badWasiPath = path.join(caseDir, `${tc.name}.wasm`);
    await fs.writeFile(badWasiPath, tc.bytes);

    const res = await runCmd(
      'bash',
      [updateScript, '--tag', 'v0.9.0', '--site-dir', siteDir, '--zedc-bin', mockV090, '--wasi-wasm', badWasiPath, '--skip-npm-test'],
      { env: noWabtEnv },
    );
    assert.notEqual(res.status, 0, `corrupt --wasi-wasm (${tc.name}) must fail closed`);
    assert.match(res.stderr, tc.re, `corrupt --wasi-wasm (${tc.name}) stderr mismatch: ${res.stderr}`);
    assert.equal(
      Buffer.compare(await fs.readFile(path.join(wasmDir, 'zedc-wasm32-wasi.wasm')), sentinelWasi),
      0,
      `corrupt --wasi-wasm (${tc.name}) must leave previous zedc-wasm32-wasi.wasm untouched`,
    );
    assert.equal(
      Buffer.compare(await fs.readFile(path.join(wasmDir, 'zed_playground.wasm')), realWasmBuf),
      0,
      `corrupt --wasi-wasm (${tc.name}) must leave previous zed_playground.wasm untouched`,
    );
    assert.equal(await fs.readFile(path.join(apiDir, 'index.html'), 'utf8'), sentinelApiIndex);
    await assertNoTempLeftovers(siteDir);
  }

  // 3e. Legacy v0.9.0 fails build with NO --wasi-wasm provided -> MUST fail closed!
  {
    const caseDir = path.join(tmpDir, 'neg_legacy_no_wasi');
    const { siteDir, wasmDir, sentinelWasi } = await createIsolatedSite(caseDir, realWasmBuf);
    const mockV090 = path.join(caseDir, 'mock_v090_zedc.sh');
    await makeLegacyV090Mock(mockV090);

    const res = await runCmd(
      'bash',
      [updateScript, '--tag', 'v0.9.0', '--site-dir', siteDir, '--zedc-bin', mockV090, '--skip-npm-test'],
      { env: noWabtEnv },
    );
    assert.notEqual(res.status, 0, 'legacy v0.9.0 without verified --wasi-wasm must fail closed');
    assert.match(res.stderr, /failed to build playground WASM/);
    assert.equal(Buffer.compare(await fs.readFile(path.join(wasmDir, 'zedc-wasm32-wasi.wasm')), sentinelWasi), 0);
    await assertNoTempLeftovers(siteDir);
  }

  // 3f. Legacy v0.9.0 + valid --wasi-wasm, BUT existing zed_playground.wasm is corrupt -> MUST fail closed!
  {
    const caseDir = path.join(tmpDir, 'neg_legacy_corrupt_existing_pg');
    const { siteDir, wasmDir, sentinelWasi } = await createIsolatedSite(caseDir, realWasmBuf);
    const mockV090 = path.join(caseDir, 'mock_v090_zedc.sh');
    await makeLegacyV090Mock(mockV090);

    const corruptExistingPg = Buffer.from([0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00, 0x00, 0x20]);
    await fs.writeFile(path.join(wasmDir, 'zed_playground.wasm'), corruptExistingPg);

    const res = await runCmd(
      'bash',
      [updateScript, '--tag', 'v0.9.0', '--site-dir', siteDir, '--zedc-bin', mockV090, '--wasi-wasm', releaseWasiPath, '--skip-npm-test'],
      { env: noWabtEnv },
    );
    assert.notEqual(res.status, 0, 'legacy fallback must fail closed when existing zed_playground.wasm is corrupt');
    assert.match(res.stderr, /legacy bootstrap fallback rejected|WASM_BINARY_VALIDATION_FAIL/);
    assert.equal(
      Buffer.compare(await fs.readFile(path.join(wasmDir, 'zedc-wasm32-wasi.wasm')), sentinelWasi),
      0,
      'rejected fallback must NOT commit staged zedc-wasm32-wasi.wasm',
    );
    await assertNoTempLeftovers(siteDir);
  }

  // 3g. Modern compiler supports wasm32-standalone, fails with a real syntax error -> MUST fail closed!
  {
    const caseDir = path.join(tmpDir, 'neg_modern_syntax_error');
    const { siteDir, wasmDir, sentinelWasi } = await createIsolatedSite(caseDir, realWasmBuf);
    const mockModernBroken = path.join(caseDir, 'mock_modern_broken.sh');
    await fs.writeFile(
      mockModernBroken,
      [
        '#!/usr/bin/env sh',
        'set -eu',
        'printf \'%s\\n\' "error[E_PARSE]: unexpected token in playground_main.zed:1:1" >&2',
        'exit 1',
        '',
      ].join('\n'),
      { mode: 0o755 },
    );

    const res = await runCmd(
      'bash',
      [updateScript, '--tag', 'v0.9.1', '--site-dir', siteDir, '--zedc-bin', mockModernBroken, '--wasi-wasm', releaseWasiPath, '--skip-npm-test'],
      { env: noWabtEnv },
    );
    assert.notEqual(res.status, 0, 'modern compiler syntax error in playground_main.zed must NOT trigger legacy fallback');
    assert.match(res.stderr, /E_PARSE|failed to build playground WASM/);
    assert.equal(Buffer.compare(await fs.readFile(path.join(wasmDir, 'zedc-wasm32-wasi.wasm')), sentinelWasi), 0);
    await assertNoTempLeftovers(siteDir);
  }
} finally {
  await fs.rm(tmpDir, { recursive: true, force: true });
}

console.log('DEPLOY_DOCS_WASM_FALLBACK_TESTS_OK');
