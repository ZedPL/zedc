// RED-THEN-GREEN regression suite for CODEX_AUDIT.md D1 (P1 — Playground WASM export &
// callable contract), D2 (P1 — Atomic API docs regeneration & valid fallback targets),
// and D3 (P2 — Runtime regression suite decoupled from duplicate design-doc LOC checks).
import assert from 'node:assert/strict';
import fs from 'node:fs/promises';
import os from 'node:os';
import path from 'node:path';
import { spawn } from 'node:child_process';
import { fileURLToPath, pathToFileURL } from 'node:url';

import {
  REQUIRED_PLAYGROUND_EXPORTS,
  loadPlaygroundCompiler,
  validatePlaygroundInstanceExports,
  validatePlaygroundWasmArtifact,
  validatePlaygroundWasmModule,
} from './playground_wasm.js';

const here = path.dirname(fileURLToPath(import.meta.url));
const siteRoot = path.resolve(here, '..');
const repoRoot = path.resolve(here, '../../..');
const updateScript = path.join(repoRoot, 'scripts/update_docs_site_release.sh');
const realWasmPath = path.join(siteRoot, 'wasm/zed_playground.wasm');

function runCmd(cmd, args, opts = {}) {
  return new Promise((resolve, reject) => {
    const child = spawn(cmd, args, { env: opts.env, stdio: ['ignore', 'pipe', 'pipe'] });
    let stdout = '';
    let stderr = '';
    child.stdout.on('data', (d) => { stdout += d.toString(); });
    child.stderr.on('data', (d) => { stderr += d.toString(); });
    child.on('error', reject);
    child.on('close', (status, signal) => resolve({ status, signal, stdout, stderr }));
  });
}

// Helpers to assemble minimal valid WebAssembly binary modules for D1 negative controls.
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

function lebI64(big) {
  const out = [];
  let v = BigInt(big);
  while (true) {
    const b = Number(v & 0x7fn);
    v >>= 7n;
    const signBit = (b & 0x40) !== 0;
    if ((v === 0n && !signBit) || (v === -1n && signBit)) {
      out.push(b);
      break;
    }
    out.push(b | 0x80);
  }
  return out;
}

function sec(id, payload) {
  return [id, ...lebU32(payload.length), ...payload];
}

function wasmStr(s) {
  const bytes = Array.from(Buffer.from(s, 'utf8'));
  return [...lebU32(bytes.length), ...bytes];
}

function buildCustomWasm({
  imports = [],
  exportsList,
  bodies,
  dataSegments = [],
}) {
  // Type 0: (i32) -> i32  [alloc]
  // Type 1: (i32, i32) -> ()  [dealloc]
  // Type 2: (i32, i32) -> i64 [eval_zed, check_zed, format_zed]
  // Type 3: () -> () [dummy imported/exported fn]
  const typeSec = sec(1, [
    4,
    0x60, 1, 0x7f, 1, 0x7f,
    0x60, 2, 0x7f, 0x7f, 0,
    0x60, 2, 0x7f, 0x7f, 1, 0x7e,
    0x60, 0, 0,
  ]);
  const importSec = imports.length > 0
    ? sec(2, [
        imports.length,
        ...imports.flatMap((im) => [...wasmStr(im.mod), ...wasmStr(im.name), 0x00, im.typeIdx]),
      ])
    : [];
  const funcSec = sec(3, [bodies.length, ...bodies.map((b) => b.typeIdx)]);
  const tableSec = sec(4, [1, 0x70, 0x00, 1]); // funcref table min=1
  const memSec = sec(5, [1, 0x00, 1]); // 1 page memory
  const globSec = sec(6, [1, 0x7f, 0x00, 0x41, 0, 0x0b]); // immutable i32 = 0
  const expSec = sec(7, [
    exportsList.length,
    ...exportsList.flatMap((e) => [...wasmStr(e.name), e.kindByte, e.idx]),
  ]);
  const codeSec = sec(10, [
    bodies.length,
    ...bodies.flatMap((b) => [...lebU32(b.code.length), ...b.code]),
  ]);
  const dataSec = dataSegments.length > 0
    ? sec(11, [
        dataSegments.length,
        ...dataSegments.flatMap((seg) => [
          0x00, 0x41, ...lebU32(seg.offset), 0x0b,
          ...lebU32(seg.bytes.length), ...seg.bytes,
        ]),
      ])
    : [];

  return new Uint8Array([
    0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00,
    ...typeSec,
    ...importSec,
    ...funcSec,
    ...tableSec,
    ...memSec,
    ...globSec,
    ...expSec,
    ...codeSec,
    ...dataSec,
  ]);
}

function bodyReturnPacked(offset, len) {
  const packed = (BigInt(offset) << 32n) | BigInt(len);
  return [0, 0x42, ...lebI64(packed), 0x0b];
}

const tmpDir = await fs.mkdtemp(path.join(os.tmpdir(), '36m_d1_d2_site_'));
try {
  // ============================================================================
  // 1. CODEX D1: Required exports, exact WebAssembly export kinds, zero imports,
  //    and real format/check/eval smoke contract (negative + positive).
  // ============================================================================
  assert.deepEqual(REQUIRED_PLAYGROUND_EXPORTS, {
    memory: 'memory',
    alloc: 'function',
    dealloc: 'function',
    eval_zed: 'function',
    check_zed: 'function',
    format_zed: 'function',
  });

  // 1a. Missing check_zed / missing format_zed must fail closed.
  const stubBodies = [
    { typeIdx: 0, code: [0, 0x41, ...lebU32(1024), 0x0b] }, // alloc -> 1024
    { typeIdx: 1, code: [0, 0x0b] },                         // dealloc -> ()
    { typeIdx: 2, code: [0, 0x42, 0, 0x0b] },                // eval_zed -> 0
    { typeIdx: 2, code: [0, 0x42, 0, 0x0b] },                // check_zed -> 0
    { typeIdx: 2, code: [0, 0x42, 0, 0x0b] },                // format_zed -> 0
  ];
  for (const omitName of ['memory', 'alloc', 'dealloc', 'eval_zed', 'check_zed', 'format_zed']) {
    const allExps = [
      { name: 'memory', kindByte: 0x02, idx: 0 },
      { name: 'alloc', kindByte: 0x00, idx: 0 },
      { name: 'dealloc', kindByte: 0x00, idx: 1 },
      { name: 'eval_zed', kindByte: 0x00, idx: 2 },
      { name: 'check_zed', kindByte: 0x00, idx: 3 },
      { name: 'format_zed', kindByte: 0x00, idx: 4 },
    ].filter((e) => e.name !== omitName);
    const bytes = buildCustomWasm({ exportsList: allExps, bodies: stubBodies });
    const mod = new WebAssembly.Module(bytes);
    assert.throws(
      () => validatePlaygroundWasmModule(mod),
      new RegExp(`"${omitName}" expected (?:memory|function), got missing`),
      `D1: missing "${omitName}" must fail validatePlaygroundWasmModule`,
    );
  }

  // 1b. Wrong export kinds (memory as function, check_zed as global, format_zed as table) must fail closed.
  const wrongKindCases = [
    {
      label: 'memory exported as function',
      override: { name: 'memory', kindByte: 0x00, idx: 0 },
      re: /"memory" expected memory, got function/,
    },
    {
      label: 'check_zed exported as global',
      override: { name: 'check_zed', kindByte: 0x03, idx: 0 },
      re: /"check_zed" expected function, got global/,
    },
    {
      label: 'format_zed exported as table',
      override: { name: 'format_zed', kindByte: 0x01, idx: 0 },
      re: /"format_zed" expected function, got table/,
    },
  ];
  for (const tc of wrongKindCases) {
    const exps = [
      { name: 'memory', kindByte: 0x02, idx: 0 },
      { name: 'alloc', kindByte: 0x00, idx: 0 },
      { name: 'dealloc', kindByte: 0x00, idx: 1 },
      { name: 'eval_zed', kindByte: 0x00, idx: 2 },
      { name: 'check_zed', kindByte: 0x00, idx: 3 },
      { name: 'format_zed', kindByte: 0x00, idx: 4 },
    ].map((e) => (e.name === tc.override.name ? tc.override : e));
    const bytes = buildCustomWasm({ exportsList: exps, bodies: stubBodies });
    const mod = new WebAssembly.Module(bytes);
    assert.throws(
      () => validatePlaygroundWasmModule(mod),
      tc.re,
      `D1: ${tc.label} must fail validatePlaygroundWasmModule`,
    );
    const p = path.join(tmpDir, `wrong_kind_${tc.override.name}.wasm`);
    await fs.writeFile(p, bytes);
    await assert.rejects(
      () => validatePlaygroundWasmArtifact(pathToFileURL(p)),
      tc.re,
      `D1: ${tc.label} must fail validatePlaygroundWasmArtifact`,
    );
  }

  // 1c. Unexpected WASM imports (e.g. WASI module importing wasi_snapshot_preview1.fd_write)
  //     must fail closed directly in validatePlaygroundWasmModule before instantiation!
  {
    const withImportBytes = buildCustomWasm({
      imports: [{ mod: 'wasi_snapshot_preview1', name: 'fd_write', typeIdx: 3 }],
      exportsList: [
        { name: 'memory', kindByte: 0x02, idx: 0 },
        { name: 'alloc', kindByte: 0x00, idx: 1 },
        { name: 'dealloc', kindByte: 0x00, idx: 2 },
        { name: 'eval_zed', kindByte: 0x00, idx: 3 },
        { name: 'check_zed', kindByte: 0x00, idx: 4 },
        { name: 'format_zed', kindByte: 0x00, idx: 5 },
      ],
      bodies: stubBodies,
    });
    const withImportMod = new WebAssembly.Module(withImportBytes);
    assert.throws(
      () => validatePlaygroundWasmModule(withImportMod),
      /unexpected.*import.*wasi_snapshot_preview1\.fd_write/i,
      'D1: module requiring external imports must be rejected by validatePlaygroundWasmModule',
    );
  }

  // 1d. Trapping negative check_zed MUST FAIL validatePlaygroundWasmArtifact!
  //     (Previously, invoke() converted RuntimeError: unreachable into
  //      { ok: false, trapped: true, diagnostics: [{ code: 'E_WASM_TRAP' }] },
  //      which falsely satisfied `badChecked.ok === false && badChecked.diagnostics.length > 0`!)
  {
    const fmtJson = Buffer.from(JSON.stringify({ ok: true, formatted: 'main() -> int = 1 + 2;\n' }));
    const chkOkJson = Buffer.from(JSON.stringify({ ok: true, diagnostics: [] }));
    const evalOkJson = Buffer.from(JSON.stringify({ ok: true, value: '3' }));
    const offFmt = 2048;
    const offChk = 2304;
    const offEval = 2560;

    // check_zed: if first input byte == 'x' (120, from 'x = 1 + "oops";'), execute `unreachable` trap;
    // otherwise return chkOkJson.
    const trapOnBadCheckBody = [
      0, // 0 locals
      0x20, 0, // local.get 0 (inPtr)
      0x2d, 0, 0, // i32.load8_u
      0x41, ...lebU32(120), // i32.const 'x'
      0x46, // i32.eq
      0x04, 0x40, // if
      0x00, // unreachable (TRAP!)
      0x0b, // end
      0x42, ...lebI64((BigInt(offChk) << 32n) | BigInt(chkOkJson.length)),
      0x0b,
    ];

    const trapCheckBytes = buildCustomWasm({
      exportsList: [
        { name: 'memory', kindByte: 0x02, idx: 0 },
        { name: 'alloc', kindByte: 0x00, idx: 0 },
        { name: 'dealloc', kindByte: 0x00, idx: 1 },
        { name: 'eval_zed', kindByte: 0x00, idx: 2 },
        { name: 'check_zed', kindByte: 0x00, idx: 3 },
        { name: 'format_zed', kindByte: 0x00, idx: 4 },
      ],
      bodies: [
        { typeIdx: 0, code: [0, 0x41, ...lebU32(1024), 0x0b] },
        { typeIdx: 1, code: [0, 0x0b] },
        { typeIdx: 2, code: bodyReturnPacked(offEval, evalOkJson.length) },
        { typeIdx: 2, code: trapOnBadCheckBody },
        { typeIdx: 2, code: bodyReturnPacked(offFmt, fmtJson.length) },
      ],
      dataSegments: [
        { offset: offFmt, bytes: Array.from(fmtJson) },
        { offset: offChk, bytes: Array.from(chkOkJson) },
        { offset: offEval, bytes: Array.from(evalOkJson) },
      ],
    });
    const trapCheckPath = path.join(tmpDir, 'trap_on_bad_check.wasm');
    await fs.writeFile(trapCheckPath, trapCheckBytes);
    await assert.rejects(
      () => validatePlaygroundWasmArtifact(pathToFileURL(trapCheckPath)),
      /trap|E_WASM_TRAP|check_zed negative check failed/i,
      'D1: validatePlaygroundWasmArtifact must reject check_zed that traps on invalid input',
    );
  }

  // 1e. validatePlaygroundInstanceExports rejects non-memory / non-function exports.
  assert.throws(
    () => validatePlaygroundInstanceExports({ memory: () => {}, alloc: () => {}, dealloc: () => {}, eval_zed: () => {}, check_zed: () => {}, format_zed: () => {} }),
    /missing WebAssembly\.Memory/,
  );
  assert.throws(
    () => validatePlaygroundInstanceExports({ memory: new WebAssembly.Memory({ initial: 1 }), alloc: () => {}, dealloc: () => {}, eval_zed: () => {}, check_zed: () => {}, format_zed: 123 }),
    /missing function "format_zed"/,
  );

  // 1f. Positive D1: real shipped docs/site/wasm/zed_playground.wasm passes full validation + smoke calls.
  {
    const summary = await validatePlaygroundWasmArtifact(pathToFileURL(realWasmPath));
    assert.equal(summary.ok, true);
    assert.deepEqual(summary.exports, Object.keys(REQUIRED_PLAYGROUND_EXPORTS));
    assert.equal(summary.value, '3');
    const compiler = await loadPlaygroundCompiler(pathToFileURL(realWasmPath));
    const fmt = compiler.format('main()->int=40+2;');
    assert.equal(fmt.ok, true);
    const chk = compiler.check(fmt.formatted);
    assert.equal(chk.ok, true);
    const ev = compiler.evaluate(fmt.formatted);
    assert.equal(ev.ok, true);
    assert.equal(ev.value, '42');
  }

  // ============================================================================
  // 2. CODEX D2: Real docs/site dry validation must NOT fail with SIGPIPE 141,
  //    and fallback WASM builds must pass `.wasm`-suffixed output paths and try
  //    supported targets (`wasm32-standalone`, `wasm32-wasi`, `wasm32-wasip1`, `wasm`).
  // ============================================================================
  {
    const dryRes = await runCmd('bash', [updateScript, '--tag', 'v0.9.1', '--skip-npm-test']);
    assert.equal(
      dryRes.status,
      0,
      `D2: read-only update_docs_site_release.sh on real docs/site/api (300+ files) must exit 0 (not SIGPIPE 141), got status=${dryRes.status}, stderr=${dryRes.stderr}`,
    );
  }

  // 2b. Mock compiler enforcing `.wasm` output suffix (like stage1_driver/cli_targets.zed)
  //     and accepting ONLY `wasm32-wasip1` or ONLY `wasm` must succeed and swap atomically!
  for (const acceptedTarget of ['wasm32-wasip1', 'wasm']) {
    const caseRoot = path.join(tmpDir, `fallback_${acceptedTarget}`);
    const siteDir = path.join(caseRoot, 'site');
    const apiDir = path.join(siteDir, 'api');
    const wasmDir = path.join(siteDir, 'wasm');
    await fs.mkdir(apiDir, { recursive: true });
    await fs.mkdir(wasmDir, { recursive: true });
    await fs.writeFile(path.join(siteDir, 'index.html'), '<!doctype html><html><body>Playground</body></html>\n');
    await fs.writeFile(path.join(siteDir, 'styles.css'), 'body{}\n');
    await fs.copyFile(path.join(repoRoot, 'packaging/install.sh'), path.join(siteDir, 'install.sh'));
    await fs.copyFile(path.join(repoRoot, 'packaging/install.ps1'), path.join(siteDir, 'install.ps1'));
    await fs.writeFile(path.join(wasmDir, 'playground_main.zed'), 'main() -> int = 0;\n');
    await fs.writeFile(
      path.join(apiDir, 'index.html'),
      '<!doctype html><html><body><a href="../index.html">Back</a><a class="doc-sym-link" href="old.html#f">f</a></body></html>\n',
    );
    await fs.writeFile(path.join(apiDir, 'old.html'), '<!doctype html><html><body><article id="f">OLD</article></body></html>\n');

    const mockZedc = path.join(caseRoot, 'mock_zedc.sh');
    await fs.writeFile(
      mockZedc,
      [
        '#!/usr/bin/env bash',
        'set -euo pipefail',
        'cmd="${1:-}"',
        'if [ "$cmd" = "doc" ]; then',
        '  out=""; prev=""',
        '  for a in "$@"; do',
        '    if [ "$prev" = "--out" ]; then out="$a"; fi',
        '    prev="$a"',
        '  done',
        '  mkdir -p "$out"',
        '  printf \'<!doctype html><html><body><a href="../index.html">Idx</a></body></html>\\n\' > "$out/index.html"',
        '  exit 0',
        'fi',
        'if [ "$cmd" = "build" ]; then',
        '  tgt=""; out=""; prev=""',
        '  for a in "$@"; do',
        '    if [ "$prev" = "--target" ]; then tgt="$a"; fi',
        '    if [ "$prev" = "-o" ]; then out="$a"; fi',
        '    prev="$a"',
        '  done',
        '  case "$out" in',
        '    *.wasm) ;;',
        '    *) echo "error: stage1 build output path must end in .wasm (got: $out)" >&2; exit 2 ;;',
        '  esac',
        `  if [ "$tgt" = "${acceptedTarget}" ]; then`,
        `    cp "${realWasmPath}" "$out"`,
        '    exit 0',
        '  fi',
        '  echo "error: unsupported target $tgt" >&2',
        '  exit 1',
        'fi',
        'exit 1',
        '',
      ].join('\n'),
      { mode: 0o755 },
    );

    const res = await runCmd('bash', [
      updateScript,
      '--tag', 'v0.9.1',
      '--site-dir', siteDir,
      '--zedc-bin', mockZedc,
      '--skip-npm-test',
    ]);
    assert.equal(
      res.status,
      0,
      `D2: fallback target ${acceptedTarget} with .wasm extension requirement must succeed; stderr=${res.stderr}`,
    );
    const installedWasm = await fs.readFile(path.join(wasmDir, 'zed_playground.wasm'));
    const realWasm = await fs.readFile(realWasmPath);
    assert.equal(Buffer.compare(installedWasm, realWasm), 0, `D2: ${acceptedTarget} must atomically install validated zed_playground.wasm`);
    const wasmEntries = await fs.readdir(wasmDir);
    assert.ok(
      !wasmEntries.some((e) => e.startsWith('.zed_playground.')),
      `D2: leftover staging entries after ${acceptedTarget} commit: ${wasmEntries.join(', ')}`,
    );
  }

  // ============================================================================
  // 3. CODEX D3: test_audit_regressions.mjs runs cleanly (rc=0) without a
  //    duplicate design-doc >500 LOC check, while test_design_hygiene.mjs
  //    passes standalone (rc=0).
  // ============================================================================
  {
    const auditSrc = await fs.readFile(path.join(here, 'test_audit_regressions.mjs'), 'utf8');
    assert.ok(
      !/exceeds\s+500L?\s+limit|portsLines\s*<=\s*500/.test(auditSrc),
      'D3: test_audit_regressions.mjs must not duplicate standalone design-doc <= 500 LOC checks from test_design_hygiene.mjs',
    );
    const rHygiene = await runCmd(process.execPath, [path.join(here, 'test_design_hygiene.mjs')]);
    assert.equal(rHygiene.status, 0, `D3: test_design_hygiene.mjs failed: ${rHygiene.stderr}`);
    assert.match(rHygiene.stdout, /DESIGN_HYGIENE_OK/);

    const rAudit = await runCmd(process.execPath, [path.join(here, 'test_audit_regressions.mjs')]);
    assert.equal(rAudit.status, 0, `D3: test_audit_regressions.mjs failed: ${rAudit.stderr}`);
    assert.match(rAudit.stdout, /AUDIT_JS_REGRESSIONS_OK/);
  }
} finally {
  await fs.rm(tmpDir, { recursive: true, force: true });
}

console.log('CODEX_D1_D2_D3_PLAYGROUND_SITE_TESTS_OK');
