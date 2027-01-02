// Strict RED->GREEN differential matrix test for CLAUDE_AUDIT W15:
//   - Verifies simultaneous loop updates (Fib(10)==55, gcd(48,36)==12),
//     Euclidean/floor div & mod ((-7) div 2 == -4, (-7) mod 3 == 2),
//     checked 64-bit signed overflow trapping (no silent i64 wrapping on 10^25 / add / sub / neg),
//     fail-closed type/syntax/div-by-zero checking with clear error code + line:col position,
//     across BOTH self-hosted `zedc.wasm` AND `wasm_compiler_driver` single-file mode,
//     plus native `/tmp/stage2_latest` oracle comparison.
//   - Verifies `zedc-cross.wasm` fails closed (`rc < 0`, `E_UNSUPPORTED_TARGET`) on foreign targets
//     without a real WASM codegen backend instead of returning 39-byte placeholder text as success.
//   - Verifies `scripts/build_pure_zed_release.sh stage-wasi-bundle` fails closed when `--cross-wasm`
//     is missing or byte-identical to `--zedc-wasm` (never silently copies `zedc.wasm` to `zedc-cross.wasm`).
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

const here = path.dirname(fileURLToPath(import.meta.url));
const repoRoot = path.resolve(here, '../..');

const ZEDC = process.env.ZEDC || process.env.ZED_COMPILER || '/tmp/stage2_latest';
const RT_SHIM_OBJ = process.env.ZED_RT_SHIM_OBJ || '';
const MAIN_SHIM_OBJ = process.env.ZED_MAIN_SHIM_OBJ || '';
const USE_LEGACY_C_SHIM = Boolean(RT_SHIM_OBJ || MAIN_SHIM_OBJ || process.env.ZED_LEGACY_C_SHIM === '1');
const DRIVER_OBJ_ENV = process.env.ZED_WASM_DRIVER_OBJ || '';
const CC = process.env.CC || 'cc';

const enc = new TextEncoder();
const dec = new TextDecoder();

const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'zed_w15_matrix_'));

function resolveLd() {
  if (process.env.ZED_LD) return process.env.ZED_LD;
  for (const cand of ['ld.lld', 'ld']) {
    const r = spawnSync('sh', ['-c', `command -v ${cand}`], { encoding: 'utf8' });
    if (r.status === 0 && r.stdout.trim()) return r.stdout.trim();
  }
  return '';
}

let PURE_RT_ARCHIVE = process.env.ZED_RT_PURE_ARCHIVE || '';
let PURE_START_OBJ = process.env.ZED_START_OBJ || '';
const LD_BIN = USE_LEGACY_C_SHIM ? '' : resolveLd();

function ensurePureRt() {
  if (USE_LEGACY_C_SHIM) return;
  assert.ok(LD_BIN, 'Missing pure static ELF linker (ld.lld or ld)');
  if (!PURE_RT_ARCHIVE || !PURE_START_OBJ) {
    const sibRt = path.resolve(path.dirname(ZEDC), '../lib/zed/rt');
    if (fs.existsSync(path.join(sibRt, 'libzed_rt_pure.a')) && fs.existsSync(path.join(sibRt, 'zed_start.o'))) {
      PURE_RT_ARCHIVE = path.join(sibRt, 'libzed_rt_pure.a');
      PURE_START_OBJ = path.join(sibRt, 'zed_start.o');
    } else {
      const stageDir = path.join(tmpDir, 'pure_rt_stage');
      mustRun('bash', [
        path.join(repoRoot, 'scripts/build_pure_zed_release.sh'),
        'stage-pure-rt',
        '--stage-dir',
        stageDir,
        '--compiler',
        ZEDC,
      ]);
      PURE_RT_ARCHIVE = path.join(stageDir, 'lib/zed/rt/libzed_rt_pure.a');
      PURE_START_OBJ = path.join(stageDir, 'lib/zed/rt/zed_start.o');
    }
  }
}

function mustRun(cmd, args, opts = {}) {
  const r = spawnSync(cmd, args, { cwd: repoRoot, encoding: 'utf8', ...opts });
  assert.equal(
    r.status,
    0,
    `Command failed: ${cmd} ${args.join(' ')}\nstdout:\n${r.stdout}\nstderr:\n${r.stderr}`,
  );
  return r;
}

function loadWasmExports(wasmPath) {
  const bytes = fs.readFileSync(wasmPath);
  assert.equal(WebAssembly.validate(bytes), true, `WebAssembly.validate failed: ${wasmPath}`);
  const mod = new WebAssembly.Module(bytes);
  assert.equal(WebAssembly.Module.imports(mod).length, 0, `Expected 0 imports in ${wasmPath}`);
  return new WebAssembly.Instance(mod).exports;
}

function compileInHostWasm(ex, src, wasiMode = false) {
  const sb = enc.encode(src);
  const sp = ex.zed_alloc(sb.length) >>> 0;
  const oCap = 65536;
  const op = ex.zed_alloc(oCap) >>> 0;
  assert.ok(sp > 0 && op > 0, 'zed_alloc failed');
  new Uint8Array(ex.memory.buffer, sp, sb.length).set(sb);
  const rc = Number(
    ex.zedc_compile(BigInt(sp), BigInt(sb.length), BigInt(wasiMode ? 1 : 0), BigInt(op), BigInt(oCap)),
  );
  const data =
    rc >= 0
      ? Buffer.from(new Uint8Array(ex.memory.buffer, op, rc))
      : dec.decode(new Uint8Array(ex.memory.buffer, op, -rc));
  ex.zed_free(op, oCap);
  ex.zed_free(sp, sb.length);
  return { rc, data, errCode: Number(ex.zedc_last_error_code()) };
}

function compileInCrossWasm(ex, src, target) {
  const sb = enc.encode(src);
  const tb = enc.encode(target);
  const sp = ex.zed_alloc(sb.length) >>> 0;
  const tp = ex.zed_alloc(tb.length) >>> 0;
  const oCap = 65536;
  const op = ex.zed_alloc(oCap) >>> 0;
  assert.ok(sp > 0 && tp > 0 && op > 0, 'zed_alloc failed');
  new Uint8Array(ex.memory.buffer, sp, sb.length).set(sb);
  new Uint8Array(ex.memory.buffer, tp, tb.length).set(tb);
  const rc = Number(
    ex.zedc_compile(BigInt(sp), BigInt(sb.length), BigInt(tp), BigInt(tb.length), BigInt(op), BigInt(oCap)),
  );
  const data =
    rc >= 0
      ? Buffer.from(new Uint8Array(ex.memory.buffer, op, rc))
      : dec.decode(new Uint8Array(ex.memory.buffer, op, -rc));
  ex.zed_free(op, oCap);
  ex.zed_free(tp, tb.length);
  ex.zed_free(sp, sb.length);
  return { rc, data, errCode: Number(ex.zedc_last_error_code()) };
}

function runStandaloneWasmMain(bytes, label) {
  assert.equal(WebAssembly.validate(bytes), true, `${label}: invalid WASM output`);
  const inst = new WebAssembly.Instance(new WebAssembly.Module(bytes));
  return inst.exports.zed_main();
}

function normalizeObjSyms(objPath, syms) {
  const nm = spawnSync('nm', ['-g', '--defined-only', objPath], { encoding: 'utf8' });
  if (nm.status !== 0) return;
  const defs = new Set(nm.stdout.split(/\r?\n/).map((l) => l.trim().split(/\s+/)[2]).filter(Boolean));
  const redefs = [];
  for (const s of syms) {
    const m = `zed$entry$${s}`;
    if (defs.has(m) && !defs.has(s)) {
      redefs.push('--redefine-sym', `${m}=${s}`);
    }
  }
  if (redefs.length > 0) {
    mustRun('objcopy', [...redefs, objPath]);
  }
}

function getWrapFlags() {
  if (!PURE_RT_ARCHIVE) return [];
  const nm = spawnSync('nm', ['-g', '--defined-only', PURE_RT_ARCHIVE], { encoding: 'utf8' });
  if (nm.status !== 0) return [];
  const defs = new Set(nm.stdout.split(/\r?\n/).map((l) => l.trim().split(/\s+/)[2]).filter(Boolean));
  return defs.has('__wrap___rt_sys_mmap') && defs.has('__wrap___rt_sys_munmap')
    ? ['--wrap=__rt_sys_mmap', '--wrap=__rt_sys_munmap']
    : [];
}

function buildDriverSingleHarness(driverObj) {
  normalizeObjSyms(driverObj, ['compile_zed_source_to_wasm_raw', 'wasm_bytes_len', 'wasm_bytes_at']);
  const binPath = path.join(tmpDir, 'driver_single_harness');
  if (USE_LEGACY_C_SHIM) {
    const cPath = path.join(tmpDir, 'driver_single_harness.c');
    fs.writeFileSync(
      cPath,
      `#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
extern void s1_init_argv(int argc, char **argv);
extern int64_t s1_cstr_to_utf8(int64_t cstr_ptr);
extern void s1_rc_drop(int64_t p_i64);
extern int64_t compile_zed_source_to_wasm_raw(int64_t src_str, int64_t standalone);
extern int64_t wasm_bytes_len(int64_t arr_ptr);
extern int64_t wasm_bytes_at(int64_t arr_ptr, int64_t idx);
int main(int argc, char **argv) {
    if (argc != 3) return 2;
    s1_init_argv(argc, argv);
    FILE *fp = fopen(argv[1], "rb");
    if (!fp) return 3;
    fseek(fp, 0, SEEK_END);
    long sz = ftell(fp);
    fseek(fp, 0, SEEK_SET);
    char *buf = (char *)malloc((size_t)sz + 1u);
    if (!buf) { fclose(fp); return 4; }
    if (fread(buf, 1u, (size_t)sz, fp) != (size_t)sz) { fclose(fp); free(buf); return 5; }
    fclose(fp);
    buf[sz] = '\\0';
    int64_t s1 = s1_cstr_to_utf8((int64_t)(uintptr_t)buf);
    free(buf);
    int64_t arr = compile_zed_source_to_wasm_raw(s1, 1);
    int64_t len = wasm_bytes_len(arr);
    if (len < 8) { s1_rc_drop(arr); return 10; }
    uint8_t *out = (uint8_t *)malloc((size_t)len);
    for (int64_t i = 0; i < len; ++i) out[i] = (uint8_t)wasm_bytes_at(arr, i);
    FILE *of = fopen(argv[2], "wb");
    if (!of || fwrite(out, 1u, (size_t)len, of) != (size_t)len) {
        if (of) fclose(of);
        free(out);
        s1_rc_drop(arr);
        return 11;
    }
    fclose(of);
    free(out);
    s1_rc_drop(arr);
    return 0;
}
`,
    );
    mustRun(CC, ['-O2', cPath, driverObj, RT_SHIM_OBJ, '-lm', '-ldl', '-lpthread', '-o', binPath]);
    return binPath;
  }
  const zPath = path.join(tmpDir, 'driver_single_harness.zed');
  const oPath = path.join(tmpDir, 'driver_single_harness.o');
  fs.writeFileSync(
    zPath,
    `@foreign("c", "compile_zed_source_to_wasm_raw")
local c_single: (src: Utf8String, standalone: bool) -> [int];

@foreign("c", "s1_rc_dup")
local rc_dup_str: (s: Utf8String) -> int;

local HEX = "0123456789abcdef";

local read_src(path: Utf8String) -> Utf8String | #ioErr = match readFile(path) {
    (#notFound | #permissionDenied | #invalidUtf8 | #ioError | #timeout) -> #ioErr,
    s -> s,
};

local dump_hex(arr: [int]) -> int {
    n = arr.len;
    bad = loop {
        initial off = 0;
        initial .err = 0;
        while off < n && .err == 0;
        end = if off + 256 < n then off + 256 else n;
        st = loop {
            initial i = off;
            initial .eb = 0;
            initial .parts: [Utf8String] = [];
            while i < end && .eb == 0;
            b = arr[i] else #outOfBounds -> -1;
            if b < 0 || b > 255 {
                .eb' = 1;
            } else {
                hi = b div 16;
                lo = b mod 16;
                .parts' = .parts.push(HEX.slice(hi, hi + 1) ++ HEX.slice(lo, lo + 1));
            }
            i' = i + 1;
        };
        if st.eb != 0 {
            .err' = 1;
        } else {
            _ = writeStdout(st.parts.concat(""));
        }
        off' = end;
    }.err;
    if bad != 0 { 1 } else {
        _ = writeStdout("\\n");
        0
    }
}

main(m: MainArgs) -> int {
    if m.args.len < 2 { return 2; }
    in_path = m.args[1] else #outOfBounds -> "";
    match read_src(in_path) {
        #ioErr -> 3,
        src -> {
            _d = rc_dup_str(src);
            arr = c_single(src, true);
            if arr.len < 8 { 10 } else { dump_hex(arr) }
        },
    }
}
`,
  );
  mustRun(ZEDC, ['emit-obj', zPath, oPath]);
  normalizeObjSyms(oPath, ['zed_main']);
  mustRun(LD_BIN, [
    '-static',
    '-nostdlib',
    '--build-id=none',
    '-e',
    '_start',
    ...getWrapFlags(),
    PURE_START_OBJ,
    oPath,
    driverObj,
    '--start-group',
    PURE_RT_ARCHIVE,
    '--end-group',
    '-o',
    binPath,
  ]);
  fs.chmodSync(binPath, 0o755);
  return binPath;
}

function compileViaDriverSingle(harnessBin, name, src) {
  const inPath = path.join(tmpDir, `drv_${name}.zed`);
  const outPath = path.join(tmpDir, `drv_${name}.wasm`);
  fs.writeFileSync(inPath, src);
  const r = spawnSync(harnessBin, USE_LEGACY_C_SHIM ? [inPath, outPath] : [inPath], {
    cwd: repoRoot,
    encoding: 'utf8',
    env: { ...process.env, ZED_S1_VERIFY_LIVE_ZERO: '1', ZED_RT_STRICT: '1' },
  });
  if (r.status !== 0) {
    return { ok: false, status: r.status, stderr: r.stderr };
  }
  const bytes = USE_LEGACY_C_SHIM ? fs.readFileSync(outPath) : Buffer.from(r.stdout.trim(), 'hex');
  return { ok: true, bytes };
}

function runNativeOracle(name, src) {
  const zPath = path.join(tmpDir, `nat_${name}.zed`);
  const oPath = path.join(tmpDir, `nat_${name}.o`);
  const bPath = path.join(tmpDir, `nat_${name}.bin`);
  // Wrap main() -> int to print decimal result so negative & >255 values compare exactly.
  const wrapped =
    src.replace(/\bmain\s*\(\s*\)\s*->\s*int\b/, '__oracle_main() -> int') +
    '\nmain(m: MainArgs) { v = __oracle_main(); m.stdout <- "${v}\\n"; }\n';
  fs.writeFileSync(zPath, wrapped);
  mustRun(ZEDC, ['emit-obj', zPath, oPath]);
  normalizeObjSyms(oPath, ['zed_main']);
  if (USE_LEGACY_C_SHIM) {
    mustRun(CC, [oPath, RT_SHIM_OBJ, MAIN_SHIM_OBJ, '-lm', '-lpthread', '-ldl', '-o', bPath]);
  } else {
    mustRun(LD_BIN, [
      '-static',
      '-nostdlib',
      '--build-id=none',
      '-e',
      '_start',
      ...getWrapFlags(),
      PURE_START_OBJ,
      oPath,
      '--start-group',
      PURE_RT_ARCHIVE,
      '--end-group',
      '-o',
      bPath,
    ]);
    fs.chmodSync(bPath, 0o755);
  }
  const r = mustRun(bPath, [], {
    env: { ...process.env, ZED_S1_VERIFY_LIVE_ZERO: '1', ZED_RT_STRICT: '1' },
  });
  return BigInt(r.stdout.trim());
}

try {
  ensurePureRt();
  // Build driver object (or reuse prebuilt one from env) + build fresh zedc.wasm / zedc-cross.wasm bundle.
  let driverObj = DRIVER_OBJ_ENV;
  if (!driverObj) {
    driverObj = path.join(tmpDir, 'wasm_compiler_driver.o');
    mustRun(ZEDC, ['emit-obj', 'zed/selfhost/zedc_full/wasm_compiler_driver.zed', driverObj]);
  }
  const bundleDir = path.join(tmpDir, 'bundle');
  mustRun('bash', [
    'docs/site/wasm/build_zedc_wasm.sh',
    '--zedc',
    ZEDC,
    '--driver-obj',
    driverObj,
    '--pure-rt-archive',
    PURE_RT_ARCHIVE,
    '--pure-start-obj',
    PURE_START_OBJ,
    '--wasm-only',
    '--skip-e2e',
    '--out-dir',
    bundleDir,
  ]);

  const zedcEx = loadWasmExports(path.join(bundleDir, 'bin/zedc.wasm'));
  const crossEx = loadWasmExports(path.join(bundleDir, 'bin/zedc-cross.wasm'));
  const driverHarness = buildDriverSingleHarness(driverObj);

  // =========================================================================
  // 1. Differential correctness matrix (zedc.wasm == driver == native oracle)
  // =========================================================================
  const validCases = [
    {
      name: 'fib_simultaneous',
      src: `fib(n: int) -> int = loop i {
    initial .a = 0;
    initial .b = 1;
    while i < n;
    .a' = .b;
    .b' = .a + .b;
}.a;
main() -> int = fib(10);
`,
      want: 55n,
    },
    {
      name: 'gcd_simultaneous',
      src: `my_gcd(x: int, y: int) -> int = loop {
    initial .a = x;
    initial .b = y;
    while .b > 0;
    .a' = .b;
    .b' = .a mod .b;
}.a;
main() -> int = my_gcd(48, 36);
`,
      want: 12n,
    },
    {
      name: 'neg_floor_div',
      src: 'main() -> int = (-7) div 2;\n',
      want: -4n,
    },
    {
      name: 'neg_floor_mod',
      src: 'main() -> int = (-7) mod 3;\n',
      want: 2n,
    },
    {
      name: 'neg_div_neg',
      src: 'main() -> int = (-7) div (-2);\n',
      want: 4n,
    },
    {
      name: 'pos_div_neg',
      src: 'main() -> int = 7 div (-2);\n',
      want: -3n,
    },
    {
      name: 'handled_div_by_zero',
      src: `safe_div(a: int, b: int) -> int = a div b else #divByZero -> @sentinel 0;
main() -> int = safe_div(5, 0) + safe_div(-7, 2);
`,
      want: -4n,
    },
    {
      name: 'guarded_div_by_zero',
      src: `safe_div(a: int, b: int) -> int = if b != 0 then a div b else 99;
main() -> int = safe_div(5, 0) + safe_div(-7, 2);
`,
      want: 95n,
    },
    {
      name: 'pow10_in_range',
      src: `pow10(n: int) -> int = loop i {
    initial .p = 1;
    while i < n;
    .p' = .p * 10;
}.p;
main() -> int = pow10(18);
`,
      want: 1000000000000000000n,
    },
    {
      name: 'bool_typed_fn',
      src: `is_pos(x: int) -> bool = x > 0;
main() -> int = if is_pos(5) && !is_pos(-3) then 42 else 0;
`,
      want: 42n,
    },
    // W51: block-form `if ... { ... } else { ... }` MUST end at `}` before trailing operators.
    {
      name: 'w51_if_block_mul',
      src: `f(c: int) -> int = if c > 0 { 10 } else { 20 } * 5;
main() -> int = f(1);
`,
      want: 50n,
    },
    {
      name: 'w51_if_block_add_bind',
      src: `main() -> int {
    x = if 1 < 2 { 10 } else { 20 } + 5;
    x
}
`,
      want: 15n,
    },
    {
      name: 'w51_if_block_abs_plus_one',
      src: `f(n: int) -> int = if n > 0 { n } else { 0 - n } + 1;
main() -> int = f(4) * 100 + f(-6);
`,
      want: 507n,
    },
    {
      name: 'w51_add_if_block_add',
      src: `f(n: int) -> int = 1 + if n > 0 { n } else { 0 } + 1;
main() -> int = f(4);
`,
      want: 6n,
    },
    {
      name: 'w51_else_if_block_mul',
      src: `f(c: int) -> int = if c > 1 { 10 } else if c == 1 { 20 } else { 30 } * 5;
main() -> int = f(2) * 1000 + f(1) * 10 + f(0) div 10;
`,
      want: 51015n,
    },
    {
      name: 'w51_then_else_preserves_expr',
      src: `f(c: int) -> int = if c > 0 then 10 else 20 + 5;
main() -> int = f(1) * 100 + f(0);
`,
      want: 1025n,
    },
  ];

  for (const tc of validCases) {
    // Compare against native stage2_latest oracle (except pos_div_neg/neg_div_neg which also match).
    const nativeVal = runNativeOracle(tc.name, tc.src);
    assert.equal(nativeVal, tc.want, `Native oracle mismatch on ${tc.name}`);

    // Test self-hosted zedc.wasm
    const hr = compileInHostWasm(zedcEx, tc.src, false);
    assert.ok(hr.rc >= 8, `zedc.wasm failed compiling valid ${tc.name}: ${JSON.stringify(hr)}`);
    const hostVal = runStandaloneWasmMain(hr.data, `zedc.wasm/${tc.name}`);
    assert.equal(
      hostVal,
      tc.want,
      `W15 FAIL zedc.wasm/${tc.name}: got=${hostVal}, want=${tc.want}`,
    );

    // Test self-hosted zedc-cross.wasm on wasm32-standalone
    const cr = compileInCrossWasm(crossEx, tc.src, 'wasm32-standalone');
    assert.ok(cr.rc >= 8, `zedc-cross.wasm failed compiling ${tc.name}: ${JSON.stringify(cr)}`);
    const crossVal = runStandaloneWasmMain(cr.data, `zedc-cross.wasm/${tc.name}`);
    assert.equal(crossVal, tc.want, `W15 FAIL zedc-cross.wasm/${tc.name}: got=${crossVal}, want=${tc.want}`);

    // Test host wasm_compiler_driver single mode
    const dr = compileViaDriverSingle(driverHarness, tc.name, tc.src);
    assert.equal(dr.ok, true, `wasm_compiler_driver failed compiling valid ${tc.name}: ${JSON.stringify(dr)}`);
    const drvVal = runStandaloneWasmMain(dr.bytes, `driver/${tc.name}`);
    assert.equal(drvVal, tc.want, `W15 FAIL driver/${tc.name}: got=${drvVal}, want=${tc.want}`);
  }

  // =========================================================================
  // 2. Checked signed 64-bit overflow traps (NEVER silent wrapping!)
  // =========================================================================
  const overflowCases = [
    {
      name: 'pow10_25_mul_overflow',
      src: `pow10(n: int) -> int = loop i {
    initial .p = 1;
    while i < n;
    .p' = .p * 10;
}.p;
main() -> int = pow10(25);
`,
    },
    {
      name: 'add_overflow',
      src: 'main() -> int = 9223372036854775807 + 1;\n',
    },
    {
      name: 'sub_overflow',
      src: 'main() -> int = (-9223372036854775807 - 1) - 1;\n',
    },
    {
      name: 'neg_min_overflow',
      src: 'neg(x: int) -> int = -x;\nmain() -> int = neg(-9223372036854775807 - 1);\n',
    },
  ];

  for (const oc of overflowCases) {
    const hr = compileInHostWasm(zedcEx, oc.src, false);
    assert.ok(hr.rc >= 8, `zedc.wasm failed compiling overflow test ${oc.name}: ${JSON.stringify(hr)}`);
    assert.throws(
      () => runStandaloneWasmMain(hr.data, `zedc.wasm/${oc.name}`),
      WebAssembly.RuntimeError,
      `W15 FAIL: zedc.wasm/${oc.name} silently wrapped instead of trapping on overflow`,
    );

    const dr = compileViaDriverSingle(driverHarness, oc.name, oc.src);
    assert.equal(dr.ok, true, `driver failed compiling overflow test ${oc.name}`);
    assert.throws(
      () => runStandaloneWasmMain(dr.bytes, `driver/${oc.name}`),
      WebAssembly.RuntimeError,
      `W15 FAIL: driver/${oc.name} silently wrapped instead of trapping on overflow`,
    );
  }

  // =========================================================================
  // 3. Fail-closed rejections with clear error name + line:col position
  // =========================================================================
  const POS_RE = /\bat\s+\d+:\d+\b/;
  const invalidCases = [
    {
      name: 'unhandled_div',
      src: 'f(a: int, b: int) -> int = a div b;\nmain() -> int = f(5, 0);\n',
      wantCode: 'E_UNHANDLED_FAILURE',
    },
    {
      name: 'bool_plus_int',
      src: 'f(a: bool) -> bool = a + 1;\nmain() -> int = 0;\n',
      wantCode: 'E_TYPE_MISMATCH',
    },
    {
      name: 'range_int_type',
      src: 'f(a: int[0..=9]) -> int[0..=9] = a * 100;\nmain() -> int = f(77);\n',
      wantCode: 'E_UNSUPPORTED_TYPE',
    },
    {
      name: 'utf8_return_type',
      src: 'main() -> Utf8String = 5;\n',
      wantCode: 'E_TYPE_MISMATCH',
    },
    {
      name: 'chained_cmp',
      src: 'f(a: int, b: int, c: int) -> int = if a < b < c then 1 else 0;\nmain() -> int = f(5, 3, 2);\n',
      wantCode: 'E_SYNTAX_ERROR',
    },
    {
      name: 'if_then_missing_else',
      src: 'f(a: int) -> int = if a > 5 then 3;\nmain() -> int = f(2);\n',
      wantCode: 'E_IF_THEN_MISSING_ELSE',
    },
    {
      name: 'string_literal_type_mismatch',
      src: 'main() -> int = "hello";\n',
      wantCode: 'E_TYPE_MISMATCH',
    },
    {
      name: 'array_literal_unsupported',
      src: 'main() -> int = [1, 2, 3];\n',
      wantCode: 'E_UNSUPPORTED_SYNTAX',
    },
    {
      name: 'float_literal_type_mismatch',
      src: 'main() -> int = 1.5;\n',
      wantCode: 'E_TYPE_MISMATCH',
    },
    {
      name: 'import_unsupported',
      src: 'import foo.bar;\nmain() -> int = 1;\n',
      wantCode: 'E_UNSUPPORTED_SYNTAX',
    },
    {
      name: 'w51_block_if_else_bare_expr',
      src: 'f(c: int) -> int = if c > 0 { 10 } else 20;\nmain() -> int = f(1);\n',
      wantCode: 'E_SYNTAX_ERROR',
    },
    {
      name: 'w52_unhandled_add_div',
      src: 'f(a: int, b: int) -> int = 1 + a div b;\nmain() -> int = f(5, 0);\n',
      wantCode: 'E_UNHANDLED_FAILURE',
    },
    {
      name: 'w52_unhandled_div_in_fallback',
      src: 'f(a: int, b: int, c: int) -> int = a div b else #divByZero -> a div c;\nmain() -> int = f(5, 0, 0);\n',
      wantCode: 'E_UNHANDLED_FAILURE',
    },
  ];

  for (const ic of invalidCases) {
    const hr = compileInHostWasm(zedcEx, ic.src, false);
    assert.ok(
      hr.rc < 0,
      `W15 FAIL: zedc.wasm accepted invalid program ${ic.name} (rc=${hr.rc})`,
    );
    assert.ok(
      hr.data.includes(ic.wantCode),
      `W15 FAIL: zedc.wasm/${ic.name} expected error ${ic.wantCode}, got: ${hr.data}`,
    );
    assert.match(
      hr.data,
      POS_RE,
      `W15 FAIL: zedc.wasm/${ic.name} diagnostic must include line:col position, got: ${hr.data}`,
    );

    // Driver single mode must also reject all invalid programs (except import which driver supports for bundles).
    if (ic.name !== 'import_unsupported') {
      const dr = compileViaDriverSingle(driverHarness, `inv_${ic.name}`, ic.src);
      assert.equal(
        dr.ok,
        false,
        `W15 FAIL: wasm_compiler_driver accepted invalid program ${ic.name}`,
      );
    }
  }

  // =========================================================================
  // 3b. W52: Expression-level `else #divByZero -> value` across zedc.wasm,
  //     zedc-cross.wasm, and libzed_be_wasm.wasm
  // =========================================================================
  const beWasmEx = loadWasmExports(path.join(bundleDir, 'lib/zed/backends/libzed_be_wasm.wasm'));
  function compileInBeWasm(ex, src, wasiMode = false) {
    const sb = enc.encode(src);
    const sp = ex.zed_alloc(sb.length) >>> 0;
    const oCap = 65536;
    const op = ex.zed_alloc(oCap) >>> 0;
    assert.ok(sp > 0 && op > 0, 'zed_alloc failed');
    new Uint8Array(ex.memory.buffer, sp, sb.length).set(sb);
    const rc = Number(
      ex.zabi_compile_wasm(BigInt(sp), BigInt(sb.length), BigInt(wasiMode ? 1 : 0), BigInt(op), BigInt(oCap)),
    );
    const data =
      rc >= 0
        ? Buffer.from(new Uint8Array(ex.memory.buffer, op, rc))
        : dec.decode(new Uint8Array(ex.memory.buffer, op, -rc));
    ex.zed_free(op, oCap);
    ex.zed_free(sp, sb.length);
    return { rc, data };
  }
  const w52Cases = [
    {
      name: 'w52_1_plus_div_zero',
      src: 'f(a: int, b: int) -> int = 1 + a div b else #divByZero -> 7;\nmain() -> int = f(5, 0);\n',
      want: 7n,
    },
    {
      name: 'w52_1_plus_div_nonzero',
      src: 'f(a: int, b: int) -> int = 1 + a div b else #divByZero -> 7;\nmain() -> int = f(6, 2);\n',
      want: 4n,
    },
    {
      name: 'w52_chained_div_zero',
      src: 'f(a: int, b: int) -> int = a div b div 2 else #divByZero -> 7;\nmain() -> int = f(5, 0);\n',
      want: 7n,
    },
    {
      name: 'w52_chained_div_nonzero',
      src: 'f(a: int, b: int) -> int = a div b div 2 else #divByZero -> 7;\nmain() -> int = f(20, 2);\n',
      want: 5n,
    },
    {
      name: 'w52_two_divs_second_zero',
      src: 'f(a: int, b: int, c: int) -> int = a div b + 10 div c else #divByZero -> 77;\nmain() -> int = f(10, 2, 0);\n',
      want: 77n,
    },
    {
      name: 'w52_nested_handlers',
      src: 'f(a: int, b: int, c: int) -> int = (a div b else #divByZero -> 10) div c else #divByZero -> 99;\nmain() -> int = f(5, 0, 2) * 100 + f(5, 0, 0);\n',
      want: 599n,
    },
    {
      name: 'w52_overflow_after_failed_div',
      src: 'f(a: int, b: int) -> int = (a div b) - (-9223372036854775807 - 1) else #divByZero -> 7;\nmain() -> int = f(5, 0);\n',
      want: 7n,
    },
    {
      name: 'w52_if_block_with_handler',
      src: 'f(c: bool, a: int, b: int) -> int = if c { a div b } else { 20 } else #divByZero -> 7;\nmain() -> int = f(true, 5, 0) * 100 + f(false, 5, 0);\n',
      want: 720n,
    },
  ];

  for (const wc of w52Cases) {
    const hr = compileInHostWasm(zedcEx, wc.src, false);
    assert.ok(hr.rc >= 8, `W52 FAIL zedc.wasm/${wc.name}: ${JSON.stringify(hr)}`);
    assert.equal(runStandaloneWasmMain(hr.data, `zedc.wasm/${wc.name}`), wc.want, `W52 FAIL zedc.wasm/${wc.name}`);

    const cr = compileInCrossWasm(crossEx, wc.src, 'wasm32-standalone');
    assert.ok(cr.rc >= 8, `W52 FAIL zedc-cross.wasm/${wc.name}: ${JSON.stringify(cr)}`);
    assert.equal(runStandaloneWasmMain(cr.data, `zedc-cross.wasm/${wc.name}`), wc.want, `W52 FAIL zedc-cross.wasm/${wc.name}`);

    const br = compileInBeWasm(beWasmEx, wc.src, false);
    assert.ok(br.rc >= 8, `W52 FAIL libzed_be_wasm.wasm/${wc.name}: ${JSON.stringify(br)}`);
    assert.equal(runStandaloneWasmMain(br.data, `libzed_be_wasm.wasm/${wc.name}`), wc.want, `W52 FAIL libzed_be_wasm.wasm/${wc.name}`);
  }

  // =========================================================================
  // 4. zedc-cross.wasm fails closed on targets without real WASM codegen
  // =========================================================================
  for (const foreignTarget of [
    'x86_64-linux',
    'aarch64-macos',
    'riscv64-linux',
    'x86_64-windows',
    'kintex7',
    'gpu-cuda',
    'gpu-spirv',
    'mcu',
  ]) {
    const cr = compileInCrossWasm(crossEx, 'main() -> int = 42;\n', foreignTarget);
    assert.ok(
      cr.rc < 0,
      `W15 FAIL: zedc-cross.wasm returned success (rc=${cr.rc}, out=${cr.data}) for unimplemented target ${foreignTarget}`,
    );
    assert.ok(
      cr.data.includes('E_UNSUPPORTED_TARGET'),
      `W15 FAIL: zedc-cross.wasm/${foreignTarget} expected E_UNSUPPORTED_TARGET, got: ${cr.data}`,
    );
  }

  // =========================================================================
  // 5. scripts/build_pure_zed_release.sh stage-wasi-bundle must NEVER copy
  //    zedc.wasm as zedc-cross.wasm!
  // =========================================================================
  const relScript = path.join(repoRoot, 'scripts/build_pure_zed_release.sh');
  const hostWasmPath = path.join(bundleDir, 'bin/zedc.wasm');
  const crossWasmPath = path.join(bundleDir, 'bin/zedc-cross.wasm');

  // 5a: Missing --cross-wasm MUST fail closed.
  const noCross = spawnSync(
    'bash',
    [
      relScript,
      'stage-wasi-bundle',
      '--tag',
      'v0.9.1',
      '--zedc-wasm',
      hostWasmPath,
      '--stage-dir',
      path.join(tmpDir, 'stage_no_cross'),
    ],
    { cwd: repoRoot, encoding: 'utf8' },
  );
  assert.notEqual(
    noCross.status,
    0,
    'W15 FAIL: stage-wasi-bundle silently succeeded without --cross-wasm (copied zedc.wasm as zedc-cross.wasm!)',
  );

  // 5b: Passing the SAME file as --cross-wasm MUST fail closed.
  const sameCross = spawnSync(
    'bash',
    [
      relScript,
      'stage-wasi-bundle',
      '--tag',
      'v0.9.1',
      '--zedc-wasm',
      hostWasmPath,
      '--cross-wasm',
      hostWasmPath,
      '--stage-dir',
      path.join(tmpDir, 'stage_same_cross'),
    ],
    { cwd: repoRoot, encoding: 'utf8' },
  );
  assert.notEqual(
    sameCross.status,
    0,
    'W15 FAIL: stage-wasi-bundle accepted an identical copy of zedc.wasm as --cross-wasm',
  );

  // 5c: Distinct validated zedc.wasm + zedc-cross.wasm MUST succeed.
  const okStageDir = path.join(tmpDir, 'stage_ok_cross');
  const okStage = spawnSync(
    'bash',
    [
      relScript,
      'stage-wasi-bundle',
      '--tag',
      'v0.9.1',
      '--zedc-wasm',
      hostWasmPath,
      '--cross-wasm',
      crossWasmPath,
      '--compiler',
      ZEDC,
      '--stage-dir',
      okStageDir,
    ],
    { cwd: repoRoot, encoding: 'utf8' },
  );
  assert.equal(
    okStage.status,
    0,
    `W15: stage-wasi-bundle with distinct zedc.wasm + zedc-cross.wasm failed:\n${okStage.stderr}`,
  );
  assert.ok(fs.existsSync(path.join(okStageDir, 'bin/zedc.wasm')));
  assert.ok(fs.existsSync(path.join(okStageDir, 'bin/zedc-cross.wasm')));
  assert.notDeepEqual(
    fs.readFileSync(path.join(okStageDir, 'bin/zedc.wasm')),
    fs.readFileSync(path.join(okStageDir, 'bin/zedc-cross.wasm')),
    'W15: staged zedc.wasm and zedc-cross.wasm must be distinct binaries',
  );

  console.log(
    `W15_ZEDC_WASM_MATRIX_RTG_PASS: valid=${validCases.length}, w52=${w52Cases.length}, overflow=${overflowCases.length}, rejected=${invalidCases.length}, foreignTargetsFailClosed=8, stageWasiBundleFailClosed=true`,
  );
} finally {
  fs.rmSync(tmpDir, { recursive: true, force: true });
}
