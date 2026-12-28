#!/usr/bin/env bash
# End-to-end live build and execution verification suite for:
#   1. Self-hosting `zedc.wasm` (host-only WASM32 compiler emitting valid runnable Gen-2 WASM32 modules),
#   2. Modular `zedc-cross.wasm` (`libzed_be_*.wasm` x `libzed_os_*.wasm` cross-target compiler),
#   3. Pure-Zed `docs/site/wasm/playground_main.zed` & `docs/site/wasm/zed_playground.wasm`
#      (`wasm-validate` + `node --test docs/site/runtime/test_playground_wasm_e2e.mjs`).
#
# All failure exit codes are strictly in 1..125.
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
REPO_ROOT="$(cd "$SCRIPT_DIR/../.." && pwd)"

ZEDC="${ZEDC:-/tmp/stage2_latest}"
DRIVER_OBJ="${ZED_WASM_DRIVER_OBJ:-}"
PG_OBJ="${ZED_PG_MAIN_OBJ:-}"
PURE_RT_ARCHIVE="${ZED_RT_PURE_ARCHIVE:-}"
PURE_START_OBJ="${ZED_START_OBJ:-}"

usage() {
  cat <<'EOF'
Usage: scripts/tests/test_wasm_selfhost_compiler_e2e.sh [OPTIONS]

Runs the full live build and execution verification for zedc.wasm, zedc-cross.wasm,
all 12 modular backend/OS .wasm plugins, docs/site/wasm/playground_main.zed, and
docs/site/wasm/zed_playground.wasm.

Options:
  --zedc <path>            Compiler binary (default: $ZEDC or /tmp/stage2_latest)
  --driver-obj <path>      Optional precompiled wasm_compiler_driver.o
  --playground-obj <path>  Optional precompiled playground_main.o
  --pure-rt-archive <path> Optional prebuilt pure-Zed libzed_rt_pure.a
  --pure-start-obj <path>  Optional prebuilt pure-Zed CRT-free zed_start.o
  -h, --help               Show this help message and exit
EOF
}

fail() {
  local rc="$1"
  shift
  echo "FAIL(rc=$rc): $*" >&2
  exit "$rc"
}

while [ "$#" -gt 0 ]; do
  case "$1" in
    --zedc)
      [ "$#" -ge 2 ] || fail 2 "--zedc requires a path"
      ZEDC="$2"
      shift 2
      ;;
    --driver-obj)
      [ "$#" -ge 2 ] || fail 2 "--driver-obj requires a file path"
      DRIVER_OBJ="$2"
      shift 2
      ;;
    --playground-obj)
      [ "$#" -ge 2 ] || fail 2 "--playground-obj requires a file path"
      PG_OBJ="$2"
      shift 2
      ;;
    --pure-rt-archive)
      [ "$#" -ge 2 ] || fail 2 "--pure-rt-archive requires a file path"
      PURE_RT_ARCHIVE="$2"
      shift 2
      ;;
    --pure-start-obj)
      [ "$#" -ge 2 ] || fail 2 "--pure-start-obj requires a file path"
      PURE_START_OBJ="$2"
      shift 2
      ;;
    -h|--help)
      usage
      exit 0
      ;;
    *)
      fail 2 "unknown option '$1'"
      ;;
  esac
done

[ -x "$ZEDC" ] || fail 10 "compiler binary not executable: $ZEDC"
command -v wasm-validate >/dev/null 2>&1 || fail 11 "wasm-validate not found on PATH"
command -v wasmtime >/dev/null 2>&1 || fail 12 "wasmtime not found on PATH"
command -v node >/dev/null 2>&1 || fail 13 "node not found on PATH"
command -v python3 >/dev/null 2>&1 || fail 14 "python3 not found on PATH"

TMP_WORK="$(mktemp -d "${TMPDIR:-/tmp}/zed_wasm_selfhost_e2e.XXXXXX")"
cleanup() {
  if [ -n "${TMP_WORK:-}" ] && [ -d "$TMP_WORK" ]; then
    rm -rf "$TMP_WORK"
  fi
}
trap cleanup EXIT

BUNDLE_OUT="$TMP_WORK/zedc_bundle"
GEN2_DIR="$TMP_WORK/gen2"
PG_OUT="$TMP_WORK/zed_playground_staged.wasm"
PG_PURE_OUT="$TMP_WORK/zed_playground_pure_abi.wasm"
mkdir -p "$BUNDLE_OUT" "$GEN2_DIR"

echo "=== [Gate 1/6] Formatting, static check, PortCaps=[], and LOC/width/fn-length budgets ==="
ZED_FILES=(
  "$REPO_ROOT/zed/selfhost/zedc_full/wasm_compiler_driver_mem.zed"
  "$REPO_ROOT/zed/selfhost/zedc_full/wasm_compiler_driver_aux.zed"
  "$REPO_ROOT/zed/selfhost/zedc_full/wasm_compiler_driver.zed"
  "$REPO_ROOT/docs/site/wasm/zedc_wasm_lex.zed"
  "$REPO_ROOT/docs/site/wasm/zedc_wasm_emit.zed"
  "$REPO_ROOT/docs/site/wasm/zedc_wasm_ops.zed"
  "$REPO_ROOT/docs/site/wasm/zedc_wasm_expr.zed"
  "$REPO_ROOT/docs/site/wasm/zedc_wasm_parse.zed"
  "$REPO_ROOT/docs/site/wasm/zedc_wasm_target.zed"
  "$REPO_ROOT/docs/site/wasm/zedc_wasm_host.zed"
  "$REPO_ROOT/docs/site/wasm/zedc_wasm_cross.zed"
  "$REPO_ROOT/docs/site/wasm/zedc_wasm_be_wasm.zed"
  "$REPO_ROOT/docs/site/wasm/playground_main.zed"
)
for zf in "${ZED_FILES[@]}"; do
  [ -f "$zf" ] || fail 20 "missing required .zed file: $zf"
  "$ZEDC" fmt --check "$zf" >/dev/null || fail 21 "fmt --check failed: $zf"
  "$ZEDC" check "$zf" >/dev/null || fail 22 "check failed: $zf"
done

python3 - "${ZED_FILES[@]}" <<'PY' || fail 23 "Zed file budget or PortCaps=[] violation"
import re, sys
for path in sys.argv[1:]:
    txt = open(path, encoding="utf-8").read()
    lines = txt.splitlines()
    assert "PortCaps = [];" in txt, f"{path}: missing PortCaps = [];"
    assert len(lines) <= 500, f"{path}: {len(lines)} lines > 500"
    max_col = max((len(l) for l in lines), default=0)
    assert max_col <= 110, f"{path}: max_col={max_col} > 110"
    fns = []
    cur = None
    for i, l in enumerate(lines, 1):
        if re.match(r"^(local\s+)?[a-zA-Z_][a-zA-Z0-9_]*\(", l):
            if cur:
                fns.append((cur[0], i - cur[1]))
            cur = (l.split("(")[0].strip(), i)
    if cur:
        fns.append((cur[0], len(lines) - cur[1] + 1))
    for nm, flen in fns:
        assert flen <= 80, f"{path}: function {nm} has {flen} lines > 80"
print(f"PASS [Gate 1/6]: {len(sys.argv)-1} .zed files pass fmt/check/PortCaps=[]/<=500L/<=110C/<=80L")
PY

echo "=== [Gate 2/6] Live build of zedc.wasm + zedc-cross.wasm + 12 modular backend/OS .wasm plugins ==="
BUILD_ZEDC_ARGS=(--zedc "$ZEDC" --out-dir "$BUNDLE_OUT")
[ -n "$DRIVER_OBJ" ] && BUILD_ZEDC_ARGS+=(--driver-obj "$DRIVER_OBJ")
[ -n "$PURE_RT_ARCHIVE" ] && BUILD_ZEDC_ARGS+=(--pure-rt-archive "$PURE_RT_ARCHIVE")
[ -n "$PURE_START_OBJ" ] && BUILD_ZEDC_ARGS+=(--pure-start-obj "$PURE_START_OBJ")
bash "$REPO_ROOT/docs/site/wasm/build_zedc_wasm.sh" "${BUILD_ZEDC_ARGS[@]}" || fail 30 "build_zedc_wasm.sh failed"

for req_wasm in \
  "$BUNDLE_OUT/bin/zedc.wasm" \
  "$BUNDLE_OUT/bin/zedc-cross.wasm" \
  "$BUNDLE_OUT/lib/zed/backends/libzed_be_x64.wasm" \
  "$BUNDLE_OUT/lib/zed/backends/libzed_be_arm64.wasm" \
  "$BUNDLE_OUT/lib/zed/backends/libzed_be_riscv64.wasm" \
  "$BUNDLE_OUT/lib/zed/backends/libzed_be_wasm.wasm" \
  "$BUNDLE_OUT/lib/zed/backends/libzed_be_kintex7.wasm" \
  "$BUNDLE_OUT/lib/zed/backends/libzed_be_ptx.wasm" \
  "$BUNDLE_OUT/lib/zed/backends/libzed_be_spirv.wasm" \
  "$BUNDLE_OUT/lib/zed/backends/libzed_be_mcu.wasm" \
  "$BUNDLE_OUT/lib/zed/backends/libzed_os_linux.wasm" \
  "$BUNDLE_OUT/lib/zed/backends/libzed_os_macos.wasm" \
  "$BUNDLE_OUT/lib/zed/backends/libzed_os_windows.wasm" \
  "$BUNDLE_OUT/lib/zed/backends/libzed_os_wasi.wasm"; do
  [ -s "$req_wasm" ] || fail 31 "missing emitted wasm: $req_wasm"
  wasm-validate "$req_wasm" || fail 32 "wasm-validate failed on $req_wasm"
done
echo "PASS [Gate 2/6]: all 14 bundle .wasm binaries emitted and validated cleanly"

echo "=== [Gate 3/6] Live Gen-2 self-hosting compilation INSIDE zedc.wasm & zedc-cross.wasm (Node + wasmtime) ==="
wt_host_ver="$(wasmtime --invoke zedc_abi_version "$BUNDLE_OUT/bin/zedc.wasm" 2>/dev/null | tr -d '\r\n ')"
wt_host_flag="$(wasmtime --invoke zedc_is_host_only "$BUNDLE_OUT/bin/zedc.wasm" 2>/dev/null | tr -d '\r\n ')"
wt_cross_ver="$(wasmtime --invoke zedc_abi_version "$BUNDLE_OUT/bin/zedc-cross.wasm" 2>/dev/null | tr -d '\r\n ')"
wt_cross_flag="$(wasmtime --invoke zedc_is_host_only "$BUNDLE_OUT/bin/zedc-cross.wasm" 2>/dev/null | tr -d '\r\n ')"
[ "$wt_host_ver" = "1" ] && [ "$wt_host_flag" = "1" ] || fail 40 "wasmtime zedc.wasm probe mismatch: ver=$wt_host_ver host=$wt_host_flag"
[ "$wt_cross_ver" = "1" ] && [ "$wt_cross_flag" = "0" ] || fail 41 "wasmtime zedc-cross.wasm probe mismatch: ver=$wt_cross_ver host=$wt_cross_flag"

node - "$BUNDLE_OUT" "$GEN2_DIR" <<'NODE' || fail 42 "Gate 3/4 live Gen-2 & host-only/cross-dispatch test failed"
const assert = require("node:assert/strict");
const { execFileSync } = require("node:child_process");
const fs = require("node:fs");
const path = require("node:path");

const [bundleDir, gen2Dir] = process.argv.slice(2);
const enc = new TextEncoder();
const dec = new TextDecoder();

function instantiateZeroImport(p) {
  const bytes = fs.readFileSync(p);
  assert.deepEqual(Array.from(bytes.subarray(0, 8)), [0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00]);
  assert.equal(WebAssembly.validate(bytes), true);
  const mod = new WebAssembly.Module(bytes);
  assert.equal(WebAssembly.Module.imports(mod).length, 0);
  return new WebAssembly.Instance(mod).exports;
}

function compileInHostWasm(ex, src, wasiMode) {
  const sb = enc.encode(src);
  const sp = ex.zed_alloc(sb.length) >>> 0;
  const oCap = 65536;
  const op = ex.zed_alloc(oCap) >>> 0;
  assert.ok(sp > 0 && op > 0);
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
  assert.ok(sp > 0 && tp > 0 && op > 0);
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

function resolveInCrossWasm(ex, target) {
  const tb = enc.encode(target);
  const tp = ex.zed_alloc(tb.length) >>> 0;
  const oCap = 256;
  const op = ex.zed_alloc(oCap) >>> 0;
  assert.ok(tp > 0 && op > 0);
  new Uint8Array(ex.memory.buffer, tp, tb.length).set(tb);
  const rc = Number(
    ex.zedc_resolve_backend(BigInt(tp), BigInt(tb.length), BigInt(op), BigInt(oCap)),
  );
  const data = dec.decode(new Uint8Array(ex.memory.buffer, op, Math.abs(rc)));
  ex.zed_free(op, oCap);
  ex.zed_free(tp, tb.length);
  return { rc, data, errCode: Number(ex.zedc_last_error_code()) };
}

function runWasmtimeExit(wasmPath) {
  try {
    execFileSync("wasmtime", [wasmPath], { stdio: "pipe" });
    return 0;
  } catch (err) {
    if (typeof err.status === "number") return err.status;
    throw err;
  }
}

function runWasmtimeInvoke(wasmPath, fnName) {
  const out = execFileSync("wasmtime", ["--invoke", fnName, wasmPath], {
    encoding: "utf8",
    stdio: ["ignore", "pipe", "ignore"],
  });
  return Number(out.trim());
}

const zedcEx = instantiateZeroImport(path.join(bundleDir, "bin/zedc.wasm"));
const crossEx = instantiateZeroImport(path.join(bundleDir, "bin/zedc-cross.wasm"));

// Dynamic non-hardcoded Zed programs proving authentic in-WASM parsing + WASM32 binary codegen!
const kA = 7;
const kB = 11;
const dynamicCases = [
  {
    name: "dyn_linear",
    src: `PortCaps = [];\nlin(x: int) -> int = x * ${kA} + ${kB};\nmain() -> int = lin(9);\n`,
    want: 9 * kA + kB,
  },
  {
    name: "dyn_fact",
    src: "PortCaps = [];\nfact(n: int) -> int = if n <= 1 then 1 else n * fact(n - 1);\nmain() -> int = fact(5);\n",
    want: 120,
  },
  {
    name: "dyn_collatz_steps",
    src: "PortCaps = [];\ncollatz(n: int) -> int = loop {\n  initial .x = n;\n  initial .steps = 0;\n  while x > 1;\n  x' = if x % 2 == 0 then x div 2 else x * 3 + 1;\n  steps' = steps + 1;\n}.steps;\nmain() -> int = collatz(27);\n",
    want: 111,
  },
];

for (const [label, isHost, ex] of [
  ["zedc", true, zedcEx],
  ["zedc_cross", false, crossEx],
]) {
  for (const tc of dynamicCases) {
    // 1. Standalone Gen-2 module -> validate + Node + wasmtime --invoke zed_main
    const rSa = isHost ? compileInHostWasm(ex, tc.src, false) : compileInCrossWasm(ex, tc.src, "wasm32");
    assert.ok(rSa.rc >= 8, `${label}/${tc.name} standalone compile failed: ${JSON.stringify(rSa)}`);
    assert.deepEqual(Array.from(rSa.data.subarray(0, 8)), [0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00]);
    const saPath = path.join(gen2Dir, `${label}_${tc.name}_sa.wasm`);
    fs.writeFileSync(saPath, rSa.data);
    execFileSync("wasm-validate", [saPath]);
    const saInst = new WebAssembly.Instance(new WebAssembly.Module(rSa.data));
    assert.equal(Number(saInst.exports.zed_main()), tc.want);
    assert.equal(runWasmtimeInvoke(saPath, "zed_main"), tc.want);

    // 2. WASI Preview 1 Gen-2 module -> validate + wasmtime exit code
    const rWasi = isHost ? compileInHostWasm(ex, tc.src, true) : compileInCrossWasm(ex, tc.src, "wasm32-wasi");
    assert.ok(rWasi.rc >= 8, `${label}/${tc.name} wasi compile failed: ${JSON.stringify(rWasi)}`);
    const wasiPath = path.join(gen2Dir, `${label}_${tc.name}_wasi.wasm`);
    fs.writeFileSync(wasiPath, rWasi.data);
    execFileSync("wasm-validate", [wasiPath]);
    assert.equal(runWasmtimeExit(wasiPath), tc.want);
  }
}

// Gate 4: Tree-shaken host-only zedc.wasm (no target selector exports) vs Cross-target modular backend dispatch
assert.equal(zedcEx.zedc_target_allowed, undefined, "zedc.wasm must not export zedc_target_allowed");
assert.equal(zedcEx.zedc_resolve_backend, undefined, "zedc.wasm must not export zedc_resolve_backend");
assert.equal(zedcEx.zedc_cross_backend_id, undefined, "zedc.wasm must not export zedc_cross_backend_id");

const resX64 = resolveInCrossWasm(crossEx, "x86_64-linux");
assert.ok(resX64.rc > 0, `zedc-cross.wasm must resolve x86_64-linux: ${JSON.stringify(resX64)}`);
assert.equal(resX64.data, "libzed_be_x64.wasm|libzed_os_linux.wasm");

const resArm = resolveInCrossWasm(crossEx, "aarch64-macos");
assert.ok(resArm.rc > 0 && resArm.data === "libzed_be_arm64.wasm|libzed_os_macos.wasm");

// W15 fail-closed contract: compiling foreign ISA targets without a WASM codegen backend returns E_UNSUPPORTED_TARGET.
const crossX64 = compileInCrossWasm(crossEx, "main() -> int = 42;", "x86_64-linux");
assert.ok(
  crossX64.rc < 0 && crossX64.data === "E_UNSUPPORTED_TARGET" && crossX64.errCode === -13,
  `zedc-cross.wasm must fail closed on foreign x86_64-linux compile: ${JSON.stringify(crossX64)}`,
);
const crossArm = compileInCrossWasm(crossEx, "main() -> int = 42;", "aarch64-macos");
assert.ok(
  crossArm.rc < 0 && crossArm.data === "E_UNSUPPORTED_TARGET" && crossArm.errCode === -13,
  `zedc-cross.wasm must fail closed on foreign aarch64-macos compile: ${JSON.stringify(crossArm)}`,
);

const beX64 = instantiateZeroImport(path.join(bundleDir, "lib/zed/backends/libzed_be_x64.wasm"));
assert.equal(beX64.zabi_backend_id(), 1n);
assert.equal(beX64.zabi_container_magic(1n), 0x464c457fn); // ELF magic

const beWasm = instantiateZeroImport(path.join(bundleDir, "lib/zed/backends/libzed_be_wasm.wasm"));
assert.equal(beWasm.zabi_backend_id(), 4n);
{
  const src = enc.encode("PortCaps = [];\nmain() -> int = 7 * 9;\n");
  const sp = beWasm.zed_alloc(src.length) >>> 0;
  const op = beWasm.zed_alloc(65536) >>> 0;
  new Uint8Array(beWasm.memory.buffer, sp, src.length).set(src);
  const blen = Number(beWasm.zabi_compile_wasm(BigInt(sp), BigInt(src.length), 1n, BigInt(op), 65536n));
  assert.ok(blen >= 8);
  const outBytes = Buffer.from(new Uint8Array(beWasm.memory.buffer, op, blen));
  const pPath = path.join(gen2Dir, "plugin_be_wasm_63.wasm");
  fs.writeFileSync(pPath, outBytes);
  execFileSync("wasm-validate", [pPath]);
  assert.equal(runWasmtimeExit(pPath), 63);
}

console.log("PASS [Gate 3-4/6]: live Gen-2 WASM32 compilation + host-only confinement + cross .wasm backend dispatch verified in Node & wasmtime");
NODE

echo "=== [Gate 5/6] Live build & E2E verification of playground_main.zed and zed_playground.wasm ==="
BUILD_PG_ARGS=(--zedc "$ZEDC" --out "$PG_OUT" --emit-pure-abi-wasm "$PG_PURE_OUT")
[ -n "$PG_OBJ" ] && BUILD_PG_ARGS+=(--playground-obj "$PG_OBJ")
[ -n "$PURE_RT_ARCHIVE" ] && BUILD_PG_ARGS+=(--pure-rt-archive "$PURE_RT_ARCHIVE")
[ -n "$PURE_START_OBJ" ] && BUILD_PG_ARGS+=(--pure-start-obj "$PURE_START_OBJ")
bash "$REPO_ROOT/docs/site/wasm/build_playground_wasm.sh" "${BUILD_PG_ARGS[@]}" || fail 50 "build_playground_wasm.sh failed"

wasm-validate "$PG_PURE_OUT" || fail 51 "wasm-validate failed on pure-Zed playground ABI wasm"
wasm-validate "$REPO_ROOT/docs/site/wasm/zed_playground.wasm" || fail 52 "wasm-validate failed on docs/site/wasm/zed_playground.wasm"

pg_mode="$(stat -c '%a' "$REPO_ROOT/docs/site/wasm/zed_playground.wasm")"
[ "$pg_mode" = "644" ] || fail 53 "docs/site/wasm/zed_playground.wasm mode is $pg_mode, expected 644"

node --test "$REPO_ROOT/docs/site/runtime/test_playground_wasm_e2e.mjs" || fail 54 "node --test test_playground_wasm_e2e.mjs failed"
echo "PASS [Gate 5/6]: playground_main.zed pure-Zed ABI wasm + zed_playground.wasm E2E passed"

echo "=== [Gate 6/6] Live workbench & site wasm directory hygiene check ==="
node "$REPO_ROOT/docs/site/test_workbench.mjs" || fail 60 "docs/site/test_workbench.mjs failed"
stray_wasms="$(find "$REPO_ROOT/docs/site/wasm" -maxdepth 1 -name '*.wasm' ! -name 'zed_playground.wasm' ! -name 'zedc-wasm32-wasi.wasm')"
[ -z "$stray_wasms" ] || fail 61 "unexpected .wasm file(s) in docs/site/wasm: $stray_wasms"
echo "PASS [Gate 6/6]: workbench E2E & docs/site/wasm directory hygiene clean"

echo "WASM_SELFHOST_COMPILER_E2E_ALL_PASS"
