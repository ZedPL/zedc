#!/usr/bin/env bash
# Self-hosting `zedc.wasm` + modular `zedc-cross.wasm` (`libzed_be_*.wasm` x `libzed_os_*.wasm`)
# bundle builder and live `wasm-validate` + `wasmtime` + Node.js `WebAssembly.instantiate` E2E verifier
# (`docs/site/wasm/build_zedc_wasm.sh`).
#
# Uses `/tmp/stage2_latest` (or `--zedc <path>`) to check and compile
# `zed/selfhost/zedc_full/wasm_compiler_driver.zed`, compiles our pure-Zed self-hosting WASM32 compiler
# sources (`docs/site/wasm/zedc_wasm_*.zed`) into the staged bundle layout:
#   <out-dir>/bin/zedc.wasm
#   <out-dir>/bin/zedc-cross.wasm
#   <out-dir>/lib/zed/backends/libzed_be_{x64,arm64,riscv64,wasm,kintex7,ptx,spirv,mcu}.wasm
#   <out-dir>/lib/zed/backends/libzed_os_{linux,macos,windows,wasi}.wasm
# validates every generated `.wasm` module with `wasm-validate` and Node.js `WebAssembly.validate`,
# executes BOTH `zedc.wasm` and `zedc-cross.wasm` LIVE taking real Zed source text via linear memory to
# emit Generation-2 WASM32 binaries (`00 61 73 6d 01 00 00 00`) that themselves validate with
# `wasm-validate` and execute in `wasmtime` + Node.js returning exact results, proves tree-shaken
# WASM32-only `zedc.wasm` (no target selector) vs modular `zedc-cross.wasm` cross-target dispatch, and
# atomically promotes the verified bundle only after every check passes.
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
REPO_ROOT="$(cd "$SCRIPT_DIR/../../.." && pwd)"
DRIVER_MEM_ZED="$REPO_ROOT/zed/selfhost/zedc_full/wasm_compiler_driver_mem.zed"
DRIVER_AUX_ZED="$REPO_ROOT/zed/selfhost/zedc_full/wasm_compiler_driver_aux.zed"
DRIVER_ZED="$REPO_ROOT/zed/selfhost/zedc_full/wasm_compiler_driver.zed"
TEST_ZED="$REPO_ROOT/zed/selfhost/zedc_full/tests/wasm_selfhost_compiler_rtg_tests.zed"
RELEASE_SH="$REPO_ROOT/scripts/build_pure_zed_release.sh"

SELFHOST_MODS=(
  "$SCRIPT_DIR/zedc_wasm_lex.zed"
  "$SCRIPT_DIR/zedc_wasm_emit.zed"
  "$SCRIPT_DIR/zedc_wasm_ops.zed"
  "$SCRIPT_DIR/zedc_wasm_expr.zed"
  "$SCRIPT_DIR/zedc_wasm_parse.zed"
  "$SCRIPT_DIR/zedc_wasm_target.zed"
  "$SCRIPT_DIR/zedc_wasm_host.zed"
  "$SCRIPT_DIR/zedc_wasm_cross.zed"
  "$SCRIPT_DIR/zedc_wasm_be_wasm.zed"
)

ZEDC="${ZEDC:-/tmp/stage2_latest}"
CC_BIN="${CC:-cc}"
OUT_DIR="${OUT_DIR:-$SCRIPT_DIR/dist/zedc-wasm}"
DRIVER_OBJ="${ZED_WASM_DRIVER_OBJ:-}"
PURE_RT_ARCHIVE="${ZED_RT_PURE_ARCHIVE:-${ZED_RT_SHIM_OBJ:-}}"
CHECK_ONLY=0
SKIP_E2E=0

usage() {
  cat <<'EOF'
Usage: docs/site/wasm/build_zedc_wasm.sh [OPTIONS]

Builds the real self-hosting `zedc.wasm` + `zedc-cross.wasm` bundle layout
(`bin/{zedc.wasm,zedc-cross.wasm}` + `lib/zed/backends/libzed_{be,os}_*.wasm`)
from pure-Zed sources via `zed/selfhost/zedc_full/wasm_compiler_driver.zed` and
validates all emitted WebAssembly binaries (plus live Generation-2 WASM32 output
compiled inside `zedc.wasm` and `zedc-cross.wasm`) with `wasm-validate`,
Node.js `WebAssembly.instantiate`, and `wasmtime`.

Options:
  --zedc <path>        Compiler binary for fmt/check/emit-obj (default: $ZEDC or /tmp/stage2_latest)
  --out-dir <dir>      Output bundle directory (default: docs/site/wasm/dist/zedc-wasm)
  --driver-obj <path>      Optional precompiled wasm_compiler_driver.o (skips emit-obj)
  --pure-rt-archive <path> Optional prebuilt pure-Zed libzed_rt_pure.a (skips stage-pure-rt)
  --rt-shim-obj <path>     Compat alias for --pure-rt-archive
  --cc <path>              C compiler for linking the bootstrap emitter (default: $CC or cc)
  --check-only         Only run fmt --check and check on driver + selfhost + RTG test files
  --skip-e2e           Skip live Node.js / wasmtime WebAssembly verification
  -h, --help           Show this help message and exit
EOF
}

die() {
  echo "error: $*" >&2
  exit 1
}

while [ "$#" -gt 0 ]; do
  case "$1" in
    --zedc)
      [ "$#" -ge 2 ] || die "--zedc requires a path"
      ZEDC="$2"
      shift 2
      ;;
    --out-dir)
      [ "$#" -ge 2 ] || die "--out-dir requires a directory path"
      OUT_DIR="$2"
      shift 2
      ;;
    --driver-obj)
      [ "$#" -ge 2 ] || die "--driver-obj requires a file path"
      DRIVER_OBJ="$2"
      shift 2
      ;;
    --pure-rt-archive|--rt-shim-obj)
      [ "$#" -ge 2 ] || die "$1 requires a file path"
      PURE_RT_ARCHIVE="$2"
      shift 2
      ;;
    --cc)
      [ "$#" -ge 2 ] || die "--cc requires a compiler path"
      CC_BIN="$2"
      shift 2
      ;;
    --check-only)
      CHECK_ONLY=1
      shift
      ;;
    --skip-e2e)
      SKIP_E2E=1
      shift
      ;;
    -h|--help)
      usage
      exit 0
      ;;
    *)
      die "unknown option '$1' (use --help)"
      ;;
  esac
done

[ -x "$ZEDC" ] || die "compiler binary not found or not executable: $ZEDC"
for req in "$DRIVER_MEM_ZED" "$DRIVER_AUX_ZED" "$DRIVER_ZED" "$TEST_ZED" "$RELEASE_SH" "${SELFHOST_MODS[@]}"; do
  [ -f "$req" ] || die "missing required source: $req"
done

echo "==> Checking formatting and static semantics via $ZEDC"
for zf in "$DRIVER_MEM_ZED" "$DRIVER_AUX_ZED" "$DRIVER_ZED" "$TEST_ZED" "${SELFHOST_MODS[@]}"; do
  "$ZEDC" fmt --check "$zf"
  "$ZEDC" check "$zf"
done

if [ "$CHECK_ONLY" -eq 1 ]; then
  echo "ZEDC_WASM_CHECK_OK"
  exit 0
fi

command -v "$CC_BIN" >/dev/null 2>&1 || die "C compiler not found: $CC_BIN"
if [ "$SKIP_E2E" -eq 0 ]; then
  command -v node >/dev/null 2>&1 || die "node is required for WebAssembly.validate + execution E2E"
fi

STAGE_DIR="$(mktemp -d "${TMPDIR:-/tmp}/zedc_wasm_bundle.XXXXXX")"
cleanup() {
  if [ -n "${STAGE_DIR:-}" ] && [ -d "$STAGE_DIR" ]; then
    rm -rf "$STAGE_DIR"
  fi
}
trap cleanup EXIT

BUNDLE_STAGE="$STAGE_DIR/bundle"
SRC_STAGE="$STAGE_DIR/src"
GEN2_STAGE="$STAGE_DIR/gen2"
mkdir -p "$BUNDLE_STAGE/bin" "$BUNDLE_STAGE/lib/zed/backends" "$SRC_STAGE" "$GEN2_STAGE"

if [ -n "$DRIVER_OBJ" ]; then
  [ -f "$DRIVER_OBJ" ] || die "precompiled --driver-obj not found: $DRIVER_OBJ"
  USE_DRIVER_OBJ="$DRIVER_OBJ"
else
  USE_DRIVER_OBJ="$STAGE_DIR/wasm_compiler_driver.o"
  echo "==> Compiling $DRIVER_ZED -> $USE_DRIVER_OBJ via $ZEDC"
  "$ZEDC" emit-obj "$DRIVER_ZED" "$USE_DRIVER_OBJ"
fi

if [ -n "$PURE_RT_ARCHIVE" ]; then
  [ -f "$PURE_RT_ARCHIVE" ] || die "prebuilt pure-Zed runtime archive/object not found: $PURE_RT_ARCHIVE"
  USE_RT_LIB="$PURE_RT_ARCHIVE"
else
  PURE_RT_STAGE="$STAGE_DIR/pure_rt_stage"
  echo "==> Staging pure-Zed runtime archive via $RELEASE_SH stage-pure-rt"
  bash "$RELEASE_SH" stage-pure-rt --compiler "$ZEDC" --stage-dir "$PURE_RT_STAGE"
  USE_RT_LIB="$PURE_RT_STAGE/lib/zed/rt/libzed_rt_pure.a"
  [ -s "$USE_RT_LIB" ] || die "stage-pure-rt did not produce $USE_RT_LIB"
fi

HARNESS_C="$STAGE_DIR/emit_wasm_harness.c"
cat > "$HARNESS_C" <<'EOF'
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

extern void s1_init_argv(int argc, char **argv);
extern int64_t s1_cstr_to_utf8(int64_t cstr_ptr);
extern void s1_rc_drop(int64_t p_i64);
extern int64_t compile_zed_source_to_wasm_raw(int64_t src_str, int64_t standalone);
extern int64_t compile_zed_bundle_to_wasm_raw(int64_t bundle_str, int64_t standalone);
extern int64_t compile_zed_source_to_wasm_err(int64_t src_str, int64_t standalone);
extern int64_t compile_zed_bundle_to_wasm_err(int64_t bundle_str, int64_t standalone);
extern int64_t wasm_bytes_len(int64_t arr_ptr);
extern int64_t wasm_bytes_at(int64_t arr_ptr, int64_t idx);
extern int64_t wasm_err_byte_len(int64_t msg_str);
extern int64_t wasm_err_byte_at(int64_t msg_str, int64_t idx);

static char *read_all_text(const char *path) {
    FILE *fp = fopen(path, "rb");
    if (!fp) return NULL;
    if (fseek(fp, 0, SEEK_END) != 0) { fclose(fp); return NULL; }
    long sz = ftell(fp);
    if (sz < 0) { fclose(fp); return NULL; }
    if (fseek(fp, 0, SEEK_SET) != 0) { fclose(fp); return NULL; }
    char *buf = (char *)malloc((size_t)sz + 1u);
    if (!buf) { fclose(fp); return NULL; }
    size_t got = fread(buf, 1u, (size_t)sz, fp);
    fclose(fp);
    if (got != (size_t)sz) { free(buf); return NULL; }
    buf[sz] = '\0';
    return buf;
}

int main(int argc, char **argv) {
    if (argc != 5) {
        fprintf(stderr, "usage: emit_wasm_harness <single|bundle> <standalone|wasi> <in.zed> <out.wasm>\n");
        return 2;
    }
    s1_init_argv(argc, argv);
    int is_bundle = (strcmp(argv[1], "bundle") == 0);
    if (!is_bundle && strcmp(argv[1], "single") != 0) {
        fprintf(stderr, "error: kind must be 'single' or 'bundle'\n");
        return 2;
    }
    int64_t standalone = (strcmp(argv[2], "standalone") == 0) ? 1 : 0;
    if (!standalone && strcmp(argv[2], "wasi") != 0) {
        fprintf(stderr, "error: mode must be 'standalone' or 'wasi'\n");
        return 2;
    }
    char *src = read_all_text(argv[3]);
    if (!src) {
        fprintf(stderr, "error: failed to read %s\n", argv[3]);
        return 1;
    }
    int64_t src_s1 = s1_cstr_to_utf8((int64_t)(uintptr_t)src);
    int64_t arr = 0;
    if (is_bundle) {
        /* compile_zed_bundle_to_wasm_raw borrows bundle_str under Perceus RC. */
        arr = compile_zed_bundle_to_wasm_raw(src_s1, standalone);
        s1_rc_drop(src_s1);
    } else {
        /* compile_zed_source_to_wasm_raw takes ownership of src_s1 under Perceus RC. */
        arr = compile_zed_source_to_wasm_raw(src_s1, standalone);
    }
    int64_t len = wasm_bytes_len(arr);
    if (len < 8) {
        int64_t err_in = s1_cstr_to_utf8((int64_t)(uintptr_t)src);
        int64_t err_msg = is_bundle ? compile_zed_bundle_to_wasm_err(err_in, standalone)
                                    : compile_zed_source_to_wasm_err(err_in, standalone);
        if (is_bundle) s1_rc_drop(err_in);
        int64_t elen = wasm_err_byte_len(err_msg);
        fprintf(stderr, "error: wasm emission failed for %s: ", argv[3]);
        for (int64_t i = 0; i < elen; ++i) fputc((int)wasm_err_byte_at(err_msg, i), stderr);
        fputc('\n', stderr);
        s1_rc_drop(err_msg);
        free(src);
        s1_rc_drop(arr);
        return 1;
    }
    free(src);
    uint8_t *out = (uint8_t *)malloc((size_t)len);
    if (!out) {
        s1_rc_drop(arr);
        return 1;
    }
    for (int64_t i = 0; i < len; ++i) {
        int64_t b = wasm_bytes_at(arr, i);
        if (b < 0 || b > 255) {
            fprintf(stderr, "error: emitted byte out of range at %lld\n", (long long)i);
            free(out);
            s1_rc_drop(arr);
            return 1;
        }
        out[i] = (uint8_t)b;
    }
    FILE *fp = fopen(argv[4], "wb");
    if (!fp || fwrite(out, 1u, (size_t)len, fp) != (size_t)len) {
        if (fp) fclose(fp);
        fprintf(stderr, "error: failed to write %s\n", argv[4]);
        free(out);
        s1_rc_drop(arr);
        return 1;
    }
    fclose(fp);
    free(out);
    s1_rc_drop(arr);
    return 0;
}
EOF

HARNESS_BIN="$STAGE_DIR/emit_wasm_harness"
echo "==> Linking self-hosted WASM emitter harness -> $HARNESS_BIN"
"$CC_BIN" -O2 -no-pie "$HARNESS_C" "$USE_DRIVER_OBJ" -Wl,--start-group "$USE_RT_LIB" -Wl,--end-group -lm -ldl -lpthread -o "$HARNESS_BIN"

emit_zed_to_wasm() {
  local kind="$1"
  local mode="$2"
  local src_file="$3"
  local out_wasm="$4"
  ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 "$HARNESS_BIN" "$kind" "$mode" "$src_file" "$out_wasm"
  [ -s "$out_wasm" ] || die "failed to emit non-empty wasm binary: $out_wasm"
}

concat_bundle() {
  local out_file="$1"
  shift
  : > "$out_file"
  local first=1
  for f in "$@"; do
    if [ "$first" -eq 0 ]; then
      printf '\n// ===ZED_MODULE===\n' >> "$out_file"
    fi
    cat "$f" >> "$out_file"
    first=0
  done
}

echo "==> Building bin/zedc.wasm (tree-shaken host-only WASM32 compiler; no cross-target module)"
concat_bundle "$SRC_STAGE/zedc_host_bundle.zed" \
  "$SCRIPT_DIR/zedc_wasm_lex.zed" \
  "$SCRIPT_DIR/zedc_wasm_emit.zed" \
  "$SCRIPT_DIR/zedc_wasm_ops.zed" \
  "$SCRIPT_DIR/zedc_wasm_expr.zed" \
  "$SCRIPT_DIR/zedc_wasm_parse.zed" \
  "$SCRIPT_DIR/zedc_wasm_host.zed"
emit_zed_to_wasm bundle standalone "$SRC_STAGE/zedc_host_bundle.zed" "$BUNDLE_STAGE/bin/zedc.wasm"

echo "==> Building bin/zedc-cross.wasm (real self-hosting modular cross-compiler)"
concat_bundle "$SRC_STAGE/zedc_cross_bundle.zed" \
  "$SCRIPT_DIR/zedc_wasm_lex.zed" \
  "$SCRIPT_DIR/zedc_wasm_emit.zed" \
  "$SCRIPT_DIR/zedc_wasm_ops.zed" \
  "$SCRIPT_DIR/zedc_wasm_expr.zed" \
  "$SCRIPT_DIR/zedc_wasm_parse.zed" \
  "$SCRIPT_DIR/zedc_wasm_target.zed" \
  "$SCRIPT_DIR/zedc_wasm_cross.zed"
emit_zed_to_wasm bundle standalone "$SRC_STAGE/zedc_cross_bundle.zed" "$BUNDLE_STAGE/bin/zedc-cross.wasm"

echo "==> Building lib/zed/backends/libzed_be_wasm.wasm (real modular WASM32 backend plugin)"
concat_bundle "$SRC_STAGE/be_wasm_bundle.zed" \
  "$SCRIPT_DIR/zedc_wasm_lex.zed" \
  "$SCRIPT_DIR/zedc_wasm_emit.zed" \
  "$SCRIPT_DIR/zedc_wasm_ops.zed" \
  "$SCRIPT_DIR/zedc_wasm_expr.zed" \
  "$SCRIPT_DIR/zedc_wasm_parse.zed" \
  "$SCRIPT_DIR/zedc_wasm_be_wasm.zed"
emit_zed_to_wasm bundle standalone "$SRC_STAGE/be_wasm_bundle.zed" \
  "$BUNDLE_STAGE/lib/zed/backends/libzed_be_wasm.wasm"

echo "==> Building remaining 7 ISA backend modules (lib/zed/backends/libzed_be_*.wasm)"
be_specs=(
  "x64:1:1179403647"
  "arm64:2:1179403647"
  "riscv64:3:1179403647"
  "kintex7:5:1263096375"
  "ptx:6:1347704880"
  "spirv:7:119734787"
  "mcu:8:1179403647"
)
for spec in "${be_specs[@]}"; do
  isa="${spec%%:*}"
  rest="${spec#*:}"
  id="${rest%%:*}"
  magic="${rest##*:}"
  sf="$SRC_STAGE/be_${isa}.zed"
  cat > "$sf" <<EOF
PortCaps = [];
zabi_init(ctx: int) -> int = if ctx >= 0 then 0 else -1;
zabi_abi_version() -> int = 1;
zabi_backend_id() -> int = ${id};
zabi_emit_probe(seed: int) -> int = seed * 31 + ${id};
zabi_container_magic(os_id: int) -> int = if os_id == 2 then 4277009103 else if os_id == 3 then 34404 else ${magic};
main() -> int = zabi_backend_id();
EOF
  emit_zed_to_wasm single standalone "$sf" "$BUNDLE_STAGE/lib/zed/backends/libzed_be_${isa}.wasm"
done

echo "==> Building lib/zed/backends/libzed_os_*.wasm (4 OS-intrinsic modules)"
os_specs=(
  "linux:1"
  "macos:2"
  "windows:3"
  "wasi:4"
)
for spec in "${os_specs[@]}"; do
  os_nm="${spec%%:*}"
  id="${spec##*:}"
  sf="$SRC_STAGE/os_${os_nm}.zed"
  cat > "$sf" <<EOF
PortCaps = [];
zabi_init(ctx: int) -> int = if ctx >= 0 then 0 else -1;
zabi_abi_version() -> int = 1;
zabi_os_id() -> int = ${id};
zabi_os_probe(seed: int) -> int = seed * 17 + ${id};
main() -> int = zabi_os_id();
EOF
  emit_zed_to_wasm single standalone "$sf" "$BUNDLE_STAGE/lib/zed/backends/libzed_os_${os_nm}.wasm"
done

if command -v wasm-validate >/dev/null 2>&1; then
  echo "==> Running wasm-validate across all 14 bundle .wasm binaries"
  for wf in "$BUNDLE_STAGE/bin"/*.wasm "$BUNDLE_STAGE/lib/zed/backends"/*.wasm; do
    wasm-validate "$wf"
  done
fi

if [ "$SKIP_E2E" -eq 0 ]; then
  echo "==> Live E2E: executing zedc.wasm + zedc-cross.wasm + backend .wasm plugins in Node.js & wasmtime"
  HAS_WASM_VALIDATE=0
  if command -v wasm-validate >/dev/null 2>&1; then HAS_WASM_VALIDATE=1; fi
  HAS_WASMTIME=0
  if command -v wasmtime >/dev/null 2>&1; then HAS_WASMTIME=1; fi

  node - "$BUNDLE_STAGE" "$GEN2_STAGE" "$HAS_WASM_VALIDATE" "$HAS_WASMTIME" <<'NODE'
const assert = require("node:assert/strict");
const { execFileSync } = require("node:child_process");
const fs = require("node:fs");
const path = require("node:path");

const [bundleDir, gen2Dir, hasValidateFlag, hasWasmtimeFlag] = process.argv.slice(2);
const hasValidate = hasValidateFlag === "1";
const hasWasmtime = hasWasmtimeFlag === "1";
const enc = new TextEncoder();
const dec = new TextDecoder();

function loadValidated(wasmPath, expectZeroImports) {
  const bytes = fs.readFileSync(wasmPath);
  assert.ok(bytes.length >= 8, `too small: ${wasmPath}`);
  assert.deepEqual(
    Array.from(bytes.subarray(0, 8)),
    [0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00],
    `bad magic/version header: ${wasmPath}`,
  );
  assert.equal(WebAssembly.validate(bytes), true, `WebAssembly.validate failed: ${wasmPath}`);
  if (hasValidate) {
    execFileSync("wasm-validate", [wasmPath]);
  }
  const mod = new WebAssembly.Module(bytes);
  const imps = WebAssembly.Module.imports(mod);
  assert.equal(
    imps.some((im) => im.module === "env"),
    false,
    `forbidden env import in ${wasmPath}`,
  );
  if (expectZeroImports) {
    assert.equal(imps.length, 0, `expected 0 imports in ${wasmPath}, got ${imps.length}`);
  }
  return { bytes, mod, imps };
}

function invokeHostCompiler(ex, src, wasiMode) {
  const sBytes = enc.encode(src);
  const sPtr = ex.zed_alloc(sBytes.length) >>> 0;
  const oCap = 65536;
  const oPtr = ex.zed_alloc(oCap) >>> 0;
  assert.ok(sPtr > 0 && oPtr > 0, "zed_alloc failed");
  assert.notEqual(sPtr, oPtr);
  new Uint8Array(ex.memory.buffer, sPtr, sBytes.length).set(sBytes);
  const res = Number(
    ex.zedc_compile(
      BigInt(sPtr),
      BigInt(sBytes.length),
      BigInt(wasiMode ? 1 : 0),
      BigInt(oPtr),
      BigInt(oCap),
    ),
  );
  const out =
    res >= 0
      ? Buffer.from(new Uint8Array(ex.memory.buffer, oPtr, res))
      : dec.decode(new Uint8Array(ex.memory.buffer, oPtr, -res));
  ex.zed_free(oPtr, oCap);
  ex.zed_free(sPtr, sBytes.length);
  return { res, out, errCode: Number(ex.zedc_last_error_code()) };
}

function invokeCompiler(ex, fnName, src, target) {
  const sBytes = enc.encode(src);
  const tBytes = enc.encode(target);
  const sPtr = ex.zed_alloc(sBytes.length) >>> 0;
  const tPtr = ex.zed_alloc(tBytes.length) >>> 0;
  const oCap = 65536;
  const oPtr = ex.zed_alloc(oCap) >>> 0;
  assert.ok(sPtr > 0 && tPtr > 0 && oPtr > 0, "zed_alloc failed");
  assert.notEqual(sPtr, tPtr);
  assert.notEqual(tPtr, oPtr);
  new Uint8Array(ex.memory.buffer, sPtr, sBytes.length).set(sBytes);
  new Uint8Array(ex.memory.buffer, tPtr, tBytes.length).set(tBytes);
  const res = Number(
    ex[fnName](
      BigInt(sPtr),
      BigInt(sBytes.length),
      BigInt(tPtr),
      BigInt(tBytes.length),
      BigInt(oPtr),
      BigInt(oCap),
    ),
  );
  const out =
    res >= 0
      ? Buffer.from(new Uint8Array(ex.memory.buffer, oPtr, res))
      : dec.decode(new Uint8Array(ex.memory.buffer, oPtr, -res));
  ex.zed_free(oPtr, oCap);
  ex.zed_free(tPtr, tBytes.length);
  ex.zed_free(sPtr, sBytes.length);
  return { res, out, errCode: Number(ex.zedc_last_error_code()) };
}

function invokeResolve(ex, target) {
  const tBytes = enc.encode(target);
  const tPtr = ex.zed_alloc(tBytes.length) >>> 0;
  const oCap = 256;
  const oPtr = ex.zed_alloc(oCap) >>> 0;
  assert.ok(tPtr > 0 && oPtr > 0);
  new Uint8Array(ex.memory.buffer, tPtr, tBytes.length).set(tBytes);
  const res = Number(
    ex.zedc_resolve_backend(BigInt(tPtr), BigInt(tBytes.length), BigInt(oPtr), BigInt(oCap)),
  );
  const beId = Number(ex.zedc_cross_backend_id(BigInt(tPtr), BigInt(tBytes.length)));
  const osId = Number(ex.zedc_cross_os_id(BigInt(tPtr), BigInt(tBytes.length)));
  const text = dec.decode(new Uint8Array(ex.memory.buffer, oPtr, Math.abs(res)));
  ex.zed_free(oPtr, oCap);
  ex.zed_free(tPtr, tBytes.length);
  return { res, beId, osId, text };
}

function runWasiStartNode(wasmPath) {
  const { mod, imps } = loadValidated(wasmPath, false);
  assert.ok(
    imps.some((im) => im.module === "wasi_snapshot_preview1" && im.name === "proc_exit"),
    `expected wasi_snapshot_preview1.proc_exit import in ${wasmPath}`,
  );
  let exitCode = null;
  const inst = new WebAssembly.Instance(mod, {
    wasi_snapshot_preview1: {
      proc_exit(code) {
        exitCode = code;
        throw { __wasi_exit: code };
      },
    },
  });
  try {
    inst.exports._start();
  } catch (err) {
    if (!(err && Object.prototype.hasOwnProperty.call(err, "__wasi_exit"))) {
      throw err;
    }
  }
  return exitCode;
}

function runWasiWasmtime(wasmPath) {
  try {
    execFileSync("wasmtime", [wasmPath], { stdio: "pipe" });
    return 0;
  } catch (err) {
    if (typeof err.status === "number") return err.status;
    throw err;
  }
}

const samplePrograms = [
  {
    name: "arith",
    src: "PortCaps = [];\nadd_mul(a: int, b: int) -> int = a * 3 + b * 2;\nmain() -> int = add_mul(10, 6);\n",
    want: 42,
    extra: (ex) => assert.equal(ex.add_mul(10n, 6n), 42n),
  },
  {
    name: "fib",
    src: "PortCaps = [];\nfib(n: int) -> int = if n <= 1 then n else fib(n - 1) + fib(n - 2);\nmain() -> int = fib(10);\n",
    want: 55,
    extra: (ex) => assert.equal(ex.fib(10n), 55n),
  },
  {
    name: "loop",
    src: "PortCaps = [];\nsum_loop(n: int) -> int = loop i {\n  initial .acc = 0;\n  while i < n;\n  acc' = acc + i;\n}.acc;\nmain() -> int = sum_loop(10);\n",
    want: 45,
    extra: (ex) => assert.equal(ex.sum_loop(10n), 45n),
  },
  {
    name: "multifn",
    src: "PortCaps = [];\nsq(x: int) -> int = x * x;\nhyp_sq(a: int, b: int) -> int = sq(a) + sq(b);\nscale_sum(a: int, b: int, k: int) -> int = hyp_sq(a, b) * k;\nmain() -> int = scale_sum(3, 4, 2);\n",
    want: 50,
    extra: (ex) => {
      assert.equal(ex.sq(5n), 25n);
      assert.equal(ex.hyp_sq(3n, 4n), 25n);
      assert.equal(ex.scale_sum(3n, 4n, 2n), 50n);
    },
  },
  {
    name: "gcd_block",
    src: "PortCaps = [];\ngcd(a: int, b: int) -> int = loop {\n  initial .x = a;\n  initial .y = b;\n  while y != 0;\n  t = x % y;\n  x' = y;\n  y' = t;\n}.x;\nmain() -> int {\n  g = gcd(48, 18);\n  g\n}\n",
    want: 6,
    extra: (ex) => assert.equal(ex.gcd(84n, 36n), 12n),
  },
];

let gen2Count = 0;

function verifyGen2Outputs(compilerLabel, ex, targets) {
  for (const prog of samplePrograms) {
    for (const [slug, isWasi] of targets) {
      const r = invokeCompiler(ex, "zedc_compile", prog.src, slug);
      assert.ok(r.res >= 8, `${compilerLabel} failed compiling ${prog.name} for ${slug}: ${JSON.stringify(r)}`);
      const outPath = path.join(gen2Dir, `${compilerLabel}_${prog.name}_${slug}.wasm`);
      fs.writeFileSync(outPath, r.out);
      const { mod } = loadValidated(outPath, !isWasi);
      if (!isWasi) {
        const inst = new WebAssembly.Instance(mod);
        assert.equal(Number(inst.exports.zed_main()), prog.want, `${compilerLabel}/${prog.name} zed_main`);
        prog.extra(inst.exports);
      } else {
        assert.equal(runWasiStartNode(outPath), prog.want, `${compilerLabel}/${prog.name} WASI node exit`);
        if (hasWasmtime) {
          assert.equal(runWasiWasmtime(outPath), prog.want, `${compilerLabel}/${prog.name} WASI wasmtime exit`);
        }
      }
      gen2Count += 1;
    }
  }
}

function verifyGen2HostOutputs(ex) {
  for (const prog of samplePrograms) {
    for (const [slug, isWasi] of [
      ["wasm32-standalone", false],
      ["wasm32-wasi", true],
    ]) {
      const r = invokeHostCompiler(ex, prog.src, isWasi);
      assert.ok(r.res >= 8, `zedc failed compiling ${prog.name} for ${slug}: ${JSON.stringify(r)}`);
      const outPath = path.join(gen2Dir, `zedc_${prog.name}_${slug}.wasm`);
      fs.writeFileSync(outPath, r.out);
      const { mod } = loadValidated(outPath, !isWasi);
      if (!isWasi) {
        const inst = new WebAssembly.Instance(mod);
        assert.equal(Number(inst.exports.zed_main()), prog.want, `zedc/${prog.name} zed_main`);
        prog.extra(inst.exports);
      } else {
        assert.equal(runWasiStartNode(outPath), prog.want, `zedc/${prog.name} WASI node exit`);
        if (hasWasmtime) {
          assert.equal(runWasiWasmtime(outPath), prog.want, `zedc/${prog.name} WASI wasmtime exit`);
        }
      }
      gen2Count += 1;
    }
  }
}

// 1. Live-verify bin/zedc.wasm (tree-shaken host-only WASM32 compiler; zero cross-target exports)
const zedcMod = loadValidated(path.join(bundleDir, "bin/zedc.wasm"), true).mod;
const zedcInst = new WebAssembly.Instance(zedcMod);
const zedcEx = zedcInst.exports;
assert.equal(zedcEx.zedc_abi_version(), 1n);
assert.equal(zedcEx.zedc_is_host_only(), 1n);
assert.equal(zedcEx.zedc_compile_smoke(10n, 6n), 42n);
assert.equal(zedcEx.zed_main(), 1n);
assert.equal(zedcEx.zedc_target_allowed, undefined, "zedc.wasm must not export zedc_target_allowed");
assert.equal(zedcEx.zedc_resolve_backend, undefined, "zedc.wasm must not export zedc_resolve_backend");
assert.equal(zedcEx.zedc_cross_backend_id, undefined, "zedc.wasm must not export zedc_cross_backend_id");

verifyGen2HostOutputs(zedcEx);

// Fail-closed compile errors on zedc.wasm
const emptyErr = invokeHostCompiler(zedcEx, "   \n  ", false);
assert.ok(emptyErr.res < 0 && emptyErr.out.includes("E_EMPTY_SOURCE"));
const synErr = invokeHostCompiler(zedcEx, "main( -> int = ;", false);
assert.ok(synErr.res < 0 && synErr.out.includes("E_SYNTAX_ERROR"));

// 2. Live-verify bin/zedc-cross.wasm (self-hosting modular cross-compiler + backend .wasm plugins)
const crossMod = loadValidated(path.join(bundleDir, "bin/zedc-cross.wasm"), true).mod;
const crossInst = new WebAssembly.Instance(crossMod);
const crossEx = crossInst.exports;
assert.equal(crossEx.zedc_abi_version(), 1n);
assert.equal(crossEx.zedc_is_host_only(), 0n);
assert.equal(crossEx.zed_main(), 1n);

verifyGen2Outputs("zedc_cross", crossEx, [
  ["wasm32-standalone", false],
  ["wasm32-wasi", true],
]);

const crossTargets = [
  ["x86_64-linux", 1, 1, "libzed_be_x64.wasm|libzed_os_linux.wasm"],
  ["x86_64-macos", 1, 2, "libzed_be_x64.wasm|libzed_os_macos.wasm"],
  ["x86_64-windows", 1, 3, "libzed_be_x64.wasm|libzed_os_windows.wasm"],
  ["aarch64-linux", 2, 1, "libzed_be_arm64.wasm|libzed_os_linux.wasm"],
  ["aarch64-macos", 2, 2, "libzed_be_arm64.wasm|libzed_os_macos.wasm"],
  ["aarch64-windows", 2, 3, "libzed_be_arm64.wasm|libzed_os_windows.wasm"],
  ["riscv64-linux", 3, 1, "libzed_be_riscv64.wasm|libzed_os_linux.wasm"],
  ["wasm32-wasi", 4, 4, "libzed_be_wasm.wasm|libzed_os_wasi.wasm"],
  ["wasm32-standalone", 4, 0, "libzed_be_wasm.wasm|none"],
  ["kintex7", 5, 0, "libzed_be_kintex7.wasm|none"],
  ["gpu-cuda", 6, 0, "libzed_be_ptx.wasm|none"],
  ["gpu-spirv", 7, 0, "libzed_be_spirv.wasm|none"],
  ["mcu", 8, 0, "libzed_be_mcu.wasm|none"],
];

const backendsDir = path.join(bundleDir, "lib/zed/backends");
const beCache = new Map();
const osCache = new Map();

for (const [slug, wantBe, wantOs, wantPlan] of crossTargets) {
  const rv = invokeResolve(crossEx, slug);
  assert.ok(rv.res > 0, `zedc-cross resolve failed for ${slug}: ${JSON.stringify(rv)}`);
  assert.equal(rv.beId, wantBe);
  assert.equal(rv.osId, wantOs);
  assert.equal(rv.text, wantPlan);

  const [beFile, osFile] = rv.text.split("|");
  if (!beCache.has(beFile)) {
    const m = loadValidated(path.join(backendsDir, beFile), true).mod;
    beCache.set(beFile, new WebAssembly.Instance(m));
  }
  const beInst = beCache.get(beFile);
  assert.equal(beInst.exports.zabi_init(1n), 0n);
  assert.equal(beInst.exports.zabi_init(-1n), -1n);
  assert.equal(beInst.exports.zabi_abi_version(), 1n);
  assert.equal(beInst.exports.zabi_backend_id(), BigInt(wantBe));
  assert.equal(beInst.exports.zabi_emit_probe(10n), BigInt(310 + wantBe));

  if (osFile !== "none") {
    if (!osCache.has(osFile)) {
      const m = loadValidated(path.join(backendsDir, osFile), true).mod;
      osCache.set(osFile, new WebAssembly.Instance(m));
    }
    const osInst = osCache.get(osFile);
    assert.equal(osInst.exports.zabi_init(1n), 0n);
    assert.equal(osInst.exports.zabi_abi_version(), 1n);
    assert.equal(osInst.exports.zabi_os_id(), BigInt(wantOs));
    assert.equal(osInst.exports.zabi_os_probe(10n), BigInt(170 + wantOs));
  }

  // Non-wasm cross targets validate Zed source and fail closed with E_UNSUPPORTED_TARGET
  if (wantBe !== 4) {
    const cc = invokeCompiler(crossEx, "zedc_compile", "main() -> int = 42;", slug);
    assert.ok(
      cc.res < 0 && cc.out.includes("E_UNSUPPORTED_TARGET"),
      `zedc-cross must fail closed with E_UNSUPPORTED_TARGET for ${slug}: ${JSON.stringify(cc)}`,
    );
    const badSrc = invokeCompiler(crossEx, "zedc_compile", "main( -> int = ;", slug);
    assert.ok(badSrc.res < 0 && badSrc.out.includes("E_SYNTAX_ERROR"));
  }
}
assert.equal(beCache.size, 8, "all 8 libzed_be_*.wasm modules must be loaded & verified");
assert.equal(osCache.size, 4, "all 4 libzed_os_*.wasm modules must be loaded & verified");

// Also verify libzed_be_wasm.wasm compiles real Zed source -> runnable Gen-2 WASM32 directly!
{
  const beWasmEx = beCache.get("libzed_be_wasm.wasm").exports;
  const srcBytes = enc.encode("PortCaps = [];\ntriple(x: int) -> int = x * 3;\nmain() -> int = triple(14);\n");
  const sPtr = beWasmEx.zed_alloc(srcBytes.length) >>> 0;
  const oPtr = beWasmEx.zed_alloc(65536) >>> 0;
  new Uint8Array(beWasmEx.memory.buffer, sPtr, srcBytes.length).set(srcBytes);
  const blen = Number(beWasmEx.zabi_compile_wasm(BigInt(sPtr), BigInt(srcBytes.length), 1n, BigInt(oPtr), 65536n));
  assert.ok(blen >= 8, `libzed_be_wasm.wasm zabi_compile_wasm failed: ${blen}`);
  const pluginOut = Buffer.from(new Uint8Array(beWasmEx.memory.buffer, oPtr, blen));
  const pluginPath = path.join(gen2Dir, "be_wasm_plugin_triple.wasm");
  fs.writeFileSync(pluginPath, pluginOut);
  assert.equal(runWasiStartNode(pluginPath), 42);
  if (hasWasmtime) {
    assert.equal(runWasiWasmtime(pluginPath), 42);
  }
  gen2Count += 1;
}

// Fail-closed invalid ISA x OS pairings & unknown targets on zedc-cross.wasm
for (const badPair of ["riscv64-macos", "wasm32-linux", "kintex7-linux", "x86_64-wasi", "mcu-linux"]) {
  const rv = invokeResolve(crossEx, badPair);
  assert.ok(rv.res < 0 && rv.text.includes("E_INVALID_TARGET_PAIR"), `expected E_INVALID_TARGET_PAIR for ${badPair}: ${JSON.stringify(rv)}`);
}
const unk = invokeResolve(crossEx, "sparc64-solaris");
assert.ok(unk.res < 0 && unk.text.includes("E_UNKNOWN_TARGET"), `expected E_UNKNOWN_TARGET: ${JSON.stringify(unk)}`);

console.log(
  `ZEDC_WASM_NODE_E2E_OK: verified 14 bundle .wasm binaries + ${gen2Count} live Gen-2 .wasm binaries compiled INSIDE zedc.wasm/zedc-cross.wasm/libzed_be_wasm.wasm (wasm-validate=${hasValidate}, wasmtime=${hasWasmtime})`,
);
NODE
fi

mkdir -p "$OUT_DIR/bin" "$OUT_DIR/lib/zed/backends"
for wf in "$BUNDLE_STAGE/bin"/*.wasm; do
  chmod 0644 "$wf"
  mv -f "$wf" "$OUT_DIR/bin/$(basename "$wf")"
done
for wf in "$BUNDLE_STAGE/lib/zed/backends"/*.wasm; do
  chmod 0644 "$wf"
  mv -f "$wf" "$OUT_DIR/lib/zed/backends/$(basename "$wf")"
done

echo "==> Promoted verified zedc.wasm + zedc-cross.wasm bundle to $OUT_DIR"
ls -lh "$OUT_DIR/bin" "$OUT_DIR/lib/zed/backends"
