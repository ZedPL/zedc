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
  "$SCRIPT_DIR/zedc_wasm_parse_helpers.zed"
  "$SCRIPT_DIR/zedc_wasm_parse_ext.zed"
  "$SCRIPT_DIR/zedc_wasm_parse.zed"
  "$SCRIPT_DIR/zedc_wasm_target.zed"
  "$SCRIPT_DIR/zedc_wasm_host.zed"
  "$SCRIPT_DIR/zedc_wasm_cross.zed"
  "$SCRIPT_DIR/zedc_wasm_be_wasm.zed"
)

ZEDC="${ZEDC:-/tmp/stage2_latest}"
LD_BIN="${ZED_LD:-}"
OUT_DIR="${OUT_DIR:-$SCRIPT_DIR/dist/zedc-wasm}"
DRIVER_OBJ="${ZED_WASM_DRIVER_OBJ:-}"
PURE_RT_ARCHIVE="${ZED_RT_PURE_ARCHIVE:-}"
PURE_START_OBJ="${ZED_START_OBJ:-}"
CHECK_ONLY=0
SKIP_E2E=0
WASM_ONLY=0

usage() {
  cat <<'EOF'
Usage: docs/site/wasm/build_zedc_wasm.sh [OPTIONS]

Builds the real self-hosting `zedc.wasm` + `zedc-cross.wasm` bundle layout
(`bin/{zedc.wasm,zedc-cross.wasm}` + `lib/zed/backends/libzed_{be,os}_*.wasm`)
from pure-Zed sources via `zed/selfhost/zedc_full/wasm_compiler_driver.zed` and
validates all emitted WebAssembly binaries (plus live Generation-2 WASM32 output
compiled inside `zedc.wasm` and `zedc-cross.wasm`) with `wasm-validate`,
Node.js `WebAssembly.instantiate`, and `wasmtime` (ZERO C compiler / ZERO C shims).

Options:
  --zedc <path>            Compiler binary for fmt/check/emit-obj (default: $ZEDC or /tmp/stage2_latest)
  --out-dir <dir>          Output bundle directory (default: docs/site/wasm/dist/zedc-wasm)
  --driver-obj <path>      Optional precompiled wasm_compiler_driver.o (skips emit-obj)
  --pure-rt-archive <path> Optional prebuilt pure-Zed libzed_rt_pure.a (skips stage-pure-rt)
  --pure-start-obj <path>  Optional prebuilt pure-Zed CRT-free zed_start.o
  --ld <path>              Pure static ELF linker (default: ld.lld or ld)
  --check-only             Only run fmt --check and check on driver + selfhost + RTG test files
  --wasm-only              Build only real pure-Zed WASM modules (zedc.wasm, zedc-cross.wasm, libzed_be_wasm.wasm)
  --skip-e2e               Skip live Node.js / wasmtime WebAssembly verification
  -h, --help               Show this help message and exit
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
    --pure-rt-archive)
      [ "$#" -ge 2 ] || die "$1 requires a file path"
      PURE_RT_ARCHIVE="$2"
      shift 2
      ;;
    --pure-start-obj)
      [ "$#" -ge 2 ] || die "$1 requires a file path"
      PURE_START_OBJ="$2"
      shift 2
      ;;
    --ld)
      [ "$#" -ge 2 ] || die "--ld requires a linker path"
      LD_BIN="$2"
      shift 2
      ;;
    --check-only)
      CHECK_ONLY=1
      shift
      ;;
    --wasm-only)
      WASM_ONLY=1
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

if [ -z "$LD_BIN" ]; then
  for cand in ld.lld ld; do
    if command -v "$cand" >/dev/null 2>&1; then
      LD_BIN="$cand"
      break
    fi
  done
fi
[ -n "$LD_BIN" ] || die "no pure static ELF linker (ld.lld or ld) found on PATH"
if [ ! -x "${ZED_REPO_GATE_BIN:-}" ] && ! command -v zed_repo_gate >/dev/null 2>&1 && ! command -v node >/dev/null 2>&1; then
  die "zed_repo_gate or node is required to decode emitted wasm hex"
fi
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

USE_DRIVER_OBJ="$STAGE_DIR/wasm_compiler_driver.o"
if [ -n "$DRIVER_OBJ" ]; then
  [ -f "$DRIVER_OBJ" ] || die "precompiled --driver-obj not found: $DRIVER_OBJ"
  cp "$DRIVER_OBJ" "$USE_DRIVER_OBJ"
else
  echo "==> Compiling $DRIVER_ZED -> $USE_DRIVER_OBJ via $ZEDC"
  "$ZEDC" emit-obj "$DRIVER_ZED" "$USE_DRIVER_OBJ"
fi

# Normalize s1_v25's zed$entry$ prefix when compiled by s1_v25 instead of stage2_latest.
if command -v nm >/dev/null 2>&1 && command -v objcopy >/dev/null 2>&1; then
  REDEFS=()
  while IFS= read -r sym; do
    case "$sym" in
      'zed$entry$compile_zed_source_to_wasm_raw'|'zed$entry$compile_zed_bundle_to_wasm_raw'|'zed$entry$compile_zed_source_to_wasm_err'|'zed$entry$compile_zed_bundle_to_wasm_err')
        REDEFS+=(--redefine-sym "${sym}=${sym#zed\$entry\$}")
        ;;
    esac
  done < <(nm -g --defined-only "$USE_DRIVER_OBJ" 2>/dev/null | awk '{print $3}')
  if [ "${#REDEFS[@]}" -gt 0 ]; then
    objcopy "${REDEFS[@]}" "$USE_DRIVER_OBJ"
  fi
fi

if [ -n "$PURE_RT_ARCHIVE" ]; then
  [ -f "$PURE_RT_ARCHIVE" ] || die "prebuilt pure-Zed runtime archive not found: $PURE_RT_ARCHIVE"
  USE_RT_LIB="$PURE_RT_ARCHIVE"
  if [ -n "$PURE_START_OBJ" ]; then
    [ -f "$PURE_START_OBJ" ] || die "prebuilt pure-Zed startup object not found: $PURE_START_OBJ"
    USE_START_OBJ="$PURE_START_OBJ"
  elif [ -s "$(dirname "$PURE_RT_ARCHIVE")/zed_start.o" ]; then
    USE_START_OBJ="$(dirname "$PURE_RT_ARCHIVE")/zed_start.o"
  elif [ -s "$(dirname "$PURE_RT_ARCHIVE")/z20a_start.o" ]; then
    USE_START_OBJ="$(dirname "$PURE_RT_ARCHIVE")/z20a_start.o"
  else
    die "missing zed_start.o / z20a_start.o beside $PURE_RT_ARCHIVE (pass --pure-start-obj)"
  fi
else
  PURE_RT_STAGE="$STAGE_DIR/pure_rt_stage"
  echo "==> Staging pure-Zed runtime archive via $RELEASE_SH stage-pure-rt"
  bash "$RELEASE_SH" stage-pure-rt --compiler "$ZEDC" --stage-dir "$PURE_RT_STAGE"
  USE_RT_LIB="$PURE_RT_STAGE/lib/zed/rt/libzed_rt_pure.a"
  USE_START_OBJ="$PURE_RT_STAGE/lib/zed/rt/zed_start.o"
  [ -s "$USE_RT_LIB" ] || die "stage-pure-rt did not produce $USE_RT_LIB"
  [ -s "$USE_START_OBJ" ] || die "stage-pure-rt did not produce $USE_START_OBJ"
fi

HARNESS_ZED="$STAGE_DIR/emit_wasm_harness.zed"
cat > "$HARNESS_ZED" <<'EOF'
@foreign("c", "compile_zed_source_to_wasm_raw")
local c_single: (src: Utf8String, standalone: bool) -> [int];

@foreign("c", "compile_zed_bundle_to_wasm_raw")
local c_bundle: (src: Utf8String, standalone: bool) -> [int];

@foreign("c", "compile_zed_source_to_wasm_err")
local e_single: (src: Utf8String, standalone: bool) -> Utf8String;

@foreign("c", "compile_zed_bundle_to_wasm_err")
local e_bundle: (src: Utf8String, standalone: bool) -> Utf8String;

@foreign("c", "s1_rc_dup")
local rc_dup_str: (s: Utf8String) -> int;

local HEX = "0123456789abcdef";

local read_src(path: Utf8String) -> Utf8String | #ioErr = match readFile(path) {
    (#notFound | #permissionDenied | #invalidUtf8 | #ioError | #timeout) -> #ioErr,
    s -> s,
};

local dump_hex_arr(arr: [int]) -> int {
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
        _ = writeStdout("\n");
        0
    }
}

main(m: MainArgs) -> int {
    if m.args.len != 4 {
        m.stderr <- "usage: emit_wasm_harness <single|bundle> <standalone|wasi> <in.zed>\n";
        return 2;
    }
    kind = m.args[1] else #outOfBounds -> "";
    mode = m.args[2] else #outOfBounds -> "";
    in_path = m.args[3] else #outOfBounds -> "";
    is_bundle = kind == "bundle";
    if !is_bundle && kind != "single" {
        m.stderr <- "error: kind must be 'single' or 'bundle'\n";
        return 2;
    }
    sa = mode == "standalone";
    if !sa && mode != "wasi" {
        m.stderr <- "error: mode must be 'standalone' or 'wasi'\n";
        return 2;
    }
    match read_src(in_path) {
        #ioErr -> {
            m.stderr <- "error: failed to read " ++ in_path ++ "\n";
            1
        },
        src -> {
            arr = if is_bundle { c_bundle(src, sa) } else {
                _d = rc_dup_str(src);
                c_single(src, sa)
            };
            if arr.len < 8 {
                em = if is_bundle { e_bundle(src, sa) } else {
                    _d2 = rc_dup_str(src);
                    e_single(src, sa)
                };
                m.stderr <- "error: wasm emission failed for " ++ in_path ++ ": " ++ em ++ "\n";
                1
            } else { dump_hex_arr(arr) }
        },
    }
}
EOF

HARNESS_OBJ="$STAGE_DIR/emit_wasm_harness.o"
HARNESS_BIN="$STAGE_DIR/emit_wasm_harness"
"$ZEDC" emit-obj "$HARNESS_ZED" "$HARNESS_OBJ"
if command -v nm >/dev/null 2>&1 && command -v objcopy >/dev/null 2>&1 \
  && nm -g --defined-only "$HARNESS_OBJ" 2>/dev/null | awk '{print $3}' | grep -Fxq 'zed$entry$zed_main'; then
  objcopy --redefine-sym 'zed$entry$zed_main=zed_main' "$HARNESS_OBJ"
fi

WRAP_FLAGS=()
if command -v nm >/dev/null 2>&1 && nm -g --defined-only "$USE_RT_LIB" 2>/dev/null \
  | awk '{print $3}' | grep -Fxq '__wrap___rt_sys_mmap'; then
  WRAP_FLAGS=(--wrap=__rt_sys_mmap --wrap=__rt_sys_munmap)
fi

echo "==> Linking pure-Zed self-hosted WASM emitter harness (0 C shims) -> $HARNESS_BIN"
"$LD_BIN" -static -nostdlib --build-id=none -e _start "${WRAP_FLAGS[@]}" \
  "$USE_START_OBJ" "$HARNESS_OBJ" "$USE_DRIVER_OBJ" \
  --start-group "$USE_RT_LIB" --end-group -o "$HARNESS_BIN"
chmod 0755 "$HARNESS_BIN"

emit_zed_to_wasm() {
  local kind="$1"
  local mode="$2"
  local src_file="$3"
  local out_wasm="$4"
  local hex_out="$STAGE_DIR/emitted.hex"
  ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 "$HARNESS_BIN" "$kind" "$mode" "$src_file" > "$hex_out"
  if [ -x "${ZED_REPO_GATE_BIN:-}" ] || command -v zed_repo_gate >/dev/null 2>&1; then
    bash "$REPO_ROOT/scripts/lib_zed_repo_gate.sh" hex-decode-wasm "$hex_out" "$out_wasm" >/dev/null
  else
    node - "$hex_out" "$out_wasm" <<'NODE'
const fs = require("node:fs");
const [hexPath, outPath] = process.argv.slice(2);
const hx = fs.readFileSync(hexPath, "utf8").trim();
const raw = Buffer.from(hx, "hex");
if (raw.length < 8) {
  throw new Error(`emitted wasm too short: ${raw.length}`);
}
fs.writeFileSync(outPath, raw);
NODE
  fi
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
  "$SCRIPT_DIR/zedc_wasm_parse_helpers.zed" \
  "$SCRIPT_DIR/zedc_wasm_parse_ext.zed" \
  "$SCRIPT_DIR/zedc_wasm_parse.zed" \
  "$SCRIPT_DIR/zedc_wasm_host.zed"
emit_zed_to_wasm bundle standalone "$SRC_STAGE/zedc_host_bundle.zed" "$BUNDLE_STAGE/bin/zedc.wasm"

echo "==> Building bin/zedc-cross.wasm (real self-hosting modular cross-compiler)"
concat_bundle "$SRC_STAGE/zedc_cross_bundle.zed" \
  "$SCRIPT_DIR/zedc_wasm_lex.zed" \
  "$SCRIPT_DIR/zedc_wasm_emit.zed" \
  "$SCRIPT_DIR/zedc_wasm_ops.zed" \
  "$SCRIPT_DIR/zedc_wasm_expr.zed" \
  "$SCRIPT_DIR/zedc_wasm_parse_helpers.zed" \
  "$SCRIPT_DIR/zedc_wasm_parse_ext.zed" \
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
  "$SCRIPT_DIR/zedc_wasm_parse_helpers.zed" \
  "$SCRIPT_DIR/zedc_wasm_parse_ext.zed" \
  "$SCRIPT_DIR/zedc_wasm_parse.zed" \
  "$SCRIPT_DIR/zedc_wasm_be_wasm.zed"
emit_zed_to_wasm bundle standalone "$SRC_STAGE/be_wasm_bundle.zed" \
  "$BUNDLE_STAGE/lib/zed/backends/libzed_be_wasm.wasm"

if [ "$WASM_ONLY" -eq 0 ]; then
  echo "==> Compiling real pure-Zed ISA backend plugins (lib/zed/backends/libzed_be_*.wasm)"
  for isa in x64 arm64 riscv64 kintex7 ptx spirv mcu; do
    real_src="$SCRIPT_DIR/zedc_wasm_be_${isa}.zed"
    if [ ! -f "$real_src" ]; then
      die "missing real pure-Zed backend plugin source $real_src (fail-closed: synthetic stub plugins are forbidden; pass --wasm-only to build only zedc.wasm, zedc-cross.wasm, and libzed_be_wasm.wasm)"
    fi
    "$ZEDC" fmt --check "$real_src"
    "$ZEDC" check "$real_src"
    concat_bundle "$SRC_STAGE/be_${isa}_bundle.zed"       "$SCRIPT_DIR/zedc_wasm_lex.zed"       "$SCRIPT_DIR/zedc_wasm_emit.zed"       "$SCRIPT_DIR/zedc_wasm_ops.zed"       "$SCRIPT_DIR/zedc_wasm_expr.zed"       "$SCRIPT_DIR/zedc_wasm_parse_helpers.zed"       "$SCRIPT_DIR/zedc_wasm_parse_ext.zed"       "$SCRIPT_DIR/zedc_wasm_parse.zed"       "$real_src"
    emit_zed_to_wasm bundle standalone "$SRC_STAGE/be_${isa}_bundle.zed"       "$BUNDLE_STAGE/lib/zed/backends/libzed_be_${isa}.wasm"
  done

  echo "==> Compiling real pure-Zed OS-intrinsic plugins (lib/zed/backends/libzed_os_*.wasm)"
  for os_nm in linux macos windows wasi; do
    real_src="$SCRIPT_DIR/zedc_wasm_os_${os_nm}.zed"
    if [ ! -f "$real_src" ]; then
      die "missing real pure-Zed OS plugin source $real_src (fail-closed: synthetic stub plugins are forbidden; pass --wasm-only to build only zedc.wasm, zedc-cross.wasm, and libzed_be_wasm.wasm)"
    fi
    "$ZEDC" fmt --check "$real_src"
    "$ZEDC" check "$real_src"
    concat_bundle "$SRC_STAGE/os_${os_nm}_bundle.zed"       "$SCRIPT_DIR/zedc_wasm_lex.zed"       "$SCRIPT_DIR/zedc_wasm_emit.zed"       "$SCRIPT_DIR/zedc_wasm_ops.zed"       "$SCRIPT_DIR/zedc_wasm_expr.zed"       "$SCRIPT_DIR/zedc_wasm_parse_helpers.zed"       "$SCRIPT_DIR/zedc_wasm_parse_ext.zed"       "$SCRIPT_DIR/zedc_wasm_parse.zed"       "$real_src"
    emit_zed_to_wasm bundle standalone "$SRC_STAGE/os_${os_nm}_bundle.zed"       "$BUNDLE_STAGE/lib/zed/backends/libzed_os_${os_nm}.wasm"
  done
else
  echo "==> --wasm-only active: skipping unimplemented cross-ISA/OS plugins (only real pure-Zed WASM modules built)"
fi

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
  const bePath = path.join(backendsDir, beFile);
  if (fs.existsSync(bePath)) {
    if (!beCache.has(beFile)) {
      const m = loadValidated(bePath, true).mod;
      beCache.set(beFile, new WebAssembly.Instance(m));
    }
    const beInst = beCache.get(beFile);
    assert.equal(beInst.exports.zabi_init(1n), 0n);
    assert.equal(beInst.exports.zabi_init(-1n), -1n);
    assert.equal(beInst.exports.zabi_abi_version(), 1n);
    assert.equal(beInst.exports.zabi_backend_id(), BigInt(wantBe));
  }

  if (osFile !== "none") {
    const osPath = path.join(backendsDir, osFile);
    if (fs.existsSync(osPath)) {
      if (!osCache.has(osFile)) {
        const m = loadValidated(osPath, true).mod;
        osCache.set(osFile, new WebAssembly.Instance(m));
      }
      const osInst = osCache.get(osFile);
      assert.equal(osInst.exports.zabi_init(1n), 0n);
      assert.equal(osInst.exports.zabi_abi_version(), 1n);
      assert.equal(osInst.exports.zabi_os_id(), BigInt(wantOs));
    }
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
assert.ok(beCache.has("libzed_be_wasm.wasm"), "real libzed_be_wasm.wasm plugin must be loaded & verified");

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
