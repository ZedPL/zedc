#!/usr/bin/env bash
# End-to-end WASM32-WASI parity harness (`agy27a`):
# Compiles `zed/tests/cross_target_parity/wasm_wasi_e2e_parity_rtg_tests.zed` with the pure-Zed
# compiler, runs the test suite both non-strict and strict (`ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1`),
# extracts all emitted multi-function WASM32-WASI binaries, validates every `.wasm` with
# `wasm-validate`, executes them with `wasmtime`, and verifies exact
# observable exit-code and byte-for-byte stdout parity against native x86-64 execution.
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "$0")/.." && pwd)"
BUILD_RELEASE_SCRIPT="$REPO_ROOT/scripts/build_pure_zed_release.sh"
COMPILER="${ZEDC_BIN:-}"
WASMTIME_BIN="${WASMTIME_BIN:-$(command -v wasmtime 2>/dev/null || true)}"
WASM_VALIDATE_BIN="${WASM_VALIDATE_BIN:-$(command -v wasm-validate 2>/dev/null || true)}"
TEST_ZED="$REPO_ROOT/zed/tests/cross_target_parity/wasm_wasi_e2e_parity_rtg_tests.zed"
PURE_RT_ARCHIVE="${ZED_RT_PURE_ARCHIVE:-}"
PURE_START_OBJ="${ZED_START_OBJ:-}"
LD_BIN="${ZED_LD:-}"
EXPLICIT_ZERO_C_SHIM=0
MODE_LEGACY_C_SHIM=0

die() {
  echo "ERROR: $*" >&2
  exit 1
}

usage() {
  cat <<'USAGE'
Usage: scripts/run_wasm_wasi_parity.sh --compiler <PATH> [OPTIONS]

Options:
  --compiler <PATH>        Pure-Zed compiler binary (required unless ZEDC_BIN is set)
  --wasmtime <PATH>        Path to wasmtime binary
  --wasm-validate <PATH>   Path to wasm-validate binary
  --pure-rt-archive <PATH> Prebuilt pure-Zed libzed_rt_pure.a (default: auto-probed or staged)
  --pure-start-obj <PATH>  Prebuilt pure-Zed CRT-free zed_start.o (default: auto-probed or staged)
  --ld <PATH>              Pure static ELF linker (default: ld.lld or ld)
  --zero-c-shim            DEFAULT: link against pure-Zed libzed_rt_pure.a + zed_start.o (0 C shims)
  -h, --help               Show this help message
USAGE
}

while [ $# -gt 0 ]; do
  case "$1" in
    --compiler)
      [ $# -ge 2 ] || die "--compiler requires a path"
      COMPILER="$2"
      shift 2
      ;;
    --wasmtime)
      [ $# -ge 2 ] || die "--wasmtime requires a path"
      WASMTIME_BIN="$2"
      shift 2
      ;;
    --wasm-validate)
      [ $# -ge 2 ] || die "--wasm-validate requires a path"
      WASM_VALIDATE_BIN="$2"
      shift 2
      ;;
    --pure-rt-archive)
      [ $# -ge 2 ] || die "--pure-rt-archive requires a path"
      PURE_RT_ARCHIVE="$2"
      shift 2
      ;;
    --pure-start-obj)
      [ $# -ge 2 ] || die "--pure-start-obj requires a path"
      PURE_START_OBJ="$2"
      shift 2
      ;;
    --ld)
      [ $# -ge 2 ] || die "--ld requires a path"
      LD_BIN="$2"
      shift 2
      ;;
    --zero-c-shim)
      EXPLICIT_ZERO_C_SHIM=1
      shift
      ;;
    --legacy-c-shim)
      MODE_LEGACY_C_SHIM=1
      shift
      ;;
    --rt-shim)
      [ $# -ge 2 ] || die "--rt-shim requires a path"
      MODE_LEGACY_C_SHIM=1
      shift 2
      ;;
    -h|--help)
      usage
      exit 0
      ;;
    *) die "unknown option: $1" ;;
  esac
done

if [ "$EXPLICIT_ZERO_C_SHIM" -eq 1 ] && [ "$MODE_LEGACY_C_SHIM" -eq 1 ]; then
  die "--zero-c-shim forbids legacy C-shim flags (legacy C shims have been retired)"
fi
if [ "$MODE_LEGACY_C_SHIM" -eq 1 ]; then
  die "legacy C shims have been permanently retired; omit legacy flags to use pure-Zed libzed_rt_pure.a + zed_start.o"
fi

[ -n "$COMPILER" ] || die "compiler required: pass --compiler <path> or set ZEDC_BIN=<path>"
[ -x "$COMPILER" ] || die "compiler not found or not executable: $COMPILER"
if [ -n "$WASMTIME_BIN" ] && [ ! -x "$WASMTIME_BIN" ]; then
  _wt_resolved="$(command -v "$WASMTIME_BIN" 2>/dev/null || true)"
  [ -n "$_wt_resolved" ] && WASMTIME_BIN="$_wt_resolved"
fi
if [ -n "$WASM_VALIDATE_BIN" ] && [ ! -x "$WASM_VALIDATE_BIN" ]; then
  _wv_resolved="$(command -v "$WASM_VALIDATE_BIN" 2>/dev/null || true)"
  [ -n "$_wv_resolved" ] && WASM_VALIDATE_BIN="$_wv_resolved"
fi
[ -n "$WASMTIME_BIN" ] || die "wasmtime not found on PATH: install wasmtime or pass --wasmtime <path> / set WASMTIME_BIN=<path>"
[ -x "$WASMTIME_BIN" ] || die "wasmtime not found or not executable: $WASMTIME_BIN"
[ -n "$WASM_VALIDATE_BIN" ] || die "wasm-validate not found on PATH: install wabt (wasm-validate) or pass --wasm-validate <path> / set WASM_VALIDATE_BIN=<path>"
[ -x "$WASM_VALIDATE_BIN" ] || die "wasm-validate not found or not executable: $WASM_VALIDATE_BIN"
[ -f "$TEST_ZED" ] || die "parity suite not found: $TEST_ZED"
command -v node >/dev/null 2>&1 || die "node not found on PATH"

COMPILER_VERSION="$("$COMPILER" version 2>/dev/null | head -n 1 || "$COMPILER" --version 2>/dev/null | head -n 1 || echo "unknown")"
echo "Compiler: $COMPILER ($COMPILER_VERSION)"

if [ -z "$LD_BIN" ]; then
  for cand in ld.lld ld; do
    if command -v "$cand" >/dev/null 2>&1; then
      LD_BIN="$cand"
      break
    fi
  done
fi
[ -n "$LD_BIN" ] || die "no pure static ELF linker (ld.lld or ld) found on PATH"

TMP_DIR="$(mktemp -d "${TMPDIR:-/tmp}/27a_wasi_parity.XXXXXX")"
cleanup() {
  rm -rf "$TMP_DIR"
}
trap cleanup EXIT

cd "$REPO_ROOT"

if [ -z "$PURE_RT_ARCHIVE" ] && [ -z "$PURE_START_OBJ" ]; then
  sib_rt="$(cd "$(dirname "$COMPILER")/.." 2>/dev/null && pwd)/lib/zed/rt"
  if [ -s "${sib_rt}/libzed_rt_pure.a" ] && [ -s "${sib_rt}/zed_start.o" ]; then
    PURE_RT_ARCHIVE="${sib_rt}/libzed_rt_pure.a"
    PURE_START_OBJ="${sib_rt}/zed_start.o"
  fi
fi
if [ -n "$PURE_RT_ARCHIVE" ] && [ -z "$PURE_START_OBJ" ]; then
  if [ -s "$(dirname "$PURE_RT_ARCHIVE")/zed_start.o" ]; then
    PURE_START_OBJ="$(dirname "$PURE_RT_ARCHIVE")/zed_start.o"
  elif [ -s "$(dirname "$PURE_RT_ARCHIVE")/z20a_start.o" ]; then
    PURE_START_OBJ="$(dirname "$PURE_RT_ARCHIVE")/z20a_start.o"
  fi
elif [ -z "$PURE_RT_ARCHIVE" ] && [ -n "$PURE_START_OBJ" ]; then
  if [ -s "$(dirname "$PURE_START_OBJ")/libzed_rt_pure.a" ]; then
    PURE_RT_ARCHIVE="$(dirname "$PURE_START_OBJ")/libzed_rt_pure.a"
  elif [ -s "$(dirname "$PURE_START_OBJ")/libzed_rt_pure_full.a" ]; then
    PURE_RT_ARCHIVE="$(dirname "$PURE_START_OBJ")/libzed_rt_pure_full.a"
  fi
fi
if [ -z "$PURE_RT_ARCHIVE" ] || [ -z "$PURE_START_OBJ" ]; then
  bash "$BUILD_RELEASE_SCRIPT" stage-pure-rt \
    --stage-dir "$TMP_DIR/pure_rt_stage" \
    --compiler "$COMPILER"
  PURE_RT_ARCHIVE="$TMP_DIR/pure_rt_stage/lib/zed/rt/libzed_rt_pure.a"
  PURE_START_OBJ="$TMP_DIR/pure_rt_stage/lib/zed/rt/zed_start.o"
fi
[ -s "$PURE_RT_ARCHIVE" ] || die "missing pure-Zed runtime archive: $PURE_RT_ARCHIVE"
[ -s "$PURE_START_OBJ" ] || die "missing pure-Zed startup object: $PURE_START_OBJ"

WRAP_FLAGS=()
if command -v nm >/dev/null 2>&1 && nm -g --defined-only "$PURE_RT_ARCHIVE" 2>/dev/null \
  | awk '$3 == "__wrap___rt_sys_mmap" { found = 1 } END { exit !found }'; then
  WRAP_FLAGS=(--wrap=__rt_sys_mmap --wrap=__rt_sys_munmap)
fi

echo "[1/5] Compiling WASM32-WASI parity suite to native x86-64 (pure-Zed static, 0 C shims)..."
"$COMPILER" emit-obj "$TEST_ZED" "$TMP_DIR/parity.o"

if command -v nm >/dev/null 2>&1 && command -v objcopy >/dev/null 2>&1 \
  && nm -g --defined-only "$TMP_DIR/parity.o" 2>/dev/null | awk '$3 == "zed$entry$zed_main" { found = 1 } END { exit !found }'; then
  objcopy --redefine-sym 'zed$entry$zed_main=zed_main' "$TMP_DIR/parity.o"
fi

"$LD_BIN" -static -nostdlib --build-id=none -e _start "${WRAP_FLAGS[@]}" \
  "$PURE_START_OBJ" "$TMP_DIR/parity.o" \
  --start-group "$PURE_RT_ARCHIVE" --end-group \
  -o "$TMP_DIR/parity_test_bin"
chmod 0755 "$TMP_DIR/parity_test_bin"

echo "[2/5] Running native parity suite (non-strict + strict 0-leak)..."
"$TMP_DIR/parity_test_bin"
ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 "$TMP_DIR/parity_test_bin"

cp "$TMP_DIR/parity.o" "$TMP_DIR/parity_extract.o"
if command -v nm >/dev/null 2>&1 && command -v objcopy >/dev/null 2>&1; then
  EXT_REDEFS=(--redefine-sym 'zed_main=__parity_orig_zed_main')
  while IFS= read -r sym; do
    case "$sym" in
      'zed$entry$wasi_parity_case_count'|'zed$entry$wasi_parity_emit_case'|'zed$entry$wasi_parity_expected_exit'|'zed$entry$wasi_parity_expected_stdout'|'zed$entry$wasi_parity_demo_module')
        EXT_REDEFS+=(--redefine-sym "${sym}=${sym#zed\$entry\$}")
        ;;
    esac
  done < <(nm -g --defined-only "$TMP_DIR/parity_extract.o" 2>/dev/null | awk '{print $3}')
  objcopy "${EXT_REDEFS[@]}" "$TMP_DIR/parity_extract.o"
fi

cat > "$TMP_DIR/extract_drv.zed" <<'EOF'
PortCaps = [#foreign, #stdout];

@foreign("c", "wasi_parity_case_count")
local p_case_count: () -> int;

@foreign("c", "wasi_parity_emit_case")
local p_emit_case: (id: int) -> [int];

@foreign("c", "wasi_parity_expected_exit")
local p_exp_exit: (id: int) -> int;

@foreign("c", "wasi_parity_expected_stdout")
local p_exp_stdout: (id: int) -> [int];

@foreign("c", "wasi_parity_demo_module")
local p_demo_mod: (id: int) -> [int];

local HEX = "0123456789abcdef";

local emit_hex_line(tag: Utf8String, xs: [int]) -> int {
    _ = writeStdout(tag);
    n = xs.len;
    bad = loop {
        initial .off = 0;
        initial .err = 0;
        while .off < n && .err == 0;
        end = if .off + 256 < n then .off + 256 else n;
        start = .off;
        st = loop {
            initial .i = start;
            initial .eb = 0;
            initial .parts: [Utf8String] = [];
            while .i < end && .eb == 0;
            b = xs[.i] else #outOfBounds -> -1;
            if b < 0 || b > 255 {
                .eb' = 1;
            } else {
                hi = b div 16;
                lo = b mod 16;
                .parts' = .parts.push(HEX.slice(hi, hi + 1) ++ HEX.slice(lo, lo + 1));
            }
            .i' = .i + 1;
        };
        if st.eb != 0 {
            .err' = 1;
        } else {
            _ = writeStdout(st.parts.concat(""));
        }
        .off' = end;
    }.err;
    if bad != 0 { 1 } else {
        _ = writeStdout("\n");
        0
    }
}

main() -> int {
    cnt = p_case_count();
    _ = writeStdout("COUNT:${cnt}\n");
    c_err = loop id {
        initial .e = 0;
        while id < cnt && .e == 0;
        r1 = emit_hex_line("CASE_WASM:${id}:", p_emit_case(id));
        r2 = emit_hex_line("CASE_STDOUT:${id}:", p_exp_stdout(id));
        ex = p_exp_exit(id);
        _ = writeStdout("CASE_EXIT:${id}:${ex}\n");
        .e' = if r1 != 0 || r2 != 0 then 1 else 0;
    }.e;
    if c_err != 0 { return 3; }
    d_err = loop d {
        initial .e = 0;
        while d < 6 && .e == 0;
        r = emit_hex_line("DEMO_WASM:${d}:", p_demo_mod(d));
        .e' = if r != 0 then 1 else 0;
    }.e;
    if d_err != 0 { 4 } else { 0 }
}
EOF
"$COMPILER" emit-obj "$TMP_DIR/extract_drv.zed" "$TMP_DIR/extract_drv.o"
if command -v nm >/dev/null 2>&1 && command -v objcopy >/dev/null 2>&1 \
  && nm -g --defined-only "$TMP_DIR/extract_drv.o" 2>/dev/null | awk '$3 == "zed$entry$zed_main" { found = 1 } END { exit !found }'; then
  objcopy --redefine-sym 'zed$entry$zed_main=zed_main' "$TMP_DIR/extract_drv.o"
fi
"$LD_BIN" -static -nostdlib --build-id=none -e _start "${WRAP_FLAGS[@]}" \
  "$PURE_START_OBJ" "$TMP_DIR/extract_drv.o" "$TMP_DIR/parity_extract.o" \
  --start-group "$PURE_RT_ARCHIVE" --end-group \
  -o "$TMP_DIR/extract_bin"
chmod 0755 "$TMP_DIR/extract_bin"

echo "[3/5] Extracting emitted WASM32-WASI binaries & native x86-64 oracles..."
ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 "$TMP_DIR/extract_bin" > "$TMP_DIR/extracted.txt"
node - "$TMP_DIR/extracted.txt" "$TMP_DIR" <<'NODE'
const fs = require("node:fs");
const path = require("node:path");

const [inTxt, outDir] = process.argv.slice(2);
for (const line of fs.readFileSync(inTxt, "utf8").split(/\r?\n/)) {
  if (line.startsWith("COUNT:")) {
    fs.writeFileSync(path.join(outDir, "count.txt"), line.slice(6) + "\n", "utf8");
  } else if (line.startsWith("CASE_WASM:")) {
    const rest = line.slice(10);
    const sep = rest.indexOf(":");
    const idx = rest.slice(0, sep);
    const hx = rest.slice(sep + 1);
    fs.writeFileSync(path.join(outDir, `case_${idx}.wasm`), Buffer.from(hx, "hex"));
  } else if (line.startsWith("CASE_STDOUT:")) {
    const rest = line.slice(12);
    const sep = rest.indexOf(":");
    const idx = rest.slice(0, sep);
    const hx = rest.slice(sep + 1);
    fs.writeFileSync(path.join(outDir, `case_${idx}.exp_stdout`), Buffer.from(hx, "hex"));
  } else if (line.startsWith("CASE_EXIT:")) {
    const rest = line.slice(10);
    const sep = rest.indexOf(":");
    const idx = rest.slice(0, sep);
    const ex = rest.slice(sep + 1);
    fs.writeFileSync(path.join(outDir, `case_${idx}.exp_exit`), ex + "\n", "utf8");
  } else if (line.startsWith("DEMO_WASM:")) {
    const rest = line.slice(10);
    const sep = rest.indexOf(":");
    const idx = rest.slice(0, sep);
    const hx = rest.slice(sep + 1);
    fs.writeFileSync(path.join(outDir, `demo_${idx}.wasm`), Buffer.from(hx, "hex"));
  }
}
NODE
if [ -x "${ZED_REPO_GATE_BIN:-}" ] || command -v zed_repo_gate >/dev/null 2>&1; then
  for wf_bin in "$TMP_DIR"/case_*.wasm "$TMP_DIR"/demo_*.wasm; do
    [ -f "$wf_bin" ] && bash "$REPO_ROOT/scripts/lib_zed_repo_gate.sh" check-wasm-magic "$wf_bin" >/dev/null
  done
fi
CASE_COUNT="$(cat "$TMP_DIR/count.txt")"
[ "$CASE_COUNT" -ge 10 ] || die "expected >= 10 parity cases, got $CASE_COUNT"

echo "[4/5] Validating & executing all $CASE_COUNT WASM32-WASI cases (wasm-validate + wasmtime)..."
for id in $(seq 0 $((CASE_COUNT - 1))); do
  wasm="$TMP_DIR/case_${id}.wasm"
  exp_exit="$(cat "$TMP_DIR/case_${id}.exp_exit")"
  exp_out="$TMP_DIR/case_${id}.exp_stdout"
  got_out="$TMP_DIR/case_${id}.got_stdout"
  got_err="$TMP_DIR/case_${id}.got_stderr"

  [ -s "$wasm" ] || die "case_${id}.wasm is empty"
  "$WASM_VALIDATE_BIN" "$wasm" || die "wasm-validate failed for case_${id}.wasm"

  set +e
  "$WASMTIME_BIN" "$wasm" >"$got_out" 2>"$got_err"
  got_rc=$?
  set -e

  if [ "$got_rc" -ne "$exp_exit" ]; then
    echo "FAIL case_${id}: exit mismatch (wasmtime=$got_rc, native_x86_64=$exp_exit)" >&2
    cat "$got_err" >&2
    exit 1
  fi
  if ! cmp -s "$got_out" "$exp_out"; then
    echo "FAIL case_${id}: stdout mismatch" >&2
    echo "  expected: $(od -An -tx1 "$exp_out")" >&2
    echo "  got:      $(od -An -tx1 "$got_out")" >&2
    exit 1
  fi
  echo "  PASS case_${id}: wasm-validate=ok wasmtime_rc=${got_rc}==native stdout=exact ($(wc -c < "$wasm")B)"
done

echo "[5/5] Validating & executing 6 supplementary wasm_full demo modules..."
"$WASM_VALIDATE_BIN" "$TMP_DIR/demo_0.wasm"
clk_ns="$("$WASMTIME_BIN" --invoke clock_now_ns "$TMP_DIR/demo_0.wasm" 2>/dev/null | tr -d '\r\n')"
[ -n "$clk_ns" ] && [ "$clk_ns" -gt 0 ] || die "demo_0 clock_now_ns expected > 0, got '$clk_ns'"

"$WASM_VALIDATE_BIN" "$TMP_DIR/demo_1.wasm"
rnd_val="$("$WASMTIME_BIN" --invoke random_u64 "$TMP_DIR/demo_1.wasm" 2>/dev/null | tr -d '\r\n')"
[ -n "$rnd_val" ] || die "demo_1 random_u64 returned empty"

"$WASM_VALIDATE_BIN" --enable-all "$TMP_DIR/demo_2.wasm"
tc_val="$("$WASMTIME_BIN" --invoke sum_entry "$TMP_DIR/demo_2.wasm" 100 2>/dev/null | tr -d '\r\n')"
[ "$tc_val" = "5050" ] || die "demo_2 sum_entry(100) expected 5050, got '$tc_val'"

"$WASM_VALIDATE_BIN" "$TMP_DIR/demo_3.wasm"
lin_val="$("$WASMTIME_BIN" --invoke pair_arr_sum "$TMP_DIR/demo_3.wasm" 10 2>/dev/null | tr -d '\r\n')"
[ "$lin_val" = "170" ] || die "demo_3 pair_arr_sum(10) expected 170, got '$lin_val'"

"$WASM_VALIDATE_BIN" "$TMP_DIR/demo_4.wasm"
ct_val="$("$WASMTIME_BIN" --invoke ct_pick "$TMP_DIR/demo_4.wasm" 1 42 99 2>/dev/null | tr -d '\r\n')"
[ "$ct_val" = "42" ] || die "demo_4 ct_pick(1,42,99) expected 42, got '$ct_val'"

"$WASM_VALIDATE_BIN" "$TMP_DIR/demo_5.wasm"
f64_val="$("$WASMTIME_BIN" --invoke hypot_trunc "$TMP_DIR/demo_5.wasm" 3.0 4.0 2>/dev/null | tr -d '\r\n')"
[ "$f64_val" = "5" ] || die "demo_5 hypot_trunc(3.0,4.0) expected 5, got '$f64_val'"

echo "WASM32_WASI_PARITY_PASS: compiler=\"${COMPILER_VERSION}\" cases=${CASE_COUNT} demos=6 wasm-validate=ALL_OK wasmtime=ALL_MATCH"
