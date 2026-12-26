#!/usr/bin/env bash
# End-to-end WASM32-WASI parity harness (`agy27a`):
# Compiles `zed/tests/cross_target_parity/wasm_wasi_e2e_parity_rtg_tests.zed` with the pure-Zed
# compiler, runs the test suite both non-strict and strict (`ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1`),
# extracts all emitted multi-function WASM32-WASI binaries, validates every `.wasm` with
# `wasm-validate`, executes them with `wasmtime`, and verifies exact
# observable exit-code and byte-for-byte stdout parity against native x86-64 execution.
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "$0")/.." && pwd)"
COMPILER="${ZEDC_BIN:-}"
WASMTIME_BIN="${WASMTIME_BIN:-$(command -v wasmtime 2>/dev/null || true)}"
WASM_VALIDATE_BIN="${WASM_VALIDATE_BIN:-$(command -v wasm-validate 2>/dev/null || true)}"
TEST_ZED="$REPO_ROOT/zed/tests/cross_target_parity/wasm_wasi_e2e_parity_rtg_tests.zed"
RT_SHIM_C="$REPO_ROOT/zed/selfhost/stage1_driver/rt_shim.c"

die() {
  echo "ERROR: $*" >&2
  exit 1
}

usage() {
  cat <<'USAGE'
Usage: scripts/run_wasm_wasi_parity.sh --compiler <PATH> [OPTIONS]

Options:
  --compiler <PATH>       Pure-Zed compiler binary (required unless ZEDC_BIN is set)
  --wasmtime <PATH>       Path to wasmtime binary
  --wasm-validate <PATH>  Path to wasm-validate binary
  -h, --help              Show this help message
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
    -h|--help)
      usage
      exit 0
      ;;
    *) die "unknown option: $1" ;;
  esac
done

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
[ -f "$RT_SHIM_C" ] || die "runtime shim not found: $RT_SHIM_C"

COMPILER_VERSION="$("$COMPILER" version 2>/dev/null | head -n 1 || "$COMPILER" --version 2>/dev/null | head -n 1 || echo "unknown")"
echo "Compiler: $COMPILER ($COMPILER_VERSION)"

CC_BIN=""
for cand in gcc clang cc; do
  if command -v "$cand" >/dev/null 2>&1; then
    CC_BIN="$cand"
    break
  fi
done
[ -n "$CC_BIN" ] || die "no C99 compiler found (tried gcc, clang, cc)"

TMP_DIR="$(mktemp -d "${TMPDIR:-/tmp}/27a_wasi_parity.XXXXXX")"
cleanup() {
  rm -rf "$TMP_DIR"
}
trap cleanup EXIT

cd "$REPO_ROOT"

echo "[1/5] Compiling WASM32-WASI parity suite to native x86-64..."
"$COMPILER" emit-obj "$TEST_ZED" "$TMP_DIR/parity.o"

"$CC_BIN" -O2 -g0 -Wall -Wextra -Werror -fno-strict-aliasing -c "$RT_SHIM_C" -o "$TMP_DIR/rt_shim.o"

cat > "$TMP_DIR/main_shim.c" <<'EOF'
#include <stdint.h>
extern void s1_init_argv(int argc, char **argv);
extern int64_t zed_main(int64_t m);
int main(int argc, char **argv) {
    s1_init_argv(argc, argv);
    return (int)zed_main(0);
}
EOF
"$CC_BIN" -O2 -g0 -Wall -Wextra -Werror -fno-strict-aliasing -c "$TMP_DIR/main_shim.c" -o "$TMP_DIR/main_shim.o"
"$CC_BIN" -O2 -no-pie -fno-strict-aliasing "$TMP_DIR/main_shim.o" "$TMP_DIR/rt_shim.o" "$TMP_DIR/parity.o" \
  -o "$TMP_DIR/parity_test_bin"

echo "[2/5] Running native parity suite (non-strict + strict 0-leak)..."
"$TMP_DIR/parity_test_bin"
ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 "$TMP_DIR/parity_test_bin"

cat > "$TMP_DIR/extract.c" <<'EOF'
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

extern void s1_init_argv(int argc, char **argv);
extern int64_t wasi_parity_case_count(void);
extern int64_t wasi_parity_emit_case(int64_t id);
extern int64_t wasi_parity_expected_exit(int64_t id);
extern int64_t wasi_parity_expected_stdout(int64_t id);
extern int64_t wasi_parity_demo_module(int64_t id);
extern int64_t s1_any_len(int64_t p);
extern int64_t s1_arr_get_unchecked(int64_t p, int64_t idx);

static void write_vec(const char *path, int64_t arr) {
    int64_t n = s1_any_len(arr);
    FILE *f = fopen(path, "wb");
    if (!f) {
        perror(path);
        exit(2);
    }
    for (int64_t i = 0; i < n; i++) {
        int64_t b = s1_arr_get_unchecked(arr, i);
        if (b < 0 || b > 255) {
            fprintf(stderr, "byte out of range at %lld: %lld\n", (long long)i, (long long)b);
            fclose(f);
            exit(3);
        }
        fputc((unsigned char)b, f);
    }
    fclose(f);
}

int main(int argc, char **argv) {
    s1_init_argv(argc, argv);
    if (argc < 2) {
        fprintf(stderr, "usage: extract <out_dir>\n");
        return 2;
    }
    const char *dir = argv[1];
    int64_t count = wasi_parity_case_count();
    char path[512];
    snprintf(path, sizeof(path), "%s/count.txt", dir);
    FILE *cf = fopen(path, "w");
    if (!cf) return 2;
    fprintf(cf, "%lld\n", (long long)count);
    fclose(cf);

    for (int64_t id = 0; id < count; id++) {
        snprintf(path, sizeof(path), "%s/case_%lld.wasm", dir, (long long)id);
        write_vec(path, wasi_parity_emit_case(id));

        snprintf(path, sizeof(path), "%s/case_%lld.exp_stdout", dir, (long long)id);
        write_vec(path, wasi_parity_expected_stdout(id));

        snprintf(path, sizeof(path), "%s/case_%lld.exp_exit", dir, (long long)id);
        FILE *ef = fopen(path, "w");
        if (!ef) return 2;
        fprintf(ef, "%lld\n", (long long)wasi_parity_expected_exit(id));
        fclose(ef);
    }
    for (int64_t d = 0; d < 6; d++) {
        snprintf(path, sizeof(path), "%s/demo_%lld.wasm", dir, (long long)d);
        write_vec(path, wasi_parity_demo_module(d));
    }
    return 0;
}
EOF
"$CC_BIN" -O2 -g0 -Wall -Wextra -Werror -fno-strict-aliasing -c "$TMP_DIR/extract.c" -o "$TMP_DIR/extract.o"
"$CC_BIN" -O2 -no-pie -fno-strict-aliasing "$TMP_DIR/extract.o" "$TMP_DIR/rt_shim.o" "$TMP_DIR/parity.o" \
  -o "$TMP_DIR/extract_bin"

echo "[3/5] Extracting emitted WASM32-WASI binaries & native x86-64 oracles..."
"$TMP_DIR/extract_bin" "$TMP_DIR"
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
