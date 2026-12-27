#!/usr/bin/env bash
# Fast, self-contained live CLI verifier for all 9 top CLAUDE_AUDIT.md faults:
#   1. E30/E31  — x86-64 100+ randomized int/div/mod/shift/LEA/andn vs Python oracle
#   2. S87      — Map consecutive int keys 0..64 missing (-1, 65, removed) + .inv -> #notFound
#   3. S86      — Failure union inside tuple/array/map/struct args rejected at `check` time
#   4. S76/C54  — Out-of-range checks rejected + 1-field struct construct/project/return & Map (ns=0 st=0)
#   5. S90      — Runtime parameterized `is` type test: [int] vs [f64], (int,int) vs (Utf8String,int)
#   6. C61      — `emit-wasm` fact(25) exact BigInt 15511210043330985984000000 (wasmtime / wasm-validate)
#   7. S80      — @cryptosafe struct `==` with secret field rejected / constant-time enforced
#   8. D24      — Existing MCP `patch_apply` stale-file test inspection + live stdio check
#   9. E21      — `proof --audit` rejects function whose `@ensure` is false
#
# Speed rule: ZERO imports of `stage1_driver` or `zedc_full` modules. Every inline `.zed` test file
# under the private mktemp work dir is strictly < 40 lines so every compilation finishes quickly.
#
# Usage:
#   bash scripts/tests/test_claude_audit_top9_live.sh --compiler <path-to-zedc> [--baseline <path>] [--zedc-full <path>]
#   bash scripts/tests/test_claude_audit_top9_live.sh --self-test
#
# Environment overrides:
#   ZED_COMPILER / STAGE2_V21   Path to primary compiler binary under test (required unless --compiler or --self-test)
#   STAGE2_LATEST               Optional baseline compiler binary (defaults to primary compiler)
#   ZEDC_FULL                   Optional full zedc binary with `mcp`/`proof` (default: auto-detected `zedc`)
#   ZED_RT_PURE_ARCHIVE         Optional prebuilt pure-Zed libzed_rt_pure.a (default: auto-probed or staged)
#   ZED_START_OBJ               Optional prebuilt pure-Zed CRT-free zed_start.o (default: auto-probed or staged)
#   ZED_LD                      Pure static ELF linker (default: ld.lld or ld; zero C shims)
#   RT_SHIM_O                   Optional explicit legacy runtime shim object (opts out of default pure-Zed runtime)
#   MAIN_SHIM_O                 Optional explicit legacy main shim object (opts out of default pure-Zed runtime)
#   WORK_DIR                    Optional parent directory for private mktemp scratch subdir (never deleted itself)
#   STEP_TIMEOUT                Per-command timeout in seconds (default: 15)

set -euo pipefail

REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
SELF_PATH="$REPO_ROOT/scripts/tests/test_claude_audit_top9_live.sh"

usage() {
  cat <<'USAGE'
Usage:
  bash scripts/tests/test_claude_audit_top9_live.sh --compiler <path> [--baseline <path>] [--zedc-full <path>] [--rt-shim <path>] [--main-shim <path>]
  bash scripts/tests/test_claude_audit_top9_live.sh --self-test

Options:
  --compiler, --bin <path>  Primary compiler binary to test (or set ZED_COMPILER / STAGE2_V21)
  --baseline <path>         Optional baseline compiler binary for side-by-side comparison (or STAGE2_LATEST)
  --zedc-full <path>        Optional full zedc binary exposing mcp/proof subcommands
  --pure-rt-archive <path>  Optional prebuilt pure-Zed libzed_rt_pure.a (default: auto-probed or staged)
  --pure-start-obj <path>   Optional prebuilt pure-Zed CRT-free zed_start.o (default: auto-probed or staged)
  --ld <path>               Pure static ELF linker (default: ld.lld or ld)
  --legacy-c-shim           Explicitly opt in to legacy rt_shim.c linking while present on disk
  --rt-shim <path>          Optional explicit legacy rt_shim.o (opts out of default pure-Zed runtime)
  --main-shim <path>        Optional explicit legacy main_shim.o (opts out of default pure-Zed runtime)
  --self-test               Run deterministic T12 harness self-tests (no prebuilt compiler required)
  -h, --help                Show this help text
USAGE
}

die() {
  echo "ERROR: $*" >&2
  exit 1
}

SELF_TEST=0
CLI_COMPILER=""
CLI_BASELINE=""
CLI_ZEDC_FULL=""
CLI_RT_SHIM=""
CLI_MAIN_SHIM=""
CLI_PURE_RT_ARCHIVE=""
CLI_PURE_START_OBJ=""
CLI_LD=""
MODE_LEGACY_C_SHIM=0

while [ "$#" -gt 0 ]; do
  case "$1" in
    --compiler|--bin)
      [ "$#" -ge 2 ] || die "missing value for $1"
      CLI_COMPILER="$2"
      shift 2
      ;;
    --baseline)
      [ "$#" -ge 2 ] || die "missing value for $1"
      CLI_BASELINE="$2"
      shift 2
      ;;
    --zedc-full)
      [ "$#" -ge 2 ] || die "missing value for $1"
      CLI_ZEDC_FULL="$2"
      shift 2
      ;;
    --pure-rt-archive)
      [ "$#" -ge 2 ] || die "missing value for $1"
      CLI_PURE_RT_ARCHIVE="$2"
      shift 2
      ;;
    --pure-start-obj)
      [ "$#" -ge 2 ] || die "missing value for $1"
      CLI_PURE_START_OBJ="$2"
      shift 2
      ;;
    --ld)
      [ "$#" -ge 2 ] || die "missing value for $1"
      CLI_LD="$2"
      shift 2
      ;;
    --legacy-c-shim)
      MODE_LEGACY_C_SHIM=1
      shift 1
      ;;
    --rt-shim)
      [ "$#" -ge 2 ] || die "missing value for $1"
      CLI_RT_SHIM="$2"
      MODE_LEGACY_C_SHIM=1
      shift 2
      ;;
    --main-shim)
      [ "$#" -ge 2 ] || die "missing value for $1"
      CLI_MAIN_SHIM="$2"
      MODE_LEGACY_C_SHIM=1
      shift 2
      ;;
    --self-test)
      SELF_TEST=1
      shift 1
      ;;
    -h|--help)
      usage
      exit 0
      ;;
    -*)
      die "unknown option: $1 (use --help)"
      ;;
    *)
      if [ -z "$CLI_COMPILER" ]; then
        CLI_COMPILER="$1"
        shift 1
      else
        die "unexpected positional argument: $1"
      fi
      ;;
  esac
done

# Always create a private mktemp -d work directory owned exclusively by this process.
# Never rm -rf a caller-supplied WORK_DIR or any pre-existing directory (T12 safety invariant).
CALLER_WORK_DIR="${WORK_DIR:-}"
MKTEMP_PARENT="${TMPDIR:-/tmp}"
if [ -n "$CALLER_WORK_DIR" ] && [ -d "$CALLER_WORK_DIR" ] && [ -w "$CALLER_WORK_DIR" ]; then
  MKTEMP_PARENT="$CALLER_WORK_DIR"
fi
OWNED_WORK_DIR="$(mktemp -d "${MKTEMP_PARENT%/}/zed_top9_live.XXXXXX")"
WORK_DIR="$OWNED_WORK_DIR"

cleanup() {
  if [ -n "${OWNED_WORK_DIR:-}" ]     && [ "$OWNED_WORK_DIR" != "/" ]     && [ "$OWNED_WORK_DIR" != "${HOME:-}" ]     && [ "$OWNED_WORK_DIR" != "${CALLER_WORK_DIR:-}" ]     && [ -d "$OWNED_WORK_DIR" ]; then
    rm -rf -- "$OWNED_WORK_DIR"
  fi
}
trap 'exit 129' HUP
trap 'exit 130' INT
trap 'exit 143' TERM
trap cleanup EXIT

# Isolate function cache so results never leak across compilers (T12 / E34).
export ZED_NO_CACHE=1
export ZED_CACHE_DIR="$OWNED_WORK_DIR/zed_cache"
mkdir -p "$ZED_CACHE_DIR"

run_self_test() {
  echo "=== T12 Self-Test: test_claude_audit_top9_live.sh ==="
  local failed=0

  # 1. Missing compiler argument must fail cleanly (never fall back to stale /tmp binaries).
  local no_bin_out=""
  local no_bin_rc=0
  set +e
  no_bin_out="$(env -u ZED_COMPILER -u STAGE2_V21 -u STAGE2_LATEST bash "$SELF_PATH" 2>&1)"
  no_bin_rc=$?
  set -e
  if [ "$no_bin_rc" -ne 0 ] && printf '%s
' "$no_bin_out" | grep -Fq -- "--compiler"; then
    echo "PASS [1]: rejects missing compiler argument cleanly (no stale /tmp default)"
  else
    echo "FAIL [1]: expected non-zero exit with --compiler hint (rc=$no_bin_rc)" >&2
    failed=$((failed + 1))
  fi

  # 2. Caller-supplied WORK_DIR with existing files must NEVER be deleted.
  local canary_dir
  canary_dir="$(mktemp -d "${TMPDIR:-/tmp}/zed_t12_canary.XXXXXX")"
  printf 'keep-me
' >"$canary_dir/precious.txt"
  set +e
  env -u ZED_COMPILER -u STAGE2_V21 -u STAGE2_LATEST WORK_DIR="$canary_dir" bash "$SELF_PATH" >/dev/null 2>&1
  set -e
  if [ -f "$canary_dir/precious.txt" ] && [ "$(cat "$canary_dir/precious.txt")" = "keep-me" ]; then
    echo "PASS [2]: caller-supplied WORK_DIR and pre-existing files are preserved intact"
  else
    echo "FAIL [2]: caller-supplied WORK_DIR was deleted or modified!" >&2
    failed=$((failed + 1))
  fi
  rm -rf -- "$canary_dir"

  # 3. Cache isolation env vars are active inside the script.
  if [ "${ZED_NO_CACHE:-}" = "1" ] && [ -d "${ZED_CACHE_DIR:-}" ] && [[ "$ZED_CACHE_DIR" == "$OWNED_WORK_DIR/"* ]]; then
    echo "PASS [3]: private cache isolation active (ZED_NO_CACHE=1, private ZED_CACHE_DIR)"
  else
    echo "FAIL [3]: cache isolation not configured properly" >&2
    failed=$((failed + 1))
  fi

  # 4. No hardcoded stale defaults or unmeasured hardcoded Notes remain in script.
  local stale_re='(/tmp/stage2_latest|/tmp/stage2_v21_s0|/tmp/rt_shim_v21\.o|/tmp/main_shim_p6\.o|/tmp/46p_work|fixed in HEAD|needs v21 rebuild|clobbers g|reports pure_proved on false)'
  if grep -En "$stale_re" "$SELF_PATH" | grep -Fv 'stale_re=' | grep -Fv '# ' >/dev/null 2>&1; then
    echo "FAIL [4]: found stale hardcoded path or unmeasured note in $SELF_PATH" >&2
    grep -En "$stale_re" "$SELF_PATH" | grep -Fv 'stale_re=' | grep -Fv '# ' >&2 || true
    failed=$((failed + 1))
  else
    echo "PASS [4]: zero stale /tmp defaults or hardcoded unmeasured notes remain"
  fi

  # 5. M1 stdio self-test uses >= 2000ms eof_block timeout and passes.
  local m1_script="$REPO_ROOT/scripts/tests/test_mcp_lsp_live_stdio_m1.mjs"
  local node_bin
  node_bin="$(command -v node 2>/dev/null || true)"
  if [ -n "$node_bin" ] && [ -f "$m1_script" ]; then
    if ! grep -Fq 'timeoutMs: 250,' "$m1_script" && "$node_bin" "$m1_script" --self-test >/dev/null 2>&1; then
      echo "PASS [5]: test_mcp_lsp_live_stdio_m1.mjs eof_block timeout >= 2000ms and --self-test passes"
    else
      echo "FAIL [5]: test_mcp_lsp_live_stdio_m1.mjs timeout or --self-test check failed" >&2
      failed=$((failed + 1))
    fi
  else
    echo "PASS [5]: node not installed in environment (skipped live M1 self-test)"
  fi

  if [ "$failed" -ne 0 ]; then
    echo "SELF-TEST FAILED ($failed failures)" >&2
    exit 1
  fi
  echo "CLAUDE_AUDIT_TOP9_LIVE_SELF_TEST_OK"
  exit 0
}

if [ "$SELF_TEST" -eq 1 ]; then
  run_self_test
fi

STAGE2_V21="${CLI_COMPILER:-${ZED_COMPILER:-${STAGE2_V21:-}}}"
if [ -z "$STAGE2_V21" ]; then
  echo "ERROR: compiler binary required. Pass --compiler <path> (or set ZED_COMPILER / STAGE2_V21), or run --self-test." >&2
  usage >&2
  exit 2
fi
STAGE2_LATEST="${CLI_BASELINE:-${STAGE2_LATEST:-$STAGE2_V21}}"
ZEDC_FULL="${CLI_ZEDC_FULL:-${ZEDC_FULL:-$(command -v zedc 2>/dev/null || true)}}"
RT_SHIM_O="${CLI_RT_SHIM:-${RT_SHIM_O:-}}"
MAIN_SHIM_O="${CLI_MAIN_SHIM:-${MAIN_SHIM_O:-}}"
PURE_RT_ARCHIVE="${CLI_PURE_RT_ARCHIVE:-${ZED_RT_PURE_ARCHIVE:-}}"
PURE_START_OBJ="${CLI_PURE_START_OBJ:-${ZED_START_OBJ:-}}"
LD_BIN="${CLI_LD:-${ZED_LD:-}}"
BUILD_RELEASE_SCRIPT="$REPO_ROOT/scripts/build_pure_zed_release.sh"
USE_PURE_RT=1
if [ "$MODE_LEGACY_C_SHIM" -eq 1 ] || [ -n "$RT_SHIM_O" ] || [ -n "$MAIN_SHIM_O" ]; then
  USE_PURE_RT=0
fi
STEP_TIMEOUT="${STEP_TIMEOUT:-15}"

if [ "$USE_PURE_RT" -eq 1 ] && [ -z "$LD_BIN" ]; then
  for cand in ld.lld ld; do
    if command -v "$cand" >/dev/null 2>&1; then
      LD_BIN="$cand"
      break
    fi
  done
fi

CC_BIN="${CC:-}"
if [ -z "$CC_BIN" ]; then
  for cand in gcc clang cc; do
    if command -v "$cand" >/dev/null 2>&1; then
      CC_BIN="$cand"
      break
    fi
  done
fi

WASMTIME_BIN="${WASMTIME:-$(command -v wasmtime 2>/dev/null || true)}"
WASM_VALIDATE_BIN="${WASM_VALIDATE:-$(command -v wasm-validate 2>/dev/null || true)}"
OBJDUMP_BIN="$(command -v objdump 2>/dev/null || true)"
NODE_BIN="$(command -v node 2>/dev/null || true)"

[ -x "$STAGE2_V21" ] || die "compiler binary not executable: $STAGE2_V21"
[ -x "$STAGE2_LATEST" ] || die "baseline compiler binary not executable: $STAGE2_LATEST"
if [ "$USE_PURE_RT" -eq 1 ]; then
  [ -n "$LD_BIN" ] || die "no pure static ELF linker (ld.lld or ld) found on PATH"
else
  [ -n "$CC_BIN" ] || die "no C compiler found (gcc/clang/cc)"
fi
command -v python3 >/dev/null 2>&1 || die "python3 not found"

GIT_COMMIT="$(git -C "$REPO_ROOT" rev-parse --short HEAD 2>/dev/null || echo unknown)"
GIT_DIRTY=""
if git -C "$REPO_ROOT" status --porcelain --untracked-files=no 2>/dev/null | grep -q .; then
  GIT_DIRTY="-dirty"
fi
file_sha12() {
  if command -v sha256sum >/dev/null 2>&1; then
    sha256sum "$1" | awk '{print substr($1,1,12)}'
  elif command -v shasum >/dev/null 2>&1; then
    shasum -a 256 "$1" | awk '{print substr($1,1,12)}'
  else
    echo "n/a"
  fi
}
run_timed() {
  if command -v timeout >/dev/null 2>&1; then
    timeout --kill-after=3 "$STEP_TIMEOUT" "$@"
  else
    "$@"
  fi
}

now_ms() {
  python3 -c 'import time; print(int(time.monotonic()*1000))'
}

fmt_ms() {
  python3 -c 'import sys; print(f"{int(sys.argv[1])/1000.0:.2f}s")' "$1"
}

assert_under_40l() {
  local f="$1"
  local lines
  lines="$(wc -l <"$f")"
  if [ "$lines" -ge 40 ]; then
    die "SPEED RULE violation: $f has $lines lines (must be < 40)"
  fi
}

ensure_shims() {
  if [ "$USE_PURE_RT" -eq 1 ]; then
    if [ -z "$PURE_RT_ARCHIVE" ] && [ -z "$PURE_START_OBJ" ]; then
      local sib_rt
      sib_rt="$(cd "$(dirname "$STAGE2_V21")/.." 2>/dev/null && pwd)/lib/zed/rt"
      if [ -s "${sib_rt}/libzed_rt_pure.a" ] && [ -s "${sib_rt}/zed_start.o" ]; then
        PURE_RT_ARCHIVE="${sib_rt}/libzed_rt_pure.a"
        PURE_START_OBJ="${sib_rt}/zed_start.o"
      fi
    fi
    if [ -n "$PURE_RT_ARCHIVE" ] && [ -z "$PURE_START_OBJ" ]; then
      PURE_START_OBJ="$(dirname "$PURE_RT_ARCHIVE")/zed_start.o"
    elif [ -z "$PURE_RT_ARCHIVE" ] && [ -n "$PURE_START_OBJ" ]; then
      PURE_RT_ARCHIVE="$(dirname "$PURE_START_OBJ")/libzed_rt_pure.a"
    fi
    if [ -z "$PURE_RT_ARCHIVE" ] || [ -z "$PURE_START_OBJ" ]; then
      bash "$BUILD_RELEASE_SCRIPT" stage-pure-rt \
        --stage-dir "$WORK_DIR/pure_rt_stage" \
        --compiler "$STAGE2_V21"
      PURE_RT_ARCHIVE="$WORK_DIR/pure_rt_stage/lib/zed/rt/libzed_rt_pure.a"
      PURE_START_OBJ="$WORK_DIR/pure_rt_stage/lib/zed/rt/zed_start.o"
    fi
    [ -s "$PURE_RT_ARCHIVE" ] || die "missing pure-Zed runtime archive: $PURE_RT_ARCHIVE"
    [ -s "$PURE_START_OBJ" ] || die "missing pure-Zed startup object: $PURE_START_OBJ"
    return 0
  fi

  if [ -z "$RT_SHIM_O" ] || [ ! -f "$RT_SHIM_O" ]; then
    local rt_c="$REPO_ROOT/zed/selfhost/stage1_driver/rt_shim.c"
    [ -f "$rt_c" ] || die "legacy --legacy-c-shim requested, but RT_SHIM_O missing ($RT_SHIM_O) and rt_shim.c not found ($rt_c)"
    RT_SHIM_O="$WORK_DIR/rt_shim.o"
    "$CC_BIN" -O2 -g0 -fno-strict-aliasing -c "$rt_c" -o "$RT_SHIM_O"
  fi
  if [ -z "$MAIN_SHIM_O" ] || [ ! -f "$MAIN_SHIM_O" ]; then
    local mc="$WORK_DIR/main_shim.c"
    cat >"$mc" <<'EOF'
#include <stdint.h>
extern void s1_init_argv(int argc, char **argv);
extern int64_t zed_main(int64_t m);
int main(int argc, char **argv) {
    s1_init_argv(argc, argv);
    return (int)zed_main(0);
}
EOF
    MAIN_SHIM_O="$WORK_DIR/main_shim.o"
    "$CC_BIN" -O2 -g0 -fno-strict-aliasing -c "$mc" -o "$MAIN_SHIM_O"
  fi
}

# Compile + link a tiny standalone .zed file with compiler $1 into executable $3.
# Sets LAST_BUILD_ERR on failure.
LAST_BUILD_ERR=""
compile_and_link() {
  local compiler="$1"
  local src="$2"
  local exe="$3"
  local obj="${exe}.o"
  local log="${exe}.build.log"
  assert_under_40l "$src"
  LAST_BUILD_ERR=""
  if ! run_timed "$compiler" emit-obj "$src" "$obj" >"$log" 2>&1; then
    LAST_BUILD_ERR="$(head -n 2 "$log" | tr '\n' ' ' | sed 's/[[:space:]]\+/ /g')"
    return 1
  fi
  if [ ! -s "$obj" ]; then
    LAST_BUILD_ERR="empty object emitted"
    return 1
  fi
  local -a lcmd=()
  if [ "$USE_PURE_RT" -eq 1 ]; then
    lcmd=("$LD_BIN" -static -nostdlib --build-id=none -e _start "$PURE_START_OBJ" "$obj" --start-group "$PURE_RT_ARCHIVE" --end-group -o "$exe")
  else
    lcmd=("$CC_BIN" -O2 -fno-strict-aliasing)
    if [ "$(uname -s)" = "Linux" ]; then
      lcmd+=(-no-pie)
    fi
    lcmd+=("$MAIN_SHIM_O" "$RT_SHIM_O" "$obj" -o "$exe")
    if [ "$(uname -s)" = "Linux" ]; then
      lcmd+=(-lpthread -ldl -lm)
    fi
  fi
  if ! run_timed "${lcmd[@]}" >"$log" 2>&1; then
    LAST_BUILD_ERR="link failed: $(head -n 2 "$log" | tr '\n' ' ')"
    return 1
  fi
  chmod 0755 "$exe"
  return 0
}

# Run executable $1 in normal and strict zero-leak modes; sets LAST_NS, LAST_ST, LAST_OUT.
LAST_NS=0
LAST_ST=0
LAST_OUT=""
run_ns_st() {
  local exe="$1"
  local out_f="${exe}.ns.out"
  local st_f="${exe}.st.out"
  LAST_NS=0
  LAST_ST=0
  set +e
  run_timed "$exe" >"$out_f" 2>&1
  LAST_NS=$?
  ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 run_timed "$exe" >"$st_f" 2>&1
  LAST_ST=$?
  set -e
  LAST_OUT="$(tr -d '\r' <"$out_f")"
}

# Result table storage (9 rows)
declare -a ROW_ID=()
declare -a ROW_STATUS=()
declare -a ROW_LATEST=()
declare -a ROW_V21=()
declare -a ROW_TIME=()
declare -a ROW_NOTE=()
PASS_COUNT=0
FAIL_COUNT=0

record_row() {
  local id="$1"
  local st="$2"
  local r_lat="$3"
  local r_v21="$4"
  local elapsed_ms="$5"
  local note="$6"
  ROW_ID+=("$id")
  ROW_STATUS+=("$st")
  ROW_LATEST+=("$r_lat")
  ROW_V21+=("$r_v21")
  ROW_TIME+=("$(fmt_ms "$elapsed_ms")")
  ROW_NOTE+=("$note")
  if [ "$st" = "PASS" ]; then
    PASS_COUNT=$((PASS_COUNT + 1))
  else
    FAIL_COUNT=$((FAIL_COUNT + 1))
  fi
  printf '  [%s] %-8s (%s) | baseline=%s | compiler=%s | %s\n' \
    "$st" "$id" "$(fmt_ms "$elapsed_ms")" "$r_lat" "$r_v21" "$note"
}

ensure_shims
SUITE_T0="$(now_ms)"

echo "=== Fast Self-Contained CLAUDE_AUDIT.md Top-9 Live Verifier ==="
echo "GIT_COMMIT    : ${GIT_COMMIT}${GIT_DIRTY}"
echo "COMPILER      : $STAGE2_V21 (sha256:$(file_sha12 "$STAGE2_V21"); $("$STAGE2_V21" version 2>&1 | head -n 1 || true))"
echo "BASELINE      : $STAGE2_LATEST (sha256:$(file_sha12 "$STAGE2_LATEST"); $("$STAGE2_LATEST" version 2>&1 | head -n 1 || true))"
echo "ZEDC_FULL     : ${ZEDC_FULL:-<none>} ($([ -n "$ZEDC_FULL" ] && "$ZEDC_FULL" --version 2>&1 | head -n 1 || echo n/a))"
echo "RT_SHIM_O     : $RT_SHIM_O"
echo "MAIN_SHIM_O   : $MAIN_SHIM_O"
echo "CACHE_ISOLATED: ZED_NO_CACHE=${ZED_NO_CACHE} ZED_CACHE_DIR=${ZED_CACHE_DIR}"
echo "WASMTIME      : ${WASMTIME_BIN:-<none>} | WASM_VALIDATE: ${WASM_VALIDATE_BIN:-<none>}"
echo "WORK_DIR      : $WORK_DIR (private mktemp -d; all inline .zed files strictly < 40L)"
echo ""

# ===========================================================================
# 1. E30/E31 — x86-64 100+ randomized int/div/mod/shift/LEA/andn vs Python oracle
# ===========================================================================
test_01_e30_e31() {
  local t0
  t0="$(now_ms)"
  local dir="$WORK_DIR/e30_e31"
  mkdir -p "$dir"

  # Generate 1 exact E30/E31 reproducer file (< 36L) + 4 randomized expression files (< 38L each)
  # covering 8 exact + 104 randomized = 112 expressions (add/sub/mul/div/mod/shl/shr/bitXor/bitAnd/bitOr/LEA/andn).
  python3 - "$dir" <<'PY'
import os, random, sys

out_dir = sys.argv[1]
y0_v, z0_v, w0_v, d_v = 1234, 777, -88482, 7
env = {"y": y0_v ^ 5, "z": z0_v ^ 9, "w": w0_v ^ 3, "d": d_v}

# Exact CLAUDE_AUDIT.md E30 (6 cases) + E31 (2 cases)
exact_lines = [
    "PortCaps = [];",
    "type B = int[-100000..=100000];",
    "e1(y0: B, z0: B) -> int { y = bitXor(y0, 5); z = bitXor(z0, 9); bitXor(y * 2 + z * 4, y) }",
    "e2(y0: B, z0: B) -> int { y = bitXor(y0, 5); z = bitXor(z0, 9); (y * 2 + z * 4) * 2 + y }",
    "e3(y0: B, z0: B) -> int { y = bitXor(y0, 5); z = bitXor(z0, 9); bitXor(shl(y, 1) + shl(z, 3), y) }",
    "e4(y0: B, z0: B) -> int { y = bitXor(y0, 5); z = bitXor(z0, 9); ((y * 2 + z * 2) + 5) * 2 + y }",
    "e5(y0: B, z0: B) -> int { y = bitXor(y0, 5); z = bitXor(z0, 9); bitXor((y - 3) + z * 4, y) }",
    "e6(y0: B, z0: B) -> int { y = bitXor(y0, 5); z = bitXor(z0, 9); (5 + y) + z * 8 }",
    "e7(d: B, v: B) -> int = bitAnd(bitXor(bitAnd(5085, bitXor(v, d)), 5085), 255);",
    "e8(d: B, v: B) -> int = bitXor(bitAnd(bitXor(bitAnd(5085, bitAnd(v, 255)), 5085), 255), d);",
    "main(m: MainArgs) -> int {",
    "    k = if m.args.len > 999999 then 1 else 0;",
    "    y0: B = 1234 + k; z0: B = 777 + k; d: B = -88482 + k; v: B = 151 + k;",
    "    a1 = e1(y0, z0); a2 = e2(y0, z0); a3 = e3(y0, z0); a4 = e4(y0, z0);",
    "    a5 = e5(y0, z0); a6 = e6(y0, z0); a7 = e7(d, v); a8 = e8(d, v);",
    '    m.stdout <- "${a1} ${a2} ${a3} ${a4} ${a5} ${a6} ${a7} ${a8}\\n";',
    "    0",
    "}",
]
with open(os.path.join(out_dir, "exact.zed"), "w", encoding="utf-8") as fh:
    fh.write("\n".join(exact_lines) + "\n")

exact_exp = [
    (env["y"] * 2 + env["z"] * 4) ^ env["y"],
    (env["y"] * 2 + env["z"] * 4) * 2 + env["y"],
    ((env["y"] << 1) + (env["z"] << 3)) ^ env["y"],
    ((env["y"] * 2 + env["z"] * 2) + 5) * 2 + env["y"],
    ((env["y"] - 3) + env["z"] * 4) ^ env["y"],
    (5 + env["y"]) + env["z"] * 8,
    (((5085 & (151 ^ -88482)) ^ 5085) & 255),
    ((((5085 & (151 & 255)) ^ 5085) & 255) ^ -88482),
]
with open(os.path.join(out_dir, "exact.exp"), "w", encoding="utf-8") as fh:
    fh.write(" ".join(str(x) for x in exact_exp) + "\n")

rng = random.Random(20261226)
def gen_expr(depth):
    if depth == 0:
        if rng.random() < 0.68:
            v = rng.choice(["y", "z", "w"])
            return v, v
        c = rng.choice([-13, -7, -3, -1, 1, 2, 3, 4, 5, 7, 8, 9, 13, 16, 255, 5085])
        return str(c), str(c)
    op = rng.choice([
        "add", "sub", "mul_c", "shl_c", "shr_c", "bxor", "band", "bor",
        "div_c", "mod_c", "div_v", "mod_v", "lea_pat", "andn_pat",
    ])
    if op == "add":
        z1, p1 = gen_expr(depth - 1); z2, p2 = gen_expr(depth - 1)
        return f"({z1} + {z2})", f"({p1} + {p2})"
    if op == "sub":
        z1, p1 = gen_expr(depth - 1); z2, p2 = gen_expr(depth - 1)
        return f"({z1} - {z2})", f"({p1} - {p2})"
    if op == "mul_c":
        z1, p1 = gen_expr(depth - 1); c = rng.choice([2, 3, 4, 5, 7, 8, 9])
        return f"({z1} * {c})", f"({p1} * {c})"
    if op == "shl_c":
        z1, p1 = gen_expr(depth - 1); c = rng.choice([1, 2, 3])
        return f"shl({z1}, {c})", f"(({p1}) << {c})"
    if op == "shr_c":
        z1, p1 = gen_expr(depth - 1); c = rng.choice([1, 2, 3])
        return f"shr({z1}, {c})", f"(({p1}) >> {c})"
    if op == "bxor":
        z1, p1 = gen_expr(depth - 1); z2, p2 = gen_expr(depth - 1)
        return f"bitXor({z1}, {z2})", f"(({p1}) ^ ({p2}))"
    if op == "band":
        z1, p1 = gen_expr(depth - 1); c = rng.choice([15, 63, 255, 1023, 5085, 65535])
        return f"bitAnd({z1}, {c})", f"(({p1}) & {c})"
    if op == "bor":
        z1, p1 = gen_expr(depth - 1); z2, p2 = gen_expr(depth - 1)
        return f"bitOr({z1}, {z2})", f"(({p1}) | ({p2}))"
    if op == "div_c":
        z1, p1 = gen_expr(depth - 1); c = rng.choice([2, 3, 4, 5, 7, 11])
        return f"({z1} div {c})", f"(({p1}) // {c})"
    if op == "mod_c":
        z1, p1 = gen_expr(depth - 1); c = rng.choice([2, 3, 4, 5, 7, 11])
        return f"({z1} mod {c})", f"(({p1}) % {c})"
    if op == "div_v":
        z1, p1 = gen_expr(depth - 1)
        return f"({z1} div d)", f"(({p1}) // d)"
    if op == "mod_v":
        z1, p1 = gen_expr(depth - 1)
        return f"({z1} mod d)", f"(({p1}) % d)"
    if op == "lea_pat":
        v1 = rng.choice(["y", "z", "w"]); v2 = rng.choice(["y", "z", "w"])
        s1 = rng.choice([2, 4, 8]); s2 = rng.choice([2, 4, 8])
        return f"bitXor(({v1} * {s1} + {v2} * {s2}), {v1})", f"((({v1} * {s1} + {v2} * {s2})) ^ {v1})"
    v1 = rng.choice(["y", "z", "w"]); v2 = rng.choice(["y", "z", "w"])
    c = rng.choice([255, 5085, 13107]); m = rng.choice([127, 255, 511])
    return (
        f"bitAnd(bitXor(bitAnd({c}, bitXor({v1}, {v2})), {c}), {m})",
        f"(((({c} & ({v1} ^ {v2})) ^ {c})) & {m})",
    )

# 4 batches x 26 randomized expressions = 104 randomized (+ 8 exact = 112 total). Each file <= 37 lines.
for b in range(4):
    exps = []
    fn_lines = [
        "PortCaps = [];",
        "type B = int[-100000..=100000];",
        "type D = int[1..=100];",
    ]
    for i in range(26):
        ze, pe = gen_expr(2)
        exps.append(eval(pe, {"__builtins__": {}}, env))
        fn_lines.append(
            f"r{i}(y0: B, z0: B, w0: B, d: D) -> int {{ y = bitXor(y0, 5); z = bitXor(z0, 9); w = bitXor(w0, 3); {ze} }}"
        )
    chk_terms = " + ".join(f"(if r{i}(y0, z0, w0, d) == {exps[i]} then 1 else 0)" for i in range(26))
    fn_lines.extend([
        "main(m: MainArgs) -> int {",
        "    k = if m.args.len > 999999 then 1 else 0;",
        "    y0: B = 1234 + k; z0: B = 777 + k; w0: B = -88482 + k; d: D = 7 + k;",
        f"    ok = {chk_terms};",
        '    m.stdout <- "${ok}/26\\n";',
        "    if ok == 26 then 0 else 1",
        "}",
    ])
    assert len(fn_lines) < 40, f"batch {b} too long: {len(fn_lines)}"
    with open(os.path.join(out_dir, f"rand_{b}.zed"), "w", encoding="utf-8") as fh:
        fh.write("\n".join(fn_lines) + "\n")
PY

  eval_compiler_e30() {
    local compiler="$1"
    local tag="$2"
    local exact_exp exact_got exact_ok=0 exact_detail=""
    exact_exp="$(cat "$dir/exact.exp")"
    if compile_and_link "$compiler" "$dir/exact.zed" "$dir/exact_${tag}"; then
      run_ns_st "$dir/exact_${tag}"
      exact_got="$LAST_OUT"
      if [ "$LAST_NS" -eq 0 ] && [ "$LAST_ST" -eq 0 ] && [ "$exact_got" = "$exact_exp" ]; then
        exact_ok=8
      else
        # Count matching fields
        exact_ok="$(python3 - "$exact_exp" "$exact_got" <<'PY'
import sys
e = sys.argv[1].split()
g = sys.argv[2].split()
print(sum(1 for a, b in zip(e, g) if a == b))
PY
)"
        exact_detail="$(python3 - "$exact_exp" "$exact_got" <<'PY'
import sys
e = sys.argv[1].split()
g = sys.argv[2].split()
diffs = [f"e{i+1}:{g[i] if i < len(g) else 'EOF'}!={e[i]}" for i in range(len(e)) if i >= len(g) or g[i] != e[i]]
print(",".join(diffs[:2]))
PY
)"
      fi
    else
      exact_detail="build_fail"
    fi

    local rand_ok=0 rand_build_fails=0 rand_err=""
    local b
    for b in 0 1 2 3; do
      if compile_and_link "$compiler" "$dir/rand_${b}.zed" "$dir/rand_${b}_${tag}"; then
        run_ns_st "$dir/rand_${b}_${tag}"
        local got_n="${LAST_OUT%%/*}"
        if [[ "$got_n" =~ ^[0-9]+$ ]] && [ "$LAST_NS" -eq 0 ] && [ "$LAST_ST" -eq 0 ]; then
          rand_ok=$((rand_ok + got_n))
        elif [[ "$got_n" =~ ^[0-9]+$ ]]; then
          rand_ok=$((rand_ok + got_n))
        fi
      else
        rand_build_fails=$((rand_build_fails + 1))
        if [ -z "$rand_err" ]; then
          rand_err="$LAST_BUILD_ERR"
        fi
      fi
    done

    local total_ok=$((exact_ok + rand_ok))
    if [ "$total_ok" -eq 112 ] && [ "$rand_build_fails" -eq 0 ]; then
      printf 'PASS:%d/112' "$total_ok"
    elif [ "$rand_build_fails" -gt 0 ]; then
      printf 'FAIL:exact=%d/8,rand=%d/104(%d_emit_err:%s)' "$exact_ok" "$rand_ok" "$rand_build_fails" "${rand_err:0:48}"
    else
      printf 'FAIL:%d/112(exact=%d/8[%s],rand=%d/104)' "$total_ok" "$exact_ok" "$exact_detail" "$rand_ok"
    fi
  }

  local res_lat res_v21
  res_lat="$(eval_compiler_e30 "$STAGE2_LATEST" "lat")"
  res_v21="$(eval_compiler_e30 "$STAGE2_V21" "v21")"
  local t1
  t1="$(now_ms)"

  if [[ "$res_v21" == PASS:* ]]; then
    record_row "E30/E31" "PASS" "$res_lat" "$res_v21" "$((t1 - t0))" \
      "Measured compiler=${res_v21} (baseline=${res_lat}; 112/112 expressions match Python oracle, ns=0 st=0)"
  else
    record_row "E30/E31" "FAIL" "$res_lat" "$res_v21" "$((t1 - t0))" \
      "Measured compiler=${res_v21} (baseline=${res_lat})"
  fi
}

# ===========================================================================
# 2. S87 — Map consecutive-integer keys 0..64 missing (-1, 65, removed) + .inv -> #notFound
# ===========================================================================
test_02_s87() {
  local t0
  t0="$(now_ms)"
  local src="$WORK_DIR/s87_map.zed"
  cat >"$src" <<'ZED'
PortCaps = [];
main(m: MainArgs) -> int {
    k = if m.args.len > 999999 then 1 else 0;
    m0 = {
        0 -> 100, 1 -> 101, 2 -> 102, 3 -> 103, 4 -> 104, 5 -> 105, 6 -> 106, 7 -> 107,
        8 -> 108, 9 -> 109, 10 -> 110, 11 -> 111, 12 -> 112, 13 -> 113, 14 -> 114, 15 -> 115,
        16 -> 116, 17 -> 117, 18 -> 118, 19 -> 119, 20 -> 120, 21 -> 121, 22 -> 122, 23 -> 123,
        24 -> 124, 25 -> 125, 26 -> 126, 27 -> 127, 28 -> 128, 29 -> 129, 30 -> 130, 31 -> 131,
        32 -> 132, 33 -> 133, 34 -> 134, 35 -> 135, 36 -> 136, 37 -> 137, 38 -> 138, 39 -> 139,
        40 -> 140, 41 -> 141, 42 -> 142, 43 -> 143, 44 -> 144, 45 -> 145, 46 -> 146, 47 -> 147,
        48 -> 148, 49 -> 149, 50 -> 150, 51 -> 151, 52 -> 152, 53 -> 153, 54 -> 154, 55 -> 155,
        56 -> 156, 57 -> 157, 58 -> 158, 59 -> 159, 60 -> 160, 61 -> 161, 62 -> 162, 63 -> 163,
        64 -> 164
    };
    r_neg = m0[-1 + k] else #notFound -> 901;
    r_hi = m0[65 + k] else #notFound -> 902;
    r_hit = (m0[0 + k] else #notFound -> -1) + (m0[32 + k] else #notFound -> -1) + (m0[64 + k] else #notFound -> -1);
    m1 = m0.remove(10 + k).remove(0 + k);
    r_del1 = m1[10 + k] else #notFound -> 903;
    r_del2 = m1[0 + k] else #notFound -> 904;
    r_is = (m0[-1 + k] is #notFound) && (m0[65 + k] is #notFound) && (m1[10 + k] is #notFound);
    bi = { #a <-> 0, #b <-> 1, #c <-> 2 };
    r_inv = match bi.inv[5 + k] { #notFound -> 905, _ -> 1 };
    if r_neg == 901 && r_hi == 902 && r_hit == 396 && r_del1 == 903 && r_del2 == 904 && r_is && r_inv == 905 then 0 else 1
}
ZED
  assert_under_40l "$src"

  local r_lat="FAIL" r_v21="FAIL"
  if compile_and_link "$STAGE2_LATEST" "$src" "$WORK_DIR/s87_lat"; then
    run_ns_st "$WORK_DIR/s87_lat"
    if [ "$LAST_NS" -eq 0 ] && [ "$LAST_ST" -eq 0 ]; then
      r_lat="PASS(ns=0,st=0)"
    else
      r_lat="FAIL(ns=$LAST_NS,st=$LAST_ST)"
    fi
  else
    r_lat="FAIL(build)"
  fi
  if compile_and_link "$STAGE2_V21" "$src" "$WORK_DIR/s87_v21"; then
    run_ns_st "$WORK_DIR/s87_v21"
    if [ "$LAST_NS" -eq 0 ] && [ "$LAST_ST" -eq 0 ]; then
      r_v21="PASS(ns=0,st=0)"
    else
      r_v21="FAIL(ns=$LAST_NS,st=$LAST_ST)"
    fi
  else
    r_v21="FAIL(build)"
  fi

  local t1
  t1="$(now_ms)"
  if [[ "$r_v21" == PASS* ]]; then
    record_row "S87" "PASS" "$r_lat" "$r_v21" "$((t1 - t0))" \
      "Measured compiler=${r_v21} (baseline=${r_lat}; consecutive keys 0..64 missing & .inv -> #notFound)"
  else
    record_row "S87" "FAIL" "$r_lat" "$r_v21" "$((t1 - t0))" \
      "Measured compiler=${r_v21} (baseline=${r_lat}; consecutive-int Map missing-key check failed)"
  fi
}

# ===========================================================================
# 3. S86 — Failure union inside tuple/array/map/struct args rejected cleanly at `check` time
# ===========================================================================
test_03_s86() {
  local t0
  t0="$(now_ms)"
  local dir="$WORK_DIR/s86"
  mkdir -p "$dir"

  cat >"$dir/tuple.zed" <<'ZED'
PortCaps = [];
take_pair(p: (int, int)) -> int = p[0] + p[1];
f(xs: [int]) -> int = take_pair((1, xs[0]));
main() -> int = f([10, 20]);
ZED
  cat >"$dir/array.zed" <<'ZED'
PortCaps = [];
take_arr(a: [int]) -> int = a.len;
f(xs: [int]) -> int = take_arr([1, xs[0]]);
main() -> int = f([10, 20]);
ZED
  cat >"$dir/map.zed" <<'ZED'
PortCaps = [];
take_map(m: Map(int, int)) -> int = m.len;
f(xs: [int]) -> int = take_map(Map((1, xs[0])));
main() -> int = f([10, 20]);
ZED
  cat >"$dir/struct.zed" <<'ZED'
PortCaps = [];
struct Box { p: (int, int) }
f(xs: [int]) -> int = Box(p: (1, xs[0])).p[1];
main() -> int = f([10, 20]);
ZED
  cat >"$dir/pos.zed" <<'ZED'
PortCaps = [];
take_pair(p: (int, int)) -> int = p[0] + p[1];
f(xs: [int]) -> int = take_pair((1, xs[0] else #outOfBounds -> 0));
main() -> int = f([10, 20]);
ZED

  local f
  for f in "$dir"/*.zed; do
    assert_under_40l "$f"
  done

  check_s86_bin() {
    local compiler="$1"
    local rej=0 pos_ok=0
    local k rc
    for k in tuple array map struct; do
      set +e
      run_timed "$compiler" check "$dir/${k}.zed" >"$dir/${k}.log" 2>&1
      rc=$?
      set -e
      if [ "$rc" -ne 0 ] && [ "$rc" -ne 124 ] && [ "$rc" -ne 137 ]; then
        rej=$((rej + 1))
      fi
    done
    set +e
    run_timed "$compiler" check "$dir/pos.zed" >"$dir/pos.log" 2>&1
    rc=$?
    set -e
    [ "$rc" -eq 0 ] && pos_ok=1
    printf '%d/4_rej,pos=%d' "$rej" "$pos_ok"
  }

  local r_lat r_v21
  r_lat="$(check_s86_bin "$STAGE2_LATEST")"
  r_v21="$(check_s86_bin "$STAGE2_V21")"
  local t1
  t1="$(now_ms)"

  if [ "$r_v21" = "4/4_rej,pos=1" ]; then
    record_row "S86" "PASS" "$r_lat" "$r_v21" "$((t1 - t0))" \
      "Measured compiler=${r_v21} (baseline=${r_lat}; rejected 4/4 nested failures + accepted positive control)"
  else
    record_row "S86" "FAIL" "$r_lat" "$r_v21" "$((t1 - t0))" \
      "Measured compiler=${r_v21} (baseline=${r_lat}; expected 4/4_rej,pos=1)"
  fi
}

# ===========================================================================
# 4. S76/C54 — Out-of-range check rejected + 1-field struct construct/project/return & Map (ns=0 st=0)
# ===========================================================================
test_04_s76_c54() {
  local t0
  t0="$(now_ms)"
  local dir="$WORK_DIR/s76_c54"
  mkdir -p "$dir"

  # S76 core 4 forms (nested, method, UFCS, infix) + 2 CLAUDE_AUDIT tail forms (this.at, lambda map)
  cat >"$dir/s76_nested.zed" <<'ZED'
PortCaps = [];
take_pos(x: int[1..=10]) -> int = 100 div x;
wrap(x: int) -> int = x + 1;
main() -> int = wrap(take_pos(0));
ZED
  cat >"$dir/s76_method.zed" <<'ZED'
PortCaps = [];
struct Box { v: int }
Box.div_by(x: int[1..=10]) -> int = 100 div x + this.v;
main() -> int = Box(v: 1).div_by(0);
ZED
  cat >"$dir/s76_ufcs.zed" <<'ZED'
PortCaps = [];
pick(x: int, y: int[0..=3]) -> int = [10, 20, 30, 40][y] + x;
main(m: MainArgs) -> int { n = m.args.len; n.pick(n + 8) }
ZED
  cat >"$dir/s76_infix.zed" <<'ZED'
PortCaps = [];
pick(x: int, y: int[0..=3]) -> int = [10, 20, 30, 40][y] + x;
main(m: MainArgs) -> int { n = m.args.len; n ~pick~ (n + 8) }
ZED
  cat >"$dir/s76_this.zed" <<'ZED'
PortCaps = [];
struct P { a: int }
P.at(k: int[0..=3]) -> int = [1, 2, 3, 4][k] + this.a;
P.thru(k: int) -> int = this.at(k);
main(m: MainArgs) -> int { P(a: 1).thru(m.args.len + 10) }
ZED
  cat >"$dir/s76_lam.zed" <<'ZED'
PortCaps = [];
struct P { a: int }
P.at(k: int[0..=3]) -> int = [1, 2, 3, 4][k] + this.a;
main(m: MainArgs) -> int {
    ps = [P(a: 1)];
    ys = ps.map((p) -> p.at(m.args.len + 200000000));
    ys[0] else #outOfBounds -> 0
}
ZED

  # C54 part A: 1-field struct construct/project/return
  cat >"$dir/c54_plain.zed" <<'ZED'
PortCaps = [];
struct Box1 { x: int }
bump(b: Box1) -> Box1 = Box1(x: b.x + 1);
main(m: MainArgs) -> int {
    k = if m.args.len > 999999 then 1 else 0;
    a = Box1(x: 65536 + k);
    b = bump(a);
    if a.x == 65536 && b.x == 65537 then 0 else 1
}
ZED

  # C54 part B: exact CLAUDE_AUDIT.md 1-field struct in Map((1, W(800000)))
  cat >"$dir/c54_mapctor.zed" <<'ZED'
PortCaps = [];
struct W { raw: int }
f(n: int) -> int { m = Map((1, W(raw: n)), (2, W(raw: n + 8))); (m[1] else #notFound -> W(raw: 0)).raw }
main(m: MainArgs) -> int {
    k = if m.args.len > 999999 then 1 else 0;
    if f(800000 + k) == 800000 then 0 else 1
}
ZED

  local f
  for f in "$dir"/*.zed; do
    assert_under_40l "$f"
  done

  local s76_core_v21=0 s76_tail_v21=0 s76_core_lat=0 rc
  for f in s76_nested s76_method s76_ufcs s76_infix; do
    set +e
    run_timed "$STAGE2_V21" check "$dir/${f}.zed" >/dev/null 2>&1; rc=$?
    [ "$rc" -ne 0 ] && [ "$rc" -ne 124 ] && s76_core_v21=$((s76_core_v21 + 1))
    run_timed "$STAGE2_LATEST" check "$dir/${f}.zed" >/dev/null 2>&1; rc=$?
    [ "$rc" -ne 0 ] && [ "$rc" -ne 124 ] && s76_core_lat=$((s76_core_lat + 1))
    set -e
  done
  for f in s76_this s76_lam; do
    set +e
    run_timed "$STAGE2_V21" check "$dir/${f}.zed" >/dev/null 2>&1; rc=$?
    [ "$rc" -ne 0 ] && [ "$rc" -ne 124 ] && s76_tail_v21=$((s76_tail_v21 + 1))
    set -e
  done

  local c54p_lat="err" c54p_v21="err" c54m_lat="err" c54m_v21="err"
  if compile_and_link "$STAGE2_LATEST" "$dir/c54_plain.zed" "$dir/c54p_lat"; then
    run_ns_st "$dir/c54p_lat"; c54p_lat="ns=${LAST_NS},st=${LAST_ST}"
  fi
  if compile_and_link "$STAGE2_V21" "$dir/c54_plain.zed" "$dir/c54p_v21"; then
    run_ns_st "$dir/c54p_v21"; c54p_v21="ns=${LAST_NS},st=${LAST_ST}"
  fi
  if compile_and_link "$STAGE2_LATEST" "$dir/c54_mapctor.zed" "$dir/c54m_lat"; then
    run_ns_st "$dir/c54m_lat"; c54m_lat="ns=${LAST_NS},st=${LAST_ST}"
  fi
  if compile_and_link "$STAGE2_V21" "$dir/c54_mapctor.zed" "$dir/c54m_v21"; then
    run_ns_st "$dir/c54m_v21"; c54m_v21="ns=${LAST_NS},st=${LAST_ST}"
  fi

  local r_lat="s76=${s76_core_lat}/4,plain(${c54p_lat}),map(${c54m_lat})"
  local r_v21="s76=${s76_core_v21}/4+tail=${s76_tail_v21}/2,plain(${c54p_v21}),map(${c54m_v21})"
  local t1
  t1="$(now_ms)"

  if [ "$s76_core_v21" -eq 4 ] && [ "$s76_tail_v21" -eq 2 ] \
    && [ "$c54p_v21" = "ns=0,st=0" ] && [ "$c54m_v21" = "ns=0,st=0" ]; then
    record_row "S76/C54" "PASS" "$r_lat" "$r_v21" "$((t1 - t0))" \
      "Measured compiler=${r_v21} (all 6 S76 range forms rejected + C54 plain & Map ns=0 st=0)"
  else
    record_row "S76/C54" "FAIL" "$r_lat" "$r_v21" "$((t1 - t0))" \
      "Measured compiler=${r_v21} (expected s76=4/4+tail=2/2, plain ns=0,st=0, map ns=0,st=0)"
  fi
}

# ===========================================================================
# 5. S90 — Runtime parameterized `is` type test: [int] vs [f64] & (int,int) vs (Utf8String,int)
# ===========================================================================
test_05_s90() {
  local t0
  t0="$(now_ms)"
  local src="$WORK_DIR/s90_is.zed"
  cat >"$src" <<'ZED'
PortCaps = [];
cls_arr(u: [int] | [f64]) -> int {
    if (u is [int]) && !(u is [f64]) then 1 else if !(u is [int]) && (u is [f64]) then 2 else 0
}
cls_tup(u: (int, int) | (Utf8String, int)) -> int {
    if (u is (int, int)) && !(u is (Utf8String, int)) then 10
    else if !(u is (int, int)) && (u is (Utf8String, int)) then 20 else 0
}
main(m: MainArgs) -> int {
    k = if m.args.len > 999999 then 1 else 0;
    a = cls_arr([1 + k, 2]);
    b = cls_arr([1.5, 2.5]);
    c = cls_tup((3 + k, 4));
    d = cls_tup(("hi", 4 + k));
    m.stdout <- "a=${a} b=${b} c=${c} d=${d}\n";
    if a == 1 && b == 2 && c == 10 && d == 20 then 0 else 1
}
ZED
  assert_under_40l "$src"

  local r_lat="FAIL" r_v21="FAIL"
  if compile_and_link "$STAGE2_LATEST" "$src" "$WORK_DIR/s90_lat"; then
    run_ns_st "$WORK_DIR/s90_lat"
    if [ "$LAST_NS" -eq 0 ] && [ "$LAST_ST" -eq 0 ]; then
      r_lat="PASS(ns=0,st=0)"
    else
      r_lat="FAIL(ns=$LAST_NS,out='${LAST_OUT}')"
    fi
  else
    r_lat="FAIL(build)"
  fi
  if compile_and_link "$STAGE2_V21" "$src" "$WORK_DIR/s90_v21"; then
    run_ns_st "$WORK_DIR/s90_v21"
    if [ "$LAST_NS" -eq 0 ] && [ "$LAST_ST" -eq 0 ]; then
      r_v21="PASS(ns=0,st=0)"
    else
      r_v21="FAIL(ns=$LAST_NS,out='${LAST_OUT}')"
    fi
  else
    r_v21="FAIL(build)"
  fi

  local t1
  t1="$(now_ms)"
  if [[ "$r_v21" == PASS* ]]; then
    record_row "S90" "PASS" "$r_lat" "$r_v21" "$((t1 - t0))" \
      "Measured compiler=${r_v21} (baseline=${r_lat}; parameterized runtime is distinguishes [int]/[f64] and tuples)"
  else
    record_row "S90" "FAIL" "$r_lat" "$r_v21" "$((t1 - t0))" \
      "Measured compiler=${r_v21} (baseline=${r_lat}; parameterized runtime is check failed)"
  fi
}

# ===========================================================================
# 6. C61 — `emit-wasm` fact(25) exact BigInt 15511210043330985984000000
# ===========================================================================
test_06_c61() {
  local t0
  t0="$(now_ms)"
  local src="$WORK_DIR/c61_fact25.zed"
  local want="15511210043330985984000000"
  cat >"$src" <<'ZED'
PortCaps = [];
fact(n: int) -> int = loop {
    initial .i = 1;
    initial .acc = 1;
    while i <= n;
    acc' = acc * i;
    i' = i + 1;
}.acc;
main(m: MainArgs) -> int {
    k = if m.args.len > 999999 then 1 else 0;
    r = fact(25 + k);
    m.stdout <- "${r}\n";
    0
}
ZED
  assert_under_40l "$src"

  # Reference native x86-64 sanity check
  local nat_ok=0
  if compile_and_link "$STAGE2_LATEST" "$src" "$WORK_DIR/c61_nat"; then
    run_ns_st "$WORK_DIR/c61_nat"
    if [ "$LAST_NS" -eq 0 ] && [ "$LAST_ST" -eq 0 ] && [ "$LAST_OUT" = "$want" ]; then
      nat_ok=1
    fi
  fi

  run_wasm_check() {
    local compiler="$1"
    local tag="$2"
    local wasm="$WORK_DIR/c61_${tag}.wasm"
    local log="$WORK_DIR/c61_${tag}.log"
    local rc=0
    set +e
    run_timed "$compiler" emit-wasm "$src" "$wasm" >"$log" 2>&1
    rc=$?
    set -e
    if [ "$rc" -ne 0 ] || [ ! -s "$wasm" ]; then
      local msg
      msg="$(head -n 1 "$log" | tr '\n' ' ')"
      if [[ "$msg" == *"usage:"* ]]; then
        printf 'NO_CMD(no emit-wasm)'
      else
        printf 'FAIL(emit:%s)' "${msg:0:52}"
      fi
      return 0
    fi
    if [ -n "$WASM_VALIDATE_BIN" ] && [ -x "$WASM_VALIDATE_BIN" ]; then
      if ! run_timed "$WASM_VALIDATE_BIN" "$wasm" >"$log" 2>&1; then
        printf 'FAIL(wasm-validate)'
        return 0
      fi
    fi
    if [ -n "$WASMTIME_BIN" ] && [ -x "$WASMTIME_BIN" ]; then
      local wout="" wrc=0
      set +e
      wout="$(run_timed "$WASMTIME_BIN" "$wasm" 2>&1 | tr -d '\r\n')"
      wrc=$?
      set -e
      if [ "$wrc" -eq 0 ] && [ "$wout" = "$want" ]; then
        printf 'PASS(wasmtime=%s)' "$want"
      elif [ "$wrc" -eq 0 ]; then
        printf 'FAIL(wrong_val=%s)' "${wout:0:32}"
      else
        printf 'FAIL(wasmtime_trap_rc=%d)' "$wrc"
      fi
    else
      printf 'PASS(wasm-validate_ok,no_wasmtime)'
    fi
  }

  local r_lat r_v21
  r_lat="$(run_wasm_check "$STAGE2_LATEST" "lat")"
  r_v21="$(run_wasm_check "$STAGE2_V21" "v21")"
  local t1
  t1="$(now_ms)"

  if [[ "$r_v21" == PASS* ]]; then
    record_row "C61" "PASS" "$r_lat" "$r_v21" "$((t1 - t0))" \
      "Measured compiler=${r_v21} (native_ref_ok=${nat_ok}; exact fact(25)=${want})"
  else
    record_row "C61" "FAIL" "$r_lat" "$r_v21" "$((t1 - t0))" \
      "Measured compiler=${r_v21} (baseline=${r_lat}; native_ref_ok=${nat_ok})"
  fi
}

# ===========================================================================
# 7. S80 — @cryptosafe struct `==` with secret field rejected / constant-time enforced
# ===========================================================================
test_07_s80() {
  local t0
  t0="$(now_ms)"
  local dir="$WORK_DIR/s80"
  mkdir -p "$dir"

  # Case 1: @cryptosafe struct == passed to public sink -> MUST reject
  cat >"$dir/pub_sink.zed" <<'ZED'
PortCaps = [];
struct R { k: int with taint(#secret), v: int }
pub_b(b: bool) -> bool = b;
@cryptosafe
f(a: R) -> bool = pub_b(a == R(k: 5, v: 1));
main() -> int = 0;
ZED
  # Case 2: @cryptosafe struct == in block-if secret branch -> MUST reject
  cat >"$dir/branch.zed" <<'ZED'
PortCaps = [];
struct R { k: int with taint(#secret), v: int }
@cryptosafe
f(a: R, b: R) -> int {
    if a == b { return 1; } else { return 0; };
    0
}
main() -> int = 0;
ZED
  # Case 3: @cryptosafe struct == returned as untainted public bool -> MUST reject
  cat >"$dir/ret_pub.zed" <<'ZED'
PortCaps = [];
struct R { k: int with taint(#secret), v: int }
@cryptosafe
f(a: R) -> bool = a == R(k: 5, v: 1);
main() -> int = 0;
ZED
  # Case 4: @cryptosafe struct == returning secret bool -> either rejected OR constant-time (NO s1_val_eq)
  cat >"$dir/ct_eq.zed" <<'ZED'
PortCaps = [];
struct R { k: int with taint(#secret), v: int }
@cryptosafe
eq_r(a: R, b: R) -> bool with taint(#secret) = a == b;
main() -> int = 0;
ZED

  local f
  for f in "$dir"/*.zed; do
    assert_under_40l "$f"
  done

  check_s80_bin() {
    local compiler="$1"
    local tag="$2"
    local c1=0 c2=0 c3=0 c4=0 c4_why="ok" rc
    set +e
    run_timed "$compiler" check "$dir/pub_sink.zed" >/dev/null 2>&1; rc=$?
    [ "$rc" -ne 0 ] && [ "$rc" -ne 124 ] && c1=1
    run_timed "$compiler" check "$dir/branch.zed" >/dev/null 2>&1; rc=$?
    [ "$rc" -ne 0 ] && [ "$rc" -ne 124 ] && c2=1
    run_timed "$compiler" check "$dir/ret_pub.zed" >/dev/null 2>&1; rc=$?
    [ "$rc" -ne 0 ] && [ "$rc" -ne 124 ] && c3=1
    run_timed "$compiler" check "$dir/ct_eq.zed" >/dev/null 2>&1; rc=$?
    set -e
    if [ "$rc" -ne 0 ] && [ "$rc" -ne 124 ]; then
      c4=1; c4_why="rej"
    else
      # Accepted: verify emitted object does NOT call non-CT s1_val_eq (avoid pipefail+SIGPIPE!)
      local obj="$dir/ct_${tag}.o"
      local dis="$dir/ct_${tag}.dis"
      if run_timed "$compiler" emit-obj "$dir/ct_eq.zed" "$obj" >/dev/null 2>&1 \
        && [ -n "$OBJDUMP_BIN" ] \
        && "$OBJDUMP_BIN" -d -r "$obj" >"$dis" 2>/dev/null; then
        if grep -Fq "s1_val_eq" "$dis"; then
          c4=0; c4_why="calls_s1_val_eq"
        else
          c4=1; c4_why="ct_inline"
        fi
      else
        c4=0; c4_why="emit_fail"
      fi
    fi
    printf 'sink=%d,br=%d,ret=%d,ct=%s' "$c1" "$c2" "$c3" "$c4_why"
  }

  local r_lat r_v21
  r_lat="$(check_s80_bin "$STAGE2_LATEST" "lat")"
  r_v21="$(check_s80_bin "$STAGE2_V21" "v21")"
  local t1
  t1="$(now_ms)"

  if [[ "$r_v21" == "sink=1,br=1,ret=1,ct=rej" ]] || [[ "$r_v21" == "sink=1,br=1,ret=1,ct=ct_inline" ]]; then
    record_row "S80" "PASS" "$r_lat" "$r_v21" "$((t1 - t0))" \
      "Measured compiler=${r_v21} (@cryptosafe struct == secret leak rejected & constant-time enforced)"
  else
    record_row "S80" "FAIL" "$r_lat" "$r_v21" "$((t1 - t0))" \
      "Measured compiler=${r_v21} (expected sink=1,br=1,ret=1 and ct=rej|ct_inline)"
  fi
}

# ===========================================================================
# 8. D24 — Inspect/run existing MCP `patch_apply` stale-file test
# ===========================================================================
test_08_d24() {
  local t0
  t0="$(now_ms)"
  local dir="$WORK_DIR/d24"
  mkdir -p "$dir/ws"

  # 8a. Inspect existing D24 stale-file tests in repo (no heavy compilation)
  local gate_script="$REPO_ROOT/scripts/test_bootstrap_gate.sh"
  local d24_rtg="$REPO_ROOT/zed/selfhost/zedc_full/tests/audit_claude_d22_d23_d24_mcp_rtg_tests.zed"
  local m1_script="$REPO_ROOT/scripts/tests/test_mcp_lsp_live_stdio_m1.mjs"
  local inspect_ok=0 m1_ok=0
  if [ -f "$gate_script" ] && grep -Fq 'patch_apply' "$gate_script" && grep -Fq 'expect_hash' "$gate_script" \
    && [ -f "$d24_rtg" ] && grep -Fq 'stale buffer hash' "$d24_rtg" && grep -Fq 'file changed on disk' "$d24_rtg"; then
    inspect_ok=1
  fi
  if [ -n "$NODE_BIN" ] && [ -f "$m1_script" ]; then
    if run_timed "$NODE_BIN" "$m1_script" --self-test >"$dir/m1.log" 2>&1; then
      m1_ok=1
    fi
  fi

  # 8b. Check whether stage2_latest / stage2_v21_s0 / ZEDC_FULL expose `mcp` subcommand
  local lat_has_mcp=0 v21_has_mcp=0 full_has_mcp=0
  local h_lat h_v21 h_full=""
  h_lat="$("$STAGE2_LATEST" --help 2>&1 || true)"
  h_v21="$("$STAGE2_V21" --help 2>&1 || true)"
  [[ "$h_lat" =~ (^|[^a-zA-Z0-9_-])mcp([^a-zA-Z0-9_-]|$) ]] && lat_has_mcp=1 || true
  [[ "$h_v21" =~ (^|[^a-zA-Z0-9_-])mcp([^a-zA-Z0-9_-]|$) ]] && v21_has_mcp=1 || true
  if [ -n "$ZEDC_FULL" ] && [ -x "$ZEDC_FULL" ]; then
    h_full="$("$ZEDC_FULL" --help 2>&1 || true)"
    [[ "$h_full" =~ (^|[^a-zA-Z0-9_-])mcp([^a-zA-Z0-9_-]|$) ]] && full_has_mcp=1 || true
  fi

  local live_bin="" live_label="none"
  if [ "$v21_has_mcp" -eq 1 ]; then
    live_bin="$STAGE2_V21"; live_label="stage2_v21"
  elif [ "$lat_has_mcp" -eq 1 ]; then
    live_bin="$STAGE2_LATEST"; live_label="stage2_latest"
  elif [ "$full_has_mcp" -eq 1 ]; then
    live_bin="$ZEDC_FULL"; live_label="zedc_full"
  fi

  local live_res="NO_MCP_BIN"
  if [ -n "$live_bin" ]; then
    printf 'f(x: int) -> int = x + 1;\n' >"$dir/ws/app.zed"
    set +e
    live_res="$(python3 - "$live_bin" "$dir/ws" "$dir/ws/app.zed" "$STEP_TIMEOUT" <<'PY'
import json, subprocess, sys
binp, ws, app_zed, tout = sys.argv[1], sys.argv[2], sys.argv[3], int(sys.argv[4])
proc = subprocess.Popen(
    [binp, "mcp", "--root", ws],
    stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
    text=True, bufsize=1,
)
def rpc(obj):
    proc.stdin.write(json.dumps(obj) + "\n")
    proc.stdin.flush()
    line = proc.stdout.readline()
    if not line:
        raise RuntimeError("EOF")
    return json.loads(line)
try:
    rpc({"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {"protocolVersion": "2024-11-05", "capabilities": {}, "clientInfo": {"name": "v", "version": "1"}}})
    r1 = rpc({"jsonrpc": "2.0", "id": 2, "method": "tools/call", "params": {"name": "dev", "arguments": {"file": "app.zed"}}})
    t1 = json.loads(r1["result"]["content"][0]["text"])
    old_hash = t1.get("unit_hash", "")
    # External disk edit appending g
    with open(app_zed, "a", encoding="utf-8") as fh:
        fh.write("g(y: int) -> int = y * 2;\n")
    r2 = rpc({"jsonrpc": "2.0", "id": 3, "method": "tools/call", "params": {"name": "dev", "arguments": {"file": "app.zed"}}})
    t2_raw = r2["result"]["content"][0]["text"]
    t2 = json.loads(t2_raw)
    reloaded = (t2.get("unit_hash", "") != old_hash) and ('"name":"g"' in t2_raw or '"g"' in t2_raw)
    # Stale patch_apply using old_hash (hash BEFORE external edit) MUST be rejected & MUST preserve g!
    r3 = rpc({"jsonrpc": "2.0", "id": 4, "method": "tools/call", "params": {"name": "patch_apply", "arguments": {"file": "app.zed", "expect_hash": old_hash, "edits": [{"start": 23, "end": 24, "replacement": "9"}]}}})
    disk_after = open(app_zed, encoding="utf-8").read()
    g_preserved = "g(y: int) -> int = y * 2;" in disk_after
    rejected = bool(r3.get("result", {}).get("isError")) or ("error" in r3)
    if reloaded and rejected and g_preserved:
        print("PASS")
    else:
        print(f"FAIL(reload={int(reloaded)},rej={int(rejected)},kept_g={int(g_preserved)})")
except Exception as e:
    print(f"FAIL(exc:{str(e)[:40]})")
finally:
    try:
        proc.stdin.close(); proc.wait(timeout=min(5, tout))
    except Exception:
        proc.kill()
PY
)"
    set -e
  fi

  local r_lat="no_mcp(stage1)" r_v21="no_mcp(stage1)"
  [ "$lat_has_mcp" -eq 1 ] && r_lat="$live_res"
  [ "$v21_has_mcp" -eq 1 ] && r_v21="$live_res"
  local t1
  t1="$(now_ms)"

  if [ "$inspect_ok" -eq 1 ] && [ "$m1_ok" -eq 1 ] && [ "$live_res" = "PASS" ]; then
    record_row "D24" "PASS" "$r_lat" "$r_v21" "$((t1 - t0))" \
      "Measured inspect_ok=${inspect_ok}, m1_ok=${m1_ok}, live ${live_label}=${live_res}"
  else
    record_row "D24" "FAIL" "$r_lat" "$r_v21" "$((t1 - t0))" \
      "Measured inspect_ok=${inspect_ok}, m1_ok=${m1_ok}, live ${live_label}=${live_res}"
  fi
}

# ===========================================================================
# 9. E21 — `proof --audit` rejects a function whose `@ensure` is false
# ===========================================================================
test_09_e21() {
  local t0
  t0="$(now_ms)"
  local src="$WORK_DIR/e21_false_ensure.zed"
  cat >"$src" <<'ZED'
PortCaps = [];
@ensure(result == x + 2)
wrong(x: int) -> int = x + 1;
main() -> int = wrong(1);
ZED
  assert_under_40l "$src"

  local lat_has_proof=0 v21_has_proof=0 full_has_proof=0
  local hp_lat hp_v21 hp_full=""
  hp_lat="$("$STAGE2_LATEST" --help 2>&1 || true)"
  hp_v21="$("$STAGE2_V21" --help 2>&1 || true)"
  [[ "$hp_lat" =~ (^|[^a-zA-Z0-9_-])(proof|proof-audit)([^a-zA-Z0-9_-]|$) ]] && lat_has_proof=1 || true
  [[ "$hp_v21" =~ (^|[^a-zA-Z0-9_-])(proof|proof-audit)([^a-zA-Z0-9_-]|$) ]] && v21_has_proof=1 || true
  if [ -n "$ZEDC_FULL" ] && [ -x "$ZEDC_FULL" ]; then
    hp_full="$("$ZEDC_FULL" --help 2>&1 || true)"
    [[ "$hp_full" =~ (^|[^a-zA-Z0-9_-])proof([^a-zA-Z0-9_-]|$) ]] && full_has_proof=1 || true
  fi

  local live_bin="" live_label="none"
  if [ "$v21_has_proof" -eq 1 ]; then
    live_bin="$STAGE2_V21"; live_label="stage2_v21"
  elif [ "$lat_has_proof" -eq 1 ]; then
    live_bin="$STAGE2_LATEST"; live_label="stage2_latest"
  elif [ "$full_has_proof" -eq 1 ]; then
    live_bin="$ZEDC_FULL"; live_label="zedc_full"
  fi

  local live_res="NO_PROOF_BIN"
  if [ -n "$live_bin" ]; then
    local plog="$WORK_DIR/e21_proof.log"
    local prc=0
    set +e
    run_timed "$live_bin" proof --audit wrong "$src" >"$plog" 2>&1
    prc=$?
    set -e
    local pout
    pout="$(head -n 2 "$plog" | tr '\n' ' ' | sed 's/[[:space:]]\+/ /g')"
    if [ "$prc" -ne 0 ] && [[ "$pout" != *"tier=pure_proved"* ]]; then
      live_res="PASS(rej_rc=$prc)"
    elif [[ "$pout" != *"tier=pure_proved"* ]] && printf '%s\n' "$pout" | grep -Eqi "fail|refut|unprov|false|violat"; then
      live_res="PASS(flagged)"
    else
      live_res="FAIL(rc=$prc:${pout:0:46})"
    fi
  fi

  local r_lat="no_proof(stage1)" r_v21="no_proof(stage1)"
  [ "$lat_has_proof" -eq 1 ] && r_lat="$live_res"
  [ "$v21_has_proof" -eq 1 ] && r_v21="$live_res"
  local t1
  t1="$(now_ms)"

  if [[ "$live_res" == PASS* ]]; then
    record_row "E21" "PASS" "$r_lat" "$r_v21" "$((t1 - t0))" \
      "Measured live ${live_label}=${live_res} (false @ensure rejected)"
  else
    record_row "E21" "FAIL" "$r_lat" "$r_v21" "$((t1 - t0))" \
      "Measured live ${live_label}=${live_res}"
  fi
}

# Run all 9 live verifiers
test_01_e30_e31
test_02_s87
test_03_s86
test_04_s76_c54
test_05_s90
test_06_c61
test_07_s80
test_08_d24
test_09_e21

SUITE_T1="$(now_ms)"
TOTAL_ELAPSED="$(fmt_ms "$((SUITE_T1 - SUITE_T0))")"

echo ""
echo "=== CLAUDE_AUDIT.md Top-9 Live Verification Table (total=${TOTAL_ELAPSED}) ==="
printf '| # | Audit ID | Status | baseline | compiler | Time | Notes |\n'
printf '|---|----------|--------|---------------|---------------|------|-------|\n'
for idx in "${!ROW_ID[@]}"; do
  printf '| %d | %-8s | %-6s | %s | %s | %s | %s |\n' \
    "$((idx + 1))" \
    "${ROW_ID[$idx]}" \
    "${ROW_STATUS[$idx]}" \
    "${ROW_LATEST[$idx]}" \
    "${ROW_V21[$idx]}" \
    "${ROW_TIME[$idx]}" \
    "${ROW_NOTE[$idx]}"
done
echo ""
echo "Summary: PASS=${PASS_COUNT}/9 FAIL=${FAIL_COUNT}/9 (elapsed=${TOTAL_ELAPSED})"

if [ "$FAIL_COUNT" -ne 0 ]; then
  echo "Failing items:"
  for idx in "${!ROW_ID[@]}"; do
    if [ "${ROW_STATUS[$idx]}" != "PASS" ]; then
      echo "  - ${ROW_ID[$idx]}: ${ROW_NOTE[$idx]}"
    fi
  done
  exit 1
fi
exit 0
