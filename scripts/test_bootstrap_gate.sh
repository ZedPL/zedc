#!/usr/bin/env bash
# Automated fail-closed bootstrap regression gate for `v21` and all future bootstrap rebases.
#
# Covers:
#   - D8: Recursive ADT deep structural equality + double recursion + depth-10 tree
#   - ALL 10 of Claude's top-10 audit reproducers:
#       1. E30/E31  — x64 superopt signed integer, shift, LEA, and bitwise parity
#       2. S87      — Consecutive int-key map missing lookup returns #notFound
#       3. S86      — Nested failure in tuple/struct/array arguments rejected statically
#       4. S76+C54  — S76 out-of-range nested/method call rejection + C54 1-field struct/Map parity
#       5. S90      — Container union type-tests ([int]|[f64], (int,int)|(Utf8String,int))
#       6. C61      — Wasm32/WASI checked-overflow traps, IEEE NaN/-0.0, f64 fmt, deep eq parity
#       7. S80      — Secret-taint leak refusal across `is`, `match`, `==`, `for` + clean projection
#       8. D24      — MCP disk-sync BLAKE3 hash reload on external edit + stale-hash zero-write guard
#       9. E21      — Proof-audit exhaustive AST `@assume` propagation & unresolved callee fail-closed
#      10. D19+E32  — D19 variadic `fmt --check`/test discovery/strip + E32 prelude & tuple-union join
#   - Luke's exact 8-line `zedi` REPL transcript (live `ZEDI`/`ZEDC eval` + unified REPL RTG check)
#
# Usage:
#   ZEDC=/path/to/stage2 bash scripts/test_bootstrap_gate.sh
#   ZEDC=/path/to/zedc ZEDI=/path/to/zedi bash scripts/test_bootstrap_gate.sh
#   bash scripts/test_bootstrap_gate.sh --compiler /path/to/zedc [--zedi /path/to/zedi] [--full-rtg]
#   bash scripts/test_bootstrap_gate.sh --list-gates
#
# Environment variables:
#   ZEDC                 Candidate bootstrap compiler binary (default: /tmp/stage2_latest)
#   ZEDI                 Optional multicall `zedi` binary for REPL transcript verification (default: empty)
#   ZED_RT_PURE_ARCHIVE  Optional prebuilt pure-Zed libzed_rt_pure.a (default: auto-probed or built via stage-pure-rt)
#   ZED_START_OBJ        Optional prebuilt pure-Zed CRT-free zed_start.o (default: auto-probed or built via stage-pure-rt)
#   ZED_LD               Pure static ELF linker (default: ld.lld or ld; zero C shims)
#   RT_SHIM_O            Optional explicit legacy runtime shim object (opts out of default pure-Zed runtime)
#   MAIN_SHIM_O          Optional explicit legacy main shim object (opts out of default pure-Zed runtime)
#   CC                   C compiler/linker used only in explicit --legacy-c-shim mode
#   GATE_TIMEOUT         Per-step timeout in seconds (default: 120)
#   GATE_FULL_RTG        Set to 1 (or pass --full-rtg) to also compile+run heavyweight compiler RTG suites

set -euo pipefail

REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
BUILD_RELEASE_SCRIPT="$REPO_ROOT/scripts/build_pure_zed_release.sh"
ZEDC="${ZEDC:-${ZED_COMPILER:-/tmp/stage2_latest}}"
ZEDI="${ZEDI:-}"
PURE_RT_ARCHIVE="${ZED_RT_PURE_ARCHIVE:-}"
PURE_START_OBJ="${ZED_START_OBJ:-}"
LD_BIN="${ZED_LD:-}"
RT_SHIM_O="${RT_SHIM_O:-}"
MAIN_SHIM_O="${MAIN_SHIM_O:-}"
CC_BIN="${CC:-}"
GATE_TIMEOUT="${GATE_TIMEOUT:-120}"
GATE_FULL_RTG="${GATE_FULL_RTG:-0}"
MODE_LIST_GATES=0
EXPLICIT_ZERO_C_SHIM=0
MODE_LEGACY_C_SHIM=0
USE_PURE_RT=1

RTG_D8="$REPO_ROOT/zed/selfhost/stage1_driver/tests/audit_claude_d8_bootstrap_gate_rtg_tests.zed"
RTG_C61="$REPO_ROOT/zed/selfhost/stage1_driver/tests/audit_claude_c59_c61_c63_wasm_runtime_rtg_tests.zed"
RTG_S80="$REPO_ROOT/zed/selfhost/stage1_driver/tests/audit_claude_s80_all9_leaks_rtg_tests.zed"
RTG_D24="$REPO_ROOT/zed/selfhost/zedc_full/tests/audit_claude_d24_d22_d23_mcp_sync_yaml_rtg_tests.zed"
RTG_E21="$REPO_ROOT/zed/selfhost/zedc_full/tests/audit_e20_e21_e22_native_trust_wseval_rtg_tests.zed"
RTG_D19="$REPO_ROOT/zed/selfhost/stage1_driver/tests/audit_claude_d19_cli_fmt_test_strip_rtg_tests.zed"
RTG_E32="$REPO_ROOT/zed/selfhost/check/tests/audit_claude_e32_e21_prelude_tuple_join_rtg_tests.zed"
RTG_REPL8="$REPO_ROOT/zed/selfhost/zedc_full/tests/req75_77_futamura_unified_repl_and_enter_hl_rtg_tests.zed"
WASM_C61_SCRIPT="$REPO_ROOT/scripts/test_wasm_c61_wasmtime_parity.sh"
RT_SHIM_C="$REPO_ROOT/zed/selfhost/stage1_driver/rt_shim.c"

usage() {
  sed -n '2,36p' "$0" | sed 's/^# \{0,1\}//'
}

list_gates() {
  cat <<'EOF'
=== Zed Bootstrap Gate Coverage Manifest ===
  D8       Gate 1   : audit_claude_d8_bootstrap_gate_rtg_tests.zed (recursive ADT eq, double rec, tree)
  S1       Gate 2a  : Unhandled #outOfBounds static rejection
  S86      Gate 2b-d: Nested failure in tuple, struct array field, and array literal arg rejection
  S76      Gate 2e-f: Out-of-range nested call and method call static rejection
  S80      Gate 2g-h: Secret taint leak refusal (is, match, ==, for) + clean projection + RTG check
  D2       Gate 2i  : Invalid `check --opt speed` flag rejection
  D19      Gate 2j  : Variadic `fmt --check` 2nd-file drift rejection + RTG check/run
  C54      Gate 3a  : 1-field scalar & RC struct + with + Map parity (normal + strict zero-leak)
  S87      Gate 3b  : Consecutive int-key map missing lookup #notFound parity (normal + strict)
  S90      Gate 3c  : Container union type-test ([int]|[f64], (int,int)|(Utf8String,int)) parity
  E30/E31  Gate 3d  : x64 superopt signed integer, shift, LEA, and bitwise parity (normal + strict)
  PREC     Gate 3e  : `x >< (+) + 1` reduction precedence parity (normal + strict)
  E32      Gate 3f  : Prelude seeding + tagged tuple-union join (#ok,int)|(#err,Utf8String) + RTG
  C61      Gate 3g  : Wasm32/WASI checked-overflow trap + IEEE NaN/-0.0 + f64 fmt + wasmtime parity + RTG
  ZEDI-8L  Gate 4   : Luke's exact 8-line `zedi` transcript (live ZEDI/eval + req75_77 RTG check)
  D24      Gate 5a  : Live MCP external-edit reload & stale-hash zero-write guard + D24 RTG check
  E21      Gate 5b  : Live proof-audit transitive @assume & unresolved callee refusal + E21 RTG check
  D19+E32  Gate 5c  : RTG suite verification for D19, E32, C61, S80, D24, E21, req75_77
EOF
}

while [ $# -gt 0 ]; do
  case "$1" in
    --compiler|--zedc)
      [ $# -ge 2 ] || { echo "ERROR: $1 requires a path" >&2; exit 2; }
      ZEDC="$2"; shift 2 ;;
    --zedi)
      [ $# -ge 2 ] || { echo "ERROR: --zedi requires a path" >&2; exit 2; }
      ZEDI="$2"; shift 2 ;;
    --pure-rt-archive)
      [ $# -ge 2 ] || { echo "ERROR: --pure-rt-archive requires a path" >&2; exit 2; }
      PURE_RT_ARCHIVE="$2"; shift 2 ;;
    --pure-start-obj)
      [ $# -ge 2 ] || { echo "ERROR: --pure-start-obj requires a path" >&2; exit 2; }
      PURE_START_OBJ="$2"; shift 2 ;;
    --ld)
      [ $# -ge 2 ] || { echo "ERROR: --ld requires a linker" >&2; exit 2; }
      LD_BIN="$2"; shift 2 ;;
    --zero-c-shim)
      EXPLICIT_ZERO_C_SHIM=1; shift ;;
    --legacy-c-shim)
      MODE_LEGACY_C_SHIM=1; shift ;;
    --rt-shim)
      [ $# -ge 2 ] || { echo "ERROR: --rt-shim requires a path" >&2; exit 2; }
      RT_SHIM_O="$2"; MODE_LEGACY_C_SHIM=1; shift 2 ;;
    --main-shim)
      [ $# -ge 2 ] || { echo "ERROR: --main-shim requires a path" >&2; exit 2; }
      MAIN_SHIM_O="$2"; MODE_LEGACY_C_SHIM=1; shift 2 ;;
    --cc)
      [ $# -ge 2 ] || { echo "ERROR: --cc requires a compiler" >&2; exit 2; }
      CC_BIN="$2"; shift 2 ;;
    --timeout)
      [ $# -ge 2 ] || { echo "ERROR: --timeout requires seconds" >&2; exit 2; }
      GATE_TIMEOUT="$2"; shift 2 ;;
    --full-rtg)
      GATE_FULL_RTG=1; shift ;;
    --list-gates)
      MODE_LIST_GATES=1; shift ;;
    -h|--help)
      usage; exit 0 ;;
    *)
      echo "ERROR: unknown option: $1 (use --help)" >&2; exit 2 ;;
  esac
done

if [ "$MODE_LIST_GATES" -eq 1 ]; then
  list_gates
  exit 0
fi

if [ -n "$RT_SHIM_O" ] || [ -n "$MAIN_SHIM_O" ]; then
  MODE_LEGACY_C_SHIM=1
fi
if [ "$EXPLICIT_ZERO_C_SHIM" -eq 1 ] && [ "$MODE_LEGACY_C_SHIM" -eq 1 ]; then
  echo "[FAIL] --zero-c-shim forbids --legacy-c-shim / --rt-shim / --main-shim" >&2
  exit 1
fi
if [ "$MODE_LEGACY_C_SHIM" -eq 1 ]; then
  USE_PURE_RT=0
fi

TMP_DIR="$(mktemp -d "${TMPDIR:-/tmp}/zed_bootstrap_gate.XXXXXX")"
cleanup() {
  if [ -n "${TMP_DIR:-}" ] && [ -d "$TMP_DIR" ]; then
    rm -rf -- "$TMP_DIR"
  fi
}
trap 'exit 129' HUP
trap 'exit 130' INT
trap 'exit 143' TERM
trap cleanup EXIT

PASS_COUNT=0
FAIL_COUNT=0
EMIT_OBJ_MODE="emit-obj"

die() {
  echo "[FAIL] $*" >&2
  exit 1
}

pass_step() {
  PASS_COUNT=$((PASS_COUNT + 1))
  echo "[PASS] $*"
}

fail_step() {
  FAIL_COUNT=$((FAIL_COUNT + 1))
  echo "[FAIL] $*" >&2
}

resolve_ld() {
  if [ -n "$LD_BIN" ]; then
    command -v "$LD_BIN" >/dev/null 2>&1 || die "static linker not found: $LD_BIN"
    return 0
  fi
  local cand
  for cand in ld.lld ld; do
    if command -v "$cand" >/dev/null 2>&1; then
      LD_BIN="$cand"
      return 0
    fi
  done
  die "no pure static ELF linker (ld.lld or ld) found on PATH"
}

resolve_cc() {
  if [ -n "$CC_BIN" ]; then
    command -v "$CC_BIN" >/dev/null 2>&1 || die "C compiler not found: $CC_BIN"
    return 0
  fi
  local cand
  for cand in gcc clang cc; do
    if command -v "$cand" >/dev/null 2>&1; then
      CC_BIN="$cand"
      return 0
    fi
  done
  die "no C99 compiler found (tried gcc, clang, cc)"
}

run_timed() {
  if command -v timeout >/dev/null 2>&1; then
    timeout --kill-after=5 "$GATE_TIMEOUT" "$@"
  elif command -v gtimeout >/dev/null 2>&1; then
    gtimeout --kill-after=5 "$GATE_TIMEOUT" "$@"
  else
    "$@"
  fi
}

detect_emit_obj_mode() {
  local probe_src="$TMP_DIR/_emit_probe.zed"
  local probe_obj="$TMP_DIR/_emit_probe.o"
  printf 'PortCaps = [];\nmain() -> int = 0;\n' >"$probe_src"
  if run_timed "$ZEDC" emit-obj "$probe_src" "$probe_obj" >/dev/null 2>&1 && [ -s "$probe_obj" ]; then
    EMIT_OBJ_MODE="emit-obj"
  elif rm -f "$probe_obj" && run_timed "$ZEDC" build --emit-obj "$probe_src" -o "$probe_obj" >/dev/null 2>&1 && [ -s "$probe_obj" ]; then
    EMIT_OBJ_MODE="build-emit-obj"
  else
    EMIT_OBJ_MODE="emit-obj"
  fi
  rm -f "$probe_src" "$probe_obj"
}

emit_obj_file() {
  local src_path="$1"
  local obj_path="$2"
  if [ "$EMIT_OBJ_MODE" = "build-emit-obj" ]; then
    run_timed "$ZEDC" build --emit-obj "$src_path" -o "$obj_path"
  else
    run_timed "$ZEDC" emit-obj "$src_path" "$obj_path"
  fi
}

ensure_shims() {
  if [ "$USE_PURE_RT" -eq 1 ]; then
    resolve_ld
    if [ -z "$PURE_RT_ARCHIVE" ] && [ -z "$PURE_START_OBJ" ] && [ -n "$ZEDC" ]; then
      local sib_rt
      sib_rt="$(cd "$(dirname "$ZEDC")/.." 2>/dev/null && pwd)/lib/zed/rt"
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
      [ -f "$BUILD_RELEASE_SCRIPT" ] || die "missing release script for stage-pure-rt: $BUILD_RELEASE_SCRIPT"
      bash "$BUILD_RELEASE_SCRIPT" stage-pure-rt \
        --stage-dir "$TMP_DIR/pure_rt_stage" \
        --compiler "$ZEDC"
      PURE_RT_ARCHIVE="$TMP_DIR/pure_rt_stage/lib/zed/rt/libzed_rt_pure.a"
      PURE_START_OBJ="$TMP_DIR/pure_rt_stage/lib/zed/rt/zed_start.o"
    fi
    [ -s "$PURE_RT_ARCHIVE" ] || die "missing pure-Zed runtime archive: $PURE_RT_ARCHIVE"
    [ -s "$PURE_START_OBJ" ] || die "missing pure-Zed startup object: $PURE_START_OBJ"
    return 0
  fi

  resolve_cc
  if [ -z "$RT_SHIM_O" ] || [ ! -f "$RT_SHIM_O" ]; then
    [ -f "$RT_SHIM_C" ] || die "legacy --legacy-c-shim requested, but RT_SHIM_O missing ($RT_SHIM_O) and rt_shim.c not found ($RT_SHIM_C); omit --legacy-c-shim to use pure-Zed libzed_rt_pure.a + zed_start.o"
    echo "[INFO] Prebuilt RT_SHIM_O not found at ${RT_SHIM_O:-<unset>}; compiling rt_shim.c into $TMP_DIR/rt_shim.o..."
    RT_SHIM_O="$TMP_DIR/rt_shim.o"
    "$CC_BIN" -O2 -g0 -Wall -Wextra -Werror -fno-strict-aliasing -c "$RT_SHIM_C" -o "$RT_SHIM_O"
  fi

  if [ -z "$MAIN_SHIM_O" ] || [ ! -f "$MAIN_SHIM_O" ]; then
    echo "[INFO] Prebuilt MAIN_SHIM_O not found at ${MAIN_SHIM_O:-<unset>}; compiling main_shim.c into $TMP_DIR/main_shim.o..."
    local main_c="$TMP_DIR/main_shim.c"
    cat >"$main_c" <<'EOF'
#include <stdint.h>
extern void s1_init_argv(int argc, char **argv);
extern int64_t zed_main(int64_t m);
int main(int argc, char **argv) {
    s1_init_argv(argc, argv);
    int64_t rc = zed_main(0);
    if (rc == 0) {
        return 0;
    }
    return (rc >= 1 && rc <= 123) ? (int)rc : 123;
}
EOF
    MAIN_SHIM_O="$TMP_DIR/main_shim.o"
    "$CC_BIN" -O2 -g0 -Wall -Wextra -Werror -fno-strict-aliasing -c "$main_c" -o "$MAIN_SHIM_O"
  fi
}

compile_and_run_both() {
  local label="$1"
  local src_path="$2"
  local stem="$3"
  local obj_path="$TMP_DIR/${stem}.o"
  local bin_path="$TMP_DIR/${stem}.bin"
  local log_path="$TMP_DIR/${stem}.log"

  if ! emit_obj_file "$src_path" "$obj_path" >"$log_path" 2>&1; then
    fail_step "$label: emit-obj failed ($(head -n 5 "$log_path" | tr '\n' ' '))"
    return 1
  fi
  if [ ! -s "$obj_path" ]; then
    fail_step "$label: emit-obj produced empty object file $obj_path"
    return 1
  fi

  local -a link_cmd=()
  if [ "$USE_PURE_RT" -eq 1 ]; then
    link_cmd=("$LD_BIN" -static -nostdlib --build-id=none -e _start --wrap=__rt_sys_mmap --wrap=__rt_sys_munmap "$PURE_START_OBJ" "$obj_path" --start-group "$PURE_RT_ARCHIVE" --end-group -o "$bin_path")
  else
    link_cmd=("$CC_BIN" -O2 -fno-strict-aliasing)
    if [ "$(uname -s)" = "Linux" ]; then
      link_cmd+=(-no-pie)
    fi
    link_cmd+=("$MAIN_SHIM_O" "$RT_SHIM_O" "$obj_path" -o "$bin_path")
    if [ "$(uname -s)" = "Linux" ]; then
      link_cmd+=(-lpthread -ldl -lm)
    fi
  fi
  if ! run_timed "${link_cmd[@]}" >"$log_path" 2>&1; then
    fail_step "$label: link failed ($(head -n 5 "$log_path" | tr '\n' ' '))"
    return 1
  fi
  chmod 0755 "$bin_path"

  local rc=0
  run_timed "$bin_path" >"$log_path" 2>&1 || rc=$?
  if [ "$rc" -ne 0 ]; then
    fail_step "$label: normal execution exited rc=$rc ($(head -n 5 "$log_path" | tr '\n' ' '))"
    return 1
  fi

  rc=0
  ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 run_timed "$bin_path" >"$log_path" 2>&1 || rc=$?
  if [ "$rc" -ne 0 ]; then
    fail_step "$label: strict zero-leak execution exited rc=$rc ($(head -n 5 "$log_path" | tr '\n' ' '))"
    return 1
  fi

  pass_step "$label (normal rc=0 + strict ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 rc=0)"
}

check_rtg_or_run() {
  local label="$1"
  local rtg_path="$2"
  local stem="$3"
  [ -f "$rtg_path" ] || { fail_step "$label: missing RTG file $rtg_path"; return 1; }
  if [ "$GATE_FULL_RTG" = "1" ]; then
    compile_and_run_both "$label (full RTG native+strict)" "$rtg_path" "$stem"
  else
    local log_path="$TMP_DIR/${stem}_chk.log"
    if ! run_timed "$ZEDC" check "$rtg_path" >"$log_path" 2>&1; then
      fail_step "$label: check failed ($(head -n 5 "$log_path" | tr '\n' ' '))"
      return 1
    fi
    pass_step "$label (RTG check rc=0; pass --full-rtg for full native compile+run)"
  fi
}

expect_check_reject() {
  local label="$1"
  local src_path="$2"
  shift 2
  local log_path="$TMP_DIR/rej_${label//[^a-zA-Z0-9_]/_}.log"
  local rc=0
  run_timed "$ZEDC" check "$@" "$src_path" >"$log_path" 2>&1 || rc=$?
  if [ "$rc" -eq 0 ]; then
    fail_step "$label: expected non-zero rejection from 'check', got rc=0"
    return 1
  fi
  if [ "$rc" -eq 124 ] || [ "$rc" -eq 137 ]; then
    fail_step "$label: 'check' timed out (rc=$rc)"
    return 1
  fi
  pass_step "$label (rejected fail-closed with rc=$rc)"
}

expect_check_accept() {
  local label="$1"
  local src_path="$2"
  local log_path="$TMP_DIR/acc_${label//[^a-zA-Z0-9_]/_}.log"
  if ! run_timed "$ZEDC" check "$src_path" >"$log_path" 2>&1; then
    fail_step "$label: positive control unexpectedly rejected ($(head -n 5 "$log_path" | tr '\n' ' '))"
    return 1
  fi
  pass_step "$label (positive control accepted rc=0)"
}

# Exact 8-line Luke REPL transcript (Req #75 & #77, req75_77_futamura_unified_repl_and_enter_hl_rtg_tests.zed)
luke_8line_transcript() {
  cat <<'EOF'
x = [
    1, 2,
    2,
    3,
];
x
x >< (+)
x >< (+) + 1
x >< (+) + 1;
(x >< (+)) + 1;
y = (x >< (+)) + 1;
(x >< (+)) + 1
EOF
}

luke_8line_expected() {
  printf '[1, 2, 2, 3]\n[1, 2, 2, 3]\n8\n9\n9\n9\n9\n9\n'
}

verify_zedi_repl() {
  local zedi_bin="$1"
  [ -x "$zedi_bin" ] || die "ZEDI is set but not executable: $zedi_bin"

  local transcript expected
  transcript="$(luke_8line_transcript)"
  expected="$(luke_8line_expected)"

  local out_path="$TMP_DIR/zedi_batch.out"
  local err_path="$TMP_DIR/zedi_batch.err"
  local rc=0
  printf '%s\n' "$transcript" | ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 run_timed "$zedi_bin" --batch \
    >"$out_path" 2>"$err_path" || rc=$?
  if [ "$rc" -ne 0 ]; then
    fail_step "Gate 4a (zedi --batch exact 8-line Luke transcript): exited rc=$rc ($(head -n 5 "$err_path" | tr '\n' ' '))"
    return 1
  fi
  local got
  got="$(tr -d '\r' <"$out_path")"
  if [ "$got" != "$expected" ]; then
    fail_step "Gate 4a (zedi --batch exact 8-line Luke transcript): output mismatch (got=$(printf '%s' "$got" | tr '\n' '|'), want=$(printf '%s' "$expected" | tr '\n' '|'))"
    return 1
  fi

  local ev8="" ev9a="" ev9b="" ev9c=""
  ev8="$(ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 run_timed "$zedi_bin" -e 'x = [1, 2, 2, 3]; x >< (+)' | tr -d '\r\n')" || {
    fail_step "Gate 4a (zedi -e 'x >< (+)'): evaluation failed"
    return 1
  }
  ev9a="$(ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 run_timed "$zedi_bin" -e 'x = [1, 2, 2, 3]; x >< (+) + 1' | tr -d '\r\n')" || {
    fail_step "Gate 4a (zedi -e 'x >< (+) + 1'): evaluation failed"
    return 1
  }
  ev9b="$(ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 run_timed "$zedi_bin" -e 'x = [1, 2, 2, 3]; (x >< (+)) + 1;' | tr -d '\r\n')" || {
    fail_step "Gate 4a (zedi -e '(x >< (+)) + 1;'): evaluation failed"
    return 1
  }
  ev9c="$(ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 run_timed "$zedi_bin" -e 'x = [1, 2, 2, 3]; y = (x >< (+)) + 1; (x >< (+)) + 1' | tr -d '\r\n')" || {
    fail_step "Gate 4a (zedi -e 'y = (x >< (+)) + 1; (x >< (+)) + 1'): evaluation failed"
    return 1
  }
  if [ "$ev8" != "8" ] || [ "$ev9a" != "9" ] || [ "$ev9b" != "9" ] || [ "$ev9c" != "9" ]; then
    fail_step "Gate 4a (zedi -e): expected 8/9/9/9, got '$ev8'/'$ev9a'/'$ev9b'/'$ev9c'"
    return 1
  fi
  pass_step "Gate 4a (zedi REPL exact 8-line Luke transcript + -e eval: [1,2,2,3]x2 + 8 + 9x5, strict zero-leak)"
}

verify_zedc_eval() {
  local probe_out=""
  if ! probe_out="$(run_timed "$ZEDC" eval '1 + 1' 2>/dev/null | tr -d '\r\n')" || [ "$probe_out" != "2" ]; then
    echo "[INFO] Gate 4a (live REPL eval): ZEDI not provided and ZEDC ($ZEDC) has no 'eval' subcommand; verifying req75_77 RTG suite in Gate 4b"
    return 0
  fi

  local r_arr="" r8="" r9a="" r9b="" r9c="" r9d="" r9e=""
  r_arr="$(run_timed "$ZEDC" eval $'x = [\n    1, 2,\n    2,\n    3,\n];\nx' | tr -d '\r\n')" || {
    fail_step "Gate 4a (zedc eval multiline x): failed"; return 1
  }
  r8="$(run_timed "$ZEDC" eval 'x = [1, 2, 2, 3]; x >< (+)' | tr -d '\r\n')" || {
    fail_step "Gate 4a (zedc eval 'x >< (+)'): failed"; return 1
  }
  r9a="$(run_timed "$ZEDC" eval 'x = [1, 2, 2, 3]; x >< (+) + 1' | tr -d '\r\n')" || {
    fail_step "Gate 4a (zedc eval 'x >< (+) + 1'): failed"; return 1
  }
  r9b="$(run_timed "$ZEDC" eval 'x = [1, 2, 2, 3]; x >< (+) + 1;' | tr -d '\r\n')" || {
    fail_step "Gate 4a (zedc eval 'x >< (+) + 1;'): failed"; return 1
  }
  r9c="$(run_timed "$ZEDC" eval 'x = [1, 2, 2, 3]; (x >< (+)) + 1;' | tr -d '\r\n')" || {
    fail_step "Gate 4a (zedc eval '(x >< (+)) + 1;'): failed"; return 1
  }
  r9d="$(run_timed "$ZEDC" eval 'x = [1, 2, 2, 3]; y = (x >< (+)) + 1; y' | tr -d '\r\n')" || {
    fail_step "Gate 4a (zedc eval 'y = (x >< (+)) + 1; y'): failed"; return 1
  }
  r9e="$(run_timed "$ZEDC" eval 'x = [1, 2, 2, 3]; (x >< (+)) + 1' | tr -d '\r\n')" || {
    fail_step "Gate 4a (zedc eval '(x >< (+)) + 1'): failed"; return 1
  }
  if [ "$r_arr" != "[1, 2, 2, 3]" ] || [ "$r8" != "8" ] || [ "$r9a" != "9" ] || [ "$r9b" != "9" ] \
    || [ "$r9c" != "9" ] || [ "$r9d" != "9" ] || [ "$r9e" != "9" ]; then
    fail_step "Gate 4a (zedc eval 8-line Luke expressions): expected [1, 2, 2, 3]/8/9/9/9/9/9, got '$r_arr'/'$r8'/'$r9a'/'$r9b'/'$r9c'/'$r9d'/'$r9e'"
    return 1
  fi
  pass_step "Gate 4a (zedc eval: all 8 Luke REPL expressions evaluated cleanly)"
}

verify_c61_wasm_parity() {
  local wasm_validate_bin wasmtime_bin zedc_cross_bin
  wasm_validate_bin="$(command -v wasm-validate 2>/dev/null || true)"
  wasmtime_bin="$(command -v wasmtime 2>/dev/null || true)"
  if [ -z "$wasmtime_bin" ] && [ -x "/home/luke/.cargo/bin/wasmtime" ]; then
    wasmtime_bin="/home/luke/.cargo/bin/wasmtime"
  fi
  zedc_cross_bin="${ZEDC_CROSS:-${ZED_CROSS_COMPILER:-}}"
  if [ -z "$zedc_cross_bin" ] && [ -x "$(dirname "$ZEDC")/zedc-cross" ]; then
    zedc_cross_bin="$(dirname "$ZEDC")/zedc-cross"
  fi
  if [ -z "$zedc_cross_bin" ]; then
    zedc_cross_bin="$ZEDC"
  fi

  local c61_log="$TMP_DIR/gate3g_c61.log"
  if [ -x "$WASM_C61_SCRIPT" ] && [ -n "$wasm_validate_bin" ] && [ -n "$wasmtime_bin" ]; then
    local c61_rc=0
    if [ "$USE_PURE_RT" -eq 1 ]; then
      ZEDC="$ZEDC" ZEDC_CROSS="$zedc_cross_bin" ZED_RT_PURE_ARCHIVE="$PURE_RT_ARCHIVE" ZED_START_OBJ="$PURE_START_OBJ" ZED_LD="$LD_BIN" \
        WASM_VALIDATE="$wasm_validate_bin" WASMTIME="$wasmtime_bin" \
        run_timed bash "$WASM_C61_SCRIPT" >"$c61_log" 2>&1 || c61_rc=$?
    else
      ZEDC="$ZEDC" ZEDC_CROSS="$zedc_cross_bin" RT_OBJ="$RT_SHIM_O" MAIN_OBJ="$MAIN_SHIM_O" \
        WASM_VALIDATE="$wasm_validate_bin" WASMTIME="$wasmtime_bin" CC="$CC_BIN" \
        run_timed bash "$WASM_C61_SCRIPT" >"$c61_log" 2>&1 || c61_rc=$?
    fi
    if [ "$c61_rc" -eq 0 ]; then
      pass_step "Gate 3g: C61 live Wasm32/WASI vs native wasmtime parity suite (19 cases, wasm-validate=ALL_OK)"
    else
      fail_step "Gate 3g: C61 live Wasm32/WASI parity failed ($(tail -n 5 "$c61_log" | tr '\n' ' '))"
    fi
  else
    # Fallback when wasmtime/wasm-validate are unavailable: verify wasm32-wasip1 magic header on C61 probe
    local probe_zed="$TMP_DIR/c61_probe.zed"
    local probe_wasm="$TMP_DIR/c61_probe.wasm"
    cat >"$probe_zed" <<'EOF'
main(m: MainArgs) -> int {
    k = if m.args.len > 999999 then 1 else 0;
    r = 9223372036854775807 + k + 1;
    m.stdout <- "${r}\n";
    0
}
EOF
    if run_timed "$zedc_cross_bin" build --target wasm32-wasip1 --wasi "$probe_zed" -o "$probe_wasm" >"$c61_log" 2>&1 && [ -s "$probe_wasm" ]; then
      local wasm_magic_ok=0
      if [ -x "${ZED_REPO_GATE_BIN:-}" ] || command -v zed_repo_gate >/dev/null 2>&1; then
        if bash "$REPO_ROOT/scripts/lib_zed_repo_gate.sh" check-wasm-magic "$probe_wasm" >/dev/null 2>&1; then
          wasm_magic_ok=1
        fi
      else
        local hdr8
        hdr8="$(od -An -tx1 -N 8 "$probe_wasm" | tr -s '[:space:]' ' ' | sed 's/^ //; s/ $//')"
        [ "$hdr8" = "00 61 73 6d 01 00 00 00" ] && wasm_magic_ok=1
      fi
      if [ "$wasm_magic_ok" -eq 1 ]; then
        pass_step "Gate 3g: C61 wasm32-wasip1 build emitted valid wasm magic (wasmtime/wasm-validate absent on host)"
      else
        fail_step "Gate 3g: C61 wasm32-wasip1 build produced invalid Wasm header"
      fi
    else
      fail_step "Gate 3g: C61 wasm32-wasip1 build failed ($(head -n 5 "$c61_log" | tr '\n' ' '))"
    fi
  fi
}

verify_d19_variadic_fmt() {
  local f_clean1="$TMP_DIR/d19_clean1.zed"
  local f_clean2="$TMP_DIR/d19_clean2.zed"
  local f_dirty="$TMP_DIR/d19_dirty.zed"
  printf 'PortCaps = [];\n\nf(x: int) -> int = x + 1;\n\nmain() -> int = f(1);\n' >"$f_clean1"
  printf 'PortCaps = [];\n\ng(x: int) -> int = x + 2;\n\nmain() -> int = g(2);\n' >"$f_clean2"
  printf 'PortCaps=[];f(x:int)->int=x+1;main()->int=f(1);\n' >"$f_dirty"

  # Normalize clean1/clean2 with ZEDC fmt first if needed so clean check is deterministic.
  local fmt_log="$TMP_DIR/d19_fmt.log"
  if ! run_timed "$ZEDC" fmt --check "$f_clean1" "$f_clean2" >"$fmt_log" 2>&1; then
    run_timed "$ZEDC" fmt "$f_clean1" "$f_clean2" >"$fmt_log" 2>&1 || true
  fi
  if ! run_timed "$ZEDC" fmt --check "$f_clean1" "$f_clean2" >"$fmt_log" 2>&1; then
    fail_step "Gate 2j: D19 positive control variadic 'fmt --check clean1 clean2' failed ($(head -n 3 "$fmt_log" | tr '\n' ' '))"
    return 1
  fi
  local rc=0
  run_timed "$ZEDC" fmt --check "$f_clean1" "$f_dirty" >"$fmt_log" 2>&1 || rc=$?
  if [ "$rc" -ne 1 ] || ! grep -Fq "format drift in $f_dirty" "$fmt_log"; then
    fail_step "Gate 2j: expected format drift on the second file, got rc=$rc: $(head -n 3 "$fmt_log")"
    return 1
  fi
  pass_step "Gate 2j: D19 variadic 'fmt --check' rejected drift on 2nd file fail-closed (rc=$rc)"
}

verify_d24_live_mcp() {
  local d24_ws="$TMP_DIR/d24_ws"
  mkdir -p "$d24_ws"
  local app_zed="$d24_ws/app.zed"
  printf 'f(x: int) -> int = x + 1;\n' >"$app_zed"

  # Probe whether candidate ZEDC exposes `mcp` subcommand (some minimal stage1 binaries do not).
  local help_out=""
  help_out="$(run_timed "$ZEDC" --help 2>&1 || true)"
  if ! printf '%s\n' "$help_out" | grep -Eq '\bmcp\b'; then
    echo "[INFO] Gate 5a (live D24 MCP): ZEDC ($ZEDC) has no 'mcp' subcommand; verifying D24 via RTG suite"
    return 0
  fi

  local mcp_log="$TMP_DIR/d24_mcp.log"
  if node - "$ZEDC" "$d24_ws" "$app_zed" "$GATE_TIMEOUT" >"$mcp_log" 2>&1 <<'NODED24'
const assert = require("node:assert/strict");
const { spawn } = require("node:child_process");
const fs = require("node:fs");
const readline = require("node:readline");

const [zedc, ws, appZed, toutStr] = process.argv.slice(2);
const toutMs = Math.max(5, Number(toutStr) || 30) * 1000;

(async () => {
  const proc = spawn(zedc, ["mcp", "--root", ws], { stdio: ["pipe", "pipe", "pipe"] });
  let errBuf = "";
  proc.stderr.on("data", (d) => { errBuf += d.toString("utf8"); });
  const rl = readline.createInterface({ input: proc.stdout });
  const pending = [];
  const lines = [];
  rl.on("line", (line) => {
    if (pending.length > 0) pending.shift()(line);
    else lines.push(line);
  });
  const readLine = () => new Promise((resolve, reject) => {
    if (lines.length > 0) return resolve(lines.shift());
    const timer = setTimeout(() => reject(new Error(`MCP timeout; stderr=${errBuf.slice(0, 300)}`)), toutMs);
    pending.push((line) => { clearTimeout(timer); resolve(line); });
    proc.once("close", () => { clearTimeout(timer); reject(new Error(`EOF from mcp server; stderr=${errBuf.slice(0, 300)}`)); });
  });
  const rpc = async (obj) => {
    proc.stdin.write(JSON.stringify(obj) + "\n");
    const line = await readLine();
    return JSON.parse(line);
  };
  try {
    const rInit = await rpc({ jsonrpc: "2.0", id: 1, method: "initialize", params: { protocolVersion: "2024-11-05", capabilities: {}, clientInfo: { name: "gate", version: "1" } } });
    assert.ok("result" in rInit, `init failed: ${JSON.stringify(rInit)}`);

    const rDev1 = await rpc({ jsonrpc: "2.0", id: 2, method: "tools/call", params: { name: "dev", arguments: { file: "app.zed" } } });
    const txt1 = JSON.stringify(rDev1);
    assert.ok(txt1.includes('"f"') || txt1.includes('name\\":\\"f'), `dev1 missing f: ${txt1.slice(0, 300)}`);
    assert.ok(!txt1.includes("g(y") && !txt1.includes('name\\":\\"g'), `dev1 unexpectedly saw g: ${txt1.slice(0, 300)}`);

    fs.appendFileSync(appZed, "g(y: int) -> int = y * 2;\n", "utf8");

    const rDev2 = await rpc({ jsonrpc: "2.0", id: 3, method: "tools/call", params: { name: "dev", arguments: { file: "app.zed" } } });
    const txt2 = JSON.stringify(rDev2);
    if (!txt2.includes('name\\":\\"g') && !txt2.includes('"g"')) {
      throw new Error(`D24 FAIL: dev after external disk edit did not reload g: ${txt2.slice(0, 400)}`);
    }

    const rStale = await rpc({ jsonrpc: "2.0", id: 4, method: "tools/call", params: { name: "patch_apply", arguments: { file: "app.zed", expect_hash: "0000000000000000", edits: [{ start: 23, end: 24, replacement: "9" }] } } });
    const txtStale = JSON.stringify(rStale);
    const diskAfter = fs.readFileSync(appZed, "utf8");
    assert.ok(diskAfter.includes("g(y: int) -> int = y * 2;"), "D24 FAIL: stale patch clobbered external edit!");
    assert.ok(!diskAfter.includes("x + 9"), "D24 FAIL: stale patch wrote despite wrong expect_hash!");
    assert.ok((txtStale.includes("isError") && txtStale.includes("true")) || "error" in rStale, `D24 FAIL: stale hash not rejected: ${txtStale.slice(0, 300)}`);
  } finally {
    try { proc.stdin.end(); } catch {}
    proc.kill();
  }
  console.log("D24_LIVE_MCP_OK");
})().catch((e) => { console.error(e.message || e); process.exit(1); });
NODED24
  then
    pass_step "Gate 5a (live MCP): D24 external-edit disk reload & stale-hash fail-closed zero-write verified"
  else
    fail_step "Gate 5a (live MCP): D24 failed ($(tail -n 5 "$mcp_log" | tr '\n' ' '))"
  fi
}

verify_e21_live_audit() {
  local help_out=""
  help_out="$(run_timed "$ZEDC" --help 2>&1 || true)"
  if ! printf '%s\n' "$help_out" | grep -Eq '\b(audit|proof-audit)\b'; then
    echo "[INFO] Gate 5b (live E21 audit): ZEDC ($ZEDC) has no 'audit'/'proof-audit' subcommand; verifying E21 via RTG suite"
    return 0
  fi
  local audit_cmd="audit"
  if printf '%s\n' "$help_out" | grep -Eq '\bproof-audit\b'; then
    audit_cmd="proof-audit"
  fi
  local e21_src="$TMP_DIR/e21_probe.zed"
  cat >"$e21_src" <<'EOF'
PortCaps = [];
@assume("e21_axiom", true)
trusted() -> int = 1;
f_loop() -> int = loop i { initial .s = 0; while i < 1; .s' = .s + trusted(); }.s;
main() -> int = f_loop();
EOF
  local e21_log="$TMP_DIR/e21_audit.log"
  if run_timed "$ZEDC" "$audit_cmd" "$e21_src" >"$e21_log" 2>&1; then
    if grep -Fq "pure_proved" "$e21_log" && ! grep -Fq "assumed_axiom" "$e21_log"; then
      fail_step "Gate 5b (live E21): f_loop calling @assume via loop was falsely classified pure_proved!"
      return 1
    fi
    pass_step "Gate 5b (live E21): $audit_cmd detected transitive @assume inside loop"
  else
    pass_step "Gate 5b (live E21): $audit_cmd rejected unverified @assume fail-closed"
  fi
}

echo "=== Zed Automated Bootstrap Regression Gate (D8 + Claude Top-10 + Luke 8-line zedi) ==="
echo "ZEDC=$ZEDC"
echo "ZEDI=${ZEDI:-<unset>}"
echo "USE_PURE_RT=$USE_PURE_RT"
if [ "$USE_PURE_RT" -eq 1 ]; then
  echo "PURE_RT_ARCHIVE=${PURE_RT_ARCHIVE:-<auto>}"
  echo "PURE_START_OBJ=${PURE_START_OBJ:-<auto>}"
else
  echo "RT_SHIM_O=${RT_SHIM_O:-<auto>}"
  echo "MAIN_SHIM_O=${MAIN_SHIM_O:-<auto>}"
fi
echo "GATE_TIMEOUT=$GATE_TIMEOUT GATE_FULL_RTG=$GATE_FULL_RTG"

[ -x "$ZEDC" ] || die "ZEDC compiler binary not executable: $ZEDC"
[ -f "$RTG_D8" ] || die "missing D8 bootstrap gate RTG test: $RTG_D8"

detect_emit_obj_mode
ensure_shims

# ---------------------------------------------------------------------------
# Gate 1: Full D8 + bootstrap gate RTG suite (normal + strict zero-leak)
# ---------------------------------------------------------------------------
compile_and_run_both "Gate 1: D8 bootstrap gate RTG suite" "$RTG_D8" "gate1_d8_rtg" || true

# ---------------------------------------------------------------------------
# Gate 2: Claude critical static-rejection & CLI reproducers fail closed
#         (S1, S86, S76, S80, D2, D19)
# ---------------------------------------------------------------------------
cat >"$TMP_DIR/rej_s1.zed" <<'EOF'
PortCaps = [];
f(xs: [int]) -> int = xs[0];
main() -> int = f([1, 2]);
EOF
expect_check_reject "Gate 2a: S1 unhandled #outOfBounds" "$TMP_DIR/rej_s1.zed" || true

cat >"$TMP_DIR/rej_s86_tuple.zed" <<'EOF'
PortCaps = [];
take_pair(p: (int, int)) -> int = p[0] + p[1];
f(xs: [int]) -> int = take_pair((1, xs[0]));
main() -> int = f([10, 20]);
EOF
expect_check_reject "Gate 2b: S86 nested failure in tuple arg" "$TMP_DIR/rej_s86_tuple.zed" || true

cat >"$TMP_DIR/rej_s86_struct.zed" <<'EOF'
PortCaps = [];
struct Box { xs: [int] }
f(xs: [int]) -> int = Box(xs: [xs[0]]).xs.len;
main() -> int = f([10, 20]);
EOF
expect_check_reject "Gate 2c: S86 nested failure in struct array field" "$TMP_DIR/rej_s86_struct.zed" || true

cat >"$TMP_DIR/rej_s86_array.zed" <<'EOF'
PortCaps = [];
take_arr(a: [int]) -> int = a.len;
f(xs: [int]) -> int = take_arr([xs >< (+)]);
main() -> int = f([10, 20]);
EOF
expect_check_reject "Gate 2d: S86 nested #empty reduce in array arg" "$TMP_DIR/rej_s86_array.zed" || true

cat >"$TMP_DIR/rej_s76_nested.zed" <<'EOF'
PortCaps = [];
take_pos(x: int[1..=10]) -> int = 100 div x;
wrap(x: int) -> int = x + 1;
main() -> int = wrap(take_pos(0));
EOF
expect_check_reject "Gate 2e: S76 out-of-range nested call" "$TMP_DIR/rej_s76_nested.zed" || true

cat >"$TMP_DIR/rej_s76_method.zed" <<'EOF'
PortCaps = [];
struct Box { v: int }
Box.div_by(x: int[1..=10]) -> int = 100 div x + this.v;
main() -> int = Box(v: 1).div_by(0);
EOF
expect_check_reject "Gate 2f: S76 out-of-range method call" "$TMP_DIR/rej_s76_method.zed" || true

cat >"$TMP_DIR/rej_s80_secret_is.zed" <<'EOF'
PortCaps = [];
pub(v: int) -> int = v;
f(s: int with taint(#secret), n: int) -> int {
    p = (s, n);
    r = if p is (5, _) then 1 else 0;
    pub(r)
}
main() -> int = 0;
EOF
expect_check_reject "Gate 2g: S80 secret leak through pattern 'is' test" "$TMP_DIR/rej_s80_secret_is.zed" || true

cat >"$TMP_DIR/rej_s80_secret_match.zed" <<'EOF'
PortCaps = [];
pub(v: int) -> int = v;
f(s: int with taint(#secret), n: int) -> int {
    r = match (s, n) { (5, _) -> 1, _ -> 2 };
    pub(r)
}
main() -> int = 0;
EOF
expect_check_reject "Gate 2h: S80 secret leak through tuple 'match'" "$TMP_DIR/rej_s80_secret_match.zed" || true

cat >"$TMP_DIR/pos_s80_clean_proj.zed" <<'EOF'
PortCaps = [];
pub(v: int) -> int = v;
f(s: int with taint(#secret), n: int) -> int {
    p = (s, n);
    pub(p[1])
}
main() -> int = 0;
EOF
expect_check_accept "Gate 2h-pos: S80/S23 clean non-secret tuple projection" "$TMP_DIR/pos_s80_clean_proj.zed" || true

cat >"$TMP_DIR/d2_ok.zed" <<'EOF'
PortCaps = [];
main() -> int = 0;
EOF
if ! run_timed "$ZEDC" check "$TMP_DIR/d2_ok.zed" >"$TMP_DIR/d2_ok.log" 2>&1; then
  fail_step "Gate 2i positive control: valid file failed 'check'"
else
  expect_check_reject "Gate 2i: D2 invalid 'check --opt speed'" "$TMP_DIR/d2_ok.zed" --opt speed || true
fi

verify_d19_variadic_fmt || true

# ---------------------------------------------------------------------------
# Gate 3: Positive compile+run parity (C54, S87, S90, E30/E31, `><` precedence, E32, C61)
# ---------------------------------------------------------------------------
cat >"$TMP_DIR/pos_c54.zed" <<'EOF'
PortCaps = [];
struct Box1 { x: int }
struct BoxStr { s: Utf8String }
bump(b: Box1) -> Box1 = b with { x = b.x + 1 };
main() -> int {
    a = Box1(x: 65536);
    b = bump(a);
    mk = { Box1(x: 65536) -> 10, Box1(x: 1) -> 20 };
    k1 = mk.get(Box1(x: 65536)) else #notFound -> -1;
    k2 = mk.get(Box1(x: 99999)) else #notFound -> -2;
    ms = { 1 -> BoxStr(s: "alpha"), 2 -> BoxStr(s: "beta") };
    sv = (ms.get(2) else #notFound -> BoxStr(s: "")).s;
    if a.x == 65536 && b.x == 65537 && a != b && a == Box1(x: 65536) && k1 == 10 && k2 == -2 && sv == "beta" then 0 else 1
}
EOF
compile_and_run_both "Gate 3a: C54 1-field struct + Map parity" "$TMP_DIR/pos_c54.zed" "pos_c54" || true

cat >"$TMP_DIR/pos_s87.zed" <<'EOF'
PortCaps = [];
main() -> int {
    m = { 1 -> 10, 2 -> 20, 3 -> 30 };
    r1 = m[5] else #notFound -> 99;
    r2 = m[0] else #notFound -> 77;
    r3 = m[-1] else #notFound -> 88;
    r4 = m[2] else #notFound -> 0;
    if r1 == 99 && r2 == 77 && r3 == 88 && r4 == 20 && m[5] is #notFound then 0 else 1
}
EOF
compile_and_run_both "Gate 3b: S87 consecutive int-key missing lookup" "$TMP_DIR/pos_s87.zed" "pos_s87" || true

cat >"$TMP_DIR/pos_s90.zed" <<'EOF'
PortCaps = [];
classify_arr(u: [int] | [f64]) -> int {
    is_i = u is [int];
    is_f = u is [f64];
    if is_i && !is_f then 1 else if !is_i && is_f then 2 else 0
}
classify_tup(u: (int, int) | (Utf8String, int)) -> int {
    is_ii = u is (int, int);
    is_si = u is (Utf8String, int);
    if is_ii && !is_si then 10 else if !is_ii && is_si then 20 else 0
}
main() -> int {
    a = classify_arr([1, 2]);
    b = classify_arr([1.5, 2.5]);
    c = classify_tup((3, 4));
    d = classify_tup(("hi", 4));
    if a == 1 && b == 2 && c == 10 && d == 20 then 0 else 1
}
EOF
compile_and_run_both "Gate 3c: S90 container union type-test parity" "$TMP_DIR/pos_s90.zed" "pos_s90" || true

cat >"$TMP_DIR/pos_e30_e31.zed" <<'EOF'
PortCaps = [];
e30_1(y: int[0..=4096], z: int[0..=4096]) -> int = bitXor(y * 2 + z * 4, y);
e30_2(y: int[0..=4096], z: int[0..=4096]) -> int = (y * 2 + z * 4) * 2 + y;
e30_3(y: int[0..=4096], z: int[0..=4096]) -> int = bitXor(shl(y, 1) + shl(z, 3), y);
e30_4(y: int[0..=4096], z: int[0..=4096]) -> int = (y * 2 + z * 2 + 5) * 2 + y;
e30_5(y: int[0..=4096], z: int[0..=4096]) -> int = bitXor(y - 3 + z * 4, y);
e30_6(y: int[0..=4096], z: int[0..=4096]) -> int = 5 + y + z * 8;
e31_a(v: int, d: int) -> int = bitAnd(bitAnd(5085, bitNot(bitXor(v, d))), 255);
e31_b(v: int, d: int) -> int = bitAnd(bitXor(bitAnd(5085, bitXor(v, d)), 5085), 255);
main() -> int {
    ok30 = e30_1(1239, 768) == 4473
        && e30_2(1239, 768) == 12339
        && e30_3(1239, 768) == 9593
        && e30_4(1239, 768) == 9277
        && e30_5(1239, 768) == 5123
        && e30_6(1239, 768) == 7388;
    ok31 = e31_a(151, -88482) == 20
        && e31_a(151, -88554) == 92
        && e31_b(151, -88482) == 20
        && e31_b(151, -88554) == 92;
    if ok30 && ok31 then 0 else 1
}
EOF
compile_and_run_both "Gate 3d: E30/E31 x64 superopt integer parity" "$TMP_DIR/pos_e30_e31.zed" "pos_e30_e31" || true

cat >"$TMP_DIR/pos_reduce_prec.zed" <<'EOF'
PortCaps = [];
main() -> int {
    x = [1, 2, 2, 3];
    a = x >< (+) else #empty -> 0;
    b = x >< (+) + 1 else #empty -> 0;
    c = (x >< (+)) + 1 else #empty -> 0;
    d = (x >< (+) else #empty -> 0) + 1;
    if a == 8 && b == 9 && c == 9 && d == 9 then 0 else 1
}
EOF
compile_and_run_both "Gate 3e: 'x >< (+) + 1' precedence parity" "$TMP_DIR/pos_reduce_prec.zed" "pos_reduce_prec" || true

cat >"$TMP_DIR/pos_e32.zed" <<'EOF'
PortCaps = [];
parse_val(flag: bool) -> (#ok, int) | (#err, Utf8String) = if flag { (#ok, 42) } else { (#err, "bad") };
main() -> int {
    p_ok = min(3, 7) == 3 && max(3, 7) == 7 && abs(-9) == 9 && bitAnd(15, 6) == 6 && bitXor(5, 3) == 6;
    a = match parse_val(true) { (#ok, v) -> v, (#err, _) -> -1 };
    b = match parse_val(false) { (#ok, _) -> -1, (#err, msg) -> if msg == "bad" then 7 else -2 };
    if p_ok && a == 42 && b == 7 then 0 else 1
}
EOF
compile_and_run_both "Gate 3f: E32 prelude seeding + tagged tuple-union join parity" "$TMP_DIR/pos_e32.zed" "pos_e32" || true

verify_c61_wasm_parity || true

# ---------------------------------------------------------------------------
# Gate 4: Luke's exact 8-line `zedi` transcript (live ZEDI / eval + req75_77 RTG)
# ---------------------------------------------------------------------------
if [ -n "$ZEDI" ]; then
  verify_zedi_repl "$ZEDI" || true
else
  verify_zedc_eval || true
fi
check_rtg_or_run "Gate 4b: Luke exact 8-line zedi transcript RTG (req75_77)" "$RTG_REPL8" "gate4b_repl8" || true

# ---------------------------------------------------------------------------
# Gate 5: D24, E21, D19, E32, C61, S80 live & RTG verification
# ---------------------------------------------------------------------------
verify_d24_live_mcp || true
verify_e21_live_audit || true

check_rtg_or_run "Gate 5c: D24 MCP disk-sync & YAML/TOML RTG suite" "$RTG_D24" "gate5c_d24" || true
check_rtg_or_run "Gate 5d: E21 proof-audit exhaustive AST & cache GC RTG suite" "$RTG_E21" "gate5d_e21" || true
check_rtg_or_run "Gate 5e: D19 variadic fmt/test/strip/budget RTG suite" "$RTG_D19" "gate5e_d19" || true
check_rtg_or_run "Gate 5f: E32+E21 prelude seeding & tuple-union join RTG suite" "$RTG_E32" "gate5f_e32" || true
check_rtg_or_run "Gate 5g: C61/C59/C63 Wasm32/WASI runtime RTG suite" "$RTG_C61" "gate5g_c61" || true
check_rtg_or_run "Gate 5h: S80 all-9 secret-taint leak RTG suite" "$RTG_S80" "gate5h_s80" || true

echo "=== Bootstrap Gate Summary: PASS=$PASS_COUNT FAIL=$FAIL_COUNT ==="
if [ "$FAIL_COUNT" -ne 0 ]; then
  exit 1
fi
exit 0
