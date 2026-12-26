#!/usr/bin/env bash
# Automated fail-closed bootstrap regression gate for `v21` and all future bootstrap rebases.
#
# Usage:
#   ZEDC=/path/to/stage2 bash scripts/test_bootstrap_gate.sh
#   ZEDC=/path/to/zedc ZEDI=/path/to/zedi bash scripts/test_bootstrap_gate.sh
#
# Environment variables:
#   ZEDC          Candidate bootstrap compiler binary (default: /tmp/stage2_latest)
#   ZEDI          Optional multicall `zedi` binary for REPL transcript verification (default: empty)
#   RT_SHIM_O     Prebuilt runtime shim object (default: /tmp/rt_shim_v21.o; compiled on demand if absent)
#   MAIN_SHIM_O   Prebuilt main shim object (default: /tmp/main_shim_p6.o; compiled on demand if absent)
#   CC            C compiler/linker used for linking probes (default: cc)
#   GATE_TIMEOUT  Per-step timeout in seconds (default: 60)

set -euo pipefail

REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
ZEDC="${ZEDC:-/tmp/stage2_latest}"
ZEDI="${ZEDI:-}"
RT_SHIM_O="${RT_SHIM_O:-/tmp/rt_shim_v21.o}"
MAIN_SHIM_O="${MAIN_SHIM_O:-/tmp/main_shim_p6.o}"
CC_BIN="${CC:-cc}"
GATE_TIMEOUT="${GATE_TIMEOUT:-60}"

RTG_TEST="$REPO_ROOT/zed/selfhost/stage1_driver/tests/audit_claude_d8_bootstrap_gate_rtg_tests.zed"
RT_SHIM_C="$REPO_ROOT/zed/selfhost/stage1_driver/rt_shim.c"

TMP_DIR="$(mktemp -d "${TMPDIR:-/tmp}/zed_bootstrap_gate.XXXXXX")"
cleanup() {
  if [ -n "${TMP_DIR:-}" ] && [ -d "$TMP_DIR" ]; then
    rm -rf "$TMP_DIR"
  fi
}
trap cleanup EXIT

PASS_COUNT=0
FAIL_COUNT=0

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

run_timed() {
  if command -v timeout >/dev/null 2>&1; then
    timeout "$GATE_TIMEOUT" "$@"
  else
    "$@"
  fi
}

ensure_shims() {
  if [ ! -f "$RT_SHIM_O" ]; then
    [ -f "$RT_SHIM_C" ] || die "RT_SHIM_O missing ($RT_SHIM_O) and rt_shim.c not found ($RT_SHIM_C)"
    echo "[INFO] Prebuilt RT_SHIM_O not found at $RT_SHIM_O; compiling rt_shim.c into $TMP_DIR/rt_shim.o..."
    RT_SHIM_O="$TMP_DIR/rt_shim.o"
    "$CC_BIN" -O2 -g0 -Wall -Wextra -Werror -fno-strict-aliasing -c "$RT_SHIM_C" -o "$RT_SHIM_O"
  fi

  if [ ! -f "$MAIN_SHIM_O" ]; then
    echo "[INFO] Prebuilt MAIN_SHIM_O not found at $MAIN_SHIM_O; compiling main_shim.c into $TMP_DIR/main_shim.o..."
    local main_c="$TMP_DIR/main_shim.c"
    cat >"$main_c" <<'EOF'
#include <stdint.h>
extern void s1_init_argv(int argc, char **argv);
extern int64_t zed_main(int64_t m);
int main(int argc, char **argv) {
    s1_init_argv(argc, argv);
    return (int)zed_main(0);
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

  if ! run_timed "$ZEDC" emit-obj "$src_path" "$obj_path" >"$log_path" 2>&1; then
    fail_step "$label: emit-obj failed ($(head -n 5 "$log_path" | tr '\n' ' '))"
    return 1
  fi
  if [ ! -s "$obj_path" ]; then
    fail_step "$label: emit-obj produced empty object file $obj_path"
    return 1
  fi

  local -a link_cmd=("$CC_BIN" -O2 -fno-strict-aliasing)
  if [ "$(uname -s)" = "Linux" ]; then
    link_cmd+=(-no-pie)
  fi
  link_cmd+=("$MAIN_SHIM_O" "$RT_SHIM_O" "$obj_path" -o "$bin_path")
  if [ "$(uname -s)" = "Linux" ]; then
    link_cmd+=(-lpthread -ldl)
  fi
  if ! run_timed "${link_cmd[@]}" >"$log_path" 2>&1; then
    fail_step "$label: link failed ($(head -n 5 "$log_path" | tr '\n' ' '))"
    return 1
  fi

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

verify_zedi_repl() {
  local zedi_bin="$1"
  [ -x "$zedi_bin" ] || die "ZEDI is set but not executable: $zedi_bin"

  local transcript
  transcript=$(cat <<'EOF'
x = [1, 2, 2, 3];
x >< (+)
x >< (+) + 1
(x >< (+)) + 1
y = (x >< (+)) + 1;
EOF
)
  local expected
  expected=$(printf '[1, 2, 2, 3]\n8\n9\n9\n9\n')

  local out_path="$TMP_DIR/zedi_batch.out"
  local err_path="$TMP_DIR/zedi_batch.err"
  local rc=0
  printf '%s\n' "$transcript" | ZED_S1_VERIFY_LIVE_ZERO=1 run_timed "$zedi_bin" --batch \
    >"$out_path" 2>"$err_path" || rc=$?
  if [ "$rc" -ne 0 ]; then
    fail_step "Gate 4 (zedi --batch transcript): exited rc=$rc ($(head -n 5 "$err_path" | tr '\n' ' '))"
    return 1
  fi
  local got
  got="$(cat "$out_path")"
  if [ "$got" != "$expected" ]; then
    fail_step "Gate 4 (zedi --batch transcript): output mismatch (got=$(printf '%s' "$got" | tr '\n' '|'))"
    return 1
  fi

  local ev8="" ev9a="" ev9b=""
  ev8="$(ZED_S1_VERIFY_LIVE_ZERO=1 run_timed "$zedi_bin" -e 'x = [1, 2, 2, 3]; x >< (+)' | tr -d '\r\n')" || {
    fail_step "Gate 4 (zedi -e 'x >< (+)'): evaluation failed"
    return 1
  }
  ev9a="$(ZED_S1_VERIFY_LIVE_ZERO=1 run_timed "$zedi_bin" -e 'x = [1, 2, 2, 3]; x >< (+) + 1' | tr -d '\r\n')" || {
    fail_step "Gate 4 (zedi -e 'x >< (+) + 1'): evaluation failed"
    return 1
  }
  ev9b="$(ZED_S1_VERIFY_LIVE_ZERO=1 run_timed "$zedi_bin" -e 'x = [1, 2, 2, 3]; (x >< (+)) + 1' | tr -d '\r\n')" || {
    fail_step "Gate 4 (zedi -e '(x >< (+)) + 1'): evaluation failed"
    return 1
  }
  if [ "$ev8" != "8" ] || [ "$ev9a" != "9" ] || [ "$ev9b" != "9" ]; then
    fail_step "Gate 4 (zedi -e): expected 8/9/9, got '$ev8'/'$ev9a'/'$ev9b'"
    return 1
  fi
  pass_step "Gate 4 (zedi REPL transcript + -e eval: 8/9/9/9 clean, strict zero-leak)"
}

verify_zedc_eval() {
  local probe_out=""
  if ! probe_out="$(run_timed "$ZEDC" eval '1 + 1' 2>/dev/null | tr -d '\r\n')" || [ "$probe_out" != "2" ]; then
    echo "[SKIP] Gate 4 (REPL): ZEDI not provided and ZEDC ($ZEDC) has no 'eval' subcommand"
    return 0
  fi

  local r8="" r9a="" r9b="" r9c=""
  r8="$(run_timed "$ZEDC" eval 'x = [1, 2, 2, 3]; x >< (+)' | tr -d '\r\n')" || {
    fail_step "Gate 4 (zedc eval 'x >< (+)'): failed"
    return 1
  }
  r9a="$(run_timed "$ZEDC" eval 'x = [1, 2, 2, 3]; x >< (+) + 1' | tr -d '\r\n')" || {
    fail_step "Gate 4 (zedc eval 'x >< (+) + 1'): failed"
    return 1
  }
  r9b="$(run_timed "$ZEDC" eval 'x = [1, 2, 2, 3]; (x >< (+)) + 1' | tr -d '\r\n')" || {
    fail_step "Gate 4 (zedc eval '(x >< (+)) + 1'): failed"
    return 1
  }
  r9c="$(run_timed "$ZEDC" eval 'x = [1, 2, 2, 3]; y = (x >< (+)) + 1; y' | tr -d '\r\n')" || {
    fail_step "Gate 4 (zedc eval 'y = (x >< (+)) + 1; y'): failed"
    return 1
  }
  if [ "$r8" != "8" ] || [ "$r9a" != "9" ] || [ "$r9b" != "9" ] || [ "$r9c" != "9" ]; then
    fail_step "Gate 4 (zedc eval): expected 8/9/9/9, got '$r8'/'$r9a'/'$r9b'/'$r9c'"
    return 1
  fi
  pass_step "Gate 4 (zedc eval: Luke's REPL expressions evaluated to 8/9/9/9 cleanly)"
}

echo "=== Zed Automated Bootstrap Regression Gate ==="
echo "ZEDC=$ZEDC"
echo "ZEDI=${ZEDI:-<unset>}"
echo "RT_SHIM_O=$RT_SHIM_O"
echo "MAIN_SHIM_O=$MAIN_SHIM_O"

[ -x "$ZEDC" ] || die "ZEDC compiler binary not executable: $ZEDC"
[ -f "$RTG_TEST" ] || die "missing D8 bootstrap gate RTG test: $RTG_TEST"

ensure_shims

# ---------------------------------------------------------------------------
# Gate 1: Full D8 + bootstrap gate RTG suite (normal + strict zero-leak)
# ---------------------------------------------------------------------------
compile_and_run_both "Gate 1: D8 bootstrap gate RTG suite" "$RTG_TEST" "gate1_d8_rtg" || true

# ---------------------------------------------------------------------------
# Gate 2: Claude critical static-rejection reproducers fail closed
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

cat >"$TMP_DIR/rej_s76_nested.zed" <<'EOF'
PortCaps = [];
take_pos(x: int[1..=10]) -> int = 100 div x;
wrap(x: int) -> int = x + 1;
main() -> int = wrap(take_pos(0));
EOF
expect_check_reject "Gate 2d: S76 out-of-range nested call" "$TMP_DIR/rej_s76_nested.zed" || true

cat >"$TMP_DIR/rej_s76_method.zed" <<'EOF'
PortCaps = [];
struct Box { v: int }
Box.div_by(x: int[1..=10]) -> int = 100 div x + this.v;
main() -> int = Box(v: 1).div_by(0);
EOF
expect_check_reject "Gate 2e: S76 out-of-range method call" "$TMP_DIR/rej_s76_method.zed" || true

cat >"$TMP_DIR/rej_s80_secret.zed" <<'EOF'
PortCaps = [];
pub(v: int) -> int = v;
f(s: int with taint(#secret), n: int) -> int {
    p = (s, n);
    r = if p is (5, _) then 1 else 0;
    pub(r)
}
main() -> int = 0;
EOF
expect_check_reject "Gate 2f: S80 secret leak through pattern test" "$TMP_DIR/rej_s80_secret.zed" || true

cat >"$TMP_DIR/d2_ok.zed" <<'EOF'
PortCaps = [];
main() -> int = 0;
EOF
if ! run_timed "$ZEDC" check "$TMP_DIR/d2_ok.zed" >"$TMP_DIR/d2_ok.log" 2>&1; then
  fail_step "Gate 2g positive control: valid file failed 'check'"
else
  expect_check_reject "Gate 2g: D2 invalid 'check --opt speed'" "$TMP_DIR/d2_ok.zed" --opt speed || true
fi

# ---------------------------------------------------------------------------
# Gate 3: Positive compile+run parity (C54, S87, S90, E30/E31, `><` precedence)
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

# ---------------------------------------------------------------------------
# Gate 4: Optional ZEDI / ZEDC eval REPL transcript verification
# ---------------------------------------------------------------------------
if [ -n "$ZEDI" ]; then
  verify_zedi_repl "$ZEDI" || true
else
  verify_zedc_eval || true
fi

echo "=== Bootstrap Gate Summary: PASS=$PASS_COUNT FAIL=$FAIL_COUNT ==="
if [ "$FAIL_COUNT" -ne 0 ]; then
  exit 1
fi
exit 0
