#!/usr/bin/env bash
# End-to-end Red-Then-Green regression test for Item 114 (Stack overflow guard-page signal handler -> exit 3).
#
# Verifies on x86_64-linux:
#   1. Unbounded recursion `deep(10000000)` exits with status 3 (NOT 139) and prints `error: stack overflow`
#      to stderr at BOTH -O0 and -O2, plus under reduced `ulimit -s 512`.
#   2. Normal program `main() -> int = 42;` exits 42 with empty stderr under
#      `ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1` (and Valgrind 0/0 when valgrind is installed).
#   3. Non-stack SIGSEGV negative controls (null deref, wild deref, PROT_NONE mmap page deref) still exit 139
#      with NO `stack overflow` message.
#   4. Permanent RTG unit suite `v37m_item114_stack_guard_rtg_tests.zed` passes with 0 leaks.
#
# Usage:
#   bash scripts/tests/test_item114_stack_overflow_exit3_rtg.sh
#   ZEDC=/path/to/zedc ZED_PURE_RT_ARCHIVE=/path/to/libzed_rt_pure.a ZED_START_OBJ=/path/to/zed_start.o \
#     bash scripts/tests/test_item114_stack_overflow_exit3_rtg.sh
set -u

REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]:-$0}")/../.." && pwd)"
ZEDC="${ZEDC:-zedc}"
TMP="$(mktemp -d "${TMPDIR:-/tmp}/item114_e2e.XXXXXX")"
trap 'rm -rf --one-file-system --preserve-root=all "$TMP"' EXIT
fails=0

pass() { echo "ok: $*"; }
fail() { echo "FAIL: $*" >&2; fails=$((fails + 1)); }

# Stage fresh libzed_rt_pure.a when caller did not provide one (or when installed archive predates Item 114).
if [ -z "${ZED_PURE_RT_ARCHIVE:-}" ] || [ -z "${ZED_START_OBJ:-}" ]; then
  rt_stage="$TMP/rt_stage"
  comp_path="$(command -v "$ZEDC")"
  if ! bash "$REPO_ROOT/scripts/build_pure_zed_release.sh" stage-pure-rt \
      --stage-dir "$rt_stage" --compiler "$comp_path" --target x86_64-linux --jobs 4 > "$TMP/stage.log" 2>&1; then
    echo "FAIL: stage-pure-rt failed:" >&2
    tail -n 40 "$TMP/stage.log" >&2
    exit 1
  fi
  export ZED_PURE_RT_ARCHIVE="$rt_stage/lib/zed/rt/libzed_rt_pure.a"
  export ZED_START_OBJ="$rt_stage/lib/zed/rt/zed_start.o"
fi

cat > "$TMP/deep.zed" <<'Z'
PortCaps = [];

deep(n: int) -> int = if n == 0 then 0 else 1 + deep(n - 1);

main() -> int = deep(10000000);
Z

cat > "$TMP/ok42.zed" <<'Z'
PortCaps = [];

main() -> int = 42;
Z

cat > "$TMP/neg_null.zed" <<'Z'
PortCaps = [#foreign];

@foreign("c", "__rt_load_u64")
local ld64: (addr: int) -> int;

main() -> int = ld64(0);
Z

cat > "$TMP/neg_wild.zed" <<'Z'
PortCaps = [#foreign];

@foreign("c", "__rt_load_u64")
local ld64: (addr: int) -> int;

main() -> int = ld64(3735928559);
Z

cat > "$TMP/neg_protnone.zed" <<'Z'
PortCaps = [#foreign];

@foreign("c", "__rt_load_u64")
local ld64: (addr: int) -> int;

@foreign("c", "__rt_syscall6")
local sys6: (nr: int, a0: int, a1: int, a2: int, a3: int, a4: int, a5: int) -> int;

main() -> int {
    p = sys6(9, 0, 4096, 0, 34, -1, 0);
    if p <= 0 { 99 } else { ld64(p + 64) }
}
Z

# 1. Stack overflow -> exit 3 + stderr message at -O0 and -O2.
for opt in 0 2; do
  if ! "$ZEDC" build --no-cache "-O$opt" "$TMP/deep.zed" -o "$TMP/deep_o$opt" > "$TMP/build_o$opt.log" 2>&1; then
    fail "deep -O$opt build failed: $(cat "$TMP/build_o$opt.log")"
    continue
  fi
  "$TMP/deep_o$opt" > "$TMP/out_o$opt" 2> "$TMP/err_o$opt"
  rc=$?
  err_txt="$(cat "$TMP/err_o$opt")"
  if [ "$rc" -eq 3 ] && printf '%s' "$err_txt" | grep -Fq "error: stack overflow"; then
    pass "deep -O$opt: exit=3 stderr=$(printf '%q' "$err_txt")"
  else
    fail "deep -O$opt: got exit=$rc stderr=$(printf '%q' "$err_txt") (want exit=3 + 'error: stack overflow')"
  fi
done

# 2. Reduced ulimit -s 512 stack overflow -> exit 3.
if [ -x "$TMP/deep_o2" ]; then
  ( ulimit -s 512 && "$TMP/deep_o2" ) > "$TMP/out_ulim" 2> "$TMP/err_ulim"
  rc=$?
  err_txt="$(cat "$TMP/err_ulim")"
  if [ "$rc" -eq 3 ] && printf '%s' "$err_txt" | grep -Fq "error: stack overflow"; then
    pass "deep -O2 (ulimit -s 512): exit=3 stderr=$(printf '%q' "$err_txt")"
  else
    fail "deep -O2 (ulimit -s 512): got exit=$rc stderr=$(printf '%q' "$err_txt")"
  fi
fi

# 3. Normal exit 42 with strict zero-leak verification (+ Valgrind 0/0).
for opt in 0 2; do
  if ! "$ZEDC" build --no-cache "-O$opt" "$TMP/ok42.zed" -o "$TMP/ok42_o$opt" > "$TMP/build_ok$opt.log" 2>&1; then
    fail "ok42 -O$opt build failed: $(cat "$TMP/build_ok$opt.log")"
    continue
  fi
  ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 "$TMP/ok42_o$opt" > "$TMP/ok_out$opt" 2> "$TMP/ok_err$opt"
  rc=$?
  if [ "$rc" -eq 42 ] && [ ! -s "$TMP/ok_err$opt" ]; then
    pass "ok42 -O$opt: exit=42 leaks=0 stderr=empty"
  else
    fail "ok42 -O$opt: got exit=$rc stderr=$(cat "$TMP/ok_err$opt")"
  fi
done

if command -v valgrind >/dev/null 2>&1 && [ -x "$TMP/ok42_o2" ]; then
  valgrind --error-exitcode=99 --leak-check=full --show-leak-kinds=all \
    "$TMP/ok42_o2" > "$TMP/vg.out" 2> "$TMP/vg.err"
  vrc=$?
  if [ "$vrc" -eq 42 ] && grep -Fq "ERROR SUMMARY: 0 errors from 0 contexts" "$TMP/vg.err" \
      && grep -Fq "in use at exit: 0 bytes in 0 blocks" "$TMP/vg.err"; then
    pass "valgrind ok42 -O2: exit=42 0 errors / 0 bytes in use"
  else
    fail "valgrind ok42 -O2: rc=$vrc log=$(tail -n 15 "$TMP/vg.err")"
  fi
fi

# 4. Negative controls: real non-stack SIGSEGVs must still exit 139 without 'stack overflow'.
for neg in neg_null neg_wild neg_protnone; do
  if ! "$ZEDC" build --no-cache -O2 "$TMP/$neg.zed" -o "$TMP/$neg" > "$TMP/build_$neg.log" 2>&1; then
    fail "$neg build failed: $(cat "$TMP/build_$neg.log")"
    continue
  fi
  "$TMP/$neg" > "$TMP/out_$neg" 2> "$TMP/err_$neg"
  rc=$?
  err_txt="$(cat "$TMP/err_$neg")"
  if [ "$rc" -eq 139 ] && ! printf '%s' "$err_txt" | grep -Fqi "stack overflow"; then
    pass "$neg (negative control): exit=139 no stack-overflow diagnostic"
  else
    fail "$neg (negative control): got exit=$rc stderr=$(printf '%q' "$err_txt") (want exit=139, no stack overflow)"
  fi
done

# 5. Permanent RTG unit suite under strict leak verification.
rtg_src="$REPO_ROOT/zed/prelude/rt_exports_s1_abi/tests/v37m_item114_stack_guard_rtg_tests.zed"
if "$ZEDC" build --no-cache -O2 "$rtg_src" -o "$TMP/rtg_bin" > "$TMP/build_rtg.log" 2>&1; then
  ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 "$TMP/rtg_bin" > "$TMP/rtg.out" 2> "$TMP/rtg.err"
  rrc=$?
  if [ "$rrc" -eq 0 ] && [ ! -s "$TMP/rtg.err" ]; then
    pass "v37m_item114_stack_guard_rtg_tests.zed: exit=0 leaks=0"
  else
    fail "v37m_item114_stack_guard_rtg_tests.zed: exit=$rrc stderr=$(cat "$TMP/rtg.err")"
  fi
else
  fail "v37m_item114_stack_guard_rtg_tests.zed build failed: $(cat "$TMP/build_rtg.log")"
fi

echo "item114 summary: $fails failed"
[ "$fails" -eq 0 ]
