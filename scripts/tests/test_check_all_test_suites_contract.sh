#!/usr/bin/env bash
# Fail-closed behavioral contract self-test for scripts/check_all_test_suites.sh
# (verifies CLAUDE_AUDIT.md T14, T15, T16, T17 and CODEX_AUDIT.md Q1, Q2):
#   (a) Q2: 0 executed tests FAILS closed (empty file, helper-only file, zero exported test_*(),
#       --fail-on-zero-tests on --check-only and --manifest).
#   (b) T15 (FAIL cases): exit_zero returning nonzero/256 FAILS; pass-count main returning 0
#       (frames_lookback.zed bug) or partial count (9/10) FAILS; high-value sentinel (>255)
#       returning wrong value FAILS; uncalled test_*() -> bool returning 0 FAILS; standalone
#       no-main test_*() -> bool returning 0 FAILS; ambiguous main FAILS closed;
#       --exit-convention strict rejects nonzero-pass conventions.
#   (c) T14/T15/T17 (PASS cases): exit_zero returning 0 PASSES; count_true([10]) returning 10
#       (forward_mode_jvp.zed fix) PASSES; [4].where(b -> b).len returning 4 PASSES;
#       >255 sentinel (3456) PASSES with exact int64_t check (no POSIX 8-bit truncation);
#       explicit // expect-exit: 42 PASSES; standalone no-main test_*() -> bool PASSES;
#       main() + uncalled test_*() -> bool PASSES when both succeed.
#   (d) T16 (Reject fixtures): exact E_CODE boundary matching (E_TYPE rejects E_TYPE_MISMATCH);
#       multi-directive expect-reject + expect-repair verifies both code and repair atom;
#       expect-span / expect-order metadata parsed cleanly; empty marker fails closed
#       (EMPTY_REJECT_MARKER); missing marker under /reject/ fails closed; sibling helper
#       with zed.manifest skipped cleanly; UTF-8 BOM marker parsed cleanly; UNEXPECTED_PASS fails.
set -euo pipefail

SCRIPT_DIR="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd -- "$SCRIPT_DIR/../.." && pwd)"
HARNESS="$REPO_ROOT/scripts/check_all_test_suites.sh"

CC_BIN="${CC:-}"
if [ -z "$CC_BIN" ]; then
  for cand in gcc clang cc; do
    if command -v "$cand" >/dev/null 2>&1; then
      CC_BIN="$cand"
      break
    fi
  done
fi
[ -n "$CC_BIN" ] || { echo "ERROR: C compiler required" >&2; exit 1; }

TMP_ROOT="$(mktemp -d "${TMPDIR:-/tmp}/test_check_all_contract.XXXXXX")"
cleanup() {
  if [ -n "${TMP_ROOT:-}" ] && [ "$TMP_ROOT" != "/" ] && [ -d "$TMP_ROOT" ]; then
    rm -rf -- "$TMP_ROOT"
  fi
}
trap 'exit 129' HUP
trap 'exit 130' INT
trap 'exit 143' TERM
trap cleanup EXIT

PASS_CNT=0
pass() {
  PASS_CNT=$((PASS_CNT + 1))
  printf 'PASS [%d]: %s\n' "$PASS_CNT" "$*"
}

fail() {
  printf 'FAIL: %s\n' "$*" >&2
  exit 1
}

# 0. Syntax gate
bash -n "$HARNESS" || fail "bash -n scripts/check_all_test_suites.sh failed"
pass "bash -n scripts/check_all_test_suites.sh"

# Build lightweight mock runtime shim (hermetic, zero repo rt_shim compile cost)
MOCK_RT_C="$TMP_ROOT/mock_rt.c"
MOCK_RT_O="$TMP_ROOT/mock_rt.o"
printf 'void s1_init_argv(int argc, char **argv) { (void)argc; (void)argv; }\n' > "$MOCK_RT_C"
"$CC_BIN" -O2 -Wall -Wextra -Werror -c "$MOCK_RT_C" -o "$MOCK_RT_O"

# Build hermetic mock compiler supporting:
#   - `check`: controlled via `// MOCK_CHECK_RC=<N>` and `// MOCK_CHECK_MSG=<msg>`
#   - `emit-obj`: emits real C-compiled ELF/Mach-O object defining `zed_main` (controlled by
#     `// MOCK_MAIN_RC=<int64>`) and any `// MOCK_TEST_FN=<name>:<int64>` symbols.
MOCK_CC="$TMP_ROOT/mock_zedc.sh"
cat > "$MOCK_CC" <<EOF
#!/usr/bin/env bash
set -euo pipefail
cmd="\$1"; shift
if [ "\$cmd" = "check" ]; then
  src="\$1"
  rc="\$(sed -n 's|^.*MOCK_CHECK_RC=||p' "\$src" | head -n 1)"
  msg="\$(sed -n 's|^.*MOCK_CHECK_MSG=||p' "\$src" | head -n 1)"
  if [ -n "\$msg" ]; then
    printf '%s\n' "\$msg" >&2
  fi
  exit "\${rc:-0}"
elif [ "\$cmd" = "emit-obj" ]; then
  if [ "\${1:-}" = "--target" ]; then shift 2; fi
  src="\$1"; out="\$2"
  tmpc="\${out}.c"
  {
    printf '#include <stdint.h>\n'
    if grep -qE '^main[[:space:]]*\(' "\$src"; then
      mrc="\$(sed -n 's|^.*MOCK_MAIN_RC=||p' "\$src" | head -n 1)"
      printf 'int64_t zed_main(int64_t m) { (void)m; return INT64_C(%s); }\n' "\${mrc:-0}"
    fi
    while IFS= read -r spec; do
      [ -n "\$spec" ] || continue
      fn="\${spec%%:*}"
      val="\${spec#*:}"
      printf 'int64_t %s(void) { return INT64_C(%s); }\n' "\$fn" "\$val"
    done < <(sed -n 's|^.*MOCK_TEST_FN=||p' "\$src")
  } > "\$tmpc"
  "$CC_BIN" -O2 -Wall -Wextra -Werror -c "\$tmpc" -o "\$out"
  rm -f "\$tmpc"
  exit 0
fi
exit 2
EOF
chmod 0755 "$MOCK_CC"

run_harness() {
  bash "$HARNESS" --compiler "$MOCK_CC" --cc "$CC_BIN" --rt-shim "$MOCK_RT_O" --timeout 30 "$@"
}

# ============================================================================
# (a) Q2: 0 tests MUST FAIL CLOSED
# ============================================================================
F_EMPTY="$TMP_ROOT/empty.zed"
F_HELPER="$TMP_ROOT/helper_only.zed"
F_ZERO_SYM="$TMP_ROOT/zero_exported_tests.zed"
printf '// empty file with zero declarations\n' > "$F_EMPTY"
printf 'PortCaps = [];\nhelper(x: int) -> int = x + 1;\n' > "$F_HELPER"
printf 'PortCaps = [];\ntest_missing_sym() -> bool = true;\n' > "$F_ZERO_SYM"

out=""
if out="$(run_harness --run-tests --file "$F_EMPTY" 2>&1)"; then
  fail "(a) Q2: --run-tests on empty file unexpectedly exited 0: $out"
fi
printf '%s\n' "$out" | grep -q 'fail-closed (Q2)' || fail "(a) Q2: missing Q2 diagnostic for empty file: $out"

if out="$(run_harness --run-tests --file "$F_HELPER" 2>&1)"; then
  fail "(a) Q2: --run-tests on helper-only file unexpectedly exited 0: $out"
fi
printf '%s\n' "$out" | grep -q 'fail-closed (Q2).*executed 0 tests' || fail "(a) Q2: missing Q2 executed=0 diagnostic for helper-only file: $out"

if out="$(run_harness --run-tests --fail-on-zero-tests --file "$F_HELPER" 2>&1)"; then
  fail "(a) Q2: --run-tests --fail-on-zero-tests on helper-only file unexpectedly exited 0"
fi

if out="$(run_harness --run-tests --file "$F_ZERO_SYM" 2>&1)"; then
  fail "(a) Q2: no-main test_*() file with 0 exported symbols unexpectedly passed: $out"
fi
printf '%s\n' "$out" | grep -q 'ZERO_TESTS_EXECUTED' || fail "(a) Q2: missing ZERO_TESTS_EXECUTED marker: $out"

grep -q 'RUN_TESTS_SUMMARY:.*executed=0' <<< "$out" || fail "an unlinked test was counted as executed: $out"

F_PARTIAL_SYMS="$TMP_ROOT/partial_exports.zed"
cat > "$F_PARTIAL_SYMS" <<'EOF'
PortCaps = [];
// MOCK_TEST_FN=test_present:1
test_present() -> bool = true;
test_missing() -> bool = false;
EOF
if out="$(run_harness --run-tests --file "$F_PARTIAL_SYMS" 2>&1)"; then
  fail "suite silently passed despite a missing test export"
fi
grep -q 'MISSING_TEST_EXPORT.*test_missing' <<< "$out" || fail "missing named export diagnostic: $out"

if out="$(run_harness --check-only --fail-on-zero-tests --file "$F_EMPTY" 2>&1)"; then
  fail "(a) Q2: --check-only --fail-on-zero-tests on empty file unexpectedly exited 0: $out"
fi
printf '%s\n' "$out" | grep -q 'fail-closed (Q2)' || fail "(a) Q2: missing Q2 diagnostic for --check-only --fail-on-zero-tests: $out"

if out="$(bash "$HARNESS" --manifest --fail-on-zero-tests --file "$F_EMPTY" 2>&1)"; then
  fail "(a) Q2: --manifest --fail-on-zero-tests on empty file unexpectedly exited 0: $out"
fi
printf '%s\n' "$out" | grep -q 'fail-closed (Q2)' || fail "(a) Q2: missing Q2 diagnostic for --manifest --fail-on-zero-tests: $out"
pass "(a) Q2: 0 tests fails closed across --run-tests, --check-only --fail-on-zero-tests, --manifest --fail-on-zero-tests, and 0-symbol test_*"

# ============================================================================
# (b) T15: Failing tests MUST FAIL (including 0-return pass-count tests!)
# ============================================================================
# b1. Standard exit_zero test returning nonzero (7) and 256 (mod-256 wrap guard)
F_ZERO_FAIL="$TMP_ROOT/zero_fail.zed"
F_ZERO_256="$TMP_ROOT/zero_256.zed"
printf 'PortCaps = [];\n// MOCK_MAIN_RC=7\nmain() -> int = if !ok() { 7 } else { 0 };\n' > "$F_ZERO_FAIL"
printf 'PortCaps = [];\n// MOCK_MAIN_RC=256\nmain() -> int = 256;\n' > "$F_ZERO_256"

if out="$(run_harness --run-tests --file "$F_ZERO_FAIL" 2>&1)"; then
  fail "(b1) T15: exit_zero test returning 7 unexpectedly passed"
fi
printf '%s\n' "$out" | grep -q 'RUN_FAIL' || fail "(b1) T15: expected RUN_FAIL: $out"

if out="$(run_harness --run-tests --file "$F_ZERO_256" 2>&1)"; then
  fail "(b1) T15: exit_zero test returning 256 wrapped to 0 instead of failing"
fi
printf '%s\n' "$out" | grep -q 'RUN_FAIL' || fail "(b1) T15: expected RUN_FAIL on 256: $out"

# b2. frames_lookback.zed bug: [4 tests].where(b -> b).len returning 0 (0 of 4 passed!) MUST FAIL!
F_WHERE_ZERO="$TMP_ROOT/frames_lookback_fail0.zed"
cat > "$F_WHERE_ZERO" <<'EOF'
PortCaps = [];
// MOCK_MAIN_RC=0
test_a() -> bool = false;
test_b() -> bool = false;
test_c() -> bool = false;
test_d() -> bool = false;
main() -> int = [test_a(), test_b(), test_c(), test_d()].where(b -> b).len;
EOF
if out="$(run_harness --run-tests --file "$F_WHERE_ZERO" 2>&1)"; then
  fail "(b2) T15: pass-count .where().len test returning 0 (0/4) FALSELY PASSED!"
fi
printf '%s\n' "$out" | grep -q 'ZED_CONTRACT_FAIL: zed_main returned 0, expected 4' \
  || fail "(b2) T15: expected exact ZED_CONTRACT_FAIL (0 vs 4), got: $out"

# b3. Partial failure: count_true([10]) returning 9 of 10 MUST FAIL!
F_COUNT_PARTIAL="$TMP_ROOT/count_true_partial.zed"
cat > "$F_COUNT_PARTIAL" <<'EOF'
PortCaps = [];
// MOCK_MAIN_RC=9
main() -> int = count_true([
    t1(), t2(), t3(), t4(), t5(),
    t6(), t7(), t8(), t9(), t10(),
]);
EOF
if out="$(run_harness --run-tests --file "$F_COUNT_PARTIAL" 2>&1)"; then
  fail "(b3) T15: count_true([10]) returning 9/10 unexpectedly passed!"
fi
printf '%s\n' "$out" | grep -q 'ZED_CONTRACT_FAIL: zed_main returned 9, expected 10' \
  || fail "(b3) T15: expected exact ZED_CONTRACT_FAIL (9 vs 10), got: $out"

# b4. High-value sentinel (>255): if ok() then 3456 else 0 returning 0 or 123 MUST FAIL!
F_HIGH_FAIL="$TMP_ROOT/high_sentinel_fail.zed"
printf 'PortCaps = [];\n// MOCK_MAIN_RC=0\nmain() -> int = if diagnostics_ok() then 3456 else 0;\n' > "$F_HIGH_FAIL"
if out="$(run_harness --run-tests --file "$F_HIGH_FAIL" 2>&1)"; then
  fail "(b4) T15: >255 sentinel returning 0 unexpectedly passed!"
fi
printf '%s\n' "$out" | grep -q 'ZED_CONTRACT_FAIL: zed_main returned 0, expected 3456' \
  || fail "(b4) T15: expected ZED_CONTRACT_FAIL (0 vs 3456), got: $out"

# b5. Uncalled test_*() -> bool returning 0 MUST FAIL even when main() passes (T17)!
F_UNCALLED_FAIL="$TMP_ROOT/uncalled_test_fail.zed"
cat > "$F_UNCALLED_FAIL" <<'EOF'
PortCaps = [];
// MOCK_MAIN_RC=0
// MOCK_TEST_FN=zed$entry$test_forgotten_bug:0
test_forgotten_bug() -> bool = false;
local unused_helper() -> bool = test_forgotten_bug();
main() -> int = 0;
EOF
if out="$(run_harness --run-tests --file "$F_UNCALLED_FAIL" 2>&1)"; then
  fail "(b5) T17: uncalled failing test_forgotten_bug() was silently ignored!"
fi
printf '%s\n' "$out" | grep -q 'ZED_TEST_FN_FAIL: test_forgotten_bug returned 0, expected 1' \
  || fail "(b5) T17: expected ZED_TEST_FN_FAIL for uncalled test_*, got: $out"

# b6. Standalone no-main test_*() -> bool returning 0 MUST FAIL (T14)!
F_NOMAIN_FAIL="$TMP_ROOT/nomain_test_fail.zed"
cat > "$F_NOMAIN_FAIL" <<'EOF'
PortCaps = [];
// MOCK_TEST_FN=test_unit_pass:1
// MOCK_TEST_FN=test_unit_fail:0
test_unit_pass() -> bool = true;
test_unit_fail() -> bool = false;
EOF
if out="$(run_harness --run-tests --file "$F_NOMAIN_FAIL" 2>&1)"; then
  fail "(b6) T14: standalone no-main test_*() returning 0 unexpectedly passed!"
fi
printf '%s\n' "$out" | grep -q 'ZED_TEST_FN_FAIL: test_unit_fail returned 0, expected 1' \
  || fail "(b6) T14: expected ZED_TEST_FN_FAIL for standalone test_unit_fail, got: $out"

# b7. Ambiguous checksum main() with no test_*() MUST FAIL CLOSED (never blindly pass on 0 or nonzero!)
F_AMBIG="$TMP_ROOT/ambiguous_checksum.zed"
printf 'PortCaps = [];\n// MOCK_MAIN_RC=0\nmain() -> int = checksum_a() + checksum_b();\n' > "$F_AMBIG"
if out="$(run_harness --run-tests --file "$F_AMBIG" 2>&1)"; then
  fail "(b7) T15: ambiguous checksum main() returning 0 unexpectedly passed!"
fi
printf '%s\n' "$out" | grep -q 'CONTRACT_AMBIGUOUS' \
  || fail "(b7) T15: expected CONTRACT_AMBIGUOUS, got: $out"

# b8. --exit-convention strict rejects nonzero-pass conventions fail-closed
F_STRICT_NONZERO="$TMP_ROOT/strict_nonzero.zed"
printf 'PortCaps = [];\n// MOCK_MAIN_RC=10\nmain() -> int = count_true([t1(), t2(), t3(), t4(), t5(), t6(), t7(), t8(), t9(), t10()]);\n' > "$F_STRICT_NONZERO"
if out="$(run_harness --run-tests --exit-convention strict --file "$F_STRICT_NONZERO" 2>&1)"; then
  fail "(b8) T15: --exit-convention strict did not reject nonzero-pass convention!"
fi
printf '%s\n' "$out" | grep -q 'NONZERO_PASS_CONVENTION' \
  || fail "(b8) T15: expected NONZERO_PASS_CONVENTION under strict, got: $out"
pass "(b) T14/T15/T17: all 8 failing test scenarios FAIL closed with exact diagnostics"

# ============================================================================
# (c) T14/T15/T17: Passing tests MUST PASS (including exact pass-count & >255!)
# ============================================================================
F_PASS_ZERO="$TMP_ROOT/pass_zero.zed"
F_PASS_COUNT10="$TMP_ROOT/forward_mode_jvp_pass10.zed"
F_PASS_WHERE4="$TMP_ROOT/where_len_pass4.zed"
F_PASS_HIGH3456="$TMP_ROOT/high_sentinel_pass3456.zed"
F_PASS_EXP42="$TMP_ROOT/explicit_expect_exit_42.zed"
F_PASS_NOMAIN="$TMP_ROOT/nomain_test_pass.zed"
F_PASS_UNCALLED="$TMP_ROOT/uncalled_test_pass.zed"

printf 'PortCaps = [];\n// MOCK_MAIN_RC=0\nmain() -> int = if all_ok() { 0 } else { 1 };\n' > "$F_PASS_ZERO"
cat > "$F_PASS_COUNT10" <<'EOF'
PortCaps = [];
// MOCK_MAIN_RC=10
main() -> int = count_true([
    t1(), t2(), t3(), t4(), t5(),
    t6(), t7(), t8(), t9(), t10(),
]);
EOF
printf 'PortCaps = [];\n// MOCK_MAIN_RC=4\nmain() -> int = [t1(), t2(), t3(), t4()].where(b -> b).len;\n' > "$F_PASS_WHERE4"
printf 'PortCaps = [];\n// MOCK_MAIN_RC=3456\nmain() -> int = if diagnostics_ok() then 3456 else 0;\n' > "$F_PASS_HIGH3456"
printf '// expect-exit: 42\nPortCaps = [];\n// MOCK_MAIN_RC=42\nmain() -> int = compute_checksum();\n' > "$F_PASS_EXP42"
cat > "$F_PASS_NOMAIN" <<'EOF'
PortCaps = [];
// MOCK_TEST_FN=test_alpha:1
// MOCK_TEST_FN=test_beta:1
test_alpha() -> bool = true;
test_beta() -> bool = true;
EOF
cat > "$F_PASS_UNCALLED" <<'EOF'
PortCaps = [];
// MOCK_MAIN_RC=0
// MOCK_TEST_FN=test_extra_ok:1
test_extra_ok() -> bool = true;
main() -> int = 0;
EOF

pass_out="$(run_harness --run-tests --fail-on-zero-tests \
  --file "$F_PASS_ZERO" \
  --file "$F_PASS_COUNT10" \
  --file "$F_PASS_WHERE4" \
  --file "$F_PASS_HIGH3456" \
  --file "$F_PASS_EXP42" \
  --file "$F_PASS_NOMAIN" \
  --file "$F_PASS_UNCALLED")" \
  || fail "(c) T14/T15: passing test bundle failed: $pass_out"
printf '%s\n' "$pass_out" | grep -q 'RUN_TESTS_SUMMARY:.*executed=7 passed=7 checked_only=0.*failed=0' \
  || fail "(c) T14/T15: unexpected PASS summary: $pass_out"
pass "(c) T14/T15/T17: all 7 passing test conventions PASS (exit_zero, count_true=10, where.len=4, 3456>255, expect-exit=42, no-main test_*, uncalled test_*)"

# ============================================================================
# (d) T16: Reject-fixture marker parsing & token-boundary matching
# ============================================================================
REJ_DIR="$TMP_ROOT/reject"
REJ_MULTI_DIR="$TMP_ROOT/reject/cap_manifest_case"
mkdir -p "$REJ_DIR" "$REJ_MULTI_DIR"

# d1. Exact diagnostic code match passes
R_OK="$REJ_DIR/exact_ok.zed"
printf '//! expect-reject: E_TYPE_MISMATCH\n// MOCK_CHECK_RC=1\n// MOCK_CHECK_MSG=check error: E_TYPE_MISMATCH: expected int\nmain() -> int = 0;\n' > "$R_OK"

# d2. Multi-directive expect-repair passes when BOTH code and repair atom are present
R_REPAIR_OK="$REJ_DIR/repair_ok.zed"
printf '//! expect-reject: E_UNHANDLED_FAILURE expect-repair: #divByZero\n// MOCK_CHECK_RC=1\n// MOCK_CHECK_MSG=check error: E_UNHANDLED_FAILURE: unhandled `#divByZero` in `/`\n' > "$R_REPAIR_OK"

# d3. Multi-directive expect-span / expect-order strips metadata cleanly
R_SPAN_OK="$REJ_DIR/span_ok.zed"
printf '//! expect-reject: E_RETURN_TYPE_MISMATCH expect-span: 6:27\n// MOCK_CHECK_RC=1\n// MOCK_CHECK_MSG=check error: E_RETURN_TYPE_MISMATCH: bad return\n' > "$R_SPAN_OK"

# d4. UTF-8 BOM + triple-slash marker parses cleanly
R_BOM_OK="$REJ_DIR/bom_ok.zed"
printf '\xef\xbb\xbf/// expect-check-error: E_CAP_UNGRANTED\n// MOCK_CHECK_RC=1\n// MOCK_CHECK_MSG=check error: E_CAP_UNGRANTED: clock denied\n' > "$R_BOM_OK"

# d5. Multi-file reject helper with zed.manifest skipped cleanly alongside entrypoint
printf 'version = "0.1.0";\n' > "$REJ_MULTI_DIR/zed.manifest"
printf '//! expect-reject: E_CAP_UNGRANTED\n// MOCK_CHECK_RC=1\n// MOCK_CHECK_MSG=check error: E_CAP_UNGRANTED: denied\n' > "$REJ_MULTI_DIR/entry.zed"
printf '//! Helper unit without marker\nhelper() -> int = 1;\n' > "$REJ_MULTI_DIR/helper.zed"

rej_ok_out="$(run_harness --check-only \
  --file "$R_OK" \
  --file "$R_REPAIR_OK" \
  --file "$R_SPAN_OK" \
  --file "$R_BOM_OK" \
  --file "$REJ_MULTI_DIR/entry.zed" \
  --file "$REJ_MULTI_DIR/helper.zed")" \
  || fail "(d1-d5) T16: valid reject fixtures failed: $rej_ok_out"
printf '%s\n' "$rej_ok_out" | grep -q 'CHECK_ONLY_SUMMARY:.*expected_fail=5 skipped=1.*wrong_error=0 missing_marker=0 empty_marker=0' \
  || fail "(d1-d5) T16: unexpected reject summary: $rej_ok_out"

# A matching diagnostic must still fail when the compiler terminates abnormally.
R_CRASH="$REJ_DIR/crash.zed"
printf '//! expect-reject: E_TYPE_MISMATCH\n// MOCK_CHECK_RC=139\n// MOCK_CHECK_MSG=E_TYPE_MISMATCH\n' > "$R_CRASH"
if out="$(run_harness --check-only --file "$R_CRASH" 2>&1)"; then
  fail "a signalled compiler exit after a matching diagnostic was accepted"
fi
grep -q "compiler terminated abnormally.*139" <<< "$out" || fail "missing crash diagnostic: $out"

# d6. Token-boundary guard: E_TYPE MUST NOT falsely match E_TYPE_MISMATCH!
R_SUBSTR="$REJ_DIR/substr_trap.zed"
printf '//! expect-reject: E_TYPE\n// MOCK_CHECK_RC=1\n// MOCK_CHECK_MSG=check error: E_TYPE_MISMATCH: wrong code\n' > "$R_SUBSTR"
if out="$(run_harness --check-only --file "$R_SUBSTR" 2>&1)"; then
  fail "(d6) T16: E_TYPE falsely matched substring of E_TYPE_MISMATCH!"
fi
printf '%s\n' "$out" | grep -q 'WRONG_ERROR' || fail "(d6) T16: expected WRONG_ERROR on prefix mismatch: $out"

# d7. Missing expect-repair atom MUST fail as WRONG_ERROR!
R_REPAIR_MISS="$REJ_DIR/repair_miss.zed"
printf '//! expect-reject: E_UNHANDLED_FAILURE expect-repair: #outOfBounds\n// MOCK_CHECK_RC=1\n// MOCK_CHECK_MSG=check error: E_UNHANDLED_FAILURE: unhandled `#divByZero`\n' > "$R_REPAIR_MISS"
if out="$(run_harness --check-only --file "$R_REPAIR_MISS" 2>&1)"; then
  fail "(d7) T16: missing expect-repair atom #outOfBounds falsely passed!"
fi
printf '%s\n' "$out" | grep -q 'WRONG_ERROR' || fail "(d7) T16: expected WRONG_ERROR on missing repair atom: $out"

# d8. Empty marker (`// expect-reject:`) MUST fail closed as EMPTY_REJECT_MARKER!
R_EMPTY_MARKER="$REJ_DIR/empty_marker.zed"
printf '//! expect-reject:\n// MOCK_CHECK_RC=1\n// MOCK_CHECK_MSG=some random error\n' > "$R_EMPTY_MARKER"
if out="$(run_harness --check-only --file "$R_EMPTY_MARKER" 2>&1)"; then
  fail "(d8) T16: empty expect-reject marker unexpectedly passed!"
fi
printf '%s\n' "$out" | grep -q 'EMPTY_REJECT_MARKER' || fail "(d8) T16: expected EMPTY_REJECT_MARKER: $out"

# d9. Missing marker under /reject/ MUST fail closed as MISSING_REJECT_MARKER!
R_NO_MARKER="$REJ_DIR/no_marker.zed"
printf '// no marker here\nmain() -> int = 0;\n' > "$R_NO_MARKER"
if out="$(run_harness --check-only --file "$R_NO_MARKER" 2>&1)"; then
  fail "(d9) T16: missing reject marker unexpectedly passed!"
fi
printf '%s\n' "$out" | grep -q 'MISSING_REJECT_MARKER' || fail "(d9) T16: expected MISSING_REJECT_MARKER: $out"

# d10. Accepted reject fixture (rc=0) MUST fail closed as UNEXPECTED_PASS!
R_UNEXP_PASS="$REJ_DIR/unexp_pass.zed"
printf '//! expect-reject: E_COST_MEMORY_CONTRACT\n// MOCK_CHECK_RC=0\n' > "$R_UNEXP_PASS"
if out="$(run_harness --check-only --file "$R_UNEXP_PASS" 2>&1)"; then
  fail "(d10) T16: reject fixture returning rc=0 unexpectedly passed!"
fi
printf '%s\n' "$out" | grep -q 'UNEXPECTED_PASS' || fail "(d10) T16: expected UNEXPECTED_PASS: $out"
pass "(d) T16: reject-fixture matching, boundary guard, expect-repair, BOM, helper skip, and negative controls verified"

echo "ALL_CHECK_ALL_TEST_SUITES_CONTRACT_TESTS_PASSED (${PASS_CNT} groups)"
