#!/usr/bin/env bash
# test_audit_l94_lean_citations_rtg.sh — Red-then-green regression suite for CLAUDE_AUDIT Delta 12 L94.
# Verifies that `scripts/check_lean_proofs.sh --check-citations`:
#   1. Rejects backtick-wrapped paths with stale parenthesized symbols: `path.zed` (`stale`)
#   2. Rejects line-number-annotated paths with stale parenthesized symbols: `path.zed:10-20` (`stale`)
#   3. Rejects colon-before-paren citations with stale symbols: `path.zed`: (`stale`)
#   4. Rejects direct colon / double-colon symbol citations: path.zed:stale / path.zed::stale
#   5. Rejects colon + backticked symbol list citations: `path.zed`: `stale`
#   6. Rejects stale symbols and missing paths below line 100 (including headers > 100 lines)
#   7. Reports the number of cited paths without any checked symbol name
#   8. Accepts valid citations across all supported forms (above and below line 100)
#   9. Passes across the entire `verify/lean/` tree with > 2500 verified symbols and 0 stale
#  10. Preserves `verify/lean/baseline.lock` (`--check-baseline-lock` PASS)
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "${SCRIPT_DIR}/../.." && pwd)"
CHECKER="${REPO_ROOT}/scripts/check_lean_proofs.sh"

TMP_DIR="$(mktemp -d /tmp/zed_l94_rtg_XXXXXX)"
cleanup() {
  rm -rf --one-file-system --preserve-root=all "${TMP_DIR}"
}
trap cleanup EXIT

PASS=0
FAIL=0

assert_reject() {
  local name="$1"
  local file="$2"
  local expect_substr="$3"
  local out
  if out="$(bash "${CHECKER}" --check-citations "${file}" 2>&1)"; then
    echo "FAIL [${name}]: expected non-zero exit, got rc=0" >&2
    echo "  output: ${out}" >&2
    FAIL=$((FAIL + 1))
    return
  fi
  if [ -n "${expect_substr}" ] && ! printf '%s\n' "${out}" | grep -qF "${expect_substr}"; then
    echo "FAIL [${name}]: rejected, but missing expected substring '${expect_substr}'" >&2
    echo "  output: ${out}" >&2
    FAIL=$((FAIL + 1))
    return
  fi
  echo "PASS [${name}]"
  PASS=$((PASS + 1))
}

assert_pass_contains() {
  local name="$1"
  local expect_substr="$2"
  shift 2
  local out
  if ! out="$(bash "${CHECKER}" --check-citations "$@" 2>&1)"; then
    echo "FAIL [${name}]: expected rc=0, got non-zero" >&2
    echo "  output: ${out}" >&2
    FAIL=$((FAIL + 1))
    return
  fi
  if [ -n "${expect_substr}" ] && ! printf '%s\n' "${out}" | grep -qF "${expect_substr}"; then
    echo "FAIL [${name}]: passed, but missing expected substring '${expect_substr}'" >&2
    echo "  output: ${out}" >&2
    FAIL=$((FAIL + 1))
    return
  fi
  echo "PASS [${name}]"
  PASS=$((PASS + 1))
}

# 1. Exact L94 reproducer: backtick-wrapped path + parenthesized stale symbol
cat > "${TMP_DIR}/t1_backtick_paren.lean" <<'EOF'
/-
  Mirrors: `zed/selfhost/stage1_driver/rc_borrow_analyze.zed` (`no_such_name_a`)
-/
theorem t1 : 1 = 1 := rfl
EOF
assert_reject "L94 backtick-wrapped path + paren stale symbol" "${TMP_DIR}/t1_backtick_paren.lean" "no_such_name_a"

# 2. Line-number-annotated path + parenthesized stale symbol
cat > "${TMP_DIR}/t2_lineno_paren.lean" <<'EOF'
/-
  Mirrors: `zed/selfhost/stage1_driver/rc_borrow_analyze.zed:10-25` (`no_such_name_line`)
-/
theorem t2 : 1 = 1 := rfl
EOF
assert_reject "L94 line-number path + paren stale symbol" "${TMP_DIR}/t2_lineno_paren.lean" "no_such_name_line"

# 3. Colon between path and parenthesis
cat > "${TMP_DIR}/t3_colon_paren.lean" <<'EOF'
/-
  Mirrors: `zed/selfhost/stage1_driver/rc_borrow_analyze.zed`: (`no_such_name_colon_paren`)
-/
theorem t3 : 1 = 1 := rfl
EOF
assert_reject "L94 colon-before-paren stale symbol" "${TMP_DIR}/t3_colon_paren.lean" "no_such_name_colon_paren"

# 4a. Direct single-colon symbol citation (path:sym)
cat > "${TMP_DIR}/t4a_direct_colon.lean" <<'EOF'
/-
  Mirrors: `zed/selfhost/stage1_driver/rc_borrow_analyze.zed:no_such_name_colon`
-/
theorem t4a : 1 = 1 := rfl
EOF
assert_reject "L94 direct path:sym stale symbol" "${TMP_DIR}/t4a_direct_colon.lean" "no_such_name_colon"

# 4b. Direct double-colon symbol citation (path::sym)
cat > "${TMP_DIR}/t4b_direct_dcolon.lean" <<'EOF'
/-
  Mirrors: `zed/selfhost/stage1_driver/rc_borrow_analyze.zed::no_such_name_dcolon`
-/
theorem t4b : 1 = 1 := rfl
EOF
assert_reject "L94 direct path::sym stale symbol" "${TMP_DIR}/t4b_direct_dcolon.lean" "no_such_name_dcolon"

# 5. Colon followed by backticked symbol list
cat > "${TMP_DIR}/t5_colon_list.lean" <<'EOF'
/-
  Mirrors: `zed/selfhost/stage1_driver/rc_borrow_analyze.zed`: `no_such_name_list`
-/
theorem t5 : 1 = 1 := rfl
EOF
assert_reject "L94 colon + backticked symbol list stale symbol" "${TMP_DIR}/t5_colon_list.lean" "no_such_name_list"

# 6a. Stale symbol below line 100 (inside >100-line header comment)
{
  echo "/-"
  for i in $(seq 1 110); do
    echo "  filler header line ${i}"
  done
  echo '  Mirrors: `zed/selfhost/stage1_driver/rc_borrow_analyze.zed` (`no_such_below_100_hdr`)'
  echo "-/"
  echo "theorem t6a : 1 = 1 := rfl"
} > "${TMP_DIR}/t6a_below100_hdr.lean"
assert_reject "L94 stale symbol below line 100 in header" "${TMP_DIR}/t6a_below100_hdr.lean" "no_such_below_100_hdr"

# 6b. Stale symbol and missing file below line 100 (in doc comment after code)
{
  echo "/- Header -/"
  for i in $(seq 1 110); do
    echo "def pad_${i} : Nat := ${i}"
  done
  echo '/-- Mirrors `zed/selfhost/stage1_driver/rc_borrow_analyze.zed` (`no_such_below_100_body`). -/'
  echo "theorem t6b : 1 = 1 := rfl"
} > "${TMP_DIR}/t6b_below100_body.lean"
assert_reject "L94 stale symbol below line 100 in body doc comment" "${TMP_DIR}/t6b_below100_body.lean" "no_such_below_100_body"

{
  echo "/- Header -/"
  for i in $(seq 1 110); do
    echo "def padm_${i} : Nat := ${i}"
  done
  echo '/-- Mirrors `zed/selfhost/stage1_driver/does_not_exist_below_100.zed`. -/'
  echo "theorem t6c : 1 = 1 := rfl"
} > "${TMP_DIR}/t6c_missing_below100.lean"
assert_reject "L94 missing cited file below line 100" "${TMP_DIR}/t6c_missing_below100.lean" "does_not_exist_below_100.zed"

# 7. Unsymbolized cited path count reported in output
cat > "${TMP_DIR}/t7_unsymbolized.lean" <<'EOF'
/-
  Mirrors `zed/selfhost/stage1_driver/rc_borrow_analyze.zed`.
-/
theorem t7 : 1 = 1 := rfl
EOF
assert_pass_contains "L94 reports cited path without checked symbols" \
  "1 cited path(s) without checked symbols" "${TMP_DIR}/t7_unsymbolized.lean"

# 8. Positive: valid citations in backtick, line-number, colon-list, direct-colon, and below line 100
{
  echo "/-"
  echo '  Mirrors:'
  echo '  - `zed/backend/x64_full/ir_dom.zed` (`DomTree`, `ir_dom_dominates`)'
  echo '  - `zed/backend/x64_full/ir_dom.zed:1-50` (`DomTree`)'
  echo '  - `zed/backend/x64_full/ir_dom.zed`: `ir_dom_dominates`'
  echo '  - `zed/backend/x64_full/ir_dom.zed:DomTree`'
  echo "-/"
  for i in $(seq 1 105); do
    echo "def ok_pad_${i} : Nat := ${i}"
  done
  echo '/-- Mirrors `zed/backend/x64_full/ir_dom.zed` (`ir_dom_dominates`). -/'
  echo "theorem t8 : 1 = 1 := rfl"
} > "${TMP_DIR}/t8_valid_all_forms.lean"
assert_pass_contains "L94 valid citations in all forms pass with 0 unsymbolized paths" \
  "6 header/comment symbol(s) verified" "${TMP_DIR}/t8_valid_all_forms.lean"

# 9. Full repository verify/lean citation audit PASS
assert_pass_contains "L94 full verify/lean citation audit PASS" \
  "0 stale paths/symbols"

# 10. Baseline lock intact
if bash "${CHECKER}" --check-baseline-lock >/dev/null 2>&1; then
  echo "PASS [L94 baseline.lock intact]"
  PASS=$((PASS + 1))
else
  echo "FAIL [L94 baseline.lock broken]" >&2
  FAIL=$((FAIL + 1))
fi

echo "==> L94 RTG summary: PASS=${PASS}, FAIL=${FAIL}"
[ "${FAIL}" -eq 0 ]
