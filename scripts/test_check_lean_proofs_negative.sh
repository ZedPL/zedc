#!/usr/bin/env bash
# test_check_lean_proofs_negative.sh — Red-then-green negative & positive self-test suite
# for scripts/check_lean_proofs.sh (Audit Proofs L2 & L3).
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "${SCRIPT_DIR}/.." && pwd)"
CHECKER="${SCRIPT_DIR}/check_lean_proofs.sh"

TMP_DIR="$(mktemp -d /tmp/zed_lean_neg_test_XXXXXX)"
cleanup() {
  rm -rf "${TMP_DIR}"
}
trap cleanup EXIT

PASS=0
FAIL=0

assert_reject() {
  local name="$1"
  local file="$2"
  shift 2
  local out
  if out="$(bash "${CHECKER}" "$@" "${file}" 2>&1)"; then
    echo "FAIL [${name}]: expected non-zero exit, got rc=0" >&2
    echo "${out}" >&2
    FAIL=$((FAIL + 1))
  else
    echo "PASS [${name}]: rejected as expected"
    PASS=$((PASS + 1))
  fi
}

assert_pass() {
  local name="$1"
  shift
  local out
  if out="$(bash "${CHECKER}" "$@" 2>&1)"; then
    echo "PASS [${name}]: passed as expected"
    PASS=$((PASS + 1))
  else
    echo "FAIL [${name}]: expected rc=0, got non-zero" >&2
    echo "${out}" >&2
    FAIL=$((FAIL + 1))
  fi
}

# 1. L2 String-literal comment-opener bypass attempt MUST be rejected
cat > "${TMP_DIR}/string_comment_bypass.lean" <<'EOF'
def opener : String := "/-"
axiom shortcut : False
theorem one_is_two : 1 = 2 := shortcut.elim
EOF
assert_reject "L2 string-literal /- bypass" "${TMP_DIR}/string_comment_bypass.lean"

# 2. L2 Escaped quote inside string literal followed by axiom MUST be rejected
cat > "${TMP_DIR}/escaped_quote_bypass.lean" <<'EOF'
def opener : String := "escaped \" /-"
axiom shortcut2 : False
theorem bad2 : False := shortcut2
EOF
assert_reject "L2 escaped-quote string /- bypass" "${TMP_DIR}/escaped_quote_bypass.lean"

# 3. L2 Forbidden token: sorryAx
cat > "${TMP_DIR}/forbid_sorryax.lean" <<'EOF'
theorem bad_sorryax : 1 = 2 := sorryAx (1 = 2) false
EOF
assert_reject "L2 forbidden sorryAx" "${TMP_DIR}/forbid_sorryax.lean"

# 4. L2 Forbidden token: csimp
cat > "${TMP_DIR}/forbid_csimp.lean" <<'EOF'
def f (x : Nat) : Nat := x
@[csimp] theorem f_csimp : @f = @f := rfl
EOF
assert_reject "L2 forbidden csimp" "${TMP_DIR}/forbid_csimp.lean"

# 5. L2 Forbidden token: debug.skipKernelTC
cat > "${TMP_DIR}/forbid_skip_kernel_tc.lean" <<'EOF'
set_option debug.skipKernelTC true
theorem ok_triv : 1 = 1 := rfl
EOF
assert_reject "L2 forbidden debug.skipKernelTC" "${TMP_DIR}/forbid_skip_kernel_tc.lean"

# 6. L2 Forbidden tokens: run_cmd, native_decide, partial, unsafe, opaque, implemented_by, admit
for tok_case in \
  "run_cmd:run_cmd pure ()" \
  "native_decide:theorem bad_nd : 1 = 1 := by native_decide" \
  "partial:partial def loop_inf (n : Nat) : Nat := loop_inf n" \
  "unsafe:unsafe def bad_u : Nat := 0" \
  "opaque:opaque bad_o : Nat := 0" \
  "implemented_by:def impl_x : Nat := 0\n@[implemented_by impl_x] def orig_x : Nat := 0" \
  "admit:theorem bad_admit : 1 = 2 := by admit"
do
  tok="${tok_case%%:*}"
  body="${tok_case#*:}"
  printf '%b\n' "${body}" > "${TMP_DIR}/forbid_${tok}.lean"
  assert_reject "L2 forbidden ${tok}" "${TMP_DIR}/forbid_${tok}.lean"
done

# 7. L2 Unterminated block comment MUST fail closed
cat > "${TMP_DIR}/unterminated_comment.lean" <<'EOF'
/- unterminated block comment
theorem never_closed : 1 = 1 := rfl
EOF
assert_reject "L2 unterminated block comment" "${TMP_DIR}/unterminated_comment.lean"

# 8. L2 Benign string literal containing "/-" followed by valid theorem MUST PASS (--strict-axioms)
cat > "${TMP_DIR}/benign_string_opener.lean" <<'EOF'
def opener : String := "/-"
theorem valid_after_str : 1 + 1 = 2 := rfl
EOF
assert_pass "L2 benign string /- with valid theorem (--strict-axioms)" \
  --strict-axioms "${TMP_DIR}/benign_string_opener.lean"

# 9. L2 Clean real proof file MUST PASS (--strict-axioms with Lean.collectAxioms)
assert_pass "L2 clean valid proof Arm64LoadStoreAliasSound.lean (--strict-axioms)" \
  --strict-axioms "${REPO_ROOT}/verify/lean/Arm64LoadStoreAliasSound.lean"

# 10. L3 baseline.lock check PASS on real verify/lean/baseline.lock
assert_pass "L3 --check-baseline-lock on verify/lean/baseline.lock" \
  --check-baseline-lock

# 11. L3 Tampered baseline.lock (wrong theorem_count) MUST be rejected
sed 's/^theorem_count = .*/theorem_count = 99999/' "${REPO_ROOT}/verify/lean/baseline.lock" > "${TMP_DIR}/tampered_baseline.lock"
if out="$(bash "${CHECKER}" --check-baseline-lock --baseline-lock "${TMP_DIR}/tampered_baseline.lock" 2>&1)"; then
  echo "FAIL [L3 tampered baseline.lock]: expected non-zero exit, got rc=0" >&2
  echo "${out}" >&2
  FAIL=$((FAIL + 1))
else
  echo "PASS [L3 tampered baseline.lock]: rejected as expected"
  PASS=$((PASS + 1))
fi

# 12. L3 Tampered baseline.lock with nonexistent explicit theorem name MUST be rejected
cp "${REPO_ROOT}/verify/lean/baseline.lock" "${TMP_DIR}/missing_thm_baseline.lock"
echo 'theorem = "ZedVerify.nonexistent_phantom_theorem_xyz"' >> "${TMP_DIR}/missing_thm_baseline.lock"
if out="$(bash "${CHECKER}" --check-baseline-lock --baseline-lock "${TMP_DIR}/missing_thm_baseline.lock" 2>&1)"; then
  echo "FAIL [L3 missing explicit theorem in baseline.lock]: expected non-zero exit, got rc=0" >&2
  echo "${out}" >&2
  FAIL=$((FAIL + 1))
else
  echo "PASS [L3 missing explicit theorem in baseline.lock]: rejected as expected"
  PASS=$((PASS + 1))
fi

echo "==> Negative & positive self-test summary: PASS=${PASS}, FAIL=${FAIL}"
if [ "${FAIL}" -ne 0 ]; then
  exit 1
fi
