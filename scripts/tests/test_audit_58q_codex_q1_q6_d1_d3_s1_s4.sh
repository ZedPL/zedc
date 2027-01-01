#!/usr/bin/env bash
# Standalone end-to-end RED-THEN-GREEN shell regression script for CODEX_AUDIT.md
# agy58q scope: Q1, Q2, Q3, Q4, Q5, Q6, D1, D2, D3, S1, S2, S3, S4.
# Uses isolated mktemp -d workspaces and enforces ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1.
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
STAGE2="${ZED_STAGE2_BIN:-${ZEDC:-${ZED_COMPILER:-/tmp/s1_v25}}}"
if [ ! -x "$STAGE2" ] && [ -x "/tmp/stage2_latest" ]; then
  STAGE2="/tmp/stage2_latest"
fi
PURE_RT_ARCHIVE="${ZED_RT_PURE_ARCHIVE:-}"
PURE_START_OBJ="${ZED_START_OBJ:-}"
LD_BIN="${ZED_LD:-$(command -v ld.lld 2>/dev/null || command -v ld 2>/dev/null || true)}"
TMP_DIR="$(mktemp -d "${TMPDIR:-/tmp}/zed_audit_58q_XXXXXX")"
trap 'rm -rf "$TMP_DIR"' EXIT

fail() {
  echo "FAIL [58q]: $*" >&2
  exit 1
}

pass() {
  echo "PASS [58q]: $*"
}

[ -x "$STAGE2" ] || fail "stage2 compiler not executable: $STAGE2"
[ -n "$LD_BIN" ] || fail "no pure static ELF linker (ld.lld or ld) found on PATH"

# Build/resolve pure-Zed libzed_rt_pure.a + zed_start.o once (ZERO rt_shim.c, ZERO gcc, ZERO Python!).
if [ -z "$PURE_RT_ARCHIVE" ] || [ -z "$PURE_START_OBJ" ] || [ ! -s "$PURE_RT_ARCHIVE" ] || [ ! -s "$PURE_START_OBJ" ]; then
  bash "$REPO_ROOT/scripts/build_pure_zed_release.sh" stage-pure-rt \
    --stage-dir "$TMP_DIR/pure_rt" --compiler "$STAGE2" >/dev/null
  PURE_RT_ARCHIVE="$TMP_DIR/pure_rt/lib/zed/rt/libzed_rt_pure.a"
  PURE_START_OBJ="$TMP_DIR/pure_rt/lib/zed/rt/zed_start.o"
fi
[ -s "$PURE_RT_ARCHIVE" ] || fail "missing pure-Zed runtime archive: $PURE_RT_ARCHIVE"
[ -s "$PURE_START_OBJ" ] || fail "missing pure-Zed startup object: $PURE_START_OBJ"

link_pure_zed_bin() {
  local obj_in="$1"
  local bin_out="$2"
  "$LD_BIN" -static -nostdlib --build-id=none -e _start \
    "$PURE_START_OBJ" "$obj_in" \
    --start-group "$PURE_RT_ARCHIVE" --end-group \
    -o "$bin_out"
  chmod 0755 "$bin_out"
}

run_native_zed_noargs() {
  local label="$1"
  local src="$2"
  local out_o="$TMP_DIR/${label}.o"
  local out_bin="$TMP_DIR/${label}"
  "$STAGE2" check "$src" >/dev/null || fail "$label: stage2 check failed on $src"
  "$STAGE2" emit-obj "$src" "$out_o" >/dev/null || fail "$label: stage2 emit-obj failed on $src"
  link_pure_zed_bin "$out_o" "$out_bin" || fail "$label: pure-Zed link failed"
  ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 "$out_bin" || fail "$label: native run failed (rc=$?)"
}

# ============================================================================
# 1. Pure-Zed standalone RTG suite (Q2, Q3, Q4, D2-CLI, D3, S3)
# ============================================================================
RTG_ZED="$REPO_ROOT/zed/tests/audit_58q_codex_q1_q6_d1_d3_s1_s4_rtg_tests.zed"
"$STAGE2" fmt --check "$RTG_ZED" >/dev/null || fail "RTG fmt --check failed"
run_native_zed_noargs "audit_58q_rtg" "$RTG_ZED"
pass "Standalone pure-Zed RTG suite (Q2, Q3, Q4, D2-CLI, D3, S3) passed natively with 0 leaks"

# ============================================================================
# 2. D1 + D2 + D3: docs/site npm test + D2 release script regression suite
# ============================================================================
node "$REPO_ROOT/scripts/tests/test_docs_site_release_d2.mjs" >/dev/null \
  || fail "D2 test_docs_site_release_d2.mjs failed"
(cd "$REPO_ROOT/docs/site" && npm test) >/dev/null \
  || fail "D1/D2/D3/S4 docs/site npm test failed"
node "$REPO_ROOT/scripts/tests/test_audit_packaging_and_site.mjs" >/dev/null \
  || fail "D1/D2/D3/S4 test_audit_packaging_and_site.mjs failed"
pass "D1, D2, D3: docs/site npm test + D2 atomic release + design hygiene (427 rules) passed"

# ============================================================================
# 3. Q1: test-manifest conservation + zero singular *_rtg_test.zed + scripts test
# ============================================================================
SINGULAR_RTG="$(find "$REPO_ROOT/zed" -type f -name '*_rtg_test.zed' || true)"
[ -z "$SINGULAR_RTG" ] || fail "Q1: singular *_rtg_test.zed found: $SINGULAR_RTG"
bash "$REPO_ROOT/scripts/tests/test_codex_d1_d2_q1_scripts.sh" >/dev/null \
  || fail "Q1 test_codex_d1_d2_q1_scripts.sh failed"
pass "Q1: test-manifest conservation (unaccounted=0) + 0 singular *_rtg_test.zed + scripts suite passed"

# ============================================================================
# 4. Q3: part19 & part23 native execution + scratch-mutation kill verification
# ============================================================================
run_native_zed_noargs "q3_part23" "$REPO_ROOT/zed/tests/part23_six_target_wasi_release_audit_test.zed"
run_native_zed_noargs "q3_part19" "$REPO_ROOT/zed/tests/part19_backend_adversarial_audit_test.zed"

# Scratch mutation proof: invert oracle expectation in scratch copy and prove suite fails non-zero.
mkdir -p "$TMP_DIR/zed/tests"
ln -s "$REPO_ROOT/zed/selfhost" "$TMP_DIR/zed/selfhost"
ln -s "$REPO_ROOT/zed/backend" "$TMP_DIR/zed/backend"
ln -s "$REPO_ROOT/zed/prelude" "$TMP_DIR/zed/prelude"
ln -s "$REPO_ROOT/zed/lib" "$TMP_DIR/zed/lib"
MUT_P23="$TMP_DIR/zed/tests/mut_part23.zed"
sed 's/normalize_fs_path("a\/b\/..\/c\/.\/d") == "a\/c\/d"/normalize_fs_path("a\/b\/..\/c\/.\/d") == "BROKEN"/' \
  "$REPO_ROOT/zed/tests/part23_six_target_wasi_release_audit_test.zed" > "$MUT_P23"
! cmp -s "$REPO_ROOT/zed/tests/part23_six_target_wasi_release_audit_test.zed" "$MUT_P23" \
  || fail "Q3 scratch mutation did not alter source"
"$STAGE2" emit-obj "$MUT_P23" "$TMP_DIR/mut_part23.o" >/dev/null
link_pure_zed_bin "$TMP_DIR/mut_part23.o" "$TMP_DIR/mut_part23"
if ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 "$TMP_DIR/mut_part23"; then
  fail "Q3 scratch mutation unexpectedly passed"
fi
pass "Q3: part23 & part19 native production-oracle suites passed (0 leaks) + scratch mutation killed"

# ============================================================================
# 5. Q5: Float special-value tests native execution (0 leaks)
# ============================================================================
run_native_zed_noargs "q5_quant" "$REPO_ROOT/zed/backend/gpu_full/tests/quant_tests.zed"
pass "Q5: zed/backend/gpu_full/tests/quant_tests.zed passed natively with 0 leaks"

# ============================================================================
# 6. Q6: ECDSA P-256 clang -Wsometimes-uninitialized + 7/7 KAT failure-path test
# ============================================================================
clang -O2 -Wall -Wextra -Werror -Wsometimes-uninitialized \
  "$REPO_ROOT/benchmarks/c_vs_zed/ecdsa_p256_verify/ecdsa_p256_verify_kat_test.c" \
  -o "$TMP_DIR/ecdsa_kat_test" || fail "Q6: clang failed on ecdsa_p256_verify_kat_test.c"
"$TMP_DIR/ecdsa_kat_test" >/dev/null || fail "Q6: ecdsa_p256_verify_kat_test failed"
clang -O2 -Wall -Wextra -Werror -Wsometimes-uninitialized \
  "$REPO_ROOT/benchmarks/c_vs_zed/ecdsa_p256_verify/ecdsa_p256_verify.c" \
  -o "$TMP_DIR/ecdsa_bench" || fail "Q6: clang failed on ecdsa_p256_verify.c"
"$TMP_DIR/ecdsa_bench" 1 >/dev/null || fail "Q6: ecdsa_p256_verify benchmark run failed"
pass "Q6: ecdsa_p256_verify 0 clang warnings + 7/7 KAT failure-path & benchmark passed"

# ============================================================================
# 7. S1 & S2: cnn_backprop_im2col, suffix_arr, viterbi_hmm parity & 0 trailing WS
# ============================================================================
"$STAGE2" check "$REPO_ROOT/benchmarks/c_vs_zed/cnn_backprop_im2col/cnn_backprop_im2col.zed" >/dev/null \
  || fail "S1: cnn_backprop_im2col.zed check failed"
"$STAGE2" check "$REPO_ROOT/benchmarks/c_vs_zed/algorithms/suffix_arr.zed" >/dev/null \
  || fail "S2: suffix_arr.zed check failed"
clang -O2 -Wall -Wextra -Werror -Wself-assign \
  "$REPO_ROOT/benchmarks/c_vs_zed/nn_train/viterbi_hmm.c" -o "$TMP_DIR/viterbi_c" \
  || fail "S2: clang -Wself-assign failed on viterbi_hmm.c"
"$TMP_DIR/viterbi_c" 1 >/dev/null 2>&1 || fail "S2: viterbi_hmm.c run failed"

# Verify 0 nonblank lines with trailing whitespace across all .zed files (S2).
node - "$REPO_ROOT" <<'NODE'
const fs = require("node:fs");
const path = require("node:path");
const root = process.argv[2];
const hits = [];
function walk(dir) {
  for (const ent of fs.readdirSync(dir, { withFileTypes: true })) {
    if (ent.name === ".git" || ent.name === "node_modules") continue;
    const full = path.join(dir, ent.name);
    if (ent.isDirectory()) walk(full);
    else if (ent.name.endsWith(".zed")) {
      const lines = fs.readFileSync(full, "utf8").split(/\r?\n/);
      for (let i = 0; i < lines.length; i += 1) {
        const line = lines[i];
        if (line.trim() && line !== line.replace(/[ \t]+$/, "")) {
          hits.push(`${path.relative(root, full)}:${i + 1}`);
        }
      }
    }
  }
}
walk(root);
if (hits.length > 0) {
  console.error(`S2 trailing whitespace found: ${JSON.stringify(hits.slice(0, 10))}`);
  process.exit(1);
}
NODE
pass "S1 & S2: cnn_backprop_im2col & suffix_arr check OK, viterbi_hmm 0 -Wself-assign warnings, 0 trailing WS"

# ============================================================================
# 8. S3: clevernet_pipeline.zed check + live S3 liveness/cascade RTG suite
# ============================================================================
"$STAGE2" check "$REPO_ROOT/benchmarks/c_vs_zed/clevernet_pipeline/clevernet_pipeline.zed" >/dev/null \
  || fail "S3: clevernet_pipeline.zed check failed"
run_native_zed_noargs "s3_m9_b10" "$REPO_ROOT/zed/selfhost/zedc/tests/audit_codex_m9_b10_s3_schema_liveness_rtg_tests.zed"
pass "S3: clevernet_pipeline.zed checks cleanly + S3 liveness & primary/recovery cascade RTG passed (0 leaks)"

# ============================================================================
# 9. S4: Canonical sync_shipped_assets.sh negative/positive + workflow snippets check
# ============================================================================
bash -n "$REPO_ROOT/scripts/sync_shipped_assets.sh"
bash "$REPO_ROOT/scripts/sync_shipped_assets.sh" --check >/dev/null \
  || fail "S4: sync_shipped_assets.sh --check failed on repo"
grep -Fq "editors/textmate/snippets/zed.json zed/tooling/vscode_ext/snippets/zed.json" \
  "$REPO_ROOT/.github/workflows/publish-vscode-extension.yml" \
  || fail "S4: publish-vscode-extension.yml missing snippets/zed.json sync check"

# Isolated negative + regeneration test in mktemp -d: drift in installer OR snippets fails --check,
# and --write regenerates byte-identical copies from canonical sources.
S4_ROOT="$TMP_DIR/s4_repo"
mkdir -p \
  "$S4_ROOT/packaging" \
  "$S4_ROOT/docs/site" \
  "$S4_ROOT/editors/textmate/snippets" \
  "$S4_ROOT/zed/tooling/vscode_ext/syntaxes" \
  "$S4_ROOT/zed/tooling/vscode_ext/snippets"
cp "$REPO_ROOT/packaging/install.sh" "$S4_ROOT/packaging/install.sh"
cp "$REPO_ROOT/packaging/install.ps1" "$S4_ROOT/packaging/install.ps1"
cp "$REPO_ROOT/editors/textmate/zed.tmLanguage.json" "$S4_ROOT/editors/textmate/zed.tmLanguage.json"
cp "$REPO_ROOT/editors/textmate/language-configuration.json" "$S4_ROOT/editors/textmate/language-configuration.json"
cp "$REPO_ROOT/editors/textmate/snippets/zed.json" "$S4_ROOT/editors/textmate/snippets/zed.json"

bash "$REPO_ROOT/scripts/sync_shipped_assets.sh" --write --root "$S4_ROOT" >/dev/null
bash "$REPO_ROOT/scripts/sync_shipped_assets.sh" --check --root "$S4_ROOT" >/dev/null

# Inject drift into derived snippets copy -> --check MUST fail closed.
printf '\n' >> "$S4_ROOT/zed/tooling/vscode_ext/snippets/zed.json"
if bash "$REPO_ROOT/scripts/sync_shipped_assets.sh" --check --root "$S4_ROOT" >/dev/null 2>&1; then
  fail "S4: drifted snippets/zed.json unexpectedly passed sync_shipped_assets.sh --check"
fi
# Inject drift into derived install.ps1 -> --check MUST fail closed.
printf '# drift\n' >> "$S4_ROOT/docs/site/install.ps1"
if bash "$REPO_ROOT/scripts/sync_shipped_assets.sh" --check --installers-only --root "$S4_ROOT" >/dev/null 2>&1; then
  fail "S4: drifted docs/site/install.ps1 unexpectedly passed sync_shipped_assets.sh --check"
fi
# Regenerate from canonical sources -> --check passes again.
bash "$REPO_ROOT/scripts/sync_shipped_assets.sh" --write --root "$S4_ROOT" >/dev/null
bash "$REPO_ROOT/scripts/sync_shipped_assets.sh" --check --root "$S4_ROOT" >/dev/null
pass "S4: sync_shipped_assets.sh canonical generation + drift detection + publish workflow check passed"

echo "ALL_AUDIT_58Q_CODEX_Q1_Q6_D1_D3_S1_S4_PASSED"
