#!/usr/bin/env bash
# RED-THEN-GREEN shell regression suite for CODEX_AUDIT.md D1 (P1), D2 (P1), and Q1 (P1):
#   - Bash syntax verification for scripts/update_docs_site_release.sh and scripts/build_pure_zed_release.sh
#   - D1 negative & positive controls (incomplete WASM rejected before swap, valid WASM promoted)
#   - D2 negative & positive controls (failed/empty API regen preserves prior api/, zero wasm32-unknown-unknown,
#     wasm32-wasip1/wasm fallback targets with .wasm suffix, real docs/site/api zero-SIGPIPE verification)
#   - Q1 negative & positive controls (complete discovery across zed/tests, zed/selfhost, zed/backend, zed/lib,
#     zed/corpus; sync with scripts/check_all_test_suites.sh; empty tests/ dir & zero-test fail-closed;
#     --full-suites wiring to check_all_test_suites.sh).
set -euo pipefail
export LC_ALL=C

REPO_ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
UPDATE_SCRIPT="$REPO_ROOT/scripts/update_docs_site_release.sh"
BUILD_SCRIPT="$REPO_ROOT/scripts/build_pure_zed_release.sh"
CHECK_ALL_SCRIPT="$REPO_ROOT/scripts/check_all_test_suites.sh"
REAL_WASM="$REPO_ROOT/docs/site/wasm/zed_playground.wasm"

TMP_ROOT="$(mktemp -d /tmp/36m_codex_d1_d2_q1_XXXXXX)"
trap 'exit 129' HUP
trap 'exit 130' INT
trap 'exit 143' TERM
trap 'rm -rf "$TMP_ROOT"' EXIT

fail() {
  echo "FAIL: $*" >&2
  exit 1
}

pass() {
  echo "PASS: $*"
}

# ============================================================================
# 1. Syntax checks
# ============================================================================
bash -n "$UPDATE_SCRIPT" "$BUILD_SCRIPT" "$CHECK_ALL_SCRIPT" || fail "bash -n syntax check failed"
pass "bash -n syntax checks for update_docs_site_release.sh, build_pure_zed_release.sh, check_all_test_suites.sh"

# ============================================================================
# 2. D1 + D2: update_docs_site_release.sh negative & positive controls
# ============================================================================
if grep -Fq 'wasm32-unknown-unknown' "$UPDATE_SCRIPT"; then
  fail "D2: update_docs_site_release.sh still references unsupported wasm32-unknown-unknown"
fi
for tgt in wasm32-standalone wasm32-wasi wasm32-wasip1 wasm; do
  grep -Fq -- "--target ${tgt}" "$UPDATE_SCRIPT" \
    || fail "D2: update_docs_site_release.sh missing supported fallback --target ${tgt}"
done

# 2a. Read-only validation against real docs/site (300+ files in api/) must exit 0 (no SIGPIPE 141)
bash "$UPDATE_SCRIPT" --tag v0.9.1 --skip-npm-test >/dev/null \
  || fail "D2: read-only update_docs_site_release.sh failed on real docs/site (SIGPIPE or validation bug)"
pass "D2 read-only validation on real docs/site/api (300+ HTML files) exited 0"

# Helper to build an isolated site fixture with sentinel api/ and wasm/
make_site_fixture() {
  local sdir="$1"
  mkdir -p "$sdir/api" "$sdir/wasm"
  printf '<!doctype html><html><body>Playground</body></html>\n' > "$sdir/index.html"
  printf 'body{}\n' > "$sdir/styles.css"
  cp "$REPO_ROOT/packaging/install.sh" "$sdir/install.sh"
  cp "$REPO_ROOT/packaging/install.ps1" "$sdir/install.ps1"
  cp "$REAL_WASM" "$sdir/wasm/zed_playground.wasm"
  chmod 0644 "$sdir/wasm/zed_playground.wasm"
  printf 'main() -> int = 0;\n' > "$sdir/wasm/playground_main.zed"
  printf '<!doctype html><html><body><a href="../index.html">Back</a><a class="doc-sym-link" href="keep.html#s">s</a></body></html>\n' > "$sdir/api/index.html"
  printf '<!doctype html><html><body><article id="s">PRIOR_API_SENTINEL</article></body></html>\n' > "$sdir/api/keep.html"
}

# 2b. D1 negative: candidate WASM missing check_zed/format_zed rejected; prior zed_playground.wasm preserved
SITE_D1="$TMP_ROOT/site_d1"
make_site_fixture "$SITE_D1"
BAD_WASM="$TMP_ROOT/incomplete.wasm"
node - "$BAD_WASM" <<'NODE'
const fs = require('node:fs');
const sec = (id, p) => [id, p.length, ...p];
const str = (s) => [s.length, ...Array.from(s, (c) => c.charCodeAt(0))];
const bytes = new Uint8Array([
  0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00,
  ...sec(1, [3, 0x60, 1, 0x7f, 1, 0x7f, 0x60, 2, 0x7f, 0x7f, 0, 0x60, 2, 0x7f, 0x7f, 1, 0x7e]),
  ...sec(3, [3, 0, 1, 2]),
  ...sec(5, [1, 0, 1]),
  ...sec(7, [4, ...str('memory'), 0x02, 0, ...str('alloc'), 0x00, 0, ...str('dealloc'), 0x00, 1, ...str('eval_zed'), 0x00, 2]),
  ...sec(10, [3, 4, 0, 0x41, 0, 0x0b, 2, 0, 0x0b, 4, 0, 0x42, 0, 0x0b]),
]);
fs.writeFileSync(process.argv[2], bytes);
NODE
if bash "$UPDATE_SCRIPT" --tag v0.9.1 --site-dir "$SITE_D1" --playground-wasm "$BAD_WASM" --skip-npm-test >/dev/null 2>&1; then
  fail "D1: incomplete WASM missing check_zed/format_zed unexpectedly passed"
fi
cmp -s "$REAL_WASM" "$SITE_D1/wasm/zed_playground.wasm" || fail "D1: prior zed_playground.wasm was modified on failure"
pass "D1 negative: incomplete WASM rejected and prior zed_playground.wasm preserved"

# 2c. D2 negative: failed API docs generator AND empty API output both preserve prior api/ intact
SITE_D2="$TMP_ROOT/site_d2"
make_site_fixture "$SITE_D2"
FAIL_ZEDC="$TMP_ROOT/fail_doc_zedc.sh"
cat > "$FAIL_ZEDC" <<'EOF'
#!/usr/bin/env bash
echo "doc crash" >&2
exit 9
EOF
chmod 0755 "$FAIL_ZEDC"
if bash "$UPDATE_SCRIPT" --tag v0.9.1 --site-dir "$SITE_D2" --playground-wasm "$REAL_WASM" --zedc-bin "$FAIL_ZEDC" --skip-npm-test >/dev/null 2>&1; then
  fail "D2: failed API docs generator unexpectedly passed"
fi
grep -Fq 'PRIOR_API_SENTINEL' "$SITE_D2/api/keep.html" || fail "D2: prior api/ was damaged on generator failure"
if ls -A "$SITE_D2" | grep -Eq '^\.api-(stage|old)\.'; then
  fail "D2: leftover temporary API staging dir found after failure"
fi

EMPTY_ZEDC="$TMP_ROOT/empty_doc_zedc.sh"
cat > "$EMPTY_ZEDC" <<'EOF'
#!/usr/bin/env bash
set -euo pipefail
out=""; prev=""
for a in "$@"; do
  if [ "$prev" = "--out" ]; then out="$a"; fi
  prev="$a"
done
mkdir -p "$out"
: > "$out/index.html"
exit 0
EOF
chmod 0755 "$EMPTY_ZEDC"
if bash "$UPDATE_SCRIPT" --tag v0.9.1 --site-dir "$SITE_D2" --playground-wasm "$REAL_WASM" --zedc-bin "$EMPTY_ZEDC" --skip-npm-test >/dev/null 2>&1; then
  fail "D2: empty API docs output unexpectedly passed"
fi
grep -Fq 'PRIOR_API_SENTINEL' "$SITE_D2/api/keep.html" || fail "D2: prior api/ was damaged on empty staged output"
pass "D2 negative: failed and empty API docs generation preserve prior api/ with zero temp leftovers"

# 2d. D2 positive: fallback target wasm32-wasip1 with .wasm output-extension check succeeds & swaps atomically
SITE_D2_OK="$TMP_ROOT/site_d2_ok"
make_site_fixture "$SITE_D2_OK"
WASIP1_ZEDC="$TMP_ROOT/wasip1_zedc.sh"
cat > "$WASIP1_ZEDC" <<EOF
#!/usr/bin/env bash
set -euo pipefail
cmd="\${1:-}"
if [ "\$cmd" = "doc" ]; then
  out=""; prev=""
  for a in "\$@"; do
    if [ "\$prev" = "--out" ]; then out="\$a"; fi
    prev="\$a"
  done
  mkdir -p "\$out"
  printf '<!doctype html><html><body><a href="../index.html">Back</a><p>NEW_ATOMIC_API</p></body></html>\n' > "\$out/index.html"
  exit 0
fi
if [ "\$cmd" = "build" ]; then
  tgt=""; out=""; prev=""
  for a in "\$@"; do
    if [ "\$prev" = "--target" ]; then tgt="\$a"; fi
    if [ "\$prev" = "-o" ]; then out="\$a"; fi
    prev="\$a"
  done
  case "\$out" in
    *.wasm) ;;
    *) echo "error: output path must end in .wasm (got \$out)" >&2; exit 2 ;;
  esac
  if [ "\$tgt" = "wasm32-wasip1" ]; then
    cp "$REAL_WASM" "\$out"
    exit 0
  fi
  exit 1
fi
exit 1
EOF
chmod 0755 "$WASIP1_ZEDC"
bash "$UPDATE_SCRIPT" --tag v0.9.1 --site-dir "$SITE_D2_OK" --zedc-bin "$WASIP1_ZEDC" --skip-npm-test >/dev/null \
  || fail "D2 positive: wasm32-wasip1 fallback + atomic API swap failed"
grep -Fq 'NEW_ATOMIC_API' "$SITE_D2_OK/api/prelude/index.html" || fail "D2 positive: staged prelude API not swapped in"
[ ! -e "$SITE_D2_OK/api/keep.html" ] || fail "D2 positive: old api/keep.html was not replaced atomically"
cmp -s "$REAL_WASM" "$SITE_D2_OK/wasm/zed_playground.wasm" || fail "D2 positive: built playground WASM not committed"
pass "D2 positive: wasm32-wasip1 fallback with .wasm suffix + atomic API docs swap"

# ============================================================================
# 3. Q1: build_pure_zed_release.sh test-manifest & test-suite discovery completeness
# ============================================================================

# 3a. Positive: real repo test-manifest JSON conservation, zero silent omissions,
#     and exact package-count parity with scripts/check_all_test_suites.sh --list-counts!
MANIFEST_JSON="$TMP_ROOT/release_manifest.json"
bash "$BUILD_SCRIPT" test-manifest --json --out "$MANIFEST_JSON"
COUNTS_OUT="$TMP_ROOT/list_counts.txt"
bash "$CHECK_ALL_SCRIPT" --list-counts > "$COUNTS_OUT"

python3 - "$MANIFEST_JSON" "$COUNTS_OUT" <<'PY'
import json, re, sys

m = json.load(open(sys.argv[1], encoding="utf-8"))
counts_txt = open(sys.argv[2], encoding="utf-8").read()

assert m["schema"] == "zed.release_test_manifest.v1", m["schema"]
assert m["full_harness_owner"] == "scripts/check_all_test_suites.sh"
assert m["totals"]["unaccounted"] == 0, f"Q1: unaccounted files must be 0, got {m['totals']}"
assert m["totals"]["discovered_candidates"] > 5000
assert m["totals"]["smoke_executed"] > 200
assert m["totals"]["rtg_executed"] > 500
assert "zed/lib/lattices/tests/calm_lattices_tests.zed" in m["smoke_executed_files"]
assert "zed/selfhost/stage1_driver/tests/riscv64_emit_obj_tests.zed" in m["smoke_executed_files"]

pkgs = {p["package"]: p for p in m["packages"]}
for req in ("zed/tests", "zed/selfhost", "zed/backend", "zed/lib", "zed/corpus"):
    assert req in pkgs, f"Q1: missing package {req}"
    p = pkgs[req]
    assert p["discovered"] > 0, f"Q1: 0 discovered for {req}"
    assert p["unaccounted"] == 0, f"Q1: unaccounted != 0 for {req}: {p}"
    total_accounted = (
        p["smoke_executed"]
        + p["rtg_executed"]
        + p["discovered_checked"]
        + p["compile_fail_fixtures"]
        + p["deferred_full_harness"]
    )
    assert total_accounted == p["discovered"], f"Q1 conservation mismatch for {req}: {total_accounted} != {p['discovered']}"

# Exact parity with scripts/check_all_test_suites.sh --list-counts for all 4 test roots!
for pkg_key, label in (
    ("zed/tests", "zed/tests/"),
    ("zed/selfhost", "zed/selfhost/"),
    ("zed/backend", "zed/backend/"),
    ("zed/lib", "zed/lib/"),
):
    mm = re.search(rf"SUBTOTAL {re.escape(label)}:\s+(\d+)\s+files", counts_txt)
    assert mm, f"missing SUBTOTAL for {label} in check_all_test_suites.sh --list-counts"
    check_all_n = int(mm.group(1))
    assert pkgs[pkg_key]["discovered"] == check_all_n, (
        f"Q1 drift on {pkg_key}: build_pure_zed_release.sh={pkgs[pkg_key]['discovered']} != check_all_test_suites.sh={check_all_n}"
    )

assert isinstance(m.get("test_directories"), dict), "Q1: manifest must report test_directories counts"
for k in ("tests_leaf_dirs", "selfhost_test_dirs", "backend_test_dirs", "lib_test_dirs"):
    assert m["test_directories"].get(k, 0) > 0, f"Q1: expected {k} > 0, got {m['test_directories']}"
PY
pass "Q1 positive: test-manifest conservation (unaccounted=0) + exact parity with check_all_test_suites.sh"

# Helper to build a minimal valid fake repo for Q1 negative/positive behavioral tests
make_fake_q1_repo() {
  local r="$1"
  mkdir -p "$r/scripts"
  cp "$BUILD_SCRIPT" "$r/scripts/build_pure_zed_release.sh"
  cp "$CHECK_ALL_SCRIPT" "$r/scripts/check_all_test_suites.sh"
  chmod 0755 "$r/scripts/build_pure_zed_release.sh" "$r/scripts/check_all_test_suites.sh"

  # Populate minimal valid files for every required curated smoke root + RTG + corpus
  mkdir -p \
    "$r/zed/backend/abi" \
    "$r/zed/backend/x64_full/tests" \
    "$r/zed/selfhost/span" \
    "$r/zed/selfhost/rt/tests" \
    "$r/zed/selfhost/stage1_driver/tests" \
    "$r/zed/lib/arch" \
    "$r/zed/lib/lattices/tests" \
    "$r/zed/corpus" \
    "$r/zed/tests/cross_os_isa" \
    "$r/zed/tests/diagnostics" \
    "$r/zed/tests/syntax" \
    "$r/zed/tests/types_domains" \
    "$r/zed/tests/loops_gen" \
    "$r/zed/tests/parallel_rc" \
    "$r/zed/tests/stage_pe" \
    "$r/zed/tests/ad_calculus" \
    "$r/zed/tests/effects_caps/granted_ports" \
    "$r/zed/tests/bench_pmu/port_harness" \
    "$r/zed/tests/selfhost_suite" \
    "$r/zed/tests/selfhost_bench_suite" \
    "$r/zed/tests/pure_zed_gap_closure" \
    "$r/zed/tests/pure_zed_pre_retire_parity"
  for i in 2 3 4 5 6 7 8 9 10 11 12 13 14 15; do
    mkdir -p "$r/zed/tests/selfhost_suite_part${i}"
    printf 'main() -> int = 0;\n' > "$r/zed/tests/selfhost_suite_part${i}/p${i}_test.zed"
  done
  printf 'x() -> int = 0;\n' > "$r/zed/backend/abi/spec.zed"
  printf 'x() -> int = 0;\n' > "$r/zed/selfhost/span/types.zed"
  printf 'main() -> int = 0;\n' > "$r/zed/backend/x64_full/tests/sample_rtg_tests.zed"
  printf 'main() -> int = 0;\n' > "$r/zed/selfhost/rt/tests/win_path_tests.zed"
  printf 'main() -> int = 0;\n' > "$r/zed/selfhost/stage1_driver/tests/riscv64_emit_obj_tests.zed"
  printf 'main() -> int = 0;\n' > "$r/zed/selfhost/stage1_driver/tests/sample_rtg_tests.zed"
  printf 'main() -> int = 0;\n' > "$r/zed/lib/arch/arch_test.zed"
  printf 'main() -> int = 0;\n' > "$r/zed/lib/lattices/tests/calm_lattices_tests.zed"
  printf 'main() -> int = 0;\n' > "$r/zed/lib/lattices/tests/extra_tests.zed"
  printf 'main() -> int = 0;\n' > "$r/zed/corpus/01-sample.zed"
  printf 'main() -> int = 0;\n' > "$r/zed/tests/top_test.zed"
  printf 'main() -> int = 0;\n' > "$r/zed/tests/sample_rtg_tests.zed"
  printf 'main() -> int = 0;\n' > "$r/zed/tests/cross_os_isa/syscalls_and_intrinsics_test.zed"
  printf 'main() -> int = 0;\n' > "$r/zed/tests/diagnostics/repaired_sample.zed"
  for d in syntax types_domains loops_gen parallel_rc stage_pe ad_calculus effects_caps effects_caps/granted_ports bench_pmu bench_pmu/port_harness selfhost_suite selfhost_bench_suite pure_zed_gap_closure pure_zed_pre_retire_parity; do
    printf 'main() -> int = 0;\n' > "$r/zed/tests/${d}/sample_test.zed"
  done
}

# 3b. Positive baseline on fake repo
FAKE_OK="$TMP_ROOT/fake_q1_ok"
make_fake_q1_repo "$FAKE_OK"
bash "$FAKE_OK/scripts/build_pure_zed_release.sh" test-manifest >/dev/null \
  || fail "Q1: fake_q1_ok baseline test-manifest unexpectedly failed"

# 3c. Q1 negative 1: empty tests/ directory under zed/selfhost/ MUST fail closed!
FAKE_EMPTY_TESTS="$TMP_ROOT/fake_q1_empty_tests"
make_fake_q1_repo "$FAKE_EMPTY_TESTS"
mkdir -p "$FAKE_EMPTY_TESTS/zed/selfhost/orphan_pkg/tests"
if bash "$FAKE_EMPTY_TESTS/scripts/build_pure_zed_release.sh" test-manifest >/dev/null 2>&1; then
  fail "Q1 negative 1: empty zed/selfhost/orphan_pkg/tests/ (0 .zed files) should have failed closed"
fi
pass "Q1 negative 1: empty zed/selfhost/**/tests/ directory fails closed"

# 3d. Q1 negative 2: empty smoke directory (zed/tests/syntax has 0 .zed files) MUST fail closed!
FAKE_ZERO_SMOKE="$TMP_ROOT/fake_q1_zero_smoke"
make_fake_q1_repo "$FAKE_ZERO_SMOKE"
rm -f "$FAKE_ZERO_SMOKE/zed/tests/syntax"/*.zed
if bash "$FAKE_ZERO_SMOKE/scripts/build_pure_zed_release.sh" test-manifest >/dev/null 2>&1; then
  fail "Q1 negative 2: empty zed/tests/syntax/ should have failed closed"
fi
pass "Q1 negative 2: zero-test smoke directory fails closed"

# 3e. Q1 negative 3: package-level *_rtg_tests.zed outside */tests/ MUST be discovered identically
#     by build_pure_zed_release.sh test-manifest (matching check_all_test_suites.sh --run-rtg)!
FAKE_PKG_RTG="$TMP_ROOT/fake_q1_pkg_rtg"
make_fake_q1_repo "$FAKE_PKG_RTG"
printf 'main() -> int = 0;\n' > "$FAKE_PKG_RTG/zed/selfhost/pkg_level_rtg_tests.zed"
PKG_RTG_JSON="$TMP_ROOT/pkg_rtg.json"
bash "$FAKE_PKG_RTG/scripts/build_pure_zed_release.sh" test-manifest --json --out "$PKG_RTG_JSON"
python3 - "$PKG_RTG_JSON" <<'PY'
import json, sys
m = json.load(open(sys.argv[1], encoding="utf-8"))
sh = next(p for p in m["packages"] if p["package"] == "zed/selfhost")
# sample_rtg_tests.zed + pkg_level_rtg_tests.zed = 2 RTG executed under zed/selfhost
assert sh["rtg_executed"] == 2, f"Q1: expected 2 rtg_executed (including package-level *_rtg_tests.zed), got {sh}"
assert sh["unaccounted"] == 0
PY
pass "Q1 parity: package-level *_rtg_tests.zed discovered consistently with check_all_test_suites.sh"

# 3f. Q1 negative 4: missing scripts/check_all_test_suites.sh MUST fail closed on test-manifest!
FAKE_NO_HARNESS="$TMP_ROOT/fake_q1_no_harness"
make_fake_q1_repo "$FAKE_NO_HARNESS"
rm -f "$FAKE_NO_HARNESS/scripts/check_all_test_suites.sh"
if bash "$FAKE_NO_HARNESS/scripts/build_pure_zed_release.sh" test-manifest >/dev/null 2>&1; then
  fail "Q1 negative 4: missing scripts/check_all_test_suites.sh should have failed closed"
fi
pass "Q1 negative 4: missing scripts/check_all_test_suites.sh fails closed"

# 3g. Q1/Q2 negative 5 + positive --full-suites wiring in test-suite!
FAKE_RUN="$TMP_ROOT/fake_q1_run"
make_fake_q1_repo "$FAKE_RUN"
MOCK_BIN_DIR="$TMP_ROOT/mock_stage/zedpl-v0.9.1-x86_64-linux/bin"
mkdir -p "$MOCK_BIN_DIR"
cat > "$MOCK_BIN_DIR/zedc" <<'EOF'
#!/usr/bin/env bash
set -euo pipefail
me="$(basename "$0")"
if [ "${1:-}" = "--version" ]; then echo "${me} 0.9.1"; exit 0; fi
if [ "${1:-}" = "version" ] && [ "${2:-}" = "--json" ]; then echo '{"version":"0.9.1"}'; exit 0; fi
if [ "${1:-}" = "mcp" ]; then echo '{"jsonrpc":"2.0","id":1,"result":{"serverInfo":{"name":"zedc-mcp","version":"0.9.1"}}}'; exit 0; fi
if [ "${1:-}" = "lsp" ]; then echo '{"jsonrpc":"2.0","id":1,"result":{"serverInfo":{"name":"zedc-lsp","version":"0.9.1"}}}'; exit 0; fi
if [ "${1:-}" = "info" ] || [ "${1:-}" = "targets" ] || [ "${1:-}" = "check" ]; then echo "ok"; exit 0; fi
if [ "$me" = "zedi" ] && [ "${1:-}" = "-e" ]; then echo "42"; exit 0; fi
if [ "$me" = "zedsh" ] && [ "${1:-}" = "-c" ]; then echo "42"; exit 0; fi
if [ "${1:-}" = "test" ]; then
  if [ "${MOCK_ZERO_TESTS:-0}" = "1" ]; then
    echo "test summary (0 tests)"
    exit 0
  fi
  echo "test summary (1 test, 1 passed)"
  exit 0
fi
exit 0
EOF
chmod 0755 "$MOCK_BIN_DIR/zedc"
ln -sf zedc "$MOCK_BIN_DIR/zedi"
ln -sf zedc "$MOCK_BIN_DIR/zedsh"

# Zero-test output MUST fail closed!
if MOCK_ZERO_TESTS=1 bash "$FAKE_RUN/scripts/build_pure_zed_release.sh" test-suite \
  --bin-dir "$MOCK_BIN_DIR" --tag v0.9.1 --skip-rtg >/dev/null 2>&1; then
  fail "Q1/Q2 negative 5: zedc test reporting '(0 tests)' unexpectedly passed test-suite"
fi
pass "Q1/Q2 negative 5: zedc test reporting 0 tests fails closed"

# Spy check_all_test_suites.sh to verify --full-suites delegates cleanly to check_all_test_suites.sh --run-tests
SPY_LOG="$TMP_ROOT/check_all_spy.log"
cp "$CHECK_ALL_SCRIPT" "$FAKE_RUN/scripts/_real_check_all.sh"
chmod 0755 "$FAKE_RUN/scripts/_real_check_all.sh"
cat > "$FAKE_RUN/scripts/check_all_test_suites.sh" <<EOF
#!/usr/bin/env bash
set -euo pipefail
printf '%s\n' "\$*" >> "$SPY_LOG"
for a in "\$@"; do
  if [ "\$a" = "--list-counts" ]; then
    exec bash "$FAKE_RUN/scripts/_real_check_all.sh" --list-counts
  fi
done
exit 0
EOF
chmod 0755 "$FAKE_RUN/scripts/check_all_test_suites.sh"

bash "$FAKE_RUN/scripts/build_pure_zed_release.sh" test-suite \
  --bin-dir "$MOCK_BIN_DIR" --tag v0.9.1 --full-suites >/dev/null \
  || fail "Q1 positive: test-suite --full-suites failed"
grep -Fq -- "--run-tests" "$SPY_LOG" || fail "Q1 positive: --full-suites did not invoke check_all_test_suites.sh --run-tests"
grep -Fq -- "--suite all" "$SPY_LOG" || fail "Q1 positive: --full-suites did not pass --suite all"
pass "Q1 positive: test-suite --full-suites wires cleanly to scripts/check_all_test_suites.sh --run-tests --suite all"

# ============================================================================
# 4. P72: test-suite no-op / conflicting option rejection & shard smoke skipping
# ============================================================================

EFM_FILE="$TMP_ROOT/expected_fail.manifest"
: > "$EFM_FILE"

# 4a. P72 negative 1: --suite backend --skip-rtg MUST fail closed
P72_ERR=""
if P72_ERR="$(bash "$FAKE_RUN/scripts/build_pure_zed_release.sh" test-suite \
  --bin-dir "$MOCK_BIN_DIR" --tag v0.9.1 --suite backend --skip-rtg 2>&1)"; then
  fail "P72 negative 1: --suite backend --skip-rtg unexpectedly succeeded"
fi
printf '%s' "$P72_ERR" | grep -Fq -- "--suite" \
  || fail "P72 negative 1: expected --suite error message, got: $P72_ERR"
pass "P72 negative 1: --suite backend --skip-rtg fails closed"

# 4b. P72 negative 2: --suite backend without --full-suites MUST fail closed
if P72_ERR="$(bash "$FAKE_RUN/scripts/build_pure_zed_release.sh" test-suite \
  --bin-dir "$MOCK_BIN_DIR" --tag v0.9.1 --suite backend 2>&1)"; then
  fail "P72 negative 2: --suite backend without --full-suites unexpectedly succeeded"
fi
printf '%s' "$P72_ERR" | grep -Fq -- "--full-suites" \
  || fail "P72 negative 2: expected --full-suites error message, got: $P72_ERR"
pass "P72 negative 2: --suite without --full-suites fails closed"

# 4c. P72 negative 3: --shard with --skip-rtg MUST fail closed
if P72_ERR="$(bash "$FAKE_RUN/scripts/build_pure_zed_release.sh" test-suite \
  --bin-dir "$MOCK_BIN_DIR" --tag v0.9.1 --shard 1/2 --skip-rtg 2>&1)"; then
  fail "P72 negative 3: --shard 1/2 --skip-rtg unexpectedly succeeded"
fi
printf '%s' "$P72_ERR" | grep -Fq -- "--shard" \
  || fail "P72 negative 3: expected --shard error message, got: $P72_ERR"
pass "P72 negative 3: --shard with --skip-rtg fails closed"

# 4d. P72 negative 4: --expected-fail-manifest with --skip-rtg MUST fail closed
if P72_ERR="$(bash "$FAKE_RUN/scripts/build_pure_zed_release.sh" test-suite \
  --bin-dir "$MOCK_BIN_DIR" --tag v0.9.1 --expected-fail-manifest "$EFM_FILE" --skip-rtg 2>&1)"; then
  fail "P72 negative 4: --expected-fail-manifest with --skip-rtg unexpectedly succeeded"
fi
printf '%s' "$P72_ERR" | grep -Fq -- "--expected-fail-manifest" \
  || fail "P72 negative 4: expected --expected-fail-manifest error message, got: $P72_ERR"
pass "P72 negative 4: --expected-fail-manifest with --skip-rtg fails closed"

# 4e. P72 negative 5: --full-suites with --skip-rtg MUST fail closed
if P72_ERR="$(bash "$FAKE_RUN/scripts/build_pure_zed_release.sh" test-suite \
  --bin-dir "$MOCK_BIN_DIR" --tag v0.9.1 --full-suites --skip-rtg 2>&1)"; then
  fail "P72 negative 5: --full-suites --skip-rtg unexpectedly succeeded"
fi
printf '%s' "$P72_ERR" | grep -Fq -- "--skip-rtg" \
  || fail "P72 negative 5: expected --skip-rtg conflict error message, got: $P72_ERR"
pass "P72 negative 5: --full-suites --skip-rtg fails closed"

# 4f. P72 negative 6: invalid --shard specs (3/2, 0/2) MUST fail closed
for bad_shard in 3/2 0/2 bad; do
  if bash "$FAKE_RUN/scripts/build_pure_zed_release.sh" test-suite \
    --bin-dir "$MOCK_BIN_DIR" --tag v0.9.1 --full-suites --shard "$bad_shard" >/dev/null 2>&1; then
    fail "P72 negative 6: invalid --shard ${bad_shard} unexpectedly succeeded"
  fi
done
pass "P72 negative 6: invalid --shard specs fail closed"

# 4g. P72 positive 1: --full-suites --suite backend --shard 1/2 --expected-fail-manifest forwards all options + runs smoke
: > "$SPY_LOG"
P72_S1_OUT="$(bash "$FAKE_RUN/scripts/build_pure_zed_release.sh" test-suite \
  --bin-dir "$MOCK_BIN_DIR" --tag v0.9.1 --full-suites --suite backend \
  --shard 1/2 --expected-fail-manifest "$EFM_FILE" 2>&1)" \
  || fail "P72 positive 1: --full-suites --suite backend --shard 1/2 failed"
grep -Fq -- "--run-tests" "$SPY_LOG" || fail "P72 positive 1: missing --run-tests"
grep -Fq -- "--suite backend" "$SPY_LOG" || fail "P72 positive 1: missing --suite backend"
grep -Fq -- "--shard 1/2" "$SPY_LOG" || fail "P72 positive 1: missing --shard 1/2"
grep -Fq -- "--expected-fail-manifest $EFM_FILE" "$SPY_LOG" || fail "P72 positive 1: missing --expected-fail-manifest"
printf '%s\n' "$P72_S1_OUT" | grep -Fq "[smoke-suite]" || fail "P72 positive 1: shard 1/2 did not run smoke loops"
pass "P72 positive 1: shard 1/2 runs smoke loops and forwards --suite, --shard, --expected-fail-manifest"

# 4h. P72 positive 2: secondary shard (2/2) with --full-suites skips redundant smoke & corpus loops
: > "$SPY_LOG"
P72_S2_OUT="$(bash "$FAKE_RUN/scripts/build_pure_zed_release.sh" test-suite \
  --bin-dir "$MOCK_BIN_DIR" --tag v0.9.1 --full-suites --suite backend --shard 2/2 2>&1)" \
  || fail "P72 positive 2: --full-suites --suite backend --shard 2/2 failed"
grep -Fq -- "--run-tests" "$SPY_LOG" || fail "P72 positive 2: missing --run-tests"
grep -Fq -- "--suite backend" "$SPY_LOG" || fail "P72 positive 2: missing --suite backend"
grep -Fq -- "--shard 2/2" "$SPY_LOG" || fail "P72 positive 2: missing --shard 2/2"
if printf '%s\n' "$P72_S2_OUT" | grep -Fq "[smoke-suite]"; then
  fail "P72 positive 2: secondary shard 2/2 redundantly ran smoke loops"
fi
if printf '%s\n' "$P72_S2_OUT" | grep -Fq "[discover-check]"; then
  fail "P72 positive 2: secondary shard 2/2 redundantly ran corpus check loop"
fi
pass "P72 positive 2: secondary shard 2/2 (--full-suites) skips redundant smoke/corpus loops"

# 4i. P72 positive 3: secondary shard (2/2) in default RTG mode skips redundant smoke loops & passes --shard 2/2
: > "$SPY_LOG"
P72_RTG_S2_OUT="$(bash "$FAKE_RUN/scripts/build_pure_zed_release.sh" test-suite \
  --bin-dir "$MOCK_BIN_DIR" --tag v0.9.1 --shard 2/2 2>&1)" \
  || fail "P72 positive 3: default RTG --shard 2/2 failed"
grep -Fq -- "--run-rtg" "$SPY_LOG" || fail "P72 positive 3: missing --run-rtg"
grep -Fq -- "--shard 2/2" "$SPY_LOG" || fail "P72 positive 3: missing --shard 2/2"
if printf '%s\n' "$P72_RTG_S2_OUT" | grep -Fq "[smoke-suite]"; then
  fail "P72 positive 3: secondary shard 2/2 (RTG) redundantly ran smoke loops"
fi
pass "P72 positive 3: secondary shard 2/2 (RTG) skips redundant smoke loops and forwards --shard"

echo "ALL_CODEX_D1_D2_Q1_SCRIPTS_TESTS_PASSED"
