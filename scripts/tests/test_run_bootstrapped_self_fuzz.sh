#!/usr/bin/env bash
# Self-test suite for `scripts/run_bootstrapped_self_fuzz.sh`.
# Verifies:
#   1. `bash -n` syntax cleanliness + `--help` exit 0
#   2. Strict fail-closed CLI flag and path validation
#   3. Deterministic `--dry-run` output & exact seed partitioning across N shards
#   4. Negative reproducer capture + bounded ddmin minimization (fmt-idempotency drift & leak/crash)
#   5. End-to-end bootstrapped `--smoke` run when a local `zedc` binary is present
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
TARGET="$ROOT/scripts/run_bootstrapped_self_fuzz.sh"
LIBZED_DIR="${LIBZED_DIR:-/home/luke/Work/libzed}"

TMP_DIR="$(mktemp -d "${TMPDIR:-/tmp}/test_bootstrapped_self_fuzz.XXXXXX")"
cleanup() {
  if [ -n "${TMP_DIR:-}" ] && [ -d "$TMP_DIR" ]; then
    rm -rf --one-file-system --preserve-root=all "$TMP_DIR"
  fi
}
trap 'exit 129' HUP
trap 'exit 130' INT
trap 'exit 143' TERM
trap cleanup EXIT

fail() {
  echo "test_run_bootstrapped_self_fuzz: FAIL: $*" >&2
  exit 1
}

assert_eq() {
  local got="$1"
  local want="$2"
  local msg="$3"
  if [ "$got" != "$want" ]; then
    fail "$msg (got='$got', want='$want')"
  fi
}

assert_contains() {
  local hay="$1"
  local needle="$2"
  local msg="$3"
  if ! printf '%s\n' "$hay" | grep -Fq -- "$needle"; then
    fail "$msg (missing '$needle')"
  fi
}

# Create a minimal fake libzed fixture if LIBZED_DIR doesn't exist in an isolated environment,
# otherwise use the real read-only LIBZED_DIR.
DRY_LIBZED="$LIBZED_DIR"
if [ ! -f "$DRY_LIBZED/src/fuzz_smt/zed_fuzz_cli.zed" ]; then
  DRY_LIBZED="$TMP_DIR/fake_libzed"
  mkdir -p "$DRY_LIBZED/src/fuzz_smt"
  printf 'PortCaps = [];\nmain() -> int = 0;\n' >"$DRY_LIBZED/src/fuzz_smt/zed_fuzz_cli.zed"
  printf 'PortCaps = [];\n' >"$DRY_LIBZED/src/fuzz_smt/unified_corpus_runner.zed"
fi

DUMMY_ZEDC="$TMP_DIR/dummy_zedc"
printf '#!/usr/bin/env bash\nexit 0\n' >"$DUMMY_ZEDC"
chmod +x "$DUMMY_ZEDC"

echo "=== 1. bash -n & --help ==="
bash -n "$TARGET"
help_out="$(bash "$TARGET" --help)"
assert_contains "$help_out" "--zedc" "help text mentions --zedc"
assert_contains "$help_out" "--dry-run" "help text mentions --dry-run"
echo "PASS: syntax and --help"

echo "=== 2. Fail-closed flag & path validation ==="
expect_bad_args() {
  local label="$1"
  shift
  if bash "$TARGET" "$@" >"$TMP_DIR/bad.out" 2>"$TMP_DIR/bad.err"; then
    fail "expected non-zero exit for: $label"
  fi
}

expect_bad_args "unknown flag" --zedc "$DUMMY_ZEDC" --libzed-dir "$DRY_LIBZED" --bogus-flag --dry-run
expect_bad_args "jobs=0" --zedc "$DUMMY_ZEDC" --libzed-dir "$DRY_LIBZED" --jobs 0 --dry-run
expect_bad_args "jobs=-3" --zedc "$DUMMY_ZEDC" --libzed-dir "$DRY_LIBZED" --jobs -3 --dry-run
expect_bad_args "jobs=abc" --zedc "$DUMMY_ZEDC" --libzed-dir "$DRY_LIBZED" --jobs abc --dry-run
expect_bad_args "iters=0" --zedc "$DUMMY_ZEDC" --libzed-dir "$DRY_LIBZED" --iters 0 --dry-run
expect_bad_args "seed=0" --zedc "$DUMMY_ZEDC" --libzed-dir "$DRY_LIBZED" --seed 0 --dry-run
expect_bad_args "timeout=0" --zedc "$DUMMY_ZEDC" --libzed-dir "$DRY_LIBZED" --timeout 0 --dry-run
expect_bad_args "bad wasm-target" --zedc "$DUMMY_ZEDC" --libzed-dir "$DRY_LIBZED" --wasm-target bogus --dry-run
expect_bad_args "missing --jobs arg" --zedc "$DUMMY_ZEDC" --jobs
expect_bad_args "nonexistent --zedc" --zedc "$TMP_DIR/no_such_zedc" --libzed-dir "$DRY_LIBZED" --dry-run
expect_bad_args "nonexistent --libzed-dir" --zedc "$DUMMY_ZEDC" --libzed-dir "$TMP_DIR/no_such_libzed" --dry-run
echo "PASS: all invalid flag/path combinations rejected fail-closed"

echo "=== 3. Deterministic --dry-run & seed partitioning ==="
dry1="$(bash "$TARGET" --zedc "$DUMMY_ZEDC" --libzed-dir "$DRY_LIBZED" \
  --jobs 4 --iters 10 --seed 500 --out-dir "$TMP_DIR/out_dry" --dry-run)"
dry2="$(bash "$TARGET" --zedc "$DUMMY_ZEDC" --libzed-dir "$DRY_LIBZED" \
  --jobs 4 --iters 10 --seed 500 --out-dir "$TMP_DIR/out_dry" --dry-run)"
assert_eq "$dry1" "$dry2" "--dry-run output must be deterministic across repeated runs"
assert_contains "$dry1" "active_shards: 4" "active_shards=4"
assert_contains "$dry1" "shard=0 seed_start=500 count=3 seed_end=502" "shard 0 range"
assert_contains "$dry1" "shard=1 seed_start=503 count=3 seed_end=505" "shard 1 range"
assert_contains "$dry1" "shard=2 seed_start=506 count=2 seed_end=507" "shard 2 range"
assert_contains "$dry1" "shard=3 seed_start=508 count=2 seed_end=509" "shard 3 range"

# Clamping when jobs > iters
dry_clamp="$(bash "$TARGET" --zedc "$DUMMY_ZEDC" --libzed-dir "$DRY_LIBZED" \
  --jobs 8 --iters 3 --seed 10 --out-dir "$TMP_DIR/out_clamp" --dry-run)"
assert_contains "$dry_clamp" "active_shards: 3" "clamps active_shards to iters=3"
assert_contains "$dry_clamp" "shard=0 seed_start=10 count=1 seed_end=10" "clamped shard 0"
assert_contains "$dry_clamp" "shard=1 seed_start=11 count=1 seed_end=11" "clamped shard 1"
assert_contains "$dry_clamp" "shard=2 seed_start=12 count=1 seed_end=12" "clamped shard 2"

# --smoke defaults
dry_smoke="$(bash "$TARGET" --zedc "$DUMMY_ZEDC" --libzed-dir "$DRY_LIBZED" \
  --smoke --seed 77 --out-dir "$TMP_DIR/out_smoke" --dry-run)"
assert_contains "$dry_smoke" "active_shards: 2" "--smoke defaults to 2 shards"
assert_contains "$dry_smoke" "iters: 6" "--smoke defaults to 6 iters"
assert_contains "$dry_smoke" "shard=0 seed_start=77 count=3 seed_end=79" "--smoke shard 0"
assert_contains "$dry_smoke" "shard=1 seed_start=80 count=3 seed_end=82" "--smoke shard 1"

# Verify self_fuzz_v2 library modules ending in `_test` (no `main()`) are not misclassified as harnesses
if [ -f "$ROOT/zed/tooling/self_fuzz_v2/fuzz_w101_param_type_test.zed" ]; then
  if printf '%s\n' "$dry1" | grep -Fq "[sfv2_fuzz_w101_param_type_test]"; then
    fail "library module fuzz_w101_param_type_test.zed must not be classified as a runnable harness"
  fi
  assert_contains "$dry1" "[sfv2_fuzz_w101_param_type_test_rtg_tests]" \
    "fuzz_w101_param_type_test_rtg_tests discovered as runnable harness"
  assert_contains "$dry1" "fuzz_ecs_4_pillars_gen.zed" \
    "16-generator live emitter includes fuzz_ecs_4_pillars_gen.zed"
  assert_contains "$dry1" "[sf_fuzz_ecs_4_pillars_gen_rtg_tests]" \
    "fuzz_ecs_4_pillars_gen_rtg_tests discovered as runnable harness"
fi
echo "PASS: deterministic seed partitioning & --dry-run verified"

# Resolve real zedc for integration & negative reproducer capture tests
# (mirrors `scripts/run_bootstrapped_self_fuzz.sh`: prefer `/tmp/stage2_latest`).
REAL_ZEDC="${ZEDC_BIN:-${ZEDC:-}}"
if [ -z "$REAL_ZEDC" ] && [ -x /tmp/stage2_latest ]; then
  REAL_ZEDC="/tmp/stage2_latest"
elif [ -z "$REAL_ZEDC" ] && [ -x /home/luke/.local/bin/zedc ]; then
  REAL_ZEDC="/home/luke/.local/bin/zedc"
elif [ -z "$REAL_ZEDC" ] && command -v zedc >/dev/null 2>&1; then
  REAL_ZEDC="$(command -v zedc)"
fi

if [ -n "$REAL_ZEDC" ] && [ -x "$REAL_ZEDC" ] && [ -f "$LIBZED_DIR/src/fuzz_smt/zed_fuzz_cli.zed" ]; then
  echo "=== 4a. Negative reproducer capture: simulated leak/crash + ddmin minimization ==="
  MOCK_LEAK_ZEDC="$TMP_DIR/mock_leak_zedc"
  cat >"$MOCK_LEAK_ZEDC" <<EOF
#!/usr/bin/env bash
set -euo pipefail
if [ "\${1:-}" = "check" ] && [ -f "\${2:-}" ] && grep -q 'seed=300' "\$2"; then
  echo "zed-s1-rc: leak detected: g_s1_live_objects=7" >&2
  exit 86
fi
exec "$REAL_ZEDC" "\$@"
EOF
  chmod +x "$MOCK_LEAK_ZEDC"

  LEAK_OUT="$TMP_DIR/repro_leak_out"
  leak_rc=0
  bash "$TARGET" \
    --zedc "$MOCK_LEAK_ZEDC" \
    --libzed-dir "$LIBZED_DIR" \
    --jobs 1 --iters 1 --seed 300 --no-wasm \
    --skip-harnesses --skip-live-generators \
    --out-dir "$LEAK_OUT" >"$TMP_DIR/leak_run.out" 2>"$TMP_DIR/leak_run.err" || leak_rc=$?
  if [ "$leak_rc" -eq 0 ]; then
    fail "expected non-zero exit when compiler leaks on seed=300"
  fi
  [ -f "$LEAK_OUT/summary.txt" ] || fail "missing summary.txt on leak repro run"
  assert_contains "$(cat "$LEAK_OUT/summary.txt")" "failures=" "summary.txt records failures"
  leak_repro_dir="$(find "$LEAK_OUT/reproducers" -maxdepth 1 -type d -name 'repro_*_seed300_*check_crash' | head -n 1)"
  [ -n "$leak_repro_dir" ] || fail "missing leak reproducer directory for seed=300"
  [ -s "$leak_repro_dir/original.zed" ] || fail "missing original.zed in leak reproducer"
  [ -s "$leak_repro_dir/minimized.zed" ] || fail "missing minimized.zed in leak reproducer"
  [ -s "$leak_repro_dir/meta.txt" ] || fail "missing meta.txt in leak reproducer"
  assert_contains "$(cat "$leak_repro_dir/meta.txt")" "exit_code=86" "meta.txt records exit_code=86"
  assert_contains "$(cat "$leak_repro_dir/stderr.log")" "leak detected" "stderr.log captures leak detail"
  orig_l="$(wc -l <"$leak_repro_dir/original.zed" | tr -d ' ')"
  min_l="$(wc -l <"$leak_repro_dir/minimized.zed" | tr -d ' ')"
  if [ "$min_l" -ge "$orig_l" ]; then
    fail "expected ddmin to shrink leak reproducer (orig=$orig_l, min=$min_l)"
  fi
  echo "PASS: leak/crash reproducer captured and ddmin-minimized ($orig_l -> $min_l lines)"

  echo "=== 4b. Negative reproducer capture: simulated fmt-idempotency failure ==="
  MOCK_FMT_ZEDC="$TMP_DIR/mock_fmt_zedc"
  cat >"$MOCK_FMT_ZEDC" <<EOF
#!/usr/bin/env bash
set -euo pipefail
if [ "\${1:-}" = "fmt" ] && [ -f "\${2:-}" ] && grep -q 'seed=201' "\$2"; then
  "$REAL_ZEDC" "\$@"
  printf '// non-idempotent-drift\n'
  exit 0
fi
exec "$REAL_ZEDC" "\$@"
EOF
  chmod +x "$MOCK_FMT_ZEDC"

  FMT_OUT="$TMP_DIR/repro_fmt_out"
  fmt_rc=0
  bash "$TARGET" \
    --zedc "$MOCK_FMT_ZEDC" \
    --libzed-dir "$LIBZED_DIR" \
    --jobs 2 --iters 2 --seed 200 --no-wasm \
    --skip-harnesses --skip-live-generators \
    --out-dir "$FMT_OUT" >"$TMP_DIR/fmt_run.out" 2>"$TMP_DIR/fmt_run.err" || fmt_rc=$?
  if [ "$fmt_rc" -eq 0 ]; then
    fail "expected non-zero exit on fmt-idempotency failure for seed=201"
  fi
  fmt_repro_dir="$(find "$FMT_OUT/reproducers" -maxdepth 1 -type d -name 'repro_*_seed201_*fmt_idempotency' | head -n 1)"
  [ -n "$fmt_repro_dir" ] || fail "missing fmt_idempotency reproducer directory for seed=201"
  [ -s "$fmt_repro_dir/original.zed" ] || fail "missing original.zed in fmt reproducer"
  [ -s "$fmt_repro_dir/minimized.zed" ] || fail "missing minimized.zed in fmt reproducer"
  [ -s "$fmt_repro_dir/meta.txt" ] || fail "missing meta.txt in fmt reproducer"
  echo "PASS: fmt-idempotency failure captured cleanly with non-zero exit"

  echo "=== 5. Positive end-to-end bootstrapped self-fuzz run ==="
  SMOKE_JOBS=4
  if command -v nproc >/dev/null 2>&1; then
    nproc_v="$(nproc 2>/dev/null || echo 4)"
    if [[ "$nproc_v" =~ ^[1-9][0-9]*$ ]]; then
      SMOKE_JOBS="$nproc_v"
      if [ "$SMOKE_JOBS" -gt 8 ]; then
        SMOKE_JOBS=8
      fi
    fi
  fi
  SMOKE_OUT="$TMP_DIR/smoke_pass_out"
  bash "$TARGET" \
    --zedc "$REAL_ZEDC" \
    --libzed-dir "$LIBZED_DIR" \
    --jobs "$SMOKE_JOBS" --iters 2 --seed 1337 \
    --out-dir "$SMOKE_OUT" >"$TMP_DIR/smoke_ok.out" 2>&1 || {
      cat "$TMP_DIR/smoke_ok.out" >&2
      fail "positive bootstrapped self-fuzz run failed"
    }
  smoke_summary="$(cat "$SMOKE_OUT/summary.txt")"
  assert_contains "$smoke_summary" "bootstrap_fuzz_cli_ok=1" "zed_fuzz_cli bootstrapped"
  assert_contains "$smoke_summary" "bootstrap_ucr_ok=1" "unified_corpus_runner bootstrapped"
  assert_contains "$smoke_summary" "bootstrap_sf_emitter_ok=1" "16-generator sf_emitter bootstrapped"
  assert_contains "$smoke_summary" "dialect_ecs_pillars_mask=" "ECS 5-pillar dialect mask recorded"
  assert_contains "$smoke_summary" "harnesses_failed=0" "zero pure-Zed harness failures"
  h_disc="$(awk -F= '/^harnesses_discovered=/{print $2}' "$SMOKE_OUT/summary.txt")"
  h_pass="$(awk -F= '/^harnesses_passed=/{print $2}' "$SMOKE_OUT/summary.txt")"
  if [ -z "$h_disc" ] || [ "$h_disc" -le 0 ]; then
    fail "expected positive harnesses_discovered (got='$h_disc')"
  fi
  assert_eq "$h_pass" "$h_disc" "all discovered pure-Zed harnesses must pass"
  assert_contains "$smoke_summary" "sf_live_generated=2" "sf_emitter generated 2 live cases"
  assert_contains "$smoke_summary" "sf_live_passed=2" "sf_emitter live cases passed 2/2"
  assert_contains "$smoke_summary" "sf_live_bugs=0" "zero sf_emitter live bugs"
  assert_contains "$smoke_summary" "failures=0" "zero failures"
  if printf '%s\n' "$smoke_summary" | grep -Fq "wasm_emit_supported=1"; then
    assert_contains "$smoke_summary" "wasm_emitted_ok=2" "wasm lowering passed on 2/2 seeds"
  else
    assert_contains "$smoke_summary" "wasm_emit_supported=0" "wasm probe recorded unsupported dialect"
    assert_contains "$smoke_summary" "native_executed_ok=8" "native fallback executed 8/8 valid programs"
    assert_contains "$smoke_summary" "diff_parity_ok=8" "differential fmt parity passed 8/8"
  fi
  assert_contains "$smoke_summary" "negative_mutants_checked=2" "negative stress passed on 2/2 seeds"
  echo "PASS: end-to-end bootstrapped self-fuzz passed with 0 failures ($h_pass/$h_disc harnesses)"
else
  echo "SKIP: live zedc integration tests (no executable zedc or libzed found)"
fi

echo "=== 6. D411/D414/D416/D418 shell harness regression checks ==="
# D411: safe meta reader must handle pipe/shell metacharacters in SF_EXP_OUT (seed 34: 12.625|102|127|1) without executing commands
D411_META="$TMP_DIR/sf_34.meta"
cat >"$D411_META" <<'METAEOF'
SF_GEN=wasm_c61
SF_MODE=valid
SF_EXP=0
SF_EXP_OUT=12.625|102|127|1
SF_DIAG=
METAEOF
if grep -Eq '^[[:space:]]*source "\$sf_meta"' "$TARGET"; then
  fail "D411 regression: run_bootstrapped_self_fuzz.sh must not source sf_meta"
fi
SF_GEN="" SF_MODE="" SF_EXP="0" SF_EXP_OUT="" SF_DIAG=""
while IFS='=' read -r _k _v; do
  case "$_k" in
    SF_GEN) SF_GEN="$_v" ;;
    SF_MODE) SF_MODE="$_v" ;;
    SF_EXP) SF_EXP="$_v" ;;
    SF_EXP_OUT) SF_EXP_OUT="$_v" ;;
    SF_DIAG) SF_DIAG="$_v" ;;
  esac
done <"$D411_META"
assert_eq "$SF_EXP_OUT" "12.625|102|127|1" "D411 safe meta read preserves pipe output verbatim"

# D414: missing program else branch and TOTAL_SF_GENERATED < ITERS guard must exist
grep -Fq "sf_missing_program" "$TARGET" || fail "D414 records sf_missing_program failure"
grep -Fq 'TOTAL_SF_GENERATED" -lt "$ITERS"' "$TARGET" || fail "D414 fails when sf_emitter emits fewer programs than ITERS"
grep -Fq "WARN: listed harness missing:" "$TARGET" || fail "D414 warns when a listed harness file is missing"

# D416 & D418: source helper functions directly from TARGET and unit-test classify_fatal_rc, diag_matches_output, stdout_mismatch
HELPER_EXTRACT="$TMP_DIR/helpers.sh"
awk '/^is_fatal_rc_or_log\(\)/,/^rng_next\(\)/' "$TARGET" | sed '$d' >"$HELPER_EXTRACT"
bash -c '
  set -euo pipefail
  source "$1"
  scratch="$2"
  : >"$scratch/empty.log"
  [ "$(classify_fatal_rc 139 "$scratch/empty.log")" = "sig:139" ] || exit 11
  [ "$(classify_fatal_rc 124 "$scratch/empty.log")" = "timeout:124" ] || exit 12
  [ "$(classify_fatal_rc 86 "$scratch/empty.log")" = "leak:86" ] || exit 13
  [ "$(classify_fatal_rc 87 "$scratch/empty.log")" = "uaf:87" ] || exit 14
  [ "$(classify_fatal_rc 1 "$scratch/empty.log")" = "nonfatal" ] || exit 15

  printf "parse error: expected statement (E_EMPTY_STMT: empty ;)\n" >"$scratch/d1.log"
  diag_matches_output "E_SYN_EMPTY_STMT" "$scratch/d1.log" || exit 21
  ! diag_matches_output "E_TYPE_MISMATCH" "$scratch/d1.log" || exit 22
  ! diag_matches_output "E_CAPABILITY_DENIED" "$scratch/d1.log" || exit 23
  ! diag_matches_output "" "$scratch/d1.log" || exit 24

  printf "check error: [m::main] type mismatch: expected int, got Utf8String\n" >"$scratch/d2.log"
  diag_matches_output "E_TYPE_MISMATCH" "$scratch/d2.log" || exit 25
  ! diag_matches_output "E_SYN_EMPTY_STMT" "$scratch/d2.log" || exit 26

  # D416: check_crash shrink predicate must reject normal exit-1 error when original was sig:139
  ZEDC="$scratch/mock_crash_zedc"
  cat >"$ZEDC" <<'\''MOCK'\''
#!/usr/bin/env bash
if grep -q "trigger_segfault" "$2"; then
  exit 139
fi
echo "check error: workspace defines no functions" >&2
exit 1
MOCK
  chmod +x "$ZEDC"
  run_strict_timed() { "$@"; }
  printf "trigger_segfault\n" >"$scratch/c_crash.zed"
  printf "empty\n" >"$scratch/c_empty.zed"
  repro_still_fails "check_crash" "$scratch/c_crash.zed" "$scratch" 0 "sig:139" || exit 31
  ! repro_still_fails "check_crash" "$scratch/c_empty.zed" "$scratch" 0 "sig:139" || exit 32
' _ "$HELPER_EXTRACT" "$TMP_DIR" || fail "D416/D418 helper unit tests failed (rc=$?)"
grep -Fq "stdout_mismatch)" "$TARGET" || fail "D416 shrinker supports stdout_mismatch"
grep -Fq "reject_missing_diag" "$TARGET" || fail "D418 fails closed on missing reject diag"
echo "PASS: D411/D414/D416/D418 shell harness regression checks passed"

echo "TEST_RUN_BOOTSTRAPPED_SELF_FUZZ_OK"

