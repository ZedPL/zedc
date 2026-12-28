#!/usr/bin/env bash
# Fail-closed full test-suite discovery, manifest accounting, corpus smoke check,
# native compile+link+run harness, exit-code contract verification, and stage1_driver
# reachability gate (closes CLAUDE_AUDIT.md B2, B6, B11, B12, B13, T14, T15, T16, Z3
# and CODEX_AUDIT.md Q1, Q2).
set -euo pipefail

SCRIPT_DIR="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd -- "$SCRIPT_DIR/.." && pwd)"

COMPILER="${ZEDC:-}"
RT_SHIM_OBJ=""
MAIN_SHIM_OBJ=""
TIMEOUT_SECS="60"
LIMIT_COUNT="0"
SHARD_SPEC=""
SHARD_INDEX="0"
SHARD_TOTAL="0"
MODE_LIST_COUNTS=0
MODE_MANIFEST=0
MODE_CHECK_ONLY=0
MODE_RUN_TESTS=0
MODE_RUN_RTG=0
MODE_REPORT_UNRUN_MAINS=0
MODE_CHECK_T224_PROBES=0
MODE_STRICT_RUN=0
MODE_CHECK_REACHABILITY=0
MODE_STRICT_REACHABILITY=0
MODE_CHECK_EXIT_CODES=0
MODE_SELF_TEST=0
MODE_ZERO_C_SHIM=0
EXPLICIT_ZERO_C_SHIM=0
MODE_LEGACY_C_SHIM=0
EXIT_CONVENTION=""
EXPLICIT_FAIL_ON_ZERO_TESTS=0
SUITE_FILTER="all"
EXPECTED_FAIL_MANIFEST=""
SKIP_MANIFEST=""
MANIFEST_JSON_OUT=""
REACHABILITY_ALLOWLIST=""
UNRUN_MAINS_ALLOWLIST=""
REACHABILITY_ROOT=""
EXIT_CODES_DIR=""
TARGET_ID=""
RUNNER_CMD=""
BIN_EXT=""
CC_BIN="${CC:-}"
CC_EXPLICIT=0
LD_BIN="${ZED_LD:-}"
PURE_RT_ARCHIVE=""
PURE_START_OBJ=""
JOBS="${JOBS:-8}"
CALLER_PWD="$(pwd)"
declare -a EXPLICIT_FILES=()

TMP_DIR=""
cleanup() {
  if [ -n "$TMP_DIR" ] && [ -d "$TMP_DIR" ]; then
    rm -rf -- "$TMP_DIR"
  fi
}
trap 'exit 129' HUP
trap 'exit 130' INT
trap 'exit 143' TERM
trap cleanup EXIT

die() {
  printf 'ERROR: %s\n' "$*" >&2
  exit 1
}

usage() {
  cat <<'EOF'
Usage: scripts/check_all_test_suites.sh [OPTIONS]

Fail-closed full test-suite discovery, Q1 manifest accounting, check, and native
compile+link+run runner (CLAUDE_AUDIT.md B2, B6, B11, B12, B13, Z3; CODEX_AUDIT.md Q1, Q2).

Discovers 100% of pure-Zed test files via pattern matching across ALL of zed/:
  - zed/tests/ (all subdirectories, including *_test*.zed, port_rust_suites/, reject/)
  - zed/selfhost/**/tests/ (+ package-level *_test.zed / *_tests.zed / tests.zed)
  - zed/backend/**/tests/ (+ package-level *_test.zed / *_tests.zed / tests.zed)
  - zed/lib/**/tests/ (+ package-level *_test.zed / *_tests.zed / tests.zed)
  - zed/corpus/examples/ (or zed/corpus/ when examples live directly under zed/corpus/)
  - extended: ALL remaining */tests/*.zed, *_test*.zed, and tests.zed across zed/
    (zed/apps, zed/bootstrap, zed/examples, zed/prelude, zed/tooling, and extra *_test_*.zed)

Fails closed if ANY expected suite root or discovered test directory is missing
or contains 0 .zed files, if ANY *_test*.zed / */tests/*.zed file under zed/ is
undiscovered, if any /reject/ fixture lacks an expected diagnostic marker, if any
skip-manifest entry omits an explicit owner or reason, or if a test run or shard
executes 0 tests.

Options:
  --list-counts                    Print exact .zed file counts per suite directory
  --manifest                       Print per-package discovered-vs-executed manifest with
                                   explicit owner/reason for every skipped or non-runnable
                                   fixture (works standalone or combined with --run-tests /
                                   --check-only)
  --manifest-json <path>           Write structured JSON manifest (implies --manifest)
  --check-only                     Run <compiler> check over discovered suites + corpus
  --run-tests                      Compile, link (default: pure-Zed libzed_rt_pure.a +
                                   zed_start.o via ld.lld/ld -static -nostdlib on x86_64-linux;
                                   explicit --rt-shim/--legacy-c-shim fallback), and RUN
                                   every discovered test with main() -> int OR public 0-arg
                                   test_*() -> bool functions, enforcing unambiguous exact
                                   int64_t PASS/FAIL contracts (T14/T15; fail-closed on 0
                                   executed tests [Q2] or ambiguous return values; reject
                                   fixtures verify boundary-matched expected diagnostics)
  --exit-convention <mode>         PASS/FAIL contract mode for --run-tests / --run-rtg:
                                   auto (default for --run-tests: exact 0 for 0=PASS tests,
                                     exact N for pass-count/expect-exit tests, direct native
                                     calls for public 0-arg test_*() -> bool functions,
                                     fail-closed on ambiguous mains),
                                   zero (default for --run-rtg: require zed_main()==0),
                                   strict (require 0=PASS on all mains; reject nonzero-pass
                                     or ambiguous conventions fail-closed)
  --fail-on-zero-tests             Explicitly enforce fail-closed non-zero test execution
                                   (always active for --run-tests/--run-rtg; also enforces
                                   non-zero test declarations for --check-only/--manifest)
  --run-rtg                        Compile (emit-obj), link with pure-Zed libzed_rt_pure.a +
                                   zed_start.o (default on x86_64-linux; explicit --rt-shim /
                                   --legacy-c-shim fallback), and RUN RTG & stdlib regression
                                   suites in parallel with per-test timeout and strict exit-code 0
                                   (prints "checked only" for any test without a main entry;
                                   default suites: selfhost-rtg,backend-rtg,lib-tests)
  --strict                         With --run-tests / --run-rtg, also run each test with
                                   ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1
  --suite <list>                   Comma-separated filter for --manifest/--check-only/
                                   --run-tests/--run-rtg:
                                   all (default), tests, selfhost, backend, lib, corpus,
                                   extended, apps, bootstrap, examples, prelude, tooling,
                                   selfhost-rtg, backend-rtg, lib-tests, lib-rtg,
                                   extended-rtg, benchmarks-rtg, rtg
  --shard <K/N>                    Run deterministic contiguous shard K of N (1 <= K <= N)
                                   over canonically sorted discovered files (fails closed if
                                   invalid or if shard selects 0 files)
  --limit <N>                      Cap queued files to N for a bounded smoke subset (explicitly
                                   labeled smoke-subset; remaining files accounted as deferred)
  --file <path>                    Explicit test file(s) for --manifest/--check-only/
                                   --run-tests/--run-rtg (repeatable)
  --compiler <path>                Explicit compiler binary path (or set ZEDC=<path>; REQUIRED
                                   for --check-only / --run-tests / --run-rtg; never defaults
                                   to /tmp/stage2_latest)
  --target <id>                    Target triple for emit-obj and link flags (e.g. x86_64-linux,
                                   aarch64-linux, riscv64-linux, x86_64-macos, x86_64-windows)
  --runner <cmd>                   Optional runner command (e.g. "qemu-riscv64 -L ...") used to
                                   execute cross-compiled compiler and test binaries
  --ext <.exe>                     Optional executable extension for Windows targets
  --rt-shim <path>                 Optional explicit legacy/mock rt_shim.o path (opts out of
                                   default pure-Zed runtime; forbidden with explicit --zero-c-shim)
  --main-shim <path>               Optional explicit legacy/mock main_shim.o path (opts out of
                                   default pure-Zed runtime; forbidden with explicit --zero-c-shim)
  --legacy-c-shim                  Explicitly opt in to legacy rt_shim.c + cc linking while C shims
                                   still exist on disk (forbidden with explicit --zero-c-shim)
  --zero-c-shim                    DEFAULT on x86_64-linux: build/reuse pure-Zed libzed_rt_pure.a +
                                   zed_start.o and link/execute tests via ld.lld/ld -static -nostdlib
                                   -e _start with ZERO rt_shim.c / main_shim.c / mcp_tty_bridge.c / cc / -lc;
                                   when passed explicitly, enforces strict fail-closed rejection of --cc/--rt-shim
  --ld <path>                      Pure static ELF linker for --zero-c-shim (ld.lld or ld; refuses cc)
  --pure-rt-archive <path>         Optional prebuilt libzed_rt_pure.a for --zero-c-shim
  --pure-start-obj <path>          Optional prebuilt zed_start.o for --zero-c-shim
  --timeout <secs>                 Per-file timeout in seconds for check/emit-obj/link/run (default: 60)
  --cc <path>                      C99 compiler for linking and shim builds (default: gcc/clang/cc)
  --expected-fail-manifest <f>     Optional manifest of "<relpath> <pattern>" expected-fail entries
  --skip-manifest <f>              Optional manifest of "<relpath>|<owner>|<reason>" skipped
                                   fixtures (fails closed if owner/reason missing or path absent)
  --jobs <N>                       Parallel worker count (default: 8)
  --check-reachability             Audit non-test stage1_driver/*.zed reachability; fails closed
                                   on any unreachable file not listed in --reachability-allowlist
  --reachability-allowlist <f>     Newline-separated list of accepted unreachable repo-relative paths
  --strict-reachability            Exit non-zero if ANY non-test stage1_driver/*.zed is unreachable
  --report-unrun-mains             Report zed/tests/*.zed files with numeric main() not
                                   imported elsewhere and lacking *_rtg_tests.zed (T225/T397);
                                   fails closed unless every reported file is listed in
                                   --unrun-mains-allowlist and no *_rtg_tests.zed duplicate exists.
  --unrun-mains-allowlist <f>      Newline-separated list of known unrun-main exception paths.
  --check-t224-probes              Run literal S409/S410/C129 compiler probes (T224);
                                   fails until all three compiler faults are repaired.
  --check-exit-codes               Fail-closed audit of zed/lib test main() exit codes (0 pass, 1..125 fail)
  --self-test                      Run full fail-closed self-test suite (alias: --verify-fail-closed)
  --verify-fail-closed             Alias for --self-test
  -h, --help                       Show this help text
EOF
}

resolve_cc() {
  if [ -n "$CC_BIN" ]; then
    command -v "$CC_BIN" >/dev/null 2>&1 || die "C compiler not found: $CC_BIN"
    printf '%s\n' "$CC_BIN"
    return 0
  fi
  local cand
  for cand in gcc clang cc; do
    if command -v "$cand" >/dev/null 2>&1; then
      printf '%s\n' "$cand"
      return 0
    fi
  done
  die "no C99 compiler found (tried gcc, clang, cc)"
}

is_forbidden_zero_c_shim_token() {
  local raw="${1:-}"
  local norm base
  [ -n "$raw" ] || return 0
  norm="$(printf '%s' "$raw" | tr '\\' '/' | tr '[:upper:]' '[:lower:]')"
  base="$(basename "$norm")"
  # P84(1): Match linker flags only on tokens starting with '-', and forbidden names on basename only
  # so a build directory like `/work/x-libc/` never rejects clean inputs.
  case "$norm" in
    -l*|-*dynamic-linker*|-*libc*)
      return 0 ;;
  esac
  case "$base" in
    *rt_shim*|*mcp_tty_bridge*|*main_shim*|*zed-entry.c*|*libc.so*|*libc.a*|*libcmt*)
      return 0 ;;
    *.c|*.h|cc|gcc|clang|c++|g++|clang++|tcc|crt0.o|crt1.o|scrt1.o|rcrt1.o|gcrt1.o|crti.o|crtn.o|crtbegin.o|crtend.o|libc.a|libc.so|libc.so.6|libcmt.lib)
      return 0 ;;
  esac
  return 1
}

resolve_zero_c_shim_ld() {
  local cand="${LD_BIN:-}"
  local base
  if [ -n "$cand" ]; then
    if is_forbidden_zero_c_shim_token "$cand"; then
      die "--zero-c-shim forbids C compiler / C-shim linker: $cand (requires ld.lld or ld)"
    fi
    base="$(basename "$(printf '%s' "$cand" | tr '\\' '/' | tr '[:upper:]' '[:lower:]')")"
    case "$base" in
      ld.lld|ld|ld.bfd|ld.lld-*) ;;
      *) die "--zero-c-shim requires ld.lld or ld, refusing: $cand" ;;
    esac
    command -v "$cand" >/dev/null 2>&1 || die "--zero-c-shim linker not found on PATH: $cand"
    printf '%s\n' "$cand"
    return 0
  fi
  for cand in ld.lld ld; do
    if command -v "$cand" >/dev/null 2>&1; then
      printf '%s\n' "$cand"
      return 0
    fi
  done
  die "no pure static ELF linker (ld.lld or ld) found on PATH for --zero-c-shim"
}

resolve_caller_path() {
  local p="$1"
  case "$p" in
    /*) printf '%s\n' "$p" ;;
    *)
      if [ -e "$CALLER_PWD/$p" ]; then
        printf '%s/%s\n' "$CALLER_PWD" "$p"
      else
        printf '%s\n' "$p"
      fi
      ;;
  esac
}

require_timeout_tool() {
  if [ "$(uname -s)" = "Linux" ]; then
    command -v timeout >/dev/null 2>&1 || die "GNU timeout utility is required"
  fi
}

require_explicit_compiler() {
  local mode="$1"
  [ -n "$COMPILER" ] || die "--compiler <path> (or ZEDC=<path>) is required for ${mode} (refusing to default to /tmp/stage2_latest)"
  if [ -e "$CALLER_PWD/$COMPILER" ] && [[ "$COMPILER" != /* ]]; then
    COMPILER="$CALLER_PWD/$COMPILER"
  elif [ -e "$REPO_ROOT/$COMPILER" ] && [[ "$COMPILER" != /* ]]; then
    COMPILER="$REPO_ROOT/$COMPILER"
  elif [[ "$COMPILER" != */* ]] && command -v "$COMPILER" >/dev/null 2>&1; then
    COMPILER="$(command -v "$COMPILER")"
  fi
  [ -x "$COMPILER" ] || die "compiler binary not found or not executable: $COMPILER"
}

validate_positive_int() {
  local flag="$1"
  local val="$2"
  if ! [[ "$val" =~ ^[1-9][0-9]*$ ]]; then
    die "${flag} must be a positive integer, got: ${val}"
  fi
}

validate_shard_spec() {
  local spec="$1"
  if ! [[ "$spec" =~ ^([1-9][0-9]*)/([1-9][0-9]*)$ ]]; then
    die "--shard must be K/N with positive integers 1 <= K <= N, got: ${spec}"
  fi
  local k="${BASH_REMATCH[1]}"
  local n="${BASH_REMATCH[2]}"
  if [ "$k" -lt 1 ] || [ "$k" -gt "$n" ]; then
    die "--shard index K must satisfy 1 <= K <= N, got: ${spec}"
  fi
  SHARD_SPEC="${k}/${n}"
  SHARD_INDEX="$k"
  SHARD_TOTAL="$n"
}

# B6: Exact whole-line output assertion using `grep -Fx` instead of substring `grep -q`.
assert_exact_line_match() {
  local label="$1"
  local expected="$2"
  local actual="$3"
  local norm
  norm="$(printf '%s' "$actual" | tr -d '\r')"
  if ! printf '%s\n' "$norm" | grep -Fxq -- "$expected" || [ "$norm" != "$expected" ]; then
    printf 'EXACT_MATCH_FAIL (%s): expected exact line %q, got %q\n' "$label" "$expected" "$norm" >&2
    return 1
  fi
  return 0
}

# B6: Fail-closed non-empty directory check for any expected suite directory.
require_nonempty_zed_dir() {
  local dir="$1"
  local label="${2:-$1}"
  [ -d "$dir" ] || die "expected test directory is missing (${label}): ${dir}"
  local n
  n="$(find "$dir" -maxdepth 1 -type f -name '*.zed' | wc -l | tr -d '[:space:]')"
  [ "$n" -gt 0 ] || die "expected test directory contains 0 .zed files (${label}): ${dir}"
  printf '%s\n' "$n"
}

resolve_corpus_root() {
  if [ -d "$REPO_ROOT/zed/corpus/examples" ]; then
    printf '%s\n' "zed/corpus/examples"
  elif [ -d "$REPO_ROOT/zed/corpus" ]; then
    printf '%s\n' "zed/corpus"
  else
    die "expected corpus directory is missing: neither zed/corpus/examples nor zed/corpus exists"
  fi
}

assert_no_singular_rtg_test_files() {
  local root="${1:-zed}"
  [ -d "$root" ] || return 0
  local bad
  bad="$(find "$root" -type f -name '*_rtg_test.zed' | LC_ALL=C sort -u)"
  if [ -n "$bad" ]; then
    die "singular '*_rtg_test.zed' file(s) found (must end in '_rtg_tests.zed' so CI executes them):"$'\n'"${bad}"
  fi
}

assert_no_orphan_rtg_test_files() {
  local all_rtg covered orphans
  all_rtg="$({
    if [ -d "zed" ]; then find zed -type f -name '*_rtg_tests.zed'; fi
    if [ -d "benchmarks" ]; then find benchmarks -type f -name '*_rtg_tests.zed'; fi
  } | LC_ALL=C sort -u)"
  [ -n "$all_rtg" ] || return 0
  covered="$({
    if [ -d "zed/selfhost" ]; then find zed/selfhost -type f -name '*_rtg_tests.zed'; fi
    if [ -d "zed/backend" ]; then find zed/backend -type f -name '*_rtg_tests.zed'; fi
    if [ -d "zed/lib" ]; then
      find zed/lib -type f -path '*/tests/*_tests.zed'
      find zed/lib -type f -name '*_rtg_tests.zed'
    fi
    if [ -d "zed" ]; then
      find zed -type f -name '*_rtg_tests.zed' \
        ! -path 'zed/selfhost/*' ! -path 'zed/backend/*' ! -path 'zed/lib/*'
    fi
    if [ -d "benchmarks" ]; then find benchmarks -type f -name '*_rtg_tests.zed'; fi
  } | LC_ALL=C sort -u)"
  orphans="$(LC_ALL=C comm -23 <(printf '%s\n' "$all_rtg") <(if [ -n "$covered" ]; then printf '%s\n' "$covered"; fi))"
  if [ -n "$orphans" ]; then
    die "orphan '*_rtg_tests.zed' file(s) belong to no --run-rtg suite (move under a tests/ directory):"$'\n'"${orphans}"
  fi
}

assert_rtg_test_file_hygiene() {
  (
    cd "$REPO_ROOT"
    assert_no_singular_rtg_test_files "zed"
    assert_no_singular_rtg_test_files "benchmarks"
    assert_no_orphan_rtg_test_files
  )
}

report_unrun_zed_tests_mains() {
  local fail_on_unlisted="${1:-1}"
  cd "$REPO_ROOT"
  if [ -n "$UNRUN_MAINS_ALLOWLIST" ] && [ ! -f "$UNRUN_MAINS_ALLOWLIST" ]; then
    die "unrun-mains allowlist file not found: $UNRUN_MAINS_ALLOWLIST"
  fi
  python3 - "$fail_on_unlisted" "$UNRUN_MAINS_ALLOWLIST" <<'PY'
import glob
import os
import re
import sys

fail_on_unlisted = sys.argv[1] == "1"
allowlist_path = sys.argv[2]

allowed = set()
if allowlist_path:
    with open(allowlist_path, "r", encoding="utf-8") as fh:
        for raw in fh:
            line = raw.strip()
            if line and not line.startswith("#"):
                allowed.add(line.replace(os.sep, "/"))

all_tests = sorted(glob.glob(os.path.join("zed", "tests", "**", "*.zed"), recursive=True))
all_repo = sorted(glob.glob(os.path.join("zed", "**", "*.zed"), recursive=True))
test_set = set(p.replace(os.sep, "/") for p in all_tests)

import_re = re.compile(r'^\s*import\s+([A-Za-z0-9_.]+)', re.M)
imported_stems = set()
for path in all_repo:
    with open(path, "r", encoding="utf-8", errors="replace") as fh:
        for m in import_re.finditer(fh.read()):
            for part in m.group(1).split("."):
                imported_stems.add(part)

main_re = re.compile(
    r'^\s*(?:fn\s+)?main\s*\([^)]*\)\s*->\s*(?:int|i64|i32|u64|u32|f64)\b',
    re.M,
)

unrun = []
duplicates = []
for path in all_tests:
    norm = path.replace(os.sep, "/")
    base = os.path.basename(norm)
    if base.endswith("_rtg_tests.zed"):
        continue
    stem = os.path.splitext(base)[0]
    if stem in imported_stems:
        continue
    with open(path, "r", encoding="utf-8", errors="replace") as fh:
        if main_re.search(fh.read()):
            unrun.append(norm)
            twin = os.path.join(os.path.dirname(norm), stem + "_rtg_tests.zed").replace(os.sep, "/")
            if twin in test_set:
                duplicates.append((norm, twin))

print(f"=== Unrun zed/tests/ files with numeric main() lacking *_rtg_tests.zed ({len(unrun)}) ===")
for item in unrun:
    print(f"  UNRUN_MAIN  {item}")

for dup, twin in duplicates:
    print(f"  UNRUN_DUPLICATE_OF_RTG  {dup} (duplicates {twin})", file=sys.stderr)

if fail_on_unlisted:
    unexpected = [item for item in unrun if item not in allowed]
    if duplicates or unexpected:
        for item in unexpected:
            print(f"  UNRUN_MAIN_UNEXPECTED  {item}", file=sys.stderr)
        print(
            f"ERROR: --report-unrun-mains found {len(unexpected)} unlisted unrun main(s) "
            f"and {len(duplicates)} duplicate(s) of *_rtg_tests.zed (T397)",
            file=sys.stderr,
        )
        sys.exit(1)
PY
}

run_t224_compiler_probes() {
  require_explicit_compiler "--check-t224-probes"
  local tmp_dir
  tmp_dir="$(mktemp -d)"
  trap 'rm -rf "${tmp_dir:-}"' RETURN

  local use_pure_rt=0
  local ld_bin="" pure_rt_ar="" pure_start_o=""
  local cc_bin="" rt_obj="${RT_SHIM_OBJ:-}" main_obj="${MAIN_SHIM_OBJ:-}"
  if [ "$MODE_ZERO_C_SHIM" -eq 1 ]; then
    use_pure_rt=1
    ld_bin="$(resolve_zero_c_shim_ld)"
    build_pure_rt_runtime "$tmp_dir"
    pure_rt_ar="$_BUILT_PURE_RT_ARCHIVE"
    pure_start_o="$_BUILT_PURE_START_OBJ"
  else
    cc_bin="$(resolve_cc)"
    if [ -z "$rt_obj" ]; then
      local rt_shim_c="$REPO_ROOT/zed/selfhost/stage1_driver/rt_shim.c"
      [ -f "$rt_shim_c" ] || die "missing legacy runtime shim C source: $rt_shim_c (omit --legacy-c-shim/--cc to use default pure-Zed libzed_rt_pure.a + zed_start.o)"
      rt_obj="$tmp_dir/rt_shim.o"
      "$cc_bin" -std=gnu11 -O2 -Wall -Wextra -Werror -c "$rt_shim_c" -o "$rt_obj"
    fi
    if [ -z "$main_obj" ]; then
      main_obj="$tmp_dir/main_shim.o"
      cat >"$tmp_dir/main_shim.c" <<'CEOF'
extern long long zed_main(int argc, char **argv);
int main(int argc, char **argv) { return (int)zed_main(argc, argv); }
CEOF
      "$cc_bin" -std=gnu11 -O2 -Wall -Wextra -Werror -c "$tmp_dir/main_shim.c" -o "$main_obj"
    fi
  fi

  _link_t224_probe() {
    local obj_in="$1" bin_out="$2"
    if [ "$use_pure_rt" -eq 1 ]; then
      "$ld_bin" -static -nostdlib --build-id=none -e _start \
        "$pure_start_o" "$obj_in" --start-group "$pure_rt_ar" --end-group -o "$bin_out" \
        && chmod 0755 "$bin_out"
    else
      "$cc_bin" -no-pie "$obj_in" "$rt_obj" "$main_obj" -o "$bin_out"
    fi
  }

  local fails=0

  # Probe 1 (S409): bare operators `(-)` / `min` / `(+)` as first-class function values
  cat >"$tmp_dir/probe_s409.zed" <<'ZEOF'
PortCaps = [];
struct Ops { f_sub: (int, int) -> int, f_min: (int, int) -> int, f_add: (int, int) -> int }
apply2(f: (int, int) -> int, a: int, b: int) -> int = f(a, b);
main() -> int {
    ops = Ops(f_sub: (-), f_min: min, f_add: (+));
    fs = ops.f_sub;
    fm = ops.f_min;
    fa = ops.f_add;
    if fs(10, 3) == 7 && fm(10, 3) == 3 && fa(10, 3) == 13
        && apply2((-), 10, 3) == 7 && apply2(min, 10, 3) == 3 { 0 } else { 1 }
}
ZEOF
  if "$COMPILER" check "$tmp_dir/probe_s409.zed" >/dev/null 2>&1 \
    && "$COMPILER" emit-obj "$tmp_dir/probe_s409.zed" "$tmp_dir/probe_s409.o" >/dev/null 2>&1 \
    && _link_t224_probe "$tmp_dir/probe_s409.o" "$tmp_dir/probe_s409" >/dev/null 2>&1 \
    && ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 "$tmp_dir/probe_s409" >/dev/null 2>&1; then
    echo "T224_PROBE_PASS  S409 (bare operator values)"
  else
    echo "T224_PROBE_FAIL  S409 (bare operator values: compiler fault still present)"
    fails=$((fails + 1))
  fi

  # Probe 2 (S410): `[k, 2] >< (div)` with runtime k = -7 must yield -4 (not -3)
  cat >"$tmp_dir/probe_s410.zed" <<'ZEOF'
PortCaps = [];
neg_val(x: int) -> int = 0 - x;
main() -> int {
    k = neg_val(7);
    q1 = [k, 2] >< (div);
    q2 = [2].foldl(k, (div));
    if q1 == -4 && q2 == -4 { 0 } else { 1 }
}
ZEOF
  if "$COMPILER" check "$tmp_dir/probe_s410.zed" >/dev/null 2>&1 \
    && "$COMPILER" emit-obj "$tmp_dir/probe_s410.zed" "$tmp_dir/probe_s410.o" >/dev/null 2>&1 \
    && _link_t224_probe "$tmp_dir/probe_s410.o" "$tmp_dir/probe_s410" >/dev/null 2>&1 \
    && ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 "$tmp_dir/probe_s410" >/dev/null 2>&1; then
    echo "T224_PROBE_PASS  S410 ([k, 2] >< (div) with k=-7 == -4)"
  else
    echo "T224_PROBE_FAIL  S410 ([k, 2] >< (div) with k=-7 != -4: compiler fault still present)"
    fails=$((fails + 1))
  fi

  # Probe 3 (C129): passing an overloaded function name where the second overload matches
  cat >"$tmp_dir/probe_c129.zed" <<'ZEOF'
PortCaps = [];
local ov_score(s: Utf8String) -> int = s.len;
local ov_score(x: int) -> int = x * 2 + 1;
local apply_i(f: int -> int, x: int) -> int = f(x);
local apply_s(f: Utf8String -> int, s: Utf8String) -> int = f(s);
main() -> int {
    if apply_i(ov_score, 10) == 21 && apply_s(ov_score, "hello") == 5 { 0 } else { 1 }
}
ZEOF
  if "$COMPILER" check "$tmp_dir/probe_c129.zed" >/dev/null 2>&1 \
    && "$COMPILER" emit-obj "$tmp_dir/probe_c129.zed" "$tmp_dir/probe_c129.o" >/dev/null 2>&1 \
    && _link_t224_probe "$tmp_dir/probe_c129.o" "$tmp_dir/probe_c129" >/dev/null 2>&1 \
    && ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 "$tmp_dir/probe_c129" >/dev/null 2>&1; then
    echo "T224_PROBE_PASS  C129 (overloaded function name passed to HOF)"
  else
    echo "T224_PROBE_FAIL  C129 (overloaded function name passed to HOF: compiler fault still present)"
    fails=$((fails + 1))
  fi

  echo "T224_PROBES_SUMMARY: failed=${fails}/3"
  [ "$fails" -eq 0 ]
}

discover_suite_files() {
  local suite="$1"
  local corpus_root
  corpus_root="$(resolve_corpus_root)"
  (
    cd "$REPO_ROOT"
    case "$suite" in
      tests)
        [ -d "zed/tests" ] || die "expected suite root missing: zed/tests"
        find zed/tests -type f -name '*.zed' | LC_ALL=C sort
        ;;
      selfhost)
        [ -d "zed/selfhost" ] || die "expected suite root missing: zed/selfhost"
        {
          find zed/selfhost -type f -path '*/tests/*.zed'
          find zed/selfhost -type f -not -path '*/tests/*' \
            \( -name '*_test.zed' -o -name '*_tests.zed' -o -name 'tests.zed' \)
        } | LC_ALL=C sort -u
        ;;
      backend)
        [ -d "zed/backend" ] || die "expected suite root missing: zed/backend"
        {
          find zed/backend -type f -path '*/tests/*.zed'
          find zed/backend -type f -not -path '*/tests/*' \
            \( -name '*_test.zed' -o -name '*_tests.zed' -o -name 'tests.zed' \)
        } | LC_ALL=C sort -u
        ;;
      lib)
        [ -d "zed/lib" ] || die "expected suite root missing: zed/lib"
        {
          find zed/lib -type f -path '*/tests/*.zed'
          find zed/lib -type f -not -path '*/tests/*' \
            \( -name '*_test.zed' -o -name '*_tests.zed' -o -name 'tests.zed' \)
        } | LC_ALL=C sort -u
        ;;
      corpus)
        [ -d "$corpus_root" ] || die "expected corpus root missing: $corpus_root"
        find "$corpus_root" -type f -name '*.zed' | LC_ALL=C sort
        ;;
      apps|bootstrap|examples|prelude|tooling|verify)
        [ -d "zed/${suite}" ] || die "expected suite root missing: zed/${suite}"
        find "zed/${suite}" -type f \
          \( -path '*/tests/*.zed' -o -name '*_test*.zed' -o -name 'tests.zed' \) \
          | LC_ALL=C sort -u
        ;;
      extended)
        [ -d "zed" ] || die "expected root missing: zed"
        python3 - "$corpus_root" <<'PYEXT'
import os, re, sys
corpus_root = sys.argv[1].rstrip("/")
core_seen = set()
ext_files = []
test_name_re = re.compile(r'(?:_test[^/]*\.zed$|^tests\.zed$)')
for dp, _dn, fn in os.walk("zed"):
    for f in fn:
        if not f.endswith(".zed"):
            continue
        p = os.path.join(dp, f).replace(os.sep, "/")
        parts = p.split("/")
        if len(parts) < 2:
            continue
        top = parts[1]
        in_core = False
        if top == "tests" or p.startswith(corpus_root + "/"):
            in_core = True
        elif top in ("selfhost", "backend", "lib"):
            if (len(parts) >= 4 and parts[-2] == "tests") or f.endswith("_test.zed") or f.endswith("_tests.zed") or f == "tests.zed":
                in_core = True
        if in_core:
            core_seen.add(p)
            continue
        if "/tests/" in p or test_name_re.search(f):
            ext_files.append(p)
for p in sorted(set(ext_files) - core_seen):
    print(p)
PYEXT
        ;;
      selfhost-rtg)
        [ -d "zed/selfhost" ] || die "expected suite root missing: zed/selfhost"
        find zed/selfhost -type f -name '*_rtg_tests.zed' | LC_ALL=C sort -u
        ;;
      backend-rtg)
        [ -d "zed/backend" ] || die "expected suite root missing: zed/backend"
        find zed/backend -type f -name '*_rtg_tests.zed' | LC_ALL=C sort -u
        ;;
      lib-tests)
        [ -d "zed/lib" ] || die "expected suite root missing: zed/lib"
        find zed/lib -type f -path '*/tests/*_tests.zed' | LC_ALL=C sort -u
        ;;
      lib-rtg)
        [ -d "zed/lib" ] || die "expected suite root missing: zed/lib"
        find zed/lib -type f -name '*_rtg_tests.zed' | LC_ALL=C sort -u
        ;;
      extended-rtg)
        [ -d "zed" ] || die "expected suite root missing: zed"
        find zed -type f -name '*_rtg_tests.zed' \
          ! -path 'zed/selfhost/*' ! -path 'zed/backend/*' ! -path 'zed/lib/*' \
          | LC_ALL=C sort -u
        ;;
      benchmarks-rtg)
        if [ -d "benchmarks" ]; then
          find benchmarks -type f -name '*_rtg_tests.zed' | LC_ALL=C sort -u
        fi
        ;;
      rtg)
        [ -d "zed" ] || die "expected suite root missing: zed"
        {
          find zed -type f -name '*_rtg_tests.zed'
          if [ -d "benchmarks" ]; then
              find benchmarks -type f -name '*_rtg_tests.zed'
          fi
        } | LC_ALL=C sort -u
        ;;
      *)
        die "unknown suite name: $suite (expected: all, tests, selfhost, backend, lib, corpus, extended, apps, bootstrap, examples, prelude, tooling, verify, selfhost-rtg, backend-rtg, lib-tests, lib-rtg, extended-rtg, benchmarks-rtg, rtg)"
        ;;
    esac
  )
}

collect_target_files() {
  local out_list="$1"
  local action="${2:-}"
  : > "$out_list"
  if [ "${#EXPLICIT_FILES[@]}" -gt 0 ]; then
    local ef resolved_ef
    for ef in "${EXPLICIT_FILES[@]}"; do
      resolved_ef="$(resolve_caller_path "$ef")"
      [ -f "$resolved_ef" ] || die "explicit --file not found: $ef"
      printf 'explicit\t%s\n' "$resolved_ef" >> "$out_list"
    done
    printf '[discover] explicit files=%d\n' "${#EXPLICIT_FILES[@]}"
    return 0
  fi

  assert_rtg_test_file_hygiene

  local -a suites=()
  local -a optional_suites=()
  if [ "$SUITE_FILTER" = "all" ]; then
    if [ "$action" = "run_rtg" ]; then
      suites=(selfhost-rtg backend-rtg lib-tests)
      optional_suites=(lib-rtg extended-rtg benchmarks-rtg)
    else
      suites=(tests selfhost backend lib corpus)
      optional_suites=(extended benchmarks-rtg)
    fi
  else
    local -a raw_suites=()
    IFS=',' read -r -a raw_suites <<< "$SUITE_FILTER"
    local rs
    for rs in "${raw_suites[@]}"; do
      [ -n "$rs" ] || continue
      if [ "$action" = "run_rtg" ]; then
        case "$rs" in
          selfhost) suites+=(selfhost-rtg) ;;
          backend) suites+=(backend-rtg) ;;
          lib) suites+=(lib-tests) ;;
          extended) suites+=(extended-rtg) ;;
          *) suites+=("$rs") ;;
        esac
      else
        suites+=("$rs")
      fi
    done
  fi
  [ "${#suites[@]}" -gt 0 ] || die "no suites selected"

  local s count
  for s in "${suites[@]}"; do
    local sub_list="$TMP_DIR/suite_${s}.txt"
    discover_suite_files "$s" > "$sub_list"
    count="$(wc -l < "$sub_list" | tr -d '[:space:]')"
    [ "$count" -gt 0 ] || die "fail-closed: suite '${s}' discovered 0 files"
    printf '[discover] suite=%s files=%d\n' "$s" "$count"
    awk -v suite="$s" '{ printf "%s\t%s\n", suite, $0 }' "$sub_list" >> "$out_list"
  done
  for s in "${optional_suites[@]}"; do
    local sub_list="$TMP_DIR/suite_${s}.txt"
    discover_suite_files "$s" > "$sub_list"
    count="$(wc -l < "$sub_list" | tr -d '[:space:]')"
    if [ "$count" -gt 0 ]; then
      printf '[discover] suite=%s files=%d\n' "$s" "$count"
      awk -v suite="$s" '{ printf "%s\t%s\n", suite, $0 }' "$sub_list" >> "$out_list"
    fi
  done
}

run_list_counts() {
  assert_rtg_test_file_hygiene
  local corpus_root
  corpus_root="$(resolve_corpus_root)"
  cd "$REPO_ROOT"

  # Fail-closed presence check on all 5 required roots.
  local root
  for root in zed/tests zed/selfhost zed/backend zed/lib "$corpus_root"; do
    [ -d "$root" ] || die "required test suite root is missing: $root"
  done

  local grand_total=0
  local suite_total=0
  local dir_count=0
  local d n pkg_tests

  echo "=== [1/5] zed/tests/ (all subdirectories) ==="
  suite_total=0
  dir_count=0
  while IFS= read -r d; do
    [ -n "$d" ] || continue
    local sub_dirs direct_zed
    direct_zed="$(find "$d" -maxdepth 1 -type f -name '*.zed' | wc -l | tr -d '[:space:]')"
    sub_dirs="$(find "$d" -mindepth 1 -maxdepth 1 -type d | wc -l | tr -d '[:space:]')"
    if [ "$direct_zed" -eq 0 ] && [ "$sub_dirs" -gt 0 ]; then
      continue
    fi
    n="$(require_nonempty_zed_dir "$d" "zed/tests")"
    printf '  %4d  %s\n' "$n" "$d"
    suite_total=$((suite_total + n))
    dir_count=$((dir_count + 1))
  done < <(find zed/tests -type d | LC_ALL=C sort)
  [ "$suite_total" -gt 0 ] || die "discovered 0 test files under zed/tests/"
  printf '  SUBTOTAL zed/tests/: %d files across %d leaf directories\n' "$suite_total" "$dir_count"
  report_unrun_zed_tests_mains 0
  grand_total=$((grand_total + suite_total))

  echo "=== [2/5] zed/selfhost/**/tests/ (+ package *_test.zed / *_tests.zed / tests.zed) ==="
  suite_total=0
  dir_count=0
  while IFS= read -r d; do
    [ -n "$d" ] || continue
    n="$(require_nonempty_zed_dir "$d" "zed/selfhost/**/tests")"
    printf '  %4d  %s\n' "$n" "$d"
    suite_total=$((suite_total + n))
    dir_count=$((dir_count + 1))
  done < <(find zed/selfhost -type d -name tests | LC_ALL=C sort)
  [ "$dir_count" -gt 0 ] || die "discovered 0 tests/ directories under zed/selfhost/"
  pkg_tests="$(find zed/selfhost -type f -not -path '*/tests/*' \
    \( -name '*_test.zed' -o -name '*_tests.zed' -o -name 'tests.zed' \) | wc -l | tr -d '[:space:]')"
  printf '  %4d  %s\n' "$pkg_tests" "zed/selfhost (package-level *_test.zed / *_tests.zed / tests.zed)"
  suite_total=$((suite_total + pkg_tests))
  [ "$suite_total" -gt 0 ] || die "discovered 0 test files under zed/selfhost/"
  printf '  SUBTOTAL zed/selfhost/: %d files (%d tests/ dirs + %d package tests)\n' \
    "$suite_total" "$dir_count" "$pkg_tests"
  grand_total=$((grand_total + suite_total))

  echo "=== [3/5] zed/backend/**/tests/ (+ package *_test.zed / *_tests.zed / tests.zed) ==="
  suite_total=0
  dir_count=0
  while IFS= read -r d; do
    [ -n "$d" ] || continue
    n="$(require_nonempty_zed_dir "$d" "zed/backend/**/tests")"
    printf '  %4d  %s\n' "$n" "$d"
    suite_total=$((suite_total + n))
    dir_count=$((dir_count + 1))
  done < <(find zed/backend -type d -name tests | LC_ALL=C sort)
  [ "$dir_count" -gt 0 ] || die "discovered 0 tests/ directories under zed/backend/"
  pkg_tests="$(find zed/backend -type f -not -path '*/tests/*' \
    \( -name '*_test.zed' -o -name '*_tests.zed' -o -name 'tests.zed' \) | wc -l | tr -d '[:space:]')"
  printf '  %4d  %s\n' "$pkg_tests" "zed/backend (package-level *_test.zed / *_tests.zed / tests.zed)"
  suite_total=$((suite_total + pkg_tests))
  [ "$suite_total" -gt 0 ] || die "discovered 0 test files under zed/backend/"
  printf '  SUBTOTAL zed/backend/: %d files (%d tests/ dirs + %d package tests)\n' \
    "$suite_total" "$dir_count" "$pkg_tests"
  grand_total=$((grand_total + suite_total))

  echo "=== [4/5] zed/lib/**/tests/ (+ package *_test.zed / *_tests.zed / tests.zed) ==="
  suite_total=0
  dir_count=0
  while IFS= read -r d; do
    [ -n "$d" ] || continue
    n="$(require_nonempty_zed_dir "$d" "zed/lib/**/tests")"
    printf '  %4d  %s\n' "$n" "$d"
    suite_total=$((suite_total + n))
    dir_count=$((dir_count + 1))
  done < <(find zed/lib -type d -name tests | LC_ALL=C sort)
  [ "$dir_count" -gt 0 ] || die "discovered 0 tests/ directories under zed/lib/"
  pkg_tests="$(find zed/lib -type f -not -path '*/tests/*' \
    \( -name '*_test.zed' -o -name '*_tests.zed' -o -name 'tests.zed' \) | wc -l | tr -d '[:space:]')"
  printf '  %4d  %s\n' "$pkg_tests" "zed/lib (package-level *_test.zed / *_tests.zed / tests.zed)"
  suite_total=$((suite_total + pkg_tests))
  [ "$suite_total" -gt 0 ] || die "discovered 0 test files under zed/lib/"
  printf '  SUBTOTAL zed/lib/: %d files (%d tests/ dirs + %d package tests)\n' \
    "$suite_total" "$dir_count" "$pkg_tests"
  grand_total=$((grand_total + suite_total))

  echo "=== [5/6] ${corpus_root}/ ==="
  suite_total=0
  dir_count=0
  while IFS= read -r d; do
    [ -n "$d" ] || continue
    n="$(require_nonempty_zed_dir "$d" "$corpus_root")"
    printf '  %4d  %s\n' "$n" "$d"
    suite_total=$((suite_total + n))
    dir_count=$((dir_count + 1))
  done < <(find "$corpus_root" -type d | LC_ALL=C sort)
  [ "$suite_total" -gt 0 ] || die "discovered 0 .zed files under ${corpus_root}/"
  printf '  SUBTOTAL %s/: %d files across %d directories\n' "$corpus_root" "$suite_total" "$dir_count"
  grand_total=$((grand_total + suite_total))

  echo "=== [6/6] extended test suites across remaining zed/ roots & *_test*.zed patterns ==="
  suite_total=0
  dir_count=0
  while IFS= read -r d; do
    [ -n "$d" ] || continue
    case "$d" in
      zed/tests|zed/tests/*|zed/selfhost/*|zed/backend/*|zed/lib/*|"$corpus_root"|"$corpus_root"/*)
        continue
        ;;
    esac
    n="$(require_nonempty_zed_dir "$d" "zed/extended/**/tests")"
    printf '  %4d  %s\n' "$n" "$d"
    dir_count=$((dir_count + 1))
  done < <(find zed -type d -name tests | LC_ALL=C sort)
  local ext_total
  ext_total="$(discover_suite_files extended | wc -l | tr -d '[:space:]')"
  printf '  SUBTOTAL zed/extended/: %d files (%d extra tests/ dirs + extra *_test*.zed / tests.zed)\n' \
    "$ext_total" "$dir_count"
  grand_total=$((grand_total + ext_total))

  # Fail-closed 100% test-file discovery completeness check across ALL of zed/.
  local cov_check
  cov_check="$(python3 - "$corpus_root" <<'PYCOV'
import os, re, sys
corpus_root = sys.argv[1].rstrip("/")
test_name_re = re.compile(r'(?:_test[^/]*\.zed$|^tests\.zed$)')
all_pattern = set()
discovered = set()
for dp, _dn, fn in os.walk("zed"):
    for f in fn:
        if not f.endswith(".zed"):
            continue
        p = os.path.join(dp, f).replace(os.sep, "/")
        parts = p.split("/")
        top = parts[1] if len(parts) >= 2 else ""
        is_test_pat = (top == "tests") or ("/tests/" in p) or bool(test_name_re.search(f))
        if is_test_pat:
            all_pattern.add(p)
        in_core = (
            top == "tests"
            or p.startswith(corpus_root + "/")
            or (top in ("selfhost", "backend", "lib") and (
                (len(parts) >= 4 and parts[-2] == "tests")
                or f.endswith("_test.zed")
                or f.endswith("_tests.zed")
                or f == "tests.zed"
            ))
        )
        in_ext = (not in_core) and ("/tests/" in p or bool(test_name_re.search(f)))
        if in_core or in_ext:
            discovered.add(p)
missed = sorted(all_pattern - discovered)
if missed:
    print(f"ERROR: missed {len(missed)} test files: {missed[:10]}", file=sys.stderr)
    sys.exit(1)
print(f"DISCOVERY_COVERAGE_CHECK: all_zed_test_pattern_files={len(all_pattern)} discovered_test_files={len(all_pattern - set(missed))} coverage=100%")
PYCOV
)"
  echo "$cov_check"
  echo "================================================================"
  printf 'TOTAL_DISCOVERED_TEST_AND_CORPUS_FILES=%d\n' "$grand_total"
}

# Unified Python driver for --manifest, --check-only, --run-tests, and --run-rtg.
# Guarantees identical discovery classification, fail-closed non-zero counts (Q2),
# BOM-safe reject-marker parsing, strict skip-manifest owner/reason validation (Q1),
# smoke-subset --limit accounting, and per-package discovered-vs-executed reporting.
run_suite_driver() {
  local action="$1"
  local rt_obj="${2:-}"
  local main_obj="${3:-}"
  local tty_obj="${4:-}"
  local cc_bin="${5:-}"
  local emit_manifest_flag="$6"

  cd "$REPO_ROOT"
  cleanup
  TMP_DIR="$(mktemp -d "${TMPDIR:-/tmp}/check_all_test_suites_${action}.XXXXXX")"
  local file_list="$TMP_DIR/files.tsv"
  collect_target_files "$file_list" "$action"

  local pure_rt_ar=""
  local pure_start_o=""
  local ld_bin=""
  if [ "$action" = "run_tests" ] || [ "$action" = "run_rtg" ]; then
    if [ "$MODE_ZERO_C_SHIM" -eq 1 ]; then
      [ -z "$RT_SHIM_OBJ" ] || die "--zero-c-shim forbids --rt-shim: $RT_SHIM_OBJ"
      [ -z "$MAIN_SHIM_OBJ" ] || die "--zero-c-shim forbids --main-shim: $MAIN_SHIM_OBJ"
      [ "$CC_EXPLICIT" -eq 0 ] || die "--zero-c-shim forbids --cc: $CC_BIN (use --ld ld.lld or --ld ld)"
      ld_bin="$cc_bin"
      cc_bin=""
      build_pure_rt_runtime "$TMP_DIR"
      pure_rt_ar="$_BUILT_PURE_RT_ARCHIVE"
      pure_start_o="$_BUILT_PURE_START_OBJ"
    else
      build_runtime_shims "$cc_bin" "$TMP_DIR"
      rt_obj="${RT_SHIM_OBJ:-$TMP_DIR/rt_shim.o}"
      main_obj="${MAIN_SHIM_OBJ:-$TMP_DIR/main_shim.o}"
      if [ -f "$TMP_DIR/mcp_tty_bridge.o" ]; then
        tty_obj="$TMP_DIR/mcp_tty_bridge.o"
      fi
    fi
  fi

  python3 - \
    "$action" \
    "$REPO_ROOT" \
    "$COMPILER" \
    "$cc_bin" \
    "$TMP_DIR" \
    "$rt_obj" \
    "$main_obj" \
    "$tty_obj" \
    "$file_list" \
    "$EXPECTED_FAIL_MANIFEST" \
    "$SKIP_MANIFEST" \
    "$JOBS" \
    "$TIMEOUT_SECS" \
    "$MODE_STRICT_RUN" \
    "$LIMIT_COUNT" \
    "$emit_manifest_flag" \
    "$MANIFEST_JSON_OUT" \
    "$TARGET_ID" \
    "$RUNNER_CMD" \
    "$BIN_EXT" \
    "$SHARD_INDEX" \
    "$SHARD_TOTAL" \
    "$EXIT_CONVENTION" \
    "$EXPLICIT_FAIL_ON_ZERO_TESTS" \
    "$MODE_ZERO_C_SHIM" \
    "$ld_bin" \
    "$pure_rt_ar" \
    "$pure_start_o" <<'PY'
import collections
import concurrent.futures
import json
import os
import platform
import re
import shlex
import shutil
import subprocess
import sys

(
    action,
    repo_root,
    compiler,
    cc_bin,
    work_dir,
    rt_shim_o,
    main_shim_o,
    tty_bridge_o,
    file_list_path,
    xfail_manifest_path,
    skip_manifest_path,
    jobs_str,
    timeout_str,
    strict_str,
    limit_str,
    emit_manifest_str,
    manifest_json_out,
    target_id,
    runner_cmd_str,
    bin_ext,
    shard_index_str,
    shard_total_str,
    exit_convention_arg,
    explicit_fail_on_zero_str,
    zero_c_shim_str,
    ld_bin,
    pure_rt_archive,
    pure_start_obj,
) = sys.argv[1:29]

zero_c_shim = zero_c_shim_str == "1"
objcopy_bin = shutil.which("objcopy") or shutil.which("llvm-objcopy")

jobs = max(1, int(jobs_str))
timeout_secs = max(1, int(timeout_str))
strict_run = strict_str == "1"
limit_count = max(0, int(limit_str))
shard_index = int(shard_index_str)
shard_total = int(shard_total_str)
is_sharded = shard_total > 0
shard_label = f"{shard_index}/{shard_total}" if is_sharded else ""
emit_manifest = emit_manifest_str == "1" or bool(manifest_json_out)
is_native_run_action = action in ("run_tests", "run_rtg")
effective_exit_conv = exit_convention_arg or ("zero" if action == "run_rtg" else "auto")
explicit_fail_on_zero = explicit_fail_on_zero_str == "1"
runner_parts = shlex.split(runner_cmd_str) if runner_cmd_str.strip() else []
timeout_bin = shutil.which("timeout") or shutil.which("gtimeout")
nm_bin = shutil.which("nm") or shutil.which("llvm-nm")

def detect_host_target():
    sys_name = platform.system()
    mach = platform.machine().lower()
    if mach in ("x86_64", "amd64"):
        arch = "x86_64"
    elif mach in ("aarch64", "arm64"):
        arch = "aarch64"
    else:
        arch = mach
    if sys_name == "Linux":
        return f"{arch}-linux"
    if sys_name == "Darwin":
        return f"{arch}-macos"
    if sys_name == "Windows" or sys_name.startswith(("MINGW", "MSYS", "CYGWIN")):
        return f"{arch}-windows"
    return f"{arch}-{sys_name.lower()}"

host_target_id = detect_host_target()
is_macos_target = target_id.endswith("-macos") or (not target_id and sys.platform == "darwin")
is_windows_target = (
    target_id.endswith("-windows")
    or bin_ext == ".exe"
    or (not target_id and sys.platform in ("win32", "cygwin", "msys"))
)


def norm_rel(p):
    if os.path.isabs(p):
        try:
            rel = os.path.relpath(p, repo_root)
            if not rel.startswith(".."):
                return rel.replace(os.sep, "/")
        except ValueError:
            pass
    return p.replace(os.sep, "/")


def load_xfail_manifest(path):
    out = {}
    if not path:
        return out
    if not os.path.isfile(path):
        print(f"ERROR: expected-fail manifest not found: {path}", file=sys.stderr)
        sys.exit(1)
    with open(path, encoding="utf-8") as mf:
        for lineno, raw in enumerate(mf, 1):
            line = raw.strip()
            if not line or line.startswith("#"):
                continue
            parts = line.split(None, 1)
            out[norm_rel(parts[0])] = parts[1].strip() if len(parts) > 1 else ""
    return out


def load_skip_manifest(path):
    out = {}
    if not path:
        return out
    if not os.path.isfile(path):
        print(f"ERROR: skip manifest not found: {path}", file=sys.stderr)
        sys.exit(1)
    with open(path, encoding="utf-8") as sf:
        for lineno, raw in enumerate(sf, 1):
            line = raw.strip()
            if not line or line.startswith("#"):
                continue
            if "|" in line:
                parts = [p.strip() for p in line.split("|", 2)]
            elif "\t" in line:
                parts = [p.strip() for p in line.split("\t", 2)]
            else:
                print(
                    f"ERROR: fail-closed skip manifest {path}:{lineno} must be '<path>|<owner>|<reason>'",
                    file=sys.stderr,
                )
                sys.exit(1)
            if len(parts) != 3 or not parts[0] or not parts[1] or not parts[2]:
                print(
                    f"ERROR: fail-closed skip manifest {path}:{lineno} missing path, owner, or reason: {raw.strip()!r}",
                    file=sys.stderr,
                )
                sys.exit(1)
            target_path, owner, reason = parts
            check_path = target_path if os.path.isabs(target_path) else os.path.join(repo_root, target_path)
            if not os.path.isfile(check_path):
                print(
                    f"ERROR: fail-closed skip manifest {path}:{lineno} references nonexistent file: {target_path}",
                    file=sys.stderr,
                )
                sys.exit(1)
            key = norm_rel(target_path)
            out[key] = (owner, reason)
            out[target_path] = (owner, reason)
    return out


xfail_manifest = load_xfail_manifest(xfail_manifest_path)
skip_manifest = load_skip_manifest(skip_manifest_path)

entries = []
seen_entry_rels = set()
with open(file_list_path, encoding="utf-8") as fl:
    for raw in fl:
        ln = raw.rstrip("\r\n")
        if not ln:
            continue
        suite_name, path = ln.split("\t", 1)
        rel_key = norm_rel(path)
        if rel_key in seen_entry_rels:
            continue
        seen_entry_rels.add(rel_key)
        entries.append((suite_name, path))

if not entries:
    print(f"ERROR: fail-closed: 0 files discovered for {action}", file=sys.stderr)
    sys.exit(1)

# Canonical deterministic ordering by repo-relative path so --shard K/N forms an
# exact, order-independent, disjoint partition across all N shards.
entries.sort(key=lambda item: norm_rel(item[1]))

marker_re = re.compile(r'^\s*//[/! ]?\s*expect-(?:check-error|reject)\s*:\s*(.*)$')
expect_exit_re = re.compile(r'^\s*//[/! ]?\s*expect-exit\s*:\s*(-?\d+)\s*$')
main_int_re = re.compile(r'(?m)^main\s*\([^)]*\)\s*->\s*int\b')
main_any_re = re.compile(r'(?m)^main\s*\([^)]*\)')
test_fn_re = re.compile(r'(?m)^test_[A-Za-z0-9_]*\s*\(\s*\)')
pub_test_bool_re = re.compile(r'(?m)^(test_[A-Za-z0-9_]*)\s*\(\s*\)\s*->\s*bool\b')
test_blk_re = re.compile(r'(?m)^test\s+(?:"[^"]*"\s*)?\{')
bench_fn_re = re.compile(r'(?m)^bench_[A-Za-z0-9_]*\s*\(')
fn_int_hdr_re = re.compile(r'(?m)^(?:local\s+)?([a-zA-Z_][a-zA-Z0-9_]*)\s*\([^)]*\)\s*->\s*int(?:\[[^\]]*\])?\s*(?=[={])')
const_int_re = re.compile(r'(?m)^(?:local\s+)?(?:const\s+)?([A-Z_][A-Z0-9_]*)\s*(?::\s*int(?:\[[^\]]*\])?\s*)?=\s*(-?\d+)\s*;')
kmap_entry_re = re.compile(r'#([A-Za-z0-9_]+)\s*->\s*(-?\d+)')
diag_code_re = re.compile(r'^(?:E_[A-Z0-9_]+|#[A-Za-z0-9_]+)$')


def parse_reject_marker(raw_text):
    text = raw_text.strip()
    if not text:
        return ("", [])
    repairs = re.findall(r'\bexpect-repair\s*:\s*([^\s,]+)', text)
    primary = re.split(r'\s+expect-(?:repair|span|order)\s*:', text, maxsplit=1)[0].strip()
    return (primary, repairs)


def diag_pattern_matches(pat, out):
    if not pat:
        return True
    if diag_code_re.match(pat):
        return bool(re.search(rf'(?<![A-Za-z0-9_]){re.escape(pat)}(?![A-Za-z0-9_])', out))
    return pat in out


def strip_line_comments(s):
    return re.sub(r'//[^\n]*', '', s)


def extract_fn_body_and_tail(rest):
    clean = strip_line_comments(rest).strip()
    if clean.startswith('='):
        depth = 0
        in_str = False
        esc = False
        end = len(clean)
        for i, ch in enumerate(clean):
            if in_str:
                if esc:
                    esc = False
                elif ch == '\\':
                    esc = True
                elif ch == '"':
                    in_str = False
                continue
            if ch == '"':
                in_str = True
            elif ch in '([{':
                depth += 1
            elif ch in ')]}':
                depth = max(0, depth - 1)
            elif ch == ';' and depth == 0:
                end = i
                break
        return clean[1:end].strip(), (clean[end + 1:].strip() if end < len(clean) else "")
    if clean.startswith('{'):
        depth = 0
        in_str = False
        esc = False
        end = len(clean)
        for i, ch in enumerate(clean):
            if in_str:
                if esc:
                    esc = False
                elif ch == '\\':
                    esc = True
                elif ch == '"':
                    in_str = False
                continue
            if ch == '"':
                in_str = True
            elif ch == '{':
                depth += 1
            elif ch == '}':
                depth -= 1
                if depth == 0:
                    end = i + 1
                    break
        return clean[:end].strip(), clean[end:].strip()
    return clean, ""


def split_top_level_toks(s, sep):
    out = []
    depth = 0
    in_str = False
    esc = False
    cur = []
    for ch in s:
        if in_str:
            cur.append(ch)
            if esc:
                esc = False
            elif ch == '\\':
                esc = True
            elif ch == '"':
                in_str = False
            continue
        if ch == '"':
            in_str = True
            cur.append(ch)
        elif ch in '([{':
            depth += 1
            cur.append(ch)
        elif ch in ')]}':
            depth = max(0, depth - 1)
            cur.append(ch)
        elif ch == sep and depth == 0:
            part = "".join(cur).strip()
            if part:
                out.append(part)
            cur = []
        else:
            cur.append(ch)
    tail = "".join(cur).strip()
    if tail:
        out.append(tail)
    return out


def resolve_int_token(tok, consts, kmap):
    tok = tok.strip()
    if re.fullmatch(r'-?\d+', tok):
        return int(tok)
    if tok in consts:
        return consts[tok]
    km = re.search(r'#([A-Za-z0-9_]+)', tok)
    if km and km.group(1) in kmap:
        return kmap[km.group(1)]
    return None


def analyze_int_contract(body, tail, consts, kmap, fns, visiting):
    mt = re.match(r'^test\s*\{\s*\(\s*\)\s*->\s*(-?\d+)\s*,?\s*\}', tail)
    if mt:
        v = int(mt.group(1))
        return ("exit_zero", 0) if v == 0 else ("expect_exact", v)

    inner = body[1:-1].strip() if body.startswith('{') and body.endswith('}') else body
    stmts = split_top_level_toks(inner, ';')
    last = stmts[-1] if stmts else ""

    # Bare integer literal (e.g., `main() -> int = 0;` or negative-control `main() -> int = 7;`)
    # ALWAYS uses exit_zero (0=PASS, nonzero=FAIL) so constant failure fixtures fail closed!
    if re.fullmatch(r'-?\d+', inner):
        return ("exit_zero", 0)

    # 1. `count_true([ ... ])` -> expects all N predicates to hold
    mc = re.search(r'\bcount_true\s*\(\s*\[([^\]]+)\]\s*,?\s*\)', last, re.S)
    if mc:
        n = len(split_top_level_toks(mc.group(1), ','))
        if n > 0:
            return ("expect_exact", n)

    # 2. `[ ... ].where(...).len` (direct or via local array binding) -> expects all N predicates
    mw = re.search(r'\[([^\]]+)\]\s*\.\s*where\s*\([^)]*\)\s*\.\s*len', last, re.S)
    if mw:
        n = len(split_top_level_toks(mw.group(1), ','))
        if n > 0:
            return ("expect_exact", n)
    mw_var = re.search(r'\b([a-zA-Z_]\w*)\s*\.\s*where\s*\([^)]*\)\s*\.\s*len', last)
    if mw_var:
        vname = mw_var.group(1)
        for st in stmts[:-1]:
            ma = re.match(rf'^{re.escape(vname)}\s*=\s*\[([^\]]+)\]$', st, re.S)
            if ma:
                n = len(split_top_level_toks(ma.group(1), ','))
                if n > 0:
                    return ("expect_exact", n)

    # 3. `if total == TARGET then total else 0`
    mtot = re.search(
        r'^if\s+[a-zA-Z_]\w*\s*==\s*([A-Z_][A-Z0-9_]*|[A-Z_]+\[#[A-Za-z0-9_]+\]|\d+)\s*'
        r'(?:then|\{)\s*[a-zA-Z_]\w*\s*\}?\s*else\s*\{?\s*0\s*\}?$',
        last,
    )
    if mtot:
        v = resolve_int_token(mtot.group(1), consts, kmap)
        if v is not None and v > 0:
            return ("expect_exact", v)

    # 4. Standard POSIX zero-on-pass idioms
    if (
        re.search(r'\bif\s+[^\n;{}]*!=\s*0\s*\{\s*(?:return\b|[a-zA-Z_]\w*\s*\}\s*else\b)', inner)
        or re.search(r'\bif\s+![^\n;{}]*\{\s*return\s+[1-9]\d*\s*;?\s*\}', inner)
        or (re.search(r'\belse\s+if\b', last) and re.search(r'\belse\s*(?:\{\s*0\s*\}|0)\s*$', last))
        or re.search(r'\bif\s+[^\n;{}]*!=\s*0\s*(?:then|\{)\s*[1-9]\d*\s*\}?\s*else\b', inner)
        or re.search(r'\bif\s+![^\n;{}]*(?:then|\{)\s*[1-9]\d*\s*\}?\s*else\b', inner)
        or re.search(r'\bthen\s+0\s+else\s+[1-9]\d*\b', body)
        or re.search(r'\{\s*0\s*\}\s*else\s*\{\s*[1-9]\d*\s*\}', body)
        or (
            re.search(r'initial\s+\.?(?:bad|fail|fails|err|errs|rc|code|status|e)\s*(?::\s*int)?\s*=\s*0\b', body)
            and (
                re.search(r'while\s+[^;]*(?:==\s*0|!\s*failed)', body)
                or re.search(r'\.(?:bad|fail|fails|err|errs|rc|code|status|e)\b', last)
            )
        )
        or re.match(
            r'^if\s+(?!\s*!)[^;{}]+?(?:then|\{)\s*0\s*\}?\s*else\s*\{?\s*'
            r'(?:[1-9]\d*|[a-zA-Z_]\w*(?:\s*\+\s*[1-9]\d*)?)\s*\}?$',
            last,
            re.S,
        )
    ):
        return ("exit_zero", 0)

    # 5. Weighted pass/fail sum across local bindings (`c1 = if ... then W1 else 0; ...; c1 + c2`)
    wmap = {}
    for st in stmts[:-1]:
        m_asg = re.match(
            r'^([a-zA-Z_]\w*)\s*=\s*if\s+(?!\s*!)[^;{}]+?(?:'
            r'then\s+([A-Za-z0-9_#\[\]]+)\s+else\s+([A-Za-z0-9_#\[\]]+)|'
            r'\{\s*([A-Za-z0-9_#\[\]]+)\s*\}\s*else\s*\{\s*([A-Za-z0-9_#\[\]]+)\s*\})$',
            st,
            re.S,
        )
        if m_asg:
            vn = m_asg.group(1)
            tv = resolve_int_token(m_asg.group(2) or m_asg.group(4), consts, kmap)
            fv = resolve_int_token(m_asg.group(3) or m_asg.group(5), consts, kmap)
            if tv is not None and fv is not None:
                if tv > 0 and fv == 0:
                    wmap[vn] = ("pass", tv)
                elif tv == 0 and fv > 0:
                    wmap[vn] = ("fail", fv)
    if wmap:
        parts = [p.strip() for p in split_top_level_toks(last, '+')]
        if parts and all(p in wmap for p in parts):
            kinds = {wmap[p][0] for p in parts}
            if kinds == {"pass"}:
                return ("expect_exact", sum(wmap[p][1] for p in parts))
            if kinds == {"fail"}:
                return ("exit_zero", 0)
        if re.search(r'\bbitOr\s*\(', last):
            refs = re.findall(r'\b([a-zA-Z_]\w*)\b', last)
            fail_refs = [r for r in refs if r in wmap and wmap[r][0] == "fail"]
            if fail_refs and all(wmap[r][0] == "fail" for r in refs if r in wmap):
                return ("exit_zero", 0)

    # 6. Inline sum of `(if cond then W else 0) + ...`
    plus_terms = split_top_level_toks(last, '+')
    if len(plus_terms) >= 2:
        t_vals = []
        ok_terms = True
        for t in plus_terms:
            ts = t.strip()
            if ts.startswith('(') and ts.endswith(')'):
                ts = ts[1:-1].strip()
            mi = re.fullmatch(
                r'if\s+(?!\s*!)[^;{}]+?(?:'
                r'then\s+([A-Za-z0-9_#\[\]]+)\s+else\s+([A-Za-z0-9_#\[\]]+)|'
                r'\{\s*([A-Za-z0-9_#\[\]]+)\s*\}\s*else\s*\{\s*([A-Za-z0-9_#\[\]]+)\s*\})',
                ts,
                re.S,
            )
            if not mi:
                ok_terms = False
                break
            tv = resolve_int_token(mi.group(1) or mi.group(3), consts, kmap)
            fv = resolve_int_token(mi.group(2) or mi.group(4), consts, kmap)
            if tv is None or fv is None:
                ok_terms = False
                break
            t_vals.append((tv, fv))
        if ok_terms and t_vals:
            if all(tv > 0 and fv == 0 for tv, fv in t_vals):
                return ("expect_exact", sum(tv for tv, _ in t_vals))
            if all(tv == 0 and fv > 0 for tv, fv in t_vals):
                return ("exit_zero", 0)

    # 7. Single non-chained `if <cond> { PASS } else { FAIL }`
    ms = re.fullmatch(
        r'if\s+([^;{}]+?)(?:'
        r'then\s+([A-Za-z0-9_#\[\]-]+)\s+else\s+([A-Za-z0-9_#\[\]-]+)|'
        r'\{\s*([A-Za-z0-9_#\[\]-]+)\s*\}\s*else\s*\{\s*([A-Za-z0-9_#\[\]-]+)\s*\})',
        last,
        re.S,
    )
    if ms and "else" not in ms.group(1) and "!=" not in ms.group(1) and not ms.group(1).lstrip().startswith("!"):
        tv = resolve_int_token(ms.group(2) or ms.group(4), consts, kmap)
        fv = resolve_int_token(ms.group(3) or ms.group(5), consts, kmap)
        if tv is not None and fv is not None:
            if tv == 0 and fv != 0:
                return ("exit_zero", 0)
            if tv != 0 and fv == 0:
                return ("expect_exact", tv)
            if tv > 0 and fv < 0:
                return ("expect_exact", tv)

    # 8. Follow same-file `-> int` helper calls
    mc_single = re.fullmatch(r'([a-zA-Z_]\w*)\s*\([^)]*\)', last)
    if mc_single and mc_single.group(1) in fns and mc_single.group(1) not in visiting:
        cname = mc_single.group(1)
        visiting.add(cname)
        res = analyze_int_contract(fns[cname][0], fns[cname][1], consts, kmap, fns, visiting)
        visiting.remove(cname)
        return res

    callees = re.findall(r'\b([a-zA-Z_]\w*)\s*\(', body)
    helper_callees = [c for c in callees if c in fns and c != "main" and c not in visiting]
    if helper_callees:
        sub_contracts = []
        for c in set(helper_callees):
            visiting.add(c)
            sub_contracts.append(analyze_int_contract(fns[c][0], fns[c][1], consts, kmap, fns, visiting))
            visiting.remove(c)
        if sub_contracts and all(k == "exit_zero" for k, _ in sub_contracts):
            return ("exit_zero", 0)

    return ("ambiguous", None)


def classify_main_contract(src):
    for i, line in enumerate(src.splitlines()[:20]):
        if i == 0 and line.startswith("\ufeff"):
            line = line[1:]
        m = expect_exit_re.match(line)
        if m:
            v = int(m.group(1))
            return ("exit_zero", 0) if v == 0 else ("expect_exact", v)
    consts = {k: int(v) for k, v in const_int_re.findall(src)}
    kmap = {k: int(v) for k, v in kmap_entry_re.findall(src)}
    fns = {}
    for m in fn_int_hdr_re.finditer(src):
        fns[m.group(1)] = extract_fn_body_and_tail(src[m.end():])
    if "main" not in fns:
        return ("none", None)
    return analyze_int_contract(fns["main"][0], fns["main"][1], consts, kmap, fns, {"main"})


def find_uncalled_pub_test_fns(src, pub_test_fns):
    if not pub_test_fns:
        return []
    no_comments = strip_line_comments(src)
    # Remove attached `test { ... }` blocks so self-referencing `test { test_foo() -> true }`
    # does not hide a test_foo() that main() never calls (T17).
    no_attached = re.sub(r'\btest\s*\{[^{}]*\}', '', no_comments)
    uncalled = []
    for name in pub_test_fns:
        # Count identifier occurrences outside the function definition line itself
        occ = len(re.findall(rf'\b{re.escape(name)}\b', no_attached))
        if occ <= 1:
            uncalled.append(name)
    return uncalled


def package_for(suite_name, path):
    rel = norm_rel(path)
    parts = rel.split("/")
    if len(parts) >= 3 and parts[0] == "zed":
        root = parts[1]
        if root == "corpus":
            return "corpus"
        if root in ("lib", "backend", "selfhost", "tooling", "apps", "bootstrap", "prelude", "examples", "verify"):
            if parts[2] == "tests" or parts[2].endswith(".zed"):
                return root
            return f"{root}/{parts[2]}"
        if root == "tests":
            if parts[2].endswith(".zed"):
                return "tests"
            return f"tests/{parts[2]}"
    if suite_name == "explicit":
        return "explicit"
    return suite_name


def read_head_marker(path):
    try:
        with open(path, encoding="utf-8", errors="replace") as fh:
            for idx in range(15):
                line = fh.readline()
                if not line:
                    break
                if idx == 0 and line.startswith("\ufeff"):
                    line = line[1:]
                m = marker_re.match(line)
                if m:
                    return m.group(1).strip()
    except OSError:
        pass
    return None


def dir_has_sibling_reject_marker(path):
    parent = os.path.dirname(path)
    if not os.path.isfile(os.path.join(parent, "zed.manifest")):
        return False
    base = os.path.basename(path)
    try:
        for name in sorted(os.listdir(parent)):
            if name == base or not name.endswith(".zed"):
                continue
            if read_head_marker(os.path.join(parent, name)) is not None:
                return True
    except OSError:
        pass
    return False


def classify_file(suite_name, path):
    rel = norm_rel(path)
    pkg = package_for(suite_name, path)
    if rel in skip_manifest or path in skip_manifest:
        owner, reason = skip_manifest.get(rel) or skip_manifest[path]
        return {
            "suite": suite_name,
            "package": pkg,
            "path": path,
            "rel": rel,
            "kind": "explicit_skip",
            "expected_pattern": "",
            "extra_patterns": [],
            "test_decls": 0,
            "main_contract": "none",
            "expected_exit": None,
            "pub_test_fns": [],
            "uncalled_test_fns": [],
            "owner": owner,
            "reason": reason,
        }

    try:
        src = open(path, encoding="utf-8", errors="replace").read()
    except OSError as exc:
        return {
            "suite": suite_name,
            "package": pkg,
            "path": path,
            "rel": rel,
            "kind": "io_error",
            "expected_pattern": str(exc),
            "extra_patterns": [],
            "test_decls": 0,
            "main_contract": "none",
            "expected_exit": None,
            "pub_test_fns": [],
            "uncalled_test_fns": [],
            "owner": "io",
            "reason": str(exc),
        }

    has_main_int = bool(main_int_re.search(src))
    has_main_any = bool(main_any_re.search(src))
    pub_test_fns = sorted(set(pub_test_bool_re.findall(src)))
    test_decl_count = len(test_fn_re.findall(src)) + len(test_blk_re.findall(src))
    if has_main_int:
        test_decl_count += 1

    # 1. Explicit expected-fail manifest or marker
    if rel in xfail_manifest:
        pat, extra_pats = parse_reject_marker(xfail_manifest[rel])
        return {
            "suite": suite_name,
            "package": pkg,
            "path": path,
            "rel": rel,
            "kind": "compile_fail",
            "expected_pattern": pat,
            "extra_patterns": extra_pats,
            "test_decls": max(1, test_decl_count),
            "main_contract": "none",
            "expected_exit": None,
            "pub_test_fns": [],
            "uncalled_test_fns": [],
            "owner": "diagnostics-suite",
            "reason": f"expected-diagnostic compile-fail fixture ({pat or 'any-error'})",
        }

    marker = read_head_marker(path)
    if marker is not None:
        pat, extra_pats = parse_reject_marker(marker)
        if not pat:
            return {
                "suite": suite_name,
                "package": pkg,
                "path": path,
                "rel": rel,
                "kind": "empty_reject_marker",
                "expected_pattern": "__EMPTY_MARKER__",
                "extra_patterns": [],
                "test_decls": 0,
                "main_contract": "none",
                "expected_exit": None,
                "pub_test_fns": [],
                "uncalled_test_fns": [],
                "owner": "diagnostics-suite",
                "reason": "expect-reject/expect-check-error marker has empty diagnostic code",
            }
        return {
            "suite": suite_name,
            "package": pkg,
            "path": path,
            "rel": rel,
            "kind": "compile_fail",
            "expected_pattern": pat,
            "extra_patterns": extra_pats,
            "test_decls": max(1, test_decl_count),
            "main_contract": "none",
            "expected_exit": None,
            "pub_test_fns": [],
            "uncalled_test_fns": [],
            "owner": "diagnostics-suite",
            "reason": f"expected-diagnostic compile-fail fixture ({pat})",
        }

    if "/reject/" in f"/{rel}":
        if dir_has_sibling_reject_marker(path):
            parent_rel = os.path.dirname(rel)
            return {
                "suite": suite_name,
                "package": pkg,
                "path": path,
                "rel": rel,
                "kind": "reject_helper_module",
                "expected_pattern": "",
                "extra_patterns": [],
                "test_decls": 0,
                "main_contract": "none",
                "expected_exit": None,
                "pub_test_fns": [],
                "uncalled_test_fns": [],
                "owner": "diagnostics-suite",
                "reason": f"helper unit imported by sibling reject fixture in {parent_rel}",
            }
        return {
            "suite": suite_name,
            "package": pkg,
            "path": path,
            "rel": rel,
            "kind": "missing_reject_marker",
            "expected_pattern": "__MISSING_MARKER__",
            "extra_patterns": [],
            "test_decls": 0,
            "main_contract": "none",
            "expected_exit": None,
            "pub_test_fns": [],
            "uncalled_test_fns": [],
            "owner": "diagnostics-suite",
            "reason": "file under reject/ lacks expect-reject/expect-check-error marker",
        }

    # 2. Corpus fixtures (multi-file helper modules vs stdin/stdout corpus entrypoints)
    if suite_name == "corpus" or rel.startswith("zed/corpus/"):
        parent = os.path.dirname(path)
        if (
            os.path.basename(path) != "main.zed"
            and os.path.isfile(os.path.join(parent, "zed.manifest"))
            and os.path.isfile(os.path.join(parent, "main.zed"))
        ):
            parent_rel = os.path.dirname(rel)
            return {
                "suite": suite_name,
                "package": pkg,
                "path": path,
                "rel": rel,
                "kind": "corpus_helper_module",
                "expected_pattern": "",
                "extra_patterns": [],
                "test_decls": 0,
                "main_contract": "none",
                "expected_exit": None,
                "pub_test_fns": [],
                "uncalled_test_fns": [],
                "owner": "corpus-suite",
                "reason": f"helper module imported by sibling {parent_rel}/main.zed",
            }
        if not has_main_int:
            return {
                "suite": suite_name,
                "package": pkg,
                "path": path,
                "rel": rel,
                "kind": "corpus_stdin_program",
                "expected_pattern": "",
                "extra_patterns": [],
                "test_decls": 1 if has_main_any else 0,
                "main_contract": "none",
                "expected_exit": None,
                "pub_test_fns": [],
                "uncalled_test_fns": [],
                "owner": "corpus-suite",
                "reason": "stdin/stdout MainArgs corpus smoke fixture verified via compiler check",
            }

    # 3. Runnable standalone native tests with `main(...) -> int`
    if has_main_int:
        m_contract, exp_exit = classify_main_contract(src)
        uncalled_fns = find_uncalled_pub_test_fns(src, pub_test_fns)
        return {
            "suite": suite_name,
            "package": pkg,
            "path": path,
            "rel": rel,
            "kind": "runnable_main",
            "expected_pattern": "",
            "extra_patterns": [],
            "test_decls": test_decl_count,
            "main_contract": m_contract,
            "expected_exit": exp_exit,
            "pub_test_fns": pub_test_fns,
            "uncalled_test_fns": uncalled_fns,
            "owner": "",
            "reason": "",
        }

    # 4. Non-main fixtures: classify explicitly with owner & reason (Q1/T14)
    if rel.endswith("_bench.zed") or bench_fn_re.search(src):
        return {
            "suite": suite_name,
            "package": pkg,
            "path": path,
            "rel": rel,
            "kind": "pmu_bench_fixture",
            "expected_pattern": "",
            "extra_patterns": [],
            "test_decls": test_decl_count,
            "main_contract": "none",
            "expected_exit": None,
            "pub_test_fns": pub_test_fns,
            "uncalled_test_fns": [],
            "owner": "pmu-bench-harness",
            "reason": "PMU benchmark fixture without main() -> int; executed via zedc bench --require-pmu",
        }
    if pub_test_fns:
        return {
            "suite": suite_name,
            "package": pkg,
            "path": path,
            "rel": rel,
            "kind": "runnable_test_fns",
            "expected_pattern": "",
            "extra_patterns": [],
            "test_decls": test_decl_count,
            "main_contract": "test_fns",
            "expected_exit": None,
            "pub_test_fns": pub_test_fns,
            "uncalled_test_fns": [],
            "owner": "",
            "reason": "",
        }
    if test_decl_count > 0:
        return {
            "suite": suite_name,
            "package": pkg,
            "path": path,
            "rel": rel,
            "kind": "unit_test_decls",
            "expected_pattern": "",
            "extra_patterns": [],
            "test_decls": test_decl_count,
            "main_contract": "none",
            "expected_exit": None,
            "pub_test_fns": [],
            "uncalled_test_fns": [],
            "owner": "zed-test-runner",
            "reason": "declares local/parameterized test_*()/test {} without standalone main() -> int; verified via compiler check",
        }
    return {
        "suite": suite_name,
        "package": pkg,
        "path": path,
        "rel": rel,
        "kind": "support_module_no_main",
        "expected_pattern": "",
        "extra_patterns": [],
        "test_decls": 0,
        "main_contract": "none",
        "expected_exit": None,
        "pub_test_fns": [],
        "uncalled_test_fns": [],
        "owner": "suite-fixture-owner",
        "reason": "support/library fixture without main() -> int; verified via compiler check",
    }


classified = [classify_file(s, p) for s, p in entries]

missing_markers = [c for c in classified if c["kind"] in ("missing_reject_marker", "empty_reject_marker")]
io_errors = [c for c in classified if c["kind"] == "io_error"]
if action == "manifest" and (missing_markers or io_errors):
    for c in missing_markers + io_errors:
        print(f"FAIL [{c['kind'].upper()}] {c['rel']}: {c['reason']}", file=sys.stderr)
    sys.exit(1)

# Determine execution selection (with optional --shard K/N and --limit N smoke subset).
is_smoke = limit_count > 0 and action in ("check_only", "run_tests", "run_rtg")
selected_indices = set()
shard_indices_set = set()
if action == "manifest":
    if is_sharded:
        eligible_idx = [i for i, c in enumerate(classified) if c["kind"] != "explicit_skip"]
        m_elig = len(eligible_idx)
        s_start = ((shard_index - 1) * m_elig) // shard_total
        s_end = (shard_index * m_elig) // shard_total
        shard_slice = eligible_idx[s_start:s_end]
        if not shard_slice:
            print(
                f"ERROR: fail-closed (Q2): --shard {shard_label} selected 0 files out of {m_elig} eligible",
                file=sys.stderr,
            )
            sys.exit(1)
        shard_indices_set = set(shard_slice)
        print(f"[shard] shard={shard_label} selected={len(shard_slice)} eligible={m_elig} discovered={len(classified)}")
    selected_indices = set()
else:
    eligible_idx = [i for i, c in enumerate(classified) if c["kind"] != "explicit_skip"]
    if is_sharded:
        m_elig = len(eligible_idx)
        s_start = ((shard_index - 1) * m_elig) // shard_total
        s_end = (shard_index * m_elig) // shard_total
        eligible_idx = eligible_idx[s_start:s_end]
        if not eligible_idx:
            print(
                f"ERROR: fail-closed (Q2): --shard {shard_label} selected 0 files out of {m_elig} eligible",
                file=sys.stderr,
            )
            sys.exit(1)
        shard_indices_set = set(eligible_idx)
        print(f"[shard] shard={shard_label} selected={len(eligible_idx)} eligible={m_elig} discovered={len(classified)}")
    if limit_count > 0 and limit_count < len(eligible_idx):
        if is_native_run_action:
            # Prioritize runnable `main() -> int` (and runnable `test_*() -> bool` under --run-tests)
            # first so bounded smoke runs execute real native binaries, then fill with remaining files.
            runnable_kinds = ("runnable_main", "runnable_test_fns") if action == "run_tests" else ("runnable_main",)
            runnable_idx = [i for i in eligible_idx if classified[i]["kind"] in runnable_kinds]
            other_idx = [i for i in eligible_idx if classified[i]["kind"] not in runnable_kinds]
            chosen = (runnable_idx + other_idx)[:limit_count]
        else:
            chosen = eligible_idx[:limit_count]
        selected_indices = set(chosen)
    else:
        selected_indices = set(eligible_idx)

    if not selected_indices:
        print(f"ERROR: fail-closed: 0 non-skipped files queued for {action}", file=sys.stderr)
        sys.exit(1)
    if is_smoke:
        print(f"[smoke-subset] mode={action} limit={len(selected_indices)} discovered={len(classified)}")


def run_with_timeout(cmd, env=None):
    if timeout_bin:
        return subprocess.run(
            [timeout_bin, "--kill-after=5", str(timeout_secs)] + cmd,
            capture_output=True,
            text=True,
            env=env,
        )
    try:
        return subprocess.run(
            cmd,
            capture_output=True,
            text=True,
            env=env,
            timeout=timeout_secs,
        )
    except subprocess.TimeoutExpired as exc:
        out = exc.stdout if isinstance(exc.stdout, str) else ((exc.stdout or b"").decode("utf-8", "replace"))
        err = exc.stderr if isinstance(exc.stderr, str) else ((exc.stderr or b"").decode("utf-8", "replace"))
        return subprocess.CompletedProcess(cmd, 124, out, err)


def compiler_prefix():
    return list(runner_parts) + [compiler]


def build_emit_cmd(emit_mode, src_path, obj_path):
    need_target = bool(target_id and not (target_id == "x86_64-linux" and host_target_id == "x86_64-linux"))
    if emit_mode == "build-emit-obj":
        cmd = compiler_prefix() + ["build", "--emit-obj"]
        if need_target:
            cmd.extend(["--target", target_id])
        cmd.extend([src_path, "-o", obj_path])
        return cmd
    cmd = compiler_prefix() + ["emit-obj"]
    if need_target:
        cmd.extend(["--target", target_id])
    cmd.extend([src_path, obj_path])
    return cmd


def detect_emit_obj_mode():
    probe_src = os.path.join(work_dir, "_emit_probe.zed")
    probe_obj = os.path.join(work_dir, "_emit_probe.o")
    try:
        with open(probe_src, "w", encoding="utf-8") as pf:
            pf.write("PortCaps = [];\nmain() -> int = 0;\n")
        for mode in ("emit-obj", "build-emit-obj"):
            if os.path.exists(probe_obj):
                os.unlink(probe_obj)
            proc = run_with_timeout(build_emit_cmd(mode, probe_src, probe_obj))
            if proc.returncode == 0 and os.path.isfile(probe_obj) and os.path.getsize(probe_obj) > 0:
                return mode
            if proc.returncode in (124, 137):
                return "emit-obj"
    finally:
        for p in (probe_src, probe_obj):
            try:
                if os.path.exists(p):
                    os.unlink(p)
            except OSError:
                pass
    return "emit-obj"


emit_obj_mode = "emit-obj"
native_runnable_kinds = ("runnable_main", "runnable_test_fns") if (action == "run_tests" and effective_exit_conv != "zero") else ("runnable_main",)
if is_native_run_action and any(classified[i]["kind"] in native_runnable_kinds for i in selected_indices):
    emit_obj_mode = detect_emit_obj_mode()


def verify_reject_diag(proc, out, c):
    pat = c["expected_pattern"]
    extra_pats = c.get("extra_patterns") or []
    if proc.returncode == 0:
        return ("UNEXPECTED_PASS", f"expected failure ({pat!r}), but check exited 0")
    if pat and not diag_pattern_matches(pat, out):
        return ("WRONG_ERROR", f"expected error containing {pat!r}, got: {out[:200]}")
    for ep in extra_pats:
        if ep and not diag_pattern_matches(ep, out):
            return ("WRONG_ERROR", f"expected repair/detail {ep!r} alongside {pat!r}, got: {out[:200]}")
    return ("EXPECTED_FAIL", pat)


def discover_defined_text_symbols(obj_path):
    if not nm_bin:
        return set()
    p_nm = run_with_timeout([nm_bin, "--defined-only", "-g", obj_path])
    if p_nm.returncode != 0:
        p_nm = run_with_timeout([nm_bin, "--defined-only", obj_path])
    if p_nm.returncode != 0:
        return set()
    syms = set()
    for line in p_nm.stdout.splitlines():
        parts = line.split()
        if len(parts) >= 3 and parts[-2] in ("T", "t"):
            name = parts[-1]
            if is_macos_target and name.startswith("_"):
                name = name[1:]
            syms.add(name)
        elif len(parts) == 2 and parts[0] in ("T", "t"):
            name = parts[1]
            if is_macos_target and name.startswith("_"):
                name = name[1:]
            syms.add(name)
    return syms


def write_contract_harness_c(harness_c_path, has_main, main_contract, expected_exit, test_fn_syms):
    lines = [
        "#include <stdint.h>",
        "#include <stdio.h>",
        "extern void s1_init_argv(int argc, char **argv);",
    ]
    if has_main:
        lines.append("extern int64_t zed_main(int64_t m);")
    for fn in test_fn_syms:
        lines.append(f"extern int64_t {fn}(void);")
    lines.append("int main(int argc, char **argv) {")
    lines.append("    s1_init_argv(argc, argv);")
    if has_main:
        lines.append("    int64_t rc = zed_main(0);")
        if main_contract == "exit_zero":
            lines.append("    if (rc != INT64_C(0)) {")
            lines.append('        fprintf(stderr, "ZED_CONTRACT_FAIL: zed_main returned %lld, expected 0\\n", (long long)rc);')
            lines.append("        return (rc >= 1 && rc <= 123) ? (int)rc : 123;")
            lines.append("    }")
        elif main_contract == "expect_exact":
            exp_val = int(expected_exit)
            lines.append(f"    if (rc != INT64_C({exp_val})) {{")
            lines.append(
                f'        fprintf(stderr, "ZED_CONTRACT_FAIL: zed_main returned %lld, expected {exp_val}\\n", (long long)rc);'
            )
            lines.append("        return 1;")
            lines.append("    }")
        else:
            lines.append("    (void)rc;")
    for fn in test_fn_syms:
        lines.append("    {")
        lines.append(f"        int64_t tv = {fn}();")
        lines.append("        if (tv != INT64_C(1)) {")
        lines.append(
            f'            fprintf(stderr, "ZED_TEST_FN_FAIL: {fn} returned %lld, expected 1\\n", (long long)tv);'
        )
        lines.append("            return 1;")
        lines.append("        }")
        lines.append("    }")
    lines.append("    return 0;")
    lines.append("}")
    with open(harness_c_path, "w", encoding="utf-8") as hf:
        hf.write("\n".join(lines) + "\n")


def write_contract_harness_zed(harness_zed_path, has_main, main_contract, expected_exit, test_fn_syms):
    lines = ["PortCaps = [];"]
    if has_main:
        lines.append('@foreign("c", "__zed_user_main")')
        lines.append("local raw_user_main: (m: int) -> int;")
    for idx_fn, fn in enumerate(test_fn_syms):
        lines.append(f'@foreign("c", "{fn}")')
        lines.append(f"local raw_test_fn_{idx_fn}: () -> int;")
    lines.append("main() -> int {")
    checks = []
    if has_main:
        lines.append("    rc = raw_user_main(0);")
        if main_contract == "exit_zero":
            checks.append("rc == 0")
        elif main_contract == "expect_exact":
            checks.append(f"rc == {int(expected_exit)}")
    for idx_fn in range(len(test_fn_syms)):
        lines.append(f"    t_{idx_fn} = raw_test_fn_{idx_fn}();")
        checks.append(f"t_{idx_fn} == 1")
    cond = " && ".join(checks) if checks else "true"
    lines.append(f"    if {cond} {{ 0 }} else {{ 1 }}")
    lines.append("}")
    with open(harness_zed_path, "w", encoding="utf-8") as hf:
        hf.write("\n".join(lines) + "\n")


def run_check_item(item):
    idx, c = item
    path = c["path"]
    kind = c["kind"]
    if kind == "missing_reject_marker":
        return (idx, "MISSING_REJECT_MARKER", c["reason"])
    if kind == "empty_reject_marker":
        return (idx, "EMPTY_REJECT_MARKER", c["reason"])
    if kind == "io_error":
        return (idx, "IO_ERROR", c["reason"])
    if kind == "reject_helper_module":
        # Helper unit inside multi-file reject fixture: checked transitively by sibling reject entrypoint.
        return (idx, "SKIPPED_HELPER", c["reason"])
    proc = run_with_timeout(compiler_prefix() + ["check", path])
    out = (proc.stdout + "\n" + proc.stderr).strip()
    if proc.returncode in (124, 137):
        return (idx, "TIMEOUT", f"check exceeded {timeout_secs}s timeout")
    if kind == "compile_fail":
        st, det = verify_reject_diag(proc, out, c)
        return (idx, st, det)
    if proc.returncode != 0:
        return (idx, "UNEXPECTED_FAIL", out[:240])
    return (idx, "PASS", "")


def run_native_item(item):
    idx, c = item
    path = c["path"]
    kind = c["kind"]
    if kind == "missing_reject_marker":
        return (idx, "MISSING_REJECT_MARKER", c["reason"])
    if kind == "empty_reject_marker":
        return (idx, "EMPTY_REJECT_MARKER", c["reason"])
    if kind == "io_error":
        return (idx, "IO_ERROR", c["reason"])
    if kind == "reject_helper_module":
        return (idx, "SKIPPED_HELPER", c["reason"])
    if kind == "compile_fail":
        proc = run_with_timeout(compiler_prefix() + ["check", path])
        out = (proc.stdout + "\n" + proc.stderr).strip()
        if proc.returncode in (124, 137):
            return (idx, "TIMEOUT", f"check exceeded {timeout_secs}s timeout")
        st, det = verify_reject_diag(proc, out, c)
        return (idx, st, det)

    can_run_test_fns = (
        kind == "runnable_test_fns"
        and action == "run_tests"
        and effective_exit_conv != "zero"
        and bool(c["pub_test_fns"])
    )
    if kind != "runnable_main" and not can_run_test_fns:
        proc = run_with_timeout(compiler_prefix() + ["check", path])
        out = (proc.stdout + "\n" + proc.stderr).strip()
        if proc.returncode in (124, 137):
            return (idx, "TIMEOUT", f"check exceeded {timeout_secs}s timeout")
        if proc.returncode != 0:
            return (idx, "CHECK_FAIL", out[:240])
        return (idx, "CHECKED_ONLY", "")

    main_contract = c["main_contract"]
    expected_exit = c["expected_exit"]
    if kind == "runnable_main":
        if effective_exit_conv == "zero":
            main_contract = "exit_zero"
            expected_exit = 0
        elif effective_exit_conv == "strict":
            if main_contract == "expect_exact":
                return (
                    idx,
                    "NONZERO_PASS_CONVENTION",
                    f"main() expects nonzero return {expected_exit} (violates --exit-convention strict 0=PASS rule)",
                )
            if main_contract == "ambiguous":
                return (
                    idx,
                    "CONTRACT_AMBIGUOUS",
                    "main() -> int has no provable 0=PASS contract under --exit-convention strict",
                )
        else:  # auto
            if main_contract == "ambiguous" and not c["pub_test_fns"]:
                return (
                    idx,
                    "CONTRACT_AMBIGUOUS",
                    "main() -> int has no statically verifiable PASS/FAIL exit contract and 0 public test_*() -> bool functions (return 0 on pass, add // expect-exit: <N>, or define test_*() -> bool)",
                )

    obj_path = os.path.join(work_dir, f"t_{idx}.o")
    harness_c = os.path.join(work_dir, f"h_{idx}.c")
    harness_zed = os.path.join(work_dir, f"h_{idx}.zed")
    harness_o = os.path.join(work_dir, f"h_{idx}.o")
    bin_path = os.path.join(work_dir, f"t_{idx}{'.exe' if is_windows_target else '.bin'}")
    try:
        emit_cmd = build_emit_cmd(emit_obj_mode, path, obj_path)
        p_emit = run_with_timeout(emit_cmd)
        if p_emit.returncode in (124, 137):
            return (idx, "TIMEOUT", f"emit-obj exceeded {timeout_secs}s timeout")
        if p_emit.returncode != 0:
            out = (p_emit.stdout + "\n" + p_emit.stderr).strip()
            return (idx, "EMIT_FAIL", out[:240])
        if not os.path.isfile(obj_path) or os.path.getsize(obj_path) <= 0:
            return (idx, "EMIT_FAIL", f"emit-obj exited 0 without producing non-empty object: {obj_path}")

        extra_test_fns = []
        use_custom_harness = False
        if can_run_test_fns:
            defined_syms = discover_defined_text_symbols(obj_path)
            extra_test_fns = [fn for fn in c["pub_test_fns"] if fn in defined_syms]
            if not extra_test_fns:
                return (
                    idx,
                    "ZERO_TESTS_EXECUTED",
                    f"emit-obj exported 0 of {len(c['pub_test_fns'])} declared test_*() -> bool symbols",
                )
            use_custom_harness = True
        else:
            candidate_fns = []
            if effective_exit_conv != "zero":
                if main_contract == "ambiguous":
                    candidate_fns = c["pub_test_fns"]
                elif c["uncalled_test_fns"]:
                    candidate_fns = c["uncalled_test_fns"]
            if candidate_fns:
                defined_syms = discover_defined_text_symbols(obj_path)
                extra_test_fns = [fn for fn in candidate_fns if fn in defined_syms]
            if main_contract == "ambiguous" and not extra_test_fns:
                return (
                    idx,
                    "CONTRACT_AMBIGUOUS",
                    "main() -> int has ambiguous exit contract and emit-obj exported 0 public test_*() -> bool symbols",
                )
            if main_contract != "exit_zero" or extra_test_fns:
                use_custom_harness = True

        if zero_c_shim:
            user_objs = [obj_path]
            if use_custom_harness:
                if kind == "runnable_main":
                    if not objcopy_bin:
                        return (idx, "LINK_FAIL", "objcopy is required for custom contract harness in --zero-c-shim mode")
                    p_oc = run_with_timeout([objcopy_bin, "--redefine-sym", "zed_main=__zed_user_main", obj_path])
                    if p_oc.returncode != 0:
                        return (idx, "LINK_FAIL", f"objcopy redefine failed: {(p_oc.stdout + p_oc.stderr).strip()[:200]}")
                write_contract_harness_zed(
                    harness_zed,
                    has_main=(kind == "runnable_main"),
                    main_contract=main_contract,
                    expected_exit=expected_exit,
                    test_fn_syms=extra_test_fns,
                )
                p_he = run_with_timeout(build_emit_cmd(emit_obj_mode, harness_zed, harness_o))
                if p_he.returncode in (124, 137):
                    return (idx, "TIMEOUT", f"pure-Zed harness emit-obj exceeded {timeout_secs}s timeout")
                if p_he.returncode != 0:
                    out = (p_he.stdout + "\n" + p_he.stderr).strip()
                    return (idx, "LINK_FAIL", f"pure-Zed harness emit-obj failed: {out[:200]}")
                user_objs = [harness_o, obj_path]
            link_cmd = [
                ld_bin,
                "-static",
                "-nostdlib",
                "--build-id=none",
                "-e",
                "_start",
                pure_start_obj,
                *user_objs,
                "--start-group",
                pure_rt_archive,
                "--end-group",
                "-o",
                bin_path,
            ]
            p_link = run_with_timeout(link_cmd)
            if p_link.returncode in (124, 137):
                return (idx, "TIMEOUT", f"zero-c-shim link exceeded {timeout_secs}s timeout")
            if p_link.returncode != 0:
                out = (p_link.stdout + "\n" + p_link.stderr).strip()
                return (idx, "LINK_FAIL", out[:240])
            os.chmod(bin_path, 0o755)
        else:
            entry_obj = main_shim_o
            if use_custom_harness:
                write_contract_harness_c(
                    harness_c,
                    has_main=(kind == "runnable_main"),
                    main_contract=main_contract,
                    expected_exit=expected_exit,
                    test_fn_syms=extra_test_fns,
                )
                p_hc = run_with_timeout([cc_bin, "-O1", "-g0", "-Wall", "-Wextra", "-Werror", "-fno-strict-aliasing", "-c", harness_c, "-o", harness_o])
                if p_hc.returncode in (124, 137):
                    return (idx, "TIMEOUT", f"harness cc exceeded {timeout_secs}s timeout")
                if p_hc.returncode != 0:
                    out = (p_hc.stdout + "\n" + p_hc.stderr).strip()
                    return (idx, "LINK_FAIL", f"harness compile failed: {out[:200]}")
                entry_obj = harness_o

            link_cmd = [cc_bin, "-O2", "-fno-strict-aliasing"]
            if not is_macos_target and not is_windows_target:
                link_cmd.append("-no-pie")
            link_cmd.extend([entry_obj, rt_shim_o])
            if tty_bridge_o:
                link_cmd.append(tty_bridge_o)
            link_cmd.extend([obj_path, "-o", bin_path])
            if not is_macos_target and not is_windows_target:
                link_cmd.extend(["-lpthread", "-ldl", "-lm"])
            p_link = run_with_timeout(link_cmd)
            if p_link.returncode in (124, 137):
                return (idx, "TIMEOUT", f"link exceeded {timeout_secs}s timeout")
            if p_link.returncode != 0:
                out = (p_link.stdout + "\n" + p_link.stderr).strip()
                return (idx, "LINK_FAIL", out[:240])

        exec_cmd = list(runner_parts) + [bin_path]
        p_run = run_with_timeout(exec_cmd)
        if p_run.returncode in (124, 137):
            return (idx, "TIMEOUT", f"run exceeded {timeout_secs}s timeout")
        if p_run.returncode != 0:
            out = (p_run.stdout + "\n" + p_run.stderr).strip()
            return (idx, "RUN_FAIL", f"exit={p_run.returncode} {out[:200]}".strip())

        if strict_run:
            s_env = dict(os.environ, ZED_S1_VERIFY_LIVE_ZERO="1", ZED_RT_STRICT="1")
            p_str = run_with_timeout(exec_cmd, env=s_env)
            if p_str.returncode in (124, 137):
                return (idx, "TIMEOUT", f"strict run exceeded {timeout_secs}s timeout")
            if p_str.returncode != 0:
                out = (p_str.stdout + "\n" + p_str.stderr).strip()
                return (idx, "STRICT_RUN_FAIL", f"exit={p_str.returncode} {out[:200]}".strip())

        return (idx, "PASS", "")
    finally:
        for p in (obj_path, harness_c, harness_zed, harness_o, bin_path):
            try:
                if os.path.exists(p):
                    os.unlink(p)
            except OSError:
                pass


outcomes = {}
failures = []
if action in ("check_only", "run_tests", "run_rtg"):
    work_items = [(i, classified[i]) for i in sorted(selected_indices)]
    worker_fn = run_check_item if action == "check_only" else run_native_item
    with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as ex:
        for idx, status, detail in ex.map(worker_fn, work_items):
            outcomes[idx] = (status, detail)
            if status == "CHECKED_ONLY":
                print(f"checked only: {classified[idx]['path']}")
            elif status not in ("PASS", "EXPECTED_FAIL", "SKIPPED_HELPER"):
                failures.append((classified[idx]["path"], status, detail))

# Aggregate per-package accounting and explicit skipped/deferred fixture records.
pkg_stats = collections.OrderedDict()
skipped_records = []
category_buckets = collections.OrderedDict()

for i, c in enumerate(classified):
    key = (c["package"], c["suite"])
    if key not in pkg_stats:
        pkg_stats[key] = {
            "package": c["package"],
            "suite": c["suite"],
            "discovered": 0,
            "runnable_main": 0,
            "runnable_test_fns": 0,
            "compile_fail": 0,
            "checked_only": 0,
            "skipped": 0,
            "deferred": 0,
            "executed": 0,
            "passed": 0,
            "expected_fail": 0,
            "failed": 0,
            "test_decls": 0,
        }
    st = pkg_stats[key]
    st["discovered"] += 1
    st["test_decls"] += c["test_decls"]

    kind = c["kind"]
    if kind == "runnable_main":
        st["runnable_main"] += 1
    elif kind == "runnable_test_fns":
        st["runnable_test_fns"] += 1
    elif kind == "compile_fail":
        st["compile_fail"] += 1
    elif kind in ("explicit_skip", "reject_helper_module"):
        st["skipped"] += 1
        if kind == "explicit_skip":
            skipped_records.append({
                "path": c["rel"],
                "category": "explicit_skip",
                "owner": c["owner"],
                "reason": c["reason"],
            })
        else:
            bkey = (kind, c["owner"], c["reason"])
            category_buckets.setdefault(bkey, []).append(c["rel"])
    else:
        st["checked_only"] += 1
        bkey = (kind, c["owner"], c["reason"])
        category_buckets.setdefault(bkey, []).append(c["rel"])

    if action == "manifest":
        if is_sharded and kind not in ("explicit_skip", "reject_helper_module") and i not in shard_indices_set:
            st["deferred"] += 1
            bkey = (
                "shard_deferred",
                "sharded-runner",
                f"assigned to another shard (active --shard {shard_label})",
            )
            category_buckets.setdefault(bkey, []).append(c["rel"])
    elif action in ("check_only", "run_tests", "run_rtg"):
        if kind in ("explicit_skip", "reject_helper_module"):
            pass
        elif i not in selected_indices:
            st["deferred"] += 1
            if is_sharded and i not in shard_indices_set:
                bkey = (
                    "shard_deferred",
                    "sharded-runner",
                    f"assigned to another shard (active --shard {shard_label})",
                )
            else:
                bkey = (
                    "smoke_limit_deferred",
                    "full-suite-runner",
                    f"omitted by --limit {limit_count} smoke subset; run without --limit for full execution",
                )
            category_buckets.setdefault(bkey, []).append(c["rel"])
        else:
            status, _detail = outcomes[i]
            if action == "check_only":
                if status == "PASS":
                    st["passed"] += 1
                elif status == "EXPECTED_FAIL":
                    st["expected_fail"] += 1
                elif status == "SKIPPED_HELPER":
                    pass
                else:
                    st["failed"] += 1
            else:
                if status == "PASS":
                    st["executed"] += 1
                    st["passed"] += 1
                elif status == "EXPECTED_FAIL":
                    st["executed"] += 1
                    st["expected_fail"] += 1
                elif status == "CHECKED_ONLY":
                    # Explicitly NOT counted as executed (only compiler-checked).
                    pass
                elif status == "SKIPPED_HELPER":
                    pass
                else:
                    st["executed"] += 1
                    st["failed"] += 1

totals = {
    "packages": len(pkg_stats),
    "discovered": sum(v["discovered"] for v in pkg_stats.values()),
    "runnable_main": sum(v["runnable_main"] for v in pkg_stats.values()),
    "runnable_test_fns": sum(v["runnable_test_fns"] for v in pkg_stats.values()),
    "compile_fail": sum(v["compile_fail"] for v in pkg_stats.values()),
    "checked_only": sum(v["checked_only"] for v in pkg_stats.values()),
    "skipped": sum(v["skipped"] for v in pkg_stats.values()),
    "deferred": sum(v["deferred"] for v in pkg_stats.values()),
    "executed": sum(v["executed"] for v in pkg_stats.values()),
    "passed": sum(v["passed"] for v in pkg_stats.values()),
    "expected_fail": sum(v["expected_fail"] for v in pkg_stats.values()),
    "failed": sum(v["failed"] for v in pkg_stats.values()),
    "test_decls": sum(v["test_decls"] for v in pkg_stats.values()),
}
contract_counts = collections.Counter(
    c["main_contract"] for c in classified if c["kind"] == "runnable_main"
)

mode_label = (
    "manifest-only"
    if action == "manifest"
    else ("smoke-subset" if is_smoke else ("sharded" if is_sharded else "full-run"))
)
shard_suffix = f" shard={shard_label}" if is_sharded else ""

if emit_manifest:
    print(f"=== TEST SUITE MANIFEST ({mode_label}{shard_suffix}; Q1 discovered-vs-executed per package) ===")
    print(
        f"  {'PACKAGE':<34s} {'SUITE':<10s} {'DISC':>5s} {'RUNN':>5s} {'TFNS':>5s} "
        f"{'XFAIL':>5s} {'CHKO':>5s} {'SKIP':>5s} {'DEFR':>5s} {'EXEC':>5s} {'DECLS':>6s}"
    )
    for st in pkg_stats.values():
        print(
            f"  {st['package']:<34s} {st['suite']:<10s} {st['discovered']:5d} "
            f"{st['runnable_main']:5d} {st['runnable_test_fns']:5d} {st['compile_fail']:5d} {st['checked_only']:5d} "
            f"{st['skipped']:5d} {st['deferred']:5d} {st['executed']:5d} {st['test_decls']:6d}"
        )
    print("=== SKIPPED_AND_NON_RUNNABLE_FIXTURES (explicit owner + reason) ===")
    for rec in skipped_records:
        print(
            f"  [explicit_skip] {rec['path']} | owner={rec['owner']} | reason={rec['reason']}"
        )
    for (cat, owner, reason), paths in category_buckets.items():
        sample = ", ".join(paths[:3]) + (f", ... (+{len(paths) - 3} more)" if len(paths) > 3 else "")
        print(
            f"  [{cat}] count={len(paths)} | owner={owner} | reason={reason} | files={sample}"
        )
    if not skipped_records and not category_buckets:
        print("  (none: 100% of discovered files are runnable main() -> int or test_*() -> bool tests)")
    print(
        f"MANIFEST_SUMMARY: mode={mode_label} packages={totals['packages']} "
        f"discovered={totals['discovered']} runnable_main={totals['runnable_main']} "
        f"compile_fail={totals['compile_fail']} checked_only={totals['checked_only']} "
        f"skipped={totals['skipped']} deferred={totals['deferred']} "
        f"executed={totals['executed']} test_decls={totals['test_decls']} "
        f"runnable_test_fns={totals['runnable_test_fns']}{shard_suffix}"
    )

if manifest_json_out:
    payload = {
        "schema": "zed.test_suite_manifest.v1",
        "mode": mode_label,
        "action": action,
        "exit_convention": effective_exit_conv,
        "shard": {"index": shard_index, "total": shard_total, "selected_files": [classified[i]["rel"] for i in sorted(shard_indices_set)]} if is_sharded else None,
        "totals": totals,
        "main_contracts": {
            "exit_zero": contract_counts.get("exit_zero", 0),
            "expect_exact": contract_counts.get("expect_exact", 0),
            "ambiguous": contract_counts.get("ambiguous", 0),
        },
        "packages": list(pkg_stats.values()),
        "explicit_skips": skipped_records,
        "non_runnable_categories": [
            {
                "category": cat,
                "owner": owner,
                "reason": reason,
                "count": len(paths),
                "sample_files": paths[:10],
            }
            for (cat, owner, reason), paths in category_buckets.items()
        ],
    }
    out_dir = os.path.dirname(manifest_json_out)
    if out_dir:
        os.makedirs(out_dir, exist_ok=True)
    with open(manifest_json_out, "w", encoding="utf-8") as jf:
        json.dump(payload, jf, indent=2)
        jf.write("\n")

if action == "manifest":
    if totals["discovered"] <= 0 or totals["packages"] <= 0:
        print("ERROR: fail-closed: manifest discovered 0 files or 0 packages", file=sys.stderr)
        sys.exit(1)
    if explicit_fail_on_zero and (totals["runnable_main"] + totals["runnable_test_fns"] + totals["compile_fail"]) <= 0:
        print("ERROR: fail-closed (Q2): --fail-on-zero-tests: manifest found 0 runnable or compile-fail tests", file=sys.stderr)
        sys.exit(1)
    sys.exit(0)

for path, status, detail in failures[:50]:
    print(f"FAIL [{status}] {path}: {detail}", file=sys.stderr)
if len(failures) > 50:
    print(f"... and {len(failures) - 50} more failures", file=sys.stderr)

status_counts = collections.Counter(st for st, _ in outcomes.values())
if action == "check_only":
    checked_total = status_counts["PASS"] + status_counts["EXPECTED_FAIL"]
    print(
        f"CHECK_ONLY_SUMMARY: mode={mode_label} total={len(selected_indices)} "
        f"discovered={totals['discovered']} executed=0 checked_only={checked_total} "
        f"pass={status_counts['PASS']} "
        f"expected_fail={status_counts['EXPECTED_FAIL']} "
        f"skipped={totals['skipped']} deferred={totals['deferred']} "
        f"unexpected_fail={status_counts['UNEXPECTED_FAIL']} "
        f"unexpected_pass={status_counts['UNEXPECTED_PASS']} "
        f"wrong_error={status_counts['WRONG_ERROR']} "
        f"missing_marker={status_counts['MISSING_REJECT_MARKER']} "
        f"empty_marker={status_counts['EMPTY_REJECT_MARKER']} "
        f"timed_out={status_counts['TIMEOUT']}{shard_suffix}"
    )
    if checked_total <= 0 and not failures:
        print("ERROR: fail-closed (Q2): --check-only verified 0 files", file=sys.stderr)
        sys.exit(1)
    if explicit_fail_on_zero and totals["test_decls"] <= 0 and totals["compile_fail"] <= 0:
        print("ERROR: fail-closed (Q2): --fail-on-zero-tests: --check-only verified 0 test declarations or reject fixtures", file=sys.stderr)
        sys.exit(1)
    if failures:
        sys.exit(1)
else:
    failed_non_timeout = sum(
        1 for st, _ in outcomes.values()
        if st not in ("PASS", "CHECKED_ONLY", "EXPECTED_FAIL", "SKIPPED_HELPER", "TIMEOUT")
    )
    summary_tag = "RUN_RTG_SUMMARY" if action == "run_rtg" else "RUN_TESTS_SUMMARY"
    flag_label = "--run-rtg" if action == "run_rtg" else "--run-tests"
    zcs_suffix = " zero_c_shim=1" if zero_c_shim else ""
    print(
        f"{summary_tag}: mode={mode_label} strict_mode={1 if strict_run else 0} "
        f"exit_convention={effective_exit_conv} "
        f"total={len(selected_indices)} "
        f"discovered={totals['discovered']} executed={totals['executed']} "
        f"passed={status_counts['PASS']} checked_only={status_counts['CHECKED_ONLY']} "
        f"expected_fail={status_counts['EXPECTED_FAIL']} skipped={totals['skipped']} "
        f"deferred={totals['deferred']} failed={failed_non_timeout} "
        f"timed_out={status_counts['TIMEOUT']}{shard_suffix}{zcs_suffix}"
    )
    # Fail-closed Q2 non-zero executed count enforcement:
    # checked_only files NEVER satisfy a native test execution run!
    if totals["executed"] <= 0:
        print(
            f"ERROR: fail-closed (Q2): {flag_label} executed 0 tests "
            f"(checked_only={status_counts['CHECKED_ONLY']}, skipped={totals['skipped']}; "
            f"pass --check-only for compile-only validation)",
            file=sys.stderr,
        )
        sys.exit(1)
    queued_runnable = sum(1 for i in selected_indices if classified[i]["kind"] in native_runnable_kinds)
    if queued_runnable > 0 and status_counts["PASS"] <= 0 and not failures:
        print(f"ERROR: fail-closed (Q2): runnable tests queued for {flag_label} but 0 passed", file=sys.stderr)
        sys.exit(1)
    if failures:
        sys.exit(1)
PY
}

build_runtime_shims() {
  local cc_bin="$1"
  local out_dir="$2"
  local rt_shim_c="$REPO_ROOT/zed/selfhost/stage1_driver/rt_shim.c"
  local tty_bridge_c="$REPO_ROOT/zed/selfhost/zedc_full/mcp_tty_bridge.c"

  if [ -n "$RT_SHIM_OBJ" ]; then
    [ -f "$RT_SHIM_OBJ" ] || die "runtime shim object not found: $RT_SHIM_OBJ"
  else
    [ -f "$rt_shim_c" ] || die "missing legacy runtime shim C source: $rt_shim_c (legacy C shims deleted; omit --legacy-c-shim/--cc to use default pure-Zed libzed_rt_pure.a + zed_start.o)"
    "$cc_bin" -O2 -g0 -Wall -Wextra -Werror -fno-strict-aliasing -c "$rt_shim_c" -o "$out_dir/rt_shim.o"
  fi

  if [ -n "$MAIN_SHIM_OBJ" ]; then
    [ -f "$MAIN_SHIM_OBJ" ] || die "main shim object not found: $MAIN_SHIM_OBJ"
  else
    local main_shim_c="$out_dir/main_shim.c"
    cat > "$main_shim_c" <<'EOF'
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
    "$cc_bin" -O2 -g0 -Wall -Wextra -Werror -fno-strict-aliasing -c "$main_shim_c" -o "$out_dir/main_shim.o"
  fi

  if [ -f "$tty_bridge_c" ]; then
    "$cc_bin" -O2 -g0 -Wall -Wextra -Werror -fno-strict-aliasing -c "$tty_bridge_c" -o "$out_dir/mcp_tty_bridge.o"
  fi
}

_BUILT_PURE_RT_ARCHIVE=""
_BUILT_PURE_START_OBJ=""

build_pure_rt_runtime() {
  local work_dir="$1"
  local ar_path="${PURE_RT_ARCHIVE:-${ZED_RT_PURE_ARCHIVE:-}}"
  local st_path="${PURE_START_OBJ:-${ZED_START_OBJ:-}}"

  if [ -n "$ar_path" ] && is_forbidden_zero_c_shim_token "$ar_path"; then
    die "--zero-c-shim forbids C-shim/libc archive path: $ar_path"
  fi
  if [ -n "$st_path" ] && is_forbidden_zero_c_shim_token "$st_path"; then
    die "--zero-c-shim forbids C-shim/CRT startup object path: $st_path"
  fi

  if [ -z "$ar_path" ] && [ -z "$st_path" ] && [ -n "$COMPILER" ]; then
    local comp_sib_rt=""
    comp_sib_rt="$(cd "$(dirname "$COMPILER")/.." 2>/dev/null && pwd)/lib/zed/rt"
    if [ -s "${comp_sib_rt}/libzed_rt_pure.a" ] && [ -s "${comp_sib_rt}/zed_start.o" ]; then
      ar_path="${comp_sib_rt}/libzed_rt_pure.a"
      st_path="${comp_sib_rt}/zed_start.o"
    fi
  fi

  if [ -n "$ar_path" ] || [ -n "$st_path" ]; then
    if [ -n "$ar_path" ] && [ -z "$st_path" ]; then
      st_path="$(dirname "$ar_path")/zed_start.o"
    elif [ -z "$ar_path" ] && [ -n "$st_path" ]; then
      ar_path="$(dirname "$st_path")/libzed_rt_pure.a"
    fi
    [ -s "$ar_path" ] || die "--zero-c-shim missing or empty pure-Zed runtime archive: $ar_path"
    [ -s "$st_path" ] || die "--zero-c-shim missing or empty pure-Zed startup object: $st_path"
    _BUILT_PURE_RT_ARCHIVE="$ar_path"
    _BUILT_PURE_START_OBJ="$st_path"
    return 0
  fi

  local release_sh="$REPO_ROOT/scripts/build_pure_zed_release.sh"
  [ -f "$release_sh" ] || die "missing release script for --zero-c-shim pure-RT build: $release_sh"
  local rt_stage="$work_dir/pure_rt_stage"
  mkdir -p "$rt_stage"
  bash "$release_sh" stage-pure-rt --stage-dir "$rt_stage" --compiler "$COMPILER"
  _BUILT_PURE_RT_ARCHIVE="$rt_stage/lib/zed/rt/libzed_rt_pure.a"
  _BUILT_PURE_START_OBJ="$rt_stage/lib/zed/rt/zed_start.o"
  [ -s "$_BUILT_PURE_RT_ARCHIVE" ] || die "failed to build libzed_rt_pure.a in $rt_stage"
  [ -s "$_BUILT_PURE_START_OBJ" ] || die "failed to build zed_start.o in $rt_stage"
}

run_manifest_only() {
  run_suite_driver "manifest" "" "" "" "" "1"
}

run_check_only() {
  require_explicit_compiler "--check-only"
  require_timeout_tool
  run_suite_driver "check_only" "" "" "" "" "$MODE_MANIFEST"
}

run_native_tests() {
  require_explicit_compiler "--run-tests"
  require_timeout_tool
  local tool_bin
  if [ "$MODE_ZERO_C_SHIM" -eq 1 ]; then
    tool_bin="$(resolve_zero_c_shim_ld)"
  else
    tool_bin="$(resolve_cc)"
  fi
  run_suite_driver "run_tests" "" "" "" "$tool_bin" "$MODE_MANIFEST"
}

run_rtg_tests() {
  require_explicit_compiler "--run-rtg"
  require_timeout_tool
  local tool_bin
  if [ "$MODE_ZERO_C_SHIM" -eq 1 ]; then
    tool_bin="$(resolve_zero_c_shim_ld)"
  else
    tool_bin="$(resolve_cc)"
  fi
  run_suite_driver "run_rtg" "" "" "" "$tool_bin" "$MODE_MANIFEST"
}

run_check_reachability() {
  cd "$REPO_ROOT"
  local sh_root="${REACHABILITY_ROOT:-zed/selfhost}"
  local s1_dir="${sh_root}/stage1_driver"
  [ -d "$s1_dir" ] || die "missing directory: $s1_dir"
  if [ -n "$REACHABILITY_ALLOWLIST" ] && [ ! -f "$REACHABILITY_ALLOWLIST" ]; then
    die "reachability allowlist file not found: $REACHABILITY_ALLOWLIST"
  fi
  python3 - "$sh_root" "$MODE_STRICT_REACHABILITY" "$REACHABILITY_ALLOWLIST" <<'PY'
import glob
import os
import re
import sys

sh_root, strict_str, allowlist_path = sys.argv[1:4]
strict = strict_str == "1"

allowlist = set()
if allowlist_path:
    with open(allowlist_path, encoding="utf-8") as af:
        for raw in af:
            line = raw.strip()
            if not line or line.startswith("#"):
                continue
            allowlist.add(os.path.normpath(line))

s1_dir = os.path.join(sh_root, "stage1_driver")
all_selfhost = sorted(glob.glob(os.path.join(sh_root, "**", "*.zed"), recursive=True))
s1_files = sorted(glob.glob(os.path.join(s1_dir, "*.zed")))
if not s1_files:
    print(f"ERROR: 0 files found in {s1_dir}/", file=sys.stderr)
    sys.exit(1)

mod_map = {}
for p in all_selfhost:
    rel = os.path.relpath(p, sh_root)
    mod = rel[:-4].replace(os.sep, ".")
    mod_map[mod] = os.path.normpath(p)

roots = [
    os.path.normpath(os.path.join(sh_root, "zedc_full", "boot_main.zed")),
    os.path.normpath(os.path.join(s1_dir, "main.zed")),
    os.path.normpath(os.path.join(s1_dir, "wasi_main.zed")),
]
missing_roots = [r for r in roots if not os.path.isfile(r)]
if missing_roots:
    print(f"ERROR: missing compiler entrypoint root(s): {missing_roots}", file=sys.stderr)
    sys.exit(1)

seen = set()
queue = list(roots)
def _scan_zed_imports(txt: str) -> list[tuple[int, str]]:
    """Lexical top-level Zed import scanner matching stage1_driver/import_scan.zed (S510)."""
    n, i, depth, last_sig, line = len(txt), 0, 0, "", 1
    out: list[tuple[int, str]] = []
    def skip_line_c(p: int) -> int:
        p += 2
        while p < n and txt[p] not in "\n\r":
            p += 1
        return p
    def skip_blk_c(p: int, allow_nl: bool) -> tuple[int, int]:
        p, nest, nl = p + 2, 1, 0
        while p < n and nest > 0:
            if not allow_nl and txt[p] in "\n\r":
                break
            if txt[p] == "\n":
                nl += 1
            if txt[p:p + 2] == "/*":
                nest += 1; p += 2
            elif txt[p:p + 2] == "*/":
                nest -= 1; p += 2
            else:
                p += 1
        return p, nl
    def skip_str(p: int) -> tuple[int, int]:
        t = txt[p:p + 3] == '"""'
        p += 3 if t else 1
        stk, top_t, top_d, sld, nl = [], t, 0, (0 if t else 1), 0
        while p < n:
            allow_nl = sld == 0
            c = txt[p]
            if top_d == 0:
                if top_t and txt[p:p + 3] == '"""':
                    p += 3
                    if not stk: break
                    top_t, top_d = stk.pop()
                elif not top_t and c == '"':
                    p += 1; sld -= 1
                    if not stk: break
                    top_t, top_d = stk.pop()
                elif not allow_nl and c in "\n\r":
                    break
                elif c == "\\":
                    p += 2 if (p + 1 < n and txt[p + 1] not in "\n\r") else 1
                elif txt[p:p + 2] == "${":
                    top_d = 1; p += 2
                else:
                    if c == "\n": nl += 1
                    p += 1
            else:
                if not allow_nl and c in "\n\r":
                    break
                elif c == "{": top_d += 1; p += 1
                elif c == "}": top_d -= 1; p += 1
                elif c == '"':
                    in_t = txt[p:p + 3] == '"""'
                    stk.append((top_t, top_d))
                    top_t, top_d, sld = in_t, 0, sld + (0 if in_t else 1)
                    p += 3 if in_t else 1
                elif txt[p:p + 2] == "//": p = skip_line_c(p)
                elif txt[p:p + 2] == "/*":
                    p, dnl = skip_blk_c(p, allow_nl); nl += dnl
                else:
                    if c == "\n": nl += 1
                    p += 1
        return p, nl
    def skip_ws_c(p: int) -> tuple[int, int]:
        nl = 0
        while p < n:
            if txt[p] in " \t\r\n":
                if txt[p] == "\n": nl += 1
                p += 1
            elif txt[p:p + 2] == "//": p = skip_line_c(p)
            elif txt[p:p + 2] == "/*":
                p, dnl = skip_blk_c(p, True); nl += dnl
            else:
                break
        return p, nl
    while i < n:
        c = txt[i]
        if txt[i:i + 2] == "//": i = skip_line_c(i)
        elif txt[i:i + 2] == "/*": i, dnl = skip_blk_c(i, True); line += dnl
        elif c in " \t\r\n":
            if c == "\n": line += 1
            i += 1
        elif c == '"': i, dnl = skip_str(i); line += dnl; last_sig = '"'
        elif c in "({[": depth += 1; last_sig = c; i += 1
        elif c in ")}]": depth = max(0, depth - 1); last_sig = c; i += 1
        elif (
            depth == 0
            and txt[i:i + 6] == "import"
            and (i == 0 or not (txt[i - 1].isalnum() or txt[i - 1] == "_"))
            and last_sig not in ("#", ".", "@")
            and i + 6 < n
            and (txt[i + 6] in " \t\r\n" or txt[i + 6:i + 8] in ("//", "/*"))
        ):
            imp_line = line
            p, dnl = skip_ws_c(i + 6); line += dnl
            segs = []
            while p < n and (txt[p].isalpha() or txt[p] == "_"):
                s0 = p
                while p < n and (txt[p].isalnum() or txt[p] == "_"): p += 1
                segs.append(txt[s0:p])
                p2, dnl = skip_ws_c(p); line += dnl
                if p2 < n and txt[p2] == ".":
                    p3, dnl = skip_ws_c(p2 + 1); line += dnl
                    if p3 < n and (txt[p3].isalpha() or txt[p3] == "_"):
                        p = p3
                        continue
                    p = p3
                    break
                p = p2
                break
            if segs:
                out.append((imp_line, ".".join(segs)))
            last_sig = txt[p - 1] if p > i else last_sig
            i = p
        else:
            last_sig = c; i += 1
    return out
while queue:
    p = queue.pop(0)
    if p in seen:
        continue
    seen.add(p)
    pkg_dir = os.path.dirname(os.path.relpath(p, sh_root)).replace(os.sep, ".")
    with open(p, encoding="utf-8", errors="replace") as fh:
        txt = fh.read()
    for _, mod in _scan_zed_imports(txt):
        parts = mod.split(".")
        target = None
        for k in range(len(parts), 0, -1):
            pref = ".".join(parts[:k])
            if pref in mod_map:
                target = mod_map[pref]
                break
            if pkg_dir and f"{pkg_dir}.{pref}" in mod_map:
                target = mod_map[f"{pkg_dir}.{pref}"]
                break
        if target and target not in seen:
            queue.append(target)

non_test = [os.path.normpath(p) for p in s1_files if not re.search(r'(?:_test|_tests)\.zed$', p)]
reachable = [p for p in non_test if p in seen]
unreachable = [p for p in non_test if p not in seen]
allowlisted = [p for p in unreachable if (not strict) and (p in allowlist or os.path.basename(p) in allowlist)]
unlisted = [p for p in unreachable if p not in allowlisted]

print(
    f"STAGE1_DRIVER_REACHABILITY: total_non_test={len(non_test)} "
    f"reachable={len(reachable)} unreachable={len(unreachable)} "
    f"allowlisted={len(allowlisted)} unlisted_unreachable={len(unlisted)}"
)
for u in unlisted:
    print(f"  UNLISTED_UNREACHABLE: {u}")

if unlisted or (strict and unreachable):
    sys.exit(1)
PY
}

run_check_exit_codes() {
  cd "$REPO_ROOT"
  local scan_dir="${EXIT_CODES_DIR:-zed/lib}"
  [ -d "$scan_dir" ] || die "exit-code audit directory not found: $scan_dir"
  python3 - "$scan_dir" <<'PY'
import glob
import os
import re
import sys

scan_dir = sys.argv[1]
files = sorted(set(
    glob.glob(os.path.join(scan_dir, "**", "tests", "*.zed"), recursive=True)
    + glob.glob(os.path.join(scan_dir, "**", "*_test.zed"), recursive=True)
    + glob.glob(os.path.join(scan_dir, "**", "*_tests.zed"), recursive=True)
    + glob.glob(os.path.join(scan_dir, "**", "tests.zed"), recursive=True)
    + glob.glob(os.path.join(scan_dir, "**", "*_parity.zed"), recursive=True)
))
if not files:
    print(f"ERROR: 0 test files found under {scan_dir}", file=sys.stderr)
    sys.exit(1)

nonzero_success = []
gt_125_fail = []

fn_hdr_re = re.compile(
    r'(?m)^(?:local\s+)?([a-zA-Z_][a-zA-Z0-9_]*)\s*\([^)]*\)\s*->\s*([a-zA-Z0-9_\[\] |#]+?)\s*(?=[={])'
)
next_decl_re = re.compile(
    r'\n(?=(?:local\s+)?[a-zA-Z_][a-zA-Z0-9_]*\s*\(|///|//!|struct\s+|type\s+|const\s+|@)'
)


def extract_int_functions(txt):
    fns = {}
    matches = list(fn_hdr_re.finditer(txt))
    for i, m in enumerate(matches):
        name = m.group(1)
        ret = m.group(2).strip()
        if not re.match(r'^int\b', ret):
            continue
        start = m.start()
        end = matches[i + 1].start() if i + 1 < len(matches) else len(txt)
        chunk = txt[start:end]
        m2 = next_decl_re.search(chunk[1:])
        body = chunk[:m2.start() + 1] if m2 else chunk
        # Keep only the part after `-> <ret>`
        body = body[m.end() - m.start():]
        norm = re.sub(r'//[^\n]*', '', body)
        norm = re.sub(r'\s+', ' ', norm).strip()
        fns[name] = norm
    return fns


def find_uncompared_calls(norm, callee_set, self_name):
    calls = []
    n = len(norm)
    for m in re.finditer(r'\b([a-zA-Z_][a-zA-Z0-9_]*)\s*\(', norm):
        name = m.group(1)
        if name == self_name or name not in callee_set:
            continue
        # Walk balanced parens
        depth = 0
        pos = m.end() - 1
        while pos < n:
            ch = norm[pos]
            if ch == '(':
                depth += 1
            elif ch == ')':
                depth -= 1
                if depth == 0:
                    pos += 1
                    break
            pos += 1
        before = norm[:m.start()].rstrip()
        after = norm[pos:].lstrip()
        # Ignore calls that are operands of relational/equality comparisons (produce bool, not exit code)
        if re.search(r'(?:==|!=|<=|>=|<|>)\s*$', before) or re.match(r'^(?:==|!=|<=|>=|<|>)', after):
            continue
        calls.append((name, m.start(), pos, before, after))
    return calls


def split_top_level_stmts(body):
    s = body.strip()
    if s.startswith("="):
        expr = s[1:].strip()
        if expr.endswith(";"):
            expr = expr[:-1].strip()
        return [expr] if expr else []
    if s.startswith("{"):
        # Extract balanced outer block `{ ... }`
        depth = 0
        end = -1
        for i, ch in enumerate(s):
            if ch == "{":
                depth += 1
            elif ch == "}":
                depth -= 1
                if depth == 0:
                    end = i
                    break
        inner = s[1:end].strip() if end != -1 else s[1:].strip()
    else:
        inner = s
    stmts = []
    cur = []
    b_depth = 0
    p_depth = 0
    sq_depth = 0
    in_str = False
    esc = False
    for ch in inner:
        if in_str:
            cur.append(ch)
            if esc:
                esc = False
            elif ch == "\\":
                esc = True
            elif ch == '"':
                in_str = False
            continue
        if ch == '"':
            in_str = True
            cur.append(ch)
        elif ch == "{":
            b_depth += 1
            cur.append(ch)
        elif ch == "}":
            b_depth = max(0, b_depth - 1)
            cur.append(ch)
        elif ch == "(":
            p_depth += 1
            cur.append(ch)
        elif ch == ")":
            p_depth = max(0, p_depth - 1)
            cur.append(ch)
        elif ch == "[":
            sq_depth += 1
            cur.append(ch)
        elif ch == "]":
            sq_depth = max(0, sq_depth - 1)
            cur.append(ch)
        elif ch == ";" and b_depth == 0 and p_depth == 0 and sq_depth == 0:
            part = "".join(cur).strip()
            if part:
                stmts.append(part)
            cur = []
        else:
            cur.append(ch)
    tail = "".join(cur).strip()
    if tail:
        stmts.append(tail)
    return stmts


def collect_return_slice(norm):
    stmts = split_top_level_stmts(norm)
    if not stmts:
        return "", {}
    ret_expr = stmts[-1]
    bindings = {}
    for st in stmts[:-1]:
        m = re.match(r'^([a-zA-Z_][a-zA-Z0-9_]*)\s*=\s*(.+)$', st)
        if m:
            bindings[m.group(1)] = m.group(2).strip()
    # Transitively collect only local bindings referenced by ret_expr (exclude unrelated setup vars).
    # Only follow bindings that look like integer/code/array accumulators (not boolean conditions).
    used = {}
    queue = re.findall(r'\b([a-zA-Z_][a-zA-Z0-9_]*)\b', ret_expr)
    seen = set()
    while queue:
        v = queue.pop(0)
        if v in seen or v not in bindings:
            continue
        seen.add(v)
        rhs = bindings[v]
        # Skip boolean predicate variables (e.g. `ok_all = ... && ...`) whose setup isn't an exit code.
        if re.search(r'\b(?:true|false)\b', rhs) and not re.search(r'(?:then|\{|else\s*\{?)\s*[1-9]\d*\s*\}', rhs):
            continue
        used[v] = rhs
        for dep in re.findall(r'\b([a-zA-Z_][a-zA-Z0-9_]*)\b', rhs):
            if dep not in seen:
                queue.append(dep)
    return ret_expr, used


def analyze_int_fn(fn_name, fns, memo, visiting):
    if fn_name in memo:
        return memo[fn_name]
    if fn_name in visiting or fn_name not in fns:
        return 0
    visiting.add(fn_name)
    norm = fns[fn_name]
    ret_expr, used_bindings = collect_return_slice(norm)
    # Relevant source slice: return expression + only the local bindings that feed into it.
    relevant_parts = [f"{k} = {v}" for k, v in used_bindings.items()] + [ret_expr]
    rel_norm = " ; ".join(relevant_parts)
    max_code = 0

    # 1. Check summed / bitmasked failure codes in return slice (both `else { W }` and `if !ok { W } else { 0 }`).
    is_sum = (
        ('bitOr(' in rel_norm)
        or bool(re.search(r'[a-zA-Z]\d+\s*\+\s*[a-zA-Z]\d+', rel_norm))
        or ('} + if ' in rel_norm)
        or bool(re.search(r'\+\s*if\s+', rel_norm))
        or ('else { r' in rel_norm)
        or bool(re.search(r'm\d+\s*\+\s*if ', rel_norm))
        or bool(re.search(r'\b[a-zA-Z_][a-zA-Z0-9_]*\s*\+\s*[a-zA-Z_][a-zA-Z0-9_]*\b', ret_expr))
    )
    if is_sum:
        else_weights = [
            int(x)
            for x in re.findall(r'else\s*\{?\s*(?:[a-zA-Z0-9_]+\s*\+\s*)?([1-9]\d*)\s*\}?', rel_norm)
        ]
        then_weights = [
            int(x)
            for x in re.findall(r'(?:\{|then)\s*([1-9]\d*)\s*\}?\s*else\s*\{?\s*0\s*\}?', rel_norm)
        ]
        weights = else_weights + then_weights
        if weights:
            max_code = max(max_code, sum(weights))

    # 2. Check direct branch or constant return literals in ret_expr (and directly returned single-var binding).
    lit_targets = [ret_expr]
    if ret_expr in used_bindings:
        lit_targets.append(used_bindings[ret_expr])
    for lt in lit_targets:
        branch_lits = [
            int(x)
            for grp in re.findall(
                r'(?:then|\{|else\s*\{?)\s*(\d+)\s*\}|else\s+(\d+)\b|^(\d+)$',
                lt,
            )
            for x in grp
            if x
        ]
        if branch_lits:
            max_code = max(max_code, max(branch_lits))

    # 3. Follow same-file `-> int` helper calls referenced by the return slice (B12).
    calls = find_uncompared_calls(rel_norm, fns, fn_name)
    summed_helper_total = 0
    summed_helper_count = 0
    for callee, _s, _e, before, after in calls:
        c_max = analyze_int_fn(callee, fns, memo, visiting)
        max_code = max(max_code, c_max)
        in_plus = before.endswith('+') or after.startswith('+') or before.endswith('bitOr(')
        if not in_plus:
            vm = re.search(r'\b([a-zA-Z_][a-zA-Z0-9_]*)\s*=\s*$', before)
            if vm:
                vname = vm.group(1)
                if re.search(rf'(?:\b{re.escape(vname)}\s*\+|\+\s*{re.escape(vname)}\b|bitOr\([^)]*\b{re.escape(vname)}\b)', rel_norm):
                    in_plus = True
        if in_plus and c_max > 0:
            summed_helper_total += c_max
            summed_helper_count += 1
    if summed_helper_count >= 2:
        max_code = max(max_code, summed_helper_total)

    visiting.remove(fn_name)
    memo[fn_name] = max_code
    return max_code


for f in files:
    txt = open(f, encoding="utf-8", errors="replace").read()
    fns = extract_int_functions(txt)
    if "main" not in fns:
        continue
    norm = fns["main"]
    if re.search(r'(?:then|\{)\s*[1-9]\d*\s*(?:\}\s*)?else\s*\{?\s*0\b', norm) and '!' not in norm:
        nonzero_success.append(f)

    max_code = analyze_int_fn("main", fns, {}, set())
    if max_code > 125:
        gt_125_fail.append((f, max_code))

print(
    f"LIB_EXIT_CODE_AUDIT: scanned={len(files)} "
    f"nonzero_on_success={len(nonzero_success)} fail_code_gt_125={len(gt_125_fail)}"
)
for f in nonzero_success:
    print(f"  NONZERO_ON_SUCCESS: {f}")
for f, mx in gt_125_fail:
    print(f"  FAIL_CODE_GT_125 (max={mx}): {f}")
if nonzero_success or gt_125_fail:
    sys.exit(1)
PY
}

run_self_test() {
  command -v timeout >/dev/null 2>&1 || die "GNU timeout utility is required"
  local cc_bin
  cc_bin="$(resolve_cc)"
  TMP_DIR="$(mktemp -d "${TMPDIR:-/tmp}/check_all_test_suites_self.XXXXXX")"
  local empty_dir="$TMP_DIR/empty_suite"
  local missing_dir="$TMP_DIR/missing_suite"
  mkdir -p "$empty_dir"

  # 1. Exact whole-line match (B6: grep -Fx must reject substring matches like 142/420).
  assert_exact_line_match "exact_42" "42" "42"
  assert_exact_line_match "exact_42_crlf" "42" $'42\r'
  if assert_exact_line_match "reject_142" "42" "142" 2>/dev/null; then
    die "self-test failed: assert_exact_line_match accepted substring '142' for '42'"
  fi
  if assert_exact_line_match "reject_420" "42" "420" 2>/dev/null; then
    die "self-test failed: assert_exact_line_match accepted substring '420' for '42'"
  fi
  if assert_exact_line_match "reject_multiline" "42" $'42\n42' 2>/dev/null; then
    die "self-test failed: assert_exact_line_match accepted multiline '42\\n42' for '42'"
  fi

  # 2. Fail-closed on empty and missing directories (B6).
  if ( require_nonempty_zed_dir "$empty_dir" "empty" >/dev/null 2>&1 ); then
    die "self-test failed: empty directory did not fail closed"
  fi
  if ( require_nonempty_zed_dir "$missing_dir" "missing" >/dev/null 2>&1 ); then
    die "self-test failed: missing directory did not fail closed"
  fi

  # 3. Missing --compiler and ZEDC must fail closed (B12: never default to /tmp/stage2_latest).
  if env -u ZEDC bash "$SCRIPT_DIR/check_all_test_suites.sh" --check-only --file "$REPO_ROOT/zed/lib/codec/tests/msgpack_tests.zed" >/dev/null 2>&1; then
    die "self-test failed: --check-only without --compiler/ZEDC did not fail closed"
  fi
  if env -u ZEDC bash "$SCRIPT_DIR/check_all_test_suites.sh" --run-tests --file "$REPO_ROOT/zed/lib/codec/tests/msgpack_tests.zed" >/dev/null 2>&1; then
    die "self-test failed: --run-tests without --compiler/ZEDC did not fail closed"
  fi
  if env -u ZEDC bash "$SCRIPT_DIR/check_all_test_suites.sh" --run-rtg --file "$REPO_ROOT/zed/lib/codec/tests/msgpack_tests.zed" >/dev/null 2>&1; then
    die "self-test failed: --run-rtg without --compiler/ZEDC did not fail closed"
  fi

  # 4. --timeout validation and real per-file timeout enforcement (B12).
  if bash "$SCRIPT_DIR/check_all_test_suites.sh" --timeout 0 --list-counts >/dev/null 2>&1; then
    die "self-test failed: --timeout 0 did not fail closed"
  fi
  local hang_compiler="$TMP_DIR/mock_hang_compiler.sh"
  cat > "$hang_compiler" <<'EOF'
#!/usr/bin/env bash
sleep 5
exit 0
EOF
  chmod +x "$hang_compiler"
  local dummy_zed="$TMP_DIR/dummy_test.zed"
  printf 'PortCaps = [];\nmain() -> int = 0;\n' > "$dummy_zed"
  local hang_out=""
  if hang_out="$(bash "$SCRIPT_DIR/check_all_test_suites.sh" --check-only --compiler "$hang_compiler" --timeout 1 --file "$dummy_zed" 2>&1)"; then
    die "self-test failed: hanging compiler did not time out under --timeout 1"
  fi
  printf '%s\n' "$hang_out" | grep -q 'TIMEOUT' || die "self-test failed: timeout output missing TIMEOUT marker: $hang_out"

  # 5. --check-exit-codes must fail closed on >125 and pass on 1..125 (B12/B13).
  local ec_bad="$TMP_DIR/ec_bad"
  local ec_good="$TMP_DIR/ec_good"
  mkdir -p "$ec_bad/tests" "$ec_good/tests"
  cat > "$ec_bad/tests/bad_mask_tests.zed" <<'EOF'
main() -> int {
    b0 = if t0() { 0 } else { 1 };
    b7 = if t7() { 0 } else { 128 };
    b0 + b7
}
EOF
  cat > "$ec_bad/tests/bad_lit_tests.zed" <<'EOF'
main() -> int {
    if !t0() { 256 } else { 0 }
}
EOF
  local ec_bad_helper="$TMP_DIR/ec_bad_helper"
  mkdir -p "$ec_bad_helper/tests"
  cat > "$ec_bad_helper/tests/bad_helper_sum_tests.zed" <<'EOF'
local run_all_checks() -> int {
    b0 = if !t0() { 1 } else { 0 };
    b1 = if !t1() { 2 } else { 0 };
    b2 = if !t2() { 4 } else { 0 };
    b3 = if !t3() { 8 } else { 0 };
    b4 = if !t4() { 16 } else { 0 };
    b5 = if !t5() { 32 } else { 0 };
    b6 = if !t6() { 64 } else { 0 };
    b0 + b1 + b2 + b3 + b4 + b5 + b6
}
main() -> int = run_all_checks();
EOF
  local ec_bad_split_helper="$TMP_DIR/ec_bad_split_helper"
  mkdir -p "$ec_bad_split_helper/tests"
  cat > "$ec_bad_split_helper/tests/bad_split_helper_tests.zed" <<'EOF'
local part_a() -> int {
    if !t0() { 64 } else { 0 }
}
local part_b() -> int {
    if !t1() { 64 } else { 0 }
}
main() -> int = part_a() + part_b();
EOF
  cat > "$ec_good/tests/good_idx_tests.zed" <<'EOF'
local run_good() -> int {
    sz = if true { 300 } else { 0 };
    ok = sz == 300 && t0();
    if !ok { 1 } else if !t1() { 2 } else { 0 }
}
main() -> int = run_good();
EOF
  if bash "$SCRIPT_DIR/check_all_test_suites.sh" --check-exit-codes --exit-codes-dir "$ec_bad" >/dev/null 2>&1; then
    die "self-test failed: --check-exit-codes did not fail closed on >125 exit codes"
  fi
  if bash "$SCRIPT_DIR/check_all_test_suites.sh" --check-exit-codes --exit-codes-dir "$ec_bad_helper" >/dev/null 2>&1; then
    die "self-test failed: --check-exit-codes did not catch >125 sum computed in helper function"
  fi
  if bash "$SCRIPT_DIR/check_all_test_suites.sh" --check-exit-codes --exit-codes-dir "$ec_bad_split_helper" >/dev/null 2>&1; then
    die "self-test failed: --check-exit-codes did not catch >125 sum across two helper functions"
  fi
  bash "$SCRIPT_DIR/check_all_test_suites.sh" --check-exit-codes --exit-codes-dir "$ec_good" >/dev/null

  # 6. --check-reachability must fail closed on unlisted unreachable files and accept allowlisted ones (B12).
  local r_root="$TMP_DIR/fake_selfhost"
  mkdir -p "$r_root/stage1_driver" "$r_root/zedc_full"
  printf 'import stage1_driver.used;\nmain() -> int = 0;\n' > "$r_root/stage1_driver/main.zed"
  printf 'import stage1_driver.used;\nmain() -> int = 0;\n' > "$r_root/stage1_driver/wasi_main.zed"
  printf 'import stage1_driver.main;\nmain() -> int = 0;\n' > "$r_root/zedc_full/boot_main.zed"
  printf 'helper() -> int = 1;\n' > "$r_root/stage1_driver/used.zed"
  printf 'orphan() -> int = 2;\n' > "$r_root/stage1_driver/orphan.zed"
  if bash "$SCRIPT_DIR/check_all_test_suites.sh" --check-reachability --reachability-root "$r_root" >/dev/null 2>&1; then
    die "self-test failed: --check-reachability did not fail closed on unlisted unreachable file"
  fi
  local allow_f="$TMP_DIR/allow.txt"
  printf '# accepted exception\n%s\n' "$r_root/stage1_driver/orphan.zed" > "$allow_f"
  bash "$SCRIPT_DIR/check_all_test_suites.sh" --check-reachability --reachability-root "$r_root" --reachability-allowlist "$allow_f" >/dev/null

  # 7. --run-tests & --run-rtg real link+run pass, fail detection, per-test timeout,
  #    checked-only, --limit smoke, prebuilt --rt-shim/--main-shim, current-tree rt_shim.c
  #    build, and --manifest + --skip-manifest fail-closed checks (B11/B12/Q1/Q2).
  local mock_cc="$TMP_DIR/mock_compiler.sh"
  cat > "$mock_cc" <<EOF
#!/usr/bin/env bash
set -euo pipefail
cmd="\$1"; shift
if [ "\$cmd" = "check" ]; then
  exit 0
elif [ "\$cmd" = "emit-obj" ]; then
  if [ "\${1:-}" = "--target" ]; then shift 2; fi
  src="\$1"; out="\$2"
  tmpc="\${out}.c"
  if grep -q 'HANG_TEST' "\$src"; then
    cat > "\$tmpc" <<'CEOF'
#include <stdint.h>
#include <unistd.h>
int64_t zed_main(int64_t m) { (void)m; sleep(5); return 0; }
CEOF
  elif grep -q 'STRICT_LEAK_FAIL' "\$src"; then
    cat > "\$tmpc" <<'CEOF'
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
int64_t zed_main(int64_t m) {
  (void)m;
  const char *v1 = getenv("ZED_S1_VERIFY_LIVE_ZERO");
  const char *v2 = getenv("ZED_RT_STRICT");
  if (v1 && v2 && strcmp(v1, "1") == 0 && strcmp(v2, "1") == 0) return 9;
  return 0;
}
CEOF
  else
    rc=0
    if grep -q 'RETURN_256' "\$src"; then rc=256; elif grep -q 'RETURN_FAIL' "\$src"; then rc=7; fi
    printf '#include <stdint.h>\nint64_t zed_main(int64_t m) { (void)m; return %d; }\n' "\$rc" > "\$tmpc"
  fi
  "$cc_bin" -O2 -c "\$tmpc" -o "\$out"
  rm -f "\$tmpc"
  exit 0
fi
exit 2
EOF
  chmod +x "$mock_cc"
  local rt_pass="$TMP_DIR/rt_pass.zed"
  local rt_pass2="$TMP_DIR/rt_pass2.zed"
  local rt_fail="$TMP_DIR/rt_fail.zed"
  local rt_hang="$TMP_DIR/rt_hang.zed"
  local rt_nomain="$TMP_DIR/rt_nomain.zed"
  printf 'PortCaps = [];\nmain() -> int = 0;\n' > "$rt_pass"
  printf 'PortCaps = [];\nmain() -> int = 0;\n' > "$rt_pass2"
  printf 'PortCaps = [];\n// RETURN_FAIL\nmain() -> int = 7;\n' > "$rt_fail"
  printf 'PortCaps = [];\n// HANG_TEST\nmain() -> int = 0;\n' > "$rt_hang"
  printf 'PortCaps = [];\nhelper() -> int = 42;\n' > "$rt_nomain"

  # Build minimal prebuilt shims to test --rt-shim and --main-shim paths cleanly.
  local mock_rt_c="$TMP_DIR/mock_rt.c"
  local mock_main_c="$TMP_DIR/mock_main.c"
  printf 'void s1_init_argv(int argc, char **argv) { (void)argc; (void)argv; }\n' > "$mock_rt_c"
  printf '#include <stdint.h>\nextern void s1_init_argv(int, char **);\nextern int64_t zed_main(int64_t);\nint main(int argc, char **argv) { s1_init_argv(argc, argv); return (int)zed_main(0); }\n' > "$mock_main_c"
  "$cc_bin" -O2 -c "$mock_rt_c" -o "$TMP_DIR/mock_rt.o"
  "$cc_bin" -O2 -c "$mock_main_c" -o "$TMP_DIR/mock_main.o"

  local rt_strict_leak="$TMP_DIR/rt_strict_leak.zed"
  printf 'PortCaps = [];\n// STRICT_LEAK_FAIL\nmain() -> int = 0;\n' > "$rt_strict_leak"
  local rt_wrap256="$TMP_DIR/rt_wrap256.zed"
  printf 'PortCaps = [];\n// RETURN_256\nmain() -> int = 256;\n' > "$rt_wrap256"

  local run_ok_out=""
  run_ok_out="$(bash "$SCRIPT_DIR/check_all_test_suites.sh" --run-tests --compiler "$mock_cc" --cc "$cc_bin" --rt-shim "$TMP_DIR/mock_rt.o" --main-shim "$TMP_DIR/mock_main.o" --timeout 30 --file "$rt_pass" --file "$rt_nomain")"
  printf '%s\n' "$run_ok_out" | grep -q "checked only: $rt_nomain" || die "self-test failed: --run-tests did not report checked only for no-main file: $run_ok_out"
  printf '%s\n' "$run_ok_out" | grep -q "executed=1 passed=1 checked_only=1" || die "self-test failed: unexpected --run-tests summary (checked_only must not inflate executed): $run_ok_out"
  if bash "$SCRIPT_DIR/check_all_test_suites.sh" --run-tests --compiler "$mock_cc" --cc "$cc_bin" --rt-shim "$TMP_DIR/mock_rt.o" --main-shim "$TMP_DIR/mock_main.o" --timeout 30 --file "$rt_fail" >/dev/null 2>&1; then
    die "self-test failed: --run-tests did not fail closed on nonzero test exit code"
  fi

  # 7a. --check-only MUST report executed=0 and NEVER claim "Full pure-Zed test suite passed" (B11/T11).
  local chk_only_out=""
  chk_only_out="$(bash "$SCRIPT_DIR/check_all_test_suites.sh" --check-only --compiler "$mock_cc" --timeout 30 --file "$rt_pass" --file "$rt_nomain")"
  printf '%s\n' "$chk_only_out" | grep -q "CHECK_ONLY_SUMMARY:.*executed=0 checked_only=2" || die "self-test failed: --check-only did not report honest executed=0 checked_only=2: $chk_only_out"
  if printf '%s\n' "$chk_only_out" | grep -qi "Full pure-Zed test suite passed"; then
    die "self-test failed: --check-only dishonestly reported Full pure-Zed test suite passed"
  fi

  # 7b. --run-rtg in explicit mock-shim mode generates main_shim.c on demand, runs in parallel,
  #     reports "checked only" for no-main files, fails on nonzero exit, and enforces --timeout!
  local rtg_ok_out=""
  rtg_ok_out="$(bash "$SCRIPT_DIR/check_all_test_suites.sh" --run-rtg --compiler "$mock_cc" --cc "$cc_bin" --rt-shim "$TMP_DIR/mock_rt.o" --jobs 2 --timeout 30 --file "$rt_pass" --file "$rt_pass2" --file "$rt_nomain")"
  printf '%s\n' "$rtg_ok_out" | grep -q "checked only: $rt_nomain" || die "self-test failed: --run-rtg did not report checked only for no-main file: $rtg_ok_out"
  printf '%s\n' "$rtg_ok_out" | grep -q "RUN_RTG_SUMMARY:.*executed=2 passed=2 checked_only=1" || die "self-test failed: unexpected --run-rtg summary: $rtg_ok_out"

  # 7b-zcs. Default Zero-C-Shim mode (NO --zero-c-shim flag, NO --cc, NO --rt-shim!) on Linux x86_64
  #         links statically via ld.lld/ld -static -nostdlib -e _start with ZERO rt_shim.c!
  if [ "$(uname -s):$(uname -m)" = "Linux:x86_64" ] && { command -v ld.lld >/dev/null 2>&1 || command -v ld >/dev/null 2>&1; }; then
    local zcs_rt_dir="$TMP_DIR/mock_pure_rt"
    mkdir -p "$zcs_rt_dir"
    cat > "$zcs_rt_dir/zed_start.c" <<'CEOF'
#include <stdint.h>
extern int64_t zed_main(int64_t m);
void _start(void) {
  int64_t rc = zed_main(0);
  long code = (rc == 0) ? 0 : ((rc >= 1 && rc <= 123) ? (long)rc : 123);
  __asm__ volatile("syscall" :: "a"(231L), "D"(code) : "rcx", "r11", "memory");
  __builtin_unreachable();
}
CEOF
    printf 'long zed_pure_rt_stub_v1(void) { return 0; }\n' > "$zcs_rt_dir/rt_stub.c"
    "$cc_bin" -O2 -ffreestanding -fno-stack-protector -fno-pic -fno-asynchronous-unwind-tables -c "$zcs_rt_dir/zed_start.c" -o "$zcs_rt_dir/zed_start.o"
    "$cc_bin" -O2 -ffreestanding -fno-stack-protector -fno-pic -fno-asynchronous-unwind-tables -c "$zcs_rt_dir/rt_stub.c" -o "$zcs_rt_dir/rt_stub.o"
    ar rcs "$zcs_rt_dir/libzed_rt_pure.a" "$zcs_rt_dir/rt_stub.o"
    local mock_pure_cc="$TMP_DIR/mock_pure_compiler.sh"
    cat > "$mock_pure_cc" <<EOF
#!/usr/bin/env bash
set -euo pipefail
cmd="\$1"; shift
if [ "\$cmd" = "check" ]; then
  exit 0
elif [ "\$cmd" = "emit-obj" ]; then
  if [ "\${1:-}" = "--target" ]; then shift 2; fi
  src="\$1"; out="\$2"
  tmpc="\${out}.c"
  rc=0
  if grep -q 'RETURN_256' "\$src"; then rc=256; elif grep -q 'RETURN_FAIL' "\$src"; then rc=7; fi
  printf '#include <stdint.h>\nint64_t zed_main(int64_t m) { (void)m; return %d; }\n' "\$rc" > "\$tmpc"
  "$cc_bin" -O2 -ffreestanding -fno-stack-protector -fno-pic -fno-asynchronous-unwind-tables -c "\$tmpc" -o "\$out"
  rm -f "\$tmpc"
  exit 0
fi
exit 2
EOF
    chmod +x "$mock_pure_cc"
    local zcs_def_out=""
    zcs_def_out="$(bash "$SCRIPT_DIR/check_all_test_suites.sh" --run-rtg --compiler "$mock_pure_cc" --pure-rt-archive "$zcs_rt_dir/libzed_rt_pure.a" --pure-start-obj "$zcs_rt_dir/zed_start.o" --jobs 2 --timeout 30 --file "$rt_pass" --file "$rt_pass2" --file "$rt_nomain")"
    printf '%s\n' "$zcs_def_out" | grep -q "RUN_RTG_SUMMARY:.*executed=2 passed=2 checked_only=1.*zero_c_shim=1" \
      || die "self-test failed: default --run-rtg did not default to pure-Zed zero_c_shim=1: $zcs_def_out"
    if bash "$SCRIPT_DIR/check_all_test_suites.sh" --run-rtg --compiler "$mock_pure_cc" --pure-rt-archive "$zcs_rt_dir/libzed_rt_pure.a" --pure-start-obj "$zcs_rt_dir/zed_start.o" --timeout 30 --file "$rt_wrap256" >/dev/null 2>&1; then
      die "self-test failed: default Zero-C-Shim --run-rtg allowed zed_main returning 256 to wrap to 0"
    fi
  fi

  # 7c. --strict enforces ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 and fails closed on strict failure (B11/T11).
  local strict_ok_out=""
  strict_ok_out="$(bash "$SCRIPT_DIR/check_all_test_suites.sh" --run-tests --strict --compiler "$mock_cc" --cc "$cc_bin" --rt-shim "$TMP_DIR/mock_rt.o" --main-shim "$TMP_DIR/mock_main.o" --timeout 30 --file "$rt_pass")"
  printf '%s\n' "$strict_ok_out" | grep -q "strict_mode=1.*executed=1 passed=1" || die "self-test failed: --strict summary missing strict_mode=1: $strict_ok_out"
  local strict_fail_out=""
  if strict_fail_out="$(bash "$SCRIPT_DIR/check_all_test_suites.sh" --run-tests --strict --compiler "$mock_cc" --cc "$cc_bin" --rt-shim "$TMP_DIR/mock_rt.o" --main-shim "$TMP_DIR/mock_main.o" --timeout 30 --file "$rt_strict_leak" 2>&1)"; then
    die "self-test failed: --run-tests --strict did not fail closed on strict-mode failure"
  fi
  printf '%s\n' "$strict_fail_out" | grep -q "STRICT_RUN_FAIL" || die "self-test failed: --strict failure missing STRICT_RUN_FAIL: $strict_fail_out"
  if bash "$SCRIPT_DIR/check_all_test_suites.sh" --run-rtg --compiler "$mock_cc" --cc "$cc_bin" --rt-shim "$TMP_DIR/mock_rt.o" --main-shim "$TMP_DIR/mock_main.o" --timeout 30 --file "$rt_fail" >/dev/null 2>&1; then
    die "self-test failed: --run-rtg did not fail closed on nonzero test exit code"
  fi
  local rtg_hang_out=""
  if rtg_hang_out="$(bash "$SCRIPT_DIR/check_all_test_suites.sh" --run-rtg --compiler "$mock_cc" --cc "$cc_bin" --rt-shim "$TMP_DIR/mock_rt.o" --main-shim "$TMP_DIR/mock_main.o" --timeout 1 --file "$rt_hang" 2>&1)"; then
    die "self-test failed: --run-rtg did not time out hanging test binary under --timeout 1"
  fi
  printf '%s\n' "$rtg_hang_out" | grep -q 'TIMEOUT' || die "self-test failed: --run-rtg timeout output missing TIMEOUT marker: $rtg_hang_out"

  # 7d. POSIX mod-256 wraparound guard: zed_main returning 256 MUST fail closed via main_shim.c (never wrap to 0).
  local wrap256_out=""
  if wrap256_out="$(bash "$SCRIPT_DIR/check_all_test_suites.sh" --run-rtg --compiler "$mock_cc" --cc "$cc_bin" --rt-shim "$TMP_DIR/mock_rt.o" --timeout 30 --file "$rt_wrap256" 2>&1)"; then
    die "self-test failed: zed_main returning 256 wrapped modulo-256 to 0 instead of failing closed"
  fi
  printf '%s\n' "$wrap256_out" | grep -q 'RUN_FAIL' || die "self-test failed: 256 exit-code failure missing RUN_FAIL: $wrap256_out"

  # 7e. v0.9.0-style `build --emit-obj <src> -o <obj>` fallback auto-detection (B11).
  local mock_v090_cc="$TMP_DIR/mock_v090_compiler.sh"
  cat > "$mock_v090_cc" <<EOF
#!/usr/bin/env bash
set -euo pipefail
cmd="\$1"; shift
if [ "\$cmd" = "check" ]; then
  exit 0
elif [ "\$cmd" = "build" ] && [ "\${1:-}" = "--emit-obj" ]; then
  shift
  if [ "\${1:-}" = "--target" ]; then shift 2; fi
  src="\$1"; shift
  [ "\${1:-}" = "-o" ] || exit 2
  out="\$2"
  tmpc="\${out}.c"
  rc=0
  if grep -q 'RETURN_FAIL' "\$src"; then rc=7; fi
  printf '#include <stdint.h>\nint64_t zed_main(int64_t m) { (void)m; return %d; }\n' "\$rc" > "\$tmpc"
  "$cc_bin" -O2 -c "\$tmpc" -o "\$out"
  rm -f "\$tmpc"
  exit 0
fi
exit 2
EOF
  chmod +x "$mock_v090_cc"
  local v090_ok_out=""
  v090_ok_out="$(bash "$SCRIPT_DIR/check_all_test_suites.sh" --run-tests --compiler "$mock_v090_cc" --cc "$cc_bin" --rt-shim "$TMP_DIR/mock_rt.o" --main-shim "$TMP_DIR/mock_main.o" --timeout 30 --file "$rt_pass")"
  printf '%s\n' "$v090_ok_out" | grep -q "RUN_TESTS_SUMMARY:.*executed=1 passed=1" || die "self-test failed: v0.9.0 build --emit-obj fallback failed: $v090_ok_out"
  if bash "$SCRIPT_DIR/check_all_test_suites.sh" --run-tests --compiler "$mock_v090_cc" --cc "$cc_bin" --rt-shim "$TMP_DIR/mock_rt.o" --main-shim "$TMP_DIR/mock_main.o" --timeout 30 --file "$rt_fail" >/dev/null 2>&1; then
    die "self-test failed: v0.9.0 build --emit-obj fallback did not fail closed on nonzero exit"
  fi

  # 8. --limit validation and bounded smoke-subset accounting (Q1/Q2).
  if bash "$SCRIPT_DIR/check_all_test_suites.sh" --limit 0 --manifest >/dev/null 2>&1; then
    die "self-test failed: --limit 0 did not fail closed"
  fi
  local smoke_out=""
  smoke_out="$(bash "$SCRIPT_DIR/check_all_test_suites.sh" --run-tests --manifest --compiler "$mock_cc" --cc "$cc_bin" --rt-shim "$TMP_DIR/mock_rt.o" --main-shim "$TMP_DIR/mock_main.o" --limit 1 --file "$rt_pass" --file "$rt_pass2")"
  printf '%s\n' "$smoke_out" | grep -q "mode=smoke-subset" || die "self-test failed: --limit 1 did not label smoke-subset: $smoke_out"
  printf '%s\n' "$smoke_out" | grep -q "passed=1 checked_only=0 expected_fail=0 skipped=0 deferred=1" || die "self-test failed: unexpected --limit 1 summary: $smoke_out"

  # 9. --skip-manifest fail-closed validation (must require owner & reason and existing path).
  local bad_skip1="$TMP_DIR/bad_skip_no_reason.txt"
  local bad_skip2="$TMP_DIR/bad_skip_missing_file.txt"
  local good_skip="$TMP_DIR/good_skip.txt"
  printf '%s|owner-only\n' "$rt_fail" > "$bad_skip1"
  printf '/nonexistent/zed_fixture_missing.zed|qa|missing file\n' > "$bad_skip2"
  printf '%s|qa-owner|intentional self-test fixture skip\n' "$rt_fail" > "$good_skip"
  if bash "$SCRIPT_DIR/check_all_test_suites.sh" --manifest --skip-manifest "$bad_skip1" --file "$rt_pass" --file "$rt_fail" >/dev/null 2>&1; then
    die "self-test failed: --skip-manifest without reason did not fail closed"
  fi
  if bash "$SCRIPT_DIR/check_all_test_suites.sh" --manifest --skip-manifest "$bad_skip2" --file "$rt_pass" >/dev/null 2>&1; then
    die "self-test failed: --skip-manifest with nonexistent file did not fail closed"
  fi
  local skip_run_out=""
  skip_run_out="$(bash "$SCRIPT_DIR/check_all_test_suites.sh" --run-tests --manifest --compiler "$mock_cc" --cc "$cc_bin" --rt-shim "$TMP_DIR/mock_rt.o" --main-shim "$TMP_DIR/mock_main.o" --skip-manifest "$good_skip" --file "$rt_pass" --file "$rt_fail")"
  printf '%s\n' "$skip_run_out" | grep -q "owner=qa-owner" || die "self-test failed: skipped fixture missing owner in output: $skip_run_out"
  printf '%s\n' "$skip_run_out" | grep -q "skipped=1" || die "self-test failed: skipped fixture count != 1: $skip_run_out"

  # 10. Nonexistent --rt-shim / --main-shim and no-mode flag invocations must fail closed.
  if bash "$SCRIPT_DIR/check_all_test_suites.sh" --run-tests --compiler "$mock_cc" --rt-shim "$TMP_DIR/does_not_exist.o" --file "$rt_pass" >/dev/null 2>&1; then
    die "self-test failed: nonexistent --rt-shim did not fail closed"
  fi
  if bash "$SCRIPT_DIR/check_all_test_suites.sh" --suite lib --limit 1 >/dev/null 2>&1; then
    die "self-test failed: flags without an action mode did not fail closed"
  fi

  # 11. Live repo --manifest + --manifest-json check (Q1) + RTG suite discovery check (B11)
  #     + --shard K/N fail-closed & partition completeness checks + ZEDC env support.
  for bad_shard in "0/4" "5/4" "1/0" "abc" "-1/2"; do
    if bash "$SCRIPT_DIR/check_all_test_suites.sh" --manifest --shard "$bad_shard" --file "$rt_pass" >/dev/null 2>&1; then
      die "self-test failed: invalid --shard ${bad_shard} did not fail closed"
    fi
  done
  if ZEDC="$mock_cc" bash "$SCRIPT_DIR/check_all_test_suites.sh" --check-only --shard 2/3 --file "$rt_pass" >/dev/null 2>&1; then
    die "self-test failed: empty --shard 2/3 over 1 file did not fail closed"
  fi
  local sh_a="$TMP_DIR/sh_a.zed" sh_b="$TMP_DIR/sh_b.zed" sh_c="$TMP_DIR/sh_c.zed" sh_d="$TMP_DIR/sh_d.zed" sh_e="$TMP_DIR/sh_e.zed"
  for sf in "$sh_a" "$sh_b" "$sh_c" "$sh_d" "$sh_e"; do
    printf 'PortCaps = [];\nmain() -> int = 0;\n' > "$sf"
  done
  local sh1_json="$TMP_DIR/sh1.json" sh2_json="$TMP_DIR/sh2.json" sh3_json="$TMP_DIR/sh3.json"
  local sh1_out=""
  sh1_out="$(ZEDC="$mock_cc" bash "$SCRIPT_DIR/check_all_test_suites.sh" --check-only --shard 1/3 --manifest-json "$sh1_json" --file "$sh_e" --file "$sh_a" --file "$sh_c" --file "$sh_b" --file "$sh_d")"
  printf '%s\n' "$sh1_out" | grep -q "CHECK_ONLY_SUMMARY: mode=sharded.*shard=1/3" || die "self-test failed: --shard 1/3 with ZEDC env missing expected summary: $sh1_out"
  ZEDC="$mock_cc" bash "$SCRIPT_DIR/check_all_test_suites.sh" --check-only --shard 2/3 --manifest-json "$sh2_json" --file "$sh_e" --file "$sh_a" --file "$sh_c" --file "$sh_b" --file "$sh_d" >/dev/null
  ZEDC="$mock_cc" bash "$SCRIPT_DIR/check_all_test_suites.sh" --check-only --shard 3/3 --manifest-json "$sh3_json" --file "$sh_e" --file "$sh_a" --file "$sh_c" --file "$sh_b" --file "$sh_d" >/dev/null
  python3 - "$sh1_json" "$sh2_json" "$sh3_json" <<'PYSH'
import json, sys
s1 = json.load(open(sys.argv[1]))["shard"]["selected_files"]
s2 = json.load(open(sys.argv[2]))["shard"]["selected_files"]
s3 = json.load(open(sys.argv[3]))["shard"]["selected_files"]
all_sel = s1 + s2 + s3
assert len(all_sel) == 5, f"expected 5 total sharded files, got {len(all_sel)}"
assert len(set(all_sel)) == 5, f"shards overlapped: {s1}, {s2}, {s3}"
assert all_sel == sorted(all_sel), f"shards not canonically ordered: {all_sel}"
PYSH

  local lc_out=""
  lc_out="$(bash "$SCRIPT_DIR/check_all_test_suites.sh" --list-counts)"
  printf '%s\n' "$lc_out" | grep -q "DISCOVERY_COVERAGE_CHECK:.*coverage=100%" || die "self-test failed: --list-counts missing 100% coverage check"

  local m_json="$TMP_DIR/manifest.json"
  local m_out=""
  m_out="$(bash "$SCRIPT_DIR/check_all_test_suites.sh" --manifest --suite lib --manifest-json "$m_json")"
  printf '%s\n' "$m_out" | grep -q "MANIFEST_SUMMARY: mode=manifest-only" || die "self-test failed: --manifest missing summary: $m_out"
  [ -s "$m_json" ] || die "self-test failed: --manifest-json did not write non-empty JSON"
  python3 -c "import json,sys; d=json.load(open(sys.argv[1])); assert d['schema']=='zed.test_suite_manifest.v1' and d['totals']['discovered']>200 and d['totals']['runnable_main']>200" "$m_json"

  local rtg_json="$TMP_DIR/rtg_manifest.json"
  bash "$SCRIPT_DIR/check_all_test_suites.sh" --manifest --suite selfhost-rtg,backend-rtg,lib-tests --manifest-json "$rtg_json" >/dev/null
  python3 -c "import json,sys; d=json.load(open(sys.argv[1])); assert d['totals']['discovered']>500 and d['totals']['runnable_main']>500 and (d['totals']['checked_only'] + d['totals']['runnable_test_fns'])>=1" "$rtg_json"

  echo "FAIL_CLOSED_SELF_TEST_OK (grep -Fx + empty/missing dir + explicit --compiler/ZEDC + --shard K/N + 100% discovery + --timeout + fail-closed exit-codes/reachability + --run-tests + --run-rtg + --manifest/--skip-manifest/--limit/--rt-shim verified)"
}

if [ $# -eq 0 ]; then
  MODE_LIST_COUNTS=1
fi

while [ $# -gt 0 ]; do
  case "$1" in
    --list-counts) MODE_LIST_COUNTS=1; shift ;;
    --manifest) MODE_MANIFEST=1; shift ;;
    --manifest-json)
      [ $# -ge 2 ] || die "--manifest-json requires an argument"
      MANIFEST_JSON_OUT="$2"
      MODE_MANIFEST=1
      shift 2
      ;;
    --check-only) MODE_CHECK_ONLY=1; shift ;;
    --run-tests) MODE_RUN_TESTS=1; shift ;;
    --run-rtg) MODE_RUN_RTG=1; shift ;;
    --strict) MODE_STRICT_RUN=1; shift ;;
    --fail-on-zero-tests) EXPLICIT_FAIL_ON_ZERO_TESTS=1; shift ;;
    --exit-convention)
      [ $# -ge 2 ] || die "--exit-convention requires an argument (auto, zero, or strict)"
      case "$2" in
        auto|zero|strict) EXIT_CONVENTION="$2" ;;
        *) die "--exit-convention must be auto, zero, or strict, got: $2" ;;
      esac
      shift 2
      ;;
    --exit-convention=*)
      EXIT_CONVENTION="${1#--exit-convention=}"
      case "$EXIT_CONVENTION" in
        auto|zero|strict) ;;
        *) die "--exit-convention must be auto, zero, or strict, got: $EXIT_CONVENTION" ;;
      esac
      shift
      ;;
    --suite)
      [ $# -ge 2 ] || die "--suite requires an argument"
      SUITE_FILTER="$2"
      shift 2
      ;;
    --suite=*)
      SUITE_FILTER="${1#--suite=}"
      [ -n "$SUITE_FILTER" ] || die "--suite requires an argument"
      shift
      ;;
    --shard)
      [ $# -ge 2 ] || die "--shard requires an argument (K/N)"
      validate_shard_spec "$2"
      shift 2
      ;;
    --shard=*)
      validate_shard_spec "${1#--shard=}"
      shift
      ;;
    --limit)
      [ $# -ge 2 ] || die "--limit requires an argument"
      validate_positive_int "--limit" "$2"
      LIMIT_COUNT="$2"
      shift 2
      ;;
    --limit=*)
      LIMIT_COUNT="${1#--limit=}"
      validate_positive_int "--limit" "$LIMIT_COUNT"
      shift
      ;;
    --file)
      [ $# -ge 2 ] || die "--file requires an argument"
      EXPLICIT_FILES+=("$2")
      shift 2
      ;;
    --file=*)
      EXPLICIT_FILES+=("${1#--file=}")
      shift
      ;;
    --compiler)
      [ $# -ge 2 ] || die "--compiler requires an argument"
      COMPILER="$2"
      shift 2
      ;;
    --compiler=*)
      COMPILER="${1#--compiler=}"
      shift
      ;;
    --target)
      [ $# -ge 2 ] || die "--target requires an argument"
      TARGET_ID="$2"
      shift 2
      ;;
    --target=*)
      TARGET_ID="${1#--target=}"
      shift
      ;;
    --runner)
      [ $# -ge 2 ] || die "--runner requires an argument"
      RUNNER_CMD="$2"
      shift 2
      ;;
    --runner=*)
      RUNNER_CMD="${1#--runner=}"
      shift
      ;;
    --ext)
      [ $# -ge 2 ] || die "--ext requires an argument"
      BIN_EXT="$2"
      shift 2
      ;;
    --ext=*)
      BIN_EXT="${1#--ext=}"
      shift
      ;;
    --rt-shim)
      [ $# -ge 2 ] || die "--rt-shim requires an argument"
      RT_SHIM_OBJ="$(resolve_caller_path "$2")"
      shift 2
      ;;
    --rt-shim=*)
      RT_SHIM_OBJ="$(resolve_caller_path "${1#--rt-shim=}")"
      shift
      ;;
    --main-shim)
      [ $# -ge 2 ] || die "--main-shim requires an argument"
      MAIN_SHIM_OBJ="$(resolve_caller_path "$2")"
      shift 2
      ;;
    --main-shim=*)
      MAIN_SHIM_OBJ="$(resolve_caller_path "${1#--main-shim=}")"
      shift
      ;;
    --timeout)
      [ $# -ge 2 ] || die "--timeout requires an argument"
      validate_positive_int "--timeout" "$2"
      TIMEOUT_SECS="$2"
      shift 2
      ;;
    --timeout=*)
      TIMEOUT_SECS="${1#--timeout=}"
      validate_positive_int "--timeout" "$TIMEOUT_SECS"
      shift
      ;;
    --zero-c-shim) MODE_ZERO_C_SHIM=1; EXPLICIT_ZERO_C_SHIM=1; shift ;;
    --legacy-c-shim) MODE_LEGACY_C_SHIM=1; shift ;;
    --ld)
      [ $# -ge 2 ] || die "--ld requires an argument"
      LD_BIN="$2"
      shift 2
      ;;
    --ld=*)
      LD_BIN="${1#--ld=}"
      shift
      ;;
    --pure-rt-archive)
      [ $# -ge 2 ] || die "--pure-rt-archive requires an argument"
      PURE_RT_ARCHIVE="$(resolve_caller_path "$2")"
      shift 2
      ;;
    --pure-rt-archive=*)
      PURE_RT_ARCHIVE="$(resolve_caller_path "${1#--pure-rt-archive=}")"
      shift
      ;;
    --pure-start-obj)
      [ $# -ge 2 ] || die "--pure-start-obj requires an argument"
      PURE_START_OBJ="$(resolve_caller_path "$2")"
      shift 2
      ;;
    --pure-start-obj=*)
      PURE_START_OBJ="$(resolve_caller_path "${1#--pure-start-obj=}")"
      shift
      ;;
    --cc)
      [ $# -ge 2 ] || die "--cc requires an argument"
      CC_BIN="$2"
      CC_EXPLICIT=1
      shift 2
      ;;
    --cc=*)
      CC_BIN="${1#--cc=}"
      CC_EXPLICIT=1
      shift
      ;;
    --expected-fail-manifest)
      [ $# -ge 2 ] || die "--expected-fail-manifest requires an argument"
      EXPECTED_FAIL_MANIFEST="$(resolve_caller_path "$2")"
      shift 2
      ;;
    --skip-manifest)
      [ $# -ge 2 ] || die "--skip-manifest requires an argument"
      SKIP_MANIFEST="$(resolve_caller_path "$2")"
      shift 2
      ;;
    --jobs)
      [ $# -ge 2 ] || die "--jobs requires an argument"
      validate_positive_int "--jobs" "$2"
      JOBS="$2"
      shift 2
      ;;
    --jobs=*)
      JOBS="${1#--jobs=}"
      validate_positive_int "--jobs" "$JOBS"
      shift
      ;;
    --check-reachability) MODE_CHECK_REACHABILITY=1; shift ;;
    --reachability-allowlist)
      [ $# -ge 2 ] || die "--reachability-allowlist requires an argument"
      REACHABILITY_ALLOWLIST="$2"
      shift 2
      ;;
    --reachability-root)
      [ $# -ge 2 ] || die "--reachability-root requires an argument"
      REACHABILITY_ROOT="$2"
      shift 2
      ;;
    --strict-reachability)
      MODE_CHECK_REACHABILITY=1
      MODE_STRICT_REACHABILITY=1
      shift
      ;;
    --report-unrun-mains) MODE_REPORT_UNRUN_MAINS=1; shift ;;
    --unrun-mains-allowlist)
      [ $# -ge 2 ] || die "--unrun-mains-allowlist requires an argument"
      UNRUN_MAINS_ALLOWLIST="$(resolve_caller_path "$2")"
      shift 2
      ;;
    --check-t224-probes) MODE_CHECK_T224_PROBES=1; shift ;;
    --check-exit-codes) MODE_CHECK_EXIT_CODES=1; shift ;;
    --exit-codes-dir)
      [ $# -ge 2 ] || die "--exit-codes-dir requires an argument"
      EXIT_CODES_DIR="$2"
      shift 2
      ;;
    --self-test|--verify-fail-closed) MODE_SELF_TEST=1; shift ;;
    -h|--help) usage; exit 0 ;;
    *) die "unknown argument: $1 (use --help)" ;;
  esac
done

if [ "$MODE_SELF_TEST" -eq 0 ] \
  && [ "$MODE_LIST_COUNTS" -eq 0 ] \
  && [ "$MODE_MANIFEST" -eq 0 ] \
  && [ "$MODE_CHECK_ONLY" -eq 0 ] \
  && [ "$MODE_RUN_TESTS" -eq 0 ] \
  && [ "$MODE_RUN_RTG" -eq 0 ] \
  && [ "$MODE_CHECK_REACHABILITY" -eq 0 ] \
  && [ "$MODE_CHECK_EXIT_CODES" -eq 0 ] \
  && [ "$MODE_REPORT_UNRUN_MAINS" -eq 0 ] \
  && [ "$MODE_CHECK_T224_PROBES" -eq 0 ]; then
  die "no action mode selected (pass --list-counts, --manifest, --check-only, --run-tests, --run-rtg, --check-reachability, --check-exit-codes, or --self-test)"
fi

if [ "$EXPLICIT_ZERO_C_SHIM" -eq 1 ]; then
  # P84(4): Refuse option pairs where --zero-c-shim has no effect or targets unsupported architectures.
  if [ "$MODE_CHECK_ONLY" -eq 1 ]; then
    die "--zero-c-shim cannot be combined with --check-only (--check-only does not link or run tests)"
  fi
  if [ "$MODE_RUN_TESTS" -eq 0 ] && [ "$MODE_RUN_RTG" -eq 0 ] && [ "$MODE_CHECK_T224_PROBES" -eq 0 ]; then
    die "--zero-c-shim requires --run-tests or --run-rtg (has no effect with --list-counts / --manifest / audit-only modes)"
  fi
  [ "$MODE_LEGACY_C_SHIM" -eq 0 ] || die "--zero-c-shim forbids --legacy-c-shim"
  [ -z "$RT_SHIM_OBJ" ] || die "--zero-c-shim forbids --rt-shim: $RT_SHIM_OBJ"
  [ -z "$MAIN_SHIM_OBJ" ] || die "--zero-c-shim forbids --main-shim: $MAIN_SHIM_OBJ"
  [ "$CC_EXPLICIT" -eq 0 ] || die "--zero-c-shim forbids --cc: $CC_BIN (use --ld ld.lld or --ld ld)"
  eff_zero_target="$TARGET_ID"
  if [ -z "$eff_zero_target" ]; then
    case "$(uname -s):$(uname -m)" in
      Linux:x86_64|Linux:amd64) eff_zero_target="x86_64-linux" ;;
      *) eff_zero_target="$(uname -m)-$(uname -s | tr '[:upper:]' '[:lower:]')" ;;
    esac
  fi
  case "$eff_zero_target" in
    x86_64-linux|aarch64-linux|riscv64-linux|x86_64-macos|aarch64-macos|x86_64-windows|aarch64-windows) ;;
    *) die "--zero-c-shim pure-Zed runtime units support native ELF/Mach-O/PE targets only, refusing target: ${eff_zero_target}" ;;
  esac
elif [ "$MODE_RUN_TESTS" -eq 1 ] || [ "$MODE_RUN_RTG" -eq 1 ] || [ "$MODE_CHECK_T224_PROBES" -eq 1 ]; then
  # Default cleanly to pure-Zed Zero-C-Shim (libzed_rt_pure.a + zed_start.o) on x86_64-linux
  # unless the caller explicitly opted into legacy/mock C shims (--legacy-c-shim/--rt-shim/--main-shim/--cc).
  if [ "$MODE_LEGACY_C_SHIM" -eq 0 ] && [ -z "$RT_SHIM_OBJ" ] && [ -z "$MAIN_SHIM_OBJ" ] && [ "$CC_EXPLICIT" -eq 0 ]; then
    eff_default_target="$TARGET_ID"
    if [ -z "$eff_default_target" ]; then
      case "$(uname -s):$(uname -m)" in
        Linux:x86_64|Linux:amd64) eff_default_target="x86_64-linux" ;;
        *) eff_default_target="$(uname -m)-$(uname -s | tr '[:upper:]' '[:lower:]')" ;;
      esac
    fi
    if [ "$eff_default_target" = "x86_64-linux" ]; then
      MODE_ZERO_C_SHIM=1
    fi
  fi
fi

[ "$MODE_SELF_TEST" -eq 1 ] && run_self_test
[ "$MODE_LIST_COUNTS" -eq 1 ] && run_list_counts
if [ "$MODE_MANIFEST" -eq 1 ] && [ "$MODE_CHECK_ONLY" -eq 0 ] && [ "$MODE_RUN_TESTS" -eq 0 ] && [ "$MODE_RUN_RTG" -eq 0 ]; then
  run_manifest_only
fi
[ "$MODE_CHECK_ONLY" -eq 1 ] && run_check_only
[ "$MODE_RUN_TESTS" -eq 1 ] && run_native_tests
[ "$MODE_RUN_RTG" -eq 1 ] && run_rtg_tests
[ "$MODE_CHECK_REACHABILITY" -eq 1 ] && run_check_reachability
[ "$MODE_CHECK_EXIT_CODES" -eq 1 ] && run_check_exit_codes
[ "$MODE_REPORT_UNRUN_MAINS" -eq 1 ] && report_unrun_zed_tests_mains 1
[ "$MODE_CHECK_T224_PROBES" -eq 1 ] && run_t224_compiler_probes
exit 0
