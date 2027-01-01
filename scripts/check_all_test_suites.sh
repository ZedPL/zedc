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

# Compilers can leave a build/ tree beside any source file.
find_suite_files() {
  local root="$1"
  shift
  find "$root" -type d -name build -prune -o -type f "$@" -print
}

# B6: Fail-closed non-empty directory check for any expected suite directory.
require_nonempty_zed_dir() {
  local dir="$1"
  local label="${2:-$1}"
  [ -d "$dir" ] || die "expected test directory is missing (${label}): ${dir}"
  local n
  local -a depth=(-maxdepth 1)
  if [ "${3:-direct}" = "recursive" ]; then depth=(); fi
  n="$(find "$dir" "${depth[@]}" -type d -name build -prune -o -type f -name '*.zed' -print | wc -l | tr -d '[:space:]')"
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
  bad="$(find_suite_files "$root" -name '*_rtg_test.zed' | LC_ALL=C sort -u)"
  if [ -n "$bad" ]; then
    die "singular '*_rtg_test.zed' file(s) found (must end in '_rtg_tests.zed' so CI executes them):"$'\n'"${bad}"
  fi
}

assert_no_orphan_rtg_test_files() {
  local all_rtg covered orphans
  all_rtg="$({
    if [ -d "zed" ]; then find_suite_files zed -name '*_rtg_tests.zed'; fi
    if [ -d "benchmarks" ]; then find_suite_files benchmarks -name '*_rtg_tests.zed'; fi
  } | LC_ALL=C sort -u)"
  [ -n "$all_rtg" ] || return 0
  covered="$({
    if [ -d "zed/selfhost" ]; then find_suite_files zed/selfhost -name '*_rtg_tests.zed'; fi
    if [ -d "zed/backend" ]; then find_suite_files zed/backend -name '*_rtg_tests.zed'; fi
    if [ -d "zed/lib" ]; then
      find_suite_files zed/lib -path '*/tests/*_tests.zed'
      find_suite_files zed/lib -name '*_rtg_tests.zed'
    fi
    if [ -d "zed" ]; then
      find_suite_files zed -name '*_rtg_tests.zed' \
        ! -path 'zed/selfhost/*' ! -path 'zed/backend/*' ! -path 'zed/lib/*'
    fi
    if [ -d "benchmarks" ]; then find_suite_files benchmarks -name '*_rtg_tests.zed'; fi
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
  node - "$fail_on_unlisted" "$UNRUN_MAINS_ALLOWLIST" <<'NODE'
const fs = require("node:fs");
const path = require("node:path");

const failOnUnlisted = process.argv[2] === "1";
const allowlistPath = process.argv[3] || "";

const allowed = new Set();
if (allowlistPath) {
  for (const raw of fs.readFileSync(allowlistPath, "utf8").split(/\r?\n/)) {
    const line = raw.trim();
    if (line && !line.startsWith("#")) allowed.add(line.split(path.sep).join("/"));
  }
}

function walkZed(dir, out = []) {
  if (!fs.existsSync(dir)) return out;
  for (const ent of fs.readdirSync(dir, { withFileTypes: true })) {
    if (ent.isDirectory() && ent.name === "build") continue;
    const full = path.join(dir, ent.name);
    if (ent.isDirectory()) walkZed(full, out);
    else if (ent.isFile() && ent.name.endsWith(".zed")) out.push(full.split(path.sep).join("/"));
  }
  return out;
}

const allTests = walkZed("zed/tests").sort();
const allRepo = walkZed("zed").sort();
const testSet = new Set(allTests);

const importRe = /^[ \t]*import\s+([A-Za-z0-9_.]+)/gm;
const importedStems = new Set();
for (const p of allRepo) {
  const txt = fs.readFileSync(p, "utf8");
  for (const m of txt.matchAll(importRe)) {
    for (const part of m[1].split(".")) importedStems.add(part);
  }
}

const mainRe = /^[ \t]*(?:fn\s+)?main\s*\([^)]*\)\s*->\s*(?:int|i64|i32|u64|u32|f64)\b/m;
const unrun = [];
const duplicates = [];
for (const norm of allTests) {
  const base = path.posix.basename(norm);
  if (base.endsWith("_rtg_tests.zed")) continue;
  const stem = base.slice(0, -4);
  if (importedStems.has(stem)) continue;
  if (mainRe.test(fs.readFileSync(norm, "utf8"))) {
    unrun.push(norm);
    const twin = path.posix.join(path.posix.dirname(norm), `${stem}_rtg_tests.zed`);
    if (testSet.has(twin)) duplicates.push([norm, twin]);
  }
}

console.log(`=== Unrun zed/tests/ files with numeric main() lacking *_rtg_tests.zed (${unrun.length}) ===`);
for (const item of unrun) console.log(`  UNRUN_MAIN  ${item}`);
for (const [dup, twin] of duplicates) {
  console.error(`  UNRUN_DUPLICATE_OF_RTG  ${dup} (duplicates ${twin})`);
}

if (failOnUnlisted) {
  const unexpected = unrun.filter((item) => !allowed.has(item));
  if (duplicates.length > 0 || unexpected.length > 0) {
    for (const item of unexpected) console.error(`  UNRUN_MAIN_UNEXPECTED  ${item}`);
    console.error(
      `ERROR: --report-unrun-mains found ${unexpected.length} unlisted unrun main(s) ` +
        `and ${duplicates.length} duplicate(s) of *_rtg_tests.zed (T397)`,
    );
    process.exit(1);
  }
}
NODE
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
        --wrap=__rt_sys_mmap --wrap=__rt_sys_munmap \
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
        find_suite_files zed/tests -name '*.zed' | LC_ALL=C sort
        ;;
      selfhost)
        [ -d "zed/selfhost" ] || die "expected suite root missing: zed/selfhost"
        {
          find_suite_files zed/selfhost -path '*/tests/*.zed'
          find_suite_files zed/selfhost -not -path '*/tests/*' \
            \( -name '*_test.zed' -o -name '*_tests.zed' -o -name 'tests.zed' \)
        } | LC_ALL=C sort -u
        ;;
      backend)
        [ -d "zed/backend" ] || die "expected suite root missing: zed/backend"
        {
          find_suite_files zed/backend -path '*/tests/*.zed'
          find_suite_files zed/backend -not -path '*/tests/*' \
            \( -name '*_test.zed' -o -name '*_tests.zed' -o -name 'tests.zed' \)
        } | LC_ALL=C sort -u
        ;;
      lib)
        [ -d "zed/lib" ] || die "expected suite root missing: zed/lib"
        {
          find_suite_files zed/lib -path '*/tests/*.zed'
          find_suite_files zed/lib -not -path '*/tests/*' \
            \( -name '*_test.zed' -o -name '*_tests.zed' -o -name 'tests.zed' \)
        } | LC_ALL=C sort -u
        ;;
      corpus)
        [ -d "$corpus_root" ] || die "expected corpus root missing: $corpus_root"
        find_suite_files "$corpus_root" -name '*.zed' | LC_ALL=C sort
        ;;
      apps|bootstrap|examples|prelude|tooling|verify)
        [ -d "zed/${suite}" ] || die "expected suite root missing: zed/${suite}"
        find_suite_files "zed/${suite}" \
          \( -path '*/tests/*.zed' -o -name '*_test*.zed' -o -name 'tests.zed' \) \
          | LC_ALL=C sort -u
        ;;
      extended)
        [ -d "zed" ] || die "expected root missing: zed"
        node - "$corpus_root" <<'NODEEXT'
const fs = require("node:fs");
const path = require("node:path");

const corpusRoot = process.argv[2].replace(/\/+$/, "");
const coreSeen = new Set();
const extFiles = [];
const testNameRe = /(?:_test[^/]*\.zed$|^tests\.zed$)/;

function walk(dir) {
  for (const ent of fs.readdirSync(dir, { withFileTypes: true })) {
    if (ent.isDirectory() && ent.name === "build") continue;
    const full = path.join(dir, ent.name);
    if (ent.isDirectory()) {
      walk(full);
    } else if (ent.isFile() && ent.name.endsWith(".zed")) {
      const f = ent.name;
      const p = full.split(path.sep).join("/");
      const parts = p.split("/");
      if (parts.length < 2) continue;
      const top = parts[1];
      let inCore = false;
      if (top === "tests" || p.startsWith(`${corpusRoot}/`)) {
        inCore = true;
      } else if (top === "selfhost" || top === "backend" || top === "lib") {
        if (
          p.includes("/tests/") ||
          f.endsWith("_test.zed") ||
          f.endsWith("_tests.zed") ||
          f === "tests.zed"
        ) {
          inCore = true;
        }
      }
      if (inCore) {
        coreSeen.add(p);
        continue;
      }
      if (p.includes("/tests/") || testNameRe.test(f)) extFiles.push(p);
    }
  }
}
walk("zed");
for (const p of [...new Set(extFiles)].filter((x) => !coreSeen.has(x)).sort()) console.log(p);
NODEEXT
        ;;
      selfhost-rtg)
        [ -d "zed/selfhost" ] || die "expected suite root missing: zed/selfhost"
        find_suite_files zed/selfhost -name '*_rtg_tests.zed' | LC_ALL=C sort -u
        ;;
      backend-rtg)
        [ -d "zed/backend" ] || die "expected suite root missing: zed/backend"
        find_suite_files zed/backend -name '*_rtg_tests.zed' | LC_ALL=C sort -u
        ;;
      lib-tests)
        [ -d "zed/lib" ] || die "expected suite root missing: zed/lib"
        find_suite_files zed/lib -path '*/tests/*_tests.zed' | LC_ALL=C sort -u
        ;;
      lib-rtg)
        [ -d "zed/lib" ] || die "expected suite root missing: zed/lib"
        find_suite_files zed/lib -name '*_rtg_tests.zed' | LC_ALL=C sort -u
        ;;
      extended-rtg)
        [ -d "zed" ] || die "expected suite root missing: zed"
        find_suite_files zed -name '*_rtg_tests.zed' \
          ! -path 'zed/selfhost/*' ! -path 'zed/backend/*' ! -path 'zed/lib/*' \
          | LC_ALL=C sort -u
        ;;
      benchmarks-rtg)
        if [ -d "benchmarks" ]; then
          find_suite_files benchmarks -name '*_rtg_tests.zed' | LC_ALL=C sort -u
        fi
        ;;
      rtg)
        [ -d "zed" ] || die "expected suite root missing: zed"
        {
          find_suite_files zed -name '*_rtg_tests.zed'
          if [ -d "benchmarks" ]; then
              find_suite_files benchmarks -name '*_rtg_tests.zed'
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
    sub_dirs="$(find "$d" -mindepth 1 -maxdepth 1 -type d ! -name build | wc -l | tr -d '[:space:]')"
    if [ "$direct_zed" -eq 0 ] && [ "$sub_dirs" -gt 0 ]; then
      continue
    fi
    n="$(require_nonempty_zed_dir "$d" "zed/tests")"
    printf '  %4d  %s\n' "$n" "$d"
    suite_total=$((suite_total + n))
    dir_count=$((dir_count + 1))
  done < <(find zed/tests -type d -name build -prune -o -type d -print | LC_ALL=C sort)
  [ "$suite_total" -gt 0 ] || die "discovered 0 test files under zed/tests/"
  printf '  SUBTOTAL zed/tests/: %d files across %d leaf directories\n' "$suite_total" "$dir_count"
  report_unrun_zed_tests_mains 0
  grand_total=$((grand_total + suite_total))

  echo "=== [2/5] zed/selfhost/**/tests/ (+ package *_test.zed / *_tests.zed / tests.zed) ==="
  suite_total=0
  dir_count=0
  while IFS= read -r d; do
    [ -n "$d" ] || continue
    n="$(require_nonempty_zed_dir "$d" "zed/selfhost/**/tests" recursive)"
    printf '  %4d  %s\n' "$n" "$d"
    suite_total=$((suite_total + n))
    dir_count=$((dir_count + 1))
  done < <(find zed/selfhost -path '*/build' -prune -o -type d -name tests -print -prune | LC_ALL=C sort)
  [ "$dir_count" -gt 0 ] || die "discovered 0 tests/ directories under zed/selfhost/"
  pkg_tests="$(find_suite_files zed/selfhost -not -path '*/tests/*' \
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
    n="$(require_nonempty_zed_dir "$d" "zed/backend/**/tests" recursive)"
    printf '  %4d  %s\n' "$n" "$d"
    suite_total=$((suite_total + n))
    dir_count=$((dir_count + 1))
  done < <(find zed/backend -path '*/build' -prune -o -type d -name tests -print -prune | LC_ALL=C sort)
  [ "$dir_count" -gt 0 ] || die "discovered 0 tests/ directories under zed/backend/"
  pkg_tests="$(find_suite_files zed/backend -not -path '*/tests/*' \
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
    n="$(require_nonempty_zed_dir "$d" "zed/lib/**/tests" recursive)"
    printf '  %4d  %s\n' "$n" "$d"
    suite_total=$((suite_total + n))
    dir_count=$((dir_count + 1))
  done < <(find zed/lib -path '*/build' -prune -o -type d -name tests -print -prune | LC_ALL=C sort)
  [ "$dir_count" -gt 0 ] || die "discovered 0 tests/ directories under zed/lib/"
  pkg_tests="$(find_suite_files zed/lib -not -path '*/tests/*' \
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
  done < <(find "$corpus_root" -type d -name build -prune -o -type d -print | LC_ALL=C sort)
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
    n="$(require_nonempty_zed_dir "$d" "zed/extended/**/tests" recursive)"
    printf '  %4d  %s\n' "$n" "$d"
    dir_count=$((dir_count + 1))
  done < <(find zed -path '*/build' -prune -o -type d -name tests -print -prune | LC_ALL=C sort)
  local ext_total
  ext_total="$(discover_suite_files extended | wc -l | tr -d '[:space:]')"
  printf '  SUBTOTAL zed/extended/: %d files (%d extra tests/ dirs + extra *_test*.zed / tests.zed)\n' \
    "$ext_total" "$dir_count"
  grand_total=$((grand_total + ext_total))

  # Fail-closed 100% test-file discovery completeness check across ALL of zed/.
  local cov_check
  cov_check="$({
    for suite in tests selfhost backend lib corpus extended; do
      discover_suite_files "$suite" || exit 1
    done
  } | node -e '
const fs = require("node:fs");
const path = require("node:path");

const testNameRe = /(?:_test[^/]*\.zed$|^tests\.zed$)/;
const allPattern = new Set();
const discovered = new Set(fs.readFileSync(0, "utf8").split("\n").filter(Boolean));

function walk(dir) {
  for (const ent of fs.readdirSync(dir, { withFileTypes: true })) {
    if (ent.isDirectory() && ent.name === "build") continue;
    const full = path.join(dir, ent.name);
    if (ent.isDirectory()) {
      walk(full);
    } else if (ent.isFile() && ent.name.endsWith(".zed")) {
      const f = ent.name;
      const p = full.split(path.sep).join("/");
      const parts = p.split("/");
      const top = parts.length >= 2 ? parts[1] : "";
      const isTestPat = top === "tests" || p.includes("/tests/") || testNameRe.test(f);
      if (isTestPat) allPattern.add(p);
    }
  }
}
walk("zed");
const missed = [...allPattern].filter((p) => !discovered.has(p)).sort();
if (missed.length > 0) {
  console.error(`ERROR: missed ${missed.length} test files: ${JSON.stringify(missed.slice(0, 10))}`);
  process.exit(1);
}
console.log(
  `DISCOVERY_COVERAGE_CHECK: all_zed_test_pattern_files=${allPattern.size} discovered_test_files=${allPattern.size - missed.length} coverage=100%`,
);
')"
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
    # A reference in a string, attached test block, or unreachable helper does
    # not establish that main exercises a test. Follow references from main.
    clean = re.sub(r'"(?:\\.|[^"\\])*"|//[^\n]*', ' ', src)
    declarations = list(re.finditer(
        r'(?m)^(?:(?:local[ \t]+)?([A-Za-z_]\w*)[ \t]*\(|(?:test|bench)\b)',
        clean,
    ))
    bodies = {}
    for i, decl in enumerate(declarations):
        name = decl.group(1)
        if name is not None:
            end = declarations[i + 1].start() if i + 1 < len(declarations) else len(clean)
            bodies[name] = clean[decl.end():end]
    reached = set()
    pending = ["main"]
    while pending:
        name = pending.pop()
        if name in reached:
            continue
        reached.add(name)
        for ref in re.findall(r'\b[A-Za-z_]\w*\b', bodies.get(name, "")):
            if ref in bodies and ref not in reached:
                pending.append(ref)
    return [name for name in pub_test_fns if name not in reached]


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
            encoding="utf-8",
            errors="replace",
            env=env,
        )
    try:
        return subprocess.run(
            cmd,
            capture_output=True,
            encoding="utf-8",
            errors="replace",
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
    if proc.returncode < 0 or proc.returncode >= 125:
        return ("UNEXPECTED_FAIL", f"compiler terminated abnormally (exit {proc.returncode}): {out[:200]}")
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


def match_test_symbols(names, symbols):
    matched = {}
    for name in names:
        for symbol in (name, f"zed$entry${name}"):
            if symbol in symbols:
                matched[name] = symbol
                break
    return matched


def write_contract_harness_c(harness_c_path, has_main, main_contract, expected_exit, test_fn_syms):
    lines = [
        "#include <stdint.h>",
        "#include <stdio.h>",
        "extern void s1_init_argv(int argc, char **argv);",
    ]
    if has_main:
        lines.append("extern int64_t zed_main(int64_t m);")
    for fn, symbol in test_fn_syms.items():
        if symbol == fn:
            lines.append(f"extern int64_t {fn}(void);")
        else:
            asm = "_" + symbol if is_macos_target else symbol
            lines.append(f'extern int64_t {fn}(void) __asm__("{asm}");')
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
    lines = ["PortCaps = [#foreign];"]
    if has_main:
        lines.append('@foreign("c", "__zed_user_main")')
        lines.append("local raw_user_main: (m: int) -> int;")
    for idx_fn, symbol in enumerate(test_fn_syms.values()):
        lines.append(f'@foreign("c", "{symbol}")')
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
        executed_tests[idx] = True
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

        extra_test_fns = {}
        use_custom_harness = False
        if can_run_test_fns:
            candidate_fns = c["pub_test_fns"]
            defined_syms = discover_defined_text_symbols(obj_path)
            extra_test_fns = match_test_symbols(candidate_fns, defined_syms)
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
                extra_test_fns = match_test_symbols(candidate_fns, defined_syms)
            if main_contract == "ambiguous" and not extra_test_fns:
                return (
                    idx,
                    "CONTRACT_AMBIGUOUS",
                    "main() -> int has ambiguous exit contract and emit-obj exported 0 public test_*() -> bool symbols",
                )
            if main_contract != "exit_zero" or extra_test_fns:
                use_custom_harness = True

        missing = [fn for fn in candidate_fns if fn not in extra_test_fns]
        if missing:
            return (idx, "MISSING_TEST_EXPORT", "no exported symbol for " + ", ".join(missing))

        if zero_c_shim:
            if kind == "runnable_main":
                if not objcopy_bin:
                    return (idx, "LINK_FAIL", "objcopy is required for custom contract harness in --zero-c-shim mode")
                p_oc = run_with_timeout([objcopy_bin, "--redefine-sym", "zed_main=__zed_user_main", obj_path])
                if p_oc.returncode != 0:
                    return (idx, "LINK_FAIL", f"objcopy redefine failed: {(p_oc.stdout + p_oc.stderr).strip()[:200]}")
            if use_custom_harness:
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
                entry_obj = harness_o
            else:
                entry_obj = shared_zero_obj
            link_cmd = [
                ld_bin,
                "-static",
                "-nostdlib",
                "--build-id=none",
                "-e",
                "_start",
                pure_start_obj,
                entry_obj,
                obj_path,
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
        executed_tests[idx] = True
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
# Each worker owns one index. Only actual native runs and rejection checks count.
executed_tests = [False] * len(classified)
failures = []
if action in ("check_only", "run_tests", "run_rtg"):
    work_items = [(i, classified[i]) for i in sorted(selected_indices)]
    worker_fn = run_check_item if action == "check_only" else run_native_item
    # Check the full main return value before the OS truncates it to an exit byte.
    # All ordinary zero-convention mains can reuse one compiled checker.
    shared_zero_obj = os.path.join(work_dir, "zero_contract.o")
    if zero_c_shim and is_native_run_action and any(
        item["kind"] == "runnable_main"
        and (effective_exit_conv == "zero" or item["main_contract"] == "exit_zero")
        for _, item in work_items
    ):
        shared_src = os.path.join(work_dir, "zero_contract.zed")
        write_contract_harness_zed(shared_src, True, "exit_zero", 0, {})
        result = run_with_timeout(build_emit_cmd(emit_obj_mode, shared_src, shared_zero_obj))
        if result.returncode != 0 or not os.path.isfile(shared_zero_obj):
            sys.exit(f"ERROR: could not build zero-exit contract harness: {result.stdout}{result.stderr}")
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
                st["executed"] += int(executed_tests[i])
                if status == "PASS":
                    st["passed"] += 1
                elif status == "EXPECTED_FAIL":
                    st["expected_fail"] += 1
                elif status == "CHECKED_ONLY":
                    # Explicitly NOT counted as executed (only compiler-checked).
                    pass
                elif status == "SKIPPED_HELPER":
                    pass
                else:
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
  node - "$sh_root" "$MODE_STRICT_REACHABILITY" "$REACHABILITY_ALLOWLIST" <<'NODE'
const fs = require("node:fs");
const path = require("node:path");

const [shRoot, strictStr, allowlistPath] = process.argv.slice(2);
const strict = strictStr === "1";

const allowlist = new Set();
if (allowlistPath) {
  for (const raw of fs.readFileSync(allowlistPath, "utf8").split(/\r?\n/)) {
    const line = raw.trim();
    if (!line || line.startsWith("#")) continue;
    allowlist.add(path.normalize(line));
  }
}

function walkZed(dir, recursive, out = []) {
  if (!fs.existsSync(dir)) return out;
  for (const ent of fs.readdirSync(dir, { withFileTypes: true })) {
    const full = path.join(dir, ent.name);
    if (ent.isDirectory()) {
      if (recursive) walkZed(full, true, out);
    } else if (ent.isFile() && ent.name.endsWith(".zed")) {
      out.push(full);
    }
  }
  return out;
}

const s1Dir = path.join(shRoot, "stage1_driver");
const allSelfhost = walkZed(shRoot, true).sort();
const s1Files = walkZed(s1Dir, false).sort();
if (s1Files.length === 0) {
  console.error(`ERROR: 0 files found in ${s1Dir}/`);
  process.exit(1);
}

const modMap = new Map();
for (const p of allSelfhost) {
  const rel = path.relative(shRoot, p);
  const mod = rel.slice(0, -4).split(path.sep).join(".");
  modMap.set(mod, path.normalize(p));
}

const roots = [
  path.normalize(path.join(shRoot, "zedc_full", "boot_main.zed")),
  path.normalize(path.join(s1Dir, "main.zed")),
  path.normalize(path.join(s1Dir, "wasi_main.zed")),
];
const missingRoots = roots.filter((r) => !(fs.existsSync(r) && fs.statSync(r).isFile()));
if (missingRoots.length > 0) {
  console.error(`ERROR: missing compiler entrypoint root(s): ${JSON.stringify(missingRoots)}`);
  process.exit(1);
}

const isAlpha = (c) => (c >= "a" && c <= "z") || (c >= "A" && c <= "Z");
const isAlnum = (c) => isAlpha(c) || (c >= "0" && c <= "9");

function scanZedImports(txt) {
  const n = txt.length;
  let i = 0;
  let depth = 0;
  let lastSig = "";
  let line = 1;
  const out = [];

  const skipLineC = (p) => {
    p += 2;
    while (p < n && txt[p] !== "\n" && txt[p] !== "\r") p++;
    return p;
  };
  const skipBlkC = (p, allowNl) => {
    p += 2;
    let nest = 1;
    let nl = 0;
    while (p < n && nest > 0) {
      if (!allowNl && (txt[p] === "\n" || txt[p] === "\r")) break;
      if (txt[p] === "\n") nl++;
      if (txt.slice(p, p + 2) === "/*") { nest++; p += 2; }
      else if (txt.slice(p, p + 2) === "*/") { nest--; p += 2; }
      else p++;
    }
    return [p, nl];
  };
  const skipStr = (p) => {
    const t = txt.slice(p, p + 3) === '"""';
    p += t ? 3 : 1;
    const stk = [];
    let topT = t;
    let topD = 0;
    let sld = t ? 0 : 1;
    let nl = 0;
    while (p < n) {
      const allowNl = sld === 0;
      const c = txt[p];
      if (topD === 0) {
        if (topT && txt.slice(p, p + 3) === '"""') {
          p += 3;
          if (stk.length === 0) break;
          [topT, topD] = stk.pop();
        } else if (!topT && c === '"') {
          p++;
          sld--;
          if (stk.length === 0) break;
          [topT, topD] = stk.pop();
        } else if (!allowNl && (c === "\n" || c === "\r")) {
          break;
        } else if (c === "\\") {
          p += p + 1 < n && txt[p + 1] !== "\n" && txt[p + 1] !== "\r" ? 2 : 1;
        } else if (txt.slice(p, p + 2) === "${") {
          topD = 1;
          p += 2;
        } else {
          if (c === "\n") nl++;
          p++;
        }
      } else {
        if (!allowNl && (c === "\n" || c === "\r")) break;
        else if (c === "{") { topD++; p++; }
        else if (c === "}") { topD--; p++; }
        else if (c === '"') {
          const inT = txt.slice(p, p + 3) === '"""';
          stk.push([topT, topD]);
          topT = inT;
          topD = 0;
          sld += inT ? 0 : 1;
          p += inT ? 3 : 1;
        } else if (txt.slice(p, p + 2) === "//") p = skipLineC(p);
        else if (txt.slice(p, p + 2) === "/*") {
          const [np, dnl] = skipBlkC(p, allowNl);
          p = np;
          nl += dnl;
        } else {
          if (c === "\n") nl++;
          p++;
        }
      }
    }
    return [p, nl];
  };
  const skipWsC = (p) => {
    let nl = 0;
    while (p < n) {
      if (" \t\r\n".includes(txt[p])) {
        if (txt[p] === "\n") nl++;
        p++;
      } else if (txt.slice(p, p + 2) === "//") {
        p = skipLineC(p);
      } else if (txt.slice(p, p + 2) === "/*") {
        const [np, dnl] = skipBlkC(p, true);
        p = np;
        nl += dnl;
      } else break;
    }
    return [p, nl];
  };

  while (i < n) {
    const c = txt[i];
    if (txt.slice(i, i + 2) === "//") {
      i = skipLineC(i);
    } else if (txt.slice(i, i + 2) === "/*") {
      const [ni, dnl] = skipBlkC(i, true);
      i = ni;
      line += dnl;
    } else if (" \t\r\n".includes(c)) {
      if (c === "\n") line++;
      i++;
    } else if (c === '"') {
      const [ni, dnl] = skipStr(i);
      i = ni;
      line += dnl;
      lastSig = '"';
    } else if ("({[".includes(c)) {
      depth++;
      lastSig = c;
      i++;
    } else if (")}]".includes(c)) {
      depth = Math.max(0, depth - 1);
      lastSig = c;
      i++;
    } else if (
      depth === 0 &&
      txt.slice(i, i + 6) === "import" &&
      (i === 0 || !(isAlnum(txt[i - 1]) || txt[i - 1] === "_")) &&
      lastSig !== "#" && lastSig !== "." && lastSig !== "@" &&
      i + 6 < n &&
      (" \t\r\n".includes(txt[i + 6]) || txt.slice(i + 6, i + 8) === "//" || txt.slice(i + 6, i + 8) === "/*")
    ) {
      const impLine = line;
      let [p, dnl] = skipWsC(i + 6);
      line += dnl;
      const segs = [];
      while (p < n && (isAlpha(txt[p]) || txt[p] === "_")) {
        const s0 = p;
        while (p < n && (isAlnum(txt[p]) || txt[p] === "_")) p++;
        segs.push(txt.slice(s0, p));
        const [p2, dnl2] = skipWsC(p);
        line += dnl2;
        if (p2 < n && txt[p2] === ".") {
          const [p3, dnl3] = skipWsC(p2 + 1);
          line += dnl3;
          if (p3 < n && (isAlpha(txt[p3]) || txt[p3] === "_")) {
            p = p3;
            continue;
          }
          p = p3;
          break;
        }
        p = p2;
        break;
      }
      if (segs.length > 0) out.push([impLine, segs.join(".")]);
      lastSig = p > i ? txt[p - 1] : lastSig;
      i = p;
    } else {
      lastSig = c;
      i++;
    }
  }
  return out;
}

const seen = new Set();
const queue = [...roots];
while (queue.length > 0) {
  const p = queue.shift();
  if (seen.has(p)) continue;
  seen.add(p);
  const relDir = path.dirname(path.relative(shRoot, p));
  const pkgDir = relDir === "." ? "" : relDir.split(path.sep).join(".");
  const txt = fs.readFileSync(p, "utf8");
  for (const [, mod] of scanZedImports(txt)) {
    const parts = mod.split(".");
    let target = null;
    for (let k = parts.length; k > 0; k--) {
      const pref = parts.slice(0, k).join(".");
      if (modMap.has(pref)) { target = modMap.get(pref); break; }
      if (pkgDir && modMap.has(`${pkgDir}.${pref}`)) { target = modMap.get(`${pkgDir}.${pref}`); break; }
    }
    if (target && !seen.has(target)) queue.push(target);
  }
}

const nonTest = s1Files.map((p) => path.normalize(p)).filter((p) => !/(?:_test|_tests)\.zed$/.test(p));
const reachable = nonTest.filter((p) => seen.has(p));
const unreachable = nonTest.filter((p) => !seen.has(p));
const allowlisted = unreachable.filter((p) => !strict && (allowlist.has(p) || allowlist.has(path.basename(p))));
const allowSet = new Set(allowlisted);
const unlisted = unreachable.filter((p) => !allowSet.has(p));

console.log(
  `STAGE1_DRIVER_REACHABILITY: total_non_test=${nonTest.length} ` +
    `reachable=${reachable.length} unreachable=${unreachable.length} ` +
    `allowlisted=${allowlisted.length} unlisted_unreachable=${unlisted.length}`,
);
for (const u of unlisted) console.log(`  UNLISTED_UNREACHABLE: ${u}`);
if (unlisted.length > 0 || (strict && unreachable.length > 0)) process.exit(1);
NODE
}

run_check_exit_codes() {
  cd "$REPO_ROOT"
  local scan_dir="${EXIT_CODES_DIR:-zed/lib}"
  [ -d "$scan_dir" ] || die "exit-code audit directory not found: $scan_dir"
  node - "$scan_dir" <<'NODE'
const fs = require("node:fs");
const path = require("node:path");

const scanDir = process.argv[2];
const filesSet = new Set();
function walk(dir) {
  for (const ent of fs.readdirSync(dir, { withFileTypes: true })) {
    const full = path.join(dir, ent.name);
    if (ent.isDirectory()) {
      walk(full);
    } else if (ent.isFile() && ent.name.endsWith(".zed")) {
      const parentName = path.basename(dir);
      if (
        parentName === "tests" ||
        ent.name.endsWith("_test.zed") ||
        ent.name.endsWith("_tests.zed") ||
        ent.name === "tests.zed" ||
        ent.name.endsWith("_parity.zed")
      ) {
        filesSet.add(full);
      }
    }
  }
}
walk(scanDir);
const files = [...filesSet].sort();
if (files.length === 0) {
  console.error(`ERROR: 0 test files found under ${scanDir}`);
  process.exit(1);
}

const nonzeroSuccess = [];
const gt125Fail = [];
const fnHdrRe = /^(?:local\s+)?([a-zA-Z_][a-zA-Z0-9_]*)\s*\([^)]*\)\s*->\s*([a-zA-Z0-9_\[\] |#]+?)\s*(?=[={])/gm;
const nextDeclRe = /\n(?=(?:local\s+)?[a-zA-Z_][a-zA-Z0-9_]*\s*\(|\/\/\/|\/\/!|struct\s+|type\s+|const\s+|@)/;

function extractIntFunctions(txt) {
  const fns = Object.create(null);
  const matches = [...txt.matchAll(fnHdrRe)];
  for (let i = 0; i < matches.length; i++) {
    const m = matches[i];
    const name = m[1];
    const ret = m[2].trim();
    if (!/^int\b/.test(ret)) continue;
    const start = m.index;
    const end = i + 1 < matches.length ? matches[i + 1].index : txt.length;
    const chunk = txt.slice(start, end);
    const m2 = nextDeclRe.exec(chunk.slice(1));
    let body = m2 ? chunk.slice(0, m2.index + 1) : chunk;
    body = body.slice(m[0].length);
    let norm = body.replace(/\/\/[^\n]*/g, "");
    norm = norm.replace(/\s+/g, " ").trim();
    fns[name] = norm;
  }
  return fns;
}

function findUncomparedCalls(norm, calleeMap, selfName) {
  const calls = [];
  const n = norm.length;
  for (const m of norm.matchAll(/\b([a-zA-Z_][a-zA-Z0-9_]*)\s*\(/g)) {
    const name = m[1];
    if (name === selfName || !(name in calleeMap)) continue;
    let depth = 0;
    let pos = m.index + m[0].length - 1;
    while (pos < n) {
      const ch = norm[pos];
      if (ch === "(") depth++;
      else if (ch === ")") {
        depth--;
        if (depth === 0) { pos++; break; }
      }
      pos++;
    }
    const before = norm.slice(0, m.index).trimEnd();
    const after = norm.slice(pos).trimStart();
    if (/(?:==|!=|<=|>=|<|>)\s*$/.test(before) || /^(?:==|!=|<=|>=|<|>)/.test(after)) continue;
    calls.push([name, m.index, pos, before, after]);
  }
  return calls;
}

function splitTopLevelStmts(body) {
  const s = body.trim();
  if (s.startsWith("=")) {
    let expr = s.slice(1).trim();
    if (expr.endsWith(";")) expr = expr.slice(0, -1).trim();
    return expr ? [expr] : [];
  }
  let inner = s;
  if (s.startsWith("{")) {
    let depth = 0;
    let end = -1;
    for (let i = 0; i < s.length; i++) {
      if (s[i] === "{") depth++;
      else if (s[i] === "}") {
        depth--;
        if (depth === 0) { end = i; break; }
      }
    }
    inner = end !== -1 ? s.slice(1, end).trim() : s.slice(1).trim();
  }
  const stmts = [];
  let cur = "";
  let bDepth = 0, pDepth = 0, sqDepth = 0;
  let inStr = false, esc = false;
  for (const ch of inner) {
    if (inStr) {
      cur += ch;
      if (esc) esc = false;
      else if (ch === "\\") esc = true;
      else if (ch === '"') inStr = false;
      continue;
    }
    if (ch === '"') { inStr = true; cur += ch; }
    else if (ch === "{") { bDepth++; cur += ch; }
    else if (ch === "}") { bDepth = Math.max(0, bDepth - 1); cur += ch; }
    else if (ch === "(") { pDepth++; cur += ch; }
    else if (ch === ")") { pDepth = Math.max(0, pDepth - 1); cur += ch; }
    else if (ch === "[") { sqDepth++; cur += ch; }
    else if (ch === "]") { sqDepth = Math.max(0, sqDepth - 1); cur += ch; }
    else if (ch === ";" && bDepth === 0 && pDepth === 0 && sqDepth === 0) {
      const part = cur.trim();
      if (part) stmts.push(part);
      cur = "";
    } else {
      cur += ch;
    }
  }
  const tail = cur.trim();
  if (tail) stmts.push(tail);
  return stmts;
}

function collectReturnSlice(norm) {
  const stmts = splitTopLevelStmts(norm);
  if (stmts.length === 0) return ["", Object.create(null)];
  const retExpr = stmts[stmts.length - 1];
  const bindings = Object.create(null);
  for (let i = 0; i < stmts.length - 1; i++) {
    const m = stmts[i].match(/^([a-zA-Z_][a-zA-Z0-9_]*)\s*=\s*(.+)$/);
    if (m) bindings[m[1]] = m[2].trim();
  }
  const used = Object.create(null);
  const queue = [...retExpr.matchAll(/\b([a-zA-Z_][a-zA-Z0-9_]*)\b/g)].map((m) => m[1]);
  const seen = new Set();
  while (queue.length > 0) {
    const v = queue.shift();
    if (seen.has(v) || !(v in bindings)) continue;
    seen.add(v);
    const rhs = bindings[v];
    if (/\b(?:true|false)\b/.test(rhs) && !/(?:then|\{|else\s*\{?)\s*[1-9]\d*\s*\}/.test(rhs)) continue;
    used[v] = rhs;
    for (const m of rhs.matchAll(/\b([a-zA-Z_][a-zA-Z0-9_]*)\b/g)) {
      if (!seen.has(m[1])) queue.push(m[1]);
    }
  }
  return [retExpr, used];
}

const escapeRe = (s) => s.replace(/[.*+?^${}()|[\]\\]/g, "\\$&");

function analyzeIntFn(fnName, fns, memo, visiting) {
  if (fnName in memo) return memo[fnName];
  if (visiting.has(fnName) || !(fnName in fns)) return 0;
  visiting.add(fnName);
  const norm = fns[fnName];
  const [retExpr, usedBindings] = collectReturnSlice(norm);
  const relevantParts = [...Object.entries(usedBindings).map(([k, v]) => `${k} = ${v}`), retExpr];
  const relNorm = relevantParts.join(" ; ");
  let maxCode = 0;

  const isSum =
    relNorm.includes("bitOr(") ||
    /[a-zA-Z]\d+\s*\+\s*[a-zA-Z]\d+/.test(relNorm) ||
    relNorm.includes("} + if ") ||
    /\+\s*if\s+/.test(relNorm) ||
    relNorm.includes("else { r") ||
    /m\d+\s*\+\s*if /.test(relNorm) ||
    /\b[a-zA-Z_][a-zA-Z0-9_]*\s*\+\s*[a-zA-Z_][a-zA-Z0-9_]*\b/.test(retExpr);

  if (isSum) {
    const elseWeights = [...relNorm.matchAll(/else\s*\{?\s*(?:[a-zA-Z0-9_]+\s*\+\s*)?([1-9]\d*)\s*\}?/g)].map((m) => Number(m[1]));
    const thenWeights = [...relNorm.matchAll(/(?:\{|then)\s*([1-9]\d*)\s*\}?\s*else\s*\{?\s*0\s*\}?/g)].map((m) => Number(m[1]));
    const weights = [...elseWeights, ...thenWeights];
    if (weights.length > 0) maxCode = Math.max(maxCode, weights.reduce((a, b) => a + b, 0));
  }

  const litTargets = [retExpr];
  if (retExpr in usedBindings) litTargets.push(usedBindings[retExpr]);
  for (const lt of litTargets) {
    const branchLits = [];
    for (const m of lt.matchAll(/(?:then|\{|else\s*\{?)\s*(\d+)\s*\}|else\s+(\d+)\b|^(\d+)$/g)) {
      const val = m[1] || m[2] || m[3];
      if (val) branchLits.push(Number(val));
    }
    if (branchLits.length > 0) maxCode = Math.max(maxCode, ...branchLits);
  }

  const calls = findUncomparedCalls(relNorm, fns, fnName);
  let summedHelperTotal = 0;
  let summedHelperCount = 0;
  for (const [callee, , , before, after] of calls) {
    const cMax = analyzeIntFn(callee, fns, memo, visiting);
    maxCode = Math.max(maxCode, cMax);
    let inPlus = before.endsWith("+") || after.startsWith("+") || before.endsWith("bitOr(");
    if (!inPlus) {
      const vm = before.match(/\b([a-zA-Z_][a-zA-Z0-9_]*)\s*=\s*$/);
      if (vm) {
        const vn = escapeRe(vm[1]);
        if (new RegExp(`(?:\\b${vn}\\s*\\+|\\+\\s*${vn}\\b|bitOr\\([^)]*\\b${vn}\\b)`).test(relNorm)) {
          inPlus = true;
        }
      }
    }
    if (inPlus && cMax > 0) {
      summedHelperTotal += cMax;
      summedHelperCount++;
    }
  }
  if (summedHelperCount >= 2) maxCode = Math.max(maxCode, summedHelperTotal);

  visiting.delete(fnName);
  memo[fnName] = maxCode;
  return maxCode;
}

for (const f of files) {
  const txt = fs.readFileSync(f, "utf8");
  const fns = extractIntFunctions(txt);
  if (!("main" in fns)) continue;
  const norm = fns.main;
  if (/(?:then|\{)\s*[1-9]\d*\s*(?:\}\s*)?else\s*\{?\s*0\b/.test(norm) && !norm.includes("!")) {
    nonzeroSuccess.push(f);
  }
  const maxCode = analyzeIntFn("main", fns, Object.create(null), new Set());
  if (maxCode > 125) gt125Fail.push([f, maxCode]);
}

console.log(
  `LIB_EXIT_CODE_AUDIT: scanned=${files.length} ` +
    `nonzero_on_success=${nonzeroSuccess.length} fail_code_gt_125=${gt125Fail.length}`,
);
for (const f of nonzeroSuccess) console.log(`  NONZERO_ON_SUCCESS: ${f}`);
for (const [f, mx] of gt125Fail) console.log(`  FAIL_CODE_GT_125 (max=${mx}): ${f}`);
if (nonzeroSuccess.length > 0 || gt125Fail.length > 0) process.exit(1);
NODE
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
  printf 'PortCaps = [];\n// RETURN_256\nmain() -> int = 0;\n' > "$rt_wrap256"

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
  if grep -q '__zed_user_main' "\$src"; then
    printf '#include <stdint.h>\nextern int64_t __zed_user_main(int64_t m);\nint64_t zed_main(int64_t m) { return (__zed_user_main(m) == 0) ? 0 : 1; }\n' > "\$tmpc"
  else
    rc=0
    if grep -q 'RETURN_256' "\$src"; then rc=256; elif grep -q 'RETURN_FAIL' "\$src"; then rc=7; fi
    printf '#include <stdint.h>\nint64_t zed_main(int64_t m) { (void)m; return %d; }\n' "\$rc" > "\$tmpc"
  fi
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
  node - "$sh1_json" "$sh2_json" "$sh3_json" <<'NODESH'
const assert = require("node:assert/strict");
const fs = require("node:fs");
const s1 = JSON.parse(fs.readFileSync(process.argv[2], "utf8")).shard.selected_files;
const s2 = JSON.parse(fs.readFileSync(process.argv[3], "utf8")).shard.selected_files;
const s3 = JSON.parse(fs.readFileSync(process.argv[4], "utf8")).shard.selected_files;
const allSel = [...s1, ...s2, ...s3];
assert.equal(allSel.length, 5, `expected 5 total sharded files, got ${allSel.length}`);
assert.equal(new Set(allSel).size, 5, `shards overlapped: ${JSON.stringify(s1)}, ${JSON.stringify(s2)}, ${JSON.stringify(s3)}`);
assert.deepEqual(allSel, [...allSel].sort(), `shards not canonically ordered: ${JSON.stringify(allSel)}`);
NODESH

  local lc_out=""
  lc_out="$(bash "$SCRIPT_DIR/check_all_test_suites.sh" --list-counts)"
  printf '%s\n' "$lc_out" | grep -q "DISCOVERY_COVERAGE_CHECK:.*coverage=100%" || die "self-test failed: --list-counts missing 100% coverage check"

  local m_json="$TMP_DIR/manifest.json"
  local m_out=""
  m_out="$(bash "$SCRIPT_DIR/check_all_test_suites.sh" --manifest --suite lib --manifest-json "$m_json")"
  printf '%s\n' "$m_out" | grep -q "MANIFEST_SUMMARY: mode=manifest-only" || die "self-test failed: --manifest missing summary: $m_out"
  [ -s "$m_json" ] || die "self-test failed: --manifest-json did not write non-empty JSON"
  node -e 'const fs=require("node:fs"),assert=require("node:assert/strict");const d=JSON.parse(fs.readFileSync(process.argv[1],"utf8"));assert.ok(d.schema==="zed.test_suite_manifest.v1"&&d.totals.discovered>200&&d.totals.runnable_main>200)' "$m_json"

  local rtg_json="$TMP_DIR/rtg_manifest.json"
  bash "$SCRIPT_DIR/check_all_test_suites.sh" --manifest --suite selfhost-rtg,backend-rtg,lib-tests --manifest-json "$rtg_json" >/dev/null
  node -e 'const fs=require("node:fs"),assert=require("node:assert/strict");const d=JSON.parse(fs.readFileSync(process.argv[1],"utf8"));assert.ok(d.totals.discovered>500&&d.totals.runnable_main>500&&(d.totals.checked_only+d.totals.runnable_test_fns)>=1)' "$rtg_json"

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
