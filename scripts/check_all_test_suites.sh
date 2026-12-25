#!/usr/bin/env bash
# Fail-closed full test-suite discovery, corpus check, native compile+link+run harness,
# exit-code audit, and stage1_driver reachability gate (closes CLAUDE_AUDIT.md B2, B6, B11, B12, B13).
set -euo pipefail

SCRIPT_DIR="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd -- "$SCRIPT_DIR/.." && pwd)"

COMPILER=""
TIMEOUT_SECS="60"
MODE_LIST_COUNTS=0
MODE_CHECK_ONLY=0
MODE_RUN_TESTS=0
MODE_STRICT_RUN=0
MODE_CHECK_REACHABILITY=0
MODE_STRICT_REACHABILITY=0
MODE_CHECK_EXIT_CODES=0
MODE_SELF_TEST=0
SUITE_FILTER="all"
EXPECTED_FAIL_MANIFEST=""
REACHABILITY_ALLOWLIST=""
REACHABILITY_ROOT=""
EXIT_CODES_DIR=""
CC_BIN="${CC:-}"
JOBS="${JOBS:-8}"
declare -a EXPLICIT_FILES=()

TMP_DIR=""
cleanup() {
  if [ -n "$TMP_DIR" ] && [ -d "$TMP_DIR" ]; then
    rm -rf -- "$TMP_DIR"
  fi
}
trap cleanup EXIT INT TERM

die() {
  printf 'ERROR: %s\n' "$*" >&2
  exit 1
}

usage() {
  cat <<'EOF'
Usage: scripts/check_all_test_suites.sh [OPTIONS]

Fail-closed full test-suite discovery, check, and native compile+link+run runner
(CLAUDE_AUDIT.md B2, B6, B11, B12, B13).
Discovers EVERY test file via pattern matching under:
  - zed/tests/ (all subdirectories, including port_rust_suites/ and reject/)
  - zed/selfhost/**/tests/
  - zed/backend/**/tests/
  - zed/lib/**/tests/ (+ top-level/package *_test.zed / tests.zed under zed/lib/)
  - zed/corpus/examples/ (or zed/corpus/ when examples live directly under zed/corpus/)

Fails closed if ANY expected suite root or discovered test directory is missing
or contains 0 .zed files.

Options:
  --list-counts                    Print exact .zed file counts per suite directory
  --check-only                     Run <compiler> check over discovered suites + corpus
  --run-tests                      Compile, link (rt_shim.o + main_shim.o), and RUN every
                                   discovered test with main() -> int, requiring exit 0
                                   (files without main() are checked only)
  --strict                         With --run-tests, also run each test with
                                   ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1
  --suite <list>                   Comma-separated filter for --check-only/--run-tests:
                                   all (default), tests, selfhost, backend, lib, corpus
  --file <path>                    Explicit test file(s) for --check-only/--run-tests (repeatable)
  --compiler <path>                Explicit compiler binary path (REQUIRED for --check-only /
                                   --run-tests; never defaults to world-writable /tmp paths)
  --timeout <secs>                 Per-file timeout in seconds for check/emit-obj/run (default: 60)
  --cc <path>                      C99 compiler for rt_shim.o/main_shim.o linking (default: gcc/clang/cc)
  --expected-fail-manifest <f>     Optional manifest of "<relpath> <pattern>" expected-fail entries
  --jobs <N>                       Parallel worker count (default: 8)
  --check-reachability             Audit non-test stage1_driver/*.zed reachability; fails closed
                                   on any unreachable file not listed in --reachability-allowlist
  --reachability-allowlist <f>     Newline-separated list of accepted unreachable repo-relative paths
  --strict-reachability            Exit non-zero if ANY non-test stage1_driver/*.zed is unreachable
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

require_explicit_compiler() {
  local mode="$1"
  [ -n "$COMPILER" ] || die "--compiler <path> is required for ${mode} (refusing to default to /tmp/stage2_latest)"
  [ -x "$COMPILER" ] || die "compiler binary not found or not executable: $COMPILER"
}

validate_positive_int() {
  local flag="$1"
  local val="$2"
  if ! [[ "$val" =~ ^[1-9][0-9]*$ ]]; then
    die "${flag} must be a positive integer, got: ${val}"
  fi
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

discover_suite_files() {
  local suite="$1"
  local corpus_root
  corpus_root="$(resolve_corpus_root)"
  (
    cd "$REPO_ROOT"
    case "$suite" in
      tests)
        [ -d "zed/tests" ] || die "expected suite root missing: zed/tests"
        find zed/tests -type f -name '*.zed' | sort
        ;;
      selfhost)
        [ -d "zed/selfhost" ] || die "expected suite root missing: zed/selfhost"
        find zed/selfhost -type f -path '*/tests/*.zed' | sort
        ;;
      backend)
        [ -d "zed/backend" ] || die "expected suite root missing: zed/backend"
        find zed/backend -type f -path '*/tests/*.zed' | sort
        ;;
      lib)
        [ -d "zed/lib" ] || die "expected suite root missing: zed/lib"
        {
          find zed/lib -type f -path '*/tests/*.zed'
          find zed/lib -type f -not -path '*/tests/*' \
            \( -name '*_test.zed' -o -name '*_tests.zed' -o -name 'tests.zed' \)
        } | sort -u
        ;;
      corpus)
        [ -d "$corpus_root" ] || die "expected corpus root missing: $corpus_root"
        find "$corpus_root" -type f -name '*.zed' | sort
        ;;
      *)
        die "unknown suite name: $suite (expected: all, tests, selfhost, backend, lib, corpus)"
        ;;
    esac
  )
}

collect_target_files() {
  local out_list="$1"
  : > "$out_list"
  if [ "${#EXPLICIT_FILES[@]}" -gt 0 ]; then
    local ef
    for ef in "${EXPLICIT_FILES[@]}"; do
      [ -f "$ef" ] || die "explicit --file not found: $ef"
      printf '%s\n' "$ef" >> "$out_list"
    done
    printf '[discover] explicit files=%d\n' "${#EXPLICIT_FILES[@]}"
    return 0
  fi

  local -a suites=()
  if [ "$SUITE_FILTER" = "all" ]; then
    suites=(tests selfhost backend lib corpus)
  else
    IFS=',' read -r -a suites <<< "$SUITE_FILTER"
  fi
  [ "${#suites[@]}" -gt 0 ] || die "no suites selected"

  local s count
  for s in "${suites[@]}"; do
    local sub_list="$TMP_DIR/suite_${s}.txt"
    discover_suite_files "$s" > "$sub_list"
    count="$(wc -l < "$sub_list" | tr -d '[:space:]')"
    [ "$count" -gt 0 ] || die "fail-closed: suite '${s}' discovered 0 files"
    printf '[discover] suite=%s files=%d\n' "$s" "$count"
    cat "$sub_list" >> "$out_list"
  done
}

run_list_counts() {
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
  local d n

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
  done < <(find zed/tests -type d | sort)
  [ "$suite_total" -gt 0 ] || die "discovered 0 test files under zed/tests/"
  printf '  SUBTOTAL zed/tests/: %d files across %d leaf directories\n' "$suite_total" "$dir_count"
  grand_total=$((grand_total + suite_total))

  echo "=== [2/5] zed/selfhost/**/tests/ ==="
  suite_total=0
  dir_count=0
  while IFS= read -r d; do
    [ -n "$d" ] || continue
    n="$(require_nonempty_zed_dir "$d" "zed/selfhost/**/tests")"
    printf '  %4d  %s\n' "$n" "$d"
    suite_total=$((suite_total + n))
    dir_count=$((dir_count + 1))
  done < <(find zed/selfhost -type d -name tests | sort)
  [ "$dir_count" -gt 0 ] || die "discovered 0 tests/ directories under zed/selfhost/"
  [ "$suite_total" -gt 0 ] || die "discovered 0 test files under zed/selfhost/**/tests/"
  printf '  SUBTOTAL zed/selfhost/**/tests/: %d files across %d directories\n' "$suite_total" "$dir_count"
  grand_total=$((grand_total + suite_total))

  echo "=== [3/5] zed/backend/**/tests/ ==="
  suite_total=0
  dir_count=0
  while IFS= read -r d; do
    [ -n "$d" ] || continue
    n="$(require_nonempty_zed_dir "$d" "zed/backend/**/tests")"
    printf '  %4d  %s\n' "$n" "$d"
    suite_total=$((suite_total + n))
    dir_count=$((dir_count + 1))
  done < <(find zed/backend -type d -name tests | sort)
  [ "$dir_count" -gt 0 ] || die "discovered 0 tests/ directories under zed/backend/"
  [ "$suite_total" -gt 0 ] || die "discovered 0 test files under zed/backend/**/tests/"
  printf '  SUBTOTAL zed/backend/**/tests/: %d files across %d directories\n' "$suite_total" "$dir_count"
  grand_total=$((grand_total + suite_total))

  echo "=== [4/5] zed/lib/**/tests/ (+ package *_test.zed / tests.zed) ==="
  suite_total=0
  dir_count=0
  while IFS= read -r d; do
    [ -n "$d" ] || continue
    n="$(require_nonempty_zed_dir "$d" "zed/lib/**/tests")"
    printf '  %4d  %s\n' "$n" "$d"
    suite_total=$((suite_total + n))
    dir_count=$((dir_count + 1))
  done < <(find zed/lib -type d -name tests | sort)
  [ "$dir_count" -gt 0 ] || die "discovered 0 tests/ directories under zed/lib/"
  local lib_pkg_tests
  lib_pkg_tests="$(find zed/lib -type f -not -path '*/tests/*' \
    \( -name '*_test.zed' -o -name '*_tests.zed' -o -name 'tests.zed' \) | wc -l | tr -d '[:space:]')"
  printf '  %4d  %s\n' "$lib_pkg_tests" "zed/lib (package-level *_test.zed / tests.zed)"
  suite_total=$((suite_total + lib_pkg_tests))
  [ "$suite_total" -gt 0 ] || die "discovered 0 test files under zed/lib/"
  printf '  SUBTOTAL zed/lib/: %d files (%d tests/ dirs + %d package tests)\n' \
    "$suite_total" "$dir_count" "$lib_pkg_tests"
  grand_total=$((grand_total + suite_total))

  echo "=== [5/5] ${corpus_root}/ ==="
  suite_total=0
  dir_count=0
  while IFS= read -r d; do
    [ -n "$d" ] || continue
    n="$(require_nonempty_zed_dir "$d" "$corpus_root")"
    printf '  %4d  %s\n' "$n" "$d"
    suite_total=$((suite_total + n))
    dir_count=$((dir_count + 1))
  done < <(find "$corpus_root" -type d | sort)
  [ "$suite_total" -gt 0 ] || die "discovered 0 .zed files under ${corpus_root}/"
  printf '  SUBTOTAL %s/: %d files across %d directories\n' "$corpus_root" "$suite_total" "$dir_count"
  grand_total=$((grand_total + suite_total))

  echo "================================================================"
  printf 'TOTAL_DISCOVERED_TEST_AND_CORPUS_FILES=%d\n' "$grand_total"
}

run_check_only() {
  require_explicit_compiler "--check-only"
  command -v timeout >/dev/null 2>&1 || die "GNU timeout utility is required"
  cd "$REPO_ROOT"

  TMP_DIR="$(mktemp -d "${TMPDIR:-/tmp}/check_all_test_suites.XXXXXX")"
  local file_list="$TMP_DIR/files.txt"
  collect_target_files "$file_list"

  python3 - "$COMPILER" "$file_list" "$EXPECTED_FAIL_MANIFEST" "$JOBS" "$TIMEOUT_SECS" <<'PY'
import concurrent.futures
import os
import re
import subprocess
import sys

compiler, file_list_path, manifest_path, jobs_str, timeout_str = sys.argv[1:6]
jobs = max(1, int(jobs_str))
timeout_secs = max(1, int(timeout_str))

manifest = {}
if manifest_path:
    if not os.path.isfile(manifest_path):
        print(f"ERROR: expected-fail manifest not found: {manifest_path}", file=sys.stderr)
        sys.exit(1)
    with open(manifest_path, encoding="utf-8") as mf:
        for raw in mf:
            line = raw.strip()
            if not line or line.startswith("#"):
                continue
            parts = line.split(None, 1)
            manifest[parts[0]] = parts[1].strip() if len(parts) > 1 else ""

with open(file_list_path, encoding="utf-8") as fl:
    files = [ln.strip() for ln in fl if ln.strip()]

if not files:
    print("ERROR: fail-closed: 0 files queued for --check-only", file=sys.stderr)
    sys.exit(1)

marker_re = re.compile(r'^\s*//[! ]?\s*expect-(?:check-error|reject)\s*:\s*(.*)$')

def expected_error_for(path):
    if path in manifest:
        return (True, manifest[path])
    try:
        with open(path, encoding="utf-8", errors="replace") as fh:
            for _ in range(10):
                line = fh.readline()
                if not line:
                    break
                m = marker_re.match(line)
                if m:
                    return (True, m.group(1).strip())
    except OSError:
        pass
    if "/reject/" in path:
        return (True, "__MISSING_MARKER__")
    return (False, "")

def check_one(path):
    is_xfail, pattern = expected_error_for(path)
    if is_xfail and pattern == "__MISSING_MARKER__":
        return (path, "MISSING_REJECT_MARKER", "file under reject/ lacks expect-reject/expect-check-error marker")
    cmd = ["timeout", "--kill-after=5", str(timeout_secs), compiler, "check", path]
    proc = subprocess.run(cmd, capture_output=True, text=True)
    out = (proc.stdout + "\n" + proc.stderr).strip()
    if proc.returncode in (124, 137):
        return (path, "TIMEOUT", f"check exceeded {timeout_secs}s timeout")
    if is_xfail:
        if proc.returncode == 0:
            return (path, "UNEXPECTED_PASS", f"expected failure ({pattern!r}), but check exited 0")
        if pattern and pattern not in out:
            return (path, "WRONG_ERROR", f"expected error containing {pattern!r}, got: {out[:200]}")
        return (path, "EXPECTED_FAIL", pattern)
    if proc.returncode != 0:
        return (path, "UNEXPECTED_FAIL", out[:240])
    return (path, "PASS", "")

counts = {
    "PASS": 0,
    "EXPECTED_FAIL": 0,
    "UNEXPECTED_FAIL": 0,
    "UNEXPECTED_PASS": 0,
    "WRONG_ERROR": 0,
    "MISSING_REJECT_MARKER": 0,
    "TIMEOUT": 0,
}
failures = []
with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as ex:
    for path, status, detail in ex.map(check_one, files):
        counts[status] += 1
        if status not in ("PASS", "EXPECTED_FAIL"):
            failures.append((path, status, detail))

for path, status, detail in failures[:50]:
    print(f"FAIL [{status}] {path}: {detail}", file=sys.stderr)
if len(failures) > 50:
    print(f"... and {len(failures) - 50} more failures", file=sys.stderr)

print(
    f"CHECK_ONLY_SUMMARY: total={len(files)} pass={counts['PASS']} "
    f"expected_fail={counts['EXPECTED_FAIL']} unexpected_fail={counts['UNEXPECTED_FAIL']} "
    f"unexpected_pass={counts['UNEXPECTED_PASS']} wrong_error={counts['WRONG_ERROR']} "
    f"missing_marker={counts['MISSING_REJECT_MARKER']} timed_out={counts['TIMEOUT']}"
)
if failures:
    sys.exit(1)
PY
}

build_runtime_shims() {
  local cc_bin="$1"
  local out_dir="$2"
  local rt_shim_c="$REPO_ROOT/zed/selfhost/stage1_driver/rt_shim.c"
  local tty_bridge_c="$REPO_ROOT/zed/selfhost/zedc_full/mcp_tty_bridge.c"
  [ -f "$rt_shim_c" ] || die "missing runtime shim C source: $rt_shim_c"

  local main_shim_c="$out_dir/main_shim.c"
  cat > "$main_shim_c" <<'EOF'
#include <stdint.h>
extern void s1_init_argv(int argc, char **argv);
extern int64_t zed_main(int64_t m);
int main(int argc, char **argv) {
    s1_init_argv(argc, argv);
    return (int)zed_main(0);
}
EOF

  "$cc_bin" -O2 -g0 -Wall -Wextra -Werror -fno-strict-aliasing -c "$rt_shim_c" -o "$out_dir/rt_shim.o"
  "$cc_bin" -O2 -g0 -Wall -Wextra -Werror -fno-strict-aliasing -c "$main_shim_c" -o "$out_dir/main_shim.o"
  if [ -f "$tty_bridge_c" ]; then
    "$cc_bin" -O2 -g0 -Wall -Wextra -Werror -fno-strict-aliasing -c "$tty_bridge_c" -o "$out_dir/mcp_tty_bridge.o"
  fi
}

run_native_tests() {
  require_explicit_compiler "--run-tests"
  command -v timeout >/dev/null 2>&1 || die "GNU timeout utility is required"
  local cc_bin
  cc_bin="$(resolve_cc)"
  cd "$REPO_ROOT"

  TMP_DIR="$(mktemp -d "${TMPDIR:-/tmp}/check_all_test_suites_run.XXXXXX")"
  local file_list="$TMP_DIR/files.txt"
  collect_target_files "$file_list"
  build_runtime_shims "$cc_bin" "$TMP_DIR"

  local tty_obj=""
  if [ -f "$TMP_DIR/mcp_tty_bridge.o" ]; then
    tty_obj="$TMP_DIR/mcp_tty_bridge.o"
  fi

  python3 - "$COMPILER" "$cc_bin" "$TMP_DIR" "$TMP_DIR/rt_shim.o" "$TMP_DIR/main_shim.o" \
    "$tty_obj" "$file_list" "$EXPECTED_FAIL_MANIFEST" "$JOBS" "$TIMEOUT_SECS" "$MODE_STRICT_RUN" <<'PY'
import concurrent.futures
import os
import re
import subprocess
import sys

(
    compiler,
    cc_bin,
    work_dir,
    rt_shim_o,
    main_shim_o,
    tty_bridge_o,
    file_list_path,
    manifest_path,
    jobs_str,
    timeout_str,
    strict_str,
) = sys.argv[1:12]
jobs = max(1, int(jobs_str))
timeout_secs = max(1, int(timeout_str))
strict_run = strict_str == "1"

manifest = {}
if manifest_path:
    if not os.path.isfile(manifest_path):
        print(f"ERROR: expected-fail manifest not found: {manifest_path}", file=sys.stderr)
        sys.exit(1)
    with open(manifest_path, encoding="utf-8") as mf:
        for raw in mf:
            line = raw.strip()
            if not line or line.startswith("#"):
                continue
            parts = line.split(None, 1)
            manifest[parts[0]] = parts[1].strip() if len(parts) > 1 else ""

with open(file_list_path, encoding="utf-8") as fl:
    files = [ln.strip() for ln in fl if ln.strip()]

if not files:
    print("ERROR: fail-closed: 0 files queued for --run-tests", file=sys.stderr)
    sys.exit(1)

marker_re = re.compile(r'^\s*//[! ]?\s*expect-(?:check-error|reject)\s*:\s*(.*)$')
main_re = re.compile(r'(?m)^main\s*\([^)]*\)\s*->\s*int\b')

def expected_error_for(path):
    if path in manifest:
        return (True, manifest[path])
    try:
        with open(path, encoding="utf-8", errors="replace") as fh:
            for _ in range(10):
                line = fh.readline()
                if not line:
                    break
                m = marker_re.match(line)
                if m:
                    return (True, m.group(1).strip())
    except OSError:
        pass
    if "/reject/" in path:
        return (True, "__MISSING_MARKER__")
    return (False, "")

def run_with_timeout(cmd, env=None):
    return subprocess.run(
        ["timeout", "--kill-after=5", str(timeout_secs)] + cmd,
        capture_output=True,
        text=True,
        env=env,
    )

def execute_one(item):
    idx, path = item
    is_xfail, pattern = expected_error_for(path)
    if is_xfail and pattern == "__MISSING_MARKER__":
        return (path, "MISSING_REJECT_MARKER", "file under reject/ lacks expect-reject/expect-check-error marker")
    if is_xfail:
        proc = run_with_timeout([compiler, "check", path])
        out = (proc.stdout + "\n" + proc.stderr).strip()
        if proc.returncode in (124, 137):
            return (path, "TIMEOUT", f"check exceeded {timeout_secs}s timeout")
        if proc.returncode == 0:
            return (path, "UNEXPECTED_PASS", f"expected failure ({pattern!r}), but check exited 0")
        if pattern and pattern not in out:
            return (path, "WRONG_ERROR", f"expected error containing {pattern!r}, got: {out[:200]}")
        return (path, "EXPECTED_FAIL", pattern)

    try:
        src = open(path, encoding="utf-8", errors="replace").read()
    except OSError as exc:
        return (path, "IO_ERROR", str(exc))

    if not main_re.search(src):
        proc = run_with_timeout([compiler, "check", path])
        out = (proc.stdout + "\n" + proc.stderr).strip()
        if proc.returncode in (124, 137):
            return (path, "TIMEOUT", f"check exceeded {timeout_secs}s timeout")
        if proc.returncode != 0:
            return (path, "CHECK_FAIL", out[:240])
        return (path, "CHECKED_ONLY", "")

    obj_path = os.path.join(work_dir, f"t_{idx}.o")
    bin_path = os.path.join(work_dir, f"t_{idx}.bin")
    try:
        p_emit = run_with_timeout([compiler, "emit-obj", path, obj_path])
        if p_emit.returncode in (124, 137):
            return (path, "TIMEOUT", f"emit-obj exceeded {timeout_secs}s timeout")
        if p_emit.returncode != 0:
            out = (p_emit.stdout + "\n" + p_emit.stderr).strip()
            return (path, "EMIT_FAIL", out[:240])

        link_cmd = [cc_bin, "-O2", "-no-pie", "-fno-strict-aliasing", main_shim_o, rt_shim_o]
        if tty_bridge_o:
            link_cmd.append(tty_bridge_o)
        link_cmd.extend([obj_path, "-o", bin_path])
        p_link = run_with_timeout(link_cmd)
        if p_link.returncode in (124, 137):
            return (path, "TIMEOUT", f"link exceeded {timeout_secs}s timeout")
        if p_link.returncode != 0:
            out = (p_link.stdout + "\n" + p_link.stderr).strip()
            return (path, "LINK_FAIL", out[:240])

        p_run = run_with_timeout([bin_path])
        if p_run.returncode in (124, 137):
            return (path, "TIMEOUT", f"run exceeded {timeout_secs}s timeout")
        if p_run.returncode != 0:
            out = (p_run.stdout + "\n" + p_run.stderr).strip()
            return (path, "RUN_FAIL", f"exit={p_run.returncode} {out[:200]}".strip())

        if strict_run:
            s_env = dict(os.environ, ZED_S1_VERIFY_LIVE_ZERO="1", ZED_RT_STRICT="1")
            p_str = run_with_timeout([bin_path], env=s_env)
            if p_str.returncode in (124, 137):
                return (path, "TIMEOUT", f"strict run exceeded {timeout_secs}s timeout")
            if p_str.returncode != 0:
                out = (p_str.stdout + "\n" + p_str.stderr).strip()
                return (path, "STRICT_RUN_FAIL", f"exit={p_str.returncode} {out[:200]}".strip())

        return (path, "PASS", "")
    finally:
        for p in (obj_path, bin_path):
            try:
                if os.path.exists(p):
                    os.unlink(p)
            except OSError:
                pass

counts = {
    "PASS": 0,
    "CHECKED_ONLY": 0,
    "EXPECTED_FAIL": 0,
    "TIMEOUT": 0,
    "FAILED": 0,
}
failures = []
with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as ex:
    for path, status, detail in ex.map(execute_one, enumerate(files)):
        if status == "PASS":
            counts["PASS"] += 1
        elif status == "CHECKED_ONLY":
            counts["CHECKED_ONLY"] += 1
            print(f"checked only: {path}")
        elif status == "EXPECTED_FAIL":
            counts["EXPECTED_FAIL"] += 1
        elif status == "TIMEOUT":
            counts["TIMEOUT"] += 1
            failures.append((path, status, detail))
        else:
            counts["FAILED"] += 1
            failures.append((path, status, detail))

for path, status, detail in failures[:50]:
    print(f"FAIL [{status}] {path}: {detail}", file=sys.stderr)
if len(failures) > 50:
    print(f"... and {len(failures) - 50} more failures", file=sys.stderr)

print(
    f"RUN_TESTS_SUMMARY: total={len(files)} passed={counts['PASS']} "
    f"checked_only={counts['CHECKED_ONLY']} expected_fail={counts['EXPECTED_FAIL']} "
    f"failed={counts['FAILED']} timed_out={counts['TIMEOUT']}"
)
if failures:
    sys.exit(1)
PY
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
imp_re = re.compile(r'(?m)^\s*import\s+([a-zA-Z0-9_.]+)')
while queue:
    p = queue.pop(0)
    if p in seen:
        continue
    seen.add(p)
    pkg_dir = os.path.dirname(os.path.relpath(p, sh_root)).replace(os.sep, ".")
    with open(p, encoding="utf-8", errors="replace") as fh:
        txt = fh.read()
    for m in imp_re.finditer(txt):
        parts = m.group(1).split(".")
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
for f in files:
    txt = open(f, encoding="utf-8", errors="replace").read()
    m = re.search(r'(?m)^main\s*\([^)]*\)\s*->\s*int\b', txt)
    if not m:
        continue
    rest = txt[m.start():]
    m2 = re.search(r'\n(?=[a-zA-Z_][a-zA-Z0-9_]*\s*\(|///|//!|local |struct |type |const |@)', rest[1:])
    body = rest[:m2.start() + 1] if m2 else rest
    norm = re.sub(r'//[^\n]*', '', body)
    norm = re.sub(r'\s+', ' ', norm).strip()
    if re.search(r'(?:then|\{)\s*[1-9]\d*\s*(?:\}\s*)?else\s*\{?\s*0\b', norm) and '!' not in norm:
        nonzero_success.append(f)

    max_code = 0
    # 1. Check summed / bitmasked failure codes.
    is_sum = (
        ('bitOr(' in norm)
        or bool(re.search(r'[a-zA-Z]\d+\s*\+\s*[a-zA-Z]\d+', norm))
        or ('} + if ' in norm)
        or ('else { r' in norm)
        or bool(re.search(r'm\d+\s*\+\s*if ', norm))
    )
    if is_sum:
        weights = [
            int(x)
            for x in re.findall(r'else\s*\{?\s*(?:[a-zA-Z0-9_]+\s*\+\s*)?(\d+)\s*\}?', norm)
            if int(x) > 0
        ]
        if weights:
            max_code = max(max_code, sum(weights))

    # 2. Check any direct branch returning a literal exit code > 125 (e.g. `{ 128 }` or `else { 255 }`).
    branch_lits = [
        int(x)
        for grp in re.findall(
            r'(?:then|\{|else\s*\{?)\s*(\d+)\s*\}|else\s+(\d+)\b',
            norm,
        )
        for x in grp
        if x
    ]
    if branch_lits:
        max_code = max(max_code, max(branch_lits))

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

  # 3. Missing --compiler must fail closed (B12: never default to /tmp/stage2_latest).
  if bash "$SCRIPT_DIR/check_all_test_suites.sh" --check-only --file "$REPO_ROOT/zed/lib/codec/tests/msgpack_tests.zed" >/dev/null 2>&1; then
    die "self-test failed: --check-only without --compiler did not fail closed"
  fi
  if bash "$SCRIPT_DIR/check_all_test_suites.sh" --run-tests --file "$REPO_ROOT/zed/lib/codec/tests/msgpack_tests.zed" >/dev/null 2>&1; then
    die "self-test failed: --run-tests without --compiler did not fail closed"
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
  cat > "$ec_good/tests/good_idx_tests.zed" <<'EOF'
main() -> int {
    if !t0() { 1 } else if !t1() { 2 } else { 0 }
}
EOF
  if bash "$SCRIPT_DIR/check_all_test_suites.sh" --check-exit-codes --exit-codes-dir "$ec_bad" >/dev/null 2>&1; then
    die "self-test failed: --check-exit-codes did not fail closed on >125 exit codes"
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

  # 7. --run-tests real link+run pass, fail detection, and checked-only reporting (B11).
  local mock_cc="$TMP_DIR/mock_compiler.sh"
  cat > "$mock_cc" <<EOF
#!/usr/bin/env bash
set -euo pipefail
cmd="\$1"; shift
if [ "\$cmd" = "check" ]; then
  exit 0
elif [ "\$cmd" = "emit-obj" ]; then
  src="\$1"; out="\$2"
  rc=0
  if grep -q 'RETURN_FAIL' "\$src"; then rc=7; fi
  tmpc="\${out}.c"
  printf '#include <stdint.h>\nint64_t zed_main(int64_t m) { (void)m; return %d; }\n' "\$rc" > "\$tmpc"
  "$cc_bin" -O2 -c "\$tmpc" -o "\$out"
  rm -f "\$tmpc"
  exit 0
fi
exit 2
EOF
  chmod +x "$mock_cc"
  local rt_pass="$TMP_DIR/rt_pass.zed"
  local rt_fail="$TMP_DIR/rt_fail.zed"
  local rt_nomain="$TMP_DIR/rt_nomain.zed"
  printf 'PortCaps = [];\nmain() -> int = 0;\n' > "$rt_pass"
  printf 'PortCaps = [];\n// RETURN_FAIL\nmain() -> int = 7;\n' > "$rt_fail"
  printf 'PortCaps = [];\nhelper() -> int = 42;\n' > "$rt_nomain"

  local run_ok_out=""
  run_ok_out="$(bash "$SCRIPT_DIR/check_all_test_suites.sh" --run-tests --compiler "$mock_cc" --cc "$cc_bin" --timeout 30 --file "$rt_pass" --file "$rt_nomain")"
  printf '%s\n' "$run_ok_out" | grep -q "checked only: $rt_nomain" || die "self-test failed: --run-tests did not report checked only for no-main file: $run_ok_out"
  printf '%s\n' "$run_ok_out" | grep -q "passed=1 checked_only=1" || die "self-test failed: unexpected --run-tests summary: $run_ok_out"
  if bash "$SCRIPT_DIR/check_all_test_suites.sh" --run-tests --compiler "$mock_cc" --cc "$cc_bin" --timeout 30 --file "$rt_fail" >/dev/null 2>&1; then
    die "self-test failed: --run-tests did not fail closed on nonzero test exit code"
  fi

  echo "FAIL_CLOSED_SELF_TEST_OK (grep -Fx + empty/missing dir + explicit --compiler + --timeout + fail-closed exit-codes/reachability + --run-tests verified)"
}

if [ $# -eq 0 ]; then
  MODE_LIST_COUNTS=1
fi

while [ $# -gt 0 ]; do
  case "$1" in
    --list-counts) MODE_LIST_COUNTS=1; shift ;;
    --check-only) MODE_CHECK_ONLY=1; shift ;;
    --run-tests) MODE_RUN_TESTS=1; shift ;;
    --strict) MODE_STRICT_RUN=1; shift ;;
    --suite)
      [ $# -ge 2 ] || die "--suite requires an argument"
      SUITE_FILTER="$2"
      shift 2
      ;;
    --file)
      [ $# -ge 2 ] || die "--file requires an argument"
      EXPLICIT_FILES+=("$2")
      shift 2
      ;;
    --compiler)
      [ $# -ge 2 ] || die "--compiler requires an argument"
      COMPILER="$2"
      shift 2
      ;;
    --timeout)
      [ $# -ge 2 ] || die "--timeout requires an argument"
      validate_positive_int "--timeout" "$2"
      TIMEOUT_SECS="$2"
      shift 2
      ;;
    --cc)
      [ $# -ge 2 ] || die "--cc requires an argument"
      CC_BIN="$2"
      shift 2
      ;;
    --expected-fail-manifest)
      [ $# -ge 2 ] || die "--expected-fail-manifest requires an argument"
      EXPECTED_FAIL_MANIFEST="$2"
      shift 2
      ;;
    --jobs)
      [ $# -ge 2 ] || die "--jobs requires an argument"
      validate_positive_int "--jobs" "$2"
      JOBS="$2"
      shift 2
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

[ "$MODE_SELF_TEST" -eq 1 ] && run_self_test
[ "$MODE_LIST_COUNTS" -eq 1 ] && run_list_counts
[ "$MODE_CHECK_ONLY" -eq 1 ] && run_check_only
[ "$MODE_RUN_TESTS" -eq 1 ] && run_native_tests
[ "$MODE_CHECK_REACHABILITY" -eq 1 ] && run_check_reachability
[ "$MODE_CHECK_EXIT_CODES" -eq 1 ] && run_check_exit_codes
exit 0
