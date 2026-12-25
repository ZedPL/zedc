#!/usr/bin/env bash
# Fail-closed full test-suite discovery, corpus check, exact-match verification,
# and stage1_driver reachability audit script (closes CLAUDE_AUDIT.md B2 & B6).
set -euo pipefail

SCRIPT_DIR="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd -- "$SCRIPT_DIR/.." && pwd)"

COMPILER="${ZEDC_BIN:-/tmp/stage2_latest}"
MODE_LIST_COUNTS=0
MODE_CHECK_ONLY=0
MODE_CHECK_REACHABILITY=0
MODE_STRICT_REACHABILITY=0
MODE_CHECK_EXIT_CODES=0
MODE_VERIFY_FAIL_CLOSED=0
SUITE_FILTER="all"
EXPECTED_FAIL_MANIFEST=""
JOBS="${JOBS:-8}"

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

Fail-closed full test-suite discovery and check runner (CLAUDE_AUDIT.md B2 & B6).
Discovers EVERY test file via pattern matching under:
  - zed/tests/ (all subdirectories, including port_rust_suites/ and reject/)
  - zed/selfhost/**/tests/
  - zed/backend/**/tests/
  - zed/lib/**/tests/ (+ top-level/package *_test.zed / tests.zed under zed/lib/)
  - zed/corpus/examples/ (or zed/corpus/ when examples live directly under zed/corpus/)

Fails closed if ANY expected suite root or discovered test directory is missing
or contains 0 .zed files.

Options:
  --list-counts                Print exact .zed file counts per suite directory
  --check-only                 Run <compiler> check over discovered suites + corpus
  --suite <list>               Comma-separated filter for --check-only:
                               all (default), tests, selfhost, backend, lib, corpus
  --compiler <path>            Compiler binary for --check-only (default: /tmp/stage2_latest)
  --expected-fail-manifest <f> Optional manifest of "<relpath> <pattern>" expected-fail entries
  --jobs <N>                   Parallel worker count for --check-only (default: 8)
  --check-reachability         Report import reachability of non-test stage1_driver/*.zed
  --strict-reachability        Exit non-zero if any non-test stage1_driver/*.zed is unreachable
  --check-exit-codes           Audit zed/lib test main() exit codes (0 pass, 1..125 fail)
  --verify-fail-closed         Run fail-closed self-tests (missing/empty dir + exact grep -Fx)
  -h, --help                   Show this help text
EOF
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
    # Skip pure container dirs that only hold subdirectories (e.g. zed/tests/port_rust_suites)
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
  [ -x "$COMPILER" ] || die "compiler binary not found or not executable: $COMPILER"
  cd "$REPO_ROOT"

  local -a suites=()
  if [ "$SUITE_FILTER" = "all" ]; then
    suites=(tests selfhost backend lib corpus)
  else
    IFS=',' read -r -a suites <<< "$SUITE_FILTER"
  fi
  [ "${#suites[@]}" -gt 0 ] || die "no suites selected for --check-only"

  TMP_DIR="$(mktemp -d "${TMPDIR:-/tmp}/check_all_test_suites.XXXXXX")"
  local file_list="$TMP_DIR/files.txt"
  : > "$file_list"

  local s count
  for s in "${suites[@]}"; do
    local sub_list="$TMP_DIR/suite_${s}.txt"
    discover_suite_files "$s" > "$sub_list"
    count="$(wc -l < "$sub_list" | tr -d '[:space:]')"
    [ "$count" -gt 0 ] || die "fail-closed: suite '${s}' discovered 0 files"
    printf '[discover] suite=%s files=%d\n' "$s" "$count"
    cat "$sub_list" >> "$file_list"
  done

  python3 - "$COMPILER" "$file_list" "$EXPECTED_FAIL_MANIFEST" "$JOBS" <<'PY'
import concurrent.futures
import os
import re
import subprocess
import sys

compiler, file_list_path, manifest_path, jobs_str = sys.argv[1:5]
jobs = max(1, int(jobs_str))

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
    proc = subprocess.run([compiler, "check", path], capture_output=True, text=True)
    out = (proc.stdout + "\n" + proc.stderr).strip()
    if is_xfail:
        if proc.returncode == 0:
            return (path, "UNEXPECTED_PASS", f"expected failure ({pattern!r}), but check exited 0")
        if pattern and pattern not in out:
            return (path, "WRONG_ERROR", f"expected error containing {pattern!r}, got: {out[:200]}")
        return (path, "EXPECTED_FAIL", pattern)
    if proc.returncode != 0:
        return (path, "UNEXPECTED_FAIL", out[:240])
    return (path, "PASS", "")

counts = {"PASS": 0, "EXPECTED_FAIL": 0, "UNEXPECTED_FAIL": 0, "UNEXPECTED_PASS": 0, "WRONG_ERROR": 0, "MISSING_REJECT_MARKER": 0}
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
    f"missing_marker={counts['MISSING_REJECT_MARKER']}"
)
if failures:
    sys.exit(1)
PY
}

run_check_reachability() {
  cd "$REPO_ROOT"
  [ -d "zed/selfhost/stage1_driver" ] || die "missing directory: zed/selfhost/stage1_driver"
  python3 - "$MODE_STRICT_REACHABILITY" <<'PY'
import glob
import os
import re
import sys

strict = sys.argv[1] == "1"
all_selfhost = sorted(glob.glob("zed/selfhost/**/*.zed", recursive=True))
s1_files = sorted(glob.glob("zed/selfhost/stage1_driver/*.zed"))
if not s1_files:
    print("ERROR: 0 files found in zed/selfhost/stage1_driver/", file=sys.stderr)
    sys.exit(1)

mod_map = {}
for p in all_selfhost:
    rel = os.path.relpath(p, "zed/selfhost")
    mod = rel[:-4].replace(os.sep, ".")
    mod_map[mod] = p

roots = [
    "zed/selfhost/zedc_full/boot_main.zed",
    "zed/selfhost/stage1_driver/main.zed",
    "zed/selfhost/stage1_driver/wasi_main.zed",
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
    pkg_dir = os.path.dirname(os.path.relpath(p, "zed/selfhost")).replace(os.sep, ".")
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

non_test = [p for p in s1_files if not re.search(r'(?:_test|_tests)\.zed$', p)]
reachable = [p for p in non_test if p in seen]
unreachable = [p for p in non_test if p not in seen]

print(
    f"STAGE1_DRIVER_REACHABILITY: total_non_test={len(non_test)} "
    f"reachable={len(reachable)} unreachable={len(unreachable)}"
)
for u in unreachable:
    print(f"  UNREACHABLE: {u}")

if strict and unreachable:
    sys.exit(1)
PY
}

run_check_exit_codes() {
  cd "$REPO_ROOT"
  python3 - <<'PY'
import glob
import re
import sys

files = sorted(set(
    glob.glob("zed/lib/**/tests/*.zed", recursive=True)
    + glob.glob("zed/lib/**/*_test.zed", recursive=True)
    + glob.glob("zed/lib/**/tests.zed", recursive=True)
    + glob.glob("zed/lib/**/*_parity.zed", recursive=True)
))
if not files:
    print("ERROR: 0 zed/lib test files found", file=sys.stderr)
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
    is_sum = ('bitOr(' in norm) or bool(re.search(r'[a-zA-Z]\d+\s*\+\s*[a-zA-Z]\d+', norm)) or ('} + if ' in norm) or ('else { r' in norm) or bool(re.search(r'm\d+\s*\+\s*if ', norm))
    if is_sum:
        weights = [int(x) for x in re.findall(r'else\s*\{?\s*(?:[a-zA-Z0-9_]+\s*\+\s*)?(\d+)\s*\}?', norm) if int(x) > 0]
        if weights and sum(weights) > 125:
            gt_125_fail.append((f, sum(weights)))

print(
    f"LIB_EXIT_CODE_AUDIT: scanned={len(files)} "
    f"nonzero_on_success={len(nonzero_success)} fail_code_gt_125={len(gt_125_fail)}"
)
for f in nonzero_success:
    print(f"  NONZERO_ON_SUCCESS: {f}")
for f, mx in gt_125_fail:
    print(f"  FAIL_CODE_GT_125 (max={mx}): {f}")
if nonzero_success:
    sys.exit(1)
PY
}

run_verify_fail_closed() {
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

  echo "FAIL_CLOSED_SELF_TEST_OK (grep -Fx exact match + empty/missing directory rejection verified)"
}

if [ $# -eq 0 ]; then
  MODE_LIST_COUNTS=1
fi

while [ $# -gt 0 ]; do
  case "$1" in
    --list-counts) MODE_LIST_COUNTS=1; shift ;;
    --check-only) MODE_CHECK_ONLY=1; shift ;;
    --suite)
      [ $# -ge 2 ] || die "--suite requires an argument"
      SUITE_FILTER="$2"
      shift 2
      ;;
    --compiler)
      [ $# -ge 2 ] || die "--compiler requires an argument"
      COMPILER="$2"
      shift 2
      ;;
    --expected-fail-manifest)
      [ $# -ge 2 ] || die "--expected-fail-manifest requires an argument"
      EXPECTED_FAIL_MANIFEST="$2"
      shift 2
      ;;
    --jobs)
      [ $# -ge 2 ] || die "--jobs requires an argument"
      JOBS="$2"
      shift 2
      ;;
    --check-reachability) MODE_CHECK_REACHABILITY=1; shift ;;
    --strict-reachability)
      MODE_CHECK_REACHABILITY=1
      MODE_STRICT_REACHABILITY=1
      shift
      ;;
    --check-exit-codes) MODE_CHECK_EXIT_CODES=1; shift ;;
    --verify-fail-closed) MODE_VERIFY_FAIL_CLOSED=1; shift ;;
    -h|--help) usage; exit 0 ;;
    *) die "unknown argument: $1 (use --help)" ;;
  esac
done

[ "$MODE_VERIFY_FAIL_CLOSED" -eq 1 ] && run_verify_fail_closed
[ "$MODE_LIST_COUNTS" -eq 1 ] && run_list_counts
[ "$MODE_CHECK_ONLY" -eq 1 ] && run_check_only
[ "$MODE_CHECK_REACHABILITY" -eq 1 ] && run_check_reachability
[ "$MODE_CHECK_EXIT_CODES" -eq 1 ] && run_check_exit_codes
exit 0
