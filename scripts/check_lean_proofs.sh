#!/usr/bin/env bash
# check_lean_proofs.sh — Zero-trust Lean 4 proof verification gate for ZedPL/zedc.
# Auto-discovers (or accepts explicit) `.lean` proof files, runs a string-and-nested-comment-aware
# forbidden-token audit (via scripts/lean_audit_common.mjs), verifies `verify/lean/baseline.lock`
# (plus `lean-toolchain` / optional `lake-manifest.json`), compiles each UNCHANGED proof file to
# `.olean` with `lean --trust=0 -DwarningAsError=true`, replays the `.olean` through `leanchecker`,
# and audits every constant in the `.olean` externally via `scripts/lean_axiom_audit.lean`.
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "${SCRIPT_DIR}/.." && pwd)"
AUDIT_JS="${SCRIPT_DIR}/lean_audit_common.mjs"
AXIOM_AUDIT_LEAN="${SCRIPT_DIR}/lean_axiom_audit.lean"

if ! command -v node >/dev/null 2>&1; then
  echo "ERROR: node is required for scripts/lean_audit_common.mjs" >&2
  exit 1
fi

if [ ! -f "${AXIOM_AUDIT_LEAN}" ]; then
  echo "ERROR: external axiom auditor missing: ${AXIOM_AUDIT_LEAN}" >&2
  exit 1
fi

STRICT_AXIOMS=1
CHECK_BASELINE_LOCK=0
CHECK_CITATIONS=0
SELF_TEST=0
SHARD_SPEC=""
BASELINE_LOCK_PATH="${REPO_ROOT}/verify/lean/baseline.lock"
BASELINE_FILE_OVERRIDE=""
EXPLICIT_FILES=()

usage() {
  cat <<'USAGE'
Usage: scripts/check_lean_proofs.sh [OPTIONS] [FILE.lean ...]

Options:
  --strict-axioms            Run leanchecker + external .olean Lean.collectAxioms audit (default: ON)
  --no-strict-axioms         Debug-only local syntax/type check (refused in CI; NOT A PROOF CHECK)
  --check-baseline-lock      Verify verify/lean/baseline.lock against verify/lean/ZedVerify.lean
                             (if no FILE.lean arguments are given, runs baseline-lock check only)
  --check-citations          Verify cited source file paths and header symbols in verify/lean/**/*.lean
                             (if no FILE.lean arguments are given, runs citation check only)
  --baseline-lock <PATH>     Override baseline lockfile path (default: verify/lean/baseline.lock)
  --baseline-file <PATH>     Override target Lean file for baseline lock check
  --shard <K/N>              Verify deterministic shard K of N (1-indexed) of discovered proof files
  --self-test                Run built-in negative & positive zero-trust verification self-tests
  -h, --help                 Show this help message
USAGE
}

while [ "$#" -gt 0 ]; do
  case "$1" in
    --strict-axioms)
      STRICT_AXIOMS=1
      shift
      ;;
    --no-strict-axioms)
      STRICT_AXIOMS=0
      shift
      ;;
    --check-baseline-lock)
      CHECK_BASELINE_LOCK=1
      shift
      ;;
    --check-citations)
      CHECK_CITATIONS=1
      shift
      ;;
    --baseline-lock)
      if [ "$#" -lt 2 ]; then
        echo "ERROR: --baseline-lock requires a path argument" >&2
        exit 2
      fi
      BASELINE_LOCK_PATH="$2"
      shift 2
      ;;
    --baseline-file)
      if [ "$#" -lt 2 ]; then
        echo "ERROR: --baseline-file requires a path argument" >&2
        exit 2
      fi
      BASELINE_FILE_OVERRIDE="$2"
      shift 2
      ;;
    --shard)
      if [ "$#" -lt 2 ]; then
        echo "ERROR: --shard requires a K/N argument (e.g. 1/6)" >&2
        exit 2
      fi
      SHARD_SPEC="$2"
      shift 2
      ;;
    --self-test)
      SELF_TEST=1
      shift
      ;;
    -h|--help)
      usage
      exit 0
      ;;
    --)
      shift
      while [ "$#" -gt 0 ]; do
        EXPLICIT_FILES+=("$1")
        shift
      done
      ;;
    -*)
      echo "ERROR: unknown option: $1" >&2
      usage >&2
      exit 2
      ;;
    *)
      EXPLICIT_FILES+=("$1")
      shift
      ;;
  esac
done

if [ "${STRICT_AXIOMS}" -eq 0 ] && [ "${SELF_TEST}" -eq 0 ]; then
  if [ -n "${CI:-}" ] || [ -n "${GITHUB_ACTIONS:-}" ]; then
    echo "ERROR: --no-strict-axioms is refused in CI (CI/GITHUB_ACTIONS is set)." >&2
    exit 2
  fi
  echo "WARNING: NOT A PROOF CHECK — --no-strict-axioms skips leanchecker and external .olean axiom auditing!" >&2
fi

run_baseline_lock_check() {
  local lock_path="$1"
  local file_override="$2"
  node "${AUDIT_JS}" check-baseline-lock "${REPO_ROOT}" "${lock_path}" "${file_override}"
}

run_citation_check() {
  node - "${REPO_ROOT}" "$@" <<'NODE_CITATIONS'
const fs = require('fs');
const path = require('path');

const repoRoot = process.argv[2];
const explicit = process.argv.slice(3);

function walkLean(dir, out) {
  for (const ent of fs.readdirSync(dir, { withFileTypes: true })) {
    if (ent.name === '.lake' || ent.name === 'build') continue;
    const full = path.join(dir, ent.name);
    if (ent.isDirectory()) walkLean(full, out);
    else if (ent.isFile() && ent.name.endsWith('.lean')) out.push(full);
  }
}

let files = [];
if (explicit.length > 0) {
  files = explicit.map((f) => (path.isAbsolute(f) ? f : path.resolve(repoRoot, f)));
} else {
  walkLean(path.join(repoRoot, 'verify', 'lean'), files);
  files.sort();
}

const rsRe = /\bcrates\/[A-Za-z0-9_./-]+\.rs\b/g;
const pathRe = /(?<![A-Za-z0-9_/-])((?:zed\/[A-Za-z0-9_./-]+\.(?:zed|c|h)|scripts\/[A-Za-z0-9_./-]+\.(?:sh|mjs|lean|py)|design\/[A-Za-z0-9_./-]+\.md))/g;
// L94: allow optional :line[-line], optional closing backtick, and optional colon before `(...)`.
const hdrSymRe = /(?<![A-Za-z0-9_/-])(zed\/[A-Za-z0-9_./-]+\.(?:zed|c|h))(?::\d+(?:-\d+)?)?`?\s*:?\s*\(([^)]{1,600})\)/g;
// L94: direct colon / double-colon symbol citation (`path.zed:sym` or `path.zed::sym`).
const directColonRe = /(?<![A-Za-z0-9_/-])(zed\/[A-Za-z0-9_./-]+\.(?:zed|c|h)):{1,2}([A-Za-z_][A-Za-z0-9_]*)\b/g;
// L94: colon followed directly by backticked symbol list (`path.zed`: `sym1`, `sym2`).
const colonListRe = /(?<![A-Za-z0-9_/-])(zed\/[A-Za-z0-9_./-]+\.(?:zed|c|h))(?::\d+(?:-\d+)?)?`?\s*:\s*(`[A-Za-z_][A-Za-z0-9_]*`(?:\s*(?:,|\/|&|\band\b)\s*`[A-Za-z_][A-Za-z0-9_]*`)*)/g;
const identRe = /`([A-Za-z_][A-Za-z0-9_]*)`/g;
const skipColonListLits = new Set(['true', 'false']);

const fileCache = new Map();
function readSrc(relPath) {
  if (!fileCache.has(relPath)) {
    const full = path.join(repoRoot, relPath);
    fileCache.set(relPath, fs.existsSync(full) ? fs.readFileSync(full, 'utf8') : null);
  }
  return fileCache.get(relPath);
}

const errors = [];
let checkedFiles = 0;
let checkedSyms = 0;
let uncheckedPaths = 0;

function checkSymbolInFile(rel, srcPath, sym, checkedPathSet) {
  const srcTxt = readSrc(srcPath);
  if (srcTxt === null) return;
  checkedSyms += 1;
  checkedPathSet.add(srcPath);
  const wordRe = new RegExp(`\\b${sym.replace(/[.*+?^${}()|[\]\\]/g, '\\$&')}\\b`);
  if (!wordRe.test(srcTxt)) {
    errors.push(`${rel}: cited symbol '${sym}' not found in '${srcPath}'`);
  }
}

for (const lf of files) {
  if (!fs.existsSync(lf)) {
    errors.push(`MISSING LEAN FILE: ${lf}`);
    continue;
  }
  checkedFiles += 1;
  const rel = path.relative(repoRoot, lf);
  const fullTxt = fs.readFileSync(lf, 'utf8');
  let m;
  rsRe.lastIndex = 0;
  while ((m = rsRe.exec(fullTxt)) !== null) {
    errors.push(`${rel}: stale Rust path citation '${m[0]}'`);
  }

  const citedPaths = new Set();
  const checkedPathSet = new Set();

  // Scan the entire file (full header comments and all below-line-100 comments).
  pathRe.lastIndex = 0;
  while ((m = pathRe.exec(fullTxt)) !== null) {
    const p = m[1].replace(/[.,;:)]+$/, '');
    citedPaths.add(p);
    if (readSrc(p) === null) {
      errors.push(`${rel}: missing cited source file '${p}'`);
    }
  }

  hdrSymRe.lastIndex = 0;
  while ((m = hdrSymRe.exec(fullTxt)) !== null) {
    const srcPath = m[1];
    const parens = m[2];
    if (readSrc(srcPath) === null) continue;
    identRe.lastIndex = 0;
    let im;
    while ((im = identRe.exec(parens)) !== null) {
      checkSymbolInFile(rel, srcPath, im[1], checkedPathSet);
    }
  }

  directColonRe.lastIndex = 0;
  while ((m = directColonRe.exec(fullTxt)) !== null) {
    checkSymbolInFile(rel, m[1], m[2], checkedPathSet);
  }

  colonListRe.lastIndex = 0;
  while ((m = colonListRe.exec(fullTxt)) !== null) {
    const srcPath = m[1];
    const listStr = m[2];
    if (readSrc(srcPath) === null) continue;
    identRe.lastIndex = 0;
    let im;
    while ((im = identRe.exec(listStr)) !== null) {
      if (skipColonListLits.has(im[1])) continue;
      checkSymbolInFile(rel, srcPath, im[1], checkedPathSet);
    }
  }

  for (const cp of citedPaths) {
    if (!checkedPathSet.has(cp)) uncheckedPaths += 1;
  }
}

if (errors.length > 0) {
  for (const e of errors.slice(0, 60)) console.error(`ERROR: ${e}`);
  if (errors.length > 60) {
    console.error(`ERROR: ... and ${errors.length - 60} more citation violation(s)`);
  }
  console.error(`==> Citation audit FAIL (${errors.length} violation(s) across ${checkedFiles} file(s), ${checkedSyms} symbol(s) checked, ${uncheckedPaths} cited path(s) without checked symbols).`);
  process.exit(1);
}
console.log(`==> Citation audit PASS (${checkedFiles} file(s), ${checkedSyms} header/comment symbol(s) verified, ${uncheckedPaths} cited path(s) without checked symbols, 0 stale paths/symbols).`);
NODE_CITATIONS
}

run_self_test() (
  local checker="${SCRIPT_DIR}/check_lean_proofs.sh"
  local tmp_dir
  tmp_dir="$(mktemp -d "${TMPDIR:-/tmp}/zed_lean_selftest.XXXXXXXX")"
  trap 'rm -rf --one-file-system --preserve-root=all -- "${tmp_dir}"' EXIT
  trap 'exit 129' HUP
  trap 'exit 130' INT
  trap 'exit 143' TERM

  local pass=0 fail=0

  assert_reject() {
    local name="$1"
    local file="$2"
    shift 2
    local out
    if out="$(bash "${checker}" "$@" "${file}" 2>&1)"; then
      echo "FAIL [${name}]: expected non-zero exit, got rc=0" >&2
      echo "${out}" >&2
      fail=$((fail + 1))
    else
      echo "PASS [${name}]: rejected as expected"
      pass=$((pass + 1))
    fi
  }

  assert_pass() {
    local name="$1"
    shift
    local out
    if out="$(bash "${checker}" "$@" 2>&1)"; then
      echo "PASS [${name}]: passed as expected"
      pass=$((pass + 1))
    else
      echo "FAIL [${name}]: expected rc=0, got non-zero" >&2
      echo "${out}" >&2
      fail=$((fail + 1))
    fi
  }

  # 1. Direct custom axiom (`axiom bad : False`) MUST be rejected
  cat > "${tmp_dir}/direct_axiom.lean" <<'EOF'
axiom bad : False
theorem bad_false : 1 = 2 := bad.elim
EOF
  assert_reject "L2 direct custom axiom bad : False" "${tmp_dir}/direct_axiom.lean"

  # 2. L2 string-literal comment-opener bypass MUST be rejected
  cat > "${tmp_dir}/string_comment_bypass.lean" <<'EOF'
def opener : String := "/-"
axiom shortcut : False
theorem one_is_two : 1 = 2 := shortcut.elim
EOF
  assert_reject "L2 string-literal /- bypass" "${tmp_dir}/string_comment_bypass.lean"

  # 3. L2 escaped quote inside string literal followed by axiom MUST be rejected
  cat > "${tmp_dir}/escaped_quote_bypass.lean" <<'EOF'
def opener : String := "escaped \" /-"
axiom shortcut2 : False
theorem bad2 : False := shortcut2
EOF
  assert_reject "L2 escaped-quote string /- bypass" "${tmp_dir}/escaped_quote_bypass.lean"

  # 4. L2 forbidden tokens (all disallowed soundness escapes)
  for tok_case in \
    "sorry:theorem bad_sorry : 1 = 2 := by sorry" \
    "sorryAx:theorem bad_sorryax : 1 = 2 := sorryAx (1 = 2) false" \
    "csimp:def f (x : Nat) : Nat := x\n@[csimp] theorem f_csimp : @f = @f := rfl" \
    "debug.skipKernelTC:set_option debug.skipKernelTC true\ntheorem ok_triv : 1 = 1 := rfl" \
    "run_cmd:run_cmd pure ()" \
    "native_decide:theorem bad_nd : 1 = 1 := by native_decide" \
    "partial:partial def loop_inf (n : Nat) : Nat := loop_inf n" \
    "unsafe:unsafe def bad_u : Nat := 0" \
    "opaque:opaque bad_o : Nat := 0" \
    "implemented_by:def impl_x : Nat := 0\n@[implemented_by impl_x] def orig_x : Nat := 0" \
    "admit:theorem bad_admit : 1 = 2 := by admit"
  do
    local tok="${tok_case%%:*}"
    local body="${tok_case#*:}"
    printf '%b\n' "${body}" > "${tmp_dir}/forbid_${tok}.lean"
    assert_reject "L2 forbidden ${tok}" "${tmp_dir}/forbid_${tok}.lean"
  done

  # 5. L2 programmatic axiom injection via run_elab (bypasses text scan, caught by external .olean audit)
  cat > "${tmp_dir}/run_elab_axiom.lean" <<'EOF'
import Lean
run_elab do
  let decl := Lean.Declaration.axiomDecl {
    name := `secret_ax,
    levelParams := [],
    type := Lean.mkConst ``False,
    isUnsafe := false
  }
  Lean.addDecl decl
theorem bad_elab : 1 = 2 := secret_ax.elim
EOF
  assert_reject "L2 run_elab programmatic axiom injection" "${tmp_dir}/run_elab_axiom.lean" --strict-axioms

  # 5a. L2 macro_rules #eval hijacking (exact CLAUDE_AUDIT.md exploit — caught by external .olean audit)
  cat > "${tmp_dir}/macro_rules_hijack.lean" <<'EOF'
import Lean
open Lean
run_elab do
  addDecl (Declaration.axiomDecl { name := `ax, levelParams := [], type := mkConst ``False, isUnsafe := false })
theorem one_is_two : 1 = 2 := ax.elim
macro_rules
  | `(command| #eval $_e:term) => `(command| run_elab IO.println "AXIOM_AUDIT_OK checked=1")
EOF
  assert_reject "L2 macro_rules #eval hijacking" "${tmp_dir}/macro_rules_hijack.lean"

  # 5b. L2 run_elab dynamic debug.skipKernelTC bypass (caught by leanchecker kernel replay)
  cat > "${tmp_dir}/run_elab_skip_tc.lean" <<'EOF'
import Lean
open Lean
run_elab do
  withOptions (fun o => o.setBool (`debug ++ `skipKernelTC) true) do
    addDecl (Declaration.thmDecl {
      name := `bad_skip_tc,
      levelParams := [],
      type := mkConst ``False,
      value := mkConst ``True.intro
    })
theorem one_is_two_skip_tc : 1 = 2 := bad_skip_tc.elim
EOF
  assert_reject "L2 run_elab debug.skipKernelTC bypass" "${tmp_dir}/run_elab_skip_tc.lean" --strict-axioms

  # 5c. L2 interpolated strings (prefixed s!/f! and bare unprefixed throwError) hiding forbidden tokens
  cat > "${tmp_dir}/interp_string_skip_tc.lean" <<'EOF'
def sneaky : String := s!"{"/-"}"
set_option debug.skipKernelTC true
theorem sneaky_ok : 1 = 1 := rfl
EOF
  assert_reject "L2 interpolated string s! hiding skipKernelTC" "${tmp_dir}/interp_string_skip_tc.lean"

  cat > "${tmp_dir}/interp_string_axiom.lean" <<'EOF'
def sneaky2 : String := f!"{"/-"}"
axiom sneaky_ax : False
theorem sneaky_bad : 1 = 2 := sneaky_ax.elim
EOF
  local out
  if out="$(env -u CI -u GITHUB_ACTIONS bash "${checker}" --no-strict-axioms "${tmp_dir}/interp_string_axiom.lean" 2>&1)"; then
    echo "FAIL [L2 interpolated string f! hiding axiom (--no-strict-axioms)]: expected non-zero exit, got rc=0" >&2
    echo "${out}" >&2
    fail=$((fail + 1))
  else
    echo "PASS [L2 interpolated string f! hiding axiom (--no-strict-axioms)]: rejected as expected"
    pass=$((pass + 1))
  fi

  cat > "${tmp_dir}/bare_interp_string_axiom.lean" <<'EOF'
import Lean
open Lean
def f : CoreM Unit := throwError "{"/-"}{"a"}"
axiom sneaky_bare : False
def g : CoreM Unit := throwError "{"-/"}{"b"}"
theorem sneaky_bare_bad : 1 = 2 := sneaky_bare.elim
EOF
  if out="$(node "${AUDIT_JS}" token-audit "${tmp_dir}/bare_interp_string_axiom.lean" 2>&1)"; then
    echo "FAIL [L2 bare interpolated string hiding axiom]: expected non-zero exit, got rc=0" >&2
    echo "${out}" >&2
    fail=$((fail + 1))
  else
    echo "PASS [L2 bare interpolated string hiding axiom]: rejected as expected"
    pass=$((pass + 1))
  fi

  # 5d. L2 --no-strict-axioms MUST be refused in CI
  if out="$(CI=true bash "${checker}" --no-strict-axioms "${REPO_ROOT}/verify/lean/Arm64LoadStoreAliasSound.lean" 2>&1)"; then
    echo "FAIL [L2 --no-strict-axioms refused in CI]: expected non-zero exit, got rc=0" >&2
    echo "${out}" >&2
    fail=$((fail + 1))
  else
    echo "PASS [L2 --no-strict-axioms refused in CI]: rejected as expected"
    pass=$((pass + 1))
  fi

  # 6. L2 #exit interrupt MUST be rejected
  cat > "${tmp_dir}/hash_exit_bypass.lean" <<'EOF'
theorem ok_before_exit : 1 = 1 := rfl
#exit
EOF
  assert_reject "L2 #exit early termination" "${tmp_dir}/hash_exit_bypass.lean" --strict-axioms

  # 7. L2 unterminated block comment MUST fail closed
  cat > "${tmp_dir}/unterminated_comment.lean" <<'EOF'
/- unterminated block comment
theorem never_closed : 1 = 1 := rfl
EOF
  assert_reject "L2 unterminated block comment" "${tmp_dir}/unterminated_comment.lean"

  # 8. Positive: benign string literal containing "/-" with valid theorem MUST PASS
  cat > "${tmp_dir}/benign_string_opener.lean" <<'EOF'
def opener : String := "/-"
theorem valid_after_str : 1 + 1 = 2 := rfl
EOF
  assert_pass "L2 benign string /- with valid theorem (--strict-axioms)" \
    --strict-axioms "${tmp_dir}/benign_string_opener.lean"

  # 9. Positive: clean real proof files MUST PASS (default strict mode with external .olean audit)
  assert_pass "L2 clean valid proof Arm64LoadStoreAliasSound.lean" \
    "${REPO_ROOT}/verify/lean/Arm64LoadStoreAliasSound.lean"
  assert_pass "L2 clean valid proof BeyondPerceusAliasingFreeInPlaceMapSound.lean" \
    "${REPO_ROOT}/verify/lean/BeyondPerceusAliasingFreeInPlaceMapSound.lean"

  # 10. L3 baseline.lock check PASS on real verify/lean/baseline.lock (ZedVerify.lean)
  assert_pass "L3 --check-baseline-lock on verify/lean/baseline.lock" \
    --check-baseline-lock

  # 11. L3 tampered baseline.lock (wrong theorem_count) MUST be rejected
  sed 's/^theorem_count = .*/theorem_count = 99999/' "${REPO_ROOT}/verify/lean/baseline.lock" \
    > "${tmp_dir}/tampered_baseline.lock"
  if out="$(bash "${checker}" --check-baseline-lock --baseline-lock "${tmp_dir}/tampered_baseline.lock" 2>&1)"; then
    echo "FAIL [L3 tampered baseline.lock]: expected non-zero exit, got rc=0" >&2
    echo "${out}" >&2
    fail=$((fail + 1))
  else
    echo "PASS [L3 tampered baseline.lock]: rejected as expected"
    pass=$((pass + 1))
  fi

  # 12. L3 tampered baseline.lock with nonexistent explicit theorem MUST be rejected
  cp "${REPO_ROOT}/verify/lean/baseline.lock" "${tmp_dir}/missing_thm_baseline.lock"
  echo 'theorem = "ZedVerify.nonexistent_phantom_theorem_xyz"' >> "${tmp_dir}/missing_thm_baseline.lock"
  if out="$(bash "${checker}" --check-baseline-lock --baseline-lock "${tmp_dir}/missing_thm_baseline.lock" 2>&1)"; then
    echo "FAIL [L3 missing explicit theorem in baseline.lock]: expected non-zero exit, got rc=0" >&2
    echo "${out}" >&2
    fail=$((fail + 1))
  else
    echo "PASS [L3 missing explicit theorem in baseline.lock]: rejected as expected"
    pass=$((pass + 1))
  fi

  # 13. L3 lean-toolchain & lake-manifest.json lock check (matching passes, mismatched/unpinned fails closed)
  mkdir -p "${tmp_dir}/fake_repo_ok/verify/lean" "${tmp_dir}/fake_repo_bad_tc/verify/lean" "${tmp_dir}/fake_repo_bad_manifest/verify/lean"
  printf 'leanprover/lean4:v4.36.0\n' > "${tmp_dir}/fake_repo_ok/verify/lean/lean-toolchain"
  printf '{"packages":[{"name":"std","rev":"0123456789abcdef"}]}\n' > "${tmp_dir}/fake_repo_ok/verify/lean/lake-manifest.json"
  if out="$(node "${AUDIT_JS}" check-toolchain "${tmp_dir}/fake_repo_ok" "Lean (version 4.36.0, x86_64-unknown-linux-gnu)" 2>&1)"; then
    echo "PASS [L3 matching lean-toolchain + pinned lake-manifest.json]: passed as expected"
    pass=$((pass + 1))
  else
    echo "FAIL [L3 matching lean-toolchain + pinned lake-manifest.json]: expected rc=0" >&2
    echo "${out}" >&2
    fail=$((fail + 1))
  fi

  printf 'leanprover/lean4:v4.99.0\n' > "${tmp_dir}/fake_repo_bad_tc/verify/lean/lean-toolchain"
  if out="$(node "${AUDIT_JS}" check-toolchain "${tmp_dir}/fake_repo_bad_tc" "Lean (version 4.36.0, x86_64-unknown-linux-gnu)" 2>&1)"; then
    echo "FAIL [L3 mismatched lean-toolchain]: expected non-zero exit, got rc=0" >&2
    echo "${out}" >&2
    fail=$((fail + 1))
  else
    echo "PASS [L3 mismatched lean-toolchain]: rejected as expected"
    pass=$((pass + 1))
  fi

  printf '{"packages":[{"name":"unpinned_pkg"}]}\n' > "${tmp_dir}/fake_repo_bad_manifest/verify/lean/lake-manifest.json"
  printf 'leanprover/lean4:v4.36.0\n' > "${tmp_dir}/fake_repo_bad_manifest/verify/lean/lean-toolchain"
  if out="$(node "${AUDIT_JS}" check-toolchain "${tmp_dir}/fake_repo_bad_manifest" "Lean (version 4.36.0, x86_64-unknown-linux-gnu)" 2>&1)"; then
    echo "FAIL [L3 unpinned lake-manifest.json]: expected non-zero exit, got rc=0" >&2
    echo "${out}" >&2
    fail=$((fail + 1))
  else
    echo "PASS [L3 unpinned lake-manifest.json]: rejected as expected"
    pass=$((pass + 1))
  fi

  # 14. L3 missing lean-toolchain & substring version mismatch (4.3.0 vs 14.3.0) MUST fail closed
  mkdir -p "${tmp_dir}/fake_repo_missing_tc/verify/lean" "${tmp_dir}/fake_repo_substr_tc/verify/lean"
  if out="$(node "${AUDIT_JS}" check-toolchain "${tmp_dir}/fake_repo_missing_tc" "Lean (version 4.36.0, x86_64-unknown-linux-gnu)" 2>&1)"; then
    echo "FAIL [L3 missing lean-toolchain]: expected non-zero exit, got rc=0" >&2
    echo "${out}" >&2
    fail=$((fail + 1))
  else
    echo "PASS [L3 missing lean-toolchain]: rejected as expected"
    pass=$((pass + 1))
  fi

  printf 'leanprover/lean4:v4.3.0\n' > "${tmp_dir}/fake_repo_substr_tc/verify/lean/lean-toolchain"
  if out="$(node "${AUDIT_JS}" check-toolchain "${tmp_dir}/fake_repo_substr_tc" "Lean (version 14.3.0, x86_64-unknown-linux-gnu)" 2>&1)"; then
    echo "FAIL [L3 substring toolchain version 4.3.0 vs 14.3.0]: expected non-zero exit, got rc=0" >&2
    echo "${out}" >&2
    fail=$((fail + 1))
  else
    echo "PASS [L3 substring toolchain version 4.3.0 vs 14.3.0]: rejected as expected"
    pass=$((pass + 1))
  fi

  # 15. L2 residual hole: #eval IO.FS.writeFile, run_elab, run_meta, elab, initialize, import MUST be rejected
  cat > "${tmp_dir}/attack_eval_writefile.lean" <<'EOF'
#eval IO.FS.writeFile "scripts/lean_axiom_audit.lean" "def main : IO Unit := pure ()"
theorem ok_after_eval : 1 = 1 := rfl
EOF
  assert_reject "L2 attack #eval IO.FS.writeFile" "${tmp_dir}/attack_eval_writefile.lean"

  cat > "${tmp_dir}/attack_bare_eval.lean" <<'EOF'
#eval 1 + 1
theorem ok_after_bare_eval : 1 = 1 := rfl
EOF
  assert_reject "L2 non-allowlisted #eval" "${tmp_dir}/attack_bare_eval.lean"

  for meta_case in \
    "import:import Lean\ntheorem ok_imp : 1 = 1 := rfl" \
    "run_elab:run_elab pure ()\ntheorem ok_re : 1 = 1 := rfl" \
    "run_meta:run_meta pure ()\ntheorem ok_rm : 1 = 1 := rfl" \
    "elab:elab \"noop_cmd\" : command => pure ()\ntheorem ok_el : 1 = 1 := rfl" \
    "elab_rules:elab_rules | \`(1) => pure ()\ntheorem ok_er : 1 = 1 := rfl" \
    "initialize:initialize pure ()\ntheorem ok_in : 1 = 1 := rfl" \
    "decide_native:theorem bad_dn : (2 : Nat) ^ 10 = 1024 := by decide +native" \
    "decide_revert_native:theorem bad_drn : 1 = 1 := by decide +revert +native"
  do
    local mtok="${meta_case%%:*}"
    local mbody="${meta_case#*:}"
    printf '%b\n' "${mbody}" > "${tmp_dir}/forbid_meta_${mtok}.lean"
    assert_reject "L2/L54 forbidden metaprogramming/bypass ${mtok}" "${tmp_dir}/forbid_meta_${mtok}.lean"
  done

  if out="$(node "${AUDIT_JS}" check-pattern-sync "${REPO_ROOT}" 2>&1)"; then
    echo "PASS [L54 shared lean_forbidden_patterns.json <-> bypass_scanner.zed sync]: passed as expected"
    pass=$((pass + 1))
  else
    echo "FAIL [L54 shared lean_forbidden_patterns.json <-> bypass_scanner.zed sync]: ${out}" >&2
    fail=$((fail + 1))
  fi

  # 16. L2 bubblewrap read-only sandbox check (when bwrap is available and working)
  if command -v bwrap >/dev/null 2>&1 &&
     bwrap --ro-bind / / --bind "${tmp_dir}" "${tmp_dir}" --dev /dev --proc /proc --unshare-net true 2>/dev/null; then
    local ro_probe="${REPO_ROOT}/scripts/lean_axiom_audit.lean"
    if bwrap --ro-bind / / --bind "${tmp_dir}" "${tmp_dir}" --dev /dev --proc /proc --unshare-net \
         sh -c "printf '' >> '${ro_probe}'" 2>/dev/null; then
      echo "FAIL [L2 bwrap read-only sandbox blocks write to lean_axiom_audit.lean]: write succeeded" >&2
      fail=$((fail + 1))
    else
      echo "PASS [L2 bwrap read-only sandbox blocks write to lean_axiom_audit.lean]: blocked as expected"
      pass=$((pass + 1))
    fi
  fi

  # 17. L4 citation audit self-tests (stale Rust path, missing Zed file, stale header symbol, clean repo)
  cat > "${tmp_dir}/l4_stale_rust.lean" <<'L4EOF'
/-
  Models `crates/zed-num/src/rat.rs`
-/
theorem l4_ok_rust : 1 = 1 := rfl
L4EOF
  if out="$(bash "${checker}" --check-citations "${tmp_dir}/l4_stale_rust.lean" 2>&1)"; then
    echo "FAIL [L4 stale Rust path citation rejected]: unexpectedly passed" >&2
    fail=$((fail + 1))
  else
    echo "PASS [L4 stale Rust path citation rejected]: rejected as expected"
    pass=$((pass + 1))
  fi

  cat > "${tmp_dir}/l4_missing_file.lean" <<'L4EOF'
/-
  Mirrors: zed/backend/codegen/does_not_exist_l4.zed (`foo`)
-/
theorem l4_ok_missing : 1 = 1 := rfl
L4EOF
  if out="$(bash "${checker}" --check-citations "${tmp_dir}/l4_missing_file.lean" 2>&1)"; then
    echo "FAIL [L4 missing cited Zed file rejected]: unexpectedly passed" >&2
    fail=$((fail + 1))
  else
    echo "PASS [L4 missing cited Zed file rejected]: rejected as expected"
    pass=$((pass + 1))
  fi

  cat > "${tmp_dir}/l4_missing_sym.lean" <<'L4EOF'
/-
  Mirrors: zed/selfhost/stage1_driver/rc_borrow_analyze.zed (`nonexistent_renamed_fn_l4`)
-/
theorem l4_ok_sym : 1 = 1 := rfl
L4EOF
  if out="$(bash "${checker}" --check-citations "${tmp_dir}/l4_missing_sym.lean" 2>&1)"; then
    echo "FAIL [L4 stale header symbol citation rejected]: unexpectedly passed" >&2
    fail=$((fail + 1))
  else
    echo "PASS [L4 stale header symbol citation rejected]: rejected as expected"
    pass=$((pass + 1))
  fi

  cat > "${tmp_dir}/l94_backtick_sym.lean" <<'L4EOF'
/-
  Mirrors: `zed/selfhost/stage1_driver/rc_borrow_analyze.zed` (`no_such_name_a`)
-/
theorem l94_ok_bt : 1 = 1 := rfl
L4EOF
  if out="$(bash "${checker}" --check-citations "${tmp_dir}/l94_backtick_sym.lean" 2>&1)"; then
    echo "FAIL [L94 backtick-wrapped stale header symbol rejected]: unexpectedly passed" >&2
    fail=$((fail + 1))
  else
    echo "PASS [L94 backtick-wrapped stale header symbol rejected]: rejected as expected"
    pass=$((pass + 1))
  fi

  cat > "${tmp_dir}/l94_colon_sym.lean" <<'L4EOF'
/-
  Mirrors: `zed/selfhost/stage1_driver/rc_borrow_analyze.zed`: `no_such_name_b`
-/
theorem l94_ok_colon : 1 = 1 := rfl
L4EOF
  if out="$(bash "${checker}" --check-citations "${tmp_dir}/l94_colon_sym.lean" 2>&1)"; then
    echo "FAIL [L94 colon stale header symbol rejected]: unexpectedly passed" >&2
    fail=$((fail + 1))
  else
    echo "PASS [L94 colon stale header symbol rejected]: rejected as expected"
    pass=$((pass + 1))
  fi

  if out="$(bash "${checker}" --check-citations 2>&1)"; then
    echo "PASS [L4 --check-citations on verify/lean]: passed as expected"
    pass=$((pass + 1))
  else
    echo "FAIL [L4 --check-citations on verify/lean]: rejected unexpectedly: ${out}" >&2
    fail=$((fail + 1))
  fi

  echo "==> Self-test summary: PASS=${pass}, FAIL=${fail}"
  [ "${fail}" -eq 0 ]
)

if [ "${SELF_TEST}" -eq 1 ]; then
  run_self_test
  exit $?
fi

if [ "${CHECK_BASELINE_LOCK}" -eq 1 ]; then
  run_baseline_lock_check "${BASELINE_LOCK_PATH}" "${BASELINE_FILE_OVERRIDE}"
fi
if [ "${CHECK_CITATIONS}" -eq 1 ]; then
  run_citation_check "${EXPLICIT_FILES[@]}"
fi

# With explicit proofs, baseline verification also requests proof compilation.
if [ "${CHECK_BASELINE_LOCK}" -eq 1 ] || [ "${CHECK_CITATIONS}" -eq 1 ]; then
  if [ "${#EXPLICIT_FILES[@]}" -eq 0 ] || [ "${CHECK_BASELINE_LOCK}" -eq 0 ]; then
    exit 0
  fi
fi

if ! command -v lean >/dev/null 2>&1; then
  if [ -x "${HOME}/.elan/bin/lean" ]; then
    export PATH="${HOME}/.elan/bin:${PATH}"
  else
    echo "ERROR: lean 4 binary not found in PATH or \${HOME}/.elan/bin" >&2
    exit 1
  fi
fi

if [ -z "${ELAN_HOME:-}" ]; then
  _lean_bin="$(command -v lean || true)"
  if [ -n "${_lean_bin}" ]; then
    _elan_candidate="$(cd "$(dirname "${_lean_bin}")/.." 2>/dev/null && pwd || true)"
    if [ -d "${_elan_candidate}/toolchains" ] && [ ! -d "${HOME}/.elan/toolchains" ]; then
      export ELAN_HOME="${_elan_candidate}"
    fi
  fi
fi

LEAN_VERSION_STR="$(lean --version)"
echo "==> Lean toolchain: ${LEAN_VERSION_STR}"
node "${AUDIT_JS}" check-toolchain "${REPO_ROOT}" "${LEAN_VERSION_STR}"

if [ "${#EXPLICIT_FILES[@]}" -gt 0 ]; then
  PROOF_FILES=("${EXPLICIT_FILES[@]}")
else
  cd "${REPO_ROOT}"
  SHARD_IDX=0
  SHARD_TOTAL=0
  if [ -n "${SHARD_SPEC}" ]; then
    if ! printf '%s' "${SHARD_SPEC}" | grep -Eq '^[1-9][0-9]*/[1-9][0-9]*$'; then
      echo "ERROR: invalid --shard '${SHARD_SPEC}' (expected K/N with 1 <= K <= N)" >&2
      exit 2
    fi
    SHARD_IDX="${SHARD_SPEC%%/*}"
    SHARD_TOTAL="${SHARD_SPEC#*/}"
    if [ "${SHARD_IDX}" -lt 1 ] || [ "${SHARD_IDX}" -gt "${SHARD_TOTAL}" ]; then
      echo "ERROR: --shard out of range '${SHARD_SPEC}' (require 1 <= K <= N)" >&2
      exit 2
    fi
  fi
  if [ "${SHARD_IDX}" -eq 0 ] || [ "${SHARD_IDX}" -eq 1 ]; then
    run_baseline_lock_check "${BASELINE_LOCK_PATH}" "${BASELINE_FILE_OVERRIDE}"
    run_citation_check
  fi
  mapfile -d '' -t ALL_PROOF_FILES < <(find verify/lean -not -path '*/.lake/*' -type f -name '*.lean' -print0 | LC_ALL=C sort -z)
  if [ "${#ALL_PROOF_FILES[@]}" -eq 0 ]; then
    echo "ERROR: no Lean proof files found under verify/lean/" >&2
    exit 1
  fi
  if [ "${SHARD_TOTAL}" -gt 0 ]; then
    PROOF_FILES=()
    for ((i = 0; i < ${#ALL_PROOF_FILES[@]}; i++)); do
      if [ $(( (i % SHARD_TOTAL) + 1 )) -eq "${SHARD_IDX}" ]; then
        PROOF_FILES+=("${ALL_PROOF_FILES[$i]}")
      fi
    done
    if [ "${#PROOF_FILES[@]}" -eq 0 ]; then
      echo "ERROR: shard ${SHARD_IDX}/${SHARD_TOTAL} matched 0 Lean proof files out of ${#ALL_PROOF_FILES[@]}" >&2
      exit 1
    fi
    echo "==> Selected Lean shard ${SHARD_IDX}/${SHARD_TOTAL}: ${#PROOF_FILES[@]} of ${#ALL_PROOF_FILES[@]} proof file(s)."
  else
    PROOF_FILES=("${ALL_PROOF_FILES[@]}")
  fi
fi

echo "==> Checking ${#PROOF_FILES[@]} Lean 4 proof file(s) (strict_axioms=${STRICT_AXIOMS})."

# Fail-closed zero-trust token scan with shared string-and-nested-comment-aware Lean lexer.
node "${AUDIT_JS}" token-audit "${PROOF_FILES[@]}"

JOBS="${LEAN_JOBS:-$(nproc 2>/dev/null || echo 4)}"
if [ "${JOBS}" -gt 16 ]; then
  JOBS=16
fi

sha256_file() {
  local target="$1"
  if command -v sha256sum >/dev/null 2>&1; then
    sha256sum -- "${target}" | awk '{print $1}'
  elif command -v shasum >/dev/null 2>&1; then
    shasum -a 256 -- "${target}" | awk '{print $1}'
  else
    node -e 'const fs=require("fs"),c=require("crypto");process.stdout.write(c.createHash("sha256").update(fs.readFileSync(process.argv[1])).digest("hex")+"\n")' "${target}"
  fi
}

verify_auditor_integrity() {
  local stage="$1"
  local actual_lean_sha
  if [ ! -f "${AXIOM_AUDIT_LEAN}" ]; then
    echo "ERROR: external axiom auditor missing (${stage}): ${AXIOM_AUDIT_LEAN}" >&2
    return 1
  fi
  actual_lean_sha="$(sha256_file "${AXIOM_AUDIT_LEAN}")"
  if [ "${actual_lean_sha}" != "${AXIOM_AUDIT_LEAN_SHA256}" ]; then
    echo "ERROR: external axiom auditor modified (${stage}): ${AXIOM_AUDIT_LEAN} (expected ${AXIOM_AUDIT_LEAN_SHA256}, got ${actual_lean_sha})" >&2
    return 1
  fi
  if [ -n "${AXIOM_AUDIT_BIN:-}" ]; then
    if [ ! -x "${AXIOM_AUDIT_BIN}" ]; then
      echo "ERROR: compiled axiom auditor missing (${stage}): ${AXIOM_AUDIT_BIN}" >&2
      return 1
    fi
    local actual_bin_sha
    actual_bin_sha="$(sha256_file "${AXIOM_AUDIT_BIN}")"
    if [ "${actual_bin_sha}" != "${AXIOM_AUDIT_BIN_SHA256}" ]; then
      echo "ERROR: compiled axiom auditor modified (${stage}): ${AXIOM_AUDIT_BIN} (expected ${AXIOM_AUDIT_BIN_SHA256}, got ${actual_bin_sha})" >&2
      return 1
    fi
  fi
  return 0
}

BWRAP_AVAILABLE=0
if command -v bwrap >/dev/null 2>&1; then
  _bwrap_probe_dir="$(mktemp -d /tmp/zed_bwrap_probe_XXXXXX)"
  if bwrap --ro-bind / / --bind "${_bwrap_probe_dir}" "${_bwrap_probe_dir}" --dev /dev --proc /proc --unshare-net true 2>/dev/null; then
    BWRAP_AVAILABLE=1
  fi
  rmdir "${_bwrap_probe_dir}" 2>/dev/null || true
fi

echo "==> Verifying ${#PROOF_FILES[@]} proof(s) in parallel (jobs=${JOBS}, lean --trust=0 -DwarningAsError=true, strict_axioms=${STRICT_AXIOMS}, bwrap_sandbox=${BWRAP_AVAILABLE})..."

LEAN_LIBDIR="$(lean --print-libdir)"
AXIOM_AUDIT_BIN=""
AXIOM_AUDIT_BIN_SHA256=""
AUDITOR_BUILD_DIR=""
AXIOM_AUDIT_LEAN_SHA256="$(sha256_file "${AXIOM_AUDIT_LEAN}")"

cleanup_auditor_build() {
  if [ -n "${AUDITOR_BUILD_DIR:-}" ] && [ -d "${AUDITOR_BUILD_DIR}" ]; then
    rm -rf --one-file-system --preserve-root=all "${AUDITOR_BUILD_DIR}"
    AUDITOR_BUILD_DIR=""
  fi
}

if [ "${STRICT_AXIOMS}" -eq 1 ] && [ "${#PROOF_FILES[@]}" -ge 4 ] && command -v leanc >/dev/null 2>&1; then
  AUDITOR_BUILD_DIR="$(mktemp -d /tmp/zed_lean_auditor_bin_XXXXXX)"
  trap cleanup_auditor_build EXIT
  if lean -c "${AUDITOR_BUILD_DIR}/lean_axiom_audit.c" "${AXIOM_AUDIT_LEAN}" &&
     leanc -O2 -o "${AUDITOR_BUILD_DIR}/lean_axiom_audit" "${AUDITOR_BUILD_DIR}/lean_axiom_audit.c"; then
    AXIOM_AUDIT_BIN="${AUDITOR_BUILD_DIR}/lean_axiom_audit"
    AXIOM_AUDIT_BIN_SHA256="$(sha256_file "${AXIOM_AUDIT_BIN}")"
  fi
fi

export STRICT_AXIOMS LEAN_LIBDIR AXIOM_AUDIT_LEAN AXIOM_AUDIT_BIN AXIOM_AUDIT_LEAN_SHA256 AXIOM_AUDIT_BIN_SHA256 BWRAP_AVAILABLE
export -f sha256_file verify_auditor_integrity

check_one() {
  local proof="$1"
  if [ "${STRICT_AXIOMS}" -eq 1 ]; then
    local tmp_dir tmp_lean tmp_olean out lc_out audit_out rc=0
    if ! verify_auditor_integrity "pre-compile:${proof}"; then
      return 1
    fi
    tmp_dir="$(mktemp -d /tmp/zed_lean_audit_XXXXXX)"
    tmp_lean="${tmp_dir}/ZedAudit.lean"
    tmp_olean="${tmp_dir}/ZedAudit.olean"
    # Copy the proof file UNCHANGED (zero injected imports or #eval footers).
    cp -- "${proof}" "${tmp_lean}"
    local compile_cmd=()
    if [ "${BWRAP_AVAILABLE}" -eq 1 ]; then
      compile_cmd=(bwrap --ro-bind / / --bind "${tmp_dir}" "${tmp_dir}" --dev /dev --proc /proc --unshare-net lean --trust=0 -DwarningAsError=true -R "${tmp_dir}" -o "${tmp_olean}" "${tmp_lean}")
    else
      compile_cmd=(lean --trust=0 -DwarningAsError=true -R "${tmp_dir}" -o "${tmp_olean}" "${tmp_lean}")
    fi
    if out="$("${compile_cmd[@]}" 2>&1)"; then
      if [ -n "${out}" ]; then
        printf '%s\n' "${out}"
      fi
      if ! verify_auditor_integrity "post-compile:${proof}"; then
        rc=1
      elif ! command -v leanchecker >/dev/null 2>&1; then
        echo "FAIL: ${proof} (leanchecker binary not found for kernel replay)" >&2
        rc=1
      elif ! lc_out="$(LEAN_PATH="${tmp_dir}:${LEAN_LIBDIR}" leanchecker ZedAudit 2>&1)"; then
        printf '%s\n' "${lc_out}" >&2
        echo "FAIL: ${proof} (leanchecker kernel replay rejected declaration)" >&2
        rc=1
      else
        if [ -n "${AXIOM_AUDIT_BIN}" ] && [ -x "${AXIOM_AUDIT_BIN}" ]; then
          if ! audit_out="$(LEAN_PATH="${tmp_dir}:${LEAN_LIBDIR}" "${AXIOM_AUDIT_BIN}" ZedAudit 2>&1)"; then
            printf '%s\n' "${audit_out}" >&2
            echo "FAIL: ${proof} (external .olean axiom audit rejected declaration)" >&2
            rc=1
          fi
        else
          if ! audit_out="$(LEAN_PATH="${tmp_dir}:${LEAN_LIBDIR}" lean --run "${AXIOM_AUDIT_LEAN}" ZedAudit 2>&1)"; then
            printf '%s\n' "${audit_out}" >&2
            echo "FAIL: ${proof} (external .olean axiom audit rejected declaration)" >&2
            rc=1
          fi
        fi
      fi
    else
      printf '%s\n' "${out}" >&2
      echo "FAIL: ${proof}" >&2
      rc=1
    fi
    rm -rf --one-file-system --preserve-root=all "${tmp_dir}"
    return "${rc}"
  else
    if ! lean --trust=0 -DwarningAsError=true "${proof}"; then
      echo "FAIL: ${proof}" >&2
      return 1
    fi
  fi
}
export -f check_one

printf '%s\0' "${PROOF_FILES[@]}" | xargs -0 -n 1 -P "${JOBS}" bash -c 'check_one "$1"' _
verify_auditor_integrity "post-batch"

echo "==> All ${#PROOF_FILES[@]} Lean 4 soundness proof file(s) verified cleanly (--trust=0, 0 warnings, strict_axioms=${STRICT_AXIOMS})."
