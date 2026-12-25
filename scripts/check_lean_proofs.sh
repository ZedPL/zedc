#!/usr/bin/env bash
# check_lean_proofs.sh — Zero-trust Lean 4 proof verification gate for ZedPL/zedc.
# Auto-discovers (or accepts explicit) `.lean` proof files, runs a string-and-nested-comment-aware
# forbidden-token audit, verifies `verify/lean/baseline.lock`, and checks every proof with
# `lean --trust=0 -DwarningAsError=true` plus a `Lean.collectAxioms` kernel axiom audit.
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "${SCRIPT_DIR}/.." && pwd)"

STRICT_AXIOMS=1
CHECK_BASELINE_LOCK=0
BASELINE_LOCK_PATH="${REPO_ROOT}/verify/lean/baseline.lock"
BASELINE_FILE_OVERRIDE=""
EXPLICIT_FILES=()

usage() {
  cat <<'USAGE'
Usage: scripts/check_lean_proofs.sh [OPTIONS] [FILE.lean ...]

Options:
  --strict-axioms            Run Lean.collectAxioms audit on every theorem (default: ON)
  --no-strict-axioms         Skip Lean.collectAxioms audit (still runs --trust=0 + token scan)
  --check-baseline-lock      Verify verify/lean/baseline.lock against verify/lean/ZedVerify.lean
                             (if no FILE.lean arguments are given, runs baseline-lock check only)
  --baseline-lock <PATH>     Override baseline lockfile path (default: verify/lean/baseline.lock)
  --baseline-file <PATH>     Override target Lean file for baseline lock check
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

run_baseline_lock_check() {
  local lock_path="$1"
  local file_override="$2"
  python3 - "${REPO_ROOT}" "${lock_path}" "${file_override}" <<'PY'
import hashlib, os, re, sys

repo_root, lock_path, file_override = sys.argv[1], sys.argv[2], sys.argv[3]

if not os.path.isfile(lock_path):
    print(f"ERROR: baseline lockfile not found: {lock_path}", file=sys.stderr)
    sys.exit(1)

FORBID = re.compile(
    r'\b(sorry|sorryAx|admit|axiom|native_decide|partial|unsafe|opaque|implemented_by|run_cmd|debug\.skipKernelTC|csimp|ofReduceBool|trustCompiler)\b'
)

def strip_lean_comments_and_strings(src: str) -> str:
    out = []
    i, n = 0, len(src)
    depth = 0
    while i < n:
        ch = src[i]
        if depth > 0:
            if src[i:i+2] == '/-':
                depth += 1
                out.append('  ')
                i += 2
            elif src[i:i+2] == '-/':
                depth -= 1
                out.append('  ')
                i += 2
            else:
                out.append('\n' if ch == '\n' else ' ')
                i += 1
            continue
        if src[i:i+2] == '--':
            while i < n and src[i] != '\n':
                out.append(' ')
                i += 1
            continue
        if src[i:i+2] == '/-':
            depth = 1
            out.append('  ')
            i += 2
            continue
        if ch == 'r' and (i == 0 or not (src[i-1].isalnum() or src[i-1] in '_.\'')):
            j = i + 1
            while j < n and src[j] == '#':
                j += 1
            if j < n and src[j] == '"':
                hashes = j - (i + 1)
                closing = '"' + ('#' * hashes)
                out.append(' ' * (j - i + 1))
                i = j + 1
                closed = False
                while i < n:
                    if src.startswith(closing, i):
                        out.append(' ' * len(closing))
                        i += len(closing)
                        closed = True
                        break
                    out.append('\n' if src[i] == '\n' else ' ')
                    i += 1
                if not closed:
                    raise ValueError("unterminated raw string literal")
                continue
        if ch == '"':
            out.append(' ')
            i += 1
            closed = False
            while i < n:
                c = src[i]
                if c == '\\' and i + 1 < n:
                    out.append(' ')
                    out.append('\n' if src[i+1] == '\n' else ' ')
                    i += 2
                    continue
                if c == '"':
                    out.append(' ')
                    i += 1
                    closed = True
                    break
                out.append('\n' if c == '\n' else ' ')
                i += 1
            if not closed:
                raise ValueError("unterminated string literal")
            continue
        if ch == '\'' and (i == 0 or not (src[i-1].isalnum() or src[i-1] in '_\'»')):
            if i + 2 < n and src[i+1] == '\\':
                j = i + 2
                if j < n:
                    j += 1
                    while j < n and src[j] != '\'' and src[j] != '\n' and (j - i) <= 10:
                        j += 1
                    if j < n and src[j] == '\'':
                        out.append(' ' * (j - i + 1))
                        i = j + 1
                        continue
            elif i + 2 < n and src[i+1] != '\'' and src[i+1] != '\n' and src[i+2] == '\'':
                out.append('   ')
                i += 3
                continue
        if ch == '«':
            out.append(ch)
            i += 1
            while i < n and src[i] != '»':
                out.append(src[i])
                i += 1
            if i < n:
                out.append('»')
                i += 1
            continue
        out.append(ch)
        i += 1
    if depth > 0:
        raise ValueError("unterminated block comment")
    return ''.join(out)

lock_kv = {}
explicit_theorems = []
with open(lock_path, encoding='utf-8') as f:
    for lineno, raw in enumerate(f, 1):
        line = raw.strip()
        if not line or line.startswith('#'):
            continue
        if '=' not in line:
            print(f"ERROR: malformed line {lineno} in {lock_path}: {line}", file=sys.stderr)
            sys.exit(1)
        k, v = [p.strip() for p in line.split('=', 1)]
        if v.startswith('"') and v.endswith('"') and len(v) >= 2:
            v_parsed = v[1:-1]
        elif v.startswith('[') and v.endswith(']'):
            v_parsed = [x.strip().strip('"') for x in v[1:-1].split(',') if x.strip()]
        else:
            v_parsed = v
        if k == 'theorem':
            explicit_theorems.append(str(v_parsed))
        elif k == 'theorems' and isinstance(v_parsed, list):
            explicit_theorems.extend(v_parsed)
        else:
            lock_kv[k] = v_parsed

required_keys = [
    'schema_version', 'file', 'theorem_count', 'axiom_guard_count',
    'definition_count', 'theorems_sha256', 'definitions_sha256',
    'axiom_guards_sha256', 'combined_sha256'
]
for rk in required_keys:
    if rk not in lock_kv:
        print(f"ERROR: missing required key `{rk}` in {lock_path}", file=sys.stderr)
        sys.exit(1)

target_rel = lock_kv['file']
target_path = file_override if file_override else (
    target_rel if os.path.isabs(target_rel) else os.path.join(repo_root, target_rel)
)
if not os.path.isfile(target_path):
    print(f"ERROR: baseline target Lean file not found: {target_path}", file=sys.stderr)
    sys.exit(1)

src = open(target_path, encoding='utf-8').read()
try:
    stripped = strip_lean_comments_and_strings(src)
except ValueError as e:
    print(f"ERROR: lexer error in {target_path}: {e}", file=sys.stderr)
    sys.exit(1)

m = FORBID.search(stripped)
if m:
    line_no = stripped[:m.start()].count('\n') + 1
    print(f"ERROR: forbidden token `{m.group(1)}` at {target_path}:{line_no}", file=sys.stderr)
    sys.exit(1)

def normalize_ws(s: str) -> str:
    return ' '.join(s.split())

def extract_decl_name(rest: str) -> str:
    t = rest.strip()
    mm = re.match(r'[A-Za-z0-9_.\']+', t)
    return mm.group(0) if mm else ''

def strip_visibility_prefix(t: str) -> str:
    if t.startswith('private '):
        t = t[8:]
    elif t.startswith('protected '):
        t = t[10:]
    if t.startswith('noncomputable '):
        t = t[14:]
    return t

def is_critical_def_line(body: str) -> bool:
    return any(body.startswith(p) for p in ('def ', 'inductive ', 'structure ', 'abbrev ', 'class '))

def is_top_level_boundary(t: str) -> bool:
    b = strip_visibility_prefix(t)
    return (
        is_critical_def_line(b)
        or any(b.startswith(p) for p in ('theorem ', 'lemma ', 'namespace ', 'end ', 'section ', '#print ', '#guard_msgs'))
    )

def update_namespace_stack(t: str, ns: list[str]):
    if t.startswith('namespace '):
        nm = extract_decl_name(t[10:])
        return (True, ns + nm.split('.') if nm else ns)
    if t.startswith('end '):
        nm = extract_decl_name(t[4:])
        parts = nm.split('.') if nm else []
        if not nm or len(ns) < len(parts):
            return (True, ns)
        if ns[len(ns) - len(parts):] == parts:
            return (True, ns[:len(ns) - len(parts)])
        return (True, ns)
    return (False, ns)

def qualify_decl(ns: list[str], depth: int, name: str) -> str:
    if depth <= 0:
        return name
    return '.'.join(ns[:depth]) + '.' + name

def sha256_lines(lines: list[str]) -> str:
    return hashlib.sha256('\n'.join(lines).encode('utf-8')).hexdigest()

lines = stripped.splitlines()
idx = 0
theorems = {}
defs = []
guards = []
ns = []
while idx < len(lines):
    t = lines[idx].strip()
    is_ns, next_ns = update_namespace_stack(t, ns)
    if is_ns:
        ns = next_ns
        idx += 1
        continue
    if t.startswith('#print axioms '):
        nm = extract_decl_name(t[14:])
        if nm:
            guards.append((list(ns), nm))
        idx += 1
        continue
    body = strip_visibility_prefix(t)
    thm_rest = None
    if body.startswith('theorem '):
        thm_rest = body[8:]
    elif body.startswith('lemma '):
        thm_rest = body[6:]
    if thm_rest is not None:
        nm = extract_decl_name(thm_rest)
        if nm:
            parts = [body]
            j = idx + 1
            has_eq = ':=' in body
            while not has_eq and j < len(lines):
                nt = lines[j].strip()
                if nt.startswith('| ') or nt == '|' or is_top_level_boundary(nt):
                    break
                parts.append(nt)
                if ':=' in nt:
                    has_eq = True
                j += 1
            sig = ' '.join(parts)
            hdr = normalize_ws(sig.split(':=')[0])
            q = qualify_decl(ns, len(ns), nm)
            theorems[q] = hdr
            idx = j
            continue
        idx += 1
        continue
    if is_critical_def_line(body):
        parts = [body]
        j = idx + 1
        while j < len(lines) and not is_top_level_boundary(lines[j].strip()):
            nt = lines[j].strip()
            if nt:
                parts.append(nt)
            j += 1
        defs.append(normalize_ws(' '.join(parts)))
        idx = j
        continue
    idx += 1

unmatched_guards = []
resolved_guards = []
for g_ns, g_nm in guards:
    found = None
    for depth in range(len(g_ns), -1, -1):
        cand = qualify_decl(g_ns, depth, g_nm)
        if cand in theorems:
            found = cand
            break
    if found is None:
        unmatched_guards.append(g_nm)
    else:
        resolved_guards.append(found)

if unmatched_guards:
    print(f"ERROR: `#print axioms` target(s) missing from {target_path}: {', '.join(unmatched_guards[:10])}", file=sys.stderr)
    sys.exit(1)

missing_explicit = [name for name in explicit_theorems if name not in theorems]
if missing_explicit:
    print(f"ERROR: baseline.lock theorem(s) missing from {target_path}: {', '.join(missing_explicit[:10])}", file=sys.stderr)
    sys.exit(1)

sorted_tkeys = sorted(theorems.keys())
thm_vals = [theorems[k] for k in sorted_tkeys]
sorted_defs = sorted(defs)
sorted_guards = sorted(set(resolved_guards))
t_sha = sha256_lines(thm_vals)
d_sha = sha256_lines(sorted_defs)
a_sha = sha256_lines(sorted_guards)
comb_src = f"v1\ntheorems={len(sorted_tkeys)}\naxioms={len(sorted_guards)}\ndefs={len(sorted_defs)}\n{t_sha}\n{d_sha}\n{a_sha}\n"
c_sha = hashlib.sha256(comb_src.encode('utf-8')).hexdigest()

actual = {
    'schema_version': '1',
    'theorem_count': str(len(sorted_tkeys)),
    'axiom_guard_count': str(len(sorted_guards)),
    'definition_count': str(len(sorted_defs)),
    'theorems_sha256': t_sha,
    'definitions_sha256': d_sha,
    'axiom_guards_sha256': a_sha,
    'combined_sha256': c_sha,
}

mismatches = []
for k, val in actual.items():
    if str(lock_kv.get(k)) != val:
        mismatches.append(f"{k}: expected {lock_kv.get(k)}, got {val}")

if mismatches:
    print(f"ERROR: baseline lock mismatch against {lock_path}:", file=sys.stderr)
    for mm in mismatches:
        print(f"  - {mm}", file=sys.stderr)
    sys.exit(1)

print(
    f"==> Baseline lock PASS ({lock_path}: {len(sorted_tkeys)} theorems, "
    f"{len(sorted_guards)} axiom guards, {len(sorted_defs)} defs, combined={c_sha[:16]}...)."
)
PY
}

# If --check-baseline-lock was requested with no explicit files, run only the baseline lock check.
if [ "${CHECK_BASELINE_LOCK}" -eq 1 ] && [ "${#EXPLICIT_FILES[@]}" -eq 0 ]; then
  run_baseline_lock_check "${BASELINE_LOCK_PATH}" "${BASELINE_FILE_OVERRIDE}"
  exit 0
fi

if ! command -v lean >/dev/null 2>&1; then
  if [ -x "${HOME}/.elan/bin/lean" ]; then
    export PATH="${HOME}/.elan/bin:${PATH}"
  else
    echo "ERROR: lean 4 binary not found in PATH or \${HOME}/.elan/bin" >&2
    exit 1
  fi
fi

echo "==> Lean toolchain: $(lean --version)"

if [ "${#EXPLICIT_FILES[@]}" -gt 0 ]; then
  PROOF_FILES=("${EXPLICIT_FILES[@]}")
  if [ "${CHECK_BASELINE_LOCK}" -eq 1 ]; then
    run_baseline_lock_check "${BASELINE_LOCK_PATH}" "${BASELINE_FILE_OVERRIDE}"
  fi
else
  cd "${REPO_ROOT}"
  run_baseline_lock_check "${BASELINE_LOCK_PATH}" "${BASELINE_FILE_OVERRIDE}"
  mapfile -d '' -t PROOF_FILES < <(find verify/lean -type f -name '*.lean' -print0 | LC_ALL=C sort -z)
  if [ "${#PROOF_FILES[@]}" -eq 0 ]; then
    echo "ERROR: no Lean proof files found under verify/lean/" >&2
    exit 1
  fi
fi

echo "==> Checking ${#PROOF_FILES[@]} Lean 4 proof file(s) (strict_axioms=${STRICT_AXIOMS})."

# Fail-closed zero-trust token scan with a proper string-and-nested-comment-aware Lean lexer.
python3 - "${PROOF_FILES[@]}" <<'PY'
import os, re, sys

FORBID = re.compile(
    r'\b(sorry|sorryAx|admit|axiom|native_decide|partial|unsafe|opaque|implemented_by|run_cmd|debug\.skipKernelTC|csimp|ofReduceBool|trustCompiler)\b'
)

def strip_lean_comments_and_strings(src: str) -> str:
    out = []
    i, n = 0, len(src)
    depth = 0
    while i < n:
        ch = src[i]
        if depth > 0:
            if src[i:i+2] == '/-':
                depth += 1
                out.append('  ')
                i += 2
            elif src[i:i+2] == '-/':
                depth -= 1
                out.append('  ')
                i += 2
            else:
                out.append('\n' if ch == '\n' else ' ')
                i += 1
            continue

        # Line comment: -- ... \n
        if src[i:i+2] == '--':
            while i < n and src[i] != '\n':
                out.append(' ')
                i += 1
            continue

        # Block comment: /- ... -/ (nestable)
        if src[i:i+2] == '/-':
            depth = 1
            out.append('  ')
            i += 2
            continue

        # Raw string literal: r#*"..."#*
        if ch == 'r' and (i == 0 or not (src[i-1].isalnum() or src[i-1] in '_.\'')):
            j = i + 1
            while j < n and src[j] == '#':
                j += 1
            if j < n and src[j] == '"':
                hashes = j - (i + 1)
                closing = '"' + ('#' * hashes)
                out.append(' ' * (j - i + 1))
                i = j + 1
                closed = False
                while i < n:
                    if src.startswith(closing, i):
                        out.append(' ' * len(closing))
                        i += len(closing)
                        closed = True
                        break
                    out.append('\n' if src[i] == '\n' else ' ')
                    i += 1
                if not closed:
                    raise ValueError("unterminated raw string literal")
                continue

        # String literal: "..." with \" and \\ escapes
        if ch == '"':
            out.append(' ')
            i += 1
            closed = False
            while i < n:
                c = src[i]
                if c == '\\' and i + 1 < n:
                    out.append(' ')
                    out.append('\n' if src[i+1] == '\n' else ' ')
                    i += 2
                    continue
                if c == '"':
                    out.append(' ')
                    i += 1
                    closed = True
                    break
                out.append('\n' if c == '\n' else ' ')
                i += 1
            if not closed:
                raise ValueError("unterminated string literal")
            continue

        # Character literal: '...' (distinguished from identifier prime suffix x')
        if ch == '\'' and (i == 0 or not (src[i-1].isalnum() or src[i-1] in '_\'»')):
            if i + 2 < n and src[i+1] == '\\':
                j = i + 2
                if j < n:
                    j += 1
                    while j < n and src[j] != '\'' and src[j] != '\n' and (j - i) <= 10:
                        j += 1
                    if j < n and src[j] == '\'':
                        out.append(' ' * (j - i + 1))
                        i = j + 1
                        continue
            elif i + 2 < n and src[i+1] != '\'' and src[i+1] != '\n' and src[i+2] == '\'':
                out.append('   ')
                i += 3
                continue

        # Escaped identifier: «...»
        if ch == '«':
            out.append(ch)
            i += 1
            while i < n and src[i] != '»':
                out.append(src[i])
                i += 1
            if i < n:
                out.append('»')
                i += 1
            continue

        out.append(ch)
        i += 1

    if depth > 0:
        raise ValueError("unterminated block comment")
    return ''.join(out)

bad = []
for p in sys.argv[1:]:
    if not os.path.isfile(p):
        bad.append((p, "<missing file>", 0))
        continue
    raw = open(p, encoding='utf-8').read()
    try:
        clean = strip_lean_comments_and_strings(raw)
    except ValueError as e:
        bad.append((p, f"<lex error: {e}>", 0))
        continue
    m = FORBID.search(clean)
    if m:
        line_no = clean[:m.start()].count('\n') + 1
        bad.append((p, m.group(1), line_no))

if bad:
    for p, tok, line_no in bad:
        loc = f"{p}:{line_no}" if line_no else p
        print(f"ERROR: forbidden zero-trust token `{tok}` in {loc}", file=sys.stderr)
    sys.exit(1)

print(f"==> Zero-trust token audit PASS across all {len(sys.argv) - 1} file(s).")
PY

JOBS="${LEAN_JOBS:-$(nproc 2>/dev/null || echo 4)}"
if [ "${JOBS}" -gt 16 ]; then
  JOBS=16
fi

echo "==> Verifying ${#PROOF_FILES[@]} proof(s) in parallel (jobs=${JOBS}, lean --trust=0 -DwarningAsError=true, strict_axioms=${STRICT_AXIOMS})..."

export STRICT_AXIOMS

check_one() {
  local proof="$1"
  if [ "${STRICT_AXIOMS}" -eq 1 ]; then
    local tmp_lean
    tmp_lean="$(mktemp /tmp/zed_lean_audit_XXXXXX.lean)"
    {
      echo "import Lean.Elab.Command"
      echo "import Lean.Util.CollectAxioms"
      cat "${proof}"
      cat <<'LEAN_AUDIT_EOF'

section __ZedAxiomAudit
#eval show _root_.Lean.Elab.Command.CommandElabM _root_.Unit from do
  let env : _root_.Lean.Environment ← _root_.Lean.MonadEnv.getEnv
  let allowed : _root_.List _root_.Lean.Name := [`propext, `Classical.choice, `Quot.sound]
  let mut checked : _root_.Nat := 0
  let mut bad : _root_.List _root_.String := []
  for (declName, cinfo) in env.constants.map₂.toList do
    match cinfo with
    | _root_.Lean.ConstantInfo.axiomInfo _ =>
      bad := s!"disallowed axiom declaration {declName}" :: bad
    | _root_.Lean.ConstantInfo.thmInfo _ =>
      let axioms ← _root_.Lean.collectAxioms declName
      checked := checked + 1
      for ax in axioms do
        if !allowed.contains ax then
          bad := s!"theorem {declName} depends on disallowed axiom {ax}" :: bad
    | _ => pure ()
  if !bad.isEmpty then
    _root_.Lean.throwError (_root_.String.intercalate "\n" bad.reverse)
  _root_.IO.println s!"AXIOM_AUDIT_OK checked={checked}"
end __ZedAxiomAudit
LEAN_AUDIT_EOF
    } > "${tmp_lean}"
    local rc=0
    if ! lean --trust=0 -DwarningAsError=true "${tmp_lean}"; then
      echo "FAIL: ${proof}" >&2
      rc=1
    fi
    rm -f "${tmp_lean}"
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

echo "==> All ${#PROOF_FILES[@]} Lean 4 soundness proof file(s) verified cleanly (--trust=0, 0 warnings, strict_axioms=${STRICT_AXIOMS})."
