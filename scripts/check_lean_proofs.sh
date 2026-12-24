#!/usr/bin/env bash
# check_lean_proofs.sh — Zero-trust Lean 4 proof verification gate for ZedPL/zedc.
# Auto-discovers and verifies every `.lean` proof under `verify/lean/` with
# `--trust=0 -DwarningAsError=true` and rejects forbidden trust-escape tokens.
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "${SCRIPT_DIR}/.." && pwd)"

if ! command -v lean >/dev/null 2>&1; then
  if [ -x "${HOME}/.elan/bin/lean" ]; then
    export PATH="${HOME}/.elan/bin:${PATH}"
  else
    echo "ERROR: lean 4 binary not found in PATH or \${HOME}/.elan/bin" >&2
    exit 1
  fi
fi

echo "==> Lean toolchain: $(lean --version)"

cd "${REPO_ROOT}"

mapfile -d '' -t PROOF_FILES < <(find verify/lean -type f -name '*.lean' -print0 | LC_ALL=C sort -z)

if [ "${#PROOF_FILES[@]}" -eq 0 ]; then
  echo "ERROR: no Lean proof files found under verify/lean/" >&2
  exit 1
fi

echo "==> Discovered ${#PROOF_FILES[@]} Lean 4 proof files under verify/lean/."

# Fail-closed zero-trust token scan (strips `--` line comments and `/- ... -/` block comments).
python3 - "${PROOF_FILES[@]}" <<'PY'
import re, sys

FORBID = re.compile(
    r'\b(sorry|admit|axiom|unsafe|implemented_by|opaque|partial|native_decide|ofReduceBool|trustCompiler)\b'
)

def strip_comments(src: str) -> str:
    out = []
    i, n, depth = 0, len(src), 0
    while i < n:
        if depth == 0 and src[i:i+2] == '--':
            while i < n and src[i] != '\n':
                i += 1
        elif src[i:i+2] == '/-':
            depth += 1
            i += 2
        elif depth > 0 and src[i:i+2] == '-/':
            depth -= 1
            i += 2
        elif depth == 0:
            out.append(src[i])
            i += 1
        else:
            if src[i] == '\n':
                out.append('\n')
            i += 1
    return ''.join(out)

bad = []
for p in sys.argv[1:]:
    clean = strip_comments(open(p, encoding='utf-8').read())
    m = FORBID.search(clean)
    if m:
        bad.append((p, m.group(1)))
if bad:
    for p, tok in bad:
        print(f"ERROR: forbidden zero-trust token `{tok}` in {p}", file=sys.stderr)
    sys.exit(1)
print(f"==> Zero-trust token audit PASS across all {len(sys.argv) - 1} files (0 sorry/axiom/unsafe/native_decide).")
PY

JOBS="${LEAN_JOBS:-$(nproc 2>/dev/null || echo 4)}"
if [ "${JOBS}" -gt 16 ]; then
  JOBS=16
fi

echo "==> Verifying all ${#PROOF_FILES[@]} proofs in parallel (jobs=${JOBS}, lean --trust=0 -DwarningAsError=true)..."

check_one() {
  local proof="$1"
  if ! lean --trust=0 -DwarningAsError=true "${proof}"; then
    echo "FAIL: ${proof}" >&2
    return 1
  fi
}
export -f check_one

printf '%s\0' "${PROOF_FILES[@]}" | xargs -0 -n 1 -P "${JOBS}" bash -c 'check_one "$1"' _

echo "==> All ${#PROOF_FILES[@]} Lean 4 soundness proof files verified cleanly (--trust=0, 0 warnings)."
