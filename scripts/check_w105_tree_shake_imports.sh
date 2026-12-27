#!/bin/sh
set -eu
# Mechanically verifies that zed/selfhost/zedc_full/host_main.zed and its
# COMPLETE transitive import graph (across all compiler/backend folders) stay
# strictly inside the allowlisted compiler folders and match
# W105FourMainTreeShakeSound.lean (zero zedi, zedsh, interp, interpreter, or
# disallowed-folder imports — direct or transitive).
#
# Usage:
#   scripts/check_w105_tree_shake_imports.sh [--entry <path>] [--self-test]

ENTRY="zed/selfhost/zedc_full/host_main.zed"
SELF_TEST=0

while [ "$#" -gt 0 ]; do
  case "$1" in
    --entry)
      shift
      if [ "$#" -lt 1 ]; then
        echo "ERROR: --entry requires a file path" >&2
        exit 2
      fi
      ENTRY="$1"
      shift
      ;;
    --self-test)
      SELF_TEST=1
      shift
      ;;
    *)
      echo "ERROR: unknown argument: $1" >&2
      exit 2
      ;;
  esac
done

run_check() {
  target_entry="$1"
  if [ ! -f "$target_entry" ]; then
    echo "ERROR: missing $target_entry" >&2
    return 1
  fi
  python3 - "$target_entry" << 'PY'
import os, re, sys
from collections import deque

entry = os.path.normpath(sys.argv[1])

# Explicit allowlist of permitted compiler folders (repo-relative 3-segment folder prefixes).
ALLOWED_FOLDERS = {
    "zed/backend/abi",
    "zed/backend/arm64",
    "zed/backend/arm64_full",
    "zed/backend/c_abi",
    "zed/backend/fpga_kintex7",
    "zed/backend/gpu_full",
    "zed/backend/gpu_verify",
    "zed/backend/hdl",
    "zed/backend/hdl_full",
    "zed/backend/kintex7",
    "zed/backend/link",
    "zed/backend/mcu",
    "zed/backend/mcu_avr8",
    "zed/backend/mcu_cortex_m",
    "zed/backend/mcu_full",
    "zed/backend/mcu_rv32",
    "zed/backend/mlir_llvm",
    "zed/backend/mop_verify",
    "zed/backend/opt",
    "zed/backend/riscv64_full",
    "zed/backend/wasm",
    "zed/backend/wasm_full",
    "zed/backend/wasm_simd",
    "zed/backend/x64",
    "zed/backend/x64_full",
    "zed/selfhost/check",
    "zed/selfhost/codegen",
    "zed/selfhost/diag",
    "zed/selfhost/domains",
    "zed/selfhost/driver",
    "zed/selfhost/ds",
    "zed/selfhost/hash",
    "zed/selfhost/intern",
    "zed/selfhost/kernel",
    "zed/selfhost/lsp",
    "zed/selfhost/num",
    "zed/selfhost/opt",
    "zed/selfhost/resolve",
    "zed/selfhost/rt",
    "zed/selfhost/span",
    "zed/selfhost/stage",
    "zed/selfhost/stage1_driver",
    "zed/selfhost/syntax",
    "zed/selfhost/types",
    "zed/selfhost/verify",
    "zed/selfhost/zedc",
    "zed/selfhost/zedc_full",
    "zed/selfhost/zir",
}

FORBIDDEN_SEGMENTS = ("zedi", "zedsh", "interp", "interpreter")

SEARCH_ROOTS = ["zed/selfhost", "zed/backend", "zed/prelude", "zed/lib", "zed"]
if os.path.isdir("zed/backend"):
    for ent in sorted(os.listdir("zed/backend")):
        sub = os.path.join("zed/backend", ent)
        if os.path.isdir(sub):
            SEARCH_ROOTS.append(sub)

imp_re = re.compile(r'^\s*import\s+([a-zA-Z0-9_.]+)')

def folder_prefix(rel_path):
    parts = rel_path.replace("\\", "/").split("/")
    if len(parts) >= 3:
        return "/".join(parts[:3])
    return "/".join(parts)

def has_forbidden_top_or_folder(mod_or_parts):
    if isinstance(mod_or_parts, str):
        parts = [p.lower() for p in mod_or_parts.rstrip(".").split(".") if p]
    else:
        parts = [p.lower() for p in mod_or_parts if p]
    if not parts:
        return None
    top = parts[0]
    for tok in FORBIDDEN_SEGMENTS:
        if top == tok or top.startswith(tok + "_"):
            return tok
    return None

def resolve_mod(cur_path, mod):
    parts = [p for p in mod.rstrip(".").split(".") if p]
    if not parts:
        return None
    bases = [os.path.dirname(cur_path)] + SEARCH_ROOTS
    for base in bases:
        cand = os.path.join(base, *parts) + ".zed"
        if os.path.isfile(cand):
            return os.path.normpath(cand)
        cand2 = os.path.join(base, *parts, "mod.zed")
        if os.path.isfile(cand2):
            return os.path.normpath(cand2)
        if len(parts) >= 2:
            cand3 = os.path.join(base, *parts[:-1]) + ".zed"
            if os.path.isfile(cand3):
                return os.path.normpath(cand3)
    return None

visited = set()
queue = deque([entry])
violations = []
seen_folders = set()

while queue:
    path = queue.popleft()
    if path in visited:
        continue
    if not os.path.isfile(path):
        violations.append(f"{path}: missing imported file")
        continue
    visited.add(path)

    # Check folder allowlist for repo-internal paths (skip synthetic /tmp self-test root file itself).
    norm = path.replace("\\", "/")
    if norm.startswith("zed/"):
        fp = folder_prefix(norm)
        seen_folders.add(fp)
        if fp not in ALLOWED_FOLDERS:
            violations.append(f"{path}: resolved folder '{fp}' is not in ALLOWED_FOLDERS")
        rel_segs = norm.split("/")
        if len(rel_segs) >= 3:
            bad_tok = has_forbidden_top_or_folder(rel_segs[2:3])
            if bad_tok:
                violations.append(f"{path}: resolved folder matches forbidden segment '{bad_tok}'")

    with open(path, "r", encoding="utf-8") as fh:
        for lineno, line in enumerate(fh, 1):
            m = imp_re.match(line)
            if not m:
                continue
            mod = m.group(1).rstrip(".")
            bad_tok = has_forbidden_top_or_folder(mod)
            if bad_tok:
                violations.append(f"{path}:{lineno}: forbidden top-level import '{mod}' (matches '{bad_tok}')")
            target = resolve_mod(path, mod)
            if target is None:
                # Unresolved import outside allowlisted tree is also a failure unless it is a
                # known std/core builtin module name; fail closed on unknown imports.
                violations.append(f"{path}:{lineno}: unresolved import '{mod}'")
            else:
                t_norm = target.replace("\\", "/")
                if t_norm.startswith("zed/"):
                    tfp = folder_prefix(t_norm)
                    if tfp not in ALLOWED_FOLDERS:
                        violations.append(
                            f"{path}:{lineno}: import '{mod}' resolves to disallowed folder '{tfp}' ({target})"
                        )
                if target not in visited:
                    queue.append(target)

if violations:
    print("FAIL: host_main transitive import graph violates W105FourMainTreeShakeSound:")
    for v in violations[:40]:
        print("  " + v)
    if len(violations) > 40:
        print(f"  ... and {len(violations) - 40} more violation(s)")
    sys.exit(1)

print(
    f"OK: transitive import graph from {entry} ({len(visited)} files across "
    f"{len(seen_folders)} allowlisted folders) has 0 forbidden/disallowed imports."
)
PY
}

if [ "$SELF_TEST" -eq 1 ]; then
  tmp_dir="$(mktemp -d /tmp/w105_ts_selftest_XXXXXX)"
  trap 'rm -rf "$tmp_dir"' EXIT

  # 1. Positive: real host_main.zed must pass.
  run_check "$ENTRY"

  # 2. Negative: direct import of `interpreter.eval` must be rejected.
  cat > "$tmp_dir/bad_interpreter.zed" << 'EOF'
import interpreter.eval.{run};
main() -> int = 0;
EOF
  if run_check "$tmp_dir/bad_interpreter.zed" >/dev/null 2>&1; then
    echo "FAIL [self-test]: expected direct 'interpreter' import to fail" >&2
    exit 1
  fi
  echo "PASS [self-test]: direct 'interpreter' import rejected"

  # 3. Negative: transitive import hidden behind another folder (`helper.zed` -> `zed/lib/...`) must fail.
  cat > "$tmp_dir/helper.zed" << 'EOF'
import sim.shrink.{omit};
EOF
  cat > "$tmp_dir/bad_transitive.zed" << 'EOF'
import helper.{omit};
main() -> int = 0;
EOF
  if run_check "$tmp_dir/bad_transitive.zed" >/dev/null 2>&1; then
    echo "FAIL [self-test]: expected transitive disallowed-folder import to fail" >&2
    exit 1
  fi
  echo "PASS [self-test]: transitive disallowed-folder import rejected"

  echo "PASS: check_w105_tree_shake_imports.sh self-test complete."
  exit 0
fi

run_check "$ENTRY"
