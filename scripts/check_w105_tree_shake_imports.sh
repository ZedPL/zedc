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
        for lineno, mod in _scan_zed_imports(fh.read()):
            mod = mod.rstrip(".")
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
