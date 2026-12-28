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
  if ! command -v node >/dev/null 2>&1; then
    echo "ERROR: node is required" >&2
    return 1
  fi
  node - "$target_entry" << 'NODE'
const fs = require("fs");
const path = require("path");

function isFile(p) {
  try {
    return fs.statSync(p).isFile();
  } catch {
    return false;
  }
}

function isDir(p) {
  try {
    return fs.statSync(p).isDirectory();
  } catch {
    return false;
  }
}

function normPath(p) {
  let n = path.normalize(p);
  while (n.length > 1 && n.endsWith(path.sep)) {
    n = n.slice(0, -1);
  }
  return n;
}

const entry = normPath(process.argv[2]);

// Explicit allowlist of permitted compiler folders (repo-relative 3-segment folder prefixes).
const ALLOWED_FOLDERS = new Set([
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
]);

const FORBIDDEN_SEGMENTS = ["zedi", "zedsh", "interp", "interpreter"];

const SEARCH_ROOTS = ["zed/selfhost", "zed/backend", "zed/prelude", "zed/lib", "zed"];
if (isDir("zed/backend")) {
  for (const ent of fs.readdirSync("zed/backend").sort()) {
    const sub = path.join("zed/backend", ent);
    if (isDir(sub)) SEARCH_ROOTS.push(sub);
  }
}

function isIdentStart(ch) {
  if (!ch) return false;
  const c = ch.charCodeAt(0);
  if ((c >= 65 && c <= 90) || (c >= 97 && c <= 122) || c === 95) return true;
  return c > 127 && /\p{L}/u.test(ch);
}

function isIdentCont(ch) {
  if (!ch) return false;
  const c = ch.charCodeAt(0);
  if ((c >= 65 && c <= 90) || (c >= 97 && c <= 122) || (c >= 48 && c <= 57) || c === 95) {
    return true;
  }
  return c > 127 && /[\p{L}\p{N}]/u.test(ch);
}

function scanZedImports(txt) {
  // Lexical top-level Zed import scanner matching stage1_driver/import_scan.zed (S510).
  const n = txt.length;
  let i = 0;
  let depth = 0;
  let lastSig = "";
  let line = 1;
  const out = [];

  function skipLineC(p) {
    p += 2;
    while (p < n && txt[p] !== "\n" && txt[p] !== "\r") p += 1;
    return p;
  }

  function skipBlkC(p, allowNl) {
    p += 2;
    let nest = 1;
    let nl = 0;
    while (p < n && nest > 0) {
      if (!allowNl && (txt[p] === "\n" || txt[p] === "\r")) break;
      if (txt[p] === "\n") nl += 1;
      if (txt.slice(p, p + 2) === "/*") {
        nest += 1;
        p += 2;
      } else if (txt.slice(p, p + 2) === "*/") {
        nest -= 1;
        p += 2;
      } else {
        p += 1;
      }
    }
    return [p, nl];
  }

  function skipStr(p) {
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
          p += 1;
          sld -= 1;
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
          if (c === "\n") nl += 1;
          p += 1;
        }
      } else {
        if (!allowNl && (c === "\n" || c === "\r")) {
          break;
        } else if (c === "{") {
          topD += 1;
          p += 1;
        } else if (c === "}") {
          topD -= 1;
          p += 1;
        } else if (c === '"') {
          const inT = txt.slice(p, p + 3) === '"""';
          stk.push([topT, topD]);
          topT = inT;
          topD = 0;
          sld = sld + (inT ? 0 : 1);
          p += inT ? 3 : 1;
        } else if (txt.slice(p, p + 2) === "//") {
          p = skipLineC(p);
        } else if (txt.slice(p, p + 2) === "/*") {
          let dnl;
          [p, dnl] = skipBlkC(p, allowNl);
          nl += dnl;
        } else {
          if (c === "\n") nl += 1;
          p += 1;
        }
      }
    }
    return [p, nl];
  }

  function skipWsC(p) {
    let nl = 0;
    while (p < n) {
      const ch = txt[p];
      if (ch === " " || ch === "\t" || ch === "\r" || ch === "\n") {
        if (ch === "\n") nl += 1;
        p += 1;
      } else if (txt.slice(p, p + 2) === "//") {
        p = skipLineC(p);
      } else if (txt.slice(p, p + 2) === "/*") {
        let dnl;
        [p, dnl] = skipBlkC(p, true);
        nl += dnl;
      } else {
        break;
      }
    }
    return [p, nl];
  }

  while (i < n) {
    const c = txt[i];
    if (txt.slice(i, i + 2) === "//") {
      i = skipLineC(i);
    } else if (txt.slice(i, i + 2) === "/*") {
      let dnl;
      [i, dnl] = skipBlkC(i, true);
      line += dnl;
    } else if (c === " " || c === "\t" || c === "\r" || c === "\n") {
      if (c === "\n") line += 1;
      i += 1;
    } else if (c === '"') {
      let dnl;
      [i, dnl] = skipStr(i);
      line += dnl;
      lastSig = '"';
    } else if (c === "(" || c === "{" || c === "[") {
      depth += 1;
      lastSig = c;
      i += 1;
    } else if (c === ")" || c === "}" || c === "]") {
      depth = Math.max(0, depth - 1);
      lastSig = c;
      i += 1;
    } else if (
      depth === 0 &&
      txt.slice(i, i + 6) === "import" &&
      (i === 0 || !isIdentCont(txt[i - 1])) &&
      lastSig !== "#" &&
      lastSig !== "." &&
      lastSig !== "@" &&
      i + 6 < n &&
      (" \t\r\n".includes(txt[i + 6]) ||
        txt.slice(i + 6, i + 8) === "//" ||
        txt.slice(i + 6, i + 8) === "/*")
    ) {
      const impLine = line;
      let [p, dnl] = skipWsC(i + 6);
      line += dnl;
      const segs = [];
      while (p < n && isIdentStart(txt[p])) {
        const s0 = p;
        while (p < n && isIdentCont(txt[p])) p += 1;
        segs.push(txt.slice(s0, p));
        let p2;
        [p2, dnl] = skipWsC(p);
        line += dnl;
        if (p2 < n && txt[p2] === ".") {
          let p3;
          [p3, dnl] = skipWsC(p2 + 1);
          line += dnl;
          if (p3 < n && isIdentStart(txt[p3])) {
            p = p3;
            continue;
          }
          p = p3;
          break;
        }
        p = p2;
        break;
      }
      if (segs.length > 0) {
        out.push([impLine, segs.join(".")]);
      }
      lastSig = p > i ? txt[p - 1] : lastSig;
      i = p;
    } else {
      lastSig = c;
      i += 1;
    }
  }
  return out;
}

function folderPrefix(relPath) {
  const parts = relPath.replaceAll("\\", "/").split("/");
  if (parts.length >= 3) return parts.slice(0, 3).join("/");
  return parts.join("/");
}

function hasForbiddenTopOrFolder(modOrParts) {
  const parts =
    typeof modOrParts === "string"
      ? modOrParts
          .replace(/\.+$/, "")
          .split(".")
          .filter(Boolean)
          .map((p) => p.toLowerCase())
      : modOrParts.filter(Boolean).map((p) => p.toLowerCase());
  if (parts.length === 0) return null;
  const top = parts[0];
  for (const tok of FORBIDDEN_SEGMENTS) {
    if (top === tok || top.startsWith(`${tok}_`)) return tok;
  }
  return null;
}

function resolveMod(curPath, mod) {
  const parts = mod.replace(/\.+$/, "").split(".").filter(Boolean);
  if (parts.length === 0) return null;
  const bases = [path.dirname(curPath), ...SEARCH_ROOTS];
  for (const base of bases) {
    const cand = path.join(base, ...parts) + ".zed";
    if (isFile(cand)) return normPath(cand);
    const cand2 = path.join(base, ...parts, "mod.zed");
    if (isFile(cand2)) return normPath(cand2);
    if (parts.length >= 2) {
      const cand3 = path.join(base, ...parts.slice(0, -1)) + ".zed";
      if (isFile(cand3)) return normPath(cand3);
    }
  }
  return null;
}

const visited = new Set();
const queue = [entry];
let qHead = 0;
const violations = [];
const seenFolders = new Set();

while (qHead < queue.length) {
  const filePath = queue[qHead++];
  if (visited.has(filePath)) continue;
  if (!isFile(filePath)) {
    violations.push(`${filePath}: missing imported file`);
    continue;
  }
  visited.add(filePath);

  // Check folder allowlist for repo-internal paths (skip synthetic /tmp self-test root file itself).
  const norm = filePath.replaceAll("\\", "/");
  if (norm.startsWith("zed/")) {
    const fp = folderPrefix(norm);
    seenFolders.add(fp);
    if (!ALLOWED_FOLDERS.has(fp)) {
      violations.push(`${filePath}: resolved folder '${fp}' is not in ALLOWED_FOLDERS`);
    }
    const relSegs = norm.split("/");
    if (relSegs.length >= 3) {
      const badTok = hasForbiddenTopOrFolder(relSegs.slice(2, 3));
      if (badTok) {
        violations.push(`${filePath}: resolved folder matches forbidden segment '${badTok}'`);
      }
    }
  }

  const content = fs.readFileSync(filePath, "utf8");
  for (const [lineno, rawMod] of scanZedImports(content)) {
    const mod = rawMod.replace(/\.+$/, "");
    const badTok = hasForbiddenTopOrFolder(mod);
    if (badTok) {
      violations.push(
        `${filePath}:${lineno}: forbidden top-level import '${mod}' (matches '${badTok}')`
      );
    }
    const target = resolveMod(filePath, mod);
    if (target === null) {
      // Unresolved import outside allowlisted tree is also a failure unless it is a
      // known std/core builtin module name; fail closed on unknown imports.
      violations.push(`${filePath}:${lineno}: unresolved import '${mod}'`);
    } else {
      const tNorm = target.replaceAll("\\", "/");
      if (tNorm.startsWith("zed/")) {
        const tfp = folderPrefix(tNorm);
        if (!ALLOWED_FOLDERS.has(tfp)) {
          violations.push(
            `${filePath}:${lineno}: import '${mod}' resolves to disallowed folder '${tfp}' (${target})`
          );
        }
      }
      if (!visited.has(target)) {
        queue.push(target);
      }
    }
  }
}

if (violations.length > 0) {
  console.log("FAIL: host_main transitive import graph violates W105FourMainTreeShakeSound:");
  for (const v of violations.slice(0, 40)) {
    console.log("  " + v);
  }
  if (violations.length > 40) {
    console.log(`  ... and ${violations.length - 40} more violation(s)`);
  }
  process.exit(1);
}

console.log(
  `OK: transitive import graph from ${entry} (${visited.size} files across ` +
    `${seenFolders.size} allowlisted folders) has 0 forbidden/disallowed imports.`
);
NODE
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
