#!/usr/bin/env bash
# RED-then-GREEN verification for CLAUDE_AUDIT Delta 14 W26, W27, W28:
#   W26: Reconcile zed/grammar/zed.ebnf with lexical.peg, syntax.peg, and real compiler.
#   W27: Byte-identical parity between editors/textmate/zed.tmLanguage.json and
#        zed/tooling/vscode_ext/syntaxes/zed.tmLanguage.json, enforced in verify_grammar.mjs.
#   W28: Remove invalid lexer-rejected float suffixes (f4, fp4, nf4) from
#        constant.numeric.float.zed in both editor grammar copies.
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "${SCRIPT_DIR}/../.." && pwd)"

EBNF="${REPO_ROOT}/zed/grammar/zed.ebnf"
LEX_PEG="${REPO_ROOT}/zed/grammar/lexical.peg"
TM_GRAMMAR="${REPO_ROOT}/editors/textmate/zed.tmLanguage.json"
VS_GRAMMAR="${REPO_ROOT}/zed/tooling/vscode_ext/syntaxes/zed.tmLanguage.json"
TM_LANGCFG="${REPO_ROOT}/editors/textmate/language-configuration.json"
VS_LANGCFG="${REPO_ROOT}/zed/tooling/vscode_ext/language-configuration.json"
TM_SNIPPETS="${REPO_ROOT}/editors/textmate/snippets/zed.json"
VS_SNIPPETS="${REPO_ROOT}/zed/tooling/vscode_ext/snippets/zed.json"
VERIFY_MJS="${REPO_ROOT}/editors/textmate/verify_grammar.mjs"

ZEDC_BIN="${ZEDC_BIN:-${ZED_COMPILER:-${ZEDC:-}}}"
if [ -z "${ZEDC_BIN}" ]; then
  if [ -x "/tmp/stage2_latest" ]; then
    ZEDC_BIN="/tmp/stage2_latest"
  elif [ -x "/working_dir/stage2_latest" ]; then
    ZEDC_BIN="/working_dir/stage2_latest"
  elif command -v zedc >/dev/null 2>&1; then
    ZEDC_BIN="$(command -v zedc)"
  fi
fi

FAIL=0
pass() { echo "PASS: $*"; }
fail() { echo "FAIL: $*" >&2; FAIL=$((FAIL + 1)); }

echo "=== W27: TextMate <-> VS Code grammar parity & verify_grammar.mjs enforcement ==="
if cmp -s "${TM_GRAMMAR}" "${VS_GRAMMAR}"; then
  pass "W27: zed.tmLanguage.json byte-identical between editors/textmate and zed/tooling/vscode_ext"
else
  fail "W27: zed.tmLanguage.json drift between editors/textmate and zed/tooling/vscode_ext"
fi

if cmp -s "${TM_LANGCFG}" "${VS_LANGCFG}"; then
  pass "W27: language-configuration.json byte-identical"
else
  fail "W27: language-configuration.json drift"
fi

if cmp -s "${TM_SNIPPETS}" "${VS_SNIPPETS}"; then
  pass "W27: snippets/zed.json byte-identical"
else
  fail "W27: snippets/zed.json drift"
fi

if grep -q "zed/tooling/vscode_ext" "${VERIFY_MJS}" && grep -q "zed.tmLanguage.json" "${VERIFY_MJS}"; then
  pass "W27: verify_grammar.mjs compares editors/textmate against zed/tooling/vscode_ext"
else
  fail "W27: verify_grammar.mjs does not compare editors/textmate against zed/tooling/vscode_ext"
fi

echo "=== W28: Editor grammar rejects invalid float suffixes (1.0f99, 1.0fp9, 1.0nf9) and matches lexical.peg ==="
if node - "${TM_GRAMMAR}" "${VS_GRAMMAR}" "${LEX_PEG}" <<'EOF'
const fs = require("node:fs");
const [tmPath, vsPath, lexPath] = process.argv.slice(2);

const lexText = fs.readFileSync(lexPath, "utf8");
const lexLine = lexText.split("\n").find((l) => l.startsWith("FloatSuffix"));
if (!lexLine) throw new Error("FloatSuffix not found in lexical.peg");
const pegSuffixes = Array.from(lexLine.matchAll(/'([A-Za-z0-9_]+)'/g), (m) => m[1]);

for (const [label, gPath] of [["editors/textmate", tmPath], ["vscode_ext", vsPath]]) {
  const g = JSON.parse(fs.readFileSync(gPath, "utf8"));
  const floatRule = g.repository.numbers.patterns.find(
    (p) => p.name === "constant.numeric.float.zed"
  );
  if (!floatRule) throw new Error(`${label}: missing constant.numeric.float.zed rule`);
  const re = new RegExp(floatRule.match, "g");

  for (const bad of ["1.0f99", "1.0fp9", "1.0nf9", "0.5f3", "2.5fp8", "3.0nf8"]) {
    const src = `f() -> f64 = ${bad};`;
    const matches = Array.from(src.matchAll(re), (m) => m[0]);
    if (matches.includes(bad)) {
      throw new Error(`${label}: invalid float literal ${bad} matched constant.numeric.float.zed`);
    }
  }
  for (const suf of pegSuffixes) {
    const lit = `1.0${suf}`;
    const src = `f() -> f64 = ${lit};`;
    const matches = Array.from(src.matchAll(re), (m) => m[0]);
    if (!matches.includes(lit)) {
      throw new Error(`${label}: valid float literal ${lit} did NOT match constant.numeric.float.zed`);
    }
  }
  const annotPatterns = g.repository.annotations.patterns;
  const hasDense = annotPatterns.some((p) => p.name === "storage.modifier.annotation.dense.zed");
  const hasUnboxed = annotPatterns.some((p) => p.name === "storage.modifier.annotation.unboxed.zed");
  if (!hasDense || !hasUnboxed) {
    throw new Error(`${label}: missing @dense or @unboxed annotation highlight rules`);
  }
}
EOF
then
  pass "W28: Both editor grammars reject invalid float suffixes and accept all lexical.peg FloatSuffixes"
else
  fail "W28: Editor grammar float suffix check failed"
fi

echo "=== W26: zed/grammar/zed.ebnf reconciliation & self-consistency ==="
if python3 - "${EBNF}" "${LEX_PEG}" <<'EOF'
import re, sys

ebnf_path, lex_path = sys.argv[1], sys.argv[2]
text = open(ebnf_path, "r", encoding="utf-8").read()

# 1. Header must NOT claim normative status
header = "\n".join(text.splitlines()[:20])
if re.search(r"\bNormative EBNF reference\b", header, re.IGNORECASE):
    raise SystemExit("Header still claims 'Normative EBNF reference'")
if "lexical.peg" not in header or "syntax.peg" not in header:
    raise SystemExit("Header must defer normative authority to lexical.peg and syntax.peg")

# Strip (* ... *) comments to inspect ONLY active productions
active = re.sub(r"\(\*.*?\*\)", "", text, flags=re.DOTALL)

# 2. Must NOT contain unexplained { X }+ notation
if re.search(r"\}\s*\+", active):
    raise SystemExit("Active EBNF still uses unexplained '{ ... }+' notation")

# 3. Must NOT contain rejected type-level packed/hurwitz productions in active grammar
for forbidden in ("DenseArrayType", "UnboxedArrayType", "PackedArrayType", "HurwitzArrayType", "HurwitzType"):
    if re.search(rf"\b{forbidden}\b", active):
        raise SystemExit(f"Active EBNF still includes unimplemented production {forbidden}")

# 4. FloatSuffix in active EBNF must match lexical.peg exactly (no f4/fp4/nf4)
lex_text = open(lex_path, "r", encoding="utf-8").read()
lex_line = next(l for l in lex_text.splitlines() if l.startswith("FloatSuffix"))
peg_suffixes = set(re.findall(r"'([A-Za-z0-9_]+)'", lex_line))

m = re.search(r"FloatSuffix\s*::=\s*(.*?);", active, flags=re.DOTALL)
if not m:
    raise SystemExit("FloatSuffix rule missing from zed.ebnf")
ebnf_suffixes = set(re.findall(r'"([A-Za-z0-9_]+)"', m.group(1)))
if ebnf_suffixes != peg_suffixes:
    raise SystemExit(f"FloatSuffix mismatch: ebnf-peg={ebnf_suffixes - peg_suffixes}, peg-ebnf={peg_suffixes - ebnf_suffixes}")

# 5. Every nonterminal referenced on an RHS must be defined on an LHS
defs = set()
refs = set()
for line_rule in re.split(r";\s*", active):
    line_rule = line_rule.strip()
    if not line_rule or "::=" not in line_rule:
        continue
    lhs, rhs = line_rule.split("::=", 1)
    lhs = lhs.strip()
    defs.add(lhs)
    # Remove quoted literals before scanning identifiers
    rhs_no_str = re.sub(r'"[^"]*"', " ", rhs)
    for ident in re.findall(r"\b[A-Z][A-Za-z0-9_]*\b", rhs_no_str):
        refs.add(ident)

undefined = sorted(refs - defs)
if undefined:
    raise SystemExit(f"Undefined nonterminals in zed.ebnf: {undefined}")

# 6. Check that previously missing compiler-accepted constructs are defined
required_rules = [
    "Import", "Body", "Expr", "Additive",
    "TypeWhere", "TypeFacet", "TypeDiff", "TypeBounds",
    "ArrowParams", "UnitBinding", "MethodDecl", "StructDecl",
    "GrammarBlock", "TestTable",
]
missing = [r for r in required_rules if r not in defs]
if missing:
    raise SystemExit(f"Missing required productions in zed.ebnf: {missing}")

# Verify StructDecl covers grammar and law, and TypeSuffix covers matching grammar
if '"grammar"' not in active or '"law"' not in active or '"matching"' not in active or '"where"' not in active or '"with"' not in active or '"test"' not in active or '"for"' not in active:
    raise SystemExit("Active EBNF missing one of grammar/law/matching/where/with/test/for keywords")
EOF
then
  pass "W26: zed/grammar/zed.ebnf reconciled, non-normative, self-consistent, and aligned with lexical.peg/syntax.peg"
else
  fail "W26: zed/grammar/zed.ebnf reconciliation check failed"
fi

echo "=== W26/W28: Real compiler verification via ${ZEDC_BIN:-<missing>} ==="
if [ -n "${ZEDC_BIN}" ] && [ -x "${ZEDC_BIN}" ]; then
  if python3 - "${ZEDC_BIN}" <<'EOF'
import os, subprocess, sys, tempfile

zedc = sys.argv[1]
dummy = "\ndummy() -> int = 0;\n"

accepted = [
    ("where_int", "type Pos = int where x > 0;" + dummy),
    ("where_paren", "type Pos = (x: int where x > 0);" + dummy),
    ("with_units", "type Meters = f64 with units(m);" + dummy),
    ("with_order", "type Sorted = [int] with order(asc);" + dummy),
    ("diff_type", "type NonZero = int \\ 0;" + dummy),
    ("fn_type_tuple", "type F = (int, int) -> int;" + dummy),
    ("fn_type_named", "type F = (x: int) -> int;" + dummy),
    ("const_untyped", "X = 3;" + dummy),
    ("const_typed", "X: int = 3;" + dummy),
    ("method_decl", "struct V { n: int }\nV.len() -> int = this.n;\n"),
    ("struct_grammar", "struct S grammar { a: u8 }\n" + dummy),
    ("struct_law", "struct S { x: int, law nonneg(s: S) = s.x >= 0 }\n" + dummy),
    ("matching_grammar", 'type Tag = Utf8String matching grammar { "ok" };\n' + dummy),
    ("for_bounds", "type Boxed(K) = K for K in int | f64;\n" + dummy),
    ("test_table", "inc(x: int) -> int = x + 1 test { 1 -> 2 }\n"),
    ("annot_dense_struct", "@dense\nstruct S { x: int }\n" + dummy),
    ("annot_unboxed_struct", "@unboxed\nstruct S { x: int }\n" + dummy),
    ("dense_bool_type", "type A = @dense [bool];" + dummy),
    ("dense_int_range", "type A = @dense [int[0..=7]];" + dummy),
    ("unboxed_vec_ok", "@unboxed\nstruct Vec3 { x: f64 }\ntype A = @unboxed [Vec3];" + dummy),
    ("param_dense_f4", "f(x: @dense [f4]) -> int = 0;\n"),
    ("float_f4", "f() -> f4 = 1.0f4;\n"),
    ("float_fp4", "f() -> fp4 = 1.0fp4;\n"),
    ("float_nf4", "f() -> nf4 = 1.0nf4;\n"),
    ("float_f4e2m1", "f() -> f4e2m1 = 1.0f4e2m1;\n"),
    ("float_bf16", "f() -> bf16 = 1.0bf16;\n"),
    ("float_f16", "f() -> f16 = 1.0f16;\n"),
    ("float_f32", "f() -> f32 = 1.0f32;\n"),
    ("float_f64", "f() -> f64 = 1.0f64;\n"),
    ("type_quat", "type A = [quat(f64)];" + dummy),
    ("type_oct", "type A = [oct(f64); 8];" + dummy),
]

rejected = [
    ("unboxed_vec_missing_annot", "struct Vec3 { x: f64 }\ntype A = @unboxed [Vec3];" + dummy),
    ("unboxed_rc_struct", "@unboxed\nstruct BadS { s: Utf8String }\n" + dummy),
    ("dense_str_type", "type A = @dense [Utf8String];" + dummy),
    ("dense_non_array", "type A = @dense bool;" + dummy),
    ("dense_float_map_key", "type A = Map(@dense [f32], int);" + dummy),
    ("lit_f99", "f() -> f64 = 1.0f99;\n"),
    ("lit_fp9", "f() -> f64 = 1.0fp9;\n"),
    ("lit_nf9", "f() -> f64 = 1.0nf9;\n"),
    ("lit_f4_as_f64", "f() -> f64 = 1.0f4;\n"),
]

env = dict(os.environ)
env["ZED_S1_VERIFY_LIVE_ZERO"] = "1"
env["ZED_RT_STRICT"] = "1"

with tempfile.TemporaryDirectory() as td:
    for name, src in accepted:
        p = os.path.join(td, f"ok_{name}.zed")
        with open(p, "w", encoding="utf-8") as f:
            f.write(src)
        r = subprocess.run([zedc, "check", p], capture_output=True, text=True, env=env)
        if r.returncode != 0:
            raise SystemExit(f"Expected ACCEPTED case {name} to pass check, got rc={r.returncode}: {r.stdout}{r.stderr}")

    for name, src in rejected:
        p = os.path.join(td, f"bad_{name}.zed")
        with open(p, "w", encoding="utf-8") as f:
            f.write(src)
        r = subprocess.run([zedc, "check", p], capture_output=True, text=True, env=env)
        if r.returncode == 0:
            raise SystemExit(f"Expected REJECTED case {name} to fail check, but it passed!")
EOF
  then
    pass "W26/W28: Real compiler check verified 31 accepted forms and 9 rejected forms"
  else
    fail "W26/W28: Real compiler verification failed"
  fi
else
  fail "W26/W28: ZEDC_BIN not found; cannot run real compiler check"
fi

echo "=== W27: VS Code extension smoke & audit regression suites ==="
VSCODE_TEST_PATH="${PATH}"
if _path_zedc="$(command -v zedc 2>/dev/null || true)" && [ -n "${_path_zedc}" ]; then
  _path_zedc_ver="$("${_path_zedc}" --version 2>/dev/null || true)"
  case "${_path_zedc_ver}" in
    *" 0.9.0"*|*" 0.8."*)
      _stale_dir="$(dirname "${_path_zedc}")"
      VSCODE_TEST_PATH="$(printf '%s' "${PATH}" | tr ':' '\n' | grep -Fxv "${_stale_dir}" | paste -sd ':' -)"
      ;;
  esac
fi
if PATH="${VSCODE_TEST_PATH}" node "${REPO_ROOT}/zed/tooling/vscode_ext/test/smoke.test.js" && \
   PATH="${VSCODE_TEST_PATH}" node "${REPO_ROOT}/zed/tooling/vscode_ext/test/audit_regressions.test.js"; then
  pass "W27: vscode_ext smoke.test.js and audit_regressions.test.js passed"
else
  fail "W27: vscode_ext test suite failed"
fi

if [ "${FAIL}" -ne 0 ]; then
  echo "RESULT: FAILED (${FAIL} check(s) failed)" >&2
  exit 1
fi
echo "RESULT: ALL W26-W28 GRAMMAR SYNC RTG CHECKS PASSED (0 failures)"
