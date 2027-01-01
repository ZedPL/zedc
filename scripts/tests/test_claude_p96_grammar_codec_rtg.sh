#!/usr/bin/env bash
# Red-Then-Green regression test: `parseText`, `parseBytes` and `serializeText` of grammar types.
#  - A grammar the compiler cannot build a parser for was accepted, and `parseText` then returned its own input,
#    re-encoded, as a successful parse of any text. It has to be a compile error.
#  - `int`, `f64`, `bool` and fixed-width fields of a text grammar held a text slice but were typed as numbers:
#    reading one gave an address, and `serializeText` of a constructed value crashed.
#
# Usage: ZEDC=<compiler> scripts/tests/test_claude_p96_grammar_codec_rtg.sh
# LEVELS picks the optimization levels (default "0 3") and ZED_PURE_RT_ARCHIVE the runtime. Programs stay in a
# fresh directory under ${TMPDIR:-/tmp}; the script deletes nothing.
set -euo pipefail

ZEDC="${ZEDC:?set ZEDC to the zedc compiler under test}"
WORK="$(mktemp -d "${TMPDIR:-/tmp}/zed_claude_p96.XXXXXX")"
LEVELS="${LEVELS:-0 3}"
FAILS=0
export ZED_NO_CACHE=1

# check <name> <output|reject> <declarations> <statements of main>
check() {
  local name="$1" want="$2" opt got status
  cat > "$WORK/$name.zed" <<PROG
PortCaps = [#io];

type W = Utf8String matching grammar { alpha+ };

$3

main(m: MainArgs) -> int {
    $4
    0
}
PROG
  for opt in $LEVELS; do
    if ! timeout 60 "$ZEDC" build "-O$opt" "$WORK/$name.zed" -o "$WORK/$name.bin" > "$WORK/$name.log" 2>&1; then
      got=failed
      if command grep -aq 'is not supported: the grammar of' "$WORK/$name.log"; then got=reject; fi
    else
      status=0
      got="$(ZED_RT_STRICT=1 ZED_S1_VERIFY_LIVE_ZERO=1 timeout 20 "$WORK/$name.bin" 2>&1)" || status=$?
      if [ "$status" -ne 0 ]; then got="$got (exit $status)"; fi
    fi
    if [ "$got" = "$want" ]; then echo "[PASS] $name -O$opt: $got"; continue; fi
    echo "[FAIL] $name -O$opt: $(printf '%q' "$got"), want $want"
    FAILS=$((FAILS + 1))
  done
}

# show <type> <expression for a parsed value r>: declares `show(s)`, which parses [s].
show() {
  printf 'show(s: Utf8String) -> Utf8String = match %s.parseText(s) {\n' "$1"
  printf '    #syntaxError(pos:) -> "error ${pos.serializeText}|",\n    r -> %s ++ "|",\n};\n' "$2"
}

# Scalar fields are converted to the declared type and print back as the same text.
check ints '-19 (1,-20)|error 3|' "struct V grammar { \"(\" x: int \",\" y: int \")\" }
$(show V '(r.x + r.y).serializeText ++ " " ++ r.serializeText')" \
  'm.stdout <- show("(1, -20)") ++ show("(1,x)");'
check floats '3.75|error 3|' "struct V grammar { \"(\" x: f64 \",\" y: f64 \")\" }
$(show V '(r.x + r.y).serializeText')" \
  'm.stdout <- show("(1.5, 2.25)") ++ show("(1,x)");'
check bool_u8 'T7 true;7|error 6|error 0|' "struct V grammar { b: bool \";\" u: u8 }
$(show V '(if r.b then "T" else "F") ++ r.u.serializeText ++ " " ++ r.serializeText')" \
  'm.stdout <- show("true; 7") ++ show("false;300") ++ show("maybe;1");'
check constructed '(1,2)' 'struct V grammar { "(" x: int "," y: int ")" }' \
  'm.stdout <- V(x: 1, y: 2).serializeText;'

# Grammars without a compiled parser are rejected.
check repeated_field reject "struct L grammar { \"[\" xs: W* sep \",\" \"]\" }
$(show L 'r.serializeText')" 'm.stdout <- show("[a, b") ++ show("nonsense");'
check optional_field reject "struct L grammar { \"<\" x: W? \">\" }
$(show L 'r.serializeText')" 'm.stdout <- show("<1>");'
check recursive reject "struct P grammar { \"(\" x: T \")\" }
type T = P | W;
$(show T 'r.serializeText')" 'm.stdout <- show("((a)") ++ show("1");'

# Controls: these parsed correctly before.
check token 'ok abc|error 2|' "$(show W '"ok " ++ r')" 'm.stdout <- show("abc") ++ show("ab1");'
check text_fields 'b a|error 2|' "struct G grammar { x: W \"=\" y: W }
$(show G 'r.y ++ " " ++ r.x')" 'm.stdout <- show("a = b") ++ show("a=1");'

echo "----"
if [ "$FAILS" -ne 0 ]; then
  echo "FAILED: $FAILS checks (programs in $WORK)"
  exit 1
fi
echo "PASS"
