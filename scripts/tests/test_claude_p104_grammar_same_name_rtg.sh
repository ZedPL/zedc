#!/usr/bin/env bash
# Red-Then-Green regression test: two modules that declare grammar types of the same name.
# The compiler looked a grammar up by its bare name and took the first match in any module, so a value of one
# module's struct was printed or parsed with the other module's grammar.
#
# Usage: ZEDC=<compiler> scripts/tests/test_claude_p104_grammar_same_name_rtg.sh
# LEVELS picks the optimization levels (default "0 3") and ZED_PURE_RT_ARCHIVE the runtime. Programs stay in a
# fresh directory under ${TMPDIR:-/tmp}; the script deletes nothing.
set -euo pipefail

ZEDC="${ZEDC:?set ZEDC to the zedc compiler under test}"
WORK="$(mktemp -d "${TMPDIR:-/tmp}/zed_claude_p104.XXXXXX")"
LEVELS="${LEVELS:-0 3}"
FAILS=0
export ZED_NO_CACHE=1

# Each module has a token alias `W` behind a second alias, a text struct `G`, and a binary struct `P` that nests a
# struct `H` and uses a scalar alias `N`. All of them differ between the two modules.
# module <name> <keyword> <character class> <scalar type of N> <fields of H>
module() {
  cat > "$WORK/$1.zed" <<PROG
//! Test module.

PortCaps = [];

type V = Utf8String matching grammar { $3+ };
type W = V;
type N = $4 with endian(#big);

struct G grammar { "$2" x: W }
struct H grammar { $5 }
struct P grammar { h: H n: N }

/// Parses and prints.
$1_text(s: Utf8String) -> Utf8String = match G.parseText(s) {
    #syntaxError(pos:) -> "error \${pos.serializeText}",
    g -> g.serializeText,
};

/// Builds a [G].
$1_make(x: Utf8String) -> G = G(x:);

/// Builds a [P].
$1_bin(a: int, n: int) -> P = P(h: H(a:), n:);
PROG
}
module ma aa alpha u16 'a: u8'
module mb bb digit u32 'a: u16 with endian(#big)'

cat > "$WORK/main.zed" <<'PROG'
PortCaps = [#io];

import ma.{W, ma_text, ma_make, ma_bin};
import mb.{mb_text, mb_make, mb_bin};

/// Uses the token alias of `ma` inside a grammar of this module.
struct Q grammar { "q" x: W }

q(s: Utf8String) -> Utf8String = match Q.parseText(s) {
    #syntaxError(pos:) -> "error ${pos.serializeText}",
    g -> g.serializeText,
};

main(m: MainArgs) -> int {
    m.stdout <- [ma_text("aa q"), ma_text("aa 1"), mb_text("bb 12"), mb_text("bb q")].concat(",") ++ "\n";
    m.stdout <- ma_make("q").serializeText ++ "," ++ mb_make("12").serializeText ++ "\n";
    m.stdout <- ma_bin(1, 2).serializeBytes.len.serializeText ++ ",";
    m.stdout <- mb_bin(1, 2).serializeBytes.len.serializeText ++ "\n";
    m.stdout <- q("q abc") ++ "," ++ q("q 12") ++ "\n";
    0
}
PROG
WANT=$'aa q,error 3,bb 12,error 3\naa q,bb 12\n3,6\nq abc,error 2'

for opt in $LEVELS; do
  if ! timeout 60 "$ZEDC" build "-O$opt" "$WORK/main.zed" -o "$WORK/main.bin" > "$WORK/main.log" 2>&1; then
    got="does not build: $(command head -n 1 "$WORK/main.log")"
  else
    status=0
    got="$(ZED_RT_STRICT=1 ZED_S1_VERIFY_LIVE_ZERO=1 timeout 20 "$WORK/main.bin" 2>&1)" || status=$?
    if [ "$status" -ne 0 ]; then got="$got (exit $status)"; fi
  fi
  if [ "$got" = "$WANT" ]; then echo "[PASS] -O$opt"; continue; fi
  echo "[FAIL] -O$opt:"
  diff <(printf '%s\n' "$got") <(printf '%s\n' "$WANT") || true
  FAILS=$((FAILS + 1))
done

echo "----"
if [ "$FAILS" -ne 0 ]; then
  echo "FAILED: $FAILS levels (programs in $WORK)"
  exit 1
fi
echo "PASS"
