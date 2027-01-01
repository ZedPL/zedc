#!/usr/bin/env bash
# Red-Then-Green regression test: a union of structs with a text grammar.
#  - `serializeText` of a union value printed a garbage number or the struct's raw fields, not the member's grammar.
#  - `parseText` of a union reported the error position of the last member, not the furthest position reached.
# It also runs the corpus program 30-client-server, which does both, against its expected output.
#
# Usage: ZEDC=<compiler> scripts/tests/test_claude_p100_grammar_union_rtg.sh
# LEVELS picks the optimization levels (default "0 3") and ZED_PURE_RT_ARCHIVE the runtime. Programs stay in a
# fresh directory under ${TMPDIR:-/tmp}; the script deletes nothing.
set -euo pipefail

ZEDC="${ZEDC:?set ZEDC to the zedc compiler under test}"
CORPUS="$(dirname "$(dirname "$(dirname "$(realpath "$0")")")")/zed/corpus"
WORK="$(mktemp -d "${TMPDIR:-/tmp}/zed_claude_p100.XXXXXX")"
LEVELS="${LEVELS:-0 3}"
FAILS=0
export ZED_NO_CACHE=1

# check <name> <source> <stdin file> <expected output file>
check() {
  local name="$1" src="$2" in="$3" want="$4" opt status
  for opt in $LEVELS; do
    if ! timeout 60 "$ZEDC" build "-O$opt" "$src" -o "$WORK/$name.bin" > "$WORK/$name.log" 2>&1; then
      echo "[FAIL] $name -O$opt: does not build: $(command head -n 1 "$WORK/$name.log")"
      FAILS=$((FAILS + 1))
      continue
    fi
    status=0
    ZED_RT_STRICT=1 ZED_S1_VERIFY_LIVE_ZERO=1 timeout 20 "$WORK/$name.bin" < "$in" > "$WORK/$name.out" 2>&1 || status=$?
    if [ "$status" -eq 0 ] && cmp -s "$WORK/$name.out" "$want"; then echo "[PASS] $name -O$opt"; continue; fi
    echo "[FAIL] $name -O$opt (exit $status):"
    diff -a "$WORK/$name.out" "$want" || true
    FAILS=$((FAILS + 1))
  done
}

cat > "$WORK/union.zed" <<'PROG'
PortCaps = [#io];

type W = Utf8String matching grammar { alpha+ };

struct Get grammar { "get" item: W }
struct Buy grammar { "buy" item: W n: int }
type Req = Get | Buy;

pick(n: int) -> Req = if n == 0 then Get(item: "fig") else Buy(item: "pear", n:);

show(s: Utf8String) -> Utf8String = match Req.parseText(s) {
    #syntaxError(pos:) -> "error ${pos.serializeText}",
    r -> r.serializeText,
};

main(m: MainArgs) -> int {
    m.stdout <- pick(0).serializeText ++ "|" ++ pick(-7).serializeText ++ "\n";
    m.stdout <- show("get  apple") ++ "|" ++ show("buy kiwi  12") ++ "\n";
    m.stdout <- show("get 1") ++ "|" ++ show("buy kiwi x") ++ "|" ++ show("sell kiwi") ++ "\n";
    m.stdout <- ["get a", "nope", "buy b 2"].map((s: Utf8String) -> show(s)).concat(";") ++ "\n";
    0
}
PROG
cat > "$WORK/union.want" <<'WANT'
get fig|buy pear -7
get apple|buy kiwi 12
error 4|error 9|error 0
get a;error 0;buy b 2
WANT
: > "$WORK/empty"

check union "$WORK/union.zed" "$WORK/empty" "$WORK/union.want"
check corpus30 "$CORPUS/30-client-server/main.zed" "$CORPUS/30-client-server.in" "$CORPUS/30-client-server.out"

echo "----"
if [ "$FAILS" -ne 0 ]; then
  echo "FAILED: $FAILS checks (programs in $WORK)"
  exit 1
fi
echo "PASS"
