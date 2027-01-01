#!/usr/bin/env bash
# Red-Then-Green regression test: `m.stdin` with input that is not valid UTF-8.
# `m.stdin` is a list of `Utf8String`, but the runtime did not check the bytes, so a program got invalid text.
# It must end with status 1 and a message. Valid text of every sequence length must still arrive unchanged.
#
# Usage: ZEDC=<compiler> scripts/tests/test_claude_p119_stdin_utf8_rtg.sh
# LEVELS picks the optimization levels (default "0 3") and ZED_PURE_RT_ARCHIVE the runtime. Programs stay in a
# fresh directory under ${TMPDIR:-/tmp}; the script deletes nothing.
set -euo pipefail

ZEDC="${ZEDC:?set ZEDC to the zedc compiler under test}"
WORK="$(mktemp -d "${TMPDIR:-/tmp}/zed_claude_p119.XXXXXX")"
LEVELS="${LEVELS:-0 3}"
FAILS=0
export ZED_NO_CACHE=1

pass() { echo "PASS $1"; }
fail() { echo "FAIL $1"; FAILS=$((FAILS + 1)); }

cat > "$WORK/echo.zed" <<'PROG'
PortCaps = [#io];

main(m: MainArgs) -> int {
    xs = m.stdin;
    m.stdout <- "${xs.len}:" ++ xs.concat("|");
    0
}
PROG

# feed <name> <level> <printf format of the input>: runs the program; sets OUT, ERR and RC
feed() {
  printf "$3" > "$WORK/$1.in"
  RC=0
  ZED_RT_STRICT=1 ZED_S1_VERIFY_LIVE_ZERO=1 timeout 20 "$WORK/echo.$2" < "$WORK/$1.in" \
    > "$WORK/$1.$2.out" 2> "$WORK/$1.$2.err" || RC=$?
  OUT="$(tr '\0' '~' < "$WORK/$1.$2.out")"
  ERR="$(cat "$WORK/$1.$2.err")"
}

valid() {
  feed "$1" "$2" "$3"
  if [ "$RC" = 0 ] && [ "$OUT" = "$(printf "$4")" ]; then pass "$1 -O$2"; else fail "$1 -O$2: exit $RC, output: $OUT"; fi
}

invalid() {
  feed "$1" "$2" "$3"
  if [ "$RC" = 1 ] && [ -z "$OUT" ] && [ "$ERR" = "standard input: invalid UTF-8" ]; then pass "$1 -O$2"; else
    fail "$1 -O$2: expected exit 1 and the message, got exit $RC, output: $(printf %q "$OUT")"
  fi
}

for l in $LEVELS; do
  if ! timeout 55 "$ZEDC" build "$WORK/echo.zed" "-O$l" -o "$WORK/echo.$l" > "$WORK/build.$l.log" 2>&1; then
    fail "-O$l: does not build: $(head -n 1 "$WORK/build.$l.log")"; continue
  fi
  valid empty "$l" '' '0:'
  valid ascii "$l" 'a\r\nb\n' '2:a|b'
  valid two_to_four_bytes "$l" '\xc3\xa9\n\xe2\x82\xac\n\xf0\x9f\x98\x80' '3:\xc3\xa9|\xe2\x82\xac|\xf0\x9f\x98\x80'
  valid limits "$l" '\xc2\x80\xe0\xa0\x80\xed\x9f\xbf\xf0\x90\x80\x80\xf4\x8f\xbf\xbf\n' \
    '1:\xc2\x80\xe0\xa0\x80\xed\x9f\xbf\xf0\x90\x80\x80\xf4\x8f\xbf\xbf'
  invalid byte_ff "$l" 'ok\n\xff\n'
  invalid lone_continuation "$l" 'a\x80b\n'
  invalid overlong "$l" '\xc0\xaf\n'
  invalid surrogate "$l" '\xed\xa0\x80\n'
  invalid above_10ffff "$l" '\xf4\x90\x80\x80\n'
  invalid cut_by_newline "$l" '\xe2\x82\nx\n'
  invalid cut_by_end "$l" 'abc\xe2\x82'
done

echo "p119: $FAILS failure(s)"
[ "$FAILS" = 0 ]
