#!/usr/bin/env bash
# Red-Then-Green regression test: a function whose body only has effects returns `()`. Before the
# fix a declared `-> ()` was rejected with "expected `()`, got `void`", and so was every such function without a
# declared result once the result was inferred.
#
# Usage: ZEDC=<compiler> scripts/tests/test_claude_p64_effect_only_unit_result_rtg.sh
# Programs and binaries stay in a fresh directory under ${TMPDIR:-/tmp}; the script deletes nothing.
set -euo pipefail

ZEDC="${ZEDC:?set ZEDC to the zedc compiler under test}"
WORK="$(mktemp -d "${TMPDIR:-/tmp}/zed_claude_p64.XXXXXX")"
FAILS=0

# check <name> <expected "<exit code>:<stdout>", or "reject: <text of the error>">   (the program is read from stdin)
check() {
  local name="$1" want="$2" got opt r
  { printf 'PortCaps = [];\n\n'; command cat; } > "$WORK/$name.zed"
  for opt in -O0 -O3; do
    r=0
    if timeout 60 "$ZEDC" build "$opt" "$WORK/$name.zed" -o "$WORK/$name.bin" > "$WORK/$name.log" 2>&1; then
      got="$(ZED_RT_STRICT=1 ZED_S1_VERIFY_LIVE_ZERO=1 timeout 20 "$WORK/$name.bin" 2>&1)" || r=$?
      got="$r:$got"
    elif [ "${want#reject: }" != "$want" ] && command grep -aqF -- "${want#reject: }" "$WORK/$name.log"; then
      got="$want"
    else
      got="other build failure"
    fi
    if [ "$got" = "$want" ]; then
      echo "[PASS] $name $opt: $got"
    else
      echo "[FAIL] $name $opt: got '$got', want '$want'"
      command tail -n 3 "$WORK/$name.log"
      FAILS=$((FAILS + 1))
    fi
  done
}

check main_unannotated '0:hi' <<'ZED'
main(m: MainArgs) {
    m.stdout <- "hi\n";
}
ZED

check main_unit '0:hi' <<'ZED'
main(m: MainArgs) -> () {
    m.stdout <- "hi\n";
}
ZED

check main_branches '0:one' <<'ZED'
main(m: MainArgs) {
    if m.args.len > 1 { m.stdout <- "many\n"; } else { m.stdout <- "one\n"; }
}
ZED

check helper_unit '7:hi' <<'ZED'
say(m: MainArgs) -> () {
    m.stdout <- "hi\n";
}

main(m: MainArgs) -> int {
    _ = say(m);
    7
}
ZED

check helper_unannotated '7:hi' <<'ZED'
say(m: MainArgs) {
    m.stdout <- "hi\n";
}

main(m: MainArgs) -> int {
    _ = say(m);
    7
}
ZED

check helper_alias '7:hi' <<'ZED'
type Nothing = ();

say(m: MainArgs) -> Nothing {
    m.stdout <- "hi\n";
}

main(m: MainArgs) -> int {
    _ = say(m);
    7
}
ZED

check helper_union '7:hi' <<'ZED'
say(m: MainArgs, n: int) -> () | #tooMany {
    if n > 1 { #tooMany } else {
        m.stdout <- "hi\n";
    }
}

main(m: MainArgs) -> int = match say(m, m.args.len) { #tooMany -> 1, _ -> 7 };
ZED

check int_result_still_needs_a_value 'reject: type mismatch in return value: expected `int`' <<'ZED'
say(m: MainArgs) -> int {
    m.stdout <- "hi\n";
}

main(m: MainArgs) -> int = say(m);
ZED

check text_result_still_needs_a_value 'reject: type mismatch in return value: expected' <<'ZED'
say(m: MainArgs) -> Utf8String {
    m.stdout <- "hi\n";
}

main(m: MainArgs) -> int = say(m).len;
ZED

[ "$FAILS" -eq 0 ] || { echo "$FAILS check(s) failed (files in $WORK)"; exit 1; }
echo "all checks passed"
