#!/usr/bin/env bash
# Red-Then-Green regression test: set operations on sets whose elements differ only in atoms. The
# result of `union` may hold the atoms of both sets. Before the fix its type listed only those of the receiver, so a
# `match` over it could miss an atom and read it as another one; an intermediate version rejected the call.
#
# Usage: ZEDC=<compiler> scripts/tests/test_claude_p65_atom_set_operations_rtg.sh
# Programs and binaries stay in a fresh directory under ${TMPDIR:-/tmp}; the script deletes nothing.
set -euo pipefail

ZEDC="${ZEDC:?set ZEDC to the zedc compiler under test}"
WORK="$(mktemp -d "${TMPDIR:-/tmp}/zed_claude_p65.XXXXXX")"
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

check union '0:3 true true' <<'ZED'
main(m: MainArgs) -> int {
    (a, b) = ({#red, #green}, {#green, #amber});
    u = a.union(b);
    m.stdout <- "${u.len} ${u.contains(#amber)} ${u.contains(#red)}\n";
    0
}
ZED

check intersect_diff '0:1 1 true true' <<'ZED'
main(m: MainArgs) -> int {
    (a, b) = ({#red, #green}, {#green, #amber});
    (i, d) = (a.intersect(b), a.diff(b));
    m.stdout <- "${i.len} ${d.len} ${i.contains(#green)} ${d.contains(#red)}\n";
    0
}
ZED

check one_atom_each '2:' <<'ZED'
main(m: MainArgs) -> int {
    {#red}.union({#amber}).len
}
ZED

check payload '2:' <<'ZED'
main(m: MainArgs) -> int {
    {#red}.union({#ok(m.args.len), #red}).len
}
ZED

check match_all_atoms '111:' <<'ZED'
main(m: MainArgs) -> int {
    (a, b) = ({#red, #green}, {#green, #amber});
    for c in a.union(b).orderedValues { match c { #red -> 1, #green -> 10, #amber -> 100 } }.sum
}
ZED

check match_misses_atom 'reject: non-exhaustive `match`' <<'ZED'
main(m: MainArgs) -> int {
    (a, b) = ({#red, #green}, {#green, #amber});
    for c in a.union(b).orderedValues { match c { #red -> 1, #green -> 10 } }.sum
}
ZED

check inferred_result '111:' <<'ZED'
both() = {#red, #green}.union({#green, #amber});

main(m: MainArgs) -> int {
    for c in both().orderedValues { match c { #red -> 1, #green -> 10, #amber -> 100 } }.sum
}
ZED

check int_and_atoms '3:' <<'ZED'
main(m: MainArgs) -> int {
    a: Set(int | #red) = {m.args.len, #red};
    b: Set(int | #amber) = {m.args.len, #amber};
    a.union(b).len
}
ZED

check int_and_text 'reject: type mismatch in call to' <<'ZED'
main(m: MainArgs) -> int {
    {m.args.len}.union({"a"}).len
}
ZED

check int_and_int_or_atom 'reject: type mismatch in call to' <<'ZED'
main(m: MainArgs) -> int {
    b: Set(int | #red) = {m.args.len, #red};
    {m.args.len}.union(b).len
}
ZED

check payload_types_differ 'reject: type mismatch in call to' <<'ZED'
main(m: MainArgs) -> int {
    {#ok(m.args.len), #red}.union({#ok("a"), #amber}).len
}
ZED

check payload_and_bare 'reject: type mismatch in call to' <<'ZED'
main(m: MainArgs) -> int {
    {#ok(m.args.len), #red}.union({#ok, #amber}).len
}
ZED

[ "$FAILS" -eq 0 ] || { echo "$FAILS check(s) failed (files in $WORK)"; exit 1; }
echo "all checks passed"
