#!/usr/bin/env bash
# Red-Then-Green regression test: `Map.patch` on maps whose values are unions.
# Edit payloads were stored without the union tag, so reading the map back crashed.
#
# Usage: ZEDC=<compiler> scripts/tests/test_claude_p103_map_patch_union_rtg.sh
# LEVELS picks the optimization levels (default "0 3") and ZED_PURE_RT_ARCHIVE the runtime. Programs stay in a
# fresh directory under ${TMPDIR:-/tmp}; the script deletes nothing.
set -euo pipefail

ZEDC="${ZEDC:?set ZEDC to the zedc compiler under test}"
WORK="$(mktemp -d "${TMPDIR:-/tmp}/zed_claude_p103.XXXXXX")"
LEVELS="${LEVELS:-0 3}"
FAILS=0
export ZED_NO_CACHE=1

REPO="$(git -C "$(dirname "$0")" rev-parse --show-toplevel)"
pass() { echo "PASS $1"; }
fail() { echo "FAIL $1"; FAILS=$((FAILS + 1)); }

# runs <name> <level> <expected output>: the program builds, prints that and leaks nothing
runs() {
  local out rc=0
  if ! timeout 55 "$ZEDC" build "$WORK/$1.zed" "-O$2" -o "$WORK/$1.$2" > "$WORK/$1.$2.log" 2>&1; then
    fail "$1 -O$2: does not build: $(grep -a -m1 error "$WORK/$1.$2.log")"; return
  fi
  out="$(ZED_RT_STRICT=1 ZED_S1_VERIFY_LIVE_ZERO=1 timeout 20 "$WORK/$1.$2" < "${4:-$WORK/empty}" 2> /dev/null)" || rc=$?
  if [ "$rc" = 0 ] && [ "$out" = "$3" ]; then pass "$1 -O$2"; else fail "$1 -O$2: exit $rc, output: $out"; fi
}

: > "$WORK/empty"
cat > "$WORK/union.zed" <<'PROG'
//! Every `patch` edit on maps whose values are unions.

PortCaps = [#io];

type Bal = int | #short(by: int) | #exists | #missing;
type Opt = Utf8String | #nil;
type OptW = Opt | #exists | #missing;

local show(v: Bal) -> Utf8String = match v {
    #short(by:) -> "short ${by}",
    #exists -> "exists",
    #missing -> "missing",
    n -> "${n}",
};

local sh_opt(v: OptW) -> Utf8String = match v {
    #nil -> "nil",
    #exists -> "exists",
    #missing -> "missing",
    s -> s,
};

local all(m: Map(Utf8String, Bal)) -> Utf8String = m.keys.map((k: Utf8String) -> "${k}=" ++ show(m.get(k) else #notFound -> #missing))
    .concat(" ");

local opts(m: Map(Utf8String, OptW)) -> Utf8String = m.keys.map((k: Utf8String) -> "${k}=" ++ sh_opt(m.get(k) else #notFound -> #nil))
    .concat(" ");

main(m: MainArgs) -> int {
    n = m.args.len;
    b0: Map(Utf8String, Bal) = { "a" -> n + 9, "b" -> #short(by: n) };
    b1 = b0.patch({ "a" -> #update((b: Bal) -> if b is int { b + 5 } else { b }), "b" -> #delete, "c" -> #insert(n) });
    b2 = b1.patch({ "a" -> #insert(n), "c" -> #set(#short(by: n + 1)), "z" -> #delete });
    b3 = b2.patch({ "q" -> #update((b: Bal) -> if b is int { b - 5 } else { b }), "z" -> #set(3) });
    b4 = b3.patch({ "c" -> #update((_b: Bal) -> n + 40) });
    o0: Map(Utf8String, Opt) = { "x" -> "t${n}", "y" -> #nil };
    o1 = o0.patch({ "x" -> #update((_o: Opt) -> #nil), "y" -> #set("s${n}"), "w" -> #insert("i${n}") });
    o2 = o1.patch({ "w" -> #insert("no"), "v" -> #delete, "u" -> #update((o: OptW) -> o) });
    m.stdout <- [all(b0), all(b1), all(b2), all(b3), all(b4), opts(o0), opts(o1), opts(o2)];
    0
}
PROG

cat > "$WORK/mixed.zed" <<'PROG'
//! `patch` on lists, floats, structs and wide integers inside unions.

PortCaps = [#io];

struct Pt { x: f64, name: Utf8String }

type V = [int] | Pt | f64 | #none;
type VW = V | #exists | #missing;

local sh(v: VW) -> Utf8String = match v {
    #none -> "none",
    #exists -> "exists",
    #missing -> "missing",
    w -> if w is f64 then "${w}" else if w is Pt then "${w.name}@${w.x}" else w.serializeText,
};

local show_m(q: Map(int, VW)) -> Utf8String = q.keys.map((k: int) -> sh(q.get(k) else #notFound -> #none)).concat(" ");

main(m: MainArgs) -> int {
    n = m.args.len;
    a: Map(int, V) = { 1 -> [n, 2], 2 -> Pt(x: 1.5, name: "p${n}") };
    b = a.patch({ 3 -> #insert(2.5) }).patch({ 1 -> #set(Pt(x: 0.5, name: "q${n}")), 4 -> #insert(#none) });
    c = b.patch({ 2 -> #update((v: V | #exists) -> if v is Pt { v.x } else { v }) });
    m.stdout <- [show_m(a), show_m(b), show_m(c)];
    0
}
PROG

cat > "$WORK/plain.zed" <<'PROG'
//! Plain value types widen on failing `#insert`/`#delete`/`#update` edits (Item 116).

PortCaps = [#io];

main(m: MainArgs) -> int {
    n = m.args.len;
    a: Map(Utf8String, Utf8String) = { "a" -> "x${n}", "b" -> "y${n}" };
    b = a.patch({ "a" -> #update((s: Utf8String) -> s ++ "!"), "b" -> #delete, "c" -> #insert("z${n}") });
    c = b.patch({ "a" -> #insert("no"), "q" -> #delete, "r" -> #update((v: Utf8String | #exists | #missing) -> if v is Utf8String { v ++ "?" } else { v }) });
    f: Map(int, f64) = { 1 -> 0.5 };
    g = f.patch({ 1 -> #update((x: f64) -> x * 3.0), 2 -> #set(4.25) });
    e = c.patch({});
    m.stdout <- [b.serializeText, c.serializeText, g.serializeText, e.serializeText];
    0
}
PROG

UNION='a=10 b=short 1
a=15 c=1
a=exists c=short 2 z=missing
a=exists c=short 2 q=missing z=3
a=exists c=41 q=missing z=3
x=t1 y=nil
w=i1 x=nil y=s1
u=missing v=missing w=exists x=nil y=s1'
MIXED='[1,2] p1@1.5
q1@0.5 p1@1.5 2.5 none
q1@0.5 1.5 2.5 none'
PLAIN='{"a":"x1!","c":"z1"}
{"a":#exists,"c":"z1","q":#missing,"r":#missing}
{1:1.5,2:4.25}
{"a":#exists,"c":"z1","q":#missing,"r":#missing}'
LEDGER="$REPO/zed/corpus/19-bank-ledger"
cp "$LEDGER.zed" "$WORK/ledger.zed"

for lv in $LEVELS; do
  runs union "$lv" "$UNION"
  runs mixed "$lv" "$MIXED"
  runs plain "$lv" "$PLAIN"
  runs ledger "$lv" "$(cat "$LEDGER.out")" "$LEDGER.in"
done

if [ "$FAILS" != 0 ]; then echo "$FAILS check(s) failed"; exit 1; fi
echo "all checks passed"
