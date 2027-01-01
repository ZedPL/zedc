#!/usr/bin/env bash
# End-to-end Red-Then-Green regression test for CLAUDE_AUDIT.md Items 88, 87, 56, and 116.
# Usage: ZEDC=<compiler> scripts/tests/test_v37m_item88_87_56_116_rtg.sh
set -euo pipefail

ZEDC="${ZEDC:?set ZEDC to the zedc compiler under test}"
LEVELS="${LEVELS:-0 2}"
WORK="$(mktemp -d "${TMPDIR:-/tmp}/w06_e2e_88_87_56_116.XXXXXX")"
trap 'rm -rf --one-file-system --preserve-root=all "$WORK"' EXIT
export ZED_NO_CACHE=1

FAILS=0
pass() { echo "[PASS] $1"; }
fail() { echo "[FAIL] $1"; FAILS=$((FAILS + 1)); }

run_pos() {
  local name="$1" lv="$2" want="$3" out rc=0
  if ! timeout 60 "$ZEDC" build "-O$lv" "$WORK/$name.zed" -o "$WORK/$name.O$lv" > "$WORK/$name.O$lv.log" 2>&1; then
    fail "$name -O$lv: build failed: $(grep -a -m1 error "$WORK/$name.O$lv.log" || tail -n 3 "$WORK/$name.O$lv.log")"
    return
  fi
  out="$(ZED_RT_STRICT=1 ZED_S1_VERIFY_LIVE_ZERO=1 timeout 20 "$WORK/$name.O$lv" 2>&1)" || rc=$?
  if [ "$rc" = 0 ] && [ "$out" = "$want" ]; then
    pass "$name -O$lv: $out"
  else
    fail "$name -O$lv: rc=$rc got='$out' want='$want'"
  fi
}

run_neg() {
  local name="$1" want_re="$2"
  if timeout 60 "$ZEDC" build -O0 "$WORK/$name.zed" -o "$WORK/$name.bin" > "$WORK/$name.log" 2>&1; then
    fail "$name: unexpectedly built!"
    return
  fi
  if grep -aqE "$want_re" "$WORK/$name.log"; then
    pass "$name: rejected ($(grep -a -m1 -E "$want_re" "$WORK/$name.log"))"
  else
    fail "$name: wrong error: $(tail -n 3 "$WORK/$name.log")"
  fi
}

# --- Item 88: Generic struct type args (positive) ---
cat > "$WORK/item88_pos.zed" <<'ZED'
PortCaps = [#io];

struct Box(T) { v: T }
struct Pair(A, B) { first: A, second: B }

get(b: Box(T)) -> T = b.v;
wrap(x: T) -> Box(T) = Box(v: x);
Box.get() -> T = this.v;
Box.replace(nv: U) -> Box(U) = Box(v: nv);
get2(b: Box(Box(T))) -> T = get(get(b));
fst(p: Pair(A, B)) -> A = p.first;
snd(p: Pair(A, B)) -> B = p.second;
swap(p: Pair(A, B)) -> Pair(B, A) = Pair(first: p.second, second: p.first);
unwrap_or(opt: Box(T) | #none, fallback: T) -> T = match opt {
    #none -> fallback,
    Box(v: x) -> x,
};

main(m: MainArgs) -> int {
    n = m.args.len;
    bi = Box(v: 40 + n);
    bf = wrap(1.5);
    bs = Box(v: "hi_${n}");
    bb = Box(v: 9223372036854775808 + n);
    bn = Box(v: Box(v: 99 + n));
    p = Pair(first: 7 + n, second: "zed");
    q = swap(p);
    bi2 = bi with { v = bi.get() + 2 };
    b_str = bi.replace("rep_${n}");
    opt1: Box(int) | #none = Box(v: 12);
    opt2: Box(int) | #none = #none;
    m.stdout <- [
        "${get(bi)}|${bi.get()}|${bi2.v}",
        "${bf.get()}|${get(bf)}",
        "${get(bs)}|${bs.get()}|${b_str.get()}",
        "${get(bb)}",
        "${get2(bn)}|${bn.get().get()}",
        "${fst(p)}:${snd(p)}|${fst(q)}:${snd(q)}",
        "${unwrap_or(opt1, -1)}|${unwrap_or(opt2, -1)}",
        bi.serializeText ++ "|" ++ p.serializeText,
        "${bi == Box(v: 40 + n)}|${bi == bi2}",
    ].concat("\n");
    0
}
ZED

# --- Item 88: Negative controls ---
cat > "$WORK/item88_neg_arg.zed" <<'ZED'
PortCaps = [];
struct Box(T) { v: T }
take_int(b: Box(int)) -> int = b.v;
main() -> int = take_int(Box(v: "nope"));
ZED

cat > "$WORK/item88_neg_ctor.zed" <<'ZED'
PortCaps = [];
struct Same(T) { a: T, b: T }
main() -> int { s = Same(a: 1, b: "x"); 0 }
ZED

cat > "$WORK/item88_neg_call.zed" <<'ZED'
PortCaps = [];
struct Box(T) { v: T }
same_box(a: Box(T), b: Box(T)) -> T = a.v;
main() -> int { _ = same_box(Box(v: 1), Box(v: "x")); 0 }
ZED

# --- Item 87: Comparison on unconstrained T (positive + negative) ---
cat > "$WORK/item87_pos.zed" <<'ZED'
PortCaps = [#io];
same_by(x: T, y: T, eq: (T, T) -> bool) -> bool = eq(x, y);
less_by(x: T, y: T, lt: (T, T) -> bool) -> bool = lt(x, y);
is_none(v: T | #none) -> bool = v == #none;
main(m: MainArgs) -> int {
    n = m.args.len;
    a = same_by(n, 1, (x: int, y: int) -> x == y);
    b = same_by("hi", "hi", (x: Utf8String, y: Utf8String) -> x == y);
    c = less_by(1.5, 2.5, (x: f64, y: f64) -> x < y);
    d = is_none(#none);
    e = is_none(42);
    m.stdout <- "${a}|${b}|${c}|${d}|${e}";
    0
}
ZED

for op_pair in "eq:==" "ne:!=" "lt:<" "le:<=" "gt:>" "ge:>="; do
  onm="${op_pair%%:*}"
  osym="${op_pair#*:}"
  cat > "$WORK/item87_neg_${onm}.zed" <<ZED
PortCaps = [];
cmp_t(x: T, y: T) -> bool = x ${osym} y;
main() -> int = if cmp_t(1, 2) then 1 else 0;
ZED
done

# --- Item 56: Bound lambda call-site inference & serializeText #any rejection ---
cat > "$WORK/item56_pos.zed" <<'ZED'
PortCaps = [#io];
main(m: MainArgs) -> int {
    n = m.args.len;
    f = (x) -> x;
    wrap_arr = (x) -> [x];
    id_fn(x) = x;
    pair_swap = (a, b) -> (b, a);
    xs = [];
    mp = {};
    m.stdout <- [
        f(1.5).serializeText,
        wrap_arr(2.25).serializeText,
        id_fn("hi_${n}").serializeText,
        pair_swap(1.5, "ok").serializeText,
        [].serializeText,
        xs.serializeText,
        {}.serializeText,
        mp.serializeText,
        Map().serializeText,
        Set().serializeText,
    ].concat("|");
    0
}
ZED

cat > "$WORK/item56_neg_disagree.zed" <<'ZED'
PortCaps = [#io];
main(m: MainArgs) -> int {
    f = (x) -> x;
    m.stdout <- f(1.5).serializeText ++ f("hi").serializeText;
    0
}
ZED

cat > "$WORK/item56_neg_any_ser.zed" <<'ZED'
PortCaps = [];
main() -> int {
    f = (x) -> x.serializeText;
    0
}
ZED

cat > "$WORK/item56_neg_any_arr_ser.zed" <<'ZED'
PortCaps = [];
main() -> int {
    f = (x) -> [x].serializeText;
    0
}
ZED

# --- Item 116: Map.patch failing-edit atom widening ---
cat > "$WORK/item116_pos.zed" <<'ZED'
PortCaps = [#io];
main(m: MainArgs) -> int {
    n = m.args.len;
    a: Map(Utf8String, int) = { "a" -> 10 + n, "b" -> 20 };
    b: Map(Utf8String, int | #exists | #missing) = a.patch({
        "a" -> #insert(99),
        "b" -> #update((x: int) -> x + 5),
        "c" -> #insert(30),
        "d" -> #delete,
        "e" -> #update((x: int) -> x * 2),
    });
    s: Map(Utf8String, Utf8String) = { "k" -> "v${n}" };
    s2 = s.patch({ "k" -> #insert("dup"), "m" -> #delete, "u" -> #update((t: Utf8String) -> t ++ "!") });
    f: Map(int, f64) = { 1 -> 1.5 };
    f2: Map(int, f64 | #missing) = f.patch({ 1 -> #update((x: f64) -> x * 2.0), 2 -> #delete });
    only_set: Map(Utf8String, int) = a.patch({ "a" -> #set(7), "z" -> #set(8) });
    empty_d: Map(Utf8String, int) = a.patch({});
    m.stdout <- [
        b.serializeText,
        s2.serializeText,
        f2.serializeText,
        only_set.serializeText,
        empty_d.serializeText,
    ].concat("\n");
    0
}
ZED

cat > "$WORK/item116_neg_unwidened.zed" <<'ZED'
PortCaps = [];
need_int_map(m: Map(Utf8String, int)) -> int = m.len;
main() -> int {
    m: Map(Utf8String, int) = { "a" -> 1 };
    need_int_map(m.patch({ "a" -> #insert(2) }))
}
ZED

WANT_88='41|41|43
1.5|1.5
hi_1|hi_1|rep_1
9223372036854775809
100|100
8:zed|zed:8
12|-1
{41}|{8,"zed"}
true|false'

WANT_87='true|true|true|true|false'
WANT_56='1.5|[2.25]|"hi_1"|{"ok",1.5}|[]|[]|{}|{}|{}|{}'
WANT_116='{"a":#exists,"b":25,"c":30,"d":#missing,"e":#missing}
{"k":#exists,"m":#missing,"u":#missing}
{1:3,2:#missing}
{"a":7,"b":20,"z":8}
{"a":11,"b":20}'

for lv in $LEVELS; do
  run_pos item88_pos "$lv" "$WANT_88"
  run_pos item87_pos "$lv" "$WANT_87"
  run_pos item56_pos "$lv" "$WANT_56"
  run_pos item116_pos "$lv" "$WANT_116"
done

run_neg item88_neg_arg 'Box\(int\).*Box\(Utf8String\)|type mismatch'
run_neg item88_neg_ctor 'conflicting types'
run_neg item88_neg_call 'conflicting types'
for onm in eq ne lt le gt ge; do
  run_neg "item87_neg_${onm}" 'unconstrained type parameter'
done
run_neg item56_neg_disagree 'conflicting argument types'
run_neg item56_neg_any_ser 'serializeText'
run_neg item56_neg_any_arr_ser 'serializeText'
run_neg item116_neg_unwidened '#exists|type mismatch'

if [ "$FAILS" -ne 0 ]; then
  echo "$FAILS check(s) failed"
  exit 1
fi
echo "ALL_ITEMS_88_87_56_116_PASS"
