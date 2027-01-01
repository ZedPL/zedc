#!/usr/bin/env bash
# Every mention of `m.stdin` must see the same lines: `fd 0` is read once and the list is kept.
# Before the fix each mention read the descriptor again, so the second one saw an empty list.
#
# Usage: ZEDC=<path to zedc> bash scripts/tests/test_claude_p102_stdin_read_once_rtg.sh
set -u
ZEDC="${ZEDC:-build/zedc}"
T="$(mktemp -d "${TMPDIR:-/tmp}/p102.XXXXXX")" || exit 2
fails=0

cat > "$T/twice.zed" <<'Z'
PortCaps = [#io];

main(m: MainArgs) -> int {
    xs = m.stdin;
    ys = xs.push("mine");
    b = m.stdin[1] else (#badEncoding | #ioError | #outOfBounds) -> @sentinel "?";
    m.stdout <- "${xs.len} ${ys.len} ${m.stdin.len} ${b} ${m.stdin.concat("|")}";
    0
}
Z
cat > "$T/domain.zed" <<'Z'
PortCaps = [#io];

main(m: MainArgs) -> int {
    n = loop t {
        initial .n = 0;
        .n' = .n + 1;
        while t in m.stdin::domain;
    }.n;
    m.stdout <- "${n}";
    0
}
Z
cat > "$T/par.zed" <<'Z'
PortCaps = [#io];

main(m: MainArgs) -> int {
    ns = parMap(for i in 0..<64 { i }, (i: int) -> i + m.stdin.len, 8);
    m.stdout <- "${ns.sum}";
    0
}
Z
# Threads that take, extend and release the shared lines; reference counts are not atomic, so a list that is not
# pinned makes some of these runs crash, leak or print another thread's text.
cat > "$T/race.zed" <<'Z'
PortCaps = [#io];

one(m: MainArgs, i: int) -> int {
    s = m.stdin[i mod 3] else (#badEncoding | #ioError | #outOfBounds) -> @sentinel "?";
    xs = m.stdin.push(s ++ "z");
    last = xs[3] else #outOfBounds -> @sentinel "";
    last.len + s.len
}

main(m: MainArgs) -> int {
    ns = parMap(for i in 0..<96 { i }, (i: int) -> one(m, i), 8);
    m.stdout <- "${ns.sum} ${m.stdin.concat("|")}";
    0
}
Z
cat > "$T/unused.zed" <<'Z'
PortCaps = [#io];

main(m: MainArgs) -> int {
    m.stdout <- "${m.args.len}";
    0
}
Z

# run <program> <opt> <stdin text> <expected stdout>
run() {
    local got rc
    got="$(printf "$3" | ZED_RT_STRICT=1 ZED_S1_VERIFY_LIVE_ZERO=1 timeout 20 "$T/$1$2" 2>&1)"
    rc=$?
    if [ "$rc" = 0 ] && [ "$got" = "$4" ]; then
        echo "ok   $1 $2"
    else
        echo "FAIL $1 $2: rc=$rc got '$got', want '$4'"
        fails=$((fails + 1))
    fi
}

for o in -O0 -O3; do
    for p in twice domain par race unused; do
        if ! timeout 55 "$ZEDC" build "$T/$p.zed" "$o" -o "$T/$p$o" > "$T/log" 2>&1; then
            echo "FAIL build $p $o: $(head -c 400 "$T/log")"
            fails=$((fails + 1))
        fi
    done
    run twice "$o" 'one\ntwo\r\nthree' '3 4 3 two one|two|three'
    run twice "$o" '' '0 1 0 ? '
    run domain "$o" 'one\ntwo\nthree\n' '3'
    run domain "$o" '' '0'
    run par "$o" 'a\nb\n' '2144'
    run unused "$o" 'x\n' '1'
    before=$fails
    for _ in $(seq 150); do run race "$o" 'a\nbb\n\nccc' '384 a|bb||ccc' | grep FAIL; done | sort | uniq -c > "$T/race$o.txt"
    if [ -s "$T/race$o.txt" ]; then
        echo "FAIL race $o, 150 runs:"; cat "$T/race$o.txt"
        fails=$((before + 1))
    else
        echo "ok   race $o, 150 runs"
    fi
done
echo "failures: $fails"
[ "$fails" = 0 ]
