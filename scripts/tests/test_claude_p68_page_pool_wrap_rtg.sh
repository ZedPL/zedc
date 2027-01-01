#!/usr/bin/env bash
# A program linked by `zedc build` must send the runtime's `__rt_sys_mmap` and `__rt_sys_munmap` calls
# through the page pool (`--wrap`). Without it every short-lived buffer costs one mmap, one page fault and
# one munmap, at every optimization level.
#
# Usage: ZEDC=<compiler> bash scripts/tests/test_claude_p68_page_pool_wrap_rtg.sh
set -u
ZEDC=${ZEDC:?set ZEDC to the compiler under test}
TIME=/usr/bin/time
[ -x "$TIME" ] || { echo "FAIL: $TIME is needed to count page faults"; exit 1; }
T=$(mktemp -d)
fails=0

cat > "$T/w.zed" <<'Z'
PortCaps = [];

/// Decimal text of [n], built digit by digit in a short-lived list.
local dec(n: int) -> Utf8String {
    ds = loop {
        initial .m = n;
        initial .out = [];
        while .m > 0;
        .out' = .out.push(.m mod 10 else #divByZero -> 0);
        .m' = .m div 10 else #divByZero -> 0;
    }.out;
    ds.map(d -> "${d}").concat("")
}

main(m: MainArgs) -> int {
    tot = loop i {
        initial .n = 0;
        while i < 20000;
        .n' = .n + dec(i + 100000 * m.args.len).byte_len();
    }.n;
    if tot == 120000 { 0 } else { 1 }
}
Z

for o in 0 3; do
    if ! timeout 55 "$ZEDC" build "-O$o" "$T/w.zed" -o "$T/w$o" > "$T/log" 2>&1; then
        echo "FAIL O$o: build: $(cat "$T/log")"
        fails=$((fails + 1))
        continue
    fi
    ZED_RT_STRICT=1 ZED_S1_VERIFY_LIVE_ZERO=1 timeout 55 "$TIME" -o "$T/faults" -f %R "$T/w$o"
    rc=$?
    n=$(tail -n 1 "$T/faults")
    if [ "$rc" -eq 0 ] && [ "$n" -lt 5000 ]; then
        echo "ok O$o: exit 0, $n page faults"
    else
        echo "FAIL O$o: exit $rc, $n page faults (want exit 0 and fewer than 5000)"
        fails=$((fails + 1))
    fi
done

echo "$fails failed"
[ "$fails" -eq 0 ]
