#!/usr/bin/env bash
# Red-Then-Green regression test: `@export_c` functions called from C.
# C leaves the register bits above a narrow argument undefined. The compiled function used all 64 bits, so
# `widen(-21)` gave 8589934550 and `lt(-21, 6)` gave false. An `f32` parameter or result was read from the wrong
# register; such a signature must now be a compile error. Calls from Zed must keep working.
#
# Usage: ZEDC=<compiler> scripts/tests/test_claude_p92_export_c_params_rtg.sh
# ZED_PURE_RT_ARCHIVE and ZED_PURE_START_OBJ pick the runtime, CC the C compiler and LEVELS the
# optimization levels (default "0 3").
# Programs stay in a fresh directory under ${TMPDIR:-/tmp}; the script deletes nothing.
set -euo pipefail

ZEDC="${ZEDC:?set ZEDC to the zedc compiler under test}"
WORK="$(mktemp -d "${TMPDIR:-/tmp}/zed_claude_p92.XXXXXX")"
RT="${ZED_PURE_RT_ARCHIVE:?set ZED_PURE_RT_ARCHIVE to libzed_rt_pure.a}"
START="${ZED_PURE_START_OBJ:?set ZED_PURE_START_OBJ to zed_start.o}"
CC="${CC:-gcc}"
LEVELS="${LEVELS:-0 3}"
FAILS=0
export ZED_NO_CACHE=1

pass() { echo "PASS $1"; }
fail() { echo "FAIL $1"; FAILS=$((FAILS + 1)); }

cat > "$WORK/e.zed" <<'PROG'
PortCaps = [#io, #foreign];

@export_c
widen8(a: i8) -> i64 = i64(a) * 2;

@export_c
widen16(a: i16) -> i64 = i64(a) * 2;

@export_c
widen(a: i32) -> i64 = i64(a) * 2;

@export_c
widenu(a: u32) -> u64 = u64(a) * 2;

@export_c
lt(a: i32, b: i32) -> bool = a < b;

@export_c
ltu8(a: u8, b: u8) -> bool = a < b;

@export_c
pick(c: bool, a: i64, b: i64) -> i64 = if c then a else b;

@export_c
mixed(a: i32, x: f64, b: u8, y: f64) -> f64 = f64(a) * 1000.0 + x * 100.0 + f64(b) * 10.0 + y;

@export_c
bigadd(a: int, b: int) -> int = a + b;

@export_c
count(n: i32, acc: i64) -> i64 = if n == 0 { acc } else { count(n - 1, acc + 1) };

@foreign("c", "from_c")
from_c: () -> i64;

main(m: MainArgs) -> int {
    ok = widen8(-5) == -10 && widen16(-300) == -600 && widen(-21) == -42 && widenu(4000000000) == 8000000000
        && lt(-21, 6) && !lt(6, -21) && ltu8(3, 200) && pick(false, 1, 2) == 2 && bigadd(40, 2) == 42
        && mixed(-1, 2.0, 3, 4.0) == -766.0 && count(5, 0) == 5;
    m.stdout <- "zed " ++ ok.serializeText ++ " bad " ++ from_c().serializeText ++ "\n";
    0
}
PROG

# Every narrow argument is passed through a 64-bit prototype with a wrong upper part, as the C ABI permits.
cat > "$WORK/c.c" <<'PROG'
#include <stdbool.h>
#include <stdint.h>
typedef int64_t W;
#define HIGH32 0x7777777700000000LL
int64_t widen8(), widen16(), widen(), pick(), bigadd(), count();
uint64_t widenu();
bool lt(), ltu8();
double mixed();
static __attribute__((noinline)) W dirty(W x) { __asm__("" : "+r"(x)); return x; }
int64_t from_c(void) {
  int64_t bad = 0;
  if (((int64_t (*)(W))widen8)(dirty(0x77777777777777FBLL)) != -10) bad |= 1;
  if (((int64_t (*)(W))widen16)(dirty(0x777777777777FED4LL)) != -600) bad |= 2;
  if (((int64_t (*)(W))widen)(dirty((uint32_t)-21)) != -42) bad |= 4;
  if (((uint64_t (*)(W))widenu)(dirty(HIGH32 | 4000000000LL)) != 8000000000ULL) bad |= 8;
  if (!((bool (*)(W, W))lt)(dirty((uint32_t)-21), dirty(6))) bad |= 16;
  if (!((bool (*)(W, W))ltu8)(dirty(0x7703), dirty(200))) bad |= 32;
  if (((int64_t (*)(W, W, W))pick)(dirty(0x7700), 1, 2) != 2) bad |= 64;
  if (((double (*)(W, double, W, double))mixed)(dirty((uint32_t)-1), 2.0, dirty(0x7703), 4.0) != -766.0) bad |= 128;
  if (((int64_t (*)(W, W))count)(dirty(HIGH32 | 5), 0) != 5) bad |= 256;
  if (((int64_t (*)(W, W))bigadd)(40, 2) != 42) bad |= 512;
  return bad;
}
PROG
"$CC" -O2 -w -std=gnu11 -c "$WORK/c.c" -o "$WORK/c.o"

for L in $LEVELS; do
  if "$ZEDC" emit-obj "-O$L" "$WORK/e.zed" "$WORK/e.o" > "$WORK/e.log" 2>&1 \
    && "$CC" -static -nostdlib -no-pie "$START" "$WORK/e.o" "$WORK/c.o" "$RT" \
      -Wl,--wrap=__rt_sys_mmap -Wl,--wrap=__rt_sys_munmap -o "$WORK/e" 2>> "$WORK/e.log"; then
    RC=0
    OUT="$(ZED_RT_STRICT=1 ZED_S1_VERIFY_LIVE_ZERO=1 timeout 20 "$WORK/e" 2>&1)" || RC=$?
    [[ "$RC" == 0 && "$OUT" == zed\ true\ * ]] && pass "O$L calls from Zed" || fail "O$L calls from Zed: rc $RC, $OUT"
    BAD="${OUT##* }"
    [[ "$BAD" =~ ^[0-9]+$ ]] || BAD=1023
    NAMES=(i8 i16 i32 u32 i32_compare u8_compare bool mixed_with_f64 recursive int)
    for k in "${!NAMES[@]}"; do
      (( (BAD >> k) & 1 )) && fail "O$L call from C: ${NAMES[$k]}" || pass "O$L call from C: ${NAMES[$k]}"
    done
  else
    fail "O$L build: $(tail -n 3 "$WORK/e.log")"
  fi
done

# reject <name> <function>: the signature has a float that cannot cross the C boundary
reject() {
  printf 'PortCaps = [];\n\n@export_c\n%s\n\nmain(m: MainArgs) -> int = 0;\n' "$2" > "$WORK/$1.zed"
  RC=0
  "$ZEDC" build "$WORK/$1.zed" -O0 -o "$WORK/$1" > "$WORK/$1.log" 2>&1 || RC=$?
  if [[ "$RC" != 0 ]] && command grep -aq 'E_C_ABI' "$WORK/$1.log"; then pass "reject $1"; else
    fail "reject $1: rc $RC, $(tail -n 1 "$WORK/$1.log")"
  fi
}
reject f32_param 'twice(a: f32) -> int = if a > f32(0.0) then 1 else 0;'
reject f32_result 'half(a: f64) -> f32 = f32(a);'
reject f16_param 'small(a: f16) -> int = if a > f16(0.0) then 1 else 0;'

# An `f32` in a function that is not exported stays allowed.
printf 'PortCaps = [];\n\n@noinline\ntwice(a: f32) -> f32 = a + a;\n\n%s\n' \
  'main(m: MainArgs) -> int = if twice(f32(1.5)) == f32(3.0) then 0 else 1;' > "$WORK/plain.zed"
RC=0
"$ZEDC" build "$WORK/plain.zed" -O0 -o "$WORK/plain" > "$WORK/plain.log" 2>&1 && "$WORK/plain" || RC=$?
[[ "$RC" == 0 ]] && pass "f32 inside Zed" || fail "f32 inside Zed: rc $RC"

echo "failures: $FAILS"
[[ "$FAILS" == 0 ]]
