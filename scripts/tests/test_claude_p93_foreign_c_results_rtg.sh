#!/usr/bin/env bash
# Red-Then-Green regression test: results and `f32` arguments of `@foreign` C functions.
# C leaves the register bits above a narrow result undefined, but only `i32` results were extended: a C function
# returning `(uint8_t)300` gave 300 and an `int16_t` -5 gave 65531. `f32` values were passed and read in the wrong
# format, and a result of type `f64 | #atom` was read from the integer register.
#
# Usage: ZEDC=<compiler> scripts/tests/test_claude_p93_foreign_c_results_rtg.sh
# ZED_PURE_RT_ARCHIVE and ZED_PURE_START_OBJ pick the runtime, CC the C compiler and LEVELS the
# optimization levels (default "0 3"). Programs stay in a fresh
# directory under ${TMPDIR:-/tmp}; the script deletes nothing.
set -euo pipefail

ZEDC="${ZEDC:?set ZEDC to the zedc compiler under test}"
WORK="$(mktemp -d "${TMPDIR:-/tmp}/zed_claude_p93.XXXXXX")"
RT="${ZED_PURE_RT_ARCHIVE:?set ZED_PURE_RT_ARCHIVE to libzed_rt_pure.a}"
START="${ZED_PURE_START_OBJ:?set ZED_PURE_START_OBJ to zed_start.o}"
CC="${CC:-gcc}"
LEVELS="${LEVELS:-0 3}"
FAILS=0
export ZED_NO_CACHE=1

pass() { echo "PASS $1"; }
fail() { echo "FAIL $1"; FAILS=$((FAILS + 1)); }

cat > "$WORK/f.zed" <<'PROG'
PortCaps = [#io, #foreign];

type Small = i16;

struct Pair {
    a: int,
    b: int,
}

@foreign("c", "c_i8")
c_i8: (a: i8) -> i8;

@foreign("c", "c_i16")
c_i16: (a: Small) -> Small;

@foreign("c", "c_i32")
c_i32: (a: i32) -> i32;

@foreign("c", "c_u8")
c_u8: (a: u8) -> u8;

@foreign("c", "c_u16")
c_u16: (a: u16) -> u16;

@foreign("c", "c_u32")
c_u32: (a: u32) -> u32;

@foreign("c", "c_u8")
c_u8_or: (a: u8) -> u8 | #lost;

@foreign("c", "c_i32")
c_i32_or: (a: i32) -> i32 | #lost;

@foreign("c", "c_bool")
c_bool: (a: i32) -> bool;

@foreign("c", "c_f64")
c_f64: (a: f64, b: f64) -> f64;

@foreign("c", "c_f64")
c_f64_or: (a: f64, b: f64) -> f64 | #lost;

@foreign("c", "c_f32")
c_f32: (a: f32, b: f32) -> f32;

@foreign("c", "c_f32")
c_f32_or: (a: f32, b: f32) -> f32 | #lost;

@foreign("c", "c_mix")
c_mix: (a: i32, x: f32, b: u8, y: f64, z: f32) -> f64;

@foreign("c", "c_after")
c_after: (p: Pair, x: f32, n: i64) -> f32;

@noinline
line(name: Utf8String, ok: bool) -> Utf8String = "${name} ${ok}\n";

@noinline
go(k: i32, u: u8, f: f32, d: f64) -> Utf8String = line("i8", i64(c_i8(i8(5))) == -5)
    ++ line("i16", i64(c_i16(i16(5))) == -5)
    ++ line("i32", i64(c_i32(k)) + 1 == -20)
    ++ line("u8", i64(c_u8(u)) == 44)
    ++ line("u16", i64(c_u16(u16(65500))) == 64)
    ++ line("u32", i64(c_u32(u32(4294967290))) == 94)
    ++ line("u8_or", i64(c_u8_or(u) else #lost -> u8(0)) == 44)
    ++ line("i32_or", i64(c_i32_or(k) else #lost -> 0) == -21)
    ++ line("bool", !c_bool(k))
    ++ line("f64", c_f64(d, 2.5) == 3.75)
    ++ line("f64_or", (c_f64_or(d, 2.5) else #lost -> 0.0) == 3.75)
    ++ line("f32", c_f32(f, f32(2.5)) == f32(3.75))
    ++ line("f32_or", (c_f32_or(f, f32(2.5)) else #lost -> f32(0.0)) == f32(3.75))
    ++ line("f32_rounds", c_f32(f32(0.1), f32(3.0)) == f32(0.1) * f32(3.0))
    ++ line("mix", c_mix(i32(-1), f, u8(3), 4.0, f32(0.5)) == -815.5)
    ++ line("after_struct", c_after(Pair(a: 7, b: 9), f, 100) == f32(117.5));

main(m: MainArgs) -> int {
    m.stdout <- go(21, 200, f32(1.5), 1.5);
    0
}
PROG

# The assembly fills the unused upper bits of each narrow result, as the C ABI permits.
cat > "$WORK/f.c" <<'PROG'
#include <stdbool.h>
#include <stdint.h>
#define DIRTY(T, v, high)                                                                                            \
  T r = (v);                                                                                                         \
  __asm__("or %1, %q0" : "+r"(r) : "r"((uint64_t)(high)) : "cc");                                                    \
  return r
int8_t c_i8(int8_t a) { DIRTY(int8_t, -a, 0x5500); }
int16_t c_i16(int16_t a) { uint32_t r = (uint16_t)-a; __asm__("" : "+r"(r)); return *(int16_t *)&r; }
int32_t c_i32(int32_t a) { return -a; }
uint8_t c_u8(uint8_t a) { DIRTY(uint8_t, a + 100, 0x7700); }
uint16_t c_u16(uint16_t a) { DIRTY(uint16_t, a + 100, 0x770000); }
uint32_t c_u32(uint32_t a) { DIRTY(uint32_t, a + 100, 0x7700000000); }
bool c_bool(int32_t a) { bool r = a > 100; __asm__("or $0x5500, %k0" : "+r"(r) : : "cc"); return r; }
double c_f64(double a, double b) { return a * b; }
float c_f32(float a, float b) { return a * b; }
double c_mix(int a, float x, uint8_t b, double y, float z) { return a * 1000 + x * 100 + b * 10 + y + z; }
float c_after(int64_t a, int64_t b, float x, int64_t n) { return a + b + x + n; }
PROG
"$CC" -O2 -w -c "$WORK/f.c" -o "$WORK/f.c.o"

NAMES=(i8 i16 i32 u8 u16 u32 u8_or i32_or bool f64 f64_or f32 f32_or f32_rounds mix after_struct)
for L in $LEVELS; do
  if "$ZEDC" emit-obj "-O$L" "$WORK/f.zed" "$WORK/f.o" > "$WORK/f.log" 2>&1 \
    && "$CC" -static -nostdlib -no-pie "$START" "$WORK/f.o" "$WORK/f.c.o" "$RT" \
      -Wl,--wrap=__rt_sys_mmap -Wl,--wrap=__rt_sys_munmap -o "$WORK/f" 2>> "$WORK/f.log"; then
    RC=0
    ZED_RT_STRICT=1 ZED_S1_VERIFY_LIVE_ZERO=1 timeout 20 "$WORK/f" > "$WORK/f.out" 2>&1 || RC=$?
    [[ "$RC" == 0 ]] && pass "O$L exit status" || fail "O$L exit status: $RC"
    for n in "${NAMES[@]}"; do
      command grep -aqx "$n true" "$WORK/f.out" && pass "O$L $n" || fail "O$L $n"
    done
  else
    fail "O$L build: $(tail -n 3 "$WORK/f.log")"
  fi
done

# An `f16` has no C register form here, so the call must not compile.
printf '%s\n' 'PortCaps = [#foreign];' '' '@foreign("c", "c_half")' 'c_half: (a: f16) -> int;' '' \
  'main(m: MainArgs) -> int = c_half(f16(1.0));' > "$WORK/h.zed"
RC=0
"$ZEDC" emit-obj "$WORK/h.zed" "$WORK/h.o" > "$WORK/h.log" 2>&1 || RC=$?
if [[ "$RC" != 0 ]] && command grep -aq 'E_C_ABI' "$WORK/h.log"; then pass "reject f16"; else
  fail "reject f16: rc $RC, $(tail -n 1 "$WORK/h.log")"
fi

echo "failures: $FAILS"
[[ "$FAILS" == 0 ]]
