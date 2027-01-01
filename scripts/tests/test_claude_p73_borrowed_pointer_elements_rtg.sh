#!/usr/bin/env bash
# Red-Then-Green regression test: a pointer for C is handed out only for lists that C can read.
# Every list element is stored as an 8-byte word. `xs.asPtr()` and `BorrowedBuf(xs)` accepted `[u8]`, `[i32]`,
# `[bool]`, `[i128]` and `[int]` as well, so a C function that declares `const int32_t *` would read every
# element but the first from the wrong place.
#
# Usage: ZEDC=<compiler> scripts/tests/test_claude_p73_borrowed_pointer_elements_rtg.sh
# Programs stay in a fresh directory under ${TMPDIR:-/tmp}; the script deletes nothing.
set -euo pipefail

ZEDC="${ZEDC:?set ZEDC to the zedc compiler under test}"
WORK="$(mktemp -d "${TMPDIR:-/tmp}/zed_claude_p73.XXXXXX")"
FAILS=0
export ZED_NO_CACHE=1

# verdict <name> <ok|reject> <element type> <expression over the list xs>: builds one program.
verdict() {
  local name="$1" got=ok
  printf 'PortCaps = [];\n\nmain(m: MainArgs) -> int {\n    xs: [%s] = [];\n    if %s == 0 then 0 else 1\n}\n' \
    "$3" "$4" > "$WORK/$name.zed"
  timeout 60 "$ZEDC" build -O0 "$WORK/$name.zed" -o "$WORK/$name.bin" > "$WORK/$name.log" 2>&1 || got=failed
  if command grep -aq E_FFI_BORROWED_NON_CONTIGUOUS "$WORK/$name.log"; then got=reject; fi
  if [ "$got" = "$2" ]; then echo "[PASS] $name: $got"; return; fi
  echo "[FAIL] $name: $got, want $2"
  FAILS=$((FAILS + 1))
}

for ty in i64 u64 f64; do
  verdict "pointer_$ty" ok "$ty" 'xs.asPtr()'
  verdict "buffer_$ty" ok "$ty" 'BorrowedBuf(xs).len'
done
for ty in bool u8 i16 i32 u32 f32 i128 u128 int; do
  verdict "pointer_$ty" reject "$ty" 'xs.asPtr()'
  verdict "buffer_$ty" reject "$ty" 'BorrowedBuf(xs).len'
done
verdict pointer_range reject 'int[0..=255]' 'xs.asPtr()'
verdict mutable_pointer_i32 reject i32 'xs.asMutPtr()'

echo "----"
if [ "$FAILS" -ne 0 ]; then
  echo "FAILED: $FAILS checks (programs in $WORK)"
  exit 1
fi
echo "PASS"
