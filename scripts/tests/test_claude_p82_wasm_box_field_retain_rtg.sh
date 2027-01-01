#!/usr/bin/env bash
# Red-Then-Green regression test: on wasm32, reading a field of a generic struct did not count the new reference
# to the field. The field was freed together with the struct, and the next allocation overwrote it.
#
# Usage: ZEDC_CROSS=<cross compiler> scripts/tests/test_claude_p82_wasm_box_field_retain_rtg.sh
# Needs `wasmtime` on PATH. Programs and binaries stay in a fresh directory under ${TMPDIR:-/tmp}; the script
# deletes nothing.
set -euo pipefail

ZEDC_CROSS="${ZEDC_CROSS:?set ZEDC_CROSS to the zedc-cross compiler under test}"
command -v wasmtime > /dev/null || { echo "wasmtime not found on PATH"; exit 2; }
WORK="$(mktemp -d "${TMPDIR:-/tmp}/zed_claude_p82.XXXXXX")"
FAILS=0

# check <name> <expected output>: reads the program from stdin, builds it for wasm32 and runs it
check() {
  local f="$WORK/$1" got
  cat > "$f.zed"
  for level in 0 3; do
    if ! timeout 60 "$ZEDC_CROSS" build "-O$level" --no-cache --target wasm32-wasip1 --wasi "$f.zed" \
      -o "$f.$level.wasm" > "$f.$level.log" 2>&1; then
      echo "[FAIL] $1 O$level: build failed"
      command tail -n 3 "$f.$level.log"
      FAILS=$((FAILS + 1))
      continue
    fi
    got="$(timeout 30 wasmtime run "$f.$level.wasm" 2> "$f.$level.err" || echo " exit $?")"
    if [ "$got" = "$2" ]; then
      echo "[PASS] $1 O$level"
    else
      echo "[FAIL] $1 O$level: got '$got', want '$2'"
      FAILS=$((FAILS + 1))
    fi
  done
}

# program <type> <element from k> <text of x>: two fields read from temporary generic structs, printed twice
program() {
  cat <<ZED
PortCaps = [];

struct Bx { v: T }

bx(x: T) -> Bx(T) = Bx(v: x);

mk(k: int) -> $1 = $2;

text(x: $1) -> Utf8String = $3;

show(xs: [$1]) -> Utf8String = (for x in xs { text(x) ++ " " }).concat("");

main(m: MainArgs) -> int {
    n = m.args.len;
    r = [bx(mk(n + 4)).v, bx(mk(n + 5)).v];
    m.stdout <- show(r);
    m.stdout <- "| " ++ show(r);
    0
}
ZED
}

check bigint '5 6 | 5 6 ' < <(program int 'k + 2^70' '"${x - 2^70}"')
check text 'str5 str6 | str5 str6 ' < <(program Utf8String '"str${k}"' x)
check list '10 12 | 10 12 ' < <(program '[int]' '[k, k]' '"${x.fold(0, (a, e) -> a + e)}"')
# Negative control: a small integer is not a reference and was always read correctly.
check small '5 6 | 5 6 ' < <(program int k '"${x}"')

if [ "$FAILS" -ne 0 ]; then
  echo "test_claude_p82: $FAILS checks failed (files in $WORK)"
  exit 1
fi
echo "test_claude_p82: all checks passed"
