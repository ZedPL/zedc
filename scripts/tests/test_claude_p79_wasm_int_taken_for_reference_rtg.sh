#!/usr/bin/env bash
# Red-Then-Green regression test: the wasm32 runtime took every multiple of 8 below the end of the heap for a
# reference to an object. Releasing a closure that held such an integer wrote into the middle of a live object.
#
# Usage: ZEDC_CROSS=<cross compiler> scripts/tests/test_claude_p79_wasm_int_taken_for_reference_rtg.sh
# Needs `wasmtime` on PATH. Programs and binaries stay in a fresh directory under ${TMPDIR:-/tmp}; the script
# deletes nothing.
set -euo pipefail

ZEDC_CROSS="${ZEDC_CROSS:?set ZEDC_CROSS to the zedc-cross compiler under test}"
command -v wasmtime > /dev/null || { echo "wasmtime not found on PATH"; exit 2; }
WORK="$(mktemp -d "${TMPDIR:-/tmp}/zed_claude_p79.XXXXXX")"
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

check closure_int '6399840000 1990 1990 str-7' <<'ZED'
PortCaps = [#io];

@noinline
hold(x: T) -> () -> T = () -> x;

main(m: MainArgs) -> int {
    xs = for i in 0..<300 { "str-${i}" };
    before = xs.concat("").len;
    t = loop i {
        initial .s = 0;
        while i < 40000;
        f = hold(i * 8);
        .s' = .s + f();
    }.s;
    m.stdout <- "${t} ${before} ${xs.concat("").len} ${xs[7] else #outOfBounds -> "?"}\n";
    0
}
ZED

# The other direction: a real reference in the same place is still counted and read correctly.
check closure_text '108890 k19999!' <<'ZED'
PortCaps = [#io];

@noinline
hold(x: T) -> () -> T = () -> x;

main(m: MainArgs) -> int {
    t = loop i {
        initial .s = 0;
        initial .last = "";
        while i < 20000;
        f = hold("k${i}");
        (.s', .last') = (.s + f().len, f());
    };
    m.stdout <- "${t.s} ${t.last}!\n";
    0
}
ZED

if [ "$FAILS" -ne 0 ]; then
  echo "test_claude_p79: $FAILS checks failed (files in $WORK)"
  exit 1
fi
echo "test_claude_p79: all checks passed"
