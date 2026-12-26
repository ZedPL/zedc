#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
ZEDC="${ZEDC:-/tmp/stage2_latest}"
RT_SHIM="${RT_SHIM:-}"
TMP_DIR="$(mktemp -d /tmp/zed_corpus_e2e.XXXXXX)"
trap 'rm -rf --one-file-system --preserve-root=all "$TMP_DIR"' EXIT

if [ -z "$RT_SHIM" ]; then
    if [ -f /tmp/rt_shim_v21.o ]; then
        RT_SHIM=/tmp/rt_shim_v21.o
    else
        gcc -O2 -c "$ROOT/zed/selfhost/stage1_driver/rt_shim.c" -o "$TMP_DIR/rt_shim.o"
        RT_SHIM="$TMP_DIR/rt_shim.o"
    fi
fi
MAIN_SHIM="${MAIN_SHIM:-/tmp/main_shim_p6.o}"
if [ ! -f "$MAIN_SHIM" ]; then
    cat > "$TMP_DIR/main_shim.c" <<'EOF'
extern int zed_main_entry(int argc, char **argv);
int main(int argc, char **argv) { return zed_main_entry(argc, argv); }
EOF
    gcc -O2 -c "$TMP_DIR/main_shim.c" -o "$TMP_DIR/main_shim.o"
    MAIN_SHIM="$TMP_DIR/main_shim.o"
fi

echo "=== 1. Check all zed/corpus/*.zed ==="
checked=0
for f in "$ROOT"/zed/corpus/*.zed; do
    "$ZEDC" check "$f" >/dev/null
    checked=$((checked + 1))
done
echo "PASS: checked $checked corpus programs."

echo "=== 2. Compile & run 01-word-count.zed against 01-word-count.in/.out ==="
"$ZEDC" emit-obj "$ROOT/zed/corpus/01-word-count.zed" "$TMP_DIR/wc.o"
gcc -no-pie "$TMP_DIR/wc.o" "$RT_SHIM" "$MAIN_SHIM" -o "$TMP_DIR/wc.bin" -lpthread -ldl -lm
ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 "$TMP_DIR/wc.bin" < "$ROOT/zed/corpus/01-word-count.in" > "$TMP_DIR/wc.got"
diff -u "$ROOT/zed/corpus/01-word-count.out" "$TMP_DIR/wc.got"
echo "PASS: 01-word-count.zed matches 01-word-count.out bit-for-bit (0 leaks)!"

echo "=== 3. Verify m.stdin -> m.stdout echo & taint rejection ==="
cat > "$TMP_DIR/echo.zed" <<'EOF'
main(m: MainArgs) { m.stdout <- m.stdin.concat(" "); }
EOF
"$ZEDC" check "$TMP_DIR/echo.zed"
"$ZEDC" emit-obj "$TMP_DIR/echo.zed" "$TMP_DIR/echo.o"
gcc -no-pie "$TMP_DIR/echo.o" "$RT_SHIM" "$MAIN_SHIM" -o "$TMP_DIR/echo.bin" -lpthread -ldl -lm
got="$(printf 'hello world\n' | ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 "$TMP_DIR/echo.bin")"
[ "$got" = "hello world" ] || { echo "FAIL echo: got='$got'"; exit 1; }

if "$ZEDC" check "$ROOT/zed/corpus/variants/20-taint-error.zed" >/dev/null 2>&1; then
    echo "FAIL: 20-taint-error.zed was unexpectedly accepted!"
    exit 1
fi
echo "PASS: echo + 20-taint-error.zed rejection verified!"
