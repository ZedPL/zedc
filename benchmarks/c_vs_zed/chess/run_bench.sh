#!/usr/bin/env bash
# Reproducible build, parity verification, and timing harness for C (-O3) vs Pure-Zed Chess Engine.
set -euo pipefail

DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "$DIR/../../.." && pwd)"
if [ -z "${STAGE2:-}" ]; then
    if [ -x /tmp/stage2_latest ]; then
        STAGE2="/tmp/stage2_latest"
    else
        STAGE2="/tmp/s2/stage2_full"
    fi
fi
RT_SHIM_O="${RT_SHIM_O:-/tmp/s2/rt_shim.o}"
OUT_DIR="${OUT_DIR:-/tmp/bench_chess_run}"
RUNS="${RUNS:-3}"

mkdir -p "$OUT_DIR"

if [ ! -f "$RT_SHIM_O" ]; then
    mkdir -p "$(dirname "$RT_SHIM_O")"
    gcc -O2 -ffp-contract=off -fno-strict-aliasing -Wall -Wextra -c "$REPO_ROOT/zed/selfhost/stage1_driver/rt_shim.c" -o "$RT_SHIM_O"
fi

echo "=== [1/4] Building C99 reference (gcc -O3 -ffp-contract=off -Wall -Wextra -Werror) ==="
gcc -O3 -ffp-contract=off -Wall -Wextra -Werror "$DIR/chess.c" -o "$OUT_DIR/chess_c"

echo "=== [2/4] Building Pure-Zed engine (stage2 emit-obj + rt_shim.o) ==="
"$STAGE2" check "$DIR/chess.zed"
"$STAGE2" emit-obj "$DIR/chess.zed" "$OUT_DIR/chess_zed.o"
gcc -O2 -no-pie -ffp-contract=off -fno-strict-aliasing -Wall -Wextra -Werror "$DIR/zed_entry.c" "$OUT_DIR/chess_zed.o" "$RT_SHIM_O" -lpthread -ldl -lm -o "$OUT_DIR/chess_zed"

echo "=== [3/4] Parity & Zero-Leak Verification ==="
"$OUT_DIR/chess_c" | tee "$OUT_DIR/c_out.txt"
echo "---"
ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 "$OUT_DIR/chess_zed" | tee "$OUT_DIR/zed_out.txt"

# Strip timing `ms=...` suffix and require exact bit-for-bit parity on all counts, moves, scores, and checksums.
sed 's/ ms=[0-9]*//' "$OUT_DIR/c_out.txt" > "$OUT_DIR/c_norm.txt"
sed 's/ ms=[0-9]*//' "$OUT_DIR/zed_out.txt" > "$OUT_DIR/zed_norm.txt"
diff -u "$OUT_DIR/c_norm.txt" "$OUT_DIR/zed_norm.txt"
echo "PARITY_CHECK: EXACT MATCH (Perft + Alpha-Beta + TT + MCTS + Zero Leaks)"

echo "=== [4/4] Multi-Run Timing ($RUNS runs each) ==="
for i in $(seq 1 "$RUNS"); do
    echo "--- C run $i ---"
    "$OUT_DIR/chess_c"
done
for i in $(seq 1 "$RUNS"); do
    echo "--- Pure-Zed run $i (ZED_S1_VERIFY_LIVE_ZERO=1) ---"
    ZED_S1_VERIFY_LIVE_ZERO=1 "$OUT_DIR/chess_zed"
done
