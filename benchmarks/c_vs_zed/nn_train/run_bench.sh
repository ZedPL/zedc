#!/usr/bin/env bash
# C (-O3 C99) vs Pure-Zed (stage2_full) Neural Network Training & Inference Benchmark Runner
# Usage: ./run_bench.sh [stage2_compiler_path]
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "$SCRIPT_DIR/../../.." && pwd)"
STAGE2="${1:-/tmp/s2/stage2_full}"
BUILD_DIR="${BENCH_BUILD_DIR:-/tmp/s2_nn_train}"
TOL="1e-10"

if [ ! -x "$STAGE2" ]; then
    echo "error: stage2 compiler not found or not executable: $STAGE2" >&2
    exit 1
fi

mkdir -p "$BUILD_DIR"

# Compile zero-libm runtime shim and minimal C main shim.
gcc -O2 -Wall -Wextra -Werror -c \
    "$REPO_ROOT/zed/selfhost/stage1_driver/rt_shim.c" \
    -o "$BUILD_DIR/rt_shim.o"

cat > "$BUILD_DIR/main_shim.c" << 'EOF'
#include <stdint.h>
extern void s1_init_argv(int argc, char **argv);
extern int64_t zed_main(int64_t m);
int main(int argc, char **argv) { s1_init_argv(argc, argv); return (int)zed_main(0); }
EOF

check_close() {
    local label="$1"
    local a="$2"
    local b="$3"
    awk -v lbl="$label" -v a="$a" -v b="$b" -v tol="$TOL" 'BEGIN {
        d = (a > b) ? (a - b) : (b - a);
        if (d > tol) {
            printf("FAIL [%s]: C=%.17g Zed=%.17g diff=%.3e > %s\n", lbl, a, b, d, tol) > "/dev/stderr";
            exit 1;
        }
        printf("  OK %-22s diff=%.3e (< %s)\n", lbl, d, tol);
    }'
}

extract_kv() {
    local line="$1"
    local key="$2"
    printf '%s\n' "$line" | awk -v k="$key=" '{
        for (i = 1; i <= NF; i++) {
            if (index($i, k) == 1) {
                print substr($i, length(k) + 1);
                exit;
            }
        }
    }'
}

echo "=== 1. Compiling C (-O3 C99 -Wall -Wextra -Werror) ==="
gcc -O3 -std=c99 -Wall -Wextra -Werror "$SCRIPT_DIR/gemm.c" -o "$BUILD_DIR/gemm_c"
gcc -O3 -std=c99 -Wall -Wextra -Werror "$SCRIPT_DIR/mlp_backprop.c" -lm -o "$BUILD_DIR/mlp_backprop_c"
gcc -O3 -std=c99 -Wall -Wextra -Werror "$SCRIPT_DIR/attention.c" -lm -o "$BUILD_DIR/attention_c"
echo "  C99 builds succeeded with zero warnings."

echo "=== 2. Compiling Pure-Zed (stage2_full check + fmt + emit-obj, zero -lm) ==="
for name in gemm mlp_backprop attention; do
    "$STAGE2" check "$SCRIPT_DIR/$name.zed"
    "$STAGE2" fmt --check "$SCRIPT_DIR/$name.zed"
    "$STAGE2" emit-obj "$SCRIPT_DIR/$name.zed" "$BUILD_DIR/${name}_z.o"
    gcc -no-pie "$BUILD_DIR/${name}_z.o" "$BUILD_DIR/rt_shim.o" "$BUILD_DIR/main_shim.c" \
        -lpthread -o "$BUILD_DIR/${name}_z"
done

echo "=== 3. Running & Verifying Parity (< $TOL) + ZED_S1_VERIFY_LIVE_ZERO=1 ==="

# --- Benchmark 1: GEMM ---
gemm_c_out="$("$BUILD_DIR/gemm_c")"
gemm_z_out="$(ZED_S1_VERIFY_LIVE_ZERO=1 "$BUILD_DIR/gemm_z")"
echo "[GEMM C]"
printf '%s\n' "$gemm_c_out"
echo "[GEMM Zed]"
printf '%s\n' "$gemm_z_out"
for sz in 64 128 256; do
    lc="$(printf '%s\n' "$gemm_c_out" | grep "N=$sz ")"
    lz="$(printf '%s\n' "$gemm_z_out" | grep "N=$sz ")"
    for fld in sum wsum trace; do
        check_close "gemm_${sz}_${fld}" "$(extract_kv "$lc" "$fld")" "$(extract_kv "$lz" "$fld")"
    done
done

# --- Benchmark 2: Conv1D + MLP Backprop ---
mlp_c_out="$("$BUILD_DIR/mlp_backprop_c")"
mlp_z_out="$(ZED_S1_VERIFY_LIVE_ZERO=1 "$BUILD_DIR/mlp_backprop_z")"
echo "[MLP_CONV C]"
printf '%s\n' "$mlp_c_out"
echo "[MLP_CONV Zed]"
printf '%s\n' "$mlp_z_out"
for fld in init_loss grad0_chk adam_loss adam_pchk sgd_loss sgd_pchk; do
    check_close "mlp_${fld}" "$(extract_kv "$mlp_c_out" "$fld")" "$(extract_kv "$mlp_z_out" "$fld")"
done
for fld in adam_acc sgd_acc; do
    vc="$(extract_kv "$mlp_c_out" "$fld")"
    vz="$(extract_kv "$mlp_z_out" "$fld")"
    if [ "$vc" != "$vz" ]; then
        echo "FAIL [mlp_${fld}]: C=$vc Zed=$vz" >&2
        exit 1
    fi
    echo "  OK mlp_${fld}           exact match ($vc)"
done

# --- Benchmark 3: Multi-Head Causal Self-Attention ---
attn_c_out="$("$BUILD_DIR/attention_c")"
attn_z_out="$(ZED_S1_VERIFY_LIVE_ZERO=1 "$BUILD_DIR/attention_z")"
echo "[ATTN C]"
printf '%s\n' "$attn_c_out"
echo "[ATTN Zed]"
printf '%s\n' "$attn_z_out"
for fld in loss out_chk dx_chk dwq_chk dwk_chk dwv_chk dwo_chk; do
    check_close "attn_${fld}" "$(extract_kv "$attn_c_out" "$fld")" "$(extract_kv "$attn_z_out" "$fld")"
done

echo "=== ALL 3 BENCHMARKS PASSED (ZERO LEAKS, PARITY < $TOL) ==="
