#!/usr/bin/env bash
# G161: Export all 40 SPIR-V modules from the 6 GPU SPIR-V test suites and
# validate every module with `spirv-val --target-env vulkan1.3`.
# Fails closed (exit 1) when `spirv-val` is absent instead of silently skipping.
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
ZED_COMPILER="${ZED_COMPILER:-stage2_latest}"

if ! command -v spirv-val >/dev/null 2>&1; then
    echo "ERROR: spirv-val not found in PATH (required for G161 Vulkan 1.3 SPIR-V validation; do not skip in CI)." >&2
    exit 1
fi

if ! command -v "$ZED_COMPILER" >/dev/null 2>&1 && [ ! -x "$ZED_COMPILER" ]; then
    echo "ERROR: Zed compiler not found: $ZED_COMPILER (set ZED_COMPILER=/path/to/stage2_latest)." >&2
    exit 1
fi

TMPD="$(mktemp -d)"
trap 'rm -rf "$TMPD"' EXIT

cc -O2 -ffp-contract=off -c "$ROOT_DIR/zed/selfhost/stage1_driver/rt_shim.c" -o "$TMPD/rt_shim.o"

# Format: <suite_name>|<zed_file>|<export_fn>|<len_fn>|<get_fn>|<count>
SUITES=(
    "g14_loop_break|zed/backend/gpu_full/tests/audit_claude_g14_loop_break_rtg_tests.zed|export_g14_spv|export_g14_len|export_g14_get|9"
    "g16_spirv_val|zed/backend/gpu_full/tests/audit_claude_g16_spirv_val_rtg_tests.zed|export_valid_spv|export_vec_len|export_vec_get|5"
    "g16_nested_break|zed/backend/gpu_full/tests/audit_claude_g16_spv_nested_break_and_cleanup_rtg_tests.zed|export_g16_spv|export_g16_len|export_g16_get|2"
    "g17_nested_break|zed/backend/gpu_full/tests/audit_claude_g17_spv_nested_loop_break_rtg_tests.zed|export_g17_spv|export_g17_len|export_g17_get|13"
    "gpu_spv_polish|zed/backend/gpu_full/tests/audit_claude_gpu_spv_polish_rtg_tests.zed|export_polish_spv|export_polish_len|export_polish_get|3"
    "zir_empirical|zed/backend/gpu_full/tests/zir_to_gpu_empirical_rtg_tests.zed|export_spv_words|export_vec_len|export_vec_get|8"
)

TOTAL=0
for entry in "${SUITES[@]}"; do
    IFS='|' read -r name zfile exp_fn len_fn get_fn count <<< "$entry"
    echo "=== [$name] compiling $zfile ($count modules) ==="
    "$ZED_COMPILER" emit-obj "$ROOT_DIR/$zfile" "$TMPD/${name}.o"

    cat > "$TMPD/${name}_driver.c" << EOF
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

extern void s1_init_argv(int argc, char **argv);
extern int64_t zed_${exp_fn}(int64_t idx);
extern int64_t zed_${len_fn}(int64_t vec);
extern int64_t zed_${get_fn}(int64_t vec, int64_t i);

int main(int argc, char **argv) {
    s1_init_argv(argc, argv);
    if (argc < 2) return 2;
    const char *outdir = argv[1];
    for (int64_t k = 0; k < ${count}; k++) {
        int64_t vec = zed_${exp_fn}(k);
        int64_t n = zed_${len_fn}(vec);
        if (n < 5) {
            fprintf(stderr, "ERROR: ${name}[%lld] exported empty/short SPIR-V (%lld words)\n",
                    (long long)k, (long long)n);
            return 1;
        }
        char path[512];
        snprintf(path, sizeof(path), "%s/${name}_%lld.spv", outdir, (long long)k);
        FILE *fp = fopen(path, "wb");
        if (!fp) { perror("fopen"); return 1; }
        for (int64_t i = 0; i < n; i++) {
            uint32_t w = (uint32_t)zed_${get_fn}(vec, i);
            uint8_t le[4] = {
                (uint8_t)(w & 0xFFu),
                (uint8_t)((w >> 8) & 0xFFu),
                (uint8_t)((w >> 16) & 0xFFu),
                (uint8_t)((w >> 24) & 0xFFu),
            };
            if (fwrite(le, 1, 4, fp) != 4) { fclose(fp); return 1; }
        }
        fclose(fp);
    }
    return 0;
}
EOF
    cc -O2 -ffp-contract=off -c "$TMPD/${name}_driver.c" -o "$TMPD/${name}_driver.o"
    cc -no-pie "$TMPD/${name}.o" "$TMPD/rt_shim.o" "$TMPD/${name}_driver.o" \
        -lpthread -ldl -lm -o "$TMPD/${name}_bin"
    "$TMPD/${name}_bin" "$TMPD"

    for ((k = 0; k < count; k++)); do
        spv="$TMPD/${name}_${k}.spv"
        spirv-val --target-env vulkan1.3 "$spv"
        TOTAL=$((TOTAL + 1))
    done
    echo "PASS [$name]: $count/$count modules accepted by spirv-val --target-env vulkan1.3"
done

echo "ALL PASS: $TOTAL SPIR-V modules validated with spirv-val --target-env vulkan1.3"
