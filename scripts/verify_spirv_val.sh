#!/usr/bin/env bash
# G161: Export all 40 SPIR-V modules from the 6 GPU SPIR-V test suites and
# validate every module with `spirv-val --target-env vulkan1.3`.
# Fails closed (exit 1) when `spirv-val` is absent instead of silently skipping.
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
BUILD_RELEASE_SCRIPT="$ROOT_DIR/scripts/build_pure_zed_release.sh"
ZED_COMPILER="${ZED_COMPILER:-stage2_latest}"
PURE_RT_ARCHIVE="${ZED_RT_PURE_ARCHIVE:-}"
PURE_START_OBJ="${ZED_START_OBJ:-}"
RT_SHIM_OBJ="${RT_SHIM_O:-}"
USE_LEGACY_C_SHIM=0

while [ "$#" -gt 0 ]; do
    case "$1" in
        --compiler|--zedc) ZED_COMPILER="$2"; shift 2 ;;
        --pure-rt-archive) PURE_RT_ARCHIVE="$2"; shift 2 ;;
        --pure-start-obj) PURE_START_OBJ="$2"; shift 2 ;;
        --rt-shim) RT_SHIM_OBJ="$2"; USE_LEGACY_C_SHIM=1; shift 2 ;;
        --legacy-c-shim) USE_LEGACY_C_SHIM=1; shift ;;
        *) echo "ERROR: unknown option: $1" >&2; exit 2 ;;
    esac
done
if [ -n "$RT_SHIM_OBJ" ]; then
    USE_LEGACY_C_SHIM=1
fi

if ! command -v spirv-val >/dev/null 2>&1; then
    echo "ERROR: spirv-val not found in PATH (required for G161 Vulkan 1.3 SPIR-V validation; do not skip in CI)." >&2
    exit 1
fi

if ! command -v "$ZED_COMPILER" >/dev/null 2>&1 && [ ! -x "$ZED_COMPILER" ]; then
    echo "ERROR: Zed compiler not found: $ZED_COMPILER (set ZED_COMPILER=/path/to/stage2_latest)." >&2
    exit 1
fi
if [ ! -x "$ZED_COMPILER" ]; then
    ZED_COMPILER="$(command -v "$ZED_COMPILER")"
fi

TMPD="$(mktemp -d)"
trap 'rm -rf "$TMPD"' EXIT

if [ "$USE_LEGACY_C_SHIM" -eq 0 ]; then
    if [ -z "$PURE_RT_ARCHIVE" ] && [ -z "$PURE_START_OBJ" ]; then
        SIB_RT="$(cd "$(dirname "$ZED_COMPILER")/.." 2>/dev/null && pwd)/lib/zed/rt"
        if [ -s "${SIB_RT}/libzed_rt_pure.a" ] && [ -s "${SIB_RT}/zed_start.o" ]; then
            PURE_RT_ARCHIVE="${SIB_RT}/libzed_rt_pure.a"
            PURE_START_OBJ="${SIB_RT}/zed_start.o"
        fi
    fi
    if [ -z "$PURE_RT_ARCHIVE" ]; then
        bash "$BUILD_RELEASE_SCRIPT" stage-pure-rt \
            --stage-dir "$TMPD/pure_rt_stage" \
            --compiler "$ZED_COMPILER"
        PURE_RT_ARCHIVE="$TMPD/pure_rt_stage/lib/zed/rt/libzed_rt_pure.a"
    fi
    [ -s "$PURE_RT_ARCHIVE" ] || { echo "ERROR: missing pure-Zed runtime archive: $PURE_RT_ARCHIVE" >&2; exit 1; }
else
    if [ -z "$RT_SHIM_OBJ" ]; then
        RT_SHIM_C="$ROOT_DIR/zed/selfhost/stage1_driver/rt_shim.c"
        [ -f "$RT_SHIM_C" ] || { echo "ERROR: --legacy-c-shim requested, but $RT_SHIM_C not found" >&2; exit 1; }
        cc -O2 -ffp-contract=off -c "$RT_SHIM_C" -o "$TMPD/rt_shim.o"
        RT_SHIM_OBJ="$TMPD/rt_shim.o"
    fi
    [ -f "$RT_SHIM_OBJ" ] || { echo "ERROR: --rt-shim object not found: $RT_SHIM_OBJ" >&2; exit 1; }
fi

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

    resolve_sym() {
        local obj="$1" base="$2"
        local syms
        syms="$(nm -g --defined-only "$obj" | awk '{print $3}')"
        if printf '%s\n' "$syms" | grep -Fxq "zed\$entry\$${base}"; then
            printf 'zed$entry$%s' "$base"
        elif printf '%s\n' "$syms" | grep -Fxq "${base}"; then
            printf '%s' "$base"
        elif printf '%s\n' "$syms" | grep -Fxq "zed_${base}"; then
            printf 'zed_%s' "$base"
        else
            echo "ERROR: symbol $base not found in $obj" >&2
            return 1
        fi
    }
    exp_sym="$(resolve_sym "$TMPD/${name}.o" "$exp_fn")"
    len_sym="$(resolve_sym "$TMPD/${name}.o" "$len_fn")"
    get_sym="$(resolve_sym "$TMPD/${name}.o" "$get_fn")"

    cat > "$TMPD/${name}_driver.c" << EOF
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

extern void s1_init_argv(int argc, char **argv);
extern int64_t drv_exp(int64_t idx) __asm__("${exp_sym}");
extern int64_t drv_len(int64_t vec) __asm__("${len_sym}");
extern int64_t drv_get(int64_t vec, int64_t i) __asm__("${get_sym}");

int main(int argc, char **argv) {
    s1_init_argv(argc, argv);
    if (argc < 2) return 2;
    const char *outdir = argv[1];
    for (int64_t k = 0; k < ${count}; k++) {
        int64_t vec = drv_exp(k);
        int64_t n = drv_len(vec);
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
            uint32_t w = (uint32_t)drv_get(vec, i);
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
    if [ "$USE_LEGACY_C_SHIM" -eq 0 ]; then
        cc -no-pie "$TMPD/${name}.o" "$TMPD/${name}_driver.o" \
            -Wl,--start-group "$PURE_RT_ARCHIVE" -Wl,--end-group \
            -lpthread -ldl -lm -o "$TMPD/${name}_bin"
    else
        cc -no-pie "$TMPD/${name}.o" "$RT_SHIM_OBJ" "$TMPD/${name}_driver.o" \
            -lpthread -ldl -lm -o "$TMPD/${name}_bin"
    fi
    "$TMPD/${name}_bin" "$TMPD"

    for ((k = 0; k < count; k++)); do
        spv="$TMPD/${name}_${k}.spv"
        spirv-val --target-env vulkan1.3 "$spv"
        TOTAL=$((TOTAL + 1))
    done
    echo "PASS [$name]: $count/$count modules accepted by spirv-val --target-env vulkan1.3"
done

echo "ALL PASS: $TOTAL SPIR-V modules validated with spirv-val --target-env vulkan1.3"
