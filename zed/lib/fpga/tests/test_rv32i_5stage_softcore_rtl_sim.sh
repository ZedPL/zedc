#!/usr/bin/env bash
# Real hardware simulation test suite for emitted RV32I 5-stage softcore Verilog-2001 RTL
# (Z436, Z437, Z445, Z446, Z449, Z496, Z497, Z498).
# Compiles rv32i_5stage_softcore_rtl_sim_rtg_tests.zed, emits rv32i_core.v, rv32i_core_nf.v,
# and tb_rv32i_core.v (with expected outputs from rv32_run_golden_seq), and simulates with iverilog+vvp.
set -euo pipefail

if ! command -v iverilog >/dev/null 2>&1 || ! command -v vvp >/dev/null 2>&1; then
  echo "SKIP: iverilog or vvp not found in PATH"
  exit 0
fi

REPO_ROOT="$(cd "$(dirname "$0")/../../../.." && pwd)"
ZEDC="${ZEDC:-zedc}"
WORKDIR="$(mktemp -d /tmp/rv32i_rtl_sim.XXXXXX)"
trap 'rm -rf "$WORKDIR"' EXIT

"$ZEDC" emit-obj "$REPO_ROOT/zed/lib/fpga/tests/rv32i_5stage_softcore_rtl_sim_rtg_tests.zed" "$WORKDIR/rv32_sim.o" >/dev/null
cc -O2 -ffp-contract=off -c "$REPO_ROOT/zed/selfhost/stage1_driver/rt_shim.c" -o "$WORKDIR/rt.o"

cat > "$WORKDIR/emit_main.c" << 'EOF'
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
typedef struct S1Str { int64_t len; uint8_t bytes[]; } S1Str;
extern void s1_init_argv(int argc, char **argv);
extern int64_t emit_rv32_rtl_verilog(int64_t en_fwd);
extern int64_t emit_rv32_iverilog_tb(void);
extern void s1_rc_drop(int64_t p);
int main(int argc, char **argv) {
    s1_init_argv(argc, argv);
    int64_t mode = (argc > 1) ? strtoll(argv[1], NULL, 10) : 0;
    int64_t res = (mode == 0) ? emit_rv32_rtl_verilog(1)
                : (mode == 1) ? emit_rv32_rtl_verilog(0)
                              : emit_rv32_iverilog_tb();
    const S1Str *s = (const S1Str *)(uintptr_t)res;
    if (s && s->len > 0) fwrite(s->bytes, 1, (size_t)s->len, stdout);
    s1_rc_drop(res);
    return 0;
}
EOF

cc -O2 "$WORKDIR/rv32_sim.o" "$WORKDIR/rt.o" "$WORKDIR/emit_main.c" -o "$WORKDIR/emit_bin"
ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 "$WORKDIR/emit_bin" 0 > "$WORKDIR/rv32i_core.v"
ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 "$WORKDIR/emit_bin" 1 > "$WORKDIR/rv32i_core_nf.v"
ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1 "$WORKDIR/emit_bin" 2 > "$WORKDIR/tb_rv32i_core.v"

iverilog -g2005 -Wall -o "$WORKDIR/sim_rv32i" \
  "$WORKDIR/rv32i_core.v" "$WORKDIR/rv32i_core_nf.v" "$WORKDIR/tb_rv32i_core.v"
vvp "$WORKDIR/sim_rv32i" | tee "$WORKDIR/vvp.out"
grep -q "PASS_ALL_RV32I_RTL_SIM" "$WORKDIR/vvp.out"
echo "PASS: RV32I 5-stage softcore iverilog+vvp golden-model simulation"
