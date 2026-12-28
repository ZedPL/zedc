# Zed Direct Kintex-7 FPGA Backend and Verification Architecture

Zed (`ZedPL`) ships a direct pure-Zed hardware synthesis and bitstream backend targeting Xilinx Series-7 / Kintex-7 FPGAs (`libzed_be_kintex7`, `#osNoneBareMetal`), alongside a 100% pure-Zed (`0` `.py` files) multi-layer verification stack spanning opt-in `--valgrind-slab` Memcheck and strict Perceus slab auditing, unified bootstrapped concolic/RTG self-fuzzing, machine-checked Lean 4 `--trust=0` proofs, and a `933`-benchmark `1/2/4/8`-core bit-identical parity gate against C.

- **Compiler Repository:** <https://github.com/ZedPL/zedc>
- **Benchmarks Repository:** <https://github.com/ZedPL/zed-benchmarks>
- **Related Docs:** [`docs/CLI_REFERENCE.md`](../CLI_REFERENCE.md) · [`docs/wiki/Verification-and-Fuzzing.md`](../wiki/Verification-and-Fuzzing.md) · [`docs/v091_features/COMPILER_ZABI_PACKAGING_AND_WASI.md`](./COMPILER_ZABI_PACKAGING_AND_WASI.md)

## 1. Direct Pure-Zed ZIR to Kintex-7 `.bit` Pipeline

Rather than shelling out to external HDL synthesis tools, `zedc-cross --target=kintex7 --part=xc7k70t` runs a complete pure-Zed pipeline (`zed/backend/fpga_kintex7/kintex7_direct_pipeline.zed`, `PortCaps = []`) from ZIR directly to a verified UG470 `.bit` bitstream (with optional `--emit=fasm` and `--emit=sv` inspection outputs):

```mermaid
flowchart TD
    ZIR["ZIR Graph with Refinement Ranges (int[lo..=hi])"]
    BW["Bitwidth Inference (zir_bitwidth_infer.zed)"]
    TECH["Techmapping: LUT6 / CARRY4 / DSP48E1 / BRAM36E1 / SRLC32E"]
    SAT["EXDC LUT6 Minimization + CDCL SAT-Sweep (500 conflicts)"]
    FEC["Cut-Point XOR Miter FEC (2,000 conflicts)"]
    PR["Pure-Zed P&R: HeAP Placer + Timing-Driven router2 + STA"]
    BIT["UG470 .bit Bitstream + Word-50 ECC + CRC32-C Verifier"]
    OPT["Optional Inspection Emitters: --emit=fasm and --emit=sv"]
    ZIR --> BW --> TECH --> SAT --> FEC --> PR --> BIT
    PR --> OPT
```

### Bit-Exact Hardware Widths from Zed Refinement Types

Because Zed tracks exact integer intervals (`int[lo..=hi]`), congruences, and finite sets in ZIR (`EdgeFact.domain`), the Kintex-7 backend synthesizes exact N-bit datapaths (such as 3-bit `int[0..=7]` or 8-bit `int[0..=255]`) without padding every operation to 32 or 64 bits:

- **Arbitrary-Width `CARRY4` Chains (`kintex7_carry4_arbwidth.zed`):** Lowers exact N-bit `add`, `sub`, and signed/unsigned comparisons (`N = 1..64`) to minimal `ceil(N / 4)` `CARRY4` primitives with pin-level `S[3:0]`, `DI[3:0]`, `CI`/`CYINIT`, `CO[3:0]`, and `O[3:0]` semantics.
- **Width-Aware `DSP48E1` vs Fabric Selection (`kintex7_dsp48e1_select.zed`):** Lowers narrow exact products directly to `LUT6`/`CARRY4` fabric and wide multipliers, pre-adders, MACs, and systolic FIR chains to pipelined `DSP48E1` slices with `PCOUT->PCIN` cascading.
- **Memory Hierarchy Techmapping (`kintex7_bram36_srl_map.zed`):** Maps bounded arrays and tensors to `FDRE` flip-flop banks, `SRLC32E` shift registers, `RAM32X1S`/`RAM64M` distributed LUTRAM, `RAMB18E1`, or `RAMB36E1` true/simple dual-port BRAMs based on depth, width, port schedule, and reset mode.

<pre><code>PortCaps = [];

<i>/// 3-bit saturating phase accumulator (synthesizes to 1 CARRY4, zero 32-bit padding).</i>
step_phase_3bit(phase: <b>int</b>[0..=7], inc: <b>int</b>[0..=3]) -&gt; <b>int</b>[0..=7] {
    sum = phase + inc;
    <b>if</b> sum &gt; 7 { 7 } <b>else</b> { sum }
}

<i>/// 8-bit dot-product accumulator using exact byte widths for DSP48E1/CARRY4 mapping.</i>
mac_u8(acc: <b>int</b>[0..=65535], a: <b>int</b>[0..=255], b: <b>int</b>[0..=255]) -&gt; <b>int</b>[0..=65535] {
    prod = a * b;
    next = acc + prod;
    <b>if</b> next &gt; 65535 { 65535 } <b>else</b> { next }
}</code></pre>

### EXDC `LUT6` Optimization, Bounded Incremental CDCL SAT, and Miter FEC

- **External Don't-Care (EXDC) `LUT6`/`MUXF7` Synthesis (`kintex7_exdc_kcut_synth.zed`, `bool_dontcare_lut6.zed`):** Exploits unreachable values outside `int[lo..=hi]` as don't-care minterms (`(on_mask, dc_mask)` 64-bit truth tables), eliminating constant LSBs and shrinking `LUT6`/`MUXF7` cones while preserving exact output equivalence over all reachable inputs.
- **Bounded-Conflict CDCL SAT-Sweeping (`kintex7_sat_sweep.zed`):** Runs `ABC &fraig`-style AIG sweeping and don't-care Boolean resubstitution with deterministic limits (`DEFAULT_CONFLICT_LIMIT = 500`, `DEFAULT_PROP_LIMIT = 50000`) and SAT-guided CLB packing (`kintex7_sat_clb_pack.zed`).
- **Independent Cut-Point XOR Miter FEC (`kintex7_miter_fec.zed`):** Proves post-techmap `LUT6`/`CARRY4`/`FDRE` netlists equivalent to the pre-mapping ZIR synchronous circuit under don't-care domain constraints with a deterministic `2,000`-conflict budget (`K7_DEFAULT_FEC_CONFLICTS`).

### Pure-Zed Place & Route, `prjxray-db` Silicon Geometry, and External Simulation

- **Placement, Routing, and STA:** Analytical quadratic HeAP placement with simulated annealing refinement (`kintex7_heap_placer.zed`, `kintex7_heap_placer_sa.zed`), timing-driven PIP routing (`kintex7_router2_pip.zed`), and static timing analysis (`k7_timing_sta.zed`).
- **UG470 `.bit` Container and Verification (`kintex7_silicon_bit_format.zed`, `kintex7_bitgen_crc32c.zed`, `kintex7_chipdb_prjxray.zed`, `k7_bitstream_verifier.zed`):** Emits silicon-exact `prjxray-db` `xc7k70t` FAR frame geometry, 13-byte sync magic + TLV `'a'..'e'` headers, 13-word preamble, word-50 Hamming ECC, CRC32-C framing, and UG470 startup sequences, validated by the built-in pure-Zed cycle emulator.
- **PrjXray, Verilator, and Icarus Inspection:** Emit FASM (`kintex7_silicon_fasm_rules.zed`) or SystemVerilog (`zed/backend/hdl_full/openxc7_kintex7_rtl.zed`, `zed/lib/fpga/openxc7_kintex7_sim.zed`) for cross-checking with `prjxray`/`fasm2bels`, Verilator, or Icarus Verilog:

```bash
# Direct silicon bitstream (default --emit=bit)
zedc-cross build --target=kintex7 --part=xc7k70t --emit=bit design.zed -o design.bit

# Optional FASM (for prjxray / fasm2bels) and SystemVerilog (for Verilator / Icarus)
zedc-cross build --target=kintex7 --part=xc7k70t --emit=fasm design.zed -o design.fasm
zedc-cross build --target=kintex7 --part=xc7k70t --emit=sv design.zed -o design.sv
```

## 2. Opt-In `--valgrind-slab` Memcheck and Strict Pure-Zed Slab Verification

Zed's pure-Zed slab runtime (`zed/prelude/rt_exports_s1_abi/s1_abi_slab_rc.zed`, `s1_abi_slab_pool.zed`, `s1_abi_slab_hooks.zed`, `zed/prelude/rt_core/rt_slab_alloc.zed`, `rt_perceus_slab34.zed`) maintains **zero Valgrind symbols, zero Valgrind client-request NOPs, and zero instrumentation overhead in default production builds** (audited as `0 NEEDED`, `0 PT_INTERP`, `0` libc symbols via `ld.lld -static -nostdlib`). Opting into **`--valgrind-slab`** builds `libzed_rt_pure_valgrind.a` using `s1_vg_slab_enabled.zed` + pure-Zed ELF64 emitter `s1_vg_client_req_elf.zed` (`688 B` `z20a_vg_client_req.o`), adding 16-byte leading/trailing `NOACCESS` redzones and Memcheck client requests (`MALLOCLIKE_BLOCK`, `FREELIKE_BLOCK`, `MAKE_MEM_NOACCESS`/`UNDEFINED`/`DEFINED`) verified across all 5 negative controls and `2,342/2,342` live zero-leak runs (`SYS_madvise` tail probes + lazy tail-ext slab cleanup).

### Four-Way Slab Safety Coverage

| Hazard Class | Pure-Zed Strict Runtime (`ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1`) | Opt-In `--valgrind-slab` Memcheck Gate (`--error-exitcode=99`) |
| --- | --- | --- |
| **Memory Leaks** | `s1_verify_live_zero` checks `g_s1_live_objects == 0` at exit (traps with `rc=86` on any leaked RC object). | `--leak-check=full --show-leak-kinds=all --errors-for-leak-kinds=definite,indirect,possible` via `MALLOCLIKE_BLOCK`/`FREELIKE_BLOCK`. |
| **Use-After-Free (UAF)** | Generation-checked slot handles trap `#useAfterFree` / `#danglingHandle` (`rt_perceus_slab34.zed`, `rc=87`). | `FREELIKE_BLOCK` + `MAKE_MEM_NOACCESS` traps recycled/freed slot reads immediately (`--track-origins=yes`). |
| **Out-of-Bounds (OOB)** | Bounds-checked payload word access traps `#outOfBounds` (`rt_slab_alloc.zed`, `rt_perceus_slab34.zed`). | Leading & trailing 16-byte `NOACCESS` redzones trap OOB reads/writes immediately. |
| **Recycled Uninitialized Memory** | Full-slot `0xDDDD_DDDD` (`rt_slab_alloc.zed`) and `0x5DDD_DDDD_DDDD_DDDD` (`rt_perceus_slab34.zed`) poison checks trap `#poisonMismatch` before reuse. | `MAKE_MEM_UNDEFINED` + `--track-origins=yes` flags uninitialized recycled-slot reads. |

### Running the Pure-Zed Valgrind Verification Gates

```bash
# Build opt-in --valgrind-slab pure-RT archive (libzed_rt_pure_valgrind.a)
bash scripts/lib_zed_repo_gate.sh run rt-link-helper -- build-rt --valgrind-slab --compiler /path/to/zedc --out-dir ./vg_rt

# 20+ complex benchmarks + 5-level nested CoW stress + fail-closed negative control (rc=99)
bash scripts/lib_zed_repo_gate.sh run valgrind-gate

# Zero-C-Shim cutover gate with --valgrind-slab
bash scripts/lib_zed_repo_gate.sh run stage-z20d -- --valgrind-slab --compiler /path/to/zedc
```

## 3. Unified Bootstrapped Concolic and RTG Self-Fuzzer

Zed's self-fuzzing harness (`scripts/run_bootstrapped_self_fuzz.sh` and pure-Zed `bash scripts/lib_zed_repo_gate.sh run colab-fuzz`) runs entirely on the bootstrapped pure-Zed compiler across multiple cores with deterministic seeds, coverage bitmaps (`zed/tooling/self_fuzz/fuzz_cov_bitmap.zed`), 4-way differential oracles (`fuzz_diff_oracle_4way.zed`, `zed/tooling/self_fuzz_v2/cross_isa_diff_oracle.zed`), crash deduplication (`fuzz_crash_dedup_triage.zed`), and bounded AST `ddmin` reproducer minimization (`shrink_ast_ddmin.zed`, `ddmin_shrinker_v2.zed`).

It combines deterministic harnesses in `zed/tooling/self_fuzz/`, `zed/tooling/self_fuzz_v2/`, and `libzed-framework/src/fuzz_smt/tests/` with **16 pure-Zed generators** covering:

- Integer bounds, BigInt, `Map`/`Set`/ADT/`@dense`, IEEE-754 `f64` edge cases, and canonical dot-assign surface grammar (`gen_int_bounds_s76.zed`, `gen_bigint_map_set_adt_dense.zed`, `gen_f64_ieee754_edge.zed`, `gen_v091_grammar_edge.zed`, `gen_loop_dot_fields_v091.zed`).
- Perceus RC/SROA, closures, algebraic partial evaluation, async effect rows, `@cryptosafe`, and ECS 4-pillars (`gen_perceus_rc_sroa.zed`, `gen_closure_capture_rc.zed`, `gen_algebraic_pe_mix.zed`, `gen_async_effect_rows.zed`, `gen_cryptosafe_s80.zed`, `fuzz_ecs_4_pillars_gen.zed`).
- Backend-specific fuzzing: Kintex-7 bit-widths (`gen_fpga_kintex7_widths.zed`), Wasm32 linear memory (`wasm_linear_mem_fuzzer.zed`), and `ZABI v1` boundaries (`zabi_boundary_fuzzer.zed`).

```bash
# Run multi-core bootstrapped self-fuzzing locally (zero C shims, zero Python)
ZEDC_BIN=/path/to/zedc bash scripts/run_bootstrapped_self_fuzz.sh \
  --jobs 4 --iters 200 --seed 1337 --zero-c-shim
```

## 4. `933`-Benchmark `1/2/4/8`-Core Bit-Identical Parity Gate vs C

The pure-Zed release gate (`bash scripts/lib_zed_repo_gate.sh run bench-933`, `zed/selfhost/tooling/run_c_vs_zed_1248_parity.zed`) validates every C-vs-Zed benchmark across both repositories:

- **`798` benchmark pairs** in `zedc/benchmarks/`
- **`135` benchmarks** in `zed-benchmarks/benchmarks/` (`134` core benchmarks plus `zedqlite_vs_sqlite`)
- **Total:** `933` benchmarks

### Mandatory Fail-Closed Parity Invariants

1. **Zero-C-Shim Static Link & ELF64 Audit:** Every Zed benchmark compiles via `<zedc> emit-obj` and links with `ld.lld -static -nostdlib --wrap=__rt_sys_mmap --wrap=__rt_sys_munmap` against `libzed_rt_pure_full.a` and `z20a_start.o`. The harness audits `0 NEEDED`, `0 PT_INTERP`, `0 PT_DYNAMIC`, `0 nm -u`, and `0` forbidden libc/C-shim symbols.
2. **Fair C11 Reference Baseline:** Compiled with `gcc -O3 -ffp-contract=off -std=c11` (adding `-fopenmp`, `-pthread`, `-lsqlite3`, `-lm`, and `.conf` `EXTRA_CFLAGS` as needed).
3. **Sequential Pinned `1/2/4/8`-Core Execution:** Benchmarks run strictly one at a time, pinned via `taskset -c` to unique physical cores across `1`, `2`, `4`, and `8` cores with zero cross-benchmark CPU noise.
4. **Bit-Identical SHA-256 Parity & Zero Leaks:** For every `k` in `{1, 2, 4, 8}`, the gate asserts:
   - `sha256(Zed@k) == sha256(C@k)`
   - `sha256(Zed@1) == sha256(Zed@2) == sha256(Zed@4) == sha256(Zed@8)`
   - `sha256(C@1) == sha256(C@2) == sha256(C@4) == sha256(C@8)`
   - `ZED_S1_VERIFY_LIVE_ZERO=1 ZED_RT_STRICT=1` exits `rc=0` with `0` leaked objects (`rc=86` or `rc=87` fails closed).
5. **Performance Telemetry:** Computes exact median and geometric-mean `Zed/C` runtime ratios at `1`, `2`, `4`, and `8` cores, emitting machine-readable JSON (`--out-json`) and Markdown (`--out-md`) reports.

```bash
# Run the full 933-benchmark 1/2/4/8-core bit-identical C parity gate (pure Zed)
bash scripts/lib_zed_repo_gate.sh run bench-933 -- \
  --compiler /path/to/zedc \
  --cores 1,2,4,8 \
  --runs 3 \
  --out-json bench_933_report.json \
  --out-md bench_933_report.md
```
