# Master Cross-Target (x64 vs ARM64 vs WASI) Deep Lowering Audit — 15 Canonical Benchmarks

**Audit Scope:** All 15 canonical benchmarks under `/home/luke/Work/zed-impl/benchmarks/c_vs_zed/` compiled across **x86-64 (`x86_64-linux`)**, **ARM64 (`aarch64-linux-gnu`)**, and **WASI (`wasm32-wasi`)** for both **C99** (`gcc -std=c99 -O3 -march=native -ffp-contract=off`, `clang --target=aarch64-linux-gnu -O3`, `clang --target=wasm32-wasip1 -O3 [-msimd128]`) and **Zed** (`/tmp/stage2_latest` + `/tmp/rt_shim_v13.o`, `zedc build --target wasm32-wasi`, `ZED_PURE_ZED_ROOT=... zedc build --target aarch64-linux --backend pure-zed --emit-obj`), audited via **REA** (`inspect-with-objdump` + **Ghidra 12.2**), `perf stat`/`perf record`, `llvm-objdump`, `wasm-objdump`, `wasm2wat`, and `wasmtime`.

---

## 1. Executive Summary — What x64-Only Audits Miss

Auditing all three backends side by side against C99 exposes **four structural classes of cross-target lowering defects** — including a **live silent miscompilation bug in `zed/backend/arm64_full`** proved by Ghidra 12.2, **catastrophic 126x–290x slowdowns and 4 GiB OOM traps in `zedc --target wasm32-wasi`**, **0-for-15 AVX2/VEX/FMA emission on x64**, and **three incompatible Low-ZIR IR definitions** that physically block `stage1_driver` from targeting `arm64_full` or `wasm_full`:

1. **Bucket A — Shared Frontend / Low-ZIR / Runtime Defects (`zed/selfhost/stage1_driver/`) [Hurts ALL 3 Targets]:**
   - **Three incompatible Low-ZIR IRs & hard-wired x64 CLI (`main.zed:164-171`, `compiler.zed:1-490`, `x64_full/ir.zed:246`, `arm64_full/ir.zed:80`, `wasm_full/lower_ir.zed:26`)**: `stage1_driver` hard-rejects `--target aarch64-linux` and `--target wasm32-wasi` and builds `x64_full.IrFunc` directly, while `arm64_full` and `wasm_full` expect completely incompatible IR structs/opcodes.
   - **Modular-mask BigInt blowup (`ir_opt_bigint_elim_rewrite.zed:113-199`)**: `bitAnd(p * 4236238847, 0xFFFFFFFF)` in `crypto_ml_dsa_dilithium_ntt` (26.24x slower on x64!) and `bitAnd(shl(x, k), 0xFFFFFFFF)` in `clevernet_h3_quic` (11.83x slower, 8,813 insns in `chacha_block`!) fail `compute_mod64_safe` when `b[p] == 0`, causing **heap `S1BigInt` allocation + `s1_int_bitand` + `s1_int_drop_slow` on every single Dilithium NTT butterfly** just to discard all bits above bit 31!
   - **Irreversible 8-way trie poisoning (`rt_shim.c:4199-4211, 4653-4665`)**: Two shared CoW `.set()` calls on any flat array with `len > 512` permanently convert it to an 8-way trie (`s1_arr_flat_to_trie`) with no flat deconversion — accounting for **57.8%** of all retired instructions in `db_duckdb_hash_agg_late_mat` (10.36x) and **32.8%** in `compiler_egraph_eqsat_ac` (12.45x).
   - **Checked-int GVN blindness (`ir_opt_gvn.zed:89`)**: `else if im != 0 { false }` forbids CSE on `IR_INT_CHECKED` ops, causing `add_q` (`if a + b >= Q { a + b - Q } else { a + b }`) to evaluate `s1_int_add_slow(a, b)` **three times** per butterfly.
   - **Uneliminated `0x5A45444249000000` ("ZEDBI") loop-bound preheader guards (`lower_loop_arr_helpers.zed:41-95`)**: 14 instructions + 3 64-bit constants on every counted loop header even after `g_s1_bigint_active == 0` is already proved; on ARM64 those 3 64-bit constants alone cost 12 `MOVZ`/`MOVK` instructions.
   - **Zero intra-block flat-array header CSE (`ir_opt_licm_arr.zed`, `ir_opt_gvn.zed`)**: Consecutive reads `a[i], a[9], a[10]` in `fold_resp` and `key[o..o+3]` in `chacha_block` repeat null-check + `-8(%rdi) & 0x4000` + length-load + `0x10(%rdi)` data-ptr load every single time.
   - **Orphaned SLP vectorizer (`ir_opt_slp_f64.zed:252-485`)**: Zero production callers in `ir_opt_pipeline.zed` or `compiler.zed`.
   - **Frontend drift (`zedc 0.9.0` vs `stage2_latest`)**: 11/15 canonical benchmarks fail `zedc`'s stricter `#outOfBounds` / `int[0..]` shift refinement checks while compiling cleanly under `stage2_latest`.

2. **Bucket B — x64-Specific Backend Defects (`zed/backend/x64_full/`)**:
   - **0-for-15 VEX / AVX2 / FMA emission**: Across all 15 benchmarks, GCC `-O3 -march=native` emits **11,314 VEX instructions (6,535 256-bit `ymm` vector ops)**; Zed emits **0 VEX, 0 YMM, and 0 FMA** (`x64_fp_lower.zed:458-498` hard-codes 2-operand legacy SSE2 `addsd`/`mulsd`, causing 8 redundant `movsd` copies per iteration in `mandelbrot_avx`; `simd_avx2_match.zed` only matches synthetic 4-block standalone functions; `ir_opt_slp_f64.zed` is unwired).
   - **Severe register starvation (31.6%–50.5% `%rbp` stack spills in hot loops!)**: `compiler.zed:39` + `regalloc.zed:26` lock out **5 of 14 GPRs** (`rax, rcx, rdx, r10, r11`) as permanent scratch; `regalloc.zed:122-136` blocks `imm_only` constant folding for any checked-int use (spilling constants like `0x20` and `0xfc7fdfff` to `-0xe8(%rbp)`!); `liveness.zed:286-298, 366-399` uses linear-range `has_call_in_range` and rejects `f64`/stack-arg cold calls & checked `div`/`mod` from cold-stub preservation.
   - **Non-`.rodata` `f64` constant materialization (`x64_fp_lower.zed:346-364`)**: 10-byte `movabsq $bits, %r10` + stack store + `movsd -0xf8(%rbp), %xmm` instead of RIP-relative `.rodata` `movsd .LC(%rip), %xmm`.
   - **Missing loop-backedge phi coalescing & excessive 32-byte alignment NOP sleds (`pipeline.zed:36, 109`)**.

3. **Bucket C — ARM64-Specific Backend Defects (`zed/backend/arm64_full/`)**:
   - **CRITICAL SILENT MISCOMPILATION BUG (`if_convert.zed:460-476`, `lower.zed:288-291`, `regalloc.zed`)**: `arm64_regalloc_cfg` runs *before* `if_convert` without porting x64's `extend_if_conv_live` (`x64_full/liveness.zed:207-244`), so `then_x` and `else_x` get the same register `x11`. Emitting `else` overwrites `then` before `csel x8, x11, x11, lt`. **Independently proved by Ghidra 12.2 (`ev_e2dbd82c86b664a09dd16487c35be72640dac5f72ec5a2cfce09cfb6a7d2d8d3`)**: `zed_fn0` (`abs_diff(a, b)`) decompiles to `return param_1 - param_2;`.
   - **4x scratch-register bounce on 100% of ALU/FP ops (`lower_ops.zed:314-349`, `superopt_peephole.zed:215-248`)**: Every register-allocated binary op emits `mov x16, xA; mov x17, xB; op x16, x16, x17; mov xD, x16` (19 insns/iter for factorial `zed_fn1` vs 3 optimal = **6.33x bloat**!).
   - **7-instruction branch trampolines & zero fallthrough elision (`lower_step.zed:222-265`)**: `cmp; cset; mov; mov; cbz +8; b next; b exit` — never fuses `cmp + br_if -> b.cond`, never elides `b PC+4` (`0x80: b 0x84`), never emits `tbz`/`tbnz`.
   - **9 complete ARM64 optimization modules 100% unwired from `arm64_full/lower.zed`**: `neon_slp_ldp.zed`, `neon_fma.zed`, `peephole_neon.zed`, `ccmp_fuse.zed`, `fast_rem_bounds.zed`, `clever_opt.zed`, `loop_idioms.zed`, `bitmask_imm.zed`, and `pgo_layout_arm64.zed` are dead/test-only code. (Compare C99 `clang -O3`: **3,019 NEON ops, 1,735 `ldp`/`stp`, 1,475 shifted-reg ALU, 1,197 scaled-index loads, 881 `csel`/`ccmp`, 544 `madd`/`fmadd`, 469 `extr`/`ubfx`, 383 pre/post-index** across the 15 benchmarks!)
   - **16 registers wasted (`regalloc.zed:24-44`)**: Forbids allocating `x0..x7` and `d0..d7` even in leaf functions; treats every checked-int op as a full call (`regalloc.zed:113-114`) with inline `ADRP+ADD+LDR+CBNZ` + inline `BL` (`lower_bigint.zed:180-191`) instead of out-of-line cold stubs.
   - **No `f64` load/store or scaled-index addressing (`ir_consts.zed:45-47`, `lower_ctrl.zed:105-134`)**: `load_off`/`store_off` are GPR-only, `load_idx` has shift=0, `store_idx` does not exist, and prologue/epilogue uses scalar `STR`/`LDR` instead of `STP`/`LDP` (`lower_ops.zed:171-208`).
   - **`zedc --target aarch64-linux --backend pure-zed --emit-obj` emits hardcoded demo corpus `zed_fn0..zed_fn9` instead of compiling the input `.zed` file!**

4. **Bucket D — WASI / WASM32-Specific Backend Defects (`zed/backend/wasm_full/` & `zedc` WASI emitter)**:
   - **Legacy `zedc --target wasm32-wasi` heap-boxes EVERY `f64`, uses a never-freeing 4 GiB bump allocator, and dispatches every arithmetic op dynamically**:
     - `mandelbrot_avx`: **2.00s** under `wasmtime` vs **0.0159s** C x64 (**126x slower!**) — `func 90` has **107 `i64` locals, 0 `f64` locals**, heap-allocates every `f64` literal (`0.25`, `0.0`) and every `f64` add/sub/mul result via `call 28 -> call 9 -> call 4` (~120 Wasm ops + 16 B leaked per FP op!).
     - `nbody`: **1.16s** under `wasmtime` vs **0.0040s** C x64 (**290x slower!**).
     - `chess_perft` (11.90s) and `compiler_egraph_eqsat_ac` (3.61s): **BOTH CRASH WITH `wasm trap: unreachable` IN `func 4`** after exhausting the entire 4 GiB Wasm32 linear memory address space!
     - **0 user `local.tee` (all 88 `local.tee` are in the ~80-function injected boxed runtime)**, **0 `br_table`** (vs 25 in C WASI), **0 `v128` SIMD128** (vs **2,068 `v128` ops** in `clang -msimd128` across 5 vector benchmarks), **306x more `call` sites** in Mandelbrot (1,227 vs 4).
   - **Pure-Zed `zed/backend/wasm_full/` defects (even once wired into `stage1_driver`)**:
     - `wasm_full/lower.zed:78-79`: **Disables `superopt_zir_func` completely** whenever a function contains even ONE checked-int op (`if has_bi_fn then f else superopt_zir_func(f)`), losing all `local.tee`, `i64.rotl`/`i64.rotr`, constant-mul strength reduction, and `+0`/`*1` folding!
     - `wasm_full/lower_bigint.zed:119-194`: Checked `i64.add`/`sub` expands to **24 Wasm ops + 3 scratch locals + 2 nested `if/else`**; checked `i64.mul` executes an **`i64.div_s` (`(a * b) / a != b`) on EVERY multiplication** (~40–80 cycles latency per multiply!).
     - `wasm_full/simd128_lower.zed`, `simd128_opt.zed`, `wasm_simd128_opt.zed` are **100% unwired from `wasm_full/lower.zed`**.
     - `wasm_full/lower_ops.zed:239`: Lowers `i64Neg` as `i64.const -1; i64.mul` instead of `0 - x`.

---

## 2. Full 15-Benchmark Cross-Target Quantitative Matrix

### 2.1 x64 Retired Instructions, Parity, Hot Functions, & VEX/AVX2 Utilization (`scale=1`)

| Benchmark | C x64 Insns | Zed x64 Insns | Zed/C Ratio | Parity | C x64 VEX / YMM | Zed x64 VEX / YMM / FMA | Top Zed x64 Hot Functions (`perf record`) |
|---|---:|---:|---:|:---:|---:|---:|---|
| `clevernet_h2_tls` | 4,072,104,713 | 6,481,453,178 | **1.59x** | PASS | 44 / 18 | **0 / 0 / 0** | `sbox_byte` (87.3%), `ghash_buf` (6.0%), `aes128_encrypt` (3.5%) |
| `mandelbrot_avx` | 69,066,432 | 123,914,963 | **1.79x** | PASS | 117 / 2 | **0 / 0 / 0** | `render_row` (99.98%) |
| `nbody` | 13,610,462 | 48,739,813 | **3.58x** | PASS | 641 / 87 | **0 / 0 / 0** | `qt_force` (65.4%), `qt_insert` (20.0%), `compute_accel_direct` (14.0%) |
| `chess_perft` | 227,930,591 | 913,840,360 | **4.01x** | PASS | 40 / 4 | **0 / 0 / 0** | `is_sq_attacked` (53.8%), `make_move` (19.8%), `perft` (5.7%) |
| `microgpt` | 9,229,701 | 39,222,881 | **4.25x** | PASS | 6,398 / 4,377 | **0 / 0 / 0** | `mm_nn` (29.7%), `mm_tn` (23.6%), `mv_fwd` (15.5%), `fnv_f64` (12.7%) |
| `clevernet_bench` | 110,829,623 | 483,825,727 | **4.37x** | PASS | 331 / 233 | **0 / 0 / 0** | `fold_resp` (40.5%), `parse_h1_headers` (20.6%), `copy_slice` (20.0%) |
| `transformer_attn` | 28,874,332 | 127,889,940 | **4.43x** | PASS | 2,184 / 857 | **0 / 0 / 0** | `mm_tn_acc` (31.5%), `mm_nn` (19.5%), `fnv64_range` (15.7%), `mm_nt` (13.9%) |
| `fft_audio_eq` | 11,717,913 | 59,749,407 | **5.10x** | PASS | 766 / 341 | **0 / 0 / 0** | `fft_stage` (67.6%), `bitrev_permute` (15.1%), `process_frame` (7.0%) |
| `sat_dpll` | 10,549,948 | 59,267,498 | **5.62x** | PASS | 57 / 48 | **0 / 0 / 0** | `count_lit_occ` (56.8%), `prop_literal` (32.0%), `pick_branch` (5.1%) |
| `regex_nfa` | 88,366,422 | 577,012,576 | **6.53x** | PASS | 50 / 29 | **0 / 0 / 0** | `add_state` (52.0%), `nfa_search` (37.9%), `s1_rc_drop` (8.4%) |
| `db_duckdb_hash_agg_late_mat` | 94,750,884 | 981,478,623 | **10.36x** | PASS | 95 / 89 | **0 / 0 / 0** | `s1_arr_set_trie_scalar_fast` (26.0%), `s1_rc_drop_trie_scalar` (20.1%), `fill_and_filter` (19.7%), `s1_arr_get_checked_other` (11.7%) |
| `lisp_eval` | 49,735,395 | 570,620,028 | **11.47x** | PASS | 48 / 5 | **0 / 0 / 0** | `eval_step` (26.4%), `apply_k_step` (23.8%), `apply_fn` (15.1%), `run_program` (11.5%) |
| `clevernet_h3_quic` | 62,882,049 | 743,660,808 | **11.83x** | PASS | 117 / 13 | **0 / 0 / 0** | `chacha_block` (76.7%), `poly_block16` (7.4%), `poly_update` (3.7%) |
| `compiler_egraph_eqsat_ac` | 69,176,350 | 861,136,143 | **12.45x** | PASS | 63 / 9 | **0 / 0 / 0** | `match_sides` (19.7%), `s1_arr_get_checked_other` (15.9%), `s1_arr_set_trie_scalar_fast` (9.0%), `s1_rc_drop_trie_scalar` (7.9%) |
| `crypto_ml_dsa_dilithium_ntt` | 189,802,842 | 4,979,943,991 | **26.24x** | PASS | 463 / 425 | **0 / 0 / 0** | `poly_inv_ntt_at` (29.5%), `poly_ntt_at` (22.9%), `s1_int_bitand` (7.2%), `s1_int_drop_slow` (4.8%), `s1_bi_from_i128_overflow` (4.6%) |
| **Total / Geomean** | — | — | **6.16x geo** | **15/15** | **11,314 / 6,535** | **0 / 0 / 0** | — |

### 2.2 ARM64 (`clang -O3` AArch64) & WASI (`clang -O3` vs `zedc --target wasm32-wasi`) Metrics

| Benchmark | C ARM64 Insns | NEON SIMD | `ldp`/`stp` | `madd`/`fmadd` | Shifted ALU | Scaled Load | Pre/Post Idx | `csel`/`ccmp` | `extr`/`ubfx` | C WASI Ops (SIMD128) | Zed WASI Status / Ops / `wasmtime` (`scale=1`) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| `clevernet_h2_tls` | 1,968 | 33 | 98 | 3 | 69 | 8 | 21 | 12 | 121 | 4,545 | `zedc` FE fail (3 errs: `shr` `int[0..]`) |
| `mandelbrot_avx` | 561 | 1 | 25 | 1 | 11 | 7 | 3 | 8 | 33 | 837 (5) | **OK** — 7,699 ops (9.20x), **2.00s** (126x C x64), PASS |
| `nbody` | 971 | 32 | 58 | 7 | 13 | 81 | 4 | 10 | 3 | 2,836 (72) | **OK** — 14,017 ops (4.94x), **1.16s** (290x C x64), PASS |
| `transformer_attn` | 5,014 | 1,045 | 348 | 8 | 134 | 33 | 14 | 6 | 7 | 7,612 (490) | `zedc` FE fail (50 errs: `.set` `#outOfBounds`) |
| `clevernet_bench` | 6,791 | 3 | 51 | 16 | 51 | 92 | 17 | 66 | 6 | 18,424 | `zedc` FE fail (28 errs: `.set` / `shl`) |
| `microgpt` | 8,467 | 985 | 259 | 8 | 58 | 16 | 96 | 25 | 24 | 20,048 | `zedc` FE fail (60 errs: `.set` `#outOfBounds`) |
| `chess_perft` | 2,305 | 25 | 63 | 16 | 135 | 129 | 15 | 93 | 54 | 5,049 | **OK build** — 20,557 ops (4.07x), **OOM TRAP (`func 4`) at 11.90s** |
| `fft_audio_eq` | 1,215 | 196 | 43 | 4 | 31 | 25 | 5 | 10 | 10 | 2,264 (256) | `zedc` FE fail (1 err: `#divByZero`) |
| `regex_nfa` | 2,321 | 56 | 66 | 36 | 64 | 112 | 53 | 23 | 21 | 4,975 | `zedc` FE fail (2 errs: `shr` `int[0..]`) |
| `sat_dpll` | 865 | 12 | 59 | 11 | 51 | 77 | 7 | 29 | 8 | 2,292 | `zedc` FE fail (1 err: `shr` `int[0..]`) |
| `clevernet_h3_quic` | 1,696 | 21 | 108 | 41 | 73 | 0 | 18 | 15 | 51 | 4,353 | `zedc` FE fail (7 errs: `shl` `int[0..]`) |
| `lisp_eval` | 2,182 | 9 | 146 | 117 | 33 | 6 | 10 | 9 | 30 | 6,307 | `zedc` FE fail (1 err: `#outOfBounds`) |
| `crypto_ml_dsa_dilithium_ntt` | 6,585 | 598 | 265 | 171 | 376 | 90 | 104 | 480 | 30 | 6,519 (1,245) | `zedc` FE fail (1 err: `shr` `int[0..]`) |
| `db_duckdb_hash_agg_late_mat` | 1,296 | 0 | 68 | 49 | 184 | 34 | 7 | 7 | 63 | 3,394 | `zedc` FE fail (2 errs: `shl` `int[0..]`) |
| `compiler_egraph_eqsat_ac` | 4,054 | 10 | 154 | 53 | 142 | 469 | 9 | 56 | 9 | 10,890 | **OK build** — 21,677 ops (1.99x), **OOM TRAP (`func 4`) at 3.61s** |
| **Totals** | **45,291** | **3,019** | **1,735** | **544** | **1,475** | **1,197** | **383** | **881** | **469** | **100,485 (2,068)** | **4/15 built, 2/15 ran, 2/15 OOM-crashed** |

---

## 3. REA & Ghidra 12.2 Evidence Ledger

All binary disassembly and decompilation observations in this audit are anchored to verifiable REA Evidence IDs generated with Ghidra 12.2 (`GHIDRA_INSTALL_DIR=/home/luke/opt/ghidra_12.2_PUBLIC`) and `rea inspect-with-objdump`:

| Evidence ID | Provider / Operation | Target Binary & Procedure | Key Finding Proved |
|---|---|---|---|
| `ev_e2dbd82c86b664a09dd16487c35be72640dac5f72ec5a2cfce09cfb6a7d2d8d3` | Ghidra 12.2 `decompile` | `mandelbrot_avx_pz_arm64.o` (`zed_fn0`) | **Silent miscompilation**: `abs_diff(a, b)` decompiles to `return param_1 - param_2;` |
| `ev_f2b0902067d3b1413b6f85734267d311bcf36bb72ba02b9162ad4e4b386df0d2` | REA `objdump disassemble` | `mandelbrot_avx_pz_arm64.o` (`zed_fn0`) | `mov x11, x16` clobbered before `csel x8, x16, x17, lt` with both inputs from `x11` |
| `ev_dea3a05811cac45d133b3459e32bb53d8fa3c13a8428267258d91e6c5a2cc897` | Ghidra 12.2 `decompile` | `mandelbrot_avx_pz_arm64.o` (`zed_fn1`) | Confirms `zed_fn1` is simple `fact(n)` loop (`for (; 1 < param_1; --param_1)`) |
| `ev_051737f1b75f0787261e4b1a9620a2b720a04c4717f9653392839cfd8a5dceb0` | REA `objdump disassemble` | `mandelbrot_avx_pz_arm64.o` (`zed_fn1`) | **19 ARM64 insns/iter** for 3-insn factorial loop (**6.33x bloat** via `x16`/`x17` bounces + `cbz->b->b`) |
| `ev_b8d59be15ff0f8b3e941c74d07a900134486a98d9ab4a05efedd91c902773a2e` | Ghidra 12.2 `list-procedures` | `mandelbrot_avx_pz_arm64.o` | Proves `zedc --target aarch64-linux --emit-obj` emits hardcoded demo corpus `zed_fn0..zed_fn9` |
| `ev_d6137814e22bf7c39ea8ae85861bcf29b921403ab05b34e6d5a4a9a4104d50c6` | REA `objdump symbols` | `mandelbrot_avx_pz_arm64.o` | Confirms 10 `zed_fn*` symbols + `zed_rodata` + 5 `zed_rt_*` externs |
| `ev_47986b2dc508711f5ffa117e5155199fbe375fb34b6ca82e857e48d16a47e8ed` | Ghidra 12.2 `decompile` | `mandelbrot_avx_c_arm64.o` (`main`) | C99 AArch64 baseline: 9-insn zero-copy FP loop across `d0..d27` |
| `ev_e9795e5b59b7e34a72240e3aac56d5bdd10b66d76991e6886f64d959570764b0` | Ghidra 12.2 `list-procedures` | `mandelbrot_avx_c_arm64.o` | Full inlining into `main` (561 AArch64 insns total) |
| `ev_7a39a2c3c83a49264c137a7ece7162582273a0cbafa8851b860440da36efaccd` | Ghidra 12.2 `decompile` | `nbody_c_arm64.o` (`main`) | C99 AArch64 baseline: NEON `v1.2d` `fmul`/`fadd` + `ldr q1, [x28, x9]` |
| `ev_d099fcd4c6b0c149dfb298b145a294575ebcd582e73d588ec72e530acc7d81f4` | Ghidra 12.2 `list-procedures` | `crypto_ml_dsa_dilithium_ntt_c_arm64.o` | 598 NEON `v*.4s`/`v*.2d` ops, 480 `csel`, 171 `madd` |
| `ev_0070b7b65ccf2842311ac539d38fed358802d4ede1cc1edd5713707b9c5b0b38` | Ghidra 12.2 `decompile` | `crypto_ml_dsa_dilithium_ntt_z_x64` (`poly_inv_ntt_at`) | **535-line decompilation**: `s1_int_mul_slow(p, 0xfc7fdfff)` -> `s1_int_bitand(uVar8, 0xffffffff)` -> `s1_int_drop`; triple `s1_int_add_slow` in `add_q` |
| `ev_dd14fb0fa30bc275d334b0a73ef683a68f9229e7c0cc48ad6fdb8faf3452d4f6` | Ghidra 12.2 `function` | `crypto_ml_dsa_dilithium_ntt_z_x64` (`poly_ntt_at`) | Forward NTT function dossier confirming identical BigInt butterfly overhead |
| `ev_672ee7a4eca96e12e3b01d5d244a1ee74e9cea6ea63de663b01d31ea5a606e11` | Ghidra 12.2 `decompile` | `db_duckdb_hash_agg_late_mat_z_x64.o` (`fill_and_filter`) | **646-line decompilation**: repeated `(param_1[-1] & 0x4008) == 0x4000 && param_1[-2] == 1` checks + `s1_arr_set_checked_rc` trie triggers |
| `ev_bfcaaa9eb6f5da9bcf850cf138ce5edcd0c824c83d383d3e41409ae4f1f8d0d1` | Ghidra 12.2 `decompile` | `mandelbrot_avx_z_x64.o` (`render_row`) | Line 83: `if ((param_5 & 0xffffffffff000000) != 0x5a45444249000000)` ZEDBI guard + `s1_int_mul_slow` FNV cold paths |
| `ev_22012efec03ebebcffddb5ab2bafb965987990c6eec1da65722f064d11f31d42` | REA `objdump disassemble` | `crypto_ml_dsa_dilithium_ntt_z_x64.o` (`poly_inv_ntt_at`) | Constants `0xfc7fdfff`, `0xffffffff`, `0x20` spilled to `-0x88(%rbp)..-0xe8(%rbp)` |
| `ev_8053d6d8c4e129789a5b7b12dd273a7701c0bdf1ca8398482c5f5b978387dc75` | REA `objdump disassemble` | `mandelbrot_avx_z_x64.o` (`render_row`) | 22-insn SSE2 escape loop with 8 redundant `movsd` copies + `movabsq` spilled FP constants |
| `ev_3b969d118f380591eda9d8889ad021d9c578e8c5b05a3760836d4b71b3b3cd55` | REA `objdump disassemble` | `db_duckdb_hash_agg_late_mat_z_x64.o` (`fill_and_filter`) | Repeated flat-array header checks and `s1_arr_set_checked_rc` fallback stubs |
| `ev_4e8a2fdd7bc3635df60b0d405c6bbe691ee72c7489906fe5d0fb74d4b8766f9e` | REA `objdump disassemble` | `nbody_z_x64` (`qt_force`) | 475 insns, 93 `%rbp` spills, 7 `g_s1_bigint_active` checks, 0 VEX/AVX2 |
| `ev_b0e47bf83fdca3fb156e08b14f53e7d5ed00172359c0e183ba1c036dcd49a1a9` | REA `objdump symbols` | `clevernet_h3_quic_z_x64.o` | `chacha_block` = 8,813 insns (>32 KiB) vs C ARM64's 175 insns (50x bloat) |
| `ev_ae47822bfe3e4761fff79be46d4bab22d0645b441a5b23be1215f7d6870bc87e` | REA `objdump symbols` | `compiler_egraph_eqsat_ac_z_x64.o` | Full symbol layout for 12.45x trie-bound e-graph engine |
| `ev_6bd65be6c776616eedfb239c72296b58b647e3bb0207c219333e970cc50f4810` | REA `objdump symbols` | `transformer_attn_c_arm64.o` | 1,045 NEON `v*.2d` + 348 `ldp`/`stp` reference baseline |
| `ev_4fd215723fec8b3bba240c70b72d710d3ce2f6310fcb48531d8d4f51b6614926` | REA `objdump symbols` | `mandelbrot_avx_c_arm64.o` | C ARM64 symbol table baseline |
| `ev_19a2ea0509e096aced0574b1775cef876be6cdb886a59294c134f23ed182e6a2` | REA `objdump symbols` | `nbody_c_arm64.o` | C ARM64 symbol table baseline |
| `ev_3ab27aa22735334e6e65f79d0ede64b79310e1907ae4308bdb984be9294bafaf` | REA `objdump symbols` | `crypto_ml_dsa_dilithium_ntt_c_arm64.o` | C ARM64 NTT symbol table baseline |

---

## 4. Bucket A — Shared Frontend / Low-ZIR / Runtime Defects (`zed/selfhost/stage1_driver/`)

*These defects originate before target selection and degrade x64, ARM64, and WASI identically.*

### A1. Three Incompatible Low-ZIR IR Schemas & Hard-Wired x64 Driver
- **Locations:**
  - `zed/selfhost/stage1_driver/main.zed:164-171` (`run_build_opts` rejects every target != `"x86_64-unknown-linux-gnu"` even though `targets` advertises `aarch64-linux` and `wasm32-wasi`)
  - `zed/selfhost/stage1_driver/compiler.zed:10-20, 198-206` (directly imports `x64_full/{ir,elf64,lower,pipeline}`)
  - `zed/backend/x64_full/ir.zed:246` vs `zed/backend/arm64_full/ir.zed:80` vs `zed/backend/wasm_full/lower_ir.zed:26`
- **Root Cause:** `stage1_driver` lowers directly into `x64_full.IrFunc` (`block_start`/`block_len`, `types`, `phi_dsts`/`phi_srcs`, `IR_CALL_WORD`, opcodes `0..51`). `arm64_full.IrFunc` uses a completely different per-instruction `blk[]`, `vty[]`, `aux[]`, `edge_start`/`edge_len`, `rodata_words`, and opcodes `0..50` (and lacks `load_f64`/`store_f64`). `wasm_full.ZirFunc` uses a stack-machine structured IR (`block`/`loop`/`if`/`else`/`end`, `local.get`/`local.set`) with no CFG-to-structured Relooper/Stackifier adapter.
- **Concrete Fix:** Unify a single target-neutral `zed/backend/lowzir/` `IrFunc` (or provide thin `O(N)` translator passes `x64_ir -> arm64_ir` and CFG-to-structured stackifier `x64_ir -> wasm_zir`) and wire `--target aarch64-linux` and `--target wasm32-wasi` directly into `stage1_driver/compiler.zed` and `stage1_driver/main.zed`.
- **Impact:** Unblocks native self-hosted ARM64 & WASI compilation with all Wave O4–O7 `stage1_driver` IR optimizations (`ir_opt_pipeline.zed`), immediately retiring the legacy boxed Wasm emitter in `zedc`.

### A2. Modular-Mask Checked Multiplication & Shift BigInt Explosion (**26.24x** in Dilithium NTT, **11.83x** in ChaCha20)
- **Locations:** `zed/selfhost/stage1_driver/ir_opt_bigint_elim_rewrite.zed:86-101, 113-199` (`is_mod64_op`, `mark_low63_uses`, `compute_mod64_safe`)
- **Disassembly & Ghidra Evidence (`ev_0070b7b65ccf2842311ac539d38fed358802d4ede1cc1edd5713707b9c5b0b38`):**
  In `crypto_ml_dsa_dilithium_ntt.zed:67-71`, `mont_mul(a, b)` computes:
  `p = a * b; r = shr(p + bitAnd(p * 4236238847, M32) * Q, 32)`.
  Because `a, b` come from `[int]` arrays (`gi(a, j)`), `ir_opt_int_range` cannot prove `st.nb[p] == 1`, so `compute_mod64_safe` (`line 191`: `ok_nb = gi(b, u0, 0) == 1 && gi(b, u1, 0) == 1`) rejects `p * 4236238847` even though its sole consumer is `bitAnd(..., 0xFFFFFFFF)`! At runtime, `p * 4236238847` (~2^78) overflows 64-bit signed int on every single butterfly, executing `s1_int_mul_slow -> s1_bi_from_i128_overflow` (heap alloc + `g_s1_bigint_active = 1`) -> `s1_int_bitand` -> `s1_int_drop_slow` (free)!
  Similarly, in `clevernet_h3_quic::chacha_block` (8,813 insns, `ev_b0e47bf83fdca3fb156e08b14f53e7d5ed00172359c0e183ba1c036dcd49a1a9`), every `shl(x, k)` inside `rotl32` and `load_u32_le` emits a 9-instruction checked-shift sequence (`mov g_s1_bigint_active; test; jne; shl; mov; sar; cmp; jne`) even when immediately masked by `M32`.
- **Concrete Fix:** Add a `IR_INT_MOD64` / wrapping-when-non-bigint mode in `compute_mod64_safe`: whenever an `add`/`sub`/`mul`/`shl` has every non-RC consumer masked to `<= 63` low bits (`low63[i] == 1 && msk[i] == 1`), lower it with **only** the `g_s1_bigint_active == 0` guard (or hoist it to function/loop entry) and **ZERO overflow check (`jo` / `sar+cmp`)** — mathematically exact for all `a, b in Z` because `(a * b) mod 2^k == ((a mod 2^64) * (b mod 2^64)) mod 2^k` and `(a << s) mod 2^k == ((a mod 2^64) << s) mod 2^k`. Additionally, mask `bitAnd(p, M32)` before `* 4236238847` when `M = 0xFFFFFFFF`.
- **Estimated Savings:** **-85% to -92% retired instructions on `crypto_ml_dsa_dilithium_ntt`** (4.98B -> ~400M, collapsing 26.24x -> ~2.1x) and **-65% on `clevernet_h3_quic`** (744M -> ~250M) across x64, ARM64, and WASI!

### A3. Irreversible `S1_ARR_AUX_SHARED_COW` 8-Way Trie Poisoning (**57.8%** of DuckDB, **32.8%** of E-Graph)
- **Locations:** `zed/selfhost/stage1_driver/rt_shim.c:29, 4199-4211, 4653-4665`; `zed/selfhost/stage1_driver/rc_pass.zed` & `ir_opt_arr_uniq.zed`
- **Profile & Ghidra Evidence (`ev_672ee7a4eca96e12e3b01d5d244a1ee74e9cea6ea63de663b01d31ea5a606e11`):**
  In `s1_arr_set` (`rt_shim.c:4199`): once a flat array with `len > 512` hits `rc > 1` twice, `s1_arr_flat_to_trie` permanently converts it to an 8-way pointer-chasing trie. There is zero trie-to-flat deconversion when `rc` returns to 1. In `db_duckdb_hash_agg_late_mat`, `s1_arr_set_trie_scalar_fast` (26.02%) + `s1_rc_drop_trie_scalar` (20.09%) + `s1_arr_get_checked_other` (11.70%) consume **57.81%** of total instructions; in `compiler_egraph_eqsat_ac`, the same three helpers consume **32.81%** (plus cascading slow calls inside `match_sides` and `eg_rebuild`).
- **Concrete Fix:**
  1. In `rt_shim.c:4199`, replace the 1-bit sticky `S1_ARR_AUX_SHARED_COW` trigger with a small CoW threshold (e.g. only convert to trie if `len > 4096` AND `>= 8` shared CoW copies occurred) AND flatten back to `S1_ARR_AUX_FLAT` whenever a trie is mutated at `rc == 1` repeatedly or passed into a flat-fast loop.
  2. In `stage1_driver/ir_opt_field_steal.zed` / `ir_opt_arr_uniq.zed`, linearize struct-field array updates (`s = s with { a = s.a.set(i, v) }`) by stealing `s.a` (`NULL`-ing the slot before `.set`) even across helper call boundaries (`fill_and_filter`, `eg_rebuild`) so `rc == 1` holds on the fast path.
- **Estimated Savings:** **-60% to -70% instructions on `db_duckdb_hash_agg_late_mat`** (10.36x -> ~3.2x) and **-50% to -60% on `compiler_egraph_eqsat_ac`** (12.45x -> ~5.0x) across all targets.

### A4. GVN Refuses to Deduplicate Pure Checked-Int Ops (`add_q` Triple Computation)
- **Location:** `zed/selfhost/stage1_driver/ir_opt_gvn.zed:89` (`local is_pure_gvn_op(op: int, im: int) -> bool = if is_imm_key_op(op) { true } else if im != 0 { false } ...`)
- **Evidence (`ev_0070b7b65ccf2842311ac539d38fed358802d4ede1cc1edd5713707b9c5b0b38`, lines 434–447):** `add_q(a, b) = if a + b >= Q { a + b - Q } else { a + b }` emits **three** separate checked `a + b` computations (`s1_int_add_slow`) because `im == IR_INT_CHECKED (1) != 0` disqualifies `IR_ADD`/`IR_SUB`/`IR_MUL`/`IR_CMP` from GVN!
- **Concrete Fix:** Permit `im == IR_INT_CHECKED` in `is_pure_gvn_op` (excluding trapping `div`/`mod` unless divisor proven nonzero), and ensure `rc_pass` emits an `s1_int_dup` when the deduplicated value has multiple consuming drops (or runs GVN *before* RC insertion, which `ir_opt_pipeline.zed` already supports).
- **Estimated Savings:** **-15% to -25%** on integer-heavy benchmarks (`dilithium_ntt`, `chess_perft`, `lisp_eval`, `sat_dpll`) across all 3 targets.

### A5. Redundant Straight-Line Flat-Array Header Checks & Uneliminated `ZEDBI` Loop Preheader Guards
- **Locations:**
  - `zed/selfhost/stage1_driver/lower_loop_arr_helpers.zed:41-95` (`emit_counted_bound_guard_slow`, `LOOP_GUARD_K[#biTag] = 0x5A45444249000000`)
  - `zed/selfhost/stage1_driver/ir_opt_licm_arr.zed:1-90` (hoists only across natural loops, never intra-block CSE!)
- **Evidence:**
  - `clevernet_bench::fold_resp` (`0x426e5f..0x426eea`): 3 consecutive reads of `%rdi` (`a[idx], a[9], a[10]`) repeat `test %rdi; mov -8(%rdi); and $0x4000; mov (%rdi); mov 0x10(%rdi)` **3 full times** (24 wasted instructions). Same 4x repetition in `chacha_block` (`0x40e27e..0x40e346`).
  - `mandelbrot_avx::render_row` (`ev_bfcaaa9eb6f5da9bcf850cf138ce5edcd0c824c83d383d3e41409ae4f1f8d0d1` line 83) & `fold_resp` (`0x426ef7..0x426f2a`): emit 14 instructions + 3 64-bit `movabsq` constants (`0x5A45444249000000`, `0x10000000000`, `0xFFFFFFFFFF`) on every loop preheader despite `g_s1_bigint_active == 0` already guarded on entry!
- **Concrete Fix:**
  1. Add a dominating-block flat-array header CSE & max-constant-index bounds-check dominance pass in `ir_opt_licm_arr.zed` / `ir_opt_gvn.zed` (if `arr` is flat & `len > 10` dominates `a[9]`, drop the second check entirely and reuse the cached `(data_ptr, len)`).
  2. In `ir_opt_bigint_elim_rewrite.zed`, fold `emit_counted_bound_guard_slow` directly to `v_bound` whenever `v_bound` is proven non-BigInt (`nb == 1`) or inside a BigInt-free function/workspace!
- **Estimated Savings:** **-18% to -30%** on `clevernet_bench`, `clevernet_h3_quic`, `lisp_eval`, `regex_nfa`, and up to 12 `MOVZ`/`MOVK` instructions saved per loop entry on ARM64.

### A6. Frontend Semantic Drift Between `stage2_latest` and `zedc 0.9.0`
- **Observation:** 11/15 canonical benchmarks (`clevernet_bench`, `clevernet_h2_tls`, `clevernet_h3_quic`, `crypto_ml_dsa_dilithium_ntt`, `db_duckdb_hash_agg_late_mat`, `fft_audio_eq`, `lisp_eval`, `microgpt`, `regex_nfa`, `sat_dpll`, `transformer_attn`) compile cleanly under `/tmp/stage2_latest` (x64) but fail `zedc build --target wasm32-wasi` with `E_UNHANDLED_FAILURE` on `.set(...)` and `E_TYPE_MISMATCH` (`expected int[0..], found int[-4..=28]`) on `shl`/`shr`.
- **Concrete Fix:** Retire the legacy `zedc` frontend path by wiring `arm64_full` and `wasm_full` directly into `stage1_driver` (finding A1) and align refinement-bound inference for countdown shifts (`28 - i * 4` for `i in 0..<8`).

---

## 5. Bucket B — x64-Specific Backend Defects (`zed/backend/x64_full/`)

### B1. 0-for-15 VEX / AVX2 / FMA Emission (vs 11,314 VEX / 6,535 YMM in GCC `-O3`)
- **Locations:**
  - `zed/backend/x64_full/x64_fp_lower.zed:458-498` (`fast_lower_f64_direct` hard-codes 2-operand SSE2 `OP[#addsd]`, `OP[#subsd]`, `OP[#mulsd]`, `OP[#divsd]`, never emitting VEX 3-operand `vaddsd`/`vsubsd`/`vmulsd`/`vdivsd`!)
  - `zed/backend/x64_full/simd_avx2_match.zed:1-499` (`try_avx2_auto_dispatch` only matches exact 4-block whole-function raw-pointer loops, matching **0** real `S1Arr` multi-loop functions across all 15 benchmarks)
  - `zed/selfhost/stage1_driver/ir_opt_slp_f64.zed:252-485` (unwired from `ir_opt_pipeline.zed`!)
- **Disassembly Evidence (`ev_8053d6d8c4e129789a5b7b12dd273a7701c0bdf1ca8398482c5f5b978387dc75`):**
  `mandelbrot_avx::render_row` inner escape loop (`0x40df80..0x40dfd9`) executes **22 instructions per iteration**, of which **8 instructions (36.4%) are redundant `movsd` copies** (5 caused by 2-operand destructive SSE2 + 3 caused by uncoalesced loop-backedge phis). Meanwhile GCC emits **4,377 `ymm` ops in `microgpt`**, **857 in `transformer_attn`**, **425 in `dilithium_ntt`**, **341 in `fft_audio_eq`**, and **87 in `nbody`** — while Zed emits **0** across all 15!
- **Concrete Fix:**
  1. Emit VEX 3-operand `vaddsd`/`vsubsd`/`vmulsd`/`vdivsd` in `x64_fp_lower.zed:458-498` whenever `isa_has_features(host_features, FEAT[#avx])` is set (`stage1_driver/ir_build.zed:91` already sets `TIER_V3_PLUS_MASK`!).
  2. Wire `ir_opt_slp_f64.zed` (4-lane `vmovupd` + `vmulpd`/`vaddpd` + `vfmadd231pd`) into `stage1_driver/ir_opt_pipeline.zed` after `optimize_loop_unroll4_workspace` so inner loops inside `mm_nn`, `mm_tn_acc`, `fft_stage`, and `compute_accel_direct` vectorize 4-wide without needing whole-function 4-block shapes.
- **Estimated Savings:** **-36% insns in `mandelbrot_avx`** (1.79x -> ~1.15x), **-55% to -70% insns in `transformer_attn`, `microgpt`, `fft_audio_eq`, `nbody`** (4.25x–5.10x -> ~1.5x–2.0x)!

### B2. Register Starvation & 31.6%–50.5% `%rbp` Stack Spills Across Hot Loops
- **Locations:**
  - `zed/selfhost/stage1_driver/compiler.zed:39` (`#raMaxCalleeGprs -> 5, #raMaxCallerGprs -> 4`) & `zed/backend/x64_full/regalloc.zed:26` (`GPR_POOL_REG` permanently sacrifices **5 GPRs**: `rax, rcx, rdx, r10, r11` — 35.7% of x86-64's 14 usable GPRs!)
  - `zed/backend/x64_full/regalloc.zed:122-136` (`filter_inst_imm_uses` disables `imm_only` constant folding whenever `is_chk` is true, spilling constants like `0x20`, `0xfc7fdfff`, `0xffffffff` to `-0x88(%rbp)..-0xe8(%rbp)` — observed in `ev_22012efec03ebebcffddb5ab2bafb965987990c6eec1da65722f064d11f31d42`!)
  - `zed/backend/x64_full/liveness.zed:286-298, 366-399` (`has_call_in_range` uses linear index spans instead of CFG reachability, so cold non-preserving calls inside a loop's index range clobber all caller-saved GPRs + all 13 XMMs; `is_cold_preserving_call` rejects `TY[#f64]` returns and `stk > 0`; `bi_div_call` is not a preserving cold stub!)
- **Measured Spill Rates in Zed x64 Hot Functions:**
  - `fft_audio_eq::fft_stage`: **303 / 600 insns (50.5%)** are `(%rbp)` memory ops!
  - `transformer_attn::mm_tn_acc`: **319 / 740 insns (43.1%)**
  - `regex_nfa::add_state`: **599 / 1,419 insns (42.2%)**
  - `microgpt::mm_nn`: **184 / 477 insns (38.6%)**
  - `sat_dpll::count_lit_occ`: **570 / 1,507 insns (37.8%)**
  - `lisp_eval::eval_step`: **2,059 / 6,520 insns (31.6%)** (plus 273 `g_s1_bigint_active` checks!)
  - `chess_perft::is_sq_attacked`: **396 / 1,457 insns (27.2%)**
- **Concrete Fix:**
  1. Reclaim `rcx`, `rdx`, and `r10` into `GPR_POOL_REG` (12 allocatable GPRs instead of 9, reserving only `rax` + `r11` as scratch and handling `shl cl`/`div rdx` via targeted register constraints).
  2. Allow `imm_only` / rematerialization of `IR_CONST_I64` and `IR_CONST_F64` (via `.rodata`) regardless of `is_chk` so constants NEVER occupy a GPR or spill slot!
  3. Extend `is_cold_preserving_call` (`liveness.zed:286`) to support `TY[#f64]` returns, `stk > 0`, and checked `div`/`mod` cold stubs, and run `ir_opt_cold_layout` before liveness so cold blocks sit after loop backedges (`b > loop_latch`) and never fall inside linear `(start, best_end)` intervals!
- **Estimated Savings:** **-30% to -45% retired instructions** across `fft_audio_eq`, `transformer_attn`, `microgpt`, `regex_nfa`, `sat_dpll`, `chess_perft`, and `lisp_eval`.

### B3. Non-`.rodata` `f64` Constant Spilling & Excessive Straight-Line Alignment NOPs
- **Locations:**
  - `zed/backend/x64_full/x64_fp_lower.zed:346-364` (`fast_emit_const_f64` emits 10-byte `movabsq $bits, %r10` + stack store `-0xf8(%rbp)` + `movsd` reload instead of `.rodata` RIP-relative `movsd .LC(%rip), %xmm`!)
  - `zed/backend/x64_full/pipeline.zed:36, 109` (`#loop_align_bytes -> 32` emits multi-instruction `nopw` sleds up to 28 bytes in straight-line blocks like `chacha_block` `0x40e2b4..0x40e2cf`!)
- **Concrete Fix:** Pool non-zero `IR_CONST_F64` constants into `.rodata` and rematerialize via `movsd disp32(%rip), %xmm` (or memory-operand `addsd disp32(%rip), %xmm`); restrict `align_unit_loop_headers` strictly to true backward-edge loop headers with `align_bytes = 16` and `max_pad_bytes = 11`.
- **Estimated Savings:** **-5% to -12%** code size and I-cache footprint; eliminates 15+ instructions in `mandelbrot_avx::render_row` preheader.

---

## 6. Bucket C — ARM64-Specific Backend Defects (`zed/backend/arm64_full/`)

*Audited directly on a live emitted pure-Zed AArch64 ELF64 object (`mandelbrot_avx_pz_arm64.o`, 3,248 bytes, 10 functions) via REA + Ghidra 12.2 and source-projected against `clang --target=aarch64-linux-gnu -O3` across all 15 benchmarks.*

### C1. CRITICAL SILENT MISCOMPILATION BUG: `if_convert` Clobbers `then` Result Before `CSEL`
- **Locations:** `zed/backend/arm64_full/lower.zed:288-291`, `zed/backend/arm64_full/if_convert.zed:460-476`, `zed/backend/arm64_full/regalloc.zed:176-200`
- **Ghidra 12.2 & Disassembly Proof (`ev_e2dbd82c86b664a09dd16487c35be72640dac5f72ec5a2cfce09cfb6a7d2d8d3`, `ev_f2b0902067d3b1413b6f85734267d311bcf36bb72ba02b9162ad4e4b386df0d2`):**
  Source IR (`arm64_full/programs.zed:68-90`) is `abs_diff(a, b) = if a < b then b - a else a - b`. Emitted AArch64 machine code in `zed_fn0`:
  ```arm64
  20: sub  x16, x16, x17   ; then arm: b - a
  24: mov  x11, x16        ; store then_x -> x11
  28: mov  x16, x9
  2c: mov  x17, x10
  30: sub  x16, x16, x17   ; else arm: a - b
  34: mov  x11, x16        ; BUG: OVERWRITES x11 (same reg allocated to else_x!)
  40: cmp  x16, x17
  44: mov  x16, x11
  48: mov  x17, x11        ; BOTH inputs loaded from x11!
  4c: csel x8, x16, x17, lt
  ```
  Ghidra 12.2 independently decompiles `zed_fn0` to **`long zed_fn0(long param_1, long param_2) { return param_1 - param_2; }`** (`zed_fn0(3, 10) == -7` instead of `7`!).
- **Root Cause:** `arm64_regalloc_cfg` computes live intervals on the original diamond CFG where `then_blk` and `else_blk` do not interfere, legally assigning `x11` to both `then_x` and `else_x`. Unlike `x64_full/liveness.zed:207-244` (`extend_if_conv_live`), `arm64_full/regalloc.zed` never extends `then_x`/`else_x`/`cmp_lhs`/`cmp_rhs` across convertible diamonds, and `arm64_lower_if_conv_site` emits both arms sequentially without checking register collision.
- **Concrete Fix:** Port `extend_if_conv_live` from `x64_full/liveness.zed:207-244` directly into `arm64_full/regalloc.zed` BEFORE linear scan, AND add a fail-closed register-disjointness assertion in `arm64_lower_if_conv_site` (`if_convert.zed:460`).

### C2. 4x Scratch-Register Bounce (`x16`/`x17`/`d29`/`d30`) on 100% of ALU & FP Instructions
- **Locations:** `zed/backend/arm64_full/lower_ops.zed:314-349` (`emit_int_alu`, `emit_fp_op`, `emit_intrin_op`), `zed/backend/arm64_full/lower_alu.zed:56-120`, `zed/backend/arm64_full/superopt_peephole.zed:215-248`, `zed/backend/arm64_full/lower_ctrl.zed:85-134`
- **Disassembly Proof (`ev_051737f1b75f0787261e4b1a9620a2b720a04c4717f9653392839cfd8a5dceb0`):**
  In `zed_fn1` (simple factorial loop `acc *= cur; cur -= 1; while cur > 1`, `ev_dea3a05811cac45d133b3459e32bb53d8fa3c13a8428267258d91e6c5a2cc897`), `arm64_full` emits **19 instructions per loop iteration** instead of **3** (`mul x9, x9, x11; subs x11, x11, #1; b.gt loop`) — a **6.33x instruction bloat**! Every binary op copies `mov x16, xA; mov x17, xB; op x16, x16, x17; mov xD, x16` (and every `f64` op emits 3 redundant `fmov d29/d30` copies — turning C ARM64's 9-instruction Mandelbrot FP loop into 36 instructions!).
- **Concrete Fix:** Pass `(rd, rn, rm)` physical registers directly to `emit_int_alu_body` / `emit_fp_op_body` / `superopt_peephole` via a helper `reg_or_load(ws, ra, v, scratch)` (mirroring `x64_full/x64_fp_lower.zed:32-42`), emitting `add xD, xA, xB` / `fadd dD, dA, dB` directly whenever operands are register-resident (AArch64 is natively 3-operand!).
- **Estimated Savings:** **-65% to -75% instructions** across EVERY ARM64 function (instant 3x–4x speedup on ARM64)!

### C3. 7-Instruction Branch Trampolines, Missing `CMP+B.cond` / `TBZ`/`TBNZ` Fusion, & Zero Fallthrough Elision
- **Locations:** `zed/backend/arm64_full/lower_step.zed:222-265` (`step_br_if`), `zed/backend/arm64_full/lower_alu.zed:64-69`
- **Disassembly Proof (`ev_051737f1b75f0787261e4b1a9620a2b720a04c4717f9653392839cfd8a5dceb0`):**
  `zed_fn1` emits:
  `80: b 0x84` (unconditional branch to literally `PC + 4`!), followed by `cmp x16, x17; cset x16, gt; mov x12, x16; mov x16, x12; cbz x16, 0xa4; b 0xa8; b 0xd0` — **7 instructions** for `cmp x11, #1; b.le 0xd0` (2 instructions)!
- **Concrete Fix:** Fuse single-use `cmp_*` + `br_if` directly into `cmp xA, xB; b.<inv_cc> else_blk`, fuse `bitAnd(x, 1<<k)` + `br_if` into `tbz`/`tbnz`, elide unconditional `b target` whenever `target == next_block`, and omit empty edge-move trampolines.
- **Estimated Savings:** **-5 instructions per conditional branch** (saves ~25%–35% of dynamic branch-heavy instructions in `chess_perft`, `regex_nfa`, `sat_dpll`, `lisp_eval`, `compiler_egraph`).

### C4. Nine Complete ARM64 Optimization Modules Completely Unwired from `lower.zed`
- **Location:** `zed/backend/arm64_full/lower.zed:8-48` (imports list)
- **Observed Unwired Modules:** `neon_slp_ldp.zed` (2-wide NEON `f64` SLP + `ldp`/`stp` pairing), `neon_fma.zed`, `peephole_neon.zed`, `ccmp_fuse.zed`, `fast_rem_bounds.zed`, `clever_opt.zed`, `loop_idioms.zed`, `bitmask_imm.zed`, and `pgo_layout_arm64.zed` / `pgo_func_layout_arm64.zed` are NEVER imported or invoked by `arm64_compile_cfg_fn`!
- **Contrast vs C99 `clang -O3` across the 15 Benchmarks:** C99 exploits **3,019 NEON SIMD ops** (`transformer_attn`: 1,045; `microgpt`: 985; `dilithium_ntt`: 598; `fft_audio_eq`: 196; `nbody`: 32), **1,735 `ldp`/`stp` pairs**, **544 `madd`/`fmadd`/`msub`**, **469 `extr`/`ubfx`**, **383 pre/post-indexed `[x0, #8]!`**, and **881 `csel`/`ccmp`** — `arm64_full` emits **0** of those in production!
- **Concrete Fix:** Wire `arm64_fuse_ldp_stp_words`, `neon_slp_ldp`, `ccmp_fuse`, `fast_rem_bounds`, `bitmask_imm`, and `madd`/`fmadd` fusion into `arm64_compile_cfg_fn` (`lower.zed:285-355`), and switch `emit_prologue`/`emit_epilogue_ex` (`lower_ops.zed:171-208, 253-284`) from scalar `STR`/`LDR` loops to paired `STP`/`LDP`.

### C5. 16 Registers Locked Out, Inline BigInt Clobbering, Missing `f64` Load/Store & Scaled-Index Addressing
- **Locations:**
  - `zed/backend/arm64_full/regalloc.zed:24-44` (`gpr_slot_to_phys`/`fp_slot_to_phys` only allocate 17 GPRs `x9..x15, x19..x28` and 21 FP regs `d8..d28`, locking out **`x0..x7` and `d0..d7` (16 registers!)** even in leaf loops and forcing 2-insn copies on every `IR_PARAM`/`IR_FPARAM`!)
  - `zed/backend/arm64_full/regalloc.zed:113-114` & `lower_bigint.zed:180-191` (every checked-int op emits 4 inline `ADRP+ADD+LDR+CBNZ` words + inline `BL` inside the hot loop and marks `calls += 1`, destroying all caller-saved registers — unlike x64's out-of-line preserving `x64_cold_stubs.zed`!)
  - `zed/backend/arm64_full/ir_consts.zed:45-47`, `lower_ctrl.zed:105-134`, `encode.zed:394-404` (`load_off`/`store_off` are GPR-only — cannot load/store `d0..d31` for `[f64]` arrays!; `load_idx` hard-codes `scale=0` instead of `lsl #3`, whereas C99 uses **1,197 scaled-index loads** like `ldr x0, [x1, x2, lsl #3]` across the 15 benchmarks; `store_idx` doesn't exist at all!)
  - `zedc --target aarch64-linux --backend pure-zed --emit-obj` (`ev_b8d59be15ff0f8b3e941c74d07a900134486a98d9ab4a05efedd91c902773a2e`) ignores the user `.zed` source and emits the 10-function demo suite `zed_fn0..zed_fn9` from `programs.zed`!
- **Concrete Fix:** Add `x0..x7` and `d0..d7` to the caller-saved pool for non-call-crossing intervals; port `x64_cold_stubs.zed` to ARM64 (`b.vs cold_stub` with fixed-frame caller save/restore); add `load_f64_off`/`store_f64_off`/`store_idx` and `LSL #3` scaling on `ldr_reg`/`str_reg` (`encode.zed:394`).

---

## 7. Bucket D — WASI / WASM32-Specific Backend Defects (`zed/backend/wasm_full/` & `zedc` WASI Emitter)

*Audited across all 15 C99 WASI `.o` modules (`clang --target=wasm32-wasip1 -O3 [-msimd128]`), all 4 buildable Zed WASI `.wasm` modules (`mandelbrot_avx`, `nbody`, `chess_perft`, `compiler_egraph_eqsat_ac`) executed on `wasmtime`, and the pure-Zed `zed/backend/wasm_full/` source tree.*

### D1. Legacy `zedc --target wasm32-wasi` Universal Heap-Boxing, Non-Freeing Bump Allocator, & Dynamic Dispatch (126x–290x Slowdown + 4 GiB OOM Traps)
- **Measured WASI Disassembly (`wasm2wat` / `wasm-objdump -d`) & Runtime (`wasmtime`):**

| Benchmark | C WASI Funcs / Ops / Calls / `lset` / `ltee` / `br_table` | Zed WASI Funcs / Ops / Calls / `lset` / `ltee` / `br_table` | `wasmtime` (`scale=1`) | Slowdown vs C x64 |
|---|---:|---:|---|---:|
| `mandelbrot_avx` | 1 / 837 / 4 / 91 / 49 / 0 | **100 / 7,699 / 1,227 / 1,112 / 88\* / 0** | **2.00s** (PASS) | **126x** |
| `nbody` | 6 / 2,836 / 77 / 209 / 181 / 0 | **118 / 14,017 / 2,579 / 2,514 / 88\* / 0** | **1.16s** (PASS) | **290x** |
| `chess_perft` | 8 / 5,049 / 45 / 288 / 240 / 15 | **117 / 20,557 / 4,244 / 4,010 / 88\* / 0** | **TRAP (`func 4` OOM) at 11.90s** | **CRASH** |
| `compiler_egraph_eqsat_ac` | 4 / 10,890 / 22 / 742 / 658 / 10 | **111 / 21,677 / 4,381 / 4,351 / 88\* / 0** | **TRAP (`func 4` OOM) at 3.61s** | **CRASH** |

*\*Note: ALL 88 `local.tee` instructions across all 4 Zed `.wasm` modules live inside the ~80 statically-injected runtime helper functions (`func 4..82`); user functions emit literally **0** `local.tee` instructions!*

- **Five Compounding Defects Observed in Emitted `.wasm` Bytecode:**
  1. **Never-freeing 32-bit bump allocator (`func 4`)**: `global.get 0` increments forever with zero Perceus RC deallocation and zero `RC=1` in-place array/struct reuse; traps `unreachable` at 4 GiB (`4294967280`) or failed `memory.grow` — directly crashing `chess_perft` and `compiler_egraph_eqsat_ac`!
  2. **Heap-boxing EVERY `f64` literal and FP result (`func 28 -> func 9 -> func 4`)**: In `mandelbrot_avx` `func 90` (`escape_iter`), there are **107 `i64` locals and 0 `f64` locals**. Even literal `0.0` (`i64.const 0; i64.const 10; call 9`) and every `f64.add`/`sub`/`mul` calls `func 26` (unbox LHS via `call 5` + `call 6` + `f64.load`), `func 26` (unbox RHS), `f64.op`, then `func 28` (NaN-canon + heap-allocate 8 bytes via `func 4`!) -> ~120 Wasm ops + 16 B leaked per single FP op!
  3. **Polymorphic tag-checked arithmetic (`func 32`) & `i64.div_s` on every integer multiply (`func 34`)**: `func 32` (`+`) dynamically checks tag 5 (string), tag 10 (`f64`), tag 11 (`f32`), before unboxing `i64` (`func 11`), calling overflow-checked `func 31`, and re-boxing (`func 10`); `func 34` executes a full 64-bit `i64.div_s` (`(a * b) / b != a`) on every integer multiplication!
  4. **Dynamic field-ID struct lookup & heap record reallocation (`func 85`, `func 24`, `func 16`)**: `Fnv64` (2 integers!) calls `func 24` to look up fields dynamically and `func 16` to bump-allocate a 32-byte key/value record on every update!
  5. **~80 unused runtime helpers bloated into every `.wasm` module**: Even pure-integer `chess_perft` and `compiler_egraph_eqsat_ac` ship 100+ functions including float boxing helpers, string concats, and tag helpers; zero `br_table` switches (vs 25 in C WASI), zero `return_call`, zero `local.tee` in user code.

### D2. Pure-Zed `zed/backend/wasm_full/` Lowering & Optimization Defects
Even after `stage1_driver` is wired to emit unboxed static-typed Wasm via `zed/backend/wasm_full/` (which eliminates D1 completely!), auditing `wasm_full/` reveals **four critical backend defects** that must be fixed simultaneously:
1. **Superoptimizer completely disabled when ANY checked-int op exists (`zed/backend/wasm_full/lower.zed:78-79`)**:
   ```zed
   has_bi_fn = !is_cryptosafe && func_has_checked_int(f);
   f_opt = if has_bi_fn then f else superopt_zir_func(f);
   ```
   Because almost every non-`@cryptosafe` function contains at least one checked integer op, `superopt_zir_func` (`superopt_peephole.zed:113-179`) — which provides `local.set k; local.get k -> local.tee k`, 7-to-3 `i64.rotl`/`i64.rotr`, constant-mul shift-add, and `+0`/`*1` elimination — is **skipped on ~100% of normal functions**!
   - **Fix:** Make `superopt_zir_func` preserve `arg1 == ZIR_INT_MODE[#checked]` (only rewriting unchecked ops while still running `local.tee`, rotate fusion, and unchecked algebraic folds across the entire function) and run it unconditionally!
2. **Checked `i64.mul` emits `i64.div_s` on EVERY multiplication (`zed/backend/wasm_full/lower_bigint.zed:171-194`)**:
   `lower_wasm_checked_mul` emits 4 nested `if/else` blocks + `local.tee sr; local.get sa; i64.div_s; local.get sb; i64.ne` (~40–80 CPU cycles per multiply on Wasmtime/V8!) and `lower_wasm_checked_add_sub` (`lines 119-135`) emits **24 Wasm ops + 3 scratch locals + `global.get 0` + 2 nested `if/else` blocks** on every `+`/`-`.
   - **Fix:** First, apply `stage1_driver`'s `ir_opt_bigint_elim` + `ir_opt_int_range` BEFORE lowering to `wasm_full` so 95%+ of loop arithmetic is already unchecked `i64`! Second, for remaining checked `i64.mul`, guard with a 3-insn fast-range check `((a | b) + 0x80000000) < 0x100000000` (fits signed 32-bit -> `i64.mul` cannot overflow!) before ever falling back to `i64.div_s` or 64×64 hi-half check!
3. **SIMD128 (`v128`) is 100% unwired from `wasm_full/lower.zed` (`wasm_full/lower.zed:1-34`, `simd128_lower.zed`, `wasm_simd128_opt.zed`)**:
   Whereas `clang --target=wasm32-wasip1 -O3 -msimd128` emits **1,245 `v128` ops in Dilithium NTT, 490 in `transformer_attn`, 256 in `fft_audio_eq`, 72 in `nbody`, and 5 in `mandelbrot_avx`** (**2,068 total**), `wasm_full/lower_ir.zed` and `lower_ops.zed` have zero `v128` opcodes in `ZIR_OP`!
   - **Fix:** Add `v128` value type + `f64x2`/`i32x4`/`v128.load`/`v128.store` opcodes to `ZIR_OP` / `lower_ops.zed` and lower `stage1_driver/ir_opt_slp_f64.zed` 2-wide/4-wide SLP bundles to `f64x2` on WASI (just as x64 lowers to AVX2 `ymm` and ARM64 lowers to NEON `v*.2d`).
4. **Suboptimal `i64Neg` and missing stack-top expression forwarding (`wasm_full/lower_ops.zed:239`, `superopt_peephole.zed`)**:
   `#i64Neg` emits `i64.const -1; i64.mul` (3-cycle mul) instead of `i64.const 0; ...; i64.sub`; and `superopt_peephole.zed` only fuses adjacent `local.set k; local.get k -> local.tee k` without eliminating dead single-use locals (`local.set k; ...; local.get k` with stack-top forwarding).

---

## 8. Prioritized Cross-Target Fix Roadmap (Ranked by ROI Across All 3 Targets)

| Rank | Bucket | Fix & Exact Compiler Files | Targets Helped | Quantified Expected Gain |
|---:|:---:|---|---|---|
| **1** | **C (Correctness!)** | Fix `arm64_full` `if_convert` silent miscompilation (`zed_fn0` returns `a - b` instead of `abs_diff(a, b)`) by porting `extend_if_conv_live` to `arm64_full/regalloc.zed` + disjointness check in `arm64_full/if_convert.zed:460` | ARM64 | **Eliminates silent data corruption** |
| **2** | **A** | Modular-mask unchecked lowering under `g_s1_bigint_active == 0` in `stage1_driver/ir_opt_bigint_elim_rewrite.zed:178-198` (`bitAnd(mul/shl, mask)` never checks overflow) + GVN on checked-int ops (`ir_opt_gvn.zed:89`) | **x64 + ARM64 + WASI** | **`dilithium_ntt`: 26.24x -> ~2.1x (-90%)**; **`h3_quic`: 11.83x -> ~3.5x (-65%)** |
| **3** | **A + D** | Unify Low-ZIR adapter + wire `arm64_full` and unboxed `wasm_full` directly into `stage1_driver/{main,compiler}.zed` (retiring legacy boxed `zedc` Wasm bump-allocator emitter) | **ARM64 + WASI** | **WASI: 50x–200x speedup (`mandelbrot` 2.00s -> ~15ms, `nbody` 1.16s -> ~8ms); fixes 4 GiB OOM crashes on `chess_perft` & `egraph`!** |
| **4** | **A** | Fix `rt_shim.c:4199, 4653` irreversible `S1_ARR_AUX_SHARED_COW` trie poisoning (raise threshold + flatten on `rc == 1`) + struct-field array stealing in `ir_opt_field_steal.zed` | **x64 + ARM64 + WASI** | **`db_duckdb`: 10.36x -> ~3.2x (-65%)**; **`egraph`: 12.45x -> ~5.0x (-55%)** |
| **5** | **C** | Direct 3-operand register selection in `arm64_full/{lower_ops,lower_alu,lower_ctrl,superopt_peephole}.zed` + `cmp+br_if -> b.cond` fusion & fallthrough elision (`lower_step.zed:222`) + unlock `x0..x7`/`d0..d7` (`regalloc.zed:24`) | ARM64 | **-65% to -75% ARM64 instructions (3x–4x across all 15 benchmarks!)** |
| **6** | **B** | Reclaim `rcx`/`rdx`/`r10` in `x64_full/regalloc.zed:26` (9 -> 12 GPRs), allow `imm_only` constants across `is_chk` (`regalloc.zed:122`), preserve `f64`/stack-arg/`div` cold stubs (`liveness.zed:286, 366`) | x64 | **Cuts 32%–50% `%rbp` stack spills -> -30% to -45% insns across 8+ benchmarks** |
| **7** | **A + B + C + D** | Emit VEX 3-operand scalar `vaddsd`/`vmulsd` + `.rodata` `f64` loads (`x64_fp_lower.zed:346, 458`) + wire `ir_opt_slp_f64.zed` into `ir_opt_pipeline.zed` targeting AVX2 `ymm` (x64), `arm64_full/neon_slp_ldp.zed` (ARM64), and `wasm_full/simd128_lower.zed` (WASI) | **x64 + ARM64 + WASI** | **Closes 0-vs-6,535 YMM / 0-vs-3,019 NEON / 0-vs-2,068 SIMD128 vector gap (-35% to -70% on FP/vector suite)** |
| **8** | **A + C + D** | Intra-block flat-array header CSE (`ir_opt_licm_arr.zed`), strip `ZEDBI` preheader guards in BigInt-free fns (`lower_loop_arr_helpers.zed:41`), wire remaining 8 `arm64_full` passes (`ldp`/`stp`, `ccmp`, `fast_rem`, `bitmask_imm`), re-enable `wasm_full` `superopt_zir_func` with checked-int (`wasm_full/lower.zed:78`) + 32-bit fast-path `checked_mul` (`wasm_full/lower_bigint.zed:171`) | **x64 + ARM64 + WASI** | **-15% to -30% across remaining control/parser/VM benchmarks (`clevernet_bench`, `lisp_eval`, `regex_nfa`, `chess_perft`, `sat_dpll`)** |
