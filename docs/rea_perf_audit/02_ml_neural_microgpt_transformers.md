# Batch 02 Performance & Reverse-Engineering Audit: ML, Neural Networks, MicroGPT & Transformers

**Targets Audited:** `x86_64-linux` (GCC 14 `-O3 -march=native -ffp-contract=off` vs Pure-Zed `/tmp/stage2_latest` + `/tmp/rt_shim_v13.o`), `aarch64-linux` (Clang `-O3 -ffp-contract=off` vs `zed/backend/arm64_full/`), and `wasm32-wasi` (Clang `-O3` & `-O3 -msimd128` vs `zedc build --target wasm32-wasi` + `zed/backend/wasm_full/`).  
**Tooling:** REA 7.2.0 (`rea` CLI) + Ghidra 12.2 (`GHIDRA_INSTALL_DIR=/home/luke/opt/ghidra_12.2_PUBLIC`), `perf stat` / `perf record` (`instructions:u`, `cycles:u`), `objdump -dr`, `llvm-objdump -d`, `wasm-objdump -d`, `wasm2wat`, `wasmtime`.  
**Scope:** All **30** `(C99, Zed)` benchmark pairs across all 27 assigned directories under `/home/luke/Work/zed-impl/benchmarks/c_vs_zed/` (including all 4 sub-benchmarks in `nn_train/` and `ml/mlp_adamw`).

---

## 1. Executive Summary

Across the **27 bit-exact parity-matched ML/NN benchmarks** on x86-64 (of 30 total; 2 have x64 numeric mismatches and 1 crashes with `SIGSEGV`, documented in §8):

- **Aggregate x64 Instruction Overhead:** Pure-Zed retires **50.06B** user instructions vs **8.01B** for C99 (**6.25× total**, **6.94× geometric mean**, **4.28× geomean cycles**; across all 29 non-crashing benchmarks: **6.99× geomean instructions**, **4.31× geomean cycles**).
- **Two Sharp Performance Regimes on x64:**
  1. **Catastrophic Persistent-Trie Regime (12.3×–41.4×):** 5 benchmarks (`rnn_lstm_bptt` **41.38×**, `ml_xgboost_hist_split` **38.01×**, `vit_patch_transformer` **34.25×**, `neural_mamba_ssm_scan` **23.99×**, `bpe_tokenizer_gpt4` **12.28×**) spend **37.5%–70.6% of all retired instructions inside 8-way persistent trie shims** (`s1_arr_get_checked_other`, `s1_arr_set_trie_scalar_fast`, `s1_rc_drop_trie_scalar`). These 5 benchmarks alone consume **15.32B instructions** (**30.6% of the entire 27-benchmark suite**, **31.11×** over C99's 492M). Every one is caused by a two-stage kill chain: a single avoidable `rc++` before `.set()` (missing pure-read-above-set hoisting or per-field struct stealing) triggering a **sticky poison flag (`S1_ARR_AUX_SHARED_COW`)** and **irreversible `s1_arr_flat_to_trie()` demotion** in `rt_shim.c`.
  2. **Dense Compute & Register-Starvation Regime (2.3×–18.9×):** Even with 100% flat unique arrays, Pure-Zed emits **0 AVX2 `%ymm` instructions across all 30 benchmarks** (vs **45,483** in C99 under strict IEEE-754 `-ffp-contract=off`), loses **36% of the x86-64 GPR file** to a hardcoded 9-GPR pool (`COMP_SPEC`/`GPR_POOL_REG`), causing **95,000+ static `(%rbp)` stack-slot accesses** (**35%–47%** of instructions in hot kernels like `flash_bwd_tile` and `gemm_tile_block`), runs IV strength reduction *before* 4× loop unrolling so lanes 1–3 recompute 64-bit `imul`s every iteration, fails to merge `lea + movsd` into SIB addressing, and retains **3,128 `g_s1_bigint_active` guards** despite zero BigInt usage.
- **ARM64 (`aarch64-linux`) Gap:** C99 emits **42,350 NEON vector operands** (`vN.2d`/`vN.4s`, `ldp q, q`, lane-broadcast `fmul v.2d, v.2d, v.d[0]`) across the 30 benchmarks. Pure-Zed's `arm64_full` backend (`gemm_z_arm64.o`, Ghidra-verified) bounces **every single integer, FP, load, and store instruction** through fixed scratch registers (`x16`/`x17`/`x8`, `d29`/`d30`/`d31`) — **5.5× FP overhead** (11 `fmov`s for 2 FP ops in `zed_fn3`) — emits **7-instruction, 3-branch** conditionals (`cmp+cset+mov+mov+cbz+b+b`), and leaves `neon_fma.zed`, `neon_slp_ldp.zed`, `ccmp_fuse.zed`, and `fast_rem_bounds.zed` **completely unwired** in `arm64_full/lower.zed`.
- **WASI (`wasm32-wasi`) Catastrophe:** Only **9/30** ML benchmarks pass `zedc`'s frontend for WASI, and **6/9 trap with `unreachable` (linear-memory OOM)** under `wasmtime`. Bytecode inspection of `nn_train_gemm_z_wasi.wasm` and `transformer_z_wasi.wasm` proves `zedc --target wasm32-wasi` still routes to the legacy boxed WAT emitter (`zed/selfhost/codegen/wasm/`): **every `f64` constant and `f64.add`/`f64.mul` result heap-allocates a fresh 8-byte box in a bump allocator (`$alloc`) with zero freeing**, **every `arr.set` performs a full $O(N)$ array copy (`$slice`)**, **every `i64.mul` executes `i64.div_s`**, and **0 `v128` SIMD128 instructions** are emitted (vs **2,401** in C99 `microgpt -msimd128`). As a result, `transformer_z_wasi.wasm` takes **9.32 s at scale 1** (~2,400× slower per unit work than native C99). Meanwhile, the unboxed + SIMD128 `zed/backend/wasm_full/` backend already exists in-tree but is unwired.

---

## 2. Complete 30-Benchmark Cross-Target Telemetry Matrix

All x64 benchmarks measured via `perf stat -e instructions:u,cycles:u` at scale `8` (or `scale.conf` `SCALE_8X`: `attention=16`, `gemm=256`, `mlp_backprop=200`; `neural_vit_flash_infer=1` crashed). Static counts are from `objdump -d` (`_c_x64`), `objdump -dr` (`_z_x64.o`), `llvm-objdump -d` (`_c_arm64.o`), and `wasm-objdump -d` (`_c_wasi.o`, `_z_wasi.wasm`).

| # | Benchmark | Scale | C99 x64 Insns | Zed x64 Insns | Insn Ratio (Z/C) | Cyc Ratio (Z/C) | Parity | C99 x64 `%ymm` | Zed x64 `%ymm` | C99 ARM64 NEON `v` | Zed `bigint` | Zed `(%rbp)` | Zed `idiv` | Zed WASI |
|---:|---|---:|---:|---:|---:|---:|:---:|---:|---:|---:|---:|---:|---:|:---|
| 1 | `rnn_lstm_bptt` | 8 | 173,382,974 | 7,174,247,315 | **41.38×** | **19.77×** | PASS | 2,810 | 0 | 1,343 | 72 | 1,875 | 12 | FE fail (1) |
| 2 | `ml_xgboost_hist_split` | 8 | 58,410,086 | 2,220,052,965 | **38.01×** | **18.73×** | PASS | 40 | 0 | 46 | 319 | 5,047 | 0 | FE fail (1) |
| 3 | `vit_patch_transformer` | 8 | 64,515,069 | 2,209,800,271 | **34.25×** | **16.32×** | PASS | 5,670 | 0 | 2,254 | 69 | 2,302 | 12 | FE fail (3) |
| 4 | `neural_mamba_ssm_scan` | 8 | 111,524,035 | 2,675,436,442 | **23.99×** | **14.32×** | PASS | 1,621 | 0 | 1,572 | 110 | 4,594 | 0 | FE fail (4) |
| 5 | `cnn_mnist_train` | 8 | 85,608,842 | 1,620,994,346 | **18.93×** | **8.73×** | PASS | 623 | 0 | 1,114 | 36 | 1,397 | 21 | Built (OOM trap) |
| 6 | `cnn_backprop_im2col` | 8 | 140,720,958 | 2,226,281,309 | **15.82×** | **11.32×** | PASS | 5,984 | 0 | 1,824 | 68 | 2,188 | 82 | FE fail (6) |
| 7 | `bpe_tokenizer_gpt4` | 8 | 84,494,686 | 1,037,640,335 | **12.28×** | **13.15×** | PASS | 194 | 0 | 33 | 252 | 4,799 | 8 | FE fail (2) |
| 8 | `neural_flash_attn_tiled` | 8 | 117,106,072 | 1,334,137,776 | **11.39×** | **5.16×** | PASS | 905 | 0 | 527 | 94 | 4,222 | 0 | FE fail (6) |
| 9 | `nn_train/mlp_backprop` | 200 | 120,159,671 | 1,142,788,714 | **9.51×** | **5.65×** | PASS | 554 | 0 | 874 | 38 | 2,315 | 16 | Built (OOM trap) |
| 10 | `nn_conv_backprop` | 8 | 82,322,372 | 712,531,532 | **8.65×** | **7.39×** | PASS | 428 | 0 | 850 | 33 | 1,353 | 10 | **Runs (0.97s @1)** |
| 11 | `neural_gnn_gcn` | 8 | 408,524,648 | 3,196,794,093 | 7.83× | 4.61× | **DIFF** | 881 | 0 | 581 | 221 | 3,677 | 7 | FE fail (2) |
| 12 | `nn_train/attention` | 16 | 13,721,026 | 104,705,401 | 7.63× | 5.10× | **DIFF** | 1,380 | 0 | 1,168 | 33 | 1,479 | 27 | **Runs (0.95s @2)** |
| 13 | `llama_quant_q4_gemv` | 8 | 372,260,594 | 2,291,926,090 | **6.16×** | **4.59×** | PASS | 424 | 0 | 905 | 91 | 3,730 | 0 | FE fail (4) |
| 14 | `ml/mlp_adamw` | 8 | 28,462,707 | 156,938,338 | **5.51×** | **2.79×** | PASS | 1,088 | 0 | 646 | 47 | 3,505 | 11 | Built (OOM trap) |
| 15 | `neural_bert_gelu_layernorm` | 8 | 173,232,165 | 932,468,983 | **5.38×** | **3.32×** | PASS | 2,992 | 0 | 3,997 | 109 | 3,251 | 1 | FE fail (1) |
| 16 | `ml_diffusion_unet_step` | 8 | 430,680,932 | 2,123,209,460 | **4.93×** | **2.81×** | PASS | 891 | 0 | 1,570 | 81 | 4,032 | 1 | FE fail (6) |
| 17 | `neural_flash_attn_tiled_f64` | 8 | 806,581,142 | 3,847,891,099 | **4.77×** | **2.88×** | PASS | 467 | 0 | 2,881 | 103 | 4,836 | 0 | FE fail (2) |
| 18 | `neural_adamw_lora_finetune` | 8 | 773,447,814 | 3,478,411,077 | **4.50×** | **2.81×** | PASS | 1,484 | 0 | 1,931 | 135 | 3,018 | 1 | Built (OOM trap) |
| 19 | `microgpt` | 8 | 65,371,427 | 270,736,601 | **4.14×** | **3.00×** | PASS | 7,826 | 0 | 2,789 | 75 | 4,361 | 3 | FE fail (60) |
| 20 | `transformer_attn` | 8 | 215,783,098 | 865,261,940 | **4.01×** | **2.64×** | PASS | 1,400 | 0 | 2,773 | 69 | 4,480 | 6 | FE fail (50) |
| 21 | `neural_ssm_selective_scan_bwd` | 8 | 751,065,399 | 2,772,071,451 | **3.69×** | **2.45×** | PASS | 145 | 0 | 97 | 74 | 2,524 | 0 | FE fail (2) |
| 22 | `neural_gemma_gqa_rope_swiglu` | 8 | 673,128,864 | 2,448,366,622 | **3.64×** | **1.69×** | PASS | 1,260 | 0 | 4,369 | 90 | 2,201 | 0 | FE fail (1) |
| 23 | `nn_train/viterbi_hmm` | 8 | 688,177,185 | 2,431,655,651 | **3.53×** | **2.38×** | PASS | 44 | 0 | 1,096 | 144 | 4,236 | 18 | FE fail (1) |
| 24 | `neural_lora_finetune` | 8 | 286,200,565 | 971,907,582 | **3.40×** | **2.97×** | PASS | 813 | 0 | 706 | 128 | 2,878 | 0 | FE fail (1) |
| 25 | `ml_kv_cache_gqa_decode` | 8 | 421,548,932 | 1,409,021,459 | **3.34×** | **1.63×** | PASS | 2,948 | 0 | 4,214 | 68 | 3,173 | 0 | FE fail (5) |
| 26 | `neural_moe_sparse_router` | 8 | 422,366,205 | 1,400,304,367 | **3.31×** | **2.06×** | PASS | 307 | 0 | 191 | 169 | 3,906 | 0 | FE fail (4) |
| 27 | `neural_rwkv_wkv_recurrence` | 8 | 334,726,723 | 1,013,476,045 | **3.03×** | **1.73×** | PASS | 1,298 | 0 | 979 | 75 | 3,536 | 1 | FE fail (1) |
| 28 | `nn_train/gemm` | 256 | 106,383,615 | 312,602,173 | **2.94×** | **2.32×** | PASS | 80 | 0 | 58 | 73 | 1,117 | 11 | Built (OOM trap) |
| 29 | `transformer` | 8 | 423,393,173 | 984,054,780 | **2.32×** | **1.49×** | PASS | 342 | 0 | 724 | 124 | 1,859 | 57 | **Runs (9.32s @1)** |
| 30 | `neural_vit_flash_infer` | 1 | 59,060,011 | 4,590,549 | — | — | **SEGV** | 584 | 0 | 238 | 60 | 2,910 | 25 | Built (OOM trap) |
| **Σ** | **Total / Geomean (27 matched)** | — | **8.01B** | **50.06B** | **6.94× GM** | **4.28× GM** | 27/30 | **45,483** | **0** | **42,350** | **3,128** | **95,801** | **330** | **9 built / 3 run** |

*Note on FMA (`-ffp-contract=off` vs `fast`):* Under `-ffp-contract=off` (strict IEEE-754 parity), both C99 and Zed emit `0` FMA (`vfmadd`/`fmla`), proving that C99's **45,483 `%ymm`** and **42,350 NEON `v`** instructions come from **strict IEEE-754 packed `vmulpd`/`vaddpd`/`fmul v.2d`** rather than FMA contraction. Recompiling C99 with `-ffp-contract=fast` enables `990` `vfmadd`s in `microgpt` (reducing C99 instructions only `3.3%`, from `65.37M` to `63.22M`, cycles `35.03M`) and `11` `vfmadd`s in `nn_train/gemm` (`113.9M` insns / `65.3M` cyc). Thus **bit-exact AVX2/NEON vectorization** recovers the vast majority of the SIMD gap without violating IEEE-754 parity; opt-in `@approx` FMA adds a further 5–15% cycle reduction in latency-bound kernels.

---

## 3. REA + Ghidra 12.2 Evidence Ledger

All native static disassembly and decompilation observations in this audit are anchored to the following REA 7.2.0 Evidence IDs:

| Target Artifact (Arch) | Operation / Provider | Procedure / Scope | REA Evidence ID |
|---|---|---|---|
| `microgpt_z_x64` (`x86_64`) | `decompile` (`ghidra` 12.2) | `mm_tn` | `ev_2b6e7ecd624bfe147aa4da546434931b25c9fc429826d0f2a267f67231b72468` |
| `microgpt_z_x64` (`x86_64`) | `function` (`ghidra` 12.2) | `mm_nn` | `ev_b0206c4603718cc80577910160427c4c9195d36e699245d2f1babaa369b9a34b` |
| `transformer_attn_z_x64` (`x86_64`) | `decompile` (`ghidra` 12.2) | `mm_tn_acc` | `ev_7080508ae81f1f8beb7f47e542867e785ab77eb09ee03591b412faf38b20333f` |
| `neural_flash_attn_tiled_f64_z_x64` (`x86_64`) | `decompile` (`ghidra` 12.2) | `flash_bwd_tile` | `ev_290e4850d1492ed6d610784b38faad43eaa3c42851b011e5b479179fe696171a` |
| `neural_flash_attn_tiled_f64_z_x64` (`x86_64`) | `function` (`ghidra` 12.2) | `flash_fwd_row` | `ev_cc9850c8394ae35a803de0394ba3a7701bd13ee09b99ca6914c31cd7bf16a9bf` |
| `llama_quant_q4_gemv_z_x64` (`x86_64`) | `decompile` (`ghidra` 12.2) | `dot8` | `ev_1e214a60fa3f94a49a811155bec35df9d399818e9de05f3a7de95032060863a7` |
| `llama_quant_q4_gemv_z_x64` (`x86_64`) | `function` (`ghidra` 12.2) | `q4_gemv` | `ev_9342823d8b1a961d4b5f23d144de11d544196391601eadbd47bf03377799c13d` |
| `rnn_lstm_bptt_z_x64` (`x86_64`) | `decompile` (`ghidra` 12.2) | `bptt_weights` | `ev_2bc315d4c07fa5b0325e4f04ae3e9ff93fc7163ab322de4005a790d1fa41b9c3` |
| `cnn_mnist_train_z_x64` (`x86_64`) | `decompile` (`ghidra` 12.2) | `conv2d_relu_fwd` | `ev_b492ce77d77360b78967f5ad71f704b1e9e36aeccffa658fa5e50a34ee1fa405` |
| `microgpt_c_arm64.o` (`aarch64`) | `list-procedures` (`ghidra` 12.2) | all procedures | `ev_9fe3ef1cc2a6ed11120078212ceecc351acc916edda8c8a1b240fa2f48b13e75` |
| `gemm_z_arm64.o` (`aarch64` Pure-Zed) | `list-procedures` (`ghidra` 12.2) | `zed_fn0..9` | `ev_b8d59be15ff0f8b3e941c74d07a900134486a98d9ab4a05efedd91c902773a2e` |
| `gemm_z_arm64.o` (`aarch64` Pure-Zed) | `decompile` (`ghidra` 12.2) | `zed_fn1` (int loop) | `ev_dea3a05811cac45d133b3459e32bb53d8fa3c13a8428267258d91e6c5a2cc897` |
| `gemm_z_arm64.o` (`aarch64` Pure-Zed) | `decompile` (`ghidra` 12.2) | `zed_fn3` (FP FMA) | `ev_b4c4f9dbfcd44d75a5a9a12baa833b798dd13fbfa6ffa92640dc260b7cc764e1` |
| `vit_patch_transformer_z_x64` (`x86_64`) | `inspect-with-objdump` (`symbols`, `disassemble`) | `mat_bwd` | `ev_4a3543d0cdb17f59c29c1a04f1a59867ef3422e426a6d5b3ce27146b13e7dbca`, `ev_5dd57739029f2228a61b0875cca3c90ef3c34d8fa50e98c0c97ff901a0ca5cc8` |
| 10 Hot Zed x64 Kernels (`x86_64`) | `inspect-with-objdump` (`disassemble`) | `conv2d_relu_fwd`, `dot8`, `mm_tn`, `build_hist`, `flash_bwd_tile` (`_f64` & `_tiled`), `gemm_tile_block`, `bptt_weights`, `mm_tn_acc`, `matvec_off` | `ev_ee16e6bf2be641f9...`, `ev_16b4fdca9fed90d0...`, `ev_73e86b49b44acda4...`, `ev_a7d469fe24c525be...`, `ev_7bb6efb93e243a3b...`, `ev_a1e210029e1cf153...`, `ev_8279490f364b1fd9...`, `ev_67eafbbb3aca71b6...`, `ev_833783b1e2d39cc6...`, `ev_b4326bc63f11a5b9...` |

---

## 4. Deep-Dive x86-64 Disassembly & Decompilation Findings

### 4.1 Finding 1 (30.6% of Suite Insns): Avoidable `rc++` + Sticky `S1_ARR_AUX_SHARED_COW` Poison -> Irreversible Flat-to-Trie Demotion (12.3×–41.4×)

`perf record -e instructions:u` profiles across the 5 worst trie-affected benchmarks prove that **37.5%–70.6% of all retired instructions** execute inside 8-way persistent-trie fallback shims:

| Benchmark | Z/C Ratio | `s1_arr_get_checked_other` | `s1_arr_set_trie_scalar_fast` | Other Trie/RC Shims | Total Trie Shim Share |
|---|---:|---:|---:|---:|---:|
| `rnn_lstm_bptt` | **41.38×** | 30.35% | 24.40% | 3.26% (`s1_arr_get_checked`) | **58.01%** |
| `ml_xgboost_hist_split` | **38.01×** | 32.71% | 31.51% | 2.76% (`set_checked_rc_nonscalar`) | **66.98%** |
| `vit_patch_transformer` | **34.25×** | 25.81% | 30.68% | 2.70% (`s1_arr_get_checked`) | **59.19%** |
| `neural_mamba_ssm_scan` | **23.99×** | 46.54% | 17.28% | 6.79% (`s1_rc_drop_trie_scalar_multi`) | **70.61%** |
| `bpe_tokenizer_gpt4` | **12.28×** | 9.88% | 15.38% | 12.21% (`s1_rc_drop_trie_scalar`) | **37.47%** |

**Disassembly Smoking Gun (`rnn_lstm_bptt::bptt_gates`, 41.38×; identical in `neural_mamba_ssm_scan::ssm_scan_fwd`, 23.99×):**

```asm
; rnn_lstm_bptt_z_x64.o <bptt_gates> (0x6c2e..0x6c6d):
    6c2e: test   %r14,%r14
    6c31: je     6c41
    6c33: mov    -0x10(%r14),%r10
    6c37: add    $0x1,%r10           ; <-- rc(%r14) incremented 1 -> 2!
    6c3b: je     6c41
    6c3d: mov    %r10,-0x10(%r14)    ; <-- rc == 2 now written to header!
    6c41: movq   %xmm0,%rsi
    6c46: test   %r14,%r14
    6c49: je     71bf
    6c4f: mov    -0x8(%r14),%r8
    6c53: and    $0x4008,%r8
    6c5a: cmp    $0x4000,%r8
    6c61: jne    71bf
    6c67: mov    -0x10(%r14),%r8     ; <-- IMMEDIATELY checks rc == 1!
    6c6b: cmp    $0x1,%r8            ; <-- GUARANTEED FALSE -> ALWAYS jumps to s1_arr_set_checked_rc_slow!
```

In `rnn_lstm_bptt.zed:287-289`, the user wrote:
```zed
w1 = sf(ws, 1440 + u, dc * gf_v);
w2 = sf(w1, 1472 + u, dc * gg * gi * (1.0 - gi));
w3 = sf(w2, 1488 + u, dc * gf(ws, c_prev + u) * gf_v * (1.0 - gf_v)); // pure read of old `ws`!
```
And in `neural_mamba_ssm_scan.zed:283-285`:
```zed
mn1 = set_f(mn, 34784 + tdn, ab);
mn' = set_f(mn1, 18400 + tdn, hn);
ya' = ya + at_f(mn, 17888 + t * D_STATE + n) * hn; // pure read of old `mn`!
```
In pure functional semantics, `gf(ws, idx)` reads the immutable pre-update `ws` and has no side effects — **hoisting `gf(ws, idx)` above `sf(ws, ...)` is 100% sound even without alias analysis** (even if indices aliased, reading `ws` before mutating it returns the exact same pre-update value!). Because Stage 1 has no read-above-update scheduling before `rc_pass.zed`, `ws` remains live across `sf(ws, ...)`, forcing `rc_pass` to emit `rc++` right before `arr.set`, guaranteeing `rc == 2`.

In `ml_xgboost_hist_split.zed:204-231` (`build_hist(st: GBDT)`), a second RC trigger occurs: `zr` and `ar` mutate `st.hg`, `st.hh`, `st.hc` while `st` remains live to read other fields (`st.row_idx`, `st.grad`, `st.hess`, `st.bins_tr`) before `st with { hg = ar.hg, hh = ar.hh, hc = ar.hc }`. `ir_opt_field_steal_helpers.zed:88-105` (`scan_range_steal`) requires `!rc_is_live_out(f, b, ba, db)` (whole-struct deadness in the same block), so it refuses to steal `st.hg`/`hh`/`hc` even though those 3 fields are dead on `st` and overwritten in `st with { ... }`.

**Stage 2 of the Kill Chain — Sticky Poison Flag in `rt_shim.c` (`s1_arr_set_checked_rc_slow`, `rt_shim.c:4934-4962`; duplicated in `s1_arr_push_rc_slow` at `rt_shim.c:4179-4195` and `s1_arr_pop_checked` at `rt_shim.c:5856-5874`):**
1. On the first shared write (`rc == 2`, `len > 512`), `rt_shim.c:4944` sets `uint32_t extra = (len > 512) ? S1_ARR_AUX_SHARED_COW : 0u;` and **permanently stamps `S1_ARR_AUX_SHARED_COW` onto the brand-new `rc == 1` flat copy `na`**.
2. On the very next iteration (`u = 1`), `na` again sees `rc == 2`, enters `if (len > 512 && (aux & S1_ARR_AUX_SHARED_COW) != 0u)` (`rt_shim.c:4936`), and calls `s1_arr_flat_to_trie(a, elem_rc)` (`rt_shim.c:3682`).
3. Because there is **no `trie_to_flat` promotion** when `rc` drops back to `1`, the entire 1.5K–75K-element `f64` workspace remains a pointer-chasing 8-way trie for the rest of the program! Ghidra decompilation of `rnn_lstm_bptt::bptt_weights` (`ev_2bc315d4c07fa5b0...`) confirms every downstream loop then fails `(param_5[-1] & 0x4008) == 0x4000` and traps out-of-line into `s1_arr_set_checked_rc` / `s1_arr_get_checked_other`.

---

### 4.2 Finding 2: Zero AVX2 Vectorization (`0` vs `45,483` `%ymm`) Due to Whole-Function Call Disqualification & Unwired SLP

C99 (`-O3 -march=native -ffp-contract=off`) vectorizes every dense ML inner loop using **strict IEEE-754 AVX2**:
- **Dot products** (`transformer_attn` `401578..40159a`, `neural_flash_attn_tiled_f64` `401801..401823`, `llama_quant_q4_gemv` `4017d4..401804`): `vmovupd (%rsi), %ymm0; vmulpd (%rax), %ymm0, %ymm0` (4 multiplies + 2 loads in 2 insns) + strict left-to-right horizontal add (`vaddsd`/`vunpckhpd`/`vextractf128`).
- **Row-broadcast AXPY / outer product / LayerNorm** (`microgpt` `401802..40181f`, `llama_quant_q4_gemv` `401840..401856`): `vbroadcastsd %xmm0, %ymm0; vmulpd (%rax), %ymm0, %ymm1; vaddpd (%rdx), %ymm1, %ymm1; vmovapd %ymm1, (%rdx)` — **4 `f64` MACs in 4 instructions (1.0 insn/MAC)**.

**Why Pure-Zed emits `0` `%ymm` instructions despite setting `host_features: TIER_V3_PLUS_MASK` in `ir_build.zed:91`:**
1. `zed/backend/x64_full/pipeline.zed:124-136` (`compile_ir_func_opt`) only calls whole-function `try_avx2_auto_dispatch(fn)`.
2. Inside `zed/backend/x64_full/simd_avx2_lower.zed:78-94, 124-137` (`scan_loop_ops` + `detect_avx2_kernel_in_ir`), `scan_loop_ops` scans **every instruction in the entire function** (`while i < fn.ops.len`) and sets `dq = dq || is_disqual_op(op)`, where `is_disqual_op` rejects **any `ir_is_call(op)`**. Because every Zed function touching `[f64]` contains cold bounds-check fallback calls (`s1_arr_get_checked`, `s1_arr_set_checked_rc`), **`dq` is `true` for 100% of real ML functions**, causing `try_avx2_auto_dispatch` to return `#none` unconditionally!
3. Meanwhile, `zed/selfhost/stage1_driver/ir_opt_slp_f64.zed` (486 lines) **already implements** intra-block 2-wide/4-wide strict-IEEE-754 `SlpBundle`, `SlpDot4Bundle` (`x64_append_dot4_strict_hred`), and `SlpOuter4Bundle` — **but it is never imported or called anywhere outside unit tests** (`ir_opt_slp_f64_tests.zed`, `simd_avx2_multilane_pmu_tests.zed`).

---

### 4.3 Finding 3: Pass-Ordering Bug — IV Strength Reduction Runs *Before* 4× Unrolling (`microgpt::mm_tn`, `nn_train/gemm::gemm_tile_block`)

Ghidra 12.2 decompilation of `microgpt::mm_tn` (`ev_2b6e7ecd624bfe14...`) exposes a glaring compiler bug directly in the hot 4×-unrolled inner loop:

```c
// Ghidra 12.2 decompilation of microgpt_z_x64::mm_tn (ev_2b6e7ecd624bfe14...):
for (lVar15 = 0; lVar15 < (long)(uVar13 & 0xfffffffffffffffc); lVar15 = lVar15 + 4) {
  dVar4 = *pdVar17;
  pdVar2 = pdVar17 + param_8;
  pdVar3 = pdVar2 + param_8;
  pdVar17 = pdVar3 + param_8 + param_8;
  dVar21 = dVar4 * *pdVar18 + dVar21 +
           *pdVar2 * *(double *)(uVar16 + ((lVar15 + 1) * param_9 + lVar12) * 8) +
           *pdVar3 * *(double *)(uVar16 + ((lVar15 + 2) * param_9 + lVar12) * 8) +
           pdVar3[param_8] * *(double *)(uVar16 + ((lVar15 + 3) * param_9 + lVar12) * 8);
  pdVar18 = pdVar18 + param_9 * 4;
}
```
And the exact same bug appears in `nn_train/gemm::gemm_tile_block` (`ev_8279490f364b1fd9...`, `40cbc0..40cc7e`):
- Lane 0 uses the strength-reduced pointer `(%r14)` / `(%r13)` and advances it by `4 * stride` at loop bottom (`lea (%r13,%r11,8), %r13`).
- **Lanes 1, 2, and 3 completely ignore the strength-reduced pointer and recompute `imul %rdi, %rax; add %rsi, %rax; lea (%r9,%rax,8), %rax` from scratch on every iteration**, while spilling `lVar15+1` and `lVar15+2` to `-0x170(%rbp)` and `-0x180(%rbp)` (`54` instructions for 4 scalar MACs = **13.5 insns/MAC**!).
- **Exact Root Cause:** In `zed/selfhost/stage1_driver/ir_opt_pipeline.zed:456`, `optimize_iv_sr_workspace` runs in Phase 2, **before** `optimize_loop_unroll4_workspace` in Phase 3 (`ir_opt_pipeline.zed:465`), and **never runs again after unrolling**. The unroller clones the index arithmetic `(k+1)*stride`, `(k+2)*stride`, `(k+3)*stride` without stepping the strength-reduced pointer!
- **Secondary Unroll Gate:** `ir_opt_pipeline.zed:61` sets `UNROLL_MAX_BODY_OPS = 24`, which excludes loops containing hoisted bounds/flat checks (`flash_bwd_tile`, `conv2d_relu_fwd`, `bptt_weights`).

---

### 4.4 Finding 4: 9-GPR Pool Starvation & Loop-Backedge Spill-Reload STLF Stalls (35%–47% of Hot Kernel Instructions)

Across our 10 disassembled hot Zed functions (`rea inspect-with-objdump`), **25.5%–46.8% of all instructions touch `(%rbp)` spill slots**:
- `nn_train/gemm::gemm_tile_block` (`ev_8279490f...`): **471 / 1,006** insns (**46.8%**)
- `ml_xgboost_hist_split::build_hist` (`ev_a7d469fe...`): **551 / 1,317** insns (**41.8%**)
- `transformer_attn::mm_tn_acc` (`ev_833783b1...`): **319 / 803** insns (**39.7%**)
- `neural_flash_attn_tiled_f64::flash_bwd_tile` (`ev_7bb6efb9...`): **783 / 2,051** insns (**38.2%**)
- `microgpt::mm_tn` (`ev_73e86b49...`): **194 / 518** insns (**37.5%**)

Worse, look at the inner dot-product loop of `neural_flash_attn_tiled::flash_bwd_tile` (`ev_a1e210029e1cf153...`, `411d68..411da1`):
```asm
  411d68: lea    0x1(%rbx),%rax        ; compute rbx + 1 into %rax
  411d6c: mov    %rax,-0xb8(%rbp)      ; SPILL to stack!
  411d73: lea    0x1(%r12),%rax        ; compute r12 + 1 into %rax
  411d78: mov    %rax,-0xd8(%rbp)      ; SPILL to stack!
  411d7f: addsd  %xmm11,%xmm10
  411d84: mov    -0xb8(%rbp),%rbx      ; IMMEDIATELY RELOAD into %rbx 4 insns later (STLF stall)!
  411d8b: lea    0x8(%r13),%rax
  411d8f: mov    -0xd8(%rbp),%r12      ; IMMEDIATELY RELOAD into %r12 4 insns later (STLF stall)!
```
And in `gemm_tile_block` (`40cc58..40cc73`), `mov %rax, -0x180(%rbp)` is a **completely dead stack store** never read back (`mov %rax, %r15` reads `%rax` directly!).

**Exact Root Causes:**
1. **`zed/selfhost/stage1_driver/compiler.zed:39` (`COMP_SPEC`) & `zed/backend/x64_full/regalloc.zed:26` (`GPR_POOL_REG`):** The x86-64 integer pool is hardcoded to **9 GPRs** (`5 callee: rbx, r12..r15` + `4 caller: rdi, rsi, r8, r9`), permanently hard-reserving **5 allocatable GPRs (`rax, rcx, rdx, r10, r11`)** as scratch! Reclaiming even 3 (`rcx, rdx, rax` outside `idiv`/variable-shift) expands the GPR pool by **+33% (9 → 12)**, eliminating the majority of inner-loop spills.
2. **`zed/backend/x64_full/regalloc.zed:335-350` & `liveness.zed:120-136`:** Loop backedge `iv' = iv + 1` interferes with `iv` (which stays live until the backedge `jmp`), so `regalloc` fails to coalesce `iv'` into `iv`'s register and spills `iv'` to a stack slot — only to immediately reload it into `iv`'s register at the `emit_phi_edge` backedge 3 instructions later!

---

### 4.5 Finding 5: Unversioned Per-Access Flat/Bounds Guards, Uninlined Leaf Kernels, Unmerged `lea+movsd`, Double `idiv`, and Residual `g_s1_bigint_active`

- **Unhoisted / Unversioned Per-Access Checks (`cnn_mnist_train` 18.93×, `neural_flash_attn_tiled` 11.39×, `llama_quant_q4_gemv` 6.16×):**
  - In `cnn_mnist_train::conv2d_relu_fwd` (`ev_b492ce77...`, `ev_ee16e6bf...`, `40dc64..40dd40`), the 3-element `kw` loop executes **44 instructions for 3 scalar MACs (14.7 insns/MAC)**: **6 `test %r10/%r12; je` hoisted-flag re-checks + 6 `cmp; jbe` bounds checks + 2 stack reloads of `-0x58(%rbp)` + 6 separate `lea` + 6 `movsd`**.
  - In `neural_flash_attn_tiled::flash_bwd_tile` (`411d20..411d58`), the loop `while` condition checks `rbx < rsi` and `r12 < rsi` at `411d2a`/`411d2f`, and then **4 instructions later** (`411d3d`/`411d55`) re-checks `test %rdi, %rdi; je; cmp %rbx, %rsi; jbe` and `test %rdi, %rdi; je; cmp %r12, %rsi; jbe`!
  - In `llama_quant_q4_gemv::dot8` (`ev_1e214a60...`, `ev_16b4fdca...`, **66.4% of runtime**), `dot8` is **not inlined** into `q4_gemv` (because `ir_opt_pipeline.zed:335-343` runs PGO inlining with an empty `WorkspacePgoProfile` and `hot_max_ops: 240`), paying 18 prologue/epilogue/call/ret instructions per 8 elements — AND even after explicitly checking `off + 7 < len` (`4118a5`), element 1 re-loads `meta` (`-0x8(%rsi)`) and `data` (`0x10(%rsi)`), and all 8 elements re-check `test %rbx; je; cmp %r13; jbe` (282 insns for 8 elements!).
- **Unmerged `lea (%base,%idx,8), %tmp; movsd (%tmp), %xmm`:** `zed/backend/x64_full/lower_ops.zed:96-102, 135-145` only encodes `[base + disp32]` (`inst_mem`), never SIB `[base + idx*8 + disp]`, doubling address+load instruction count and burning a temporary GPR on every indexed array access.
- **Double `idiv` for `(to / do, to mod do)` & Non-Pow2 Divisors:** `zed/backend/x64_full/x64_v3_fastrem_clever_ext2.zed:78-107` (`x64_v3_checked_div_mod_fast`) only strength-reduces powers of 2. Non-pow2 constants and runtime divisors emit **two full guarded `idiv` sequences** (`~34` instructions, `~80` cycles per pair in `vit_patch_transformer::mat_bwd` `40fe4e..40fec8`, `82` `idiv`s in `cnn_backprop_im2col`, `57` in `transformer`, `21` in `cnn_mnist_train`).
- **3,128 Residual `g_s1_bigint_active` Guards & `"ZEDBI"` Tag Masks:** `zed/selfhost/stage1_driver/ir_opt_bigint_elim_rewrite.zed:355-360` (`workspace_is_bigint_free`) is all-or-nothing across the entire workspace: a single unbounded PRNG multiply (`lcg_next`) or CLI `scale` multiply flips `free = false` globally, leaving **3,128** `g_s1_bigint_active` checks (including `319` in `ml_xgboost_hist_split`, `252` in `bpe_tokenizer_gpt4`, `16` inside `gemm_tile_block`) plus inline `0x5a45444249000000` (`"ZEDBI"`) tag masks inside `microgpt::mm_tn` (`ev_2b6e7ecd...`).

---

## 5. ARM64 (`aarch64-linux`) Audit: C99 NEON vs Pure-Zed `arm64_full`

### 5.1 C99 ARM64 NEON Baseline (`30/30` compiled with `clang --target=aarch64-linux-gnu -O3 -ffp-contract=off`)

Clang auto-vectorizes **all 30 benchmarks** with **42,350 NEON vector operands** (`4,369` in `neural_gemma_gqa_rope_swiglu`, `4,214` in `ml_kv_cache_gqa_decode`, `3,997` in `neural_bert_gelu_layernorm`, `2,881` in `neural_flash_attn_tiled_f64`, `2,789` in `microgpt`, `2,773` in `transformer_attn`). Representative C99 inner loops:

```asm
; C99 ARM64 neural_flash_attn_tiled_f64_c_arm64.o (2850..2884):
    ldp  q9, q8, [x16, #0xc0]       ; 4 f64s loaded in 1 insn!
    fmul v0.2d, v1.2d, v0.2d        ; 2 f64 multiplies in 1 insn (strict IEEE-754)
    mov  d1, v0.d[1]
    fadd d0, d0, d3                 ; strict left-to-right horizontal add
    fadd d0, d0, d1

; C99 ARM64 microgpt_c_arm64.o (8a4..8d0, Ghidra procs: ev_9fe3ef1cc2a6ed11...):
    fmul v4.2d, v4.2d, v9.d[0]      ; broadcast scalar lane × 2 f64s in 1 insn!
    fmul v6.2d, v6.2d, v9.d[0]
    fmul v5.2d, v5.2d, v9.d[0]
    fmul v0.2d, v0.2d, v9.d[0]
    stp  q4, q6, [x9]               ; store 4 f64s in 1 insn!
    stp  q5, q0, [x9, #0x20]        ; store 4 f64s in 1 insn!
```

### 5.2 Pure-Zed `arm64_full` Emitted Object & Source Trace (`gemm_z_arm64.o`, Ghidra `ev_b8d59be1...`, `ev_dea3a058...`, `ev_b4c4f9db...`)

First, a **driver wiring gap**: `stage1_driver/main.zed:159` rejects all non-`x86_64-unknown-linux-gnu` targets, and `zedc build --target aarch64-linux --backend pure-zed --emit-obj` currently emits the 10-function `arm64_full/programs.zed` smoke suite (`zed_fn0..9`, 3,248 bytes, `ev_b8d59be1...`) rather than lowering user `stage1_driver` IR.

Disassembling and decompiling `arm64_full`'s actual emitted ELF64 (`zed_fn1` int loop `ev_dea3a058...`, `zed_fn3` FP hypot `ev_b4c4f9db...`) reveals **three severe codegen bottlenecks** that will hit every ML kernel once wired:

```asm
; Pure-Zed arm64_full zed_fn3 (hypot: sqrt(d0*d0 + d1*d1), ev_b4c4f9db...):
; 17 body insns (11 fmovs + 3 FP ops!) -> 5.5x FP move inflation!
    178: fmov  d29, d0        ; bounce arg d0 -> scratch d29 -> d16
    17c: fmov  d16, d29
    180: fmov  d29, d1        ; bounce arg d1 -> scratch d29 -> d17
    184: fmov  d17, d29
    188: fmov  d29, d17       ; bounce d17 -> d29, d30 for fmul!
    18c: fmov  d30, d17
    190: fmul  d29, d29, d30  ; actual op 1
    194: fmov  d18, d29       ; bounce result d29 -> d18
    198: fmov  d29, d16       ; bounce d16, d16, d18 -> d29, d30, d31 for fmadd!
    19c: fmov  d30, d16
    1a0: fmov  d31, d18
    1a4: fmadd d29, d29, d30, d31 ; actual op 2 (good: fmadd emitted!)
    1a8: fmov  d17, d29
    1ac: fmov  d29, d17       ; bounce d17 -> d29 IMMEDIATELY after writing d17!
    1b0: fsqrt d29, d29       ; actual op 3
    1b4: fmov  d16, d29
    1b8: fmov  d0, d16
```

```asm
; Pure-Zed arm64_full zed_fn1 (int factorial loop, ev_dea3a058...):
; 19 instructions per iteration vs 4 ideal (4.75x)!
     84: mov x16, x11         ; scratch bounce on every ALU/cmp operand
     88: mov x17, x10
     8c: cmp x16, x17
     90: cset x16, gt         ; 7 insns & 3 branches for `cmp x11, x10; b.le 0xd0`!
     94: mov x12, x16
     98: mov x16, x12
     9c: cbz x16, 0xa4
     a0: b   0xa8
     a4: b   0xd0
     a8: mov x16, x9          ; 4 insns for 1 `mul`
     ac: mov x17, x11
     b0: mul x16, x16, x17
     b4: mov x13, x16
     b8: mov x16, x11         ; 3 insns for 1 `sub`
     bc: sub x16, x16, #0x1
     c0: mov x14, x16
     c4: mov x11, x14         ; uncoalesced phi moves
     c8: mov x9, x13
     cc: b   0x84
```

**Exact Compiler Source Reverse-Projection (`zed/backend/arm64_full/`):**
1. **Hardwired Scratch-Register Staging (3×–5.5× inflation):** `arm64_full/lower_alu.zed:56-107` (`emit_int_alu_body`, `emit_fp_op_body`) and `arm64_full/lower_ctrl.zed:100-130` (`emit_simple_op`) hardwire every integer op to `x16`/`x17`/`x8` and every FP op to `d29`/`d30`/`d31` (`fp_scratch0..2`) rather than encoding allocated physical registers directly from `ra.vreg_phys`.
2. **7-Instruction, 3-Branch Conditionals:** `arm64_full/lower_alu.zed:63-67` always materializes a `cset` boolean, and `arm64_full/lower_step.zed:240-279` (`step_br_if`) always emits `mov x16; cbz x16, else_tramp; b then; b else` with zero `cmp + b.cond` fusion and zero fallthrough elimination.
3. **Unwired NEON / `ldp`/`stp` / Peephole Modules:** `arm64_full/lower.zed:1-46` **never imports** `neon_fma.zed` (`fadd_2d`/`fmul_2d`/`fmla_2d`/`ld1_2d`/`st1_2d`, `fuse_arm64_fma_pairs`, `plan_neon_vector_loop`), `neon_slp_ldp.zed` (`ldp`/`stp` vector pairing), `peephole_neon.zed`, `ccmp_fuse.zed`, `fast_rem_bounds.zed`, `bitmask_imm.zed`, or `loop_idioms.zed`.

---

## 6. WASI (`wasm32-wasi`) Audit: C99 vs Pure-Zed WASI

### 6.1 Quantitative Comparison (`9/30` Compiled Zed WASI Modules vs C99 WASI)

21/30 ML benchmarks fail `zedc`'s pure-Zed frontend check (`E_UNHANDLED_FAILURE` `#outOfBounds` on unguarded array indexing) before reaching WASI codegen. For the **9** that build, static instruction counts (`wasm-objdump -d`) and `wasmtime` execution reveal a catastrophic gap:

| Benchmark | C99 WASI `local.*` | Zed WASI `local.*` | C99 `mem` | Zed `mem` | Zed `call`s | C99 `-msimd128` `v128` | Zed `v128` | `wasmtime` Result |
|---|---:|---:|---:|---:|---:|---:|---:|---|
| `transformer` | 1,237 | **7,103** (5.7×) | 298 | 269 | **2,859** | 69 | **0** | **9.32 s @ scale 1** (~2,400× slower than native C99) |
| `nn_conv_backprop` | 1,535 | **7,376** (4.8×) | 395 | 306 | **3,141** | — | **0** | **0.97 s @ scale 1** |
| `nn_train/attention` | 1,844 | **6,209** (3.4×) | 611 | 259 | **2,240** | — | **0** | **0.95 s @ scale 2** (bit-exact match with C99!) |
| `nn_train/gemm` | 300 | **2,879** (9.6×) | 28 | 170 | **889** | 0 | **0** | **Trap `unreachable` (OOM in `$alloc` `func[4]`)** |
| `cnn_mnist_train` | 1,465 | **9,174** (6.3×) | 353 | 328 | **3,349** | 502 | **0** | **Trap `unreachable` (OOM)** |
| `ml/mlp_adamw` | 2,048 | **10,356** (5.1×) | 535 | 410 | **3,771** | — | **0** | **Trap `unreachable` (OOM)** |
| `nn_train/mlp_backprop` | 1,827 | **8,748** (4.8×) | 736 | 310 | **3,263** | — | **0** | **Trap `unreachable` (OOM)** |
| `neural_adamw_lora_finetune` | 2,573 | **10,106** (3.9×) | 623 | 369 | **3,860** | — | **0** | **Trap `unreachable` (OOM)** |
| `neural_vit_flash_infer` | 2,798 | **10,513** (3.8×) | 1,129 | 365 | **4,226** | — | **0** | **Trap `unreachable` (OOM)** |

*(Also measured C99 `-msimd128`: `microgpt` emits **2,401** `v128`/`f64x2`/`f32x4` ops; `neural_flash_attn_tiled_f64` emits **273**.)*

### 6.2 Side-by-Side WASI Bytecode Disassembly (`transformer` / `nn_train/gemm`)

```wat
;; C99 WASI (transformer_c_wasi.o, 000244..00025e): ~10 insns/MAC, 0 calls, 0 heap allocs
  f64.load 3 0
  f64.const 0x1.0624dd2f1a9fcp-11
  f64.mul
  f64.store 3 0
  local.get 0; i32.const 8; i32.add; local.tee 0; i32.const 98304; i32.ne; br_if 0

;; Pure-Zed WASI (nn_train_gemm_z_wasi.wasm func[90], 002a8c..002aa7):
;; Literally computing ONE `x * 0.125`:
  i64.const 4593671619917905920   ;; 0.125 raw bits
  i64.const 10                    ;; tag = F64
  call 9                          ;; $scalar -> calls $alloc (func[4]): HEAP-ALLOCATE 8 bytes in bump arena!
  local.set 46
  local.get 45
  call 26                         ;; $as64 -> calls $tag + $ptr + f64.load!
  local.get 46
  call 26                         ;; UNBOX the constant we JUST heap-allocated 2 insns ago!
  f64.mul                         ;; 1 actual FP op!
  call 28                         ;; $f64 -> NaN-canon + calls $scalar -> HEAP-ALLOCATE ANOTHER 8-byte box!
  local.set 47
```

Three additional catastrophic WASI patterns observed in `nn_train_gemm_z_wasi.wasm`:
1. **$O(N)$ Full Array Copy on Every `.set()` (`func[41]` → `func[21]` `$slice`):** Every single `arr.set(i, v)` allocates a fresh copy of the entire array via `$slice` + `memory.copy`, turning $O(N^3)$ GEMM/CNN into $O(N^4)$ and immediately overflowing the 4 GiB bump heap (`func[4]` `000224: i64.const 4294967280; i64.gt_u; if unreachable`).
2. **`i64.div_s` on Every Integer Multiply (`func[34]` `$mul`):** Every `i64.mul` executes `i64.mul; local.tee 2; local.get 1; i64.div_s; local.get 0; i64.ne; if unreachable` — paying a 64-bit signed division on every index calculation!
3. **20 Back-to-Back `local.get`/`local.set` Shuffles per Branch (`func[89]` `0024fd..002523`):** `local.get 12..13 -> local.set 23..19 -> local.get 19..23 -> local.set 18..14` with zero `local.tee` or register/local coalescing.

**Exact Compiler Source Reverse-Projection:**
- `zedc build --target wasm32-wasi` routes to `zed/selfhost/codegen/wasm/prim.zed:240-286` (`emit_float` emits `call $as64` + `call $f64`; `int_prim_wat_op` emits `call $mul call $int`) and `zed/selfhost/codegen/s3_core/wasm_wat_core.zed:20-95` (`$alloc` non-freeing bump arena, `$scalar` heap-boxing, `$slice` copying `$set`).
- Meanwhile, **`zed/backend/wasm_full/`** already implements unboxed `f64`/`i64` lowering (`lower.zed`, `lower_ops.zed`), `superopt_peephole.zed`, `ump_elide.zed`, `simd128_lower.zed` (`f64x2.add`/`f64x2.mul`/`v128.load`/`v128.store`), and `wasm_simd128_opt.zed` (`local.tee` fusion + contiguous `f64x2` vectorization) — **yet `wasm_full` is not wired into `zedc`/`stage1_driver`, and inside `wasm_full/lower.zed:88-100`, `superopt_zir_func` is bypassed when `has_bi_fn == true` and neither `simd128_lower.zed` nor `wasm_simd128_opt.zed` is imported!**

---

## 7. Complete Reverse-Projection Table (Waste -> Exact `file:line` -> Fix -> Est. Savings)

| # | Waste Pattern | Benchmarks Hit | Exact Compiler `file:line` & Function | Concrete Fix Mechanism | Est. Insn Savings |
|---:|---|---|---|---|---|
| 1 | **Pure-read-after-set `rc++` + per-field live struct `rc++` -> Sticky `S1_ARR_AUX_SHARED_COW` -> Irreversible `s1_arr_flat_to_trie`** | `rnn_lstm_bptt` (41.4×), `ml_xgboost_hist_split` (38.0×), `vit_patch_transformer` (34.3×), `neural_mamba_ssm_scan` (24.0×), `bpe_tokenizer_gpt4` (12.3×) | `zed/selfhost/stage1_driver/rt_shim.c:3682,4180-4195,4936-4962,5857-5874` (`s1_arr_flat_to_trie`, `s1_arr_set_checked_rc_slow`, `s1_arr_push_rc_slow`, `s1_arr_pop_checked`); `stage1_driver/rc_pass.zed` (missing read-above-set pass); `stage1_driver/ir_opt_field_steal_helpers.zed:88-105` (`scan_range_steal`) | (a) Hoist pure `arr_get(a, idx)` above `arr_set(a, ...)` before `rc_pass` (always sound in pure Zed!). (b) Extend `scan_range_steal` to steal fields overwritten by dominating `st with { f = ... }` even while other fields of `st` are read. (c) Clear `S1_ARR_AUX_SHARED_COW` on freshly allocated `rc == 1` copies `na` and only promote to trie after `K>=8` consecutive shared CoWs (plus `trie_to_flat` when `rc == 1`). | **−75% to −90% insns** on top 5 worst benchmarks (**−13.5B insns = −27% of entire 27-bench suite!**) |
| 2 | **Zero AVX2 `%ymm` (`0` vs `45,483`) & Zero NEON (`0` vs `42,350`)** | All 30 benchmarks (especially `microgpt`, `transformer_attn`, `neural_flash_attn_tiled*`, `cnn_*`, `nn_train/gemm`, `llama_quant_q4_gemv`) | `zed/backend/x64_full/pipeline.zed:124-137` (`compile_ir_func_opt`); `x64_full/simd_avx2_lower.zed:78-94,124-137` (`scan_loop_ops`); `stage1_driver/ir_opt_slp_f64.zed:258,441` (unwired!); `zed/backend/arm64_full/lower.zed:1-46` (unwired `neon_fma.zed`, `neon_slp_ldp.zed`) | (a) Restrict `scan_loop_ops` to the hot loop body blocks (ignoring cold fallback blocks!). (b) Wire `ir_opt_slp_f64.zed` (`SlpDot4Bundle`, `SlpOuter4Bundle`, `SlpBundle`) directly into `x64_full/lower.zed` for strict-IEEE-754 AVX2 4-wide `vmulpd`/`vaddpd` + `vbroadcastsd` inside any hot basic block. (c) Wire `neon_fma.zed` + `neon_slp_ldp.zed` into `arm64_full/lower.zed`. | **−45% to −65% insns** across all dense FP loops (x64 & ARM64); **−2.5× to −3.5×** on `microgpt`, `transformer_attn`, `gemm`, `flash_attn` |
| 3 | **9-GPR Pool Starvation + Loop-Backedge Spill-Reload STLF Stalls (35%–47% spills)** | `flash_bwd_tile` (783 spills, 38.2%), `gemm_tile_block` (471, 46.8%), `build_hist` (551, 41.8%), `mm_tn_acc` (319, 39.7%), `mm_tn` (194, 37.5%) | `zed/selfhost/stage1_driver/compiler.zed:39` (`COMP_SPEC`); `zed/backend/x64_full/regalloc.zed:26,335-350` (`GPR_POOL_REG`, `run_scan`); `x64_full/liveness.zed:120-136` | (a) Expand `GPR_POOL_REG` / `COMP_SPEC` from 9 to 12 GPRs (add `rcx`, `rdx`, `rax` to caller-saved pool with live-range splitting around `idiv`/variable shift). (b) Coalesce backedge loop-carried `iv' = iv + k` directly into `iv`'s register (eliminate `lea 1(%rbx), %rax; mov %rax, -0xb8(%rbp); mov -0xb8(%rbp), %rbx`). (c) Eliminate dead spill stores when value is consumed directly from scratch reg. | **−25% to −40% insns** & **−30% cycles** (STLF stall removal) in every dense kernel |
| 4 | **IV Strength Reduction Runs Before 4× Loop Unrolling + Low `UNROLL_MAX_BODY_OPS = 24` + Unversioned Per-Access Guards** | `microgpt` (4.14×), `nn_train/gemm` (2.94×), `cnn_mnist_train` (18.93×), `cnn_backprop_im2col` (15.82×), `neural_flash_attn_tiled` (11.39×), `llama_quant_q4_gemv` (6.16×) | `zed/selfhost/stage1_driver/ir_opt_pipeline.zed:61,335-343,456,465` (`UNROLL_MAX_BODY_OPS`, `optimize_pgo_inline_workspace`, `optimize_iv_sr_workspace`, `optimize_loop_unroll4_workspace`); `stage1_driver/ir_opt_arr_uniq.zed:96-145` | (a) Re-run `optimize_iv_sr_workspace` + `optimize_gvn_workspace` **after** `optimize_loop_unroll4_workspace` (or have unroller step SR pointers `p+stride`, `p+2*stride`, `p+3*stride`). (b) Version single-preheader loops on `is_flat && (is_uniq) && max_idx < len` into one check-free fast loop + slow loop (killing 6× per-access `test`/`cmp` in `conv2d_relu_fwd`, `flash_bwd_tile`, `dot8`). (c) Raise `UNROLL_MAX_BODY_OPS` to 48 and raise leaf-inlining budget for hot-loop calls (`dot8`). | **−35% to −70% insns** on `cnn_mnist_train`, `neural_flash_attn_tiled`, `llama_quant_q4_gemv`, `microgpt`, `gemm` |
| 5 | **Unmerged `lea + movsd`, Double `idiv`, & All-or-Nothing `workspace_is_bigint_free`** | `cnn_backprop_im2col` (82 `idiv`), `transformer` (57 `idiv`), `cnn_mnist_train` (21 `idiv`), `vit_patch_transformer` (12 `idiv`), 3,128 `g_s1_bigint_active` across 30/30 | `zed/backend/x64_full/lower_ops.zed:96-102,135-145`; `x64_full/x64_v3_fastrem_clever_ext2.zed:78-107`; `stage1_driver/ir_opt_bigint_elim_rewrite.zed:355-360` | (a) Add SIB `[base + idx*8 + disp]` memory operand support to `inst.zed`/`lower_ops.zed`. (b) Fuse `div`+`mod` of same `(n, d)` into one `idiv` (`%rax`/`%rdx`), wire `fast_rem_bounds.zed` magic-multiply for non-pow2 constants, and strength-reduce `(to / do, to mod do)` IVs. (c) Make `bigint_elim` per-SCC / per-function (with `s1_bigint_active == 0` loop-invariant hoisting) rather than whole-workspace all-or-nothing. | **−10% to −25% insns** across CNN/ViT/Transformer/XGBoost |
| 6 | **ARM64 Scratch-Register Bounce (`x16`/`x17`/`d29..d31`) & 7-Insn Branches** | All ARM64 codegen (`gemm_z_arm64.o`: 5.5× FP, 4.75× int loop) | `zed/backend/arm64_full/lower_alu.zed:56-107`; `arm64_full/lower_ctrl.zed:100-130`; `arm64_full/lower_step.zed:240-279`; `stage1_driver/main.zed:159` | Lower ALU/FP/load/store directly into `ra.vreg_phys` (mirroring `x64_full/x64_fp_lower.zed` & `lower_ops_direct.zed`), fuse `cmp + br_if -> cmp + b.cond` with fallthrough elision, and wire `arm64_full` into `stage1_driver` emit-obj. | **−65% to −80% insns** on ARM64 (4.75×–5.5× reduction before NEON) |
| 7 | **WASI Legacy Boxed Emitter (`$alloc` per `f64`, $O(N)$ `$slice` per `.set()`, `i64.div_s` per `mul`) & Unwired `wasm_full`** | All 9 built WASI ML benchmarks (6/9 OOM trap; `transformer` 9.32s @1) | `zed/selfhost/codegen/wasm/prim.zed:240-286`; `codegen/s3_core/wasm_wat_core.zed:20-95`; `zed/backend/wasm_full/lower.zed:88-100` (unwired `simd128_lower.zed`, `wasm_simd128_opt.zed`) | Route `zedc build --target wasm32-wasi` through `zed/backend/wasm_full/` (unboxed `i64`/`f64` locals, linear-memory Perceus `rc==1` in-place flat arrays, native `i64.mul`, `wasm_simd128_opt.zed` `local.tee` + `f64x2` SIMD128). | **−95% to −99.5% WASI time** (100×–1,000× speedup) + fixes 6/9 OOM `unreachable` traps! |

---

## 8. Bonus Correctness / Differential Parity Findings

While auditing performance across all 30 benchmarks, we observed **3 x64 correctness regressions** in `/tmp/stage2_latest` + `/tmp/rt_shim_v13.o` and **2 WASI blockers**:

1. **`neural_vit_flash_infer` (`x64` SIGSEGV, `rc=139`):** Crashes after 4.59M instructions at scale 1 (C99 exits `0` in 59.1M instructions).
2. **`nn_train/attention` (`x64` Miscompile, Confirmed via WASI):** At scale 16 on x64, Zed prints `loss_e9=413194909 ... dwq_chk_e9=0 dwk_chk_e9=0` vs C99's `loss_e9=167069889 ... dwq_chk_e9=-31817210 dwk_chk_e9=-58824616`. Running the **exact same `.zed` source** compiled to `wasm32-wasi` (`nn_train_attention_z_wasi.wasm`, scale 2) prints C99's exact bit-identical `loss_e9=167069889 ... dwq_chk_e9=-31817210 dwk_chk_e9=-58824616`, proving an x64-specific `stage1_driver`/`x64_full` miscompile.
3. **`neural_gnn_gcn` (`x64` Training Divergence):** Matches C99 at `init_loss_e6=1365189` / `init_acc_bps=5405`, then diverges to `final_loss_e6=996100` / `final_acc_bps=5515` (vs C99 `260822` / `9067`).
4. **WASI Frontend & OOM Blockers:** 21/30 ML benchmarks fail `zedc`'s pure-Zed `#outOfBounds` refinement check for WASI (while `/tmp/stage2_latest` compiles all 30), and 6/9 WASI builds trap on `unreachable` inside `$alloc` (`func[4]`) due to non-freeing per-`f64` boxing and $O(N)$ `.set()` array copies.

---

## 9. Top 5 Highest-Leverage Compiler Fixes (Ranked by Impact)

1. **Kill the Irreversible Flat-to-Trie Kill Chain (`stage1_driver` + `rt_shim.c`):** Hoist pure `arr_get(a, idx)` above `arr_set(a, ...)` before `rc_pass.zed`, enable per-field dead-slot stealing for `st with { f = ... }` in `ir_opt_field_steal_helpers.zed:88-105`, and stop stamping sticky `S1_ARR_AUX_SHARED_COW` onto newly allocated `rc == 1` copies in `rt_shim.c:4936-4962` (`4180`, `5857`). **Impact:** Cuts **~13.5B retired instructions (−27% of the entire 27-benchmark ML suite)** and collapses the 12×–41× catastrophic outliers (`rnn_lstm_bptt`, `ml_xgboost_hist_split`, `vit_patch_transformer`, `neural_mamba_ssm_scan`, `bpe_tokenizer_gpt4`) down to ~3×–5× immediately.
2. **Wire Strict-IEEE-754 AVX2 SLP & NEON Vectorization (`x64_full` + `arm64_full`):** Wire existing `stage1_driver/ir_opt_slp_f64.zed` (`SlpDot4Bundle`, `SlpOuter4Bundle`, `SlpBundle`) into `x64_full/lower.zed`, scope `simd_avx2_lower.zed:78-94` (`scan_loop_ops`) to exclude cold fallback blocks, and wire `arm64_full/{neon_fma,neon_slp_ldp}.zed` into `arm64_full/lower.zed`. **Impact:** Closes the `0` vs `45,483` AVX2 and `0` vs `42,350` NEON vectorization chasm across all 30 benchmarks (**−45% to −65% instructions** on dense ML compute) while preserving 100% bit-exact IEEE-754 parity.
3. **Expand x64 GPR Pool (9 → 12) + Coalesce Loop-Backedge IV Updates (`x64_full/regalloc.zed` + `compiler.zed:39`):** Reclaim `rcx`, `rdx`, `rax` from permanent scratch into `GPR_POOL_REG` (`regalloc.zed:26`) and coalesce `iv' = iv + k` backedge phis into `iv`'s register. **Impact:** Eliminates 35%–47% stack-spill instruction bloat and STLF backedge stalls (`flash_bwd_tile`, `gemm_tile_block`, `mm_tn`, `mm_tn_acc`, `build_hist`) for **−25% to −40% instructions & −30% cycles**.
4. **Loop-Versioning BCE + Post-Unroll IV-SR + Hot-Leaf Inlining (`stage1_driver/ir_opt_pipeline.zed`):** Re-run `optimize_iv_sr_workspace` after `optimize_loop_unroll4_workspace` (`ir_opt_pipeline.zed:456,465`), raise `UNROLL_MAX_BODY_OPS` (`61`) from `24` → `48`, version inner loops on hoisted `(is_flat && is_uniq && max_idx < len)` instead of re-testing flags per access, and allow hot-loop leaf inlining (`dot8`). **Impact:** Eliminates **3×–5× overhead** in `cnn_mnist_train` (18.9×), `cnn_backprop_im2col` (15.8×), `neural_flash_attn_tiled` (11.4×), `llama_quant_q4_gemv` (6.2×), `microgpt` (4.1×), and `nn_train/gemm` (2.9×).
5. **Switch WASI to Unboxed `wasm_full` + Direct-Register ARM64 Lowering (`wasm_full` + `arm64_full`):** Route `zedc --target wasm32-wasi` away from boxed `codegen/wasm/` to unboxed `zed/backend/wasm_full/` with `wasm_simd128_opt.zed` + in-place `rc == 1` arrays (**100×–1,000× WASI speedup**, fixing 6/9 OOM traps), and replace `x16`/`x17`/`d29..d31` scratch-staging + 3-branch `step_br_if` in `arm64_full/{lower_alu,lower_ctrl,lower_step}.zed` with direct physical-register encoding (**−65% to −80% ARM64 instructions**).
