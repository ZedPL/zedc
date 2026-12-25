# Master REA + Ghidra 12.2 Cross-Target Performance & Correctness Synthesis (x64, ARM64, WASI)

**Audit Scope:** All **275** C99-vs-Zed benchmarks across 12 domain batches (`01`–`11` + `12` canonical cross-target deep dive), compiled and reverse-engineered across **`x86_64-linux`**, **`aarch64-linux`**, and **`wasm32-wasi`** using REA CLI (`v7.2.0`) + **Ghidra 12.2** (`250+` cited `ev_...` Evidence IDs), `perf stat`/`perf record`, `llvm-objdump`, `wasm-objdump`, `wasm2wat`, and `wasmtime`.

**Baseline Audited:** Pure-Zed `/tmp/stage2_latest` (`v19`, `4.59×` core-12 geomean) + `/tmp/rt_shim_v13.o` vs GCC `-O3 -march=native -ffp-contract=off` (x64), Clang 23 `--target=aarch64-linux-gnu -O3` (ARM64), and Clang 23 `--target=wasm32-wasip1 -O3 [-msimd128]` (WASI).

---

## 1. Suite-Wide Cross-Target Scorecard

| Batch | Audit Report | Benches | x64 Parity | x64 Geomean (Zed/C) | Worst x64 Outlier | P0 Bugs Caught | WASI OOM Traps |
|---:|---|---:|---:|---:|---|---|---|
| 01 | [01_network_clevernet_http_quic.md](01_network_clevernet_http_quic.md) | 12 | 12/12 | 6.8× | `raft_log_consensus` 22.06× | — | 2/3 built |
| 02 | [02_ml_neural_microgpt_transformers.md](02_ml_neural_microgpt_transformers.md) | 30 | 27/30 | 6.94× | `rnn_lstm_bptt` 41.38× | 3 x64 parity/SIGSEGV | 6/9 built |
| 03 | [03_chess_games_search_sat.md](03_chess_games_search_sat.md) | 21 | 21/21 | 7.57× | `chess_nnue_eval` 34.30× | — | `chess_perft` OOM |
| 04 | [04_render_raytrace_graphics_vulkan.md](04_render_raytrace_graphics_vulkan.md) | 32 | 30/32 | 4.38× | `vulkan_sw_rast` 14.20× | 2 x64 trace parity | 1/8 built |
| 05 | [05_physics_sim_nbody_cfd_fem.md](05_physics_sim_nbody_cfd_fem.md) | 38 | 33/38 | 6.12× | `sim_rigid_body_gjk_epa_3d` 22.59× | **5 hangs (`refine_iv_down`)** | 8/21 built |
| 06 | [06_audio_dsp_fft_video_codecs.md](06_audio_dsp_fft_video_codecs.md) | 20 | 20/20 | 6.13× | `motion_est` 38.95× | — | 6/8 built |
| 07 | [07_crypto_ntt_hash_ecc_pq.md](07_crypto_ntt_hash_ecc_pq.md) | 19 | 16/16 (+3 timeout) | 7.18× | `crypto_ml_dsa_dilithium_ntt` 26.24× | 3 large-fn compile timeouts | 1/3 built |
| 08 | [08_databases_sql_lsm_btree_columnar.md](08_databases_sql_lsm_btree_columnar.md) | 22 | 21/22 | 8.67× | `rtree_gis` 29.00× | **1 hang (`refine_iv_down`)** | 3/8 built |
| 09 | [09_compilers_vm_interpreters_regex.md](09_compilers_vm_interpreters_regex.md) | 16 | 15/16 | 9.53× | `regex_pikevm_dfa` 38.32× | **1 hang (`refine_iv_down`)** | 3/5 built |
| 10 | [10_compression_lz_zstd_bwt_bio.md](10_compression_lz_zstd_bwt_bio.md) | 21 | 17/21 | 7.06× | `bio_hmm_baum_welch` 82.65× | **3 `refine_iv_down` + 1 live `with` UAF** | 3/4 built |
| 11 | [11_graphs_opt_vrp_robotics_finance_linalg.md](11_graphs_opt_vrp_robotics_finance_linalg.md) | 25 | 25/25 | 9.56× | `opt_interior_point_qp` 46.22× | — | 10/12 built |
| 12 | [12_cross_target_arm64_wasi_deep_audit.md](12_cross_target_arm64_wasi_deep_audit.md) | 15 (canon) | 15/15 | 6.16× | `crypto_ml_dsa_dilithium_ntt` 26.24× | **ARM64 `if_convert` silent miscompile** | 2/4 built |

---

## 2. P0 Critical Correctness & Memory-Safety Bugs (FIX IMMEDIATELY)

| ID | Bug & Ghidra 12.2 Proof | Exact File & Line | Affected Benchmarks | Fix |
|---|---|---|---|---|
| **P0-1** | **Countdown-loop exit check deleted (`while k >= 0; k' = k - 1`)** — `ev_86837e41`, `ev_967fd414`, `ev_6009c3a0` | `zed/selfhost/stage1_driver/ir_opt_int_range_loops.zed:400-418` (`refine_iv_down`), `ir_opt_int_range_guards.zed:393-416` | **10 benchmarks:** `bwt_suffix_induced`, `bwt_huffman`, `bio_bwa_fm_align`, `earley_cfg`, `db_lsm_bloom_compaction`, `physics_rigid_body_impulse`, `rigid2d_impulse`, `rigid_body_2d`, `rigidbody_quat`, `delaunay_2d` | Track `CC[#ge]` vs `CC[#g]`: for `>=`, set `lo = min(sc.lc, lv_lo - sc.dm)` (`-1`, never clamped to `0`). |
| **P0-2** | **Live Use-After-Free in multi-field `with`** — `ev_53ec1c0c` (`rc_shift`: in-place mutates `e.lo`, loads `e.meta`, drops & **frees `%rbx`**, then writes `meta+256` to freed `%rsi` and returns it!) | `zed/selfhost/stage1_driver/lower_with.zed:58-93, 452-498` (`emit_box_set_fast_scalar`, `step_with_push`) | `comp_lzma_range_bt4` (and audit vs `neural_vit_flash_infer` SIGSEGV) | Evaluate **all** `with` RHS expressions before mutating the receiver struct, and register `own_p` as an owning transfer in `rc_pass.zed`. |
| **P0-3** | **ARM64 `if_convert` silent `csel` miscompilation** — `ev_e2dbd82c` (`abs_diff(a, b)` decompiles to `return a - b;` because both arms get `x11` before `csel x8, x11, x11, lt`) | `zed/backend/arm64_full/lower.zed:288-291`, `if_convert.zed:460-476`, `regalloc.zed` | Every ARM64 if-converted diamond | Port `extend_if_conv_live` from `x64_full/liveness.zed:207-244` into `arm64_full` liveness/regalloc. |
| **P0-4** | **5 x64 ML/Render parity/crash regressions** (`nn_train/attention` passes bit-for-bit on WASI but diverges on x64!) | `stage1_driver/` + `x64_full/` | `neural_vit_flash_infer` (`SIGSEGV`), `nn_train/attention`, `neural_gnn_gcn`, `render_bvh_path_tracer`, `pbr_path_bvh` | Bisect against P0-1/P0-2 first, then isolate remaining IR/x64 diff with Red-Then-Green unit tests. |
| **P0-5** | **WASI 4 GiB linear-memory OOM crashes (~50% of all built `.wasm` benchmarks)** | `zed/selfhost/codegen/s3_core/wasm_wat_core.zed:26-48, 133-155, 257-269` | `raft_*`, `chess_perft`, `compiler_egraph_eqsat_ac`, `smith_waterman`, `lz4_*`, `vulkan_tile_barycentric_rast`, 6/8 DSP, 10/12 graph/opt | Replace legacy boxed bump-only `wasm_wat_core.zed` with unboxed Perceus `rc==1` `zed/backend/wasm_full/` + slab free-list. |

---

## 3. Ranked Cross-Target Performance Fix Backlog (Path from `4.50×` to `< 1.0×` vs Bare-Metal C)

### Tier 1 — Shared Low-ZIR & Runtime Kill-Shots (Hurts x64, ARM64, AND WASI Equally)

1. **Eliminate Spurious `rc == 2` → Irreversible 8-Way Trie Poisoning (`-50% to -88%` on 40+ worst benchmarks):**
   - **Pure read-before-consume arg & loop-step scheduling:** `lower_call.zed:255`, `lower_steps_loop.zed`, `rc_pass_emit.zed:133` — evaluate pure `arr_get`/`arr_len` reads before consuming `a.set(...)` args (`si(si(a,...),...,gi(a,...))`, `a' = a.set(...)`). Sound without alias analysis under Zed's pure value semantics.
   - **Overwrite-aware & cross-block multi-field struct stealing:** `ir_opt_field_steal_helpers.zed:78-250`, `lower_with.zed:268-396`, `rc_borrow_analyze.zed:143-186` — run pre-steal immutable-field CSE, force struct `IR_PARAM` owned when a loaded child field flows into `arr_set`/`arr_push`, allow `s1_box_set` as a field-stealing sink, and steal fields overwritten by `st with { f = r.f }` even while sibling fields stay live.
   - **Stop sticky `S1_ARR_AUX_SHARED_COW` propagation + add `rc == 1` lazy `trie -> flat` re-flattening:** `rt_shim.c:4067, 4129, 4197-4215, 4653-4665` (preserving the `len > 512` COW trie safety threshold!).

2. **Fix BigInt Elimination Collapse + One-Way Slow-Clone Trap + Checked-Int GVN (`-40% to -90%` on crypto/net/VM/codecs):**
   - `ir_opt_bigint_elim_rewrite.zed:119-123` (`mark_low63_uses`): stop unconditionally clearing `low63` on all `phi_srcs` (currently fails `workspace_is_bigint_free` on 18/20+ benchmarks!).
   - `ir_opt_bigint_elim_rewrite.zed:177-230, 327-375`: replace program-wide all-or-nothing veto with per-SCC elimination + modular-mask (`bitAnd(p * c, M32)`) wrapping + per-allocation `ArrIntSummary` (`ir_opt_v2_helpers_ext.zed:35,143`) + multi-field `eval_box_one` (`ir_opt_bigint_elim_facts.zed:120`).
   - `x64_full/lower_clever.zed:396-423` & `x64_v3_fastrem_clever_ext.zed:25, 204-218`: fix the **one-way BigInt slow-clone trap** (add fast-clone re-entry or per-site cold stubs; fixes Dilithium **26.24× → ~3×** and `wasm_aot_interp` **14.66× → ~2×**).
   - `ir_opt_gvn.zed:82-99`: allow GVN on deterministic `IR_INT_CHECKED` ops and straight-line `IR[#load_i64]` on immutable arrays.

3. **Fix `ir_opt_pipeline.zed` Pass Ordering + Dead Loads + Unboxed 2-Tuples + Static `.rodata` Arrays (`-30% to -55%` suite-wide):**
   - `ir_opt_pipeline.zed:431-465`: run `ir_opt_licm_scalar + gvn` **before** `arr_licm` (enables hoisting struct-field arrays like `ins.p`, `bvh.bb`, `fm.c_tab`), re-run `escape_sroa` & `pgo_inline` **after** `bigint_elim` (discounting cold blocks from `hot_max_ops`), re-run `iv_sr` **after** `loop_unroll4`, and raise `UNROLL_MAX_BODY_OPS: 24 -> 48`.
   - `lower_arr_fast.zed:323` (**delete 5 dead `arr_ptr & 0` insns per load!**), `lower_arr_fast.zed:457-468` (**DCE dead `old_w` load** after `s1_int_drop` stripping!), `lower_arr_fast.zed:143` (**inline `IR[#f64_from_bits]`** instead of 1,640 `call s1_f64_from_bits` sites!).
   - `lower_ret.zed:191-198`: return 2-tuples in `rax:rdx` (`x0:x1` / Wasm multi-value) just like 2-field structs (`lower_ret.zed:137`) + `sret` for 3–4 word structs.
   - `lower_ret.zed:53-74`, `lower_expr.zed:393`: emit static `.rodata` immortal `S1Arr` for constant `[int]`/`[f64]` tables (formally proved in `verify/lean/ConstArrRodataImmortalSound.lean` #294!).
   - Loop-version hoisted `(is_flat && is_uniq && max_idx < len)` for 2D/3D stencils, FFT, DCT, and NNUE (`ir_opt_arr_uniq.zed:75-247`, `ir_opt_arr_uniq_helpers.zed:115-160`: recognize `#outOfBounds` diamonds!).

### Tier 2 — x64 Backend (`zed/backend/x64_full/`) Kill-Shots

4. **Regalloc, Cold-Call Preservation & Backedge Coalescing (`-35% to -50%` insns across all 275 benchmarks):**
   - `regalloc.zed:381`: wire `compute_phi_coalesce_hints` (`copy_coalesce.zed:408-432`) for loop backedges (**eliminates 83.3% of `mandelbrot_avx`'s gap alone!**).
   - `regalloc.zed:26`, `stage1_driver/compiler.zed:36`: expand GPR pool from **9 → 12 GPRs** (add `rcx`, `rdx`, `rax` with live-range splitting around `idiv`/shifts).
   - `liveness.zed:346-393`: fix `depth_w(3) == depth_w(4)` starvation of inner-loop temps.
   - `regalloc.zed:119-136, 408-415`: allow `imm_only` constant folding on `IR_INT_CHECKED` and rematerialize `fits_i32` / `0.0` constants instead of spilling to `(%rbp)`.
   - `ir_opt_cold_calls.zed:39-61, 130-169`: add `s1_rc_drop_tagged`, `s1_arr_empty`, `s1_arr_push_rc`, `s1_arr_push` + propagate coldness across `sl -> oob -> mg` diamonds (stops banning all 14 XMM registers!).

5. **3-Op VEX Scalar + AVX2 SLP + Branchless FP + Crypto/VM Peepholes (`-45% to -75%` on dense FP/crypto/VM):**
   - `x64_fp_lower.zed:458-498`: emit 3-operand VEX `vaddsd`/`vsubsd`/`vmulsd`/`vdivsd` + `.rodata` RIP-relative FP constants (`:346-364`) + single `vcvttsd2si` (`:340-357`) + inline `roundsd` (`lower_builtins_rt.zed:200`).
   - `if_convert.zed:94-119`: support `TY[#f64]` branchless `vminsd`/`vmaxsd`/`vandpd`.
   - `lower_ops.zed:90-249`: add `[base+idx*8]` SIB to `movsd_load`/`movsd_store`, emit 1-insn `mov d32,d32` for `& 0xFFFFFFFF`, emit 1-insn `ror d32, imm8` / `rorx` for 32-bit rotates, fold constant shifts into `shl_ri` (`lower_ops_direct.zed:373`), compile `rt_shim.c` with `-mpopcnt`.
   - `simd_avx2_lower.zed:78-137` + `ir_opt_slp_f64.zed`: scope `scan_loop_ops` to hot loop bodies (ignoring cold fallback blocks!) and wire `ir_opt_slp_f64` + int AVX2 (`vpaddd`/`vpsubd`/`vpabsd`/`vpcmpeqd`).
   - `x64_switch_opt.zed`: emit `.rodata` jump tables via existing `OP[#jmp_reg]` (`encode.zed:258`); feed exact `ir_dom` loop headers to `loop_align.zed:222-265`.

### Tier 3 — ARM64 (`zed/backend/arm64_full/`) & WASI (`zed/backend/wasm_full/`) Overhauls

6. **ARM64 Backend (`3.5×–6×` fewer instructions + zero-SDK cross-compilation):**
   - Wire `stage1_driver -> arm64_full` ELF64 `EM_AARCH64` `.o` emission (`agy16b` in progress).
   - Eliminate mandatory `x16`/`x17`/`d29..d31` scratch-register bouncing (`arm64_full/lower_alu.zed:46-125`, `lower_ops.zed:78-177, 306-349`).
   - Unblock `x0..x7`/`d0..d7` in leaf loops (`arm64_full/regalloc.zed:24-44`) and stop marking checked-int ops as full ABI call barriers (`regalloc.zed:113-124`, move slow paths out-of-line in `lower_bigint.zed:173-265`).
   - Fuse `cmp + b.cond`/`cbz`/`tbz` (`lower_step.zed:222-290`), add `f64` `load_off`/`store_off`/`LSL #3`, 32-bit `ror w`/`ubfx`/`bfi`/`madd`/`umull`/`umulh`, and wire the **9 already-implemented unwired modules** (`neon_slp_ldp`, `neon_fma`, `peephole_neon`, `ccmp_fuse`, `fast_rem_bounds`, `clever_opt`, `loop_idioms`, `bitmask_imm`, `pgo_layout_arm64`) into `arm64_full/lower.zed`!

7. **WASI / WASM32 Backend (`50×–500×` speedup + eliminates 100% of 4 GiB OOM traps):**
   - Wire `stage1_driver -> wasm_full` (`agy16c` in progress), replacing legacy boxed bump-only `s3_core/wasm_wat_core.zed`.
   - Fix `wasm_full/lower.zed:78-88` so checked-int functions no longer skip `superopt_zir_func`!
   - Replace `i64.div_s` in `wasm_full/lower_bigint.zed:171-196` with a `clz`-guarded multiply overflow check; replace `i64.mul(-1)` negation (`lower_ops.zed:239`) with `0 - x`; add 32-bit `i32.rotl`/`rotr` + `f64.min`/`max`/`abs`/`floor`.
   - Wire `wasm_full/simd128_lower.zed` + `simd128_opt.zed` (`f64x2.*`/`i64x2.*`) and `br_table` switch emission, with Perceus `rc == 1` in-place flat `.set()` and a reclaiming slab free-list allocator.
