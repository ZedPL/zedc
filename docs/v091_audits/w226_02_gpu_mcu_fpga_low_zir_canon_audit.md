# Wave 226.02 Audit: GPU, MCU, FPGA/HDL, MLIR & ZABI Low-ZIR Canonicalization

- **Audit ID:** `w226_02_gpu_mcu_fpga_low_zir_canon_audit`
- **Repository:** `ZedPL/zedc`
- **Base Commit:** `a24afd5891e6c06c882574b8bd670762c19ec104`
- **Scope:** Specialized lowering backends (`ptx`/CUDA, `spirv`/Vulkan, `mcu` Cortex-M/RV32/AVR8, `kintex7`/FPGA/HDL, `mlir`, plus shared ZABI v1 / target-capability dispatch) audited against Zed's Low-ZIR representation.

---

## Executive Summary

Zed's specialized hardware and accelerator backends (`gpu_full`: 52 files / 20,498 LOC; `mcu*`: 43 prod files / 16,419 LOC; `fpga_kintex7` + `kintex7` + `hdl*`: 75 prod files / 32,837 LOC; `codegen/mlir`: 9 files / 2,310 LOC; `codegen/gpu`: 11 files / 3,281 LOC; `zabi_v1`: 5 files / 1,419 LOC) currently sit on top of **six incompatible private IR dialects** because canonical Low-ZIR (`zed/backend/x64_full/ir.zed`, 450 LOC) is hard-wired to a flat, untyped-pointer, 64-bit x86-64 host model:

1. `TY = { #i64 <-> 0, #f64 <-> 1, #word_ptr <-> 2 }` (`zed/backend/x64_full/ir.zed:12`) erases integer bit-widths (`u1`..`u32`, `i8`/`i16`/`i32`), fixed-point scaling, address spaces, and Hurwitz/SIMD value aggregates.
2. `IR = { 0..=69 }` (`zed/backend/x64_full/ir.zed:15-86`) flattens structured control flow into unstructured basic blocks while mixing host-only runtime ops (`#rt_syscall6 <-> 60`, `#rt_pause <-> 66`, `#rt_rdtsc <-> 67`, `#rt_tls_base <-> 68`, `#rt_stack_alloca <-> 69` at lines 76-85) into the core instruction enum.
3. Because Low-ZIR drops structured regions, bit-width intervals, address spaces, `@dense` bit-pack layout, and algebraic/math semantics too early, downstream backends either **reverse-engineer** high-level structure from flat IR (dominators/post-dominators, SPIR-V merge blocks, Hurwitz box-alloc pattern matching), **fork their own mini-IR** (`MCU_OP`, `ZirOpKind`, `ZirModule`/`SyncCell`, `ZirFunc`/`ZIR_OP`, `MlirBuilder`), **duplicate massive lowering passes** (13 backend `@dense` word lowerers totaling 5,282 LOC; 6 `magic_divmod64` lowerers totaling 2,958 LOC), or **fail closed** (`emit_hdl_from_zir` and `emit_mcu_from_zir` in `zed/selfhost/zedc_full/target_emit_hw.zed:264-299` both return `TargetBlocker`).

Lifting six orthogonal, target-aware structured primitives into Low-ZIR—paired with six shared, target-capability-driven legalization passes (`legalize_structured_cfg`, `legalize_addrspace_and_sync`, `legalize_bitpack`, `legalize_narrow_int`, `legalize_rc_to_noalloc_or_slab`, and `legalize_hurwitz_and_math`)—eliminates ~12,000+ LOC of duplicated/fragile backend code and unblocks real end-to-end lowering for PTX, SPIR-V, Cortex-M/RV32/AVR8, Kintex-7/HDL, and MLIR.

---

## 1. Specialized Backend Lowering Inventory

### 1.0 Root Cause: Six Forked Backend IR Dialects

| # | Dialect File | LOC | Types / Opcodes | Why It Forked from `x64_full/ir.zed` |
|---|---|---|---|---|
| 1 | `zed/backend/x64_full/ir.zed` | 450 | `TY` (`#i64`, `#f64`, `#word_ptr`, L12); `IR` `0..=69` (L15-86) | Canonical Low-ZIR, but mixes host `#rt_syscall6`..`#rt_stack_alloca` (L76-85) and lacks bit-width, addrspace, and structured CFG. |
| 2 | `zed/backend/lowzir_common.zed` | 220 | `LZ_OP_K` `0..=15` (`lz_op_is_valid`, L33) | Straight-line arithmetic subset used only for shared linear-scan allocation (`lz_linear_scan`, L79) and validation (`lz_validate_ir`, L147). |
| 3 | `zed/backend/mcu_full/zir_to_mcu_validate.zed` | 478 | `MCU_OP` `0..=20` (L24-46), `MCU_TY` (`#i32`, `#f64`, `#ptr`, `#void`, L49), `MCU_CMP` `0..=7` (L52) | `x64_full/ir.zed` has no `#i32` or `#void`, so MCU forked a 32-bit IR plus its own dominator tree (`mcu_build_idom` L191, `mcu_build_dom_euler` L223). |
| 4 | `zed/backend/fpga_kintex7/zir_bitwidth_infer.zed` | 420 | `ZirOpKind`, `ZirNode`, `ZirInterval`, `WireSpec` (`infer_zir_graph_bitwidths`, L392) | `x64_full/ir.zed` erases refinement intervals and exact bit-widths needed for LUT6/CARRY4/DSP48E1 sizing. |
| 5 | `zed/backend/fpga_kintex7/zir_sync_netlist.zed` + `zir_sync_netlist_helpers.zed` | 499 + 493 | Private `ZirModule`, `SyncNetlist`, `lower_zir_to_sync_netlist` (L432) | Low-ZIR has no clock/reset domains, pipeline stages, or synchronous state registers. |
| 6 | `zed/backend/wasm_full/lower_ir.zed` + `zed/selfhost/codegen/mlir/primitive.zed` | 361 + 261 | `TY_GC` (L176), `ZIR_OP` (L179), `ZIR_INT_MODE` (L339); `MlirBuilder` (`mlir_lower_primitive`, L221) | Wasm needs structured control + checked/unchecked integer modes + GC/linear-memory tags; MLIR lowers directly from high-level `PrimOp` via `mlir_scalar_name` (L193) because Low-ZIR already destroyed structured `scf`/value semantics. |

Meanwhile, `zed/selfhost/zedc_full/verified_zir_to_lowzir.zed` (167 LOC), `verified_zir_to_lowzir_ctrl.zed` (481 LOC), and `verified_zir_to_lowzir_ops.zed` (493 LOC) emit only the x64-centric flat `IrFunc`, and `zed/selfhost/zedc_full/target_emit_hw.zed` (304 LOC) explicitly fails closed for both HDL (`emit_hdl_from_zir`, L264-281 -> `TargetBlocker`) and MCU (`emit_mcu_from_zir`, L285-299 -> `TargetBlocker`), while `lower_zir_func_to_k7_spec` (L169-226) accepts only a tiny combinational subset with `is_sequential: false` (L218), `exdc_spec: #none` (L220), and `mem_spec: #none` (L222).

---

### 1.1 Pattern A: Structured Control Flow (Reconvergent `if`/`loop`, Merge Metadata)

Because `verified_zir_to_lowzir_ctrl.zed` flattens `if`/`match`/`loop` into raw CFG branches before backends see the IR, every target requiring structured control flow must reconstruct it from scratch:

- **SPIR-V / Vulkan (`zed/backend/gpu_full/`):**
  - `zir_spv_cfg_check.zed` (494 LOC): rebuilds forward reachability (`spv_build_fwd_reach`, L33), selection merge targets (`spv_select_merge`, L177), and loop merge/continue targets (`spv_select_loop_merge`, L418) from flat `IrFunc` + `DomTree`.
  - `zir_spv_cfg_verify.zed` (212 LOC): re-validates that reconstructed SPIR-V merge blocks satisfy `spv_cfg_ok` (L168) without intersecting selection/loop regions.
  - `kernel_verify_pdom.zed` (468 LOC): computes immediate post-dominators (`cfg_compute_ipdom_with_preds` L289, `cfg_compute_ipdom` L335) and runs divergence BFS taint (`spv_bfs_taint` L185) purely to re-derive uniform vs. divergent branches for `OpControlBarrier` / `OpSelectionMerge`.
  - `zir_to_gpu_helpers.zed` (435 LOC): orchestrates `zir_gpu_analyze` (L205) and `zir_build_spv_cfg` (L382) on flat `IrFunc`, rejecting irreducible or non-structured graphs that were originally structured in Zed source.
  - `zir_to_spirv_lower.zed` (476 LOC), `spirv_emit.zed` (499 LOC), and `wgsl_emit.zed` (500 LOC) each carry ad-hoc structured-region recovery logic.
- **PTX / CUDA (`zed/backend/gpu_full/`):**
  - `ptx_cuda_verify_cfg.zed` (371 LOC), `cuda_verify_uniform.zed` (302 LOC), `cuda_verify_uniform_helpers.zed` (375 LOC), and `cuda_verify_uniform_scan.zed` (374 LOC) re-scan emitted PTX/CUDA text/CFG to verify barrier uniformity and warp reconvergence.
  - `zir_to_ptx_lower.zed` (343 LOC) and `cuda_emit.zed` (485 LOC) emit flat branch labels without explicit reconvergence metadata.
- **Wasm (`zed/selfhost/stage1_driver/wasm_bridge.zed`, 499 LOC; `zed/backend/wasm_full/lower_ir.zed`, 361 LOC):**
  - Re-structures flat branches into `block`/`loop`/`br_if` regions (relooper-style) because Low-ZIR discarded loop headers and merge points.
- **FPGA / HDL (`zed/backend/fpga_kintex7/zir_sync_netlist.zed`, 499 LOC; `zed/backend/hdl_full/hdl_pipeline_verify.zed`, 499 LOC):**
  - Cannot synthesize general Low-ZIR CFGs into clocked FSMs or pipelined datapaths because loop trip bounds, mux-convertible `if` diamonds, and pipeline stage boundaries are lost during flattening.
- **MLIR (`zed/selfhost/codegen/mlir/control.zed`, 464 LOC):**
  - Bypasses Low-ZIR completely to emit structured `scf.if`/`scf.while`/`cf.cond_br` directly from higher-level IR, duplicating control lowering logic that already exists in `verified_zir_to_lowzir_ctrl.zed`.

---

### 1.2 Pattern B: Address Spaces, Memory Domains, Barriers & Pipeline Stages

`x64_full/ir.zed` models all pointers as a single `#word_ptr` (L12) with flat byte loads/stores and zero synchronization or pipeline-stage opcodes:

- **GPU (`zed/backend/gpu_full/` & `zed/selfhost/codegen/gpu/`):**
  - `zir_to_ptx_lower.zed` (343 LOC) and `zir_to_spirv_lower.zed` (476 LOC) must infer whether a pointer lives in Global, Shared/Workgroup, Local/Private, or Uniform/Constant storage class from side-channel tables in `zir_to_gpu_helpers.zed` (L205) and `zir_to_gpu_align.zed` (191 LOC).
  - `gpu_tiled_gemm_warp_reduce.zed` (499 LOC), `tensor_tile_emit.zed` (373 LOC), `tensor_tile_swizzle.zed` (458 LOC), and `zed/selfhost/codegen/gpu/{schedule,tiled_cuda,tiled_spirv}.zed` (310 + 403 + 295 LOC) hard-code shared-memory bank swizzling, `bar.sync`/`OpControlBarrier`, and warp-shuffle (`shfl.sync` / `OpGroupNonUniformShuffle`) emitters outside Low-ZIR.
  - `kernel_verify_pdom.zed` (L400 `kv_is_atomic_rmw`) and `kernel_verify_cfg.zed` (494 LOC) have to inspect raw SPIR-V instruction words to verify barrier/atomic legality.
- **MCU (`zed/backend/mcu*/`):**
  - `zed/backend/mcu_full/mcu_board_maps.zed` (346 LOC) and `zed/backend/mcu/layout.zed` (263 LOC) define Flash/RODATA, SRAM, and MMIO peripheral regions, but Low-ZIR has no `addrspace` or `volatile` qualifier—forcing board/peripheral accesses to be special-cased in `mcu_cortex_m/{encode,linker}.zed` (500 + 500 LOC), `mcu_rv32/{encode,linker}.zed` (384 + 499 LOC), and `mcu_avr8/{encode,linker}.zed` (446 + 495 LOC), where AVR8 Harvard architecture (Flash `LPM` vs. SRAM `LD` vs. I/O `IN`/`OUT`) cannot be expressed in `#word_ptr`.
- **FPGA / HDL (`zed/backend/fpga_kintex7/` & `zed/backend/hdl_full/`):**
  - `k7_bram36_ecc.zed` (495 LOC), `k7_dsp48_cascade.zed` (500 LOC), `k7_cdc_reset_verify.zed` (500 LOC), `k7_iob_clocking.zed` (499 LOC), and `openxc7_fasm_cdc.zed` (402 LOC) require explicit distinction between BRAM36E1, Distributed LUTRAM, Register File, AXI-Stream/IOB ports, and clock-domain crossings (CDC) with explicit pipeline stage registers—none of which exist in Low-ZIR.
- **MLIR (`zed/selfhost/codegen/mlir/{primitive,runtime,runtime_rc}.zed`, 261 + 202 + 183 LOC):**
  - Emits `memref.alloca` and host RC runtime calls directly without target address-space attributes.

---

### 1.3 Pattern C: Bit-Accurate, Narrow-Width, Fixed-Point & `@dense` Bit-Pack Operations

Because `TY` has only `#i64` and `#f64`, every narrow-width, fixed-point, bit-slice, and `@dense` operation is either prematurely widened to 64-bit or re-implemented per backend:

- **13 Backend `@dense` Word Lowerers (5,282 LOC across backends alone, plus 14,888 LOC across all 43 `dense` prod files):**
  - `zed/backend/abi/dense_word_lower.zed` (495 LOC)
  - `zed/backend/x64_full/x64_dense_word_lower.zed` (498 LOC)
  - `zed/backend/arm64_full/arm64_dense_word_lower.zed` (410 LOC)
  - `zed/backend/riscv64_full/rv64_dense_word_lower.zed` (487 LOC)
  - `zed/backend/wasm_full/dense_word_lower.zed` (496 LOC)
  - `zed/backend/gpu_full/dense_word_ptx_spv_lower.zed` (493 LOC) + `dense_word_ptx_spv_helpers.zed` (126 LOC)
  - `zed/backend/kintex7/dense_word_lut_bram_lower.zed` (497 LOC) + `dense_word_lut_bram_emit.zed` (147 LOC)
  - `zed/backend/mcu/dense_word_lower.zed` (500 LOC)
  - `zed/backend/mcu_full/rv64_dense_word_lower.zed` (477 LOC)
  - `zed/backend/mcu_rv32/dense_word_lower.zed` (449 LOC)
  - `zed/backend/mcu_avr8/dense_word_lower.zed` (405 LOC)
  - Plus `zed/selfhost/stage1_driver/zero_shim/s1_dense_word_lower.zed` (500 LOC).
  Every single one re-implements word-index/bit-offset arithmetic, cross-word boundary extraction/insertion, non-power-of-two width (`w3`, `w5`, `w7`) guard-word handling, and mask generation.
- **6 `magic_divmod64` Lowerers (2,958 LOC prod + 2,446 LOC tests):**
  - `zed/backend/x64_full/x64_magic_divmod64.zed` (494 LOC)
  - `zed/backend/arm64_full/arm64_magic_divmod64.zed` (491 LOC)
  - `zed/backend/riscv64_full/rv64_magic_divmod64.zed` (496 LOC)
  - `zed/backend/gpu_full/gpu_magic_divmod64.zed` (497 LOC)
  - `zed/backend/wasm_full/wasm_magic_divmod64.zed` (487 LOC)
  - `zed/backend/wasm_full/wasm_karatsuba_magic_divmod64.zed` (493 LOC)
  Each backend duplicates Granlund-Montgomery multiplier synthesis (`umulh` / Karatsuba 32x32->64 fallback) instead of running one shared Low-ZIR legalization pass parameterized by `has_umulh64` and `native_int_bits`.
- **FPGA Bit-Width Inference & Arbitrary-Width Arithmetic:**
  - `zed/backend/fpga_kintex7/zir_bitwidth_infer.zed` (420 LOC: `prop_add` L79, `prop_sub` L88, `prop_mul` L97, `prop_shl` L114, `prop_shr` L129, `prop_lshr` L142, `prop_mux` L156, `prop_cmp` L215, `infer_zir_graph_bitwidths` L392) and `k7_arbwidth_arith.zed` (485 LOC) reconstruct exact bit-widths (`1..64+`) and muxes that Zed's type checker already knew from refinement intervals (`int[lo..=hi]`) before Low-ZIR erased them to `#i64`.
- **MCU Narrow-Width & Fixed-Point Arithmetic:**
  - `zed/backend/mcu/fixed.zed` (323 LOC), `zed/backend/mcu_full/fixed_core.zed` (402 LOC), `zed/backend/mcu/cordic.zed` (433 LOC), and `zed/backend/mcu_full/cordic_fixed.zed` (477 LOC) implement Q-format fixed-point and CORDIC lowering for FPU-less Cortex-M0+/M3, RV32IMC, and AVR8—yet `cordic_fixed.zed:3-4` explicitly documents that `fixed_auto_lower_op` is a standalone pure pass **not wired into the compiler driver pipeline**.

---

### 1.4 Pattern D: Zero-Alloc / `@noalloc` / Static-Arena / ISR / Volatile MMIO Contracts

`x64_full/ir.zed` embeds host-OS and Perceus heap assumptions directly into the IR (`#rt_syscall6`, `#rt_tls_base`, `#rt_stack_alloca`, plus `s1_box_alloc` / `s1_rc_inc` / `s1_rc_dec` external calls):

- **MCU Syscall & Heap Rejection Gates:**
  - Three separate per-arch syscall gates (`zed/backend/mcu_cortex_m/syscall_gate.zed` 210 LOC, `zed/backend/mcu_rv32/syscall_gate.zed` 273 LOC, `zed/backend/mcu_avr8/syscall_gate.zed` 70 LOC) and `zed/backend/mcu_full/zir_to_mcu_validate.zed` (478 LOC) independently reject heap allocations, OS syscalls, and unsupported host runtime calls late in codegen.
  - Interrupt vector tables and bare-metal startup (`cm_crt0.zed` 255 LOC, `elf_vector_link.zed` 497 LOC, `rv32_crt0.zed` 191 LOC, `avr8_crt0.zed` 164 LOC) have no Low-ZIR calling-convention / ISR attribute (`#isr_naked`, `#isr_save_all`) or static-arena region marker to guarantee zero dynamic allocation inside interrupt handlers.
- **GPU & FPGA Zero-Alloc Enforcement:**
  - `zed/backend/gpu_full/kernel_verify.zed` (292 LOC) and `zed/backend/gpu_full/ptx_cuda_verify.zed` (355 LOC) reject host runtime calls and dynamic allocations after lowering; `target_emit_hw.zed` (L169-226) rejects any non-scalar allocation for Kintex-7.
  - Because Perceus RC insertion runs before target legalization without a `@noalloc` / static-slab contract in Low-ZIR, GPU kernels, MCU ISRs, and FPGA datapaths cannot share a single static verification/lowering pass that proves zero heap escapes or lowers bounded allocations to static SRAM/BRAM/Shared arenas.
- **ZABI v1 & Target Capability Dispatch (`zed/backend/zabi_v1/`):**
  - `plugin_descriptors.zed` (487 LOC), `zabi_v1_manifest_table.zed` (334 LOC), `zabi_v1_plugin_abi.zed` (295 LOC), and `zabi_v1_elf64_emit.zed` (281 LOC) expose plugin metadata for host/cross backends, but `target_emit_hw.zed` (304 LOC) and `gpu_emit_dispatch.zed` (132 LOC) do not drive lowering from a shared `TargetCaps` capability record.

---

### 1.5 Pattern E: Math Intrinsics & Hurwitz Algebraic Operations

Pushing math and Hurwitz operations down to scalarized runtime calls before backend selection causes severe bloat and blocks native hardware instructions:

- **SPIR-V `GLSL.std.450` Coverage Gap:**
  - `zed/backend/gpu_full/zir_spv_emit_meta.zed:15` defines `SPV_GLSL = { ..., #sqrt -> 31, #fma -> 50, #id -> 1 }`—exposing only `sqrt` and `fma` (plus `fmin`/`fmax` constants at L61/L227). Standard GPU SFU / `GLSL.std.450` intrinsics (`rsqrt`/`InverseSqrt` 32, `sin` 13, `cos` 14, `exp2` 29, `log2` 30, `fclamp` 43, `fabs` 4, `floor` 8, `ceil` 9, `roundEven` 2) are absent from Low-ZIR and therefore never reach `OpExtInst` or PTX `sin.approx.f32`/`rsqrt.approx.f32`/`fma.rn.f32`.
- **x86-Only Scalar Intrinsic Dispatch:**
  - `zed/selfhost/codegen/intrinsics_emit.zed` (344 LOC) maps `IntrinsicId` -> `ScalarIntrinsicOp` -> `X86IsaFlags` (`isa_supports_req_mask` L192) and Cranelift strings (`scalar_op_clif_opcode` L164, `plan_target_has_intrinsic_clif` L310), coupling math intrinsic legality to x86 flags instead of a target-neutral `MathCaps` bitset.
- **Fragile Post-Lowering Hurwitz Pattern-Matching:**
  - `zed/selfhost/stage1_driver/ir_opt_hurwitz_scalarize.zed` (489 LOC, L48-56) pattern-matches external runtime call IDs (`s1_box_alloc`, `s1_box_alloc_rc`, `s1_alg_unary`, `s1_alg_binary`, `s1_alg_re_f64`, `s1_alg_im_cf`, `s1_alg_eq`) on flat x64 Low-ZIR to recover unboxed `Complex` (`f64x2`) / `Quaternion` (`f64x4`) / `Octonion` (`f64x8`) math.
  - This runs only in the host stage1 x64 pipeline, misses `s1_alg_im_vec`, and leaves GPU (PTX/SPIR-V), MCU (Thumb-2 DSP / RV32), FPGA (DSP48E1 complex MAC chains in `k7_dsp48_cascade.zed`), and MLIR (`vector<2xf64>` / `vector<4xf64>`) seeing opaque boxed heap calls instead of structured algebraic ops.
- **GPU Quantization & Ozaki Emulation:**
  - `zed/backend/gpu_full/cuda_ozaki_emit.zed` (482 LOC), `ozaki_emulate.zed` (260 LOC), `quant_formats.zed` (472 LOC), `quant_microscale.zed` (466 LOC), and `zed/selfhost/codegen/mlir/low_float.zed` (288 LOC) each implement FP16/BF16/FP8/MXFP/Ozaki-f64 emulation separately because Low-ZIR has only `#f64` and no `f16`/`bf16`/`f32` or `fma`/`clamp` primitives.

---

## 2. Unified Target-Aware Low-ZIR Primitives Design

Instead of six forked IRs, extend canonical Low-ZIR (`zed/backend/lowzir/ir.zed`, superseding the x64-only `IR` in `zed/backend/x64_full/ir.zed`) with **six compact, target-neutral structured primitive families** plus a single **`TargetCaps`** descriptor, followed by **six shared legalization passes** that lower unsupported primitives before thin per-arch emission.

### 2.1 Shared `TargetCaps` & Unified Low-ZIR Type / Op Primitives

```zed
TargetCaps := {
  native_int_bits: int,     // 8 (AVR8), 32 (CM/RV32/Wasm), 64 (x64/ARM64/RV64/PTX)
  has_umulh64: bool,        // false on Wasm/MCU/AVR8 -> triggers Karatsuba/shift legalizer
  has_fpu_f32: bool,        // false on CM0+/RV32IMC/AVR8 -> triggers Q-fixed/CORDIC
  has_fpu_f64: bool,        // false on consumer SPIR-V / MCU -> Ozaki or soft-f64
  needs_structured_cfg: bool, // true on SPIR-V, Wasm, HDL, MLIR; false on x64/ARM64/MCU
  supports_heap_rc: bool,   // false on GPU kernels, MCU @noalloc, FPGA/HDL
  has_addrspaces: bool,     // true on PTX/SPIR-V/AVR8/FPGA; false on flat CPU
  has_simd_width: int,      // 0, 128, 256, 512, or -1 (RVV scalable)
  math_caps: int,           // bitmask: fma|sqrt|rsqrt|sin_cos|clamp|dsp48_mac|thumb2_dsp
};

LzTy :=
  | #int(bits: int, signed: bool)       // u1..u64, i8/i16/i32/i64, arbitrary FPGA widths
  | #fixed(int_bits: int, frac_bits: int, signed: bool) // Qm.n for FPU-less MCU/FPGA
  | #float(bits: int)                   // 16 (f16/bf16), 32 (f32), 64 (f64)
  | #ptr(space: AddrSpace, align: int)  // global|shared|local|const|mmio|bram
  | #vec(elem: LzTy, lanes: int)        // SIMD + Hurwitz (Complex=2, Quat=4, Oct=8)
  | #bits(width: int)                   // bit-accurate wire / @dense packed element
  | #void;
```

### 2.2 The Six Shared Structured Primitive Families in Low-ZIR

```zed
// 1. Structured CFG (optional region tree attached to basic blocks)
LzRegion :=
  | #seq(items: [RegionId])
  | #if_merge(cond: ValId, then_r: RegionId, else_r: RegionId, merge_bb: int)
  | #loop_merge(hdr_bb: int, body_r: RegionId, cont_bb: int, merge_bb: int, trip_max: int)
  | #switch_merge(scrut: ValId, cases: [(int, RegionId)], def_r: RegionId, merge_bb: int);

// 2. Address spaces, volatile MMIO, barriers, warp ops & FPGA pipeline stages
LzMemSyncOp :=
  | #load(space: AddrSpace, volatile: bool, order: MemOrder)
  | #store(space: AddrSpace, volatile: bool, order: MemOrder)
  | #atomic_rmw(space: AddrSpace, kind: RmwKind, order: MemOrder)
  | #barrier(scope: SyncScope)          // #warp | #workgroup | #device | #clock_edge
  | #warp_shuffle(mode: ShflMode)       // xor / down / idx -> PTX shfl.sync / SPV Subgroup
  | #pipe_stage(stage: int, ce: ValId, rst: ValId); // FPGA synchronous register boundary

// 3. Bit-accurate, narrow-width & @dense bit-pack primitives
LzBitOp :=
  | #bit_slice(lo: int, width: int)     // LUT6 wire slice FPGA; UBFX/BEXTR/shift CPU
  | #bit_concat(hi_w: int, lo_w: int)   // zero-cost wire concat on FPGA; shl+or on CPU/GPU
  | #select_mux(cond: ValId, t: ValId, f: ValId) // CMOV / selp / OpSelect / LUT6 mux
  | #dense_get(elem_bits: int, stride_bits: int) // unified @dense read across all targets
  | #dense_set(elem_bits: int, stride_bits: int) // unified @dense write across all targets
  | #divmod_const(divisor: int, signed: bool);   // lowered once via magic_divmod pass

// 4. Zero-alloc / @noalloc / static-arena / ISR contracts
LzAllocContract :=
  | #arena_alloc(space: AddrSpace, bytes: int, align: int) // static SRAM/BRAM/Shared slab
  | #noalloc_check                      // hard compile-time gate: 0 heap/RC calls survive
  | #fn_abi(kind: AbiKind);             // #sysv|#win64|#gpu_kernel|#isr_save|#hdl_top

// 5. Math & Hurwitz algebraic primitives
LzMathAlgOp :=
  | #fma | #sqrt | #rsqrt | #sin | #cos | #exp2 | #log2 | #fmin | #fmax | #fclamp | #fabs
  | #hurwitz_add(dim: int) | #hurwitz_mul(dim: int) | #hurwitz_conj(dim: int)
  | #hurwitz_norm2(dim: int) | #hurwitz_inv(dim: int); // dim in {2, 4, 8}
```

### 2.3 Canonical Shared Legalization Pipeline (Runs Before Per-Arch Emission)

Every backend consumes the **same** `LowZirModule` after running only the legalization passes required by its `TargetCaps`:

| Pass Order | Shared Legalization Pass | Input Primitives | Target-Driven Transformation | Backends Served |
|---|---|---|---|---|
| 1 | `legalize_hurwitz_and_math` | `#hurwitz_*`, `#fma`, `#rsqrt`, `#sin`/`#cos`, `#fclamp`, `#float(16/32/64)` | Expands Hurwitz `dim={2,4,8}` to `#vec`/`#fma` (or DSP48E1 complex MAC chains on FPGA); lowers unsupported math to `GLSL.std.450` / PTX SFU / Thumb-2 DSP / CORDIC Q-fixed (when `!has_fpu_f32`) / Ozaki (when `!has_fpu_f64`) / pure-Zed libm. | All (PTX, SPIR-V, MCU, FPGA, MLIR, x64, ARM64, RV64, Wasm) |
| 2 | `legalize_bitpack` | `#dense_get`, `#dense_set`, `#bit_slice`, `#bit_concat` | Lowers `@dense` accesses using target word size (`8`/`32`/`64` bits) and guard-word rules once for CPU/GPU/MCU/Wasm; preserves native `#bit_slice`/`#bit_concat`/BRAM word layout for Kintex-7/HDL. | All 13 `@dense` targets |
| 3 | `legalize_narrow_int` | `#int(bits)`, `#fixed(m,n)`, `#divmod_const`, `#select_mux` | Preserves arbitrary `bits` + refinement intervals for FPGA (`LUT6`/`CARRY4`/`DSP48E1`); promotes/truncates narrow ints cleanly to `native_int_bits` (`8`/`32`/`64`) with explicit sign/zero masks; lowers `#divmod_const` via one Granlund-Montgomery pass (`has_umulh64` vs. Karatsuba 32x32). | MCU (CM/RV32/AVR8), FPGA/HDL, GPU, Wasm, x64/ARM64/RV64 |
| 4 | `legalize_rc_to_noalloc_or_slab` | Perceus RC ops, `#arena_alloc`, `#noalloc_check`, host `#rt_*` | Enforces zero-alloc on `!supports_heap_rc` targets; converts bounded local allocations into `#arena_alloc(#shared | #local | #bram | #sram)`; rejects surviving host `#rt_syscall6`/`s1_box_alloc` in **one** shared diagnostic gate before backend emission. | GPU (PTX/SPIR-V), MCU (CM/RV32/AVR8), FPGA/HDL |
| 5 | `legalize_addrspace_and_sync` | `#load`/`#store`/`#atomic_rmw(space, volatile)`, `#barrier`, `#warp_shuffle`, `#pipe_stage` | Validates address-space compatibility and uniform barrier placement using the structured `LzRegion` tree (zero post-dominator reconstruction); maps `#mmio` volatile ops to target memory fences/AVR I/O; erases flat `#generic` spaces on host CPUs. | PTX, SPIR-V, MCU (incl. AVR8 Harvard), FPGA/HDL, MLIR |
| 6 | `legalize_structured_cfg` | `LzRegion` (`#if_merge`, `#loop_merge`, `#switch_merge`) | Emits `OpSelectionMerge`/`OpLoopMerge` directly (SPIR-V), `block`/`loop` directly (Wasm), `scf.if`/`scf.while` directly (MLIR), or mux/FSM schedules (FPGA); flattens `LzRegion` to plain CFG edges only when `!needs_structured_cfg` (x64, ARM64, RV64, MCU, PTX). | SPIR-V, PTX, Wasm, FPGA/HDL, MLIR, CPUs |

### 2.4 Target Capability Matrix

| Target | `native_int_bits` | `needs_structured_cfg` | `supports_heap_rc` | `has_addrspaces` | Key Legalizers Triggered |
|---|---|---|---|---|---|
| PTX / CUDA | `64` | `false` (keeps uniformity tags) | `false` | `true` (Global/Shared/Local/Const) | `rc_to_noalloc`, `addrspace_and_sync`, `bitpack(64)`, `hurwitz_and_math(SFU/Ozaki)` |
| SPIR-V / Vulkan | `32`/`64` | `true` (`OpSelectionMerge`/`OpLoopMerge`) | `false` | `true` (StorageBuffer/Workgroup/Uniform) | `structured_cfg`, `rc_to_noalloc`, `addrspace_and_sync`, `bitpack(32)`, `hurwitz_and_math(GLSL.450)` |
| MCU Cortex-M / RV32 | `32` | `false` | `false` (`@noalloc`/SRAM slab) | `true` (Flash/SRAM/MMIO) | `narrow_int(32)`, `bitpack(32)`, `rc_to_noalloc`, `hurwitz_and_math(CORDIC/Thumb2-DSP)` |
| MCU AVR8 | `8` | `false` | `false` (`@noalloc`/SRAM) | `true` (Harvard Flash/SRAM/IO) | `narrow_int(8)`, `bitpack(8)`, `rc_to_noalloc`, `addrspace_and_sync(Harvard)` |
| Kintex-7 / FPGA / HDL | arbitrary (`1..64+`) | `true` (mux/FSM/pipeline) | `false` (BRAM/LUTRAM/Regs) | `true` (BRAM/LUTRAM/IOB/CDC) | `narrow_int(preserve)`, `bitpack(preserve)`, `addrspace_and_sync(pipe_stage)`, `hurwitz_and_math(DSP48E1)` |
| MLIR | `32`/`64` | `true` (`scf`/`cf`) | configurable | `true` (`memref` addrspace) | `structured_cfg(scf)`, `hurwitz_and_math(vector/math)`, `bitpack` |

---

## 3. Concrete File-by-File Simplification Map

### 3.1 GPU Backends (`ptx`/CUDA, `spirv`/Vulkan, WGSL, Metal)

| Exact File(s) | Duplicated / Fragile Code to Remove or Shrink | Replacing Shared Legalization Pass | Guarding Verification / Parity Tests |
|---|---|---|---|
| `zed/backend/gpu_full/zir_spv_cfg_check.zed` (494L), `zir_spv_cfg_verify.zed` (212L), `zir_to_gpu_helpers.zed` (435L, L205-435) | Remove flat-CFG forward-reachability & merge-block reconstruction (`spv_build_fwd_reach` L33, `spv_select_merge` L177, `spv_select_loop_merge` L418, `zir_build_spv_cfg` L382). | `legalize_structured_cfg` (reads `LzRegion` directly to emit `OpSelectionMerge` / `OpLoopMerge`). | `zed/tests/w192/w192_44_backend_spirv_vulkan_rtg_tests.zed`, `zed/tests/v091_fuzz_suites/w195_31_gpu_ptx_spirv_rtg_tests.zed` |
| `zed/backend/gpu_full/kernel_verify_pdom.zed` (468L), `cuda_verify_uniform*.zed` (1,051L total), `ptx_cuda_verify_cfg.zed` (371L) | Replace post-dominator & raw-word divergence BFS (`cfg_compute_ipdom` L335, `spv_bfs_taint` L185) with a thin structural verifier on `LzRegion` + `#barrier`. | `legalize_addrspace_and_sync` + `legalize_structured_cfg` | `zed/tests/w192/w192_43_backend_ptx_cuda_rtg_tests.zed`, `zed/tests/v091_fuzz_suites/w168_29_fuzz_gpu_ptx_spirv_rtg_tests.zed` |
| `zed/backend/gpu_full/dense_word_ptx_spv_lower.zed` (493L) + `dense_word_ptx_spv_helpers.zed` (126L) | Delete duplicated `@dense` word/bit-offset/guard-word lowering (~619 LOC). | `legalize_bitpack` (32-bit/64-bit word mode) | `zed/tests/v091_fuzz_suites/w160_20_fuzz_dense_word_rtg_tests.zed`, `zed/tests/v091_fuzz_suites/w172_01_fuzz_dense_word_guard_nonpow2_w3_w5_w7_rtg_tests.zed` |
| `zed/backend/gpu_full/gpu_magic_divmod64.zed` (497L) | Delete per-backend Granlund-Montgomery constant division synthesis (~497 LOC). | `legalize_narrow_int` (`#divmod_const`) | `zed/tests/port_rust_suites/backend_arm64_mcu_gpu/gpu_ptx_spirv_lowering.zed` |
| `zed/backend/gpu_full/zir_spv_emit_meta.zed` (431L, L15), `zir_to_spirv_lower.zed` (476L), `zir_to_ptx_lower.zed` (343L) | Expand `SPV_GLSL` table beyond `#sqrt`/`#fma` to full `LzMathAlgOp` set; delete ad-hoc scalarized math and storage-class side tables. | `legalize_hurwitz_and_math` + `legalize_addrspace_and_sync` | `zed/tests/selfhost_suite_part5/gpu_numeric_emulation.zed`, `zed/tests/selfhost_suite_part2/numeric_gpu_floats_ints.zed`, `zed/tests/all_gpu_mcu_hdl_backends_rtg_tests.zed` |

### 3.2 MCU Backends (Cortex-M Thumb-2, RV32IMC, AVR8)

| Exact File(s) | Duplicated / Fragile Code to Remove or Shrink | Replacing Shared Legalization Pass | Guarding Verification / Parity Tests |
|---|---|---|---|
| `zed/backend/mcu_full/zir_to_mcu_validate.zed` (478L), `zir_to_mcu_lower.zed` (495L), `zir_to_mcu_helpers.zed` (427L) | Retire forked `MCU_OP`/`MCU_TY`/`MCU_CMP` IR (L24-52) and duplicated dominator tree (`mcu_build_idom` L191, `mcu_build_dom_euler` L223); consume legalized `LowZirModule` directly. | `legalize_narrow_int` (`native_int_bits: 32` or `8`) + `legalize_rc_to_noalloc_or_slab` | `zed/tests/v091_backend_parity/w222_20_mcu_targets_rtg_tests.zed`, `zed/tests/port_rust_suites/backend_arm64_mcu_gpu/mcu_thumb2_rv32_avr8_emit.zed` |
| `zed/backend/mcu_cortex_m/syscall_gate.zed` (210L), `zed/backend/mcu_rv32/syscall_gate.zed` (273L), `zed/backend/mcu_avr8/syscall_gate.zed` (70L) | Collapse all three per-arch syscall/heap rejection passes (~553 LOC) into declarative `TargetCaps` flags (`supports_heap_rc: false`, `allowed_syscalls: 0`). | `legalize_rc_to_noalloc_or_slab` | `zed/tests/port_rust_suites/backend_arm64_mcu_gpu/reject/mcu_noalloc_heap_reject.zed` |
| `zed/backend/mcu/dense_word_lower.zed` (500L), `mcu_full/rv64_dense_word_lower.zed` (477L), `mcu_rv32/dense_word_lower.zed` (449L), `mcu_avr8/dense_word_lower.zed` (405L) | Delete 4 duplicated MCU `@dense` word lowerers (~1,831 LOC). | `legalize_bitpack` (`word_bits: 8 | 32 | 64`) | `zed/tests/v091_fuzz_suites/w168_17_fuzz_dense_word_guard_rtg_tests.zed`, `zed/tests/v091_fuzz_suites/w207_07_dense_word_bound_rtg_tests.zed` |
| `zed/backend/mcu/fixed.zed` (323L), `mcu_full/fixed_core.zed` (402L), `mcu/cordic.zed` (433L), `mcu_full/cordic_fixed.zed` (477L) | Wire `fixed_auto_lower_op` (currently unwired per `cordic_fixed.zed:3-4`) into the shared pipeline and merge duplicate `mcu/fixed.zed` vs. `mcu_full/fixed_core.zed`. | `legalize_hurwitz_and_math` (`!has_fpu_f32` -> Q-fixed/CORDIC) | `zed/tests/selfhost_suite_part7/t06_crypto_tls_and_hdl_mcu.zed`, `zed/tests/all_gpu_mcu_hdl_backends_rtg_tests.zed` |
| `zed/selfhost/zedc_full/target_emit_hw.zed` (304L, L285-299) | Remove `TargetBlocker` stub in `emit_mcu_from_zir`; dispatch legalized `LowZirModule` straight to `mcu_cortex_m`/`mcu_rv32`/`mcu_avr8` encoders. | Shared 6-pass legalizer + `TargetCaps` | `zed/tests/v091_backend_parity/w222_20_mcu_targets_rtg_tests.zed` |

### 3.3 FPGA / Kintex-7 / HDL Backends

| Exact File(s) | Duplicated / Fragile Code to Remove or Shrink | Replacing Shared Legalization Pass | Guarding Verification / Parity Tests |
|---|---|---|---|
| `zed/backend/fpga_kintex7/zir_bitwidth_infer.zed` (420L), `zir_sync_netlist.zed` (499L), `zir_sync_netlist_helpers.zed` (493L) | Retire private `ZirOpKind`/`ZirNode`/`ZirModule` forks; consume Low-ZIR `#int(bits)`/`#bits(w)`/`#pipe_stage`/`LzRegion` directly and keep only Xilinx-specific LUT6/CARRY4/DSP48E1 techmapping. | `legalize_narrow_int` (interval-preserving mode) + `legalize_addrspace_and_sync` (`#pipe_stage`, `#bram`) | `zed/tests/v091_fuzz_suites/w153_fuzz_kintex7_bitwidth_sat_rtg_tests.zed`, `zed/tests/v091_fuzz_suites/w184_39_fpga_kintex7_lut6_carry4_miter_rtg_rtg_tests.zed` |
| `zed/backend/kintex7/dense_word_lut_bram_lower.zed` (497L) + `dense_word_lut_bram_emit.zed` (147L) | Shrink bit-slice/concat/index lowering to a thin BRAM36E1/LUTRAM address-mapper on top of `#dense_get`/`#dense_set`/`#bit_slice`. | `legalize_bitpack` (hardware wire-preserve mode) | `zed/tests/v091_fuzz_suites/w140_05_fuzz_fpga_kintex7_lut_bram_sat_rtg_tests.zed`, `zed/tests/v091_fuzz_suites/w186_35_fpga_kintex7_bram36e1_sdp_fifo_rtg_tests.zed` |
| `zed/backend/fpga_kintex7/k7_dsp48_cascade.zed` (500L), `zed/backend/hdl_full/hdl_pipeline_verify.zed` (499L) | Map `#fma` and `#hurwitz_mul(2)` directly to DSP48E1 pre-adder/MAC cascades; verify pipeline latency directly from `#pipe_stage` annotations. | `legalize_hurwitz_and_math` + `legalize_addrspace_and_sync` | `zed/tests/v091_fuzz_suites/w186_34_fpga_kintex7_dsp48e1_mac_chain_rtg_tests.zed`, `zed/tests/v091_backend_parity/w222_19_kintex7_fpga_rtl_rtg_tests.zed` |
| `zed/selfhost/zedc_full/target_emit_hw.zed` (304L, L169-281) | Replace 11-op straight-line `lower_zir_func_to_k7_spec` (`is_sequential: false`, `mem_spec: #none`) and `TargetBlocker` in `emit_hdl_from_zir` with full legalized Low-ZIR -> `K7KernelSpec`/SystemVerilog/FIRRTL dispatch. | Shared 6-pass legalizer + `TargetCaps` | `zed/tests/v091_backend_parity/w222_19_kintex7_fpga_rtl_rtg_tests.zed`, `zed/tests/v091_fuzz_suites/fuzz_w136_13_kintex7_sat_miter_rtg_tests.zed` |

### 3.4 MLIR & Shared Cross-Target Infrastructure (`zabi_v1`, `intrinsics_emit`, `@dense`, `magic_divmod64`)

| Exact File(s) | Duplicated / Fragile Code to Remove or Shrink | Replacing Shared Legalization Pass | Guarding Verification / Parity Tests |
|---|---|---|---|
| `zed/selfhost/codegen/mlir/control.zed` (464L), `primitive.zed` (261L), `low_float.zed` (288L), `scalar_unbox.zed` (283L) | Stop re-lowering high-level control flow, scalar unboxing, and low-float emulation inside MLIR; translate legalized `LowZirModule` (`LzRegion` -> `scf.*`, `LzTy` -> `iN`/`fN`/`vector`/`memref`) directly. | `legalize_structured_cfg` + `legalize_hurwitz_and_math` | `zed/tests/w164_09_d42_E526_E529_fma_vec_quant_mlir_rtg_tests.zed` |
| `zed/selfhost/stage1_driver/ir_opt_hurwitz_scalarize.zed` (489L) | Replace fragile `s1_box_alloc`/`s1_alg_*` call pattern-matcher (L48-56) with native `#hurwitz_*` ops lowered by one shared pass for all backends. | `legalize_hurwitz_and_math` | `zed/tests/v091_fuzz_suites/w153_fuzz_hurwitz_packed_rtg_tests.zed`, `zed/tests/v091_fuzz_suites/fuzz_packed_hurwitz_dense_rtg_tests.zed`, `zed/tests/port_rust_suites/ad_algebras_units/hurwitz_complex_quat_oct.zed` |
| `zed/selfhost/codegen/intrinsics_emit.zed` (344L) | Generalize `X86IsaFlags` (`isa_supports_req_mask` L192) and Clif-only opcode lookup (`scalar_op_clif_opcode` L164) to target-neutral `TargetCaps.math_caps`. | `legalize_hurwitz_and_math` | `zed/tests/selfhost_suite_part10/t01_arch_intrinsics_and_gpu_emulation.zed` |
| `zed/backend/{abi,x64_full,arm64_full,riscv64_full,wasm_full}/*dense_word_lower.zed` (5 files, 2,386L) + `zed/backend/{x64_full,arm64_full,riscv64_full,wasm_full}/*magic_divmod64.zed` (5 files, 2,461L) | Consolidate remaining CPU/Wasm `@dense` and `magic_divmod64` lowerers into the same two shared Low-ZIR passes (total ~7,800 LOC collapsed across all targets). | `legalize_bitpack` + `legalize_narrow_int` | `zed/tests/v091_fuzz_suites/w160_20_fuzz_dense_word_rtg_tests.zed`, `zed/tests/v091_fuzz_suites/w172_01_fuzz_dense_word_guard_nonpow2_w3_w5_w7_rtg_tests.zed` |
| `zed/backend/zabi_v1/plugin_descriptors.zed` (487L), `zabi_v1_plugin_abi.zed` (295L), `zed/selfhost/zedc_full/gpu_emit_dispatch.zed` (132L) | Attach `TargetCaps` to each ZABI v1 backend descriptor so the driver runs the exact subset of the 6 legalization passes automatically without target-specific switch tables. | Unified `TargetCaps` registry | `zed/tests/all_gpu_mcu_hdl_backends_rtg_tests.zed` |

---

## 4. Recommended Phased Execution Order

1. **Phase 1 (Zero-Risk Foundation):** Introduce `TargetCaps` in `zed/backend/zabi_v1/plugin_descriptors.zed` and extend canonical Low-ZIR (`zed/backend/lowzir/ir.zed`) with `LzTy`, `LzRegion`, `LzMemSyncOp`, `LzBitOp`, `LzAllocContract`, and `LzMathAlgOp` while keeping `x64_full/ir.zed` as a compatibility projection.
2. **Phase 2 (Highest LOC Payoff):** Land `legalize_bitpack` and `legalize_narrow_int` (`#divmod_const` + narrow int width rules), collapsing the 13 `@dense` lowerers and 6 `magic_divmod64` lowerers behind cross-target parity fuzzers.
3. **Phase 3 (Unblock Hardware & GPU):** Land `legalize_structured_cfg`, `legalize_addrspace_and_sync`, `legalize_rc_to_noalloc_or_slab`, and `legalize_hurwitz_and_math`; delete the `TargetBlocker` stubs in `target_emit_hw.zed` (`emit_hdl_from_zir`, `emit_mcu_from_zir`), wire `cordic_fixed.zed`, and expand `SPV_GLSL` in `zir_spv_emit_meta.zed`.
4. **Phase 4 (Delete Forked IRs):** Retire `MCU_OP`, `ZirOpKind`/`ZirModule` (FPGA), `ir_opt_hurwitz_scalarize.zed`, and the flat-CFG SPIR-V merge reconstructors once all parity suites pass 100%.
