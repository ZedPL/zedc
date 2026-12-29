# Wave 226 Audit (w226_01): CPU + Wasm Lowering Backends vs. Shared Low-ZIR Canonicalization Architecture

- **Task ID**: `w226_01_cpu_wasm_low_zir_canon_audit`
- **Repository Baseline (`ZedPL/zedc`)**: `origin/main` (`a24afd5891e6c06c882574b8bd670762c19ec104`)
- **Compiler Probed**: `s1_v25` (`zed-stage1 0.9.0`, pure-Zed `x86_64-linux-elf64`, live `emit-obj`, `emit-arm64`, `emit-riscv64`, `emit-wasm`)
- **Scope**: All CPU + WebAssembly lowering backends (`zed/backend/x64_full/`, `zed/backend/arm64_full/`, `zed/backend/riscv64_full/`, `zed/backend/wasm_full/`, `zed/backend/lowzir_common.zed`, `zed/backend/abi/`, `zed/backend/zabi_v1/`, `zed/backend/os_plugins/`) and `zed/selfhost/stage1_driver/` shared lowering, bridges, and IR optimization passes.

## Executive Summary

Auditing all four CPU/Wasm backends against Zed's flat-arena Low-ZIR (`zed/backend/x64_full/ir.zed`, 70 opcodes `0..=69`, 3 value types `i64`/`f64`/`word_ptr`) reveals **39,785+ LOC** of duplicated semantic lowering, target-specific pattern-recovery passes, and raw runtime-ABI byte-offset tables across `x64_full`, `arm64_full`, `riscv64_full`, `wasm_full`, and `stage1_driver`:

| Duplication Cluster | Files Audited | Total LOC | Root Cause in Current Low-ZIR |
|---|---:|---:|---|
| Fragmented Low-ZIR IRs & Bridges | 9 | 3,336 | 4 incompatible Low-ZIR dialects (`x64_full/ir.zed`, `arm64_full/ir.zed`+`ir_consts.zed`, `wasm_full/lower_ir.zed`, `lowzir_common.zed`); bridges stop at opcode `51`, stranding Wave-0 ops `52..=69`. |
| Perceus RC, UMP-1B & Slab Bump-Alloc | 18 | 7,981 | No first-class RC/slab opcodes in `x64_full/ir.zed`; backends pattern-match opaque `#call`s or decoded machine bytes (`x64_v11_inline_rc_farr.zed`), with a live `-20..-23` pseudo-symbol ID collision between `ump_elide.zed` and `x64_tier3_sret_arena_lower.zed`. |
| `@dense` Bit-Packed & Packed Arrays | 9 | 3,883 | No `dense_get`/`dense_set` or packed `f32`/`u8` opcodes; 5 separate backend/ABI files duplicate word-rounded sizing, `+1` guard-word invariants, and shift/mask bitfield math. |
| BigInt, Magic `divmod64`, Bitops, `select`, Switch, Cold Stubs | 23 | 10,248 | Checked-int, `divmod`, `rotl`/`rotr`/`bswap`, `switch`, and cold traps are lowered per-ISA after Low-ZIR opts; live `s1_v25` probe shows 10+ redundant `g_s1_bigint_active` reloads in a 1-line function on `arm64`/`riscv64`. |
| SIMD Vector Ops (`f32x4`, `f64x2`, `i32x4`, `u8x16`) | 18 | 8,040 | `x64_full/ir.zed` has zero vector types or vector opcodes; all 4 backends re-implement loop pattern matching, FMA/non-contracting gates, and horizontal reductions independently. |
| Atomics, M:N Park/Yield, TCO, `sret`, ZABI/OS Boundaries | 15 | 6,297 | No memory-order/fence ops, no `park_safepoint`, no `sret`/`multi_ret` ABI op, and duplicated ZABI v1 constants (`ZABI_PERCEUS_LAYOUT_HASH` has drifted between `os_linux_plugin.zed:16` and `os_wasi_plugin.zed:15`). |

Lifting 14 structured, architecture-neutral primitives into a unified Low-ZIR eliminates **~18,500–22,000 LOC** of duplicated backend analysis and lowering logic, turns `x64_full`, `arm64_full`, `riscv64_full`, and `wasm_full` into thin, auditable instruction selectors, and unlocks Low-ZIR CSE, LICM, GVN, RC-pair cancellation, bounds-check elimination, and SLP/loop vectorization across all four targets simultaneously.

---

## 1. Cross-Backend Duplication & Ad-Hoc Lowering Inventory

### 1.1 Fragmented Low-ZIR Representations & Stale Bridge Layers (3,336 LOC)

Zed currently maintains **four distinct Low-ZIR definitions** rather than one target-neutral Low-ZIR:

1. **Canonical Stage1 Low-ZIR (`zed/backend/x64_full/ir.zed:11-86`, 450L)**:
   - Value types: `TY = { #i64 <-> 0, #f64 <-> 1, #word_ptr <-> 2 }` (lines 12). Missing `f32`, sub-word ints (`i8`/`u8`/`i16`/`i32`), `bool`, and SIMD vectors (`v128`/`f32x4`/`f64x2`/`i32x4`/`u8x16`).
   - Opcodes: `IR` (`0..=69`, lines 15–86), built by `zed/selfhost/stage1_driver/ir_build.zed:18-60` (`IrBuilder`). Opcodes `52..=69` are Wave-0 Zero-C-Shim `__rt_*` primitives (`#rt_load_u8`..`#rt_stack_alloca`).
   - Still leaks x86-64 specifics: `SYSV_GPR_ARG` (`rdi..r9`, line 89) and x86-64 condition-code IDs (`inst.{CC_AE, CC_E, CC_G, CC_GE, CC_L, CC_LE, CC_NE}` imported directly by `ir_build.zed:10`).
2. **AArch64-Specific Low-ZIR (`zed/backend/arm64_full/ir_consts.zed:4-79`, 135L + `ir.zed`, 411L)**:
   - Separate `VTY = { #void <-> -1, #i64 <-> 0, #f64 <-> 1, #ptr <-> 2, #word_pair <-> 3 }` (line 5) and `IR_OP` (`0..=50`, lines 8–61).
   - Has structured `#rc_op` (`44`, with `IR_RC = { #inc <-> 0, #dec <-> 1, #alloc <-> 2, #closure_new <-> 3 }`, line 67) and `#switch` (`49`, line 59) that `x64_full/ir.zed` lacks, plus `IR_INTRIN_ID` (`#popcnt`, `#clz`, `#ctz`, `#bswap`, `#pmull`, `#sdot`, `#tbl`, line 64).
3. **Wasm Stack-Based Low-ZIR (`zed/backend/wasm_full/lower_ir.zed:28-87`, 361L)**:
   - Stack-machine `ZirFunc` / `ZirModule` / `ZirBuilder` (`ops`, `arg0`, `arg1`) with Wasm-specific type codes (`64=void`, `127=i32`, `126=i64`, `124=f64`).
4. **Straight-Line Subset (`zed/backend/lowzir_common.zed:6-140`, 220L)**:
   - 16-opcode straight-line subset (`0..=15`: `LZ_OP_K`, line 6) used only for `lz_linear_scan`.

Because `stage1_driver` emits `x64_full/ir.IrFunc`, three bridge modules must re-translate IR per target:
- `zed/selfhost/stage1_driver/arm64_bridge.zed:4,25-60` (315L): remaps x86-64 `CC` via `X64_CC_TBL`/`X64_FCC_TBL` and maps only `0..=51` via 52-entry `X64_OP_TBL`.
- `zed/selfhost/stage1_driver/riscv64_bridge.zed:1-59` (449L): lowers only `0..=51` directly to RV64GC words, bypassing `riscv64_full` SSA passes.
- `zed/selfhost/stage1_driver/wasm_bridge.zed:1-60` (499L): runs an iterative beyond-relooper CFG structurer to convert `IrFunc` to `ZirModule`.
- **Concrete Gap**: Because `arm64_bridge.zed` and `riscv64_bridge.zed` stop at opcode `51`, Wave-0 opcodes `52..=69` (`#rt_load_u8`..`#rt_stack_alloca`) cannot traverse the standard `IrFunc` bridge; instead, `arm64_rt_lower_live.zed:41-44`, `rv64_rt_lower_live.zed:42-48`, and `wasm_rt_lower_live.zed` re-dispatch on raw symbol strings (`sym: Utf8String`).

### 1.2 Perceus RC, UMP-1B Elision & Slab Bump-Allocation (7,981 LOC)

Because `x64_full/ir.zed` lacks first-class Perceus RC and slab-allocation opcodes, RC semantics are smuggled as opaque `IR[#call]` instructions (or negative pseudo-symbol IDs) and then re-discovered and lowered independently in every backend:

- **3× Duplicated `ump_elide.zed` (1,229 LOC)**:
  - `zed/backend/x64_full/ump_elide.zed:1-40` (499L), `zed/backend/arm64_full/ump_elide.zed:1-35` (358L), and `zed/backend/wasm_full/ump_elide.zed:1-30` (372L) all re-implement identical UMP-1B partial-evaluation rules (`Unique` drop -> `zed_rt_drop_unique`, `KnownShared` drop -> branchless `rc -= 1`, `elide_cow_check`, `unconditional_reuse`, `unconditional_dismantle`, `@cryptosafe` gate, and `ZED_RT_ASSERT_UNIQUE`).
- **4× Duplicated Inline Perceus RC Fast-Path Lowering**:
  - **x86-64**: `zed/backend/x64_full/x64_v11_inline_rc_farr.zed:1-70` (496L) + `x64_v11_inline_rc_farr_helpers.zed:11-85` (490L) = **986 LOC** operating **post-encoding on decoded x86-64 machine bytes** (`decode_stream` + `peep_decode_with_pcs`) to pattern-match `call rel32` to `s1_rc_dup` / `s1_rc_drop` / `s1_arr_*` and splice hot/cold split stubs!
  - **ARM64**: `zed/backend/arm64_full/arm64_opt_rc_inline.zed:1-70` (367L) + `arm64_opt_rc_inline_helpers.zed:18-70` (297L) = **664 LOC** re-implementing `O(N)` `UNIQ=1` escape tracking (`arm64_rc_born_uniq`, `arm64_rc_first_escape`), non-null dominance (`arm64_rc_nonnull_at`), and derived-load UAF guards (`arm64_rc_has_derived_load_after`) that belong in Low-ZIR.
  - **RV64**: `zed/selfhost/stage1_driver/riscv64_bridge.zed:21-22` (`emit_rv_inl_dup`, `emit_rv_inl_drop` in `riscv64_bridge_enc.zed`) and `zed/backend/riscv64_full/cold_stubs.zed:1-25` (491L).
  - **Wasm**: `zed/backend/wasm_full/wasm_perceus_slab.zed:49-70` (471L) + `wasm_perceus_slab_helpers.zed` (335L) + `wasm_opt_bump_hoist.zed` (499L) + `stage1_driver/wasm_rt_embed_rc.zed` (497L) + `wasm_rt_embed_alloc.zed` (442L) = **2,244 LOC** emitting inline `rc > 0` / immortal `-1` guards, 13-class segregated slab freelists (`16B..64KB`), and bump-allocator hoisting.
- **Concrete Pseudo-Symbol Collision Bug Surface**:
  - `zed/backend/x64_full/ump_elide.zed:19-24` assigns negative symbol sentinels `#sym_drop_unique -> -20`, `#sym_drop_dynamic -> -21`, `#sym_cow_clone -> -22`, `#sym_inc_rc -> -23`, `#sym_alloc -> -24`, `#sym_assert_unique -> -25`.
  - `zed/backend/x64_full/x64_tier3_sret_arena_lower.zed:18-24` assigns the **exact same negative symbol IDs** `T3_SYM_SRET_SLOT = -20`, `T3_SYM_ARENA_MARK = -21`, `T3_SYM_ARENA_ALLOC = -22`, `T3_SYM_ARENA_REWIND = -23`! Any pipeline composing both passes over `IrFunc` collides on `-20..-23`.

### 1.3 `@dense` Bit-Packed & Packed / Unboxed Arrays (3,883 LOC)

- **5× Duplicated `@dense` Word-Granularity Geometry & Bitfield Math (2,386 LOC in `zed/backend/`)**:
  - `zed/backend/abi/dense_word_lower.zed:7-60` (495L) defines `DenseArch`, `AccessStrategy`, `DenseArchLayout`, and `DenseOpKind` for all 11 ISAs.
  - Yet all four CPU/Wasm backends re-define their own layout structs (`X64DenseLayout`, `Arm64DenseLayout`, `Rv64DenseLayout`, plus Wasm constants) and re-implement the exact same Chapter 5.9b formulas (`data_words = (len * W + 63) >>> 6`, `guard_words = if W | 64 then 0 else 1`, `alloc_words = data_words + guard_words`, dynamic straddle guard `sh + W > 64` so `words[data_words]` is never written, signed `shl (64-W); sar (64-W)`):
    - `zed/backend/x64_full/x64_dense_word_lower.zed:17-50` (498L)
    - `zed/backend/arm64_full/arm64_dense_word_lower.zed:20-50` (410L)
    - `zed/backend/riscv64_full/rv64_dense_word_lower.zed:17-50` (487L)
    - `zed/backend/wasm_full/dense_word_lower.zed:26-50` (496L)
  - Meanwhile, `zed/selfhost/stage1_driver/lower_arr_dense.zed:1-55` (378L) and `lower_arr_dense_mut.zed` (223L) eagerly expand `@dense` into raw `s1_arr_f32_new((1 + aw) * 2)` calls and scalar shift/mask CFG diamonds before Low-ZIR opts, preventing backends from seeing dense accesses as structured primitives.
- **Packed `[f32]` / `[u8]` / Hurwitz & `@unboxed` Struct Arrays**:
  - `zed/backend/x64_full/ir.zed:12,66-75` has `#load_f64`/`#store_f64` (`50`/`51`) and `#rt_load_u8..u64` (`52..=59`), but **no `f32` value type or `load_f32`/`store_f32` opcode**, and `lower_arr_unboxed.zed:43-60` (398L) lowers `@unboxed` arrays via opaque `s1_arr_unboxed_*` calls plus raw `[arr_p + 16]` loads.

### 1.4 Bounds Checks, Tagged-Union / Niche Dispatch, Switch & Cold Failure Paths (4,000+ LOC)

- **Bounds Checks & Cold Failure Stubs**:
  - `zed/selfhost/stage1_driver/lower_arr_fast.zed:1-70` (498L) emits inline bounds-check CFG diamonds (`idx < 0 || idx >= len`) plus `meta & 16384` flat-array checks and `rc == 1` CoW checks as raw `IR[#cmp]` + `IR[#br_if]` blocks.
  - `zed/backend/x64_full/x64_v11_inline_rc_farr.zed:1-53` and `x64_cold_stubs.zed:1-30` (489L) and `zed/backend/riscv64_full/cold_stubs.zed:1-26` (491L) duplicate out-of-line cold-stub generation with per-site live caller-saved register save/restore for `s1_int_*`, `s1_rc_drop`, and OOB/flat-array slow paths.
  - `zed/backend/x64_full/fast_rem_bounds.zed` (491L) and `zed/backend/arm64_full/fast_rem_bounds.zed` (369L) duplicate Lemire fast-range / bounds-check lowering.
- **Switch / Jump-Table / `br_table` Lowering (1,315 LOC)**:
  - `x64_full/ir.zed` has no `#switch` terminator (unlike `arm64_full/ir_consts.zed:59` `IR_OP[#switch]` and `wasm_full/lower_ir.zed:45` `OP_BR_TABLE`), forcing `x64_switch_jumptbl.zed` (462L), `arm64_opt_switch_tbl.zed` (495L), and `wasm_opt_br_table.zed` (358L) to independently re-discover dense tag dispatch chains from `br_if` ladders and compute density/range-check thresholds.

### 1.5 Checked / BigInt Arithmetic, Magic `divmod64`, Bitops, `select`/`cmov` & `fma` (8,933 LOC)

- **4× Duplicated Checked-Int / BigInt Slow-Path Lowering (1,728 LOC + `i62` passes)**:
  - `zed/backend/x64_full/lower_bigint.zed:1-25` (500L), `zed/backend/arm64_full/lower_bigint.zed:1-25` (438L), `zed/backend/riscv64_full/lower_bigint.zed:1-25` (473L, + `lower_bigint_helpers.zed`), and `zed/backend/wasm_full/lower_bigint.zed:1-25` (317L) all re-implement the identical checked-64-bit contract: check `g_s1_bigint_active != 0`, check BigInt handle tag (`0x5A45444249000000`), execute native `i64` op with overflow / `i64::MIN div/mod -1` guard, and call `s1_int_{add,sub,mul,neg,div,mod,cmp}_slow`.
  - Additionally, `arm64_opt_i62_fast.zed` and `wasm_opt_i62_inline.zed` duplicate `i62` fast-path tag checks.
  - **Live `s1_v25` Empirical Evidence**: Compiling `add_div(a: int, b: int) -> int = (a + b) div 7 + (a mod 7);` with `s1_v25` across all 4 targets produced:
    - `x86_64` (`probe_x64.o`, 3,968 B): `zed$entry$add_div` is **1,056 bytes** (`0x50..0x470`) with **3** `g_s1_bigint_active` PC32 loads, **13** `s1_int_*` calls, and separate `s1_int_div_slow` + `s1_int_mod_slow`.
    - `arm64` (`probe_arm64.o`, 4,640 B): **46** `.rela.text` relocations, reloading `g_s1_bigint_active` (`R_AARCH64_ADR_PREL_PG_HI21` + `ADD_ABS_LO12_NC`) before every checked op.
    - `riscv64` (`probe_rv64.o`, 5,640 B): **68** `.rela.text` relocations, with **12+** redundant `g_s1_bigint_active` `PCREL_HI20`/`LO12` pairs.
    - `wasm32` (`probe.wasm`, 7,649 B).
    - Because `g_s1_bigint_active` and overflow checks are expanded *inside* each backend, Low-ZIR CSE/LICM/GVN never coalesces the global flag check or fuses `div` + `mod` by the same constant `7`!
- **4× Duplicated Hacker's Delight 64-Bit Magic `divmod64` (1,968 LOC)**:
  - `zed/backend/x64_full/x64_magic_divmod64.zed` (494L, plus `x64_const_div_magic.zed`), `arm64_full/arm64_magic_divmod64.zed` (491L), `riscv64_full/rv64_magic_divmod64.zed` (496L), and `wasm_full/wasm_magic_divmod64.zed` (487L, plus `wasm_karatsuba_magic_divmod64.zed`) all re-derive the exact same signed/unsigned magic multiplier `(M, shift, add_indicator)` for `2 <= |d| <= 2^63 - 1`, even though `stage1_driver/ir_opt_const_divmod_sr.zed` already exists!
- **4× Duplicated Hardware Bitops (`rotl`/`rotr`/`clz`/`ctz`/`popcnt`/`bswap`) (1,678 LOC)**:
  - `x64_full/ir.zed:43-45` has `#popcnt`, `#lzcnt`, `#tzcnt` (`27..=29`), but **no `rotl`, `rotr`, `bswap`, `umulh`, `smulh`, `sat_add`/`sat_sub`, or `blsr`**.
  - Consequently, `x64_bmi_bitops_lower.zed:1-35` (483L), `arm64_bitops_and_sret_lower.zed:1-35` (463L), `rv64_zbb_bitops_and_sret.zed:1-35` (462L), and `wasm_opt_bitops.zed:1-35` (270L) each re-implement pattern-matching over `(x << k) | (x >>u (64 - k))` shift-or idioms with `@cryptosafe` DOIT/DIT/Zkt gates.
- **4× Duplicated If-Conversion / Branchless `select`/`cmov` (1,719 LOC)**:
  - `x64_full/if_convert.zed` (486L, + `x64_branchless_cmov.zed`), `arm64_full/if_convert.zed` (489L, + `arm64_opt_branch_csel.zed`), `riscv64_full/if_convert.zed` (500L), and `wasm_full/wasm_opt_select_cmov.zed` (244L) each duplicate diamond-CFG recognition, side-effect purity checks, and cost-model heuristics that already belong in `stage1_driver/ir_opt_v11_cmov_ifconv_and_div.zed` and `ir_opt_v12_branchless_cmov_select.zed`.

### 1.6 SIMD Vector Ops (`f32x4`, `f64x2`, `i32x4`, `u8x16`) (8,040 LOC)

- `zed/selfhost/stage1_driver/lower_simd_user.zed:24-60` (500L) defines `SimdVecTy = #f32x4 | #f64x2 | #i32x4 | #u8x16` and `SimdUserOp = #splat | #add | #sub | #mul | #div | #xor | #fma | #dot | #load | #store | #extract | #insert`, but because `x64_full/ir.zed` has no vector types or vector opcodes, `lower_simd_user.zed` directly imports x64 AVX2, ARM64 NEON, and RV64 RVV machine encoders (`x64_avx2_f32x8`, `arm64_neon_f32x4`, `riscv64_full.encode_fp_rvv`) inside `stage1_driver`!
- Meanwhile, all four backends independently re-implement scalar-loop vectorization, FMA/non-contracting (`@approx`) verification, and horizontal reductions:
  - **x86-64**: `x64_avx2_f32x8.zed` (497L), `x64_avx2_f64_loop_vec.zed` (419L), `x64_avx2_fma_autovec.zed` (482L), `x64_v11_avx2_reduction_vec.zed` (472L), `simd_avx2_lower.zed` (495L).
  - **ARM64**: `arm64_neon_f32x4.zed` (409L), `arm64_neon_f64x2.zed` (359L), `arm64_neon_fma_autovec.zed` (492L), `arm64_opt_neon_vec.zed` (380L).
  - **RV64**: `rvv_lower.zed` (399L), `rv64_zba_rvv_f64_vec.zed` (493L), `rv64_rvv_zba_zbb_autovec.zed` (499L).
  - **Wasm**: `wasm_simd128_f32x4.zed` (499L), `wasm_simd128_f64x2_vec.zed` (499L), `wasm_opt_simd128_vec.zed` (451L), `simd128_lower.zed` (493L).

### 1.7 Atomics, M:N Park-on-Block Safepoints, TCO / `sret` / Multi-Return & ZABI OS Boundaries (6,297 LOC)

- **Atomics & Memory Ordering**: `x64_full/ir.zed:77-78` defines `#rt_atomic_fetch_add` (`61`) and `#rt_atomic_cas` (`62`) with **no memory-ordering operand** (`Relaxed`/`Acquire`/`Release`/`AcqRel`/`SeqCst`) and **no `atomic_fence` opcode**; `arm64_rt_lower_live.zed`, `rv64_rt_lower_live.zed`, and `wasm_rt_lower_live.zed` hard-code full-barrier lowering and duplicate `CasMode = #oldVal | #boolSuccess` (`X64CasMode`, `Arm64CasMode`, `Rv64CasMode`, `WasmCasMode`).
- **M:N Park-on-Block & STM**: `zed/selfhost/stage1_driver/lower_park_yield.zed:16-60` (134L) lowers `#blocking`/`#mayBlock` sites to opaque `IR[#call]`s (`s1_sched_park`, `s1_sched_lock_acquire`, `s1_ffi_offload_submit`), and `lower_stm_lock.zed:1-45` (332L) lowers `atomic {}` / `with lock(m) {}` to `s1_stm_begin`/`s1_stm_commit`/`s1_lock_acquire`/`s1_lock_release`, hiding safepoint/yield semantics from regalloc and cold-path splitting.
- **Tail-Call Optimization (TCO) & Frame-Arena / `sret` Lowering**:
  - 4× TCO legality/drop-before-jmp/frame-reuse passes: `x64_full/tailcall_opt.zed` (416L) + `x64_tailcall_frame_reuse.zed` (497L), `arm64_full/arm64_opt_tail_shrink.zed` (496L), `riscv64_full/rv64_zba_rvv_tco_opt.zed` (499L), and `wasm_full/wasm_opt_tail_call.zed` (497L) = **2,405 LOC**. All four re-verify post-call Perceus drops and `@cryptosafe` gating.
  - 3× `sret` + 16B-aligned `sp` bump-arena lowering: `x64_tier3_sret_arena_lower.zed:18-45` (487L), `arm64_bitops_and_sret_lower.zed:1-35` (463L), and `rv64_zbb_bitops_and_sret.zed:1-35` (462L).
- **ZABI v1 & OS Plugin Boundaries**:
  - `zed/backend/os_plugins/{os_linux_plugin.zed (486L), os_macos_plugin.zed (496L), os_windows_plugin.zed (492L), os_wasi_plugin.zed (495L)}` and `zed/backend/zabi_v1/zabi_v1_plugin_abi.zed` (295L) duplicate ZABI header/version constants.
  - **Concrete Drift Bug**: `os_linux_plugin.zed:16` defines `ZABI_PERCEUS_LAYOUT_HASH = 6504680977165702232`, whereas `os_wasi_plugin.zed:15` defines `ZABI_PERCEUS_LAYOUT_HASH_V1 = 549755813888173` — two divergent layout hashes for the same Perceus v1 ABI.

### 1.8 Hard-Coded Raw Byte-Offset Layouts Across Backends

The `S1RcHdr` + `S1Arr` / `S1Str` / `S1Map` memory layout (`rc` at `-16`, `meta` at `-8`, `len` at `+0`, `cap` at `+8`, `data_ptr` at `+16`, `flatMetaBit = 16384`, `elemRcBit = 8`, `biTagVal = 0x5A45444249000000`) is independently hard-coded in **at least 7 files**:
1. `zed/selfhost/stage1_driver/lower_arr_fast.zed:36-50` (`FAST_ARR_ABI` & `FLAT_ARR_ABI`)
2. `zed/selfhost/stage1_driver/lower_arr_unboxed.zed:43-49` (`UNBOXED_ABI`)
3. `zed/selfhost/stage1_driver/lower_arr_dense.zed:34-49` (`DENSE_ABI`)
4. `zed/backend/x64_full/x64_v11_inline_rc_farr_helpers.zed:23-52` (`S1_ABI`)
5. `zed/backend/arm64_full/arm64_opt_rc_inline_helpers.zed:29-43` (`RC_INL_LIM`)
6. `zed/backend/riscv64_full/cold_stubs.zed:24` (`RV_ABI`)
7. `zed/selfhost/stage1_driver/wasm_rt_embed_arr.zed:3-4,52-60` & `wasm_rt_embed_asm.zed:21-25,45-65` (`BI_TAG_HI`, `RT_MEM`)

---

## 2. Proposed Structured Low-ZIR Primitives Catalog

All 14 primitives below extend a **single target-neutral Low-ZIR** (migrating `x64_full/ir.zed` into a shared `zed/backend/low_zir/` module with target-independent condition codes `CC_EQ..CC_UGE`, `f32`/`i8..i32`/`v128` value types, and explicit effect annotations).

### P1. First-Class Perceus RC & Ownership Ops (`rc_retain`, `rc_release`, `rc_is_unique`, `rc_drop_unique`, `rc_reuse_token`)
- **Signature**:
  - `rc_retain(ptr: ptr, flags: RcFlags) -> void`
  - `rc_release(ptr: ptr, drop_sym: SymId, flags: RcFlags) -> void` (`RcFlags = { nonnull, known_unique, known_shared, immortal_possible, strict_rt }`)
  - `rc_is_unique(ptr: ptr) -> i1`
  - `rc_reuse_token(ptr: ptr, size_bytes: i64, drop_sym: SymId) -> ptr` (returns `ptr` if `rc == 1` else `0` after decrement)
- **Effect Semantics**: Mutates `RcHeader(ptr)` only (disjoint from payload memory); `rc_is_unique` is read-only on `RcHeader(ptr)`; `rc_release` with `known_shared` is non-trapping and cannot free; `@cryptosafe` forbids branching elision.
- **Low-ZIR Optimizations Unlocked**: Target-independent RC-pair cancellation (`ir_opt_rc_coalesce.zed`), `UNIQ=1` drop/CoW elision, derived-interior-pointer UAF verification, loop-invariant RC hoisting (`ir_opt_v12_loop_cow_hoist.zed`), and FIP reuse pairing (`ir_opt_fip_reuse.zed`) run **once** before any backend.
- **Backend Simplifications**:
  - `x86_64`: Deletes `x64_full/ump_elide.zed` (499L) and replaces post-encoding byte rewriting in `x64_v11_inline_rc_farr.zed` + helpers (986L) with ~80L direct instruction selection (`cmp [p-16], 1` / `dec` / cold stub).
  - `arm64`: Deletes `arm64_full/ump_elide.zed` (358L) and `arm64_opt_rc_inline_helpers.zed` escape/UAF analyses (~200L); keeps ~70L `ldur`/`subs`/`cbz`/`stur` emitter.
  - `riscv64`: Removes ad-hoc `emit_rv_inl_dup`/`emit_rv_inl_drop` special-casing in `riscv64_bridge_enc.zed` and `cold_stubs.zed` (~180L).
  - `wasm`: Deletes `wasm_full/ump_elide.zed` (372L); `wasm_perceus_slab.zed` lowers `rc_retain`/`rc_release` directly to linear-memory `i32.load`/`i32.sub`/`call $slab_free` (~60L).

### P2. Slab / Frame Bump-Allocation Ops (`slab_alloc`, `frame_arena_mark`, `frame_arena_alloc`, `frame_arena_rewind`)
- **Signature**:
  - `slab_alloc(size_bytes: i64, align: u16, meta_bits: i64) -> ptr`
  - `frame_arena_mark() -> ptr`
  - `frame_arena_alloc(bytes: i64, align: u16) -> ptr`
  - `frame_arena_rewind(mark: ptr) -> void`
- **Effect Semantics**: `slab_alloc` allocates fresh unique (`rc == 1`, non-aliasing) heap memory; `frame_arena_*` are stack-scoped, non-escaping, and strictly LIFO. Eliminates the `-20..-23` pseudo-symbol collision with `ump_elide.zed`.
- **Low-ZIR Optimizations Unlocked**: Escape-to-stack promotion (`ir_opt_escape_sroa.zed`, `ir_opt_sret_and_frame_arena.zed`), bump-pointer hoisting out of loops (replacing `wasm_opt_bump_hoist.zed`), dead allocation elimination.
- **Backend Simplifications**:
  - `x86_64`: Shrinks `x64_tier3_sret_arena_lower.zed` (487L -> ~120L, removing post-encode decoding).
  - `arm64` / `riscv64`: Removes duplicate `sp` mark/alloc/rewind planners from `arm64_bitops_and_sret_lower.zed` (~140L) and `rv64_zbb_bitops_and_sret.zed` (~140L).
  - `wasm`: Replaces `wasm_opt_bump_hoist.zed` (499L) with direct global bump-pointer lowering.

### P3. `@dense` Bit-Packed Word-Aligned Ops (`dense_get`, `dense_set`, `dense_word_count`)
- **Signature**:
  - `dense_get(base: ptr, idx: i64, bit_width: u8, signed: bool, in_bounds: bool) -> i64`
  - `dense_set(base: ptr, idx: i64, val: i64, bit_width: u8, in_bounds: bool) -> void`
  - `dense_word_count(len: i64, bit_width: u8) -> (data_words: i64, alloc_words: i64)`
- **Effect Semantics**: `dense_get` reads strictly within `words[0 ..< alloc_words]` (read-only, may read zero guard word for non-pow2 `W`); `dense_set` writes strictly within `words[0 ..< data_words]` (never mutating the guard word).
- **Low-ZIR Optimizations Unlocked**: Common bit-offset CSE, LICM of base/word-stride computations, BCE (`in_bounds = true`), dead-store elimination, constant-index folding to single-word `ubfx`/`bfi`/`shr+and`, and word-level bulk vectorization.
- **Backend Simplifications**: Consolidates all 5 files (`abi/dense_word_lower.zed` 495L, `x64_dense_word_lower.zed` 498L, `arm64_dense_word_lower.zed` 410L, `rv64_dense_word_lower.zed` 487L, `wasm_full/dense_word_lower.zed` 496L — **2,386 LOC**) into one shared Low-ZIR geometry/verifier pass (~200L) + ~90L/arch instruction selector (`shrd`/`bzhi` on x64, `ldp`+`ubfx`/`bfi` on arm64, aligned `ld`/`sd`+`sltu` on rv64, aligned `i64.load`/`store` on wasm).

### P4. Packed Array & Typed Field-Layout Access Ops (`arr_len`, `arr_data_ptr`, `arr_load_elem`, `arr_store_elem`, `hdr_meta_load`)
- **Signature**:
  - `arr_len(arr: ptr) -> i64`, `arr_data_ptr(arr: ptr) -> ptr`, `hdr_meta_load(obj: ptr) -> i64`
  - `arr_load_elem(data: ptr, idx: i64, elem_ty: ScalarTy) -> ScalarTy` (`ScalarTy = u8|i8|u16|i16|u32|i32|i64|f32|f64`)
  - `arr_store_elem(data: ptr, idx: i64, val: ScalarTy, elem_ty: ScalarTy) -> void`
- **Effect Semantics**: `arr_len` and `arr_data_ptr` are invariant under element-only mutations (TBAA-disjoint from `arr_store_elem`); `arr_load_elem`/`arr_store_elem` carry explicit element width and alignment.
- **Low-ZIR Optimizations Unlocked**: Unifies `ir_opt_flat_arr_hoist.zed`, `ir_opt_raw_farr_hoist.zed`, `ir_opt_licm_arr.zed`, and `ir_opt_dead_store_farr.zed` for `[f32]`, `[u8]`, `[i64]`, `[f64]`, Hurwitz, and `@unboxed` struct arrays; eliminates 7 duplicated raw-offset tables (`S1_ABI`, `FLAT_ARR_ABI`, `UNBOXED_ABI`, `DENSE_ABI`, `RC_INL_LIM`, `RV_ABI`, `wasm_rt_embed_arr`).
- **Backend Simplifications**: All 4 backends select single scaled-index load/store instructions (`movss`/`movsd`/`movzx` on x64, `ldr s/d/x, [base, idx, lsl #k]` on arm64, `sh1/2/3add`+`flw`/`fld` on rv64, `f32.load`/`f64.load` on wasm).

### P5. Structured Bounds Checks & Cold Failure Traps (`bounds_check`, `cold_trap_if`, `fail_tag_check`)
- **Signature**:
  - `bounds_check(idx: i64, len: i64, trap_kind: TrapKind) -> void`
  - `cold_trap_if(cond: i1, sym: SymId, args: [Val]) -> void`
  - `fail_tag_check(word_tag: i64, expected_ok: i64) -> i1`
- **Effect Semantics**: `bounds_check` is pure/idempotent (two checks on the same `(idx, len)` CSE into one; invariant checks hoist out of loops); `cold_trap_if` marks the taken edge cold (`prob < 1e-4`) so hot-block regalloc treats `args` as cold-stub saves rather than clobbering all caller-saved regs.
- **Low-ZIR Optimizations Unlocked**: Range-based BCE (`ir_opt_iv_nonneg_bce.zed`, `ir_opt_int_range.zed`), dead OOB/tag elimination (`ir_opt_dead_oob_tag_elim.zed`), cold-path outlining (`ir_opt_cold_layout.zed`), and loop unswitching.
- **Backend Simplifications**: Eliminates ad-hoc cold-stub discovery in `x64_cold_stubs.zed` (489L -> ~160L), `riscv64_full/cold_stubs.zed` (491L -> ~160L), and `arm64_full/lower_bigint.zed` cold-stub plumbing (~120L).

### P6. Structured Multi-Way Tag Dispatch (`switch_tag`)
- **Signature**: `switch_tag(scrutinee: i64, min_tag: i64, targets: [BlockId], default_bb: BlockId) -> terminator`
- **Effect Semantics**: Pure control-flow terminator; forbidden under `@cryptosafe` if `scrutinee` is `#secret`-tainted.
- **Low-ZIR Optimizations Unlocked**: Constant-tag folding (`ir_opt_sccp.zed`), unreachable-arm DCE, niche-tag flattening, and jump-table density planning once in Low-ZIR.
- **Backend Simplifications**: Unifies `x64_switch_jumptbl.zed` (462L), `arm64_opt_switch_tbl.zed` (495L), and `wasm_opt_br_table.zed` (358L) — eliminating ~900 LOC of repeated `br_if`-ladder pattern-matching across backends; each backend only emits its jump-table encoding (`jmp [rip + tbl + r*4]`, `adr`+`ldrsw`+`br`, `br_table`).

### P7. Checked-Int / BigInt Guarded Arithmetic & `bigint_active_flag` (`iadd_ovf`, `isub_ovf`, `imul_ovf`, `idivmod_checked`, `bigint_is_active`)
- **Signature**:
  - `bigint_is_active() -> i1` (hoistable load of `g_s1_bigint_active`)
  - `iadd_ovf(a: i64, b: i64) -> (val: i64, ovf: i1)` (likewise `isub_ovf`, `imul_ovf`)
  - `idivmod_checked(a: i64, b: i64, mode: #euclid | #trunc) -> (q: i64, r: i64, trap: i1)`
- **Effect Semantics**: Pure arithmetic (except `bigint_is_active` which reads a single monotone global flag); `ovf`/`trap` feeds `cold_trap_if` (P5).
- **Low-ZIR Optimizations Unlocked**: **Hoists and CSEs `bigint_is_active()` once per function/loop** (directly fixing the 10–12 redundant `g_s1_bigint_active` reloads observed in our live `s1_v25` `arm64`/`riscv64` probe!), eliminates overflow checks when `ir_opt_int_range.zed` / `ir_opt_bigint_elim.zed` proves `[lo..hi]` fits in `i64`, and fuses `(a div d, a mod d)` into one `idivmod`!
- **Backend Simplifications**: Shrinks all four `lower_bigint.zed` files (1,728 LOC total) by ~60% (~1,050 LOC saved) — each backend only selects its ISA overflow test (`jo` on x64, `adds`/`b.vs` + `mul`/`smulh` on arm64, flagless `slt`/`mulh` on rv64, signed-bounds compare on wasm).

### P8. High-Half Multiply & Constant `divmod` Strength Reduction (`umulh`, `smulh`, `divmod_const`)
- **Signature**:
  - `umulh(a: i64, b: i64) -> i64`, `smulh(a: i64, b: i64) -> i64`
  - `divmod_const(a: i64, d: i64, signed: bool) -> (q: i64, r: i64)` (lowered in Low-ZIR via one shared Hacker's Delight pass into `smulh`/`umulh` + shifts + `sub`)
- **Effect Semantics**: Pure, total (`d != 0`, `d != -1` for `INT64_MIN` guarded), constant-time (`@cryptosafe`-safe!).
- **Low-ZIR Optimizations Unlocked**: Shared constant-divisor strength reduction (`ir_opt_const_divmod_sr.zed`) + CSE of shared `q` when both `div d` and `mod d` appear (fixing our live `s1_v25` `add_div` probe!).
- **Backend Simplifications**: Deletes ~1,550 LOC across `x64_magic_divmod64.zed` (494L), `arm64_magic_divmod64.zed` (491L), `rv64_magic_divmod64.zed` (496L), and `wasm_magic_divmod64.zed` (487L); each backend only lowers `umulh`/`smulh` (1 instruction on x64 `mul`/`imul`, arm64 `umulh`/`smulh`, rv64 `mulhu`/`mulh`; 32×32 schoolbook helper on wasm).

### P9. Bit-Manipulation & Saturating Arithmetic Ops (`rotl`, `rotr`, `bswap`, `clz`, `ctz`, `popcnt`, `sat_add`, `sat_sub`)
- **Signature**:
  - `rotl(x: i64, k: i64) -> i64`, `rotr(x: i64, k: i64) -> i64`, `bswap(x: i64) -> i64`
  - `clz(x: i64) -> i64`, `ctz(x: i64) -> i64`, `popcnt(x: i64) -> i64` (unifying `x64_full/ir.zed:43-45` and `arm64_full/ir_consts.zed:64`)
  - `sat_add(a: i64, b: i64, signed: bool) -> i64`, `sat_sub(a: i64, b: i64, signed: bool) -> i64`
- **Effect Semantics**: Pure, total, constant-time (`@cryptosafe` DOIT/DIT/Zkt whitelisted).
- **Low-ZIR Optimizations Unlocked**: Constant folding in `ir_opt_sccp.zed`, idiom recognition once in `ir_opt_v9_bitwise_idioms.zed` (instead of 4× in backends), algebraic identities (`rotl(rotl(x, a), b) -> rotl(x, a+b)`, `bswap(bswap(x)) -> x`).
- **Backend Simplifications**: Eliminates ~1,100 LOC of pattern-matching across `x64_bmi_bitops_lower.zed` (483L), `arm64_bitops_and_sret_lower.zed` (~200L), `rv64_zbb_bitops_and_sret.zed` (~200L), and `wasm_opt_bitops.zed` (270L).

### P10. Branchless `select` & Contracted/Strict `fma` (`select`, `fma_strict`, `fma_approx`)
- **Signature**:
  - `select(cond: i1, tval: T, fval: T) -> T` (already present as `#select`, promoted to canonical target of a single Low-ZIR if-conversion pass)
  - `fma_strict(a: f64|f32, b: f64|f32, c: f64|f32) -> f64|f32` (single IEEE-754 rounding)
  - `fma_approx(a: f64|f32, b: f64|f32, c: f64|f32) -> f64|f32` (emitted only under `@approx`)
- **Effect Semantics**: Pure; `select` is constant-time (`@cryptosafe`-required for secret conditions); splitting `fma_strict` vs `fma_approx` makes non-contracting IEEE-754 verification trivial in every backend.
- **Low-ZIR Optimizations Unlocked**: Single Low-ZIR if-conversion pass (`ir_opt_v11_cmov_ifconv_and_div.zed` + `ir_opt_v12_branchless_cmov_select.zed`), `select` folding, and dead-arm elimination.
- **Backend Simplifications**: Eliminates ~1,200 LOC of duplicated diamond-CFG if-conversion across `x64_full/if_convert.zed` (486L), `arm64_full/if_convert.zed` (489L), `riscv64_full/if_convert.zed` (500L), and `wasm_full/wasm_opt_select_cmov.zed` (244L); backends only map `select` -> `cmov`/`csel`/`czero`/`select`.

### P11. Portable 128-Bit / Scalable SIMD Vector Types & Ops (`vload`, `vstore`, `vsplat`, `vbinop`, `vfma`, `vshuffle`, `vhreduce`)
- **Signature** (adding `TY`: `#f32x4`, `#f64x2`, `#i32x4`, `#u8x16`):
  - `vload(base: ptr, align: u8) -> V`, `vstore(base: ptr, val: V, align: u8) -> void`
  - `vsplat(s: ElemTy) -> V`, `vextract(v: V, lane: u8) -> ElemTy`, `vinsert(v: V, s: ElemTy, lane: u8) -> V`
  - `vadd`/`vsub`/`vmul`/`vdiv`/`vxor`/`vmin`/`vmax(a: V, b: V) -> V`, `vfma(a: V, b: V, c: V, approx: bool) -> V`
  - `vshuffle(a: V, b: V, lanes: [u8; N]) -> V`, `vhreduce(op: #add|#min|#max, v: V, ordered: bool) -> ElemTy`
- **Effect Semantics**: Pure register ops (except `vload`/`vstore`); `ordered: true` enforces strict IEEE-754 left-to-right reduction (RVV `vfredosum.vs`, scalarized/ordered pairs on x64/arm64/wasm).
- **Low-ZIR Optimizations Unlocked**: Target-independent SLP (`ir_opt_slp_f64.zed`) and loop vectorization (`ir_opt_v12_avx2_fma_unroll4.zed` generalized to all 4 targets), vector LICM/CSE, load/store coalescing, and uniform `@approx` / `@cryptosafe` enforcement.
- **Backend Simplifications**: Removes direct machine-encoder imports from `stage1_driver/lower_simd_user.zed` (500L -> ~140L) and eliminates **~4,500–5,500 LOC** of duplicated loop-matching/autovec passes across `x64_avx2_*`, `arm64_neon_*`, `rv64_rvv_*`, and `wasm_simd128_*`; backends retain only ISA vector instruction selection and widening (`2×f32x4 -> ymm` on AVX2, `vsetvli` VLA on RVV).

### P12. Ordered Atomics & Memory Fences (`atomic_rmw`, `atomic_cas`, `atomic_fence`)
- **Signature**:
  - `atomic_rmw(op: #add|#sub|#and|#or|#xor|#xchg, ptr: ptr, val: i64, ord: MemOrd) -> i64`
  - `atomic_cas(ptr: ptr, expected: i64, desired: i64, succ_ord: MemOrd, fail_ord: MemOrd) -> (old: i64, ok: i1)`
  - `atomic_fence(ord: MemOrd) -> void` (`MemOrd = #relaxed | #acquire | #release | #acqRel | #seqCst`)
- **Effect Semantics**: Explicit happens-before synchronization barriers; prevents illegal LICM/store-sinking across `Acquire`/`Release`/`SeqCst` without overly constraining `#relaxed` counters.
- **Low-ZIR Optimizations Unlocked**: Eliminates redundant fences, enables safe LICM around `#relaxed` ops, and unifies `CasMode` (`old` + `ok` tuple lets DCE drop whichever output is unused!).
- **Backend Simplifications**: Eliminates 4 duplicated `CasMode` enums and bridges `x64_rt_lower_live.zed`, `arm64_rt_lower_live.zed`, `rv64_rt_lower_live.zed`, and `wasm_rt_lower_live.zed` through one canonical Low-ZIR opcode family (`lock cmpxchg` on x64, `casal`/`ldaxr`+`stlxr` on arm64, `amoswap`/`lr.d`+`sc.d`+`fence` on rv64, `i64.atomic.rmw.cmpxchg` on wasm).

### P13. M:N Park-on-Block Safepoints & Structured Tail/Multi-Return ABI (`park_safepoint`, `tail_call_verified`, `sret_call`, `multi_ret`)
- **Signature**:
  - `park_safepoint(wait_kind: u8, payload: i64) -> void` (zero emission in `#nonBlocking` functions)
  - `tail_call_verified(callee: SymId|ptr, args: [Val], is_self: bool) -> terminator` (guaranteed post-drop-verified in Low-ZIR)
  - `sret_call(callee: SymId, sret_slot: ptr, args: [Val]) -> void` & `multi_ret(v0: Val, v1: Val) -> terminator`
- **Effect Semantics**: `park_safepoint` acts as a GC/Perceus-safe suspension barrier; `tail_call_verified` guarantees zero pending post-call Perceus drops and compatible stack-arg frame contract.
- **Low-ZIR Optimizations Unlocked**: Unified TCO legality/drop-reordering in `ir_opt_loop_tco.zed` / `ir_opt_tail_rec_loop.zed`, unified `sret` elision (`ir_opt_sret_and_frame_arena.zed`) and 2-word register return (`ir_opt_multival_reg_ret.zed`).
- **Backend Simplifications**: Eliminates ~1,500 LOC of duplicated TCO legality & post-drop checks across `x64_tailcall_frame_reuse.zed` (497L), `arm64_opt_tail_shrink.zed` (496L), `rv64_zba_rvv_tco_opt.zed` (499L), and `wasm_opt_tail_call.zed` (497L); backends only emit `jmp`/`b`/`jal x0`/`return_call` and ABI register assignment (`rdi`/`x8`/`a0` for `sret`).

### P14. Unified ZABI v1 Descriptor & Target-Capabilities Table (Shared `zed/backend/zabi_v1/zabi_consts.zed`)
- **Signature**: Single-source `ZABI_V1_CONSTS` (`ZABI_HEADER_SIZE = 80`, `ZABI_V1_MAGIC = 0x5A414249`, `ZABI_PERCEUS_LAYOUT_HASH_V1`) + declarative `TargetAbiCaps` queried by Low-ZIR lowering instead of per-OS constant re-declaration.
- **Backend Simplifications**: Fixes the `ZABI_PERCEUS_LAYOUT_HASH` drift between `os_linux_plugin.zed:16` and `os_wasi_plugin.zed:15` and removes ~240 LOC of duplicated header/magic/ABI constants across the 4 `os_*_plugin.zed` files.

### Explicit Architecture Boundary: What Moves Up vs. What Must Stay Arch-Specific

| Moves Up into Unified Low-ZIR | Must Remain Arch-Specific in Each Backend |
|---|---|
| Unified SSA CFG, value types (`i8..i64`, `f32`, `f64`, `ptr`, `v128`), and target-neutral `CC` | Machine instruction encoding, VEX/REX/ModRM, A64 32-bit bitfields, RVC compression, Wasm LEB128 |
| Perceus RC elision (`UNIQ=1`, pair cancellation, UAF guard, UMP-1B), slab/arena escape | Physical register allocation, spill-slot layout, callee-saved masks, shrink-wrapping |
| `@dense` word geometry (`data_words`, `guard_words`), straddle invariants, bitfield offset math | ISA addressing modes (x64 SIB/LEA, arm64 `ldp`/`stp` & shifted-reg, rv64 `Zba` `sh*add`, wasm `memarg`) |
| Checked-int `g_s1_bigint_active` hoisting, range-based overflow/BCE elimination, Hacker's Delight magic constants | Flag-based vs flagless overflow tests (`jo`, `b.vs`, `slt`), `umulh`/`smulh` selection, `cmov`/`csel`/`czero` |
| Vectorization legality, `@approx` FMA gating, ordered reduction semantics, `@cryptosafe` taint | Vector width lowering (`ymm` 256-bit vs `xmm`/NEON/SIMD128 128-bit vs RVV `vsetvli` VLA), `vzeroupper` |
| TCO drop-before-jmp verification, `switch_tag` density planning, ZABI v1 layout constants | Calling-convention register assignment (SysV/Win64/AAPCS64/LP64D/Wasm stack), ELF64/Mach-O/COFF/Wasm relocs, branch relaxation |

---

## 3. Prioritized Migration Blueprint

Ranked by **(a) optimization unlock value**, **(b) code-size & runtime impact**, **(c) cross-backend LOC/bug-surface reduction**, and **(d) bootstrap safety**:

| Priority | Phase | Primitive(s) | (a) Opt Unlock | (b) Runtime / Size Impact | (c) LOC & Bug-Surface Reduction | (d) Bootstrap Safety |
|---:|---|---|---|---|---|---|
| **1** | **Phase 1 (Pre-`v0.9.1`)** | **P14** (ZABI single-source consts) + **P1/P2** pseudo-symbol fix (`-20..-23` collision) | Low | Prevents ABI hash mismatch | ~240 LOC; fixes 2 live silent bugs (`ZABI_PERCEUS_LAYOUT_HASH` drift & `-20..-23` collision) | **Trivial / Zero-risk** — pure constant/enum deduplication, bit-exact ELF output. |
| **2** | **Phase 1 (Pre-`v0.9.1`)** | **P7** (`bigint_is_active`, `iadd/sub/mul_ovf`, `idivmod_checked`) + **P8** (`umulh`/`smulh`, shared `divmod_const`) | **Very High** (hoists `g_s1_bigint_active`, fuses `div`+`mod`, unlocks range elim) | **-30–50% code size** on checked-int functions; removes 10+ global reloads/fn on arm64/rv64 | **~2,600 LOC** across 8 files (`lower_bigint.zed` ×4, `*_magic_divmod64.zed` ×4) | **High** — additive opcodes on `IrFunc`, easily A/B-tested against `s1_v25` RTG suite. |
| **3** | **Phase 1 (Pre-`v0.9.1`)** | **P1** (Perceus RC ops) + **P2** (Slab/frame-arena ops) | **Very High** (cross-target RC coalescing, FIP reuse, UMP-1B once) | Removes post-encode x64 byte patching; faster RC loops on arm64/rv64/wasm | **~2,800 LOC** (`ump_elide.zed` ×3, `x64_v11_inline_rc_farr.zed`, `arm64_opt_rc_inline`, `wasm_opt_bump_hoist`) | **High** — `arm64_full` already has `IR_OP[#rc_op]`; Stage1 Valgrind `0/0` + `ZED_RT_STRICT=1` guards soundness. |
| **4** | **Phase 1 (Pre-`v0.9.1`)** | **P4** (Typed array/field access + `f32`) + **P5** (`bounds_check`, `cold_trap_if`) | **High** (TBAA-clean array LICM/BCE across `[f32]`/`[u8]`/`@unboxed`) | Eliminates 7 raw-offset ABI tables; tighter hot loops via cold-stub regalloc | **~1,400 LOC** across `lower_arr_*`, `x64_cold_stubs`, `rv64/cold_stubs`, `fast_rem_bounds` | **High** — directly aligns with `FLAT_ARR_ABI` / `S1_ABI` layout invariants. |
| **5** | **Phase 1 (Pre-`v0.9.1`)** | **P9** (`rotl`/`rotr`/`bswap`/`sat_*`) + **P10** (unified `select`/if-conv & `fma_strict`/`fma_approx`) + **P6** (`switch_tag`) | **Medium-High** (constant folding, single if-conv & switch planner) | Branchless crypto/hash hot loops; uniform dense jump tables | **~3,200 LOC** across 11 files (`*_bitops*` ×4, `if_convert` ×4, `*_switch*` ×3) | **High** — pure intra-function rewrites with existing unit/fuzz parity tests. |
| **6** | **Phase 2 (Post-`v0.9.1`)** | **P3** (`@dense` `dense_get`/`dense_set`/`dense_word_count`) | **High** (const-idx `ubfx`/`bfi`, bulk word vectorization, guard-word verification) | Eliminates scalar shift/mask diamond bloat on `@dense` loops | **~2,000 LOC** across 5 `dense_word_lower.zed` files + 2 `stage1_driver` files | **Medium** — requires updating `lower_arr_dense*` + all 4 backend selectors together. |
| **7** | **Phase 2 (Post-`v0.9.1`)** | **Unified Low-ZIR Module** (retiring `arm64_full/ir.zed`, `lowzir_common.zed`, and `0..=51` bridge cap) + **P12** (Ordered Atomics) + **P13** (`park_safepoint`, `tail_call_verified`, `sret_call`) | **High** (single IR pipeline, Wave-0 `52..=69` bridged cleanly to all 4 targets) | Eliminates double-IR translation overhead in `arm64_bridge`/`riscv64_bridge` | **~3,500 LOC** across bridges, `*_rt_lower_live.zed` ×4, and 4× TCO passes | **Medium** — touches all 4 backend entrypoints; safest immediately after `v0.9.1` tag. |
| **8** | **Phase 2 (Post-`v0.9.1`)** | **P11** (Portable `v128` SIMD types & ops) | **Very High** (single SLP/loop vectorizer feeding AVX2, NEON, RVV, SIMD128) | 4×–8× numeric/DSP/ML throughput across all 4 ISAs from one vectorizer | **~5,000 LOC** across 17 SIMD backend files + `lower_simd_user.zed` | **Medium-Low** — requires vector regalloc bank in all 3 CPU regallocs; best staged post-`v0.9.1`. |
