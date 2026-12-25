# Cross-ISA Pure-Zed Backend Feature & Opcode Parity Audit (`x64_full` vs `arm64_full` vs `riscv64_full` vs `wasm_full`)

**Audit Date:** 2026-12-25 (audited at commit `93649c2e`, post-Wave O28–O30 / P0-3 fix)  
**Scope:** Rigorous, code-verified parity audit across all 4 primary pure-Zed backends in `/home/luke/Work/zed-impl`:
1. **`x64_full`**: `zed/backend/x64_full/` (93 non-test / 107 top-level `.zed` + 54 `tests/*.zed`)
2. **`arm64_full`**: `zed/backend/arm64_full/` (81 non-test / 92 top-level `.zed` + 33 `tests/*.zed`)
3. **`riscv64_full` + `mcu_full/rv64_*`**: `zed/backend/riscv64_full/` (1 non-test + 1 test) + `zed/backend/mcu_full/rv64_{isa,encode,linux_abi,regalloc,backend_test}.zed` (5 files)
4. **`wasm_full`**: `zed/backend/wasm_full/` (57 non-test / 61 top-level `.zed` + 22 `tests/*.zed`)

**Verification Toolchain:** `/tmp/stage2_latest` (`/tmp/stage2_v19`) + `/tmp/rt_shim_v14.o` + `/tmp/main_shim_p6.o` under both `ZED_RT_STRICT=0` and `ZED_RT_STRICT=1`.

**Grading Scale:**
- **`COMPLETE`**: Full production-wired implementation verified in source with matching semantics.
- **`PARTIAL`**: Wired and functional for a subset of ops/cases, or has known performance/coverage limitations.
- **`UNWIRED`**: Implemented and unit-tested in the backend directory, but **0 callers** from `lower.zed`/`pipeline.zed` (dead code in production compilation).
- **`BUGGY`**: Present in source, but contains a verified correctness, ABI, or trap-safety defect.
- **`MISSING`**: Absent from the backend's IR, encoder, and lowering pipeline.

---

## 0. Executive Summary Scorecard

| Audit Dimension | `x64_full` | `arm64_full` | `riscv64_full` + `mcu_full/rv64_*` | `wasm_full` |
|---|---|---|---|---|
| **Stage1 Driver Integration** | `COMPLETE` (`stage1_driver/compiler.zed:2`) | `MISSING` (incompatible `IrFunc`, `arm64_full/ir.zed:80`) | `MISSING` (no Low-ZIR lowerer or `EM_RISCV` linker) | `MISSING` (incompatible `ZirModule`, `wasm_full/lower_ir.zed:26`) |
| **1. Low-ZIR Opcode Coverage** | `PARTIAL` (52/52 core; lacks `u8`/`i32` mem, `fmin/max/abs/floor/ceil/round`, `switch` IR) | `PARTIAL` (51 ops; lacks unchecked `mod`, `cmp_ge`, `cmp_u*`, `fcmp_{le,gt,ge,ne}`, `f64`/`u8`/`i32` mem, `call_word`/`word_hi`, `rodata_addr`) | `MISSING` (RV64IM+CSR encoder only; 0 FP/D, 0 Zba/Zbb/C/A, 0 IR lowerer) | `PARTIAL` (stack IR; has `u8`/`i32`/`f64` mem & `rot`, lacks `f64_{eq,ne,ge,min,max,abs,floor,ceil,round,to/from_bits}`, `fma`, `wipe`, multi-value) |
| **2. Register Allocation & Liveness** | `PARTIAL` (9 GPR / 13 XMM; `extend_if_conv_live` `COMPLETE`; backedge PHI coalesce `UNWIRED`; `depth_w` caps at 3) | `PARTIAL` (17 GPR / 21 FP, wastes `x0..x7`/`d0..d7`; P0-3 `extend_if_conv_live` FIXED in `regalloc.zed:189`; 4× `x16/x17` scratch bounce; `arm64_opt_regalloc_31` `UNWIRED` + unsafe) | `BUGGY` (stub bump counter; **live ABI bug** saves `s0` while allocating `s1`; 0 FP regs; hard `< 2KB` frame cap `2032 B`) | `PARTIAL` (unlimited Wasm locals; `superopt_peephole` disabled on any checked-int fn; `wasm_opt_stack_tee` `UNWIRED`) |
| **3. BigInt & Perceus RC Fast Paths** | `COMPLETE` (12/12 checked ops, out-of-line `ColdStub` + whole-fn clone, inline `rc_dup`/`rc_drop`/`int_rc_guard`; 2-tuple & `.rodata` arr gaps in `stage1_driver`) | `PARTIAL` (7/12 checked ops, inline `BL` call-barrier + `x9/x10` clobber hazard; `IR_RC_OP` always calls `BL zed_rt_*`; `ump_elide` & `arm64_opt_i62_fast` `UNWIRED`) | `MISSING` (0 checked-int, 0 Perceus RC, 0 `.rodata` section) | `BUGGY` / `PARTIAL` (7/12 checked ops, `i64.div_s` per checked `mul`, disables `superopt` on checked fns, 0 inline Perceus RC; `ump_elide` & `wasm_opt_i62_inline` `UNWIRED`) |
| **4. Opt & Vectorization Wiring** | `COMPLETE` (most passes wired in `pipeline.zed`/`lower.zed`; 5 niche passes `UNWIRED`, 0-for-15 real AVX2 hits) | `UNWIRED` (**25 of 29 opt modules ORPHANED**, incl. **11/11 Wave O29 `arm64_opt_*`** + 14 pre-O29 passes!) | `UNWIRED` / `BUGGY` (`peephole_rvv.zed` `UNWIRED` + **CRITICAL branch corruption bug** omitting `blt`/`bltu`/`bgeu`/`jal`) | `UNWIRED` (**17 of 18 opt modules ORPHANED**, incl. **12/12 Wave O29 `wasm_opt_*`** + 5 pre-O29 passes!) |
| **5. Safety & `@cryptosafe` Parity** | `COMPLETE` (IR taint + `mop_verify` wired; DOIT + `cmov` + wipe; strict IEEE; guarded `idiv` `#101/#102`) | `PARTIAL` (IR taint + `MSR DIT` + `CSEL` + wipe + guarded `SDIV` `#101/#102`; `ct_verify`/`mop_verify` NOT called inside `lower.zed`) | `MISSING` (no CT verifier, no `Zkt` enforcement, no `div`/`rem` zero/overflow guards; RV64 `div` silently returns `-1`) | `BUGGY` / `PARTIAL` (`lower_validate` CT wired, `validate_ct` `UNWIRED`, **0 `wipe`/local scrub**, **unguarded `i64.div_s`/`rem_s` Wasm traps**!) |
| **6. Test Coverage & Strict Parity** | `COMPLETE` (54/54 `check` PASS; 4/4 sampled `main` PASS under `ZED_RT_STRICT=1`; `x64_full_self_check == 8011349`) | `PARTIAL` (33/33 `check` PASS; 15/15 `main` PASS under `ZED_RT_STRICT=1`, `arm64_core_self_check == 1111111680`; 0 QEMU/real-program E2E) | `PARTIAL` (2/2 unit tests PASS `ZED_RT_STRICT=1`; 0 QEMU/compiled-program tests) | `PARTIAL` (22/22 `check` PASS; 14/14 `main` PASS under `ZED_RT_STRICT=1`; 0 `wasmtime` E2E through `stage1_driver`) |

---

## 1. Low-ZIR Opcode Coverage Matrix

**Architectural Blocker (Cross-ISA IR Divergence):** All 4 backends currently define **four mutually incompatible IRs**:
- `x64_full/ir.zed:246` (`IrFunc`: SSA CFG, 52 opcodes `0..=51`, `IR_INT_CHECKED` in `imm`)
- `arm64_full/ir.zed:80` + `ir_consts.zed:8-58` (`IrFunc`: SSA CFG with separate `fparam`, `edge_start`/`edge_len`, `switch_targets`, 51 opcodes `0..=50`)
- `wasm_full/lower_ir.zed:26, 160-258` (`ZirModule`/`ZirFunc`: stack-machine structured IR with 83 opcodes `1..=97`)
- `riscv64_full/peephole_rvv.zed:29-44, 65-77` (`RvIrFunc`: 14-opcode stub for RVV loop matching only; `mcu_full/rv64_*.zed` has no IR at all)

### 1.1 Exhaustive Opcode Parity Table (All 52 `x64_full/ir.zed` Opcodes + Extended Cross-ISA Ops)

| Category | Opcode / Feature | `x64_full` | `arm64_full` | `riscv64_full` + `mcu_full/rv64_*` | `wasm_full` |
|---|---|---|---|---|---|
| **Constants & Params** | `#const_i64` (0) | `COMPLETE` (`lower.zed:171`, `lower_ops.zed:177`) | `COMPLETE` (`lower_ctrl.zed:96` `MOVZ/MOVK/MOVN`) | `MISSING` (encoder has `lui`/`addi`, no IR) | `COMPLETE` (`lower_ir.zed:162`, `lower_ops.zed:215`) |
| | `#const_f64` (1) | `COMPLETE` (`x64_fp_lower.zed:346`; `xorpd` for `0.0`, else `movabs`+`movq`) | `COMPLETE` (`lower_ctrl.zed:98` `mov_imm64`+`fmov_dx`) | `MISSING` (no RV64D FP ops) | `COMPLETE` (`lower_ir.zed:163`, `lower_ops.zed:220`) |
| | `#param` (2) | `COMPLETE` (`lower_abi.zed:63-95`, GPR+XMM+stack) | `COMPLETE` (`#param`+`#fparam`, `lower_ctrl.zed:52-77`) | `MISSING` (ABI regs in `rv64_isa.zed:84` only) | `COMPLETE` (`ZirFunc.param_types`, `lower.zed:46`) |
| | `#block_param` (3) | `COMPLETE` (`ir_validate.zed:104`, `par_copy.zed`) | `COMPLETE` (`ir_consts.zed:14`, `phi_moves.zed`) | `MISSING` (only `RV_IR_OP[#block_param]` in RVV matcher) | `COMPLETE` (structured locals + block results, `lower_ops.zed:137`) |
| **Integer ALU** | `#add` (4) | `COMPLETE` (`lower_ops_direct.zed:309`) | `COMPLETE` (`lower_alu.zed:20, 68`) | `PARTIAL` (`#add`/`#addi` encoded in `rv64_encode.zed:108`, no IR) | `COMPLETE` (`#i64Add`, `#i32Add`, `lower_ir.zed:170,188`) |
| | `#sub` (5) | `COMPLETE` (`lower_ops_direct.zed:309`) | `COMPLETE` (`lower_alu.zed:21, 68`) | `PARTIAL` (`#sub` encoded, no IR) | `COMPLETE` (`#i64Sub`, `#i32Sub`, `lower_ir.zed:171,189`) |
| | `#mul` (6) | `COMPLETE` (`lower_ops_direct.zed:309`) | `COMPLETE` (`lower_alu.zed:65`) | `PARTIAL` (`#mul`/`#mulh*` encoded, no IR) | `COMPLETE` (`#i64Mul`, `#i32Mul`, `lower_ir.zed:172,190`) |
| | `#and` (9) / `#or` (10) / `#xor` (11) | `COMPLETE` (`lower_ops_direct.zed:309`) | `COMPLETE` (`lower_alu.zed:22-24`) | `PARTIAL` (`#and`/`#or`/`#xor`+imm encoded, no IR) | `COMPLETE` (`#i64And/Or/Xor`, `#i32And/Or`, **lacks `#i32Xor`** in `ZIR_OP`) |
| | `#neg` (12) | `COMPLETE` (`lower_ops_direct.zed:418`) | `COMPLETE` (`lower_alu.zed:55`) | `PARTIAL` (`sub rd, x0, rs` encodable, no IR) | `PARTIAL` (`lower_ops.zed:239`: emits `i64.const -1; i64.mul` instead of `0 - x`!) |
| **Div / Mod** | `#div` (7) | `COMPLETE` (`lower_ops_direct.zed:428`, guarded `cqo; idiv`) | `COMPLETE` (`#sdiv`, `lower_alu.zed:64`, 8-word `CCMP` guarded `SDIV`) | `PARTIAL` (`#div`/`#divu` encoded, **0 trap guards**, no IR) | `BUGGY` (`#i64DivS`, `lower_ops.zed:240`: **unguarded Wasm trap** on `/0` & `MIN/-1`!) |
| | `#mod` (8) | `COMPLETE` (`lower_ops_direct.zed:428`, guarded `idiv` -> `rdx`) | `MISSING` (**no unchecked `#mod` opcode**; `IR_OP[#sdiv]` only supports `mod` when `imm == 2` checked!) | `PARTIAL` (`#rem`/`#remu` encoded, **0 trap guards**, no IR) | `BUGGY` (`#i64RemS`, `lower_ops.zed:240`: **unguarded Wasm trap** on `/0`!) |
| **Shifts** | `#shl` (13) / `#sar` (14) / `#shr` (15) | `COMPLETE` (`lower_ops_direct.zed:352`) | `COMPLETE` (`lslv`/`asrv`/`lsrv`, `lower_alu.zed:25-27`) | `PARTIAL` (`sll`/`srl`/`sra` + imm encoded, no IR) | `COMPLETE` (`#i64Shl/ShrS/ShrU`, `#i32Shl/ShrU`, **lacks `#i32ShrS`** in `ZIR_OP`) |
| **Checked BigInt Ops** | Checked `add/sub/mul/neg` | `COMPLETE` (`lower_bigint.zed:67-80`, out-of-line `ColdStub` + fn clone) | `PARTIAL` (`lower_bigint.zed:215-279`, inline `BL` + `x9/x10` clobber) | `MISSING` | `BUGGY` / `PARTIAL` (`lower_bigint.zed:119-196`: 24-op inline `if/else`, **`i64.div_s` on every `mul`**) |
| | Checked `div/mod` | `COMPLETE` (`lower_bigint.zed:171-202`, `MIN/-1` -> slow, `/0` -> `#101`) | `COMPLETE` (`lower_bigint.zed:284-340`, `MIN/-1` -> slow, `/0` -> `BRK #101`) | `MISSING` | `BUGGY` (`lower_bigint.zed:159-169`: promotes `MIN/-1`, **leaves `/0` unguarded Wasm trap**) |
| | Checked `cmp` | `COMPLETE` (`lower_bigint.zed:429-486`, fused `cmp+br_if` cold stub) | `PARTIAL` (`lower_bigint.zed:343-359`, inline `BL`, lacks `cmp_ge`) | `MISSING` | `PARTIAL` (`lower_bigint.zed:199-208`, inline `if/else` + `call`) |
| | Checked `and/or/xor/shl/sar` | `COMPLETE` (`lower_bigint.zed:72-79, 250-353`) | `MISSING` (`ir_consts.zed:124-135` omits all 5 bitwise/shift checked ops!) | `MISSING` | `MISSING` (`lower_bigint.zed:44-45` omits all 5 bitwise/shift checked ops!) |
| **Bitmanip & Rotate** | `#popcnt` (27) | `COMPLETE` (`lower_ops_direct.zed:422`, gated `FEAT[#popcnt]`) | `COMPLETE` (`IR_INTRIN_ID[#popcnt]` -> NEON `CNT+ADDV+UMOV`, `lower_alu.zed:124`) | `MISSING` (no `Zbb` `cpop` in `rv64_isa.zed`) | `COMPLETE` (`#i64Popcnt`, `lower_ir.zed:253`) |
| | `#lzcnt` (28) / `#tzcnt` (29) | `COMPLETE` (`lower_ops_direct.zed:422`, gated `lzcnt`/`bmi1`) | `COMPLETE` (`IR_INTRIN_ID[#clz]`/`#ctz` -> `CLZ`/`RBIT+CLZ`, `lower_alu.zed:129-135`) | `MISSING` (no `Zbb` `clz`/`ctz`) | `COMPLETE` (`#i64Clz`/`#i64Ctz`, `lower_ir.zed:251-252`) |
| | `rotl` / `rotr` (64 & 32-bit) | `PARTIAL` (no `IR` op; pattern-matched in `clever_opt` -> `rorx`/shifts at `lower_ops.zed:212-265`) | `PARTIAL` (no `IR` op; 64-bit `EXTR` in `superopt_peephole.zed:201`, 32-bit in `UNWIRED` `arm64_opt_bitfield.zed`) | `MISSING` (no `Zbb` `rol`/`ror`) | `PARTIAL` (`#i64Rotl`/`#i64Rotr` in `lower_ir.zed:254-255`, **no `i32.rotl`/`rotr`**; `wasm_opt_bitops` `UNWIRED`) |
| **Scalar `f64` ALU** | `#fadd` (18) / `#fsub` (19) / `#fmul` (20) / `#fdiv` (21) | `COMPLETE` (`x64_fp_lower.zed:445-498`, SSE2 2-op; no VEX 3-op scalar!) | `COMPLETE` (`lower_alu.zed:78-92`) | `MISSING` (0 RV64D ops in `rv64_isa.zed`; RVV `vfadd.vv`/`vfmul` only in `UNWIRED` `peephole_rvv.zed`) | `COMPLETE` (`#f64Add/Sub/Mul/Div`, `lower_ir.zed:203-206`) |
| | `#fsqrt` (22) | `COMPLETE` (`sqrtsd`, `x64_fp_lower.zed:447`) | `COMPLETE` (`fsqrt_d`, `lower_alu.zed:93`) | `MISSING` | `COMPLETE` (`#f64Sqrt`, `lower_ir.zed:207`) |
| | `#fma` (26) | `COMPLETE` (`vfmadd213sd` or `fma_f64` call fallback, `x64_v3_fastrem_clever_ext2.zed:352-391`) | `COMPLETE` (`#fmadd` -> `fmadd_d`, `lower_alu.zed:96`) | `UNWIRED` (RVV `vfmacc` in `peephole_rvv.zed:327`, no scalar `fmadd.d`) | `MISSING` (no Wasm core FMA; no `fma` op in `ZIR_OP`) |
| | `fmin` / `fmax` | `MISSING` (no `IR` op; lowered to `s1_f64_min`/`max` C calls) | `MISSING` (no `IR_OP` for `fmin`/`fmax`) | `MISSING` | `MISSING` (`consts.zed` omits `f64.min`/`f64.max`) |
| | `fabs` | `MISSING` (no `IR` op; lowered via bitmask/C call) | `COMPLETE` (`IR_OP[#fabs]` -> `fabs_d`, `lower_alu.zed:93`) | `MISSING` | `MISSING` (`consts.zed` omits `f64.abs` `0x99`) |
| | `floor` / `ceil` / `round` | `MISSING` (no `IR` op; no `roundsd` in `inst.zed`; calls `rt_shim.c`) | `MISSING` (no `frintm`/`frintp`/`frintn` in `ir_consts.zed` or `consts.zed`) | `MISSING` | `MISSING` (`consts.zed` omits `f64.floor/ceil/nearest`) |
| **FP Conversions & Bitcasts** | `#i2f` (24) / `#f2i` (25) | `COMPLETE` (`cvtsi2sd`/`cvttsd2si`, `x64_fp_lower.zed:451-458`) | `COMPLETE` (`#itof` `scvtf_dx` / `#ftoi` `fcvtzs_xd`, `lower_alu.zed:111-118`) | `MISSING` | `PARTIAL` (`#f64ConvertI64S`/`#i64TruncF64S`; **`i64.trunc_f64_s` traps on NaN/OOB**, lacks `trunc_sat`) |
| | `#f64_to_bits` (48) / `#f64_from_bits` (49) | `COMPLETE` (`movq`, `lower_ops.zed:78-92`) | `COMPLETE` (`#bitcast_f2i` `fmov_xd` / `#bitcast_i2f` `fmov_dx`, `lower_alu.zed:111-118`) | `MISSING` (no `fmv.x.d`/`fmv.d.x`) | `MISSING` (**no `i64.reinterpret_f64` / `f64.reinterpret_i64` in `ZIR_OP` or `consts.zed`!**) |
| **Comparisons & Select** | `#cmp` (16) | `COMPLETE` (all 16 signed+unsigned `CC`, `lower_ops_direct.zed:443`) | `PARTIAL` (`cmp_eq/ne/lt/le/gt` only; **missing `cmp_ge` & all unsigned `cmp_u*`**, `ir_consts.zed:26-30`) | `PARTIAL` (`slt`/`sltu`/`slti`/`sltiu` encoded, no IR) | `PARTIAL` (`i64Eqz/Eq/Ne/LtS/GtS/LeS/GeS`; **missing unsigned `i64LtU/GtU/LeU/GeU`** in `ZIR_OP`) |
| | `#fcmp` (23) | `COMPLETE` (NaN-safe `ucomisd` for all `CC`, `x64_fp_lower.zed:414-441`) | `PARTIAL` (`fcmp_lt` (`MI`) & `fcmp_eq` (`EQ`) only; **missing `le/gt/ge/ne`**, `lower_alu.zed:104`) | `MISSING` | `PARTIAL` (`f64Lt`/`Le`/`Gt` only; **missing `f64Eq`/`f64Ne`/`f64Ge`** in `ZIR_OP`, `lower_ir.zed:208-210`) |
| | `#select` (17) | `COMPLETE` (`cmovcc`, `lower_ops_direct.zed:377`; GPR-only in `if_convert.zed:94`) | `COMPLETE` (`csel`, `lower_alu.zed:57`; GPR-only in `if_convert.zed:110`) | `MISSING` (no `czero` / branchless select in IR) | `COMPLETE` (`#select`, `lower_ops.zed:227`, polymorphic value type in `lower_validate.zed:243`) |
| **Memory Load/Store** | `#load_i64` (30) / `#store_i64` (31) | `COMPLETE` (`lower_ops.zed:116-162`, base+disp32 + `load_sib`) | `COMPLETE` (`#load_off`/`#store_off` 8B-aligned `0..32760`, `#load_idx` `LSL #3`; **missing `#store_idx`**, `lower_ctrl.zed:107-125`) | `PARTIAL` (`ld`/`sd` encoded, no IR) | `COMPLETE` (`#i64Load`/`#i64Store` + `u32` offset, `lower_ops.zed:110`) |
| | `#load_f64` (50) / `#store_f64` (51) | `COMPLETE` (`movsd_load`/`store`, `lower_ops.zed:93-112`, no SIB!) | `MISSING` (**`load_off`/`store_off`/`load_idx` are GPR-only** at `lower_ctrl.zed:107-125`; `ldr_d_uoff` only used for spills/`rodata_load`!) | `MISSING` (no `fld`/`fsd`) | `COMPLETE` (`#f64Load`/`#f64Store`, `lower_ops.zed:110`) |
| | `load_u8` / `store_u8` / `load_i32` / `store_i32` | `MISSING` (not in `IR` or `OP`; byte/32-bit loads emulated via `load_i64` + shift/mask or C calls) | `MISSING` (not in `IR_OP` or `A64_OP`; zero `LDRB`/`STRB`/`LDRW`/`STRW`) | `PARTIAL` (`lb/lbu/lh/lhu/lw/lwu/sb/sh/sw` encoded in `rv64_isa.zed:160`, no IR) | `COMPLETE` (`#i32Load`/`#i32Store`/`#i32Load8U`/`#i32Store8` in `ZIR_OP`, `lower_ir.zed:232-235`) |
| **`.rodata` & Symbols** | `#rodata_addr` (32) / `#rodata_f64` (33) / `#rodata_lut_load` (34) | `COMPLETE` (`x64_v3_fastrem_clever_ext2.zed:250-264`, RIP-rel `lea`/`movsd`/`load_sib`) | `PARTIAL` (`#rodata_load` loads 64-bit word/`f64` via `ADRP+ADD+LDR`, `lower_step.zed:56`; **no `#rodata_addr` pointer op**, no `#rodata_lut_load`) | `MISSING` (no `.rodata` section in `rv64_linux_abi.zed`) | `PARTIAL` (`ZirModule.data_bytes` placed at mem offset 0, `lower.zed:266`; no symbol relocation table) |
| | `#sym_addr_abs64` (35) / `#sym_addr_pc32` (36) | `COMPLETE` (`x64_v3_fastrem_clever_ext2.zed:265-279`) | `MISSING` (no address-of-function-symbol IR op for closures/fn pointers!) | `MISSING` | `MISSING` (no `ref.func` in `ZIR_OP` despite `WASM_OP[#refFunc]` in `consts.zed:174`) |
| **Calls & Returns** | `#call` (37) / `#call_indirect` (38) | `COMPLETE` (`x64_cold_stubs.zed:157-227`, SysV GPR+XMM+stack) | `COMPLETE` (`lower_step.zed:96-143`, AAPCS64 `x0..x7`/`d0..d7`+stack) | `MISSING` (`jal`/`jalr` encoded, no IR) | `COMPLETE` (`#call`/`#callIndirect` + funcref table, `lower_ops.zed:144-150`, `lower.zed:233`) |
| | `#call_word` (39) / `#word_hi` (40) / `#ret_word` (45) | `COMPLETE` (`rax:rdx` 16B `Word`, `x64_v3_fastrem_clever_ext2.zed:282-322`) | `PARTIAL` (**`#make_word_pair` + `emit_ret_inst` returns `x0:x1`, `lower_ctrl.zed:135`; MISSING `#call_word`/`#word_hi` caller capture of `x1`!**) | `MISSING` | `MISSING` (**single-value return only** in `lower.zed:52`; no multi-value `(i64, i64)`!) |
| | `#tail_call` (46) / `#tail_call_indirect` (47) | `COMPLETE` (direct `jmp rel32`, self-tail `jmp blk0`, indirect `jmp r11`, `x64_v3_fastrem_clever_ext2.zed:292-338`) | `COMPLETE` (`B26` / `BR x16` after epilogue, `lower_step.zed:146-184`; `arm64_opt_tail_shrink` `UNWIRED`) | `MISSING` | `PARTIAL` (`#returnCall` `0x12` `COMPLETE`, `lower_ops.zed:144`; **missing `#returnCallIndirect`** in `ZIR_OP`; `wasm_opt_tail_call` `UNWIRED`) |
| **Control Flow & Safety** | `#wipe` (41) | `COMPLETE` (`xor_rr`/`xorpd`/`store_zero_mem` + scrub `r10/r11`, `x64_v3_fastrem_clever_ext2.zed:204-213`) | `COMPLETE` (`eor`/`fmov_dx zr`/`str_uoff zr` + scrub `x16/x17`, `lower_ctrl.zed:34-49`) | `MISSING` | `MISSING` (**no `wipe` op in `ZIR_OP` and 0 secret-local scrubbing on exit!**) |
| | `#jmp` (42) / `#br_if` (43) / `#ret` (44) | `COMPLETE` (`lower.zed:136-152`, fused `cmp+br_if` + fallthrough elision) | `PARTIAL` (`lower_step.zed:209-258`: **7-insn `cbz+b+b` trampolines**, zero `cmp+b.cond` fusion, zero `b PC+4` elision!) | `PARTIAL` (`beq..bgeu`/`jal`/`jalr` encoded; no IR) | `COMPLETE` (`#block`/`#loop`/`#if`/`#else`/`#end`/`#br`/`#brIf`/`#return`, `lower_ops.zed:137-143`) |
| | `switch` (jump table) | `PARTIAL` (no `IR_SWITCH` op; `x64_switch_opt.zed` rewrites `K>=4` chains to `O(log K)` binary-search trees, **no `.rodata` jump table** despite `OP[#jmp_reg]`) | `COMPLETE` (`IR_OP[#switch]` emits `.rodata` offset table + `ADR` + `LDR [x17,x16,LSL #3]` + `BR`, `lower_step.zed:261-312`; `arm64_opt_switch_tbl` `UNWIRED`) | `MISSING` | `COMPLETE` (`#brTable` `0x0E`, `lower_ops.zed:151-166`; `wasm_opt_br_table` `UNWIRED`) |

---

## 2. Register Allocation & Liveness Parity

| Feature | `x64_full` | `arm64_full` | `riscv64_full` + `mcu_full/rv64_*` | `wasm_full` |
|---|---|---|---|---|
| **GPR Pool Size** | `PARTIAL`: **9 GPRs** (`rbx, r12..r15` callee + `rdi, rsi, r8, r9` caller; locks out `rax, rcx, rdx, r10, r11` permanently; `regalloc.zed:26-29`, `x64_abi_consts.zed:30-32`) | `PARTIAL`: **17 GPRs** (`x19..x28` callee + `x9..x15` caller; **wastes `x0..x7`** even in leaf loops; reserves `x8, x16, x17`; `regalloc.zed:28-33`, `ir_consts.zed:67`). Wave O29 `arm64_opt_regalloc_31.zed` (29 GPRs) is **`UNWIRED`** and **unsafe to wire as-is** (allocates `x8, x16, x17, x18` colliding with hardcoded scratch regs in `lower_ops.zed` + macOS `x18` ABI!). | `BUGGY`: **26 GPRs** in stub linear counter (`t0..t6, a0..a7, s1..s11`, `rv64_regalloc.zed:38-50`), **zero liveness analysis**, **zero interference graph / interval expiry**! | `COMPLETE` (N/A): Virtual stack + up to `65,536` typed locals (`consts.zed:196`). |
| **FPR Pool Size** | `COMPLETE`: **13 XMMs** (`xmm0..xmm12`; `xmm13` FMA scratch, `xmm14..15` scratch; `x64_abi_consts.zed:11-13, 33`) | `PARTIAL`: **21 D-regs** (`d8..d15` callee + `d16..d28` caller; **wastes `d0..d7`**; reserves `d29..d31`; `regalloc.zed:35-38`). `arm64_opt_regalloc_31` (32 D-regs) `UNWIRED` & collides with `d29..d31` scratch! | `MISSING`: **0 FPRs** (`f0..f31` unmodeled in `rv64_isa.zed` / `rv64_regalloc.zed`). | `COMPLETE` (N/A): Typed `f64` locals. |
| **Caller- vs Callee-Saved** | `COMPLETE`: Splits callee/caller by `crosses_call`, skips cold stubs/inline RC (`liveness.zed:366-388`, `regalloc.zed:232-254`). | `PARTIAL`: Splits by `call_pfx` (`regalloc.zed:102-104, 454-455`), **but treats every checked-int op as a full ABI call barrier**, evicting all caller-saved regs in arithmetic loops! | `BUGGY`: **LIVE ABI CORRUPTION BUG** (`rv64_regalloc.zed:47-54, 175`): `rv64_alloc_pool_reg(15)` allocates **`s1`** and increments `used_callee_saved = 1`, while `rv64_callee_saved_reg(0)` saves **`s0`**, leaving **`s1` unsaved and clobbered**! Also zero call-crossing awareness. | `COMPLETE` (N/A): Wasm callee locals are private per activation. |
| **Backedge PHI Coalescing** | `UNWIRED` / `PARTIAL`: `regalloc.zed:7, 381` wires **`compute_fwd_phi_hints` only**; **`compute_phi_coalesce_hints` (`copy_coalesce.zed:397-424`, loop backedge coalescing) has 0 production callers!** | `MISSING`: Zero PHI coalescing hints in `regalloc.zed` or `arm64_opt_regalloc_31.zed`. | `MISSING` | `UNWIRED`: `wasm_opt_stack_tee.zed` (single-use local forwarding + `local.tee` + dead-local compaction) is `UNWIRED`. |
| **Loop-Depth Weighting** | `PARTIAL`: `regalloc.zed:105` `depth_w(d)` = `1/10/100/1000`, **caps at depth 3** (`depth 3 == depth 4`), starving 4-deep nested inner loops. | `UNWIRED`: `regalloc.zed` has **zero spill priorities/eviction** (first-come linear scan); `arm64_opt_regalloc_31_helpers.zed:74` (`8^clamp(d,0..5)`) is `UNWIRED`. | `MISSING` | `UNWIRED`: `wasm_opt_loop_licm.zed` is `UNWIRED`. |
| **`extend_if_conv_live` (P0-3)** | `COMPLETE`: `liveness.zed:207-244` extends `cmp_lhs/rhs`, `then_x/y`, `else_x/y`, and arm reads across convertible `CMOV` diamonds. | `COMPLETE` (in `regalloc.zed:189-230`, landed in commit `93649c2e`, verified by `p0_arm64_ifconv_csel_rtg_tests.zed` PASS under `ZED_RT_STRICT=1`). **HAZARD:** `UNWIRED` `arm64_opt_regalloc_31_helpers.zed` has **0 `extend_if_conv_live`** — wiring it would **re-introduce P0-3**! | `MISSING` | `COMPLETE` (N/A for core `select`; `wasm_opt_select_cmov.zed` is `UNWIRED`). |
| **Spill/Reload & Remat** | `PARTIAL`: `O(log S)` min-heap spill reuse (`regalloc.zed:94-100`) + `fits_i32` remat (`lower_ops_direct.zed:63-87`), **but `imm_only` blocked on `IR_INT_CHECKED` (`regalloc.zed:117-120`)** and non-zero `f64` constants spill instead of `.rodata` RIP-rel loads. | `PARTIAL`: `O(1)` spill-slot reuse (`regalloc.zed:418-431`), **zero constant rematerialization** (`MOVZ`/`MOVN` constants spill to `[sp+off]` under pressure). | `PARTIAL`: Bump spill slots only (`rv64_regalloc.zed:124`), zero reuse, zero remat. | `UNWIRED`: `wasm_opt_const_prop.zed` is `UNWIRED`. |
| **Large Stack Frames (`> 2KB` / `> 4KB`)** | `COMPLETE`: `lower_abi.zed:33-44` (`emit_stack_alloc_probed`) emits 4 KiB guard-page probe loop (`sub rsp, 4096; mov r11, [rsp]`) and handles up to 2 GiB (`fits_i32`, `lower.zed:410`). | `PARTIAL`: `lower_ops.zed:52-75, 110-150` switches from `stp_pre` (`<= 504 B`) to 24-bit `emit_sp_adjust` (`<= 16 MiB`), **but NO 4 KiB stack probes**, and `ldr_uoff`/`str_uoff` **hard-fail above `32,760 B`** (`encode.zed:378`, `imm / 8 <= 4095`). | `BUGGY` / `PARTIAL`: Hard `#frameTooLarge` failure above **`2032 B` (`< 2 KB`)** (`rv64_regalloc.zed:31, 95, 150`) because prologue/spills only use 12-bit signed `addi`/`sd`/`ld`! | `PARTIAL`: Wasm locals unbounded up to 65,536; linear memory defaults to `max_pg = 16` (1 MiB) unless `mem_pages > 16` (`lower.zed:240-241`). |
| **Scratch-Register Bouncing** | `PARTIAL`: Direct physical-reg ALU/FP in `lower_ops_direct.zed` & `x64_fp_lower.zed`, but legacy 2-op SSE2 still forces `movsd` copies (`x64_fp_lower.zed:458-498`). | `BUGGY` / `PARTIAL` (severe perf bug): **100% of ALU, FP, mem, and intrinsic ops bounce through `x16`/`x17`/`x8` and `d29..d31`** (`lower_ops.zed:279-310`, `lower_alu.zed`, `lower_ctrl.zed:96-125`) — emitting 4 insns (`mov x16; mov x17; op; mov xD`) for every 1-insn op (**6.33× loop bloat**)! | `MISSING` (no lowerer) | `PARTIAL`: `lower_bigint.zed:119-208` bounces every checked op through 3 scratch locals (`sa/sb/sr`); `lower.zed:79` disables `superopt_peephole`'s `local.tee` fusion on any checked-int function! |

---

## 3. BigInt & Perceus RC Fast Paths Parity

| Feature | `x64_full` | `arm64_full` | `riscv64_full` + `mcu_full/rv64_*` | `wasm_full` |
|---|---|---|---|---|
| **Inline Checked-Int Overflow + Out-of-Line Cold Slow Paths (No ABI Clobber)** | `COMPLETE` (with 2 caveats): `x64_cold_stubs.zed:314-489` emits hot `OF=1` branch to out-of-line `ColdStub` saving **only live caller-saved regs** (`collect_cold_save_regs_at`); `lower.zed:415-451` emits whole-fn `g_s1_bigint_active == 0` fast/slow clone. *Caveats:* (1) checked `div`/`mod` stay inline call barriers (`liveness.zed:370`); (2) fast-to-slow clone transition is one-way (`x64_v3_fastrem_clever_ext.zed:205`). | `PARTIAL`: `lower_bigint.zed:173-384` checks `ADRP+ADD+LDR+CBNZ g_s1_bigint_active` and `ADDS/SUBS B.VS` / `MUL+SMULH+ASRV+CMP B.NE` **inline**, with **inline `BL s1_int_*_slow`** (no out-of-line cold stubs!). Forces `regalloc.zed:102-104` to treat every checked op as a full ABI call barrier. **Hazard:** `MUL`/`MOD` hardcode `x9`/`x10` (`lower_bigint.zed:48-49, 242, 327`), which will clobber caller-saved regs if the call barrier is ever lifted! Wave O29 `arm64_opt_i62_fast.zed` is `UNWIRED`. | `MISSING` (0 BigInt support) | `BUGGY` / `PARTIAL`: `lower_bigint.zed:119-228` inlines 24-op nested `if/else` for `add`/`sub` and executes **`i64.div_s` (`(a*b)/a != b`) on EVERY checked `i64.mul`** (`:171-196`); `lower.zed:79` **disables `superopt_zir_func` completely** whenever any checked op exists in a function! Wave O29 `wasm_opt_i62_inline.zed` is `UNWIRED`. |
| **Inline Perceus `rc == 1` Fast Paths & Flat-Array Header/Bounds Checks** | `COMPLETE`: `x64_cold_stubs.zed:95-210` lowers `IR_RC_DUP_INLINE` (call-free `add [p-16], 1; je immortal`), `IR_RC_DROP_INLINE` (`cmp [p-16], 1; jbe cold_stub`), `IR_INT_RC_GUARD`, and `IR_COLD_CALL`; `ump_elide.zed` wired at `pipeline_opt_stages.zed:138`. `stage1_driver/lower_arr_fast.zed` emits inline flat-array `rc == 1` & `meta & 0x4000` checks. | `UNWIRED` / `PARTIAL`: `lower_step.zed:106-143` lowers every `IR_RC_OP` to a full `BL zed_rt_rc_{inc,dec,alloc,closure_new}` call (zero inline `rc == 1` fast path!). `arm64_full/ump_elide.zed` (358 LOC) and `fast_rem_bounds.zed` are **`UNWIRED`**. | `MISSING` | `UNWIRED` / `MISSING`: `wasm_full/lower.zed` has zero inline Perceus `rc == 1` or flat-array fast paths (relies on WasmGC or raw memory); `wasm_full/ump_elide.zed` (372 LOC) & `wasm_opt_bump_hoist.zed` are **`UNWIRED`**. Meanwhile production `zedc --target wasm32-wasi` still uses boxed bump-only `s3_core/wasm_wat_core.zed` (causes 4 GiB OOM crashes!). |
| **2-Tuple & 2-Field Struct Register Returns** | `PARTIAL`: Backend `IR_RET_WORD` + `IR_CALL_WORD` + `IR_WORD_HI` (`rax:rdx`) is `COMPLETE` (`x64_v3_fastrem_clever_ext2.zed:282-322`), wired for 2-field scalarized structs & tagged unions (`stage1_driver/lower_ret.zed:133-155`), **but 2-tuples still heap-box** (`lower_ret.zed:191-194`). | `PARTIAL`: Callee return `IR_OP[#make_word_pair]` -> `x0:x1` works (`lower_ctrl.zed:135-147`), **but caller-side capture of `x1` is `MISSING`** (`step_call` at `lower_step.zed:124-129` only stores `x0`; no `call_word`/`word_hi` op!). | `MISSING` (no lowerer; C LP64D ABI verified to use `a0:a1` in `rt_shim.o`). | `MISSING`: `encode_zir_func_type` (`lower.zed:52`) hardcodes 0 or 1 result — **zero Wasm multi-value `(i64, i64)` return support**! |
| **Static `.rodata` Immortal Arrays** | `PARTIAL`: Backend `IR_RODATA_ADDR` + `IR_RODATA_LUT_LOAD` + `.rodata` section is `COMPLETE` (`elf64.zed`); `stage1_driver/rodata.zed` emits immortal `.rodata` `S1Str` strings, **but constant `[int]`/`[f64]` arrays still use lazy `s1_const_cache_get`/`put`** (`lower_ret.zed:53-74`) instead of immortal `.rodata` `S1Arr`. | `PARTIAL`: `.rodata`/`__const` section emits raw `rodata_words` + jump tables (`obj_emit.zed:143`, `lower_ctrl.zed:232`), **but lacks `IR_RODATA_ADDR` pointer-load op** needed to hand an immortal `S1Arr*`/`S1Str*` pointer to runtime/user code. | `MISSING`: `rv64_linux_abi.zed:174-201` emits bare `ET_EXEC` with **zero `.rodata` section** and `e_flags = 0` (soft-float). | `PARTIAL`: `ZirModule.data_bytes` emits linear-memory data at offset `0` (`lower.zed:266`), no structured immortal `S1Arr` descriptor/symbol emission. |

---

## 4. Optimization & Vectorization Passes Inventory (WIRED vs UNWIRED)

### 4.1 Summary Counts

| Backend | Total Opt/Vec Modules (excl. `*_helpers.zed` & tests) | **WIRED** into `lower.zed`/`pipeline.zed` | **UNWIRED / ORPHANED** | Wave O29 Passes Landed / Wired |
|---|---:|---:|---:|---|
| **`x64_full`** | 32 | **27 WIRED** | **5 UNWIRED** (`avx512_swar`, `check_alloc`, `dwarf5_inline_frames`, `pgo_hot_cold_driver`, `win64_sysv_bridge`) + `compute_phi_coalesce_hints` inside `copy_coalesce` | N/A (Waves O1–O7 wired) |
| **`arm64_full`** | 29 | **4 WIRED** (`if_convert`, `shrink_wrap`, `superopt_peephole`+`superopt`, `clever_opt_ext` STLF-only) | **25 UNWIRED** (**86.2% orphaned!**) | **11 landed / 0 wired (0%)** |
| **`riscv64_full`** | 1 | **0 WIRED** | **1 UNWIRED** (`peephole_rvv.zed` — **BUGGY** if wired!) | 0 / 0 |
| **`wasm_full`** | 18 | **1 WIRED** (`superopt_peephole`, skipped whenever `has_bi_fn`!) | **17 UNWIRED** (**94.4% orphaned!**) | **12 landed / 0 wired (0%)** |

### 4.2 `zed/backend/x64_full/` Optimization & Vectorization Modules

| Module | Status | Exact Caller / Wiring Site | Notes / Caveats |
|---|---|---|---|
| `pipeline_opt_stages.zed` (+ `_ext.zed`) | **WIRED** | `pipeline.zed:19, 100, 106, 128` | Orchestrates scalar IR passes + post-schedule CFG STLF/copy-fwd/const-slot-remat/spill-DSE/DCE. |
| `ump_elide.zed` | **WIRED** | `pipeline_opt_stages.zed:138, 489` | Non-BigInt RC guard elision + acyclic dup-sinking / drop cancellation. |
| `fast_rem_bounds.zed` | **WIRED** | `pipeline_opt_stages.zed:440, 490` | Pow2 & Lemire constant `div`/`mod`, unsigned bounds fold, bool-cmp elision. |
| `stlf.zed` | **WIRED** | `pipeline_opt_stages.zed:491`, `opt_shrinkwrap_cmov.zed` | IR-level + post-schedule machine-level STLF. |
| `x64_switch_opt.zed` (+ `x64_switch_tail_helpers.zed`) | **WIRED** | `pipeline_opt_stages.zed:492` | `K >= 4` linear equality chains -> `O(log K)` binary-search trees (no `.rodata` jump table yet). |
| `tailcall_opt.zed` | **WIRED** | `pipeline_opt_stages.zed:493` | Sibling & self tail-call loop conversion. |
| `copy_coalesce.zed` | **PARTIAL** | `pipeline_opt_stages.zed:493`, `regalloc.zed:7, 381` | `optimize_copy_coalesce_and_remat` & `compute_fwd_phi_hints` **WIRED**; **`compute_phi_coalesce_hints` (`:397`, loop backedges) is UNWIRED!** |
| `loop_idioms.zed` (+ `loop_idioms_simd.zed`) | **WIRED** | `pipeline.zed:128` (`x64_try_idiom_fast_unit`) | Raw-pointer fill/copy/unroll idioms. |
| `simd_avx2.zed` + `simd_avx2_lower.zed` + `simd_avx2_match.zed` | **WIRED** (`PARTIAL`) | `pipeline.zed:123` (`try_avx2_auto_dispatch`) | Wired, **but 0-for-15 real-benchmark hits** (`simd_avx2_match` only matches synthetic 4-block standalone functions; `stage1_driver/ir_opt_slp_f64.zed` unwired). |
| `pgo_layout.zed` + `pgo_func_layout.zed` | **WIRED** | `pipeline.zed:17-18, 92, 139-145` | Wired via `compile_ir_func_pgo` (optional PGO entrypoint). |
| `opt_shrinkwrap_cmov.zed` + `if_convert.zed` + `shrink_wrap.zed` + `x64_shrink_ifconv_helpers.zed` | **WIRED** | `lower.zed:28-32, 114, 186, 412` | Early-return shrink-wrap + 1/2-target `CMOV` if-conversion + `extend_if_conv_live`. |
| `superopt.zed` + `superopt_peephole.zed` + `superopt_peephole_core.zed` + `x64_superopt_mach.zed` + `x64_superopt_relax_ext.zed` | **WIRED** | `lower.zed:34, 411`, `mach_relax.zed` | `LEA` mul/add3, BMI1/BMI2, DOIT `CMOV` idioms, post-emit machine superopt. |
| `clever_opt.zed` + `lower_clever.zed` + `lower_clever_helpers.zed` + `x64_v3_fastrem_clever_ext{,2}.zed` | **WIRED** | `lower.zed:10-25, 415-451` | Bit idioms (`rot32`/`ror64`/`u32_mask`/`andn`/`blsr`), base+disp folding, hot/cold ordering, BigInt fast/slow cloning. |
| `x64_cold_stubs.zed` + `x64_fast_lower.zed` + `x64_fp_lower.zed` | **WIRED** | `lower.zed:37-46, 148, 179, 413` | Out-of-line cold stubs, inline RC fast paths, frameless leaf elision, direct `f64` (FMA contraction forced `false` at `lower.zed:413`). |
| `x64_peephole.zed` + `x64_peephole_ext.zed` + `x64_v2_opt_helpers{,_ext}.zed` + `x64_v3_reg_peep_helpers{,_ext}.zed` | **WIRED** | `lower.zed:366` (`x64_run_peephole_passes`) | Multi-pass post-emit peephole & frame-slot caching. |
| `mach_relax.zed` + `branch_relax.zed` | **WIRED** | `lower.zed:27, 375` | Short-branch `rel8` relaxation + cold-block sinking. |
| `x64_inst_sched.zed` | **WIRED** | `pipeline.zed:105` (`schedule_unit_blocks`) | Post-regalloc macro-fusion-preserving basic-block scheduler. |
| `x64_v4_mop_encode_ext.zed` + `x64_pmu_opt_helpers.zed` + `x64_v4_pmu_opt_ext.zed` | **WIRED** | `pipeline.zed:107` (`x64_v4_post_sched_opt_unit`) | Full-CFG backward liveness post-schedule optimizer & short-branch compactor. |
| `loop_align.zed` | **WIRED** | `pipeline.zed:109` (`align_unit_loop_headers`) | 32-byte Intel canonical multi-byte NOP loop alignment. |
| `avx512_swar.zed` | **UNWIRED** | 0 prod callers (only `avx512_swar_test.zed`) | AVX2/AVX-512VL SWAR encoders & policy helpers. |
| `check_alloc.zed` | **UNWIRED** | 0 prod callers (only `tests/check_alloc_full_test.zed`) | Rideau–Leroy equational RA translation validator. |
| `dwarf5_inline_frames.zed` | **UNWIRED** | 0 prod callers (only `tests/dwarf5_inline_frames_tests.zed`) | Post-hoc DWARF5 inline-frame emitter/decoder. |
| `pgo_hot_cold_driver.zed` | **UNWIRED** | 0 prod callers (only `tests/pgo_hot_cold_driver_tests.zed`) | C3/ExtTSP `.zprof` call-graph clustering & hot-cold driver. |
| `win64_sysv_bridge.zed` (+ `win64_sysv_verify.zed`) | **UNWIRED** | 0 prod callers (only `tests/win64_sysv_bridge_test.zed`) | Win64 <-> SysV64 16B `Word` ABI trampoline emitter. |

### 4.3 `zed/backend/arm64_full/` Optimization & Vectorization Modules

| Module | Wave | Status | Exact Caller / Wiring Site | Notes / Wiring Hazards |
|---|---|---|---|---|
| `if_convert.zed` | Pre-O29 | **WIRED** | `lower.zed:10-16, 290, 344` | 1/2-target `CSEL` diamond lowering; P0-3 fixed via `regalloc.zed:189`. |
| `shrink_wrap.zed` | Pre-O29 | **WIRED** | `lower.zed:45-50, 289, 294` | Early-return pre-prologue prefix. |
| `superopt_peephole.zed` (+ `superopt.zed`) | Pre-O29 | **WIRED** | `lower.zed:51, 273, 288` | Shifted `ADD`/`SUB`, `BIC`/`ORN`/`EON`, `EXTR` 64-bit rot, `UBFX`, DIT `CSNEG`/`CSINC`. Still bounces through `x16`/`x17`! |
| `clever_opt_ext.zed` | Pre-O29 | **PARTIAL** | `lower.zed:7, 292` (STLF ONLY!) | Only `arm64_analyze_store_to_load_ra` is wired; `CCMP` chains, 4-insn `div_s` guard, pow2 `urem`, bounds guard, & bitmask imm in the same file are **UNWIRED**! |
| **`arm64_opt_addr_index.zed`** (+ `_helpers.zed`) | **Wave O29** | **UNWIRED** | 0 prod callers (`tests/arm64_opt_addr_index_tests.zed` only) | Pre/post-indexed `[xN, #imm]!` / `[xN], #imm` and `[xN, xM, lsl #3]` folding. |
| **`arm64_opt_bitfield.zed`** (+ `_helpers.zed`) | **Wave O29** | **UNWIRED** | 0 prod callers (`tests/arm64_opt_bitfield_tests.zed` only) | `UBFX`/`SBFX`/`BFXIL`/`EXTR`/`ROR`/`REV` bitfield & 32/64-bit rotate folding. |
| **`arm64_opt_branch_csel.zed`** (+ `_helpers.zed`) | **Wave O29** | **UNWIRED** | 0 prod callers (`tests/arm64_opt_branch_csel_tests.zed` only) | `CMP #0+B.EQ/NE -> CBZ/CBNZ`, `TBZ`/`TBNZ`, `CSEL`/`CSINC`/`CSINV` — directly fixes `lower_step.zed`'s 7-insn trampolines! |
| **`arm64_opt_i62_fast.zed`** | **Wave O29** | **UNWIRED** | 0 prod callers (`tests/arm64_opt_i62_fast_tests.zed` only) | `safe_i62` range proof stripping checked-int guards/slow calls. |
| **`arm64_opt_ldp_stp_pair.zed`** (+ `_helpers.zed`) | **Wave O29** | **UNWIRED** | 0 prod callers (`tests/arm64_opt_ldp_stp_pair_tests.zed` only) | Adjacent 64-bit `LDR`/`STR` -> `LDP`/`STP` & paired callee-save prologue/epilogue. |
| **`arm64_opt_madd_fmadd.zed`** | **Wave O29** | **UNWIRED** | 0 prod callers (`tests/arm64_opt_madd_fmadd_tests.zed` only) | Integer `MADD`/`MSUB` and `@approx`-guarded `FMADD`/`FMSUB` fusion. |
| **`arm64_opt_neon_vec.zed`** (+ `_helpers.zed`) | **Wave O29** | **UNWIRED** | 0 prod callers (`tests/arm64_opt_neon_vec_tests.zed` only) | 2-wide NEON `v.2d` (`LD1`/`ST1`/`FADD.2D`/`FSUB.2D`/`FMUL.2D`/`ADD.2D`) loop vectorizer + scalar tail. |
| **`arm64_opt_regalloc_31.zed`** (+ `_helpers.zed`) | **Wave O29** | **UNWIRED** | 0 prod callers (`tests/arm64_opt_regalloc_31_tests.zed` only) | **WIRING HAZARD:** Allocates `x8, x16, x17, x18, d29..d31` (collides with `lower_ops.zed` scratch + macOS `x18`!) AND **lacks `extend_if_conv_live`** (would regress P0-3!). |
| **`arm64_opt_shifted_alu.zed`** | **Wave O29** | **UNWIRED** | 0 prod callers (`tests/arm64_opt_shifted_alu_tests.zed` only) | Shifted-register `LSL`/`LSR`/`ASR` into `ADD`/`SUB`/`AND`/`ORR`/`EOR`. |
| **`arm64_opt_switch_tbl.zed`** (+ `_helpers.zed`) | **Wave O29** | **UNWIRED** | 0 prod callers (`tests/arm64_opt_switch_tbl_tests.zed` only) | Dense `cmp+br_if` chain -> `IR_OP[#switch]` + compact `LDRSW` jump-table emitter. |
| **`arm64_opt_tail_shrink.zed`** (+ `_helpers.zed`) | **Wave O29** | **UNWIRED** | 0 prod callers (`tests/arm64_opt_tail_shrink_tests.zed` only) | Sibling tail-call `B`, leaf `x29/x30` frame elision, CFG callee-save shrink-wrapping. |
| `bitmask_imm.zed` | Pre-O29 | **UNWIRED** | 0 prod callers (only `bitmask_imm_test.zed`) | Exact `N:immr:imms` bitmask codec (redundant with `encode_clever.arm64_encode_bitmask_imm`). |
| `branch_relax.zed` | Pre-O29 | **UNWIRED** | Only imported by unwired `arm64_opt_branch_csel` | Iterative short-branch relaxation (`B.cond`/`CBZ`/`TBZ` overflow trampolines). |
| `ccmp_fuse.zed` (+ `ccmp_eval.zed`) | Pre-O29 | **UNWIRED** | 0 prod callers (test/bench only) | `CCMP`/`CCMN` multi-constant chain fusion & 4-insn `div_s` guard. |
| `clever_opt.zed` | Pre-O29 | **UNWIRED** | 0 prod callers (test only) | Earlier if-conversion helper superseded by `if_convert.zed`. |
| `fast_rem_bounds.zed` | Pre-O29 | **UNWIRED** | 0 prod callers (test/PMU only) | Dynamic pow2 `urem`, single-compare signed bounds guard, 1D/2D loop bounds hoisting. |
| `loop_idioms.zed` | Pre-O29 | **UNWIRED** | 0 prod callers (test only) | `STP` const-fill, 4× strided fill, block copy, 2× loop unroll. |
| `neon_fma.zed` | Pre-O29 | **UNWIRED** | Only imported by unwired `arm64_opt_neon_vec`/`neon_slp_ldp`/`peephole_neon` | NEON `v.2d` + scalar `FMADD` encoders & loop planner. |
| `neon_slp_ldp.zed` | Pre-O29 | **UNWIRED** | Only imported by unwired `arm64_opt_ldp_stp_pair` | Adjacent `LDR`/`STR` -> `LDP`/`STP` + 2-wide `f64` NEON SLP vectorizer. |
| `neon_sve_swar.zed` (+ `neon_sve_enc.zed`) | Pre-O29 | **UNWIRED** | 0 prod callers (test only) | NEON (`TBL`, `LD4`/`ST4`, `PMULL`, `SDOT`) & SVE2 predicated loop-vector encoders. |
| `peephole_neon.zed` | Pre-O29 | **UNWIRED** | 0 prod callers (test only) | Post-emit AArch64 peephole (`mov x,x`, `add #0`, `cmp #0+b.eq -> cbz`, pair fusion) + NEON `f64x2`. |
| `pgo_layout_arm64.zed` + `pgo_func_layout_arm64.zed` | Pre-O29 | **UNWIRED** | 0 prod callers (test only) | Pettis–Hansen basic-block & interprocedural function layout. |
| `ump_elide.zed` | Pre-O29 | **UNWIRED** | 0 prod callers (test only) | Static Perceus RC elision (`UMP-1B`) for ARM64. |
| `clock_syscall.zed` | Pre-O29 | **UNWIRED** | 0 prod callers (test only) | `CNTVCT_EL0`/`CNTFRQ_EL0`/`clock_gettime` cross-OS syscall lowering. |

### 4.4 `zed/backend/wasm_full/` Optimization & Vectorization Modules

| Module | Wave | Status | Exact Caller / Wiring Site | Notes / Wiring Hazards |
|---|---|---|---|---|
| `superopt_peephole.zed` | Pre-O29 | **PARTIAL (WIRED)** | `lower.zed:34, 79` (`superopt_zir_func`) | **BUG/PERF CLIFF at `lower.zed:79`:** `f_opt = if has_bi_fn then f else superopt_zir_func(f)` **disables ALL peepholes (`local.tee`, `rotl`/`rotr`, const mul, `+0`/`*1`) whenever ANY checked-int op exists!** |
| **`wasm_opt_bitops.zed`** (+ `_helpers.zed`) | **Wave O29** | **UNWIRED** | 0 prod callers (`tests/wasm_opt_bitops_tests.zed` only) | `i64.rotl`/`rotr`/`clz`/`ctz`/`popcnt` pattern folding. |
| **`wasm_opt_br_table.zed`** (+ `_helpers.zed`) | **Wave O29** | **UNWIRED** | 0 prod callers (`tests/wasm_opt_br_table_tests.zed` only) | Dense `if`/`else` switch chain -> compact `br_table` (`0x0E`). |
| **`wasm_opt_bump_hoist.zed`** (+ `_helpers.zed`) | **Wave O29** | **UNWIRED** | 0 prod callers (`tests/wasm_opt_bump_hoist_tests.zed` only) | Small struct/tuple SROA (`1..=4` fields -> locals), bump-check coalescing & loop hoisting. |
| **`wasm_opt_const_prop.zed`** (+ `_helpers.zed`) | **Wave O29** | **UNWIRED** | 0 prod callers (`tests/wasm_opt_const_prop_tests.zed` only) | Constant folding, intra-block constant propagation, identity elim, pow2 strength reduction. |
| **`wasm_opt_dce_strip.zed`** (+ `_helpers.zed`) | **Wave O29** | **UNWIRED** | 0 prod callers (`tests/wasm_opt_dce_strip_tests.zed` only) | Whole-module call-graph reachability tree-shaking. |
| **`wasm_opt_i62_inline.zed`** (+ `_helpers.zed`) | **Wave O29** | **UNWIRED** | 0 prod callers (`tests/wasm_opt_i62_inline_tests.zed` only) | `safe_i62` abstract interpreter stripping checked-int slow-path imports to direct `i64.*`. |
| **`wasm_opt_loop_licm.zed`** (+ `_helpers.zed`) | **Wave O29** | **UNWIRED** | 0 prod callers (`tests/wasm_opt_loop_licm_tests.zed` only) | Loop-invariant linear-memory `(data_ptr, len)` & constant hoisting. |
| **`wasm_opt_mem_offset.zed`** (+ `_helpers.zed`) | **Wave O29** | **UNWIRED** | 0 prod callers (`tests/wasm_opt_mem_offset_tests.zed` only) | Constant `i32.const K; i32.add` -> load/store immediate `memarg.offset` folding. |
| **`wasm_opt_select_cmov.zed`** (+ `_helpers.zed`) | **Wave O29** | **UNWIRED** | 0 prod callers (`tests/wasm_opt_select_cmov_tests.zed` only) | Pure trap-free `if/else` diamond -> branchless `select`. |
| **`wasm_opt_simd128_vec.zed`** (+ `_helpers.zed`) | **Wave O29** | **UNWIRED** | 0 prod callers (`tests/wasm_opt_simd128_vec_tests.zed` only) | 2-wide `f64x2.{add,sub,mul}`/`i64x2.add` loop vectorizer + alias guard + scalar tail. |
| **`wasm_opt_stack_tee.zed`** (+ `_helpers.zed`) | **Wave O29** | **UNWIRED** | 0 prod callers (`tests/wasm_opt_stack_tee_tests.zed` only) | Single-use local stack forwarding, `local.tee` fusion, dead-local compaction. |
| **`wasm_opt_tail_call.zed`** | **Wave O29** | **UNWIRED** | 0 prod callers (`tests/wasm_opt_tail_call_tests.zed` only) | Self-tail `call $self` -> loop latch + sibling `return_call`. |
| `simd128.zed` | Pre-O29 | **PARTIAL** | `superopt_peephole.zed:17`, `facade.zed:52` | Standalone demo/kernel emitters only; not invoked by `lower_zir_module`. |
| `simd128_lower.zed` | Pre-O29 | **UNWIRED** | 0 prod callers (test only) | SIMD128 opcode lowering + single-check bounds hoisting. |
| `simd128_opt.zed` | Pre-O29 | **UNWIRED** | 0 prod callers (test only) | Bytecode peephole + 2-wide `f64x2`/`i64x2` contiguous kernel emitter. |
| `wasm_simd128_opt.zed` | Pre-O29 | **UNWIRED** | 0 prod callers (test only) | Duplicate SIMD128 (`f64x2`/`i32x4`) + stack-peephole optimizer. |
| `superopt.zed` | Pre-O29 | **UNWIRED** | 0 prod callers (test only) | `@cryptosafe` branchless `abs`/`min`/`max`/`clamp`/`ct_select` & mul-const helpers. |
| `ump_elide.zed` | Pre-O29 | **UNWIRED** | 0 prod callers (test only) | Static Perceus RC elision (`UMP-1B`) for Wasm. |

### 4.5 `zed/backend/riscv64_full/` & `zed/backend/mcu_full/rv64_*.zed`

| Module | Status | Notes / Wiring Hazards |
|---|---|---|
| `riscv64_full/peephole_rvv.zed` | **UNWIRED / BUGGY** | 0 prod callers; no `zed.manifest`. **CRITICAL SILENT CORRUPTION BUG (`:162, 240-264`):** `decode_rv64_word` & `remap_br` ONLY decode `beq`/`bne`/`bge` and omit `blt`/`bltu`/`bgeu`/`jal` — any fusion/nop deletion silently corrupts PC-relative jump displacements! Also lacks `auipc`+`addi`/`ld` `R_RISCV_PCREL_LO12_I` relocation barriers. |
| `mcu_full/rv64_{isa,encode,linux_abi,regalloc}.zed` | **UNWIRED / BUGGY** | 0 prod callers; RV64IM+CSR encoder only, `s1`/`s0` callee-save ABI bug in `rv64_regalloc.zed:47-54, 175`, `< 2KB` frame limit, soft-float `e_flags=0` bare `ET_EXEC`. |

---

## 5. Safety & `@cryptosafe` Parity

| Safety Dimension | `x64_full` | `arm64_full` | `riscv64_full` + `mcu_full/rv64_*` | `wasm_full` |
|---|---|---|---|---|
| **Branchless CT Lowering (`@cryptosafe`)** | `COMPLETE`: `IR_SELECT` -> `cmovcc`, `if_convert` enforces DOIT, Intel DOIT whitelist in `isa_tiers.zed` & `mop_checks.zed:133`. | `COMPLETE`: `IR_OP[#select]` -> `CSEL`, `MSR DIT, #1` on entry/post-`BL` & `#0` on exit (`lower_ops.zed:159, 194`, `lower_step.zed:121`), `feat_dit()` gate at `ir.zed:346`. | `MISSING`: No CT lowering; `peephole_rvv.zed` only skips `@cryptosafe` (Lean `Zkt` whitelist exists in `verify/lean/`, unimplemented in backend). | `PARTIAL`: `ZIR_OP[#select]` + `#ctMaskFromBool` (`lower_ops.zed:227-231`), forbids `br_table`/secret `if`/`br_if`/`call_indirect`/shifts/`div`/`rem`/`f64`. |
| **Zero Secret-Dependent Branches / Table Lookups / Shifts** | `COMPLETE`: `ir_validate.zed:370-427` CSR fixpoint taint (incl. memory state) + `mop_verify.zed` post-emit 1-bit `#secret` trace verifier **both wired** (`pipeline.zed:269`). | `PARTIAL`: `ir_cfg_cs.zed:27-74, 290` dominator-tree Fenwick wipe & taint verifier **wired in `lower.zed:287`**, **but post-emit `ct_verify.zed` & `mop_verify.zed` are ONLY called in `lib.zed`, NOT enforced inside `lower.zed`!** | `MISSING`: Zero IR or machine-code CT verifier. | `PARTIAL`: `lower_validate.zed:18-436` wired in `lower.zed:262` (tracks stack/local/mem taint), **but post-emit `validate_ct.zed` is `UNWIRED` from `lower.zed`**! |
| **Explicit Secret Wipe & Epilogue Scrub** | `COMPLETE`: `IR_WIPE` zeroes reg/slot + `r10`/`r11` (`x64_v3_fastrem_clever_ext2.zed:204`); epilogue scrubs all spills + caller regs + callee pops (`lower_ops.zed:314-354`); verified by `mop_verify.zed:129, 211`. | `COMPLETE`: `IR_OP[#wipe]` zeroes reg/slot + `x16`/`x17` (`lower_ctrl.zed:34`); epilogue scrubs spills + `x1..x17` + `MSR DIT #0` (`lower_ops.zed:164-195`); `ir_cfg_cs.zed` proves wipe-before-exit on all paths. | `MISSING` | `MISSING`: **No `wipe` opcode in `ZIR_OP`, zero secret-local or linear-memory scrubbing on function exit!** |
| **Strict IEEE-754 Non-Contraction** | `COMPLETE`: `lower.zed:413` passes `enable_opt = false` to `analyze_fma_fusion` (only explicit `IR_FMA` emits `vfmadd213sd`; `analyze_fma_fusion_policy` requires explicit `allow_approx`). | `COMPLETE`: `lower_alu.zed:96` emits `FMADD` strictly on explicit `IR_OP[#fmadd]`; `arm64_opt_madd_fmadd` & `neon_fma` gate contraction behind `@approx`. | `PARTIAL` (`UNWIRED`): `peephole_rvv.zed:327, 456` rejects `vfmacc` under `strict_ieee=true` and uses ordered `vfredosum.vs`. | `COMPLETE`: Core Wasm has no FMA instruction; `wasm_opt_simd128_vec.zed` preserves strict binary64 non-reassociation. |
| **Zero NaN / Signed-Zero Divergence** | `COMPLETE`: NaN-safe `ucomisd` (`setnp`/`setp` + `seta`/`setae`) at `lower_ops_direct.zed:188-228` & `x64_fp_lower.zed:414-441`; `s1_f64_min`/`max` explicitly propagate quiet NaN in `rt_shim.c`. | `PARTIAL`: `fcmp_lt` (`MI`) & `fcmp_eq` (`EQ`) are NaN-safe (`lower_alu.zed:104`), **but `fcmp_{le,gt,ge,ne}`, `fmin`/`fmax`, & NaN canonicalization are `MISSING`**. | `MISSING` (Hazard for future lowering: RV64 `fmin.d`/`fmax.d` are IEEE-754-2008 non-NaN-propagating — must guard NaNs!). | `PARTIAL`: Has explicit `ZIR_OP[#f64CanonNan]` (`lower_ops.zed:232-238`), **but lacks `f64Eq/Ne/Ge`/`f64Min`/`f64Max`**, and `i64TruncF64S` traps on NaN/OOB instead of deterministic saturation. |
| **Zero Div-by-Zero / `INT64_MIN / -1` Uncontrolled Traps** | `COMPLETE`: `emit_div_guard_reg` (`lower_ops_direct.zed:168-186`) traps `#101`/`#102` via `ud2` before `idiv`; checked `div`/`mod` (`lower_bigint.zed:171-202`) traps `#101` on `/0` and promotes `MIN / -1` to BigInt. Verified by `mop_checks.zed:191`. | `COMPLETE`: `emit_div_guard` (`lower_alu.zed:41-55`) emits 8-word `CCMP` guard (`BRK #101`/`#102`) before `SDIV` (preventing ARM64's silent `0`/`MIN` behavior); checked `div`/`mod` (`lower_bigint.zed:284-340`) traps `#101` on `/0` and promotes `MIN / -1` to BigInt. Verified by `mop_verify.zed:229`. | `MISSING`: RV64 hardware `div`/`rem` **never traps** (`x/0 -> -1`, `MIN/-1 -> MIN`); zero guard emitter exists yet. | `BUGGY`: (1) Unchecked `i64.div_s`/`i64.rem_s` (`lower_ops.zed:240`) emit **raw unguarded Wasm ops** that hard-trap host VM without Zed error/trap codes; (2) Checked `div`/`mod` (`lower_bigint.zed:159-169`) promote `MIN/-1` **but leave `/0` as an unguarded Wasm trap**; (3) Checked `mul` (`:171-196`) invokes `i64.div_s` on every multiply! |

---

## 6. Test Coverage & Strict Parity Verification (`/tmp/stage2_latest` + `/tmp/rt_shim_v14.o`)

### 6.1 Full Suite Type-Check Results (`/tmp/stage2_latest check`)

| Backend Test Directory | Files Checked | PASS | FAIL | Notes |
|---|---:|---:|---:|---|
| `zed/backend/x64_full/tests/*.zed` | 54 | **54** | 0 | 30 have top-level `main()`, 24 are `test_*` suites. |
| `zed/backend/arm64_full/tests/*.zed` | 33 | **33** | 0 | 14 have top-level `main()` (note: `branch_relax_ump_tests.zed` & `suite_probes_tests.zed` import `lib.zed`/`suite.zed` so `check` prints `main=true` for `lib__main`/`suite__main`, not root `zed_main`). |
| `zed/backend/wasm_full/tests/*.zed` | 22 | **22** | 0 | 14 have top-level `main()`, 8 are `test_*` suites; `facade.zed` also passes `check` (780 fns, 82,160 insts). |
| `zed/backend/riscv64_full/tests/*.zed` + `mcu_full/rv64_backend_test.zed` | 2 | **2** | 0 | Both have top-level `main()`. |
| **Total** | **111** | **111** | **0** | **100% clean `stage2_latest check` across all 4 backends.** |

### 6.2 Compiled, Linked (`/tmp/rt_shim_v14.o` + `/tmp/main_shim_p6.o`), & Strict-Runtime Verification (`ZED_RT_STRICT=0` & `ZED_RT_STRICT=1`)

| Backend | Test / Entrypoint | `.o` Size | `ZED_RT_STRICT=0` | `ZED_RT_STRICT=1` | Notes |
|---|---|---:|:---:|:---:|---|
| **`arm64_full`** | `lib.zed` (`arm64_core_self_check`) | 2,689,968 B | **PASS** | **PASS** | Exact digest `1111111680` (`rt=1, meets=1, ct=1, neg=1, patch=1, obj=1, elf+macho=1680`). |
| **`arm64_full`** | `tests/p0_arm64_ifconv_csel_rtg_tests.zed` | 2,051,744 B | **PASS (0)** | **PASS (0)** | Verifies P0-3 `extend_if_conv_live` fix across 1/2-target, 1-arm, spilled, & `@cryptosafe` diamonds. |
| **`arm64_full`** | `tests/neon_slp_ldp_tests.zed` | 1,142,864 B | **PASS (0)** | **PASS (0)** | Standalone test of `UNWIRED` `neon_slp_ldp.zed`. |
| **`arm64_full`** | `tests/peephole_neon_tests.zed` | 1,183,360 B | **PASS (0)** | **PASS (0)** | Standalone test of `UNWIRED` `peephole_neon.zed`. |
| **`arm64_full`** | All **11** Wave O29 `tests/arm64_opt_*_tests.zed` (`addr_index`, `bitfield`, `branch_csel`, `i62_fast`, `ldp_stp_pair`, `madd_fmadd`, `neon_vec`, `regalloc_31`, `shifted_alu`, `switch_tbl`, `tail_shrink`) | 508 KB – 2.58 MB | **11/11 PASS (0)** | **11/11 PASS (0)** | All 11 pass in isolation, **testing code that is 0% wired into `arm64_full/lower.zed`!** |
| **`wasm_full`** | `tests/simd128_opt_tests.zed` & `tests/wasm_simd128_opt_tests.zed` | 332 KB / 999 KB | **2/2 PASS (0)** | **2/2 PASS (0)** | Standalone tests of `UNWIRED` SIMD128 passes. |
| **`wasm_full`** | All **12** Wave O29 `tests/wasm_opt_*_tests.zed` (`bitops`, `br_table`, `bump_hoist`, `const_prop`, `dce_strip`, `i62_inline`, `loop_licm`, `mem_offset`, `select_cmov`, `simd128_vec`, `stack_tee`, `tail_call`) | 919 KB – 2.78 MB | **12/12 PASS (0)** | **12/12 PASS (0)** | All 12 pass in isolation, **testing code that is 0% wired into `wasm_full/lower.zed`!** |
| **`riscv64_full`** | `tests/peephole_rvv_tests.zed` | 209,992 B | **PASS (0)** | **PASS (0)** | Misses `blt`/`bltu`/`bgeu`/`jal` branch-corruption bug because test inputs only use `beq`/`bne`/`bge`! |
| **`mcu_full/rv64_*`** | `rv64_backend_test.zed` | 299,864 B | **PASS (0)** | **PASS (0)** | Misses `s1`/`s0` ABI bug because test never cross-checks `rv64_alloc_vregs` output against `rv64_emit_prologue`! |
| **`x64_full`** | `pipeline.zed` (`x64_full_self_check`) | 10,690,592 B | **PASS** | **PASS** | Exact digest `8011349` (`rt=80/80, ct=1, rej=1, elf>256=1, probe(4)=249`; `8011349 mod 256 == 85`). |
| **`x64_full`** | `tests/{x64_switch_opt,copy_coalesce,f64_bitcast_cold}_tests.zed` | 10.7–10.9 MB | **3/3 PASS (0)** | **3/3 PASS (0)** | Representative end-to-end `x64_full` unit suites. |

### 6.3 Test Infrastructure Gaps Caught During Verification
1. **`/tmp/stage2_latest test <subdir/file.zed>` import-resolution bug:** Running `/tmp/stage2_latest test zed/backend/arm64_full/tests/lower_obj_tests.zed` (or `wasm_full/tests/lower_ir_ops_tests.zed`) fails with `check error: missing imported module 'consts'`, whereas `/tmp/stage2_latest check <same file>` succeeds — `test` does not walk up to the parent `zed.manifest`.
2. **Zero cross-ISA E2E differential tests:** None of the 111 backend test files compile a real Zed program through `stage1_driver` to `arm64_full` (executed via `qemu-aarch64`), `wasm_full` (executed via `wasmtime`), or `riscv64_full` (executed via `qemu-riscv64`) and assert bit-exact output parity against `x64_full`.

---

## 7. Prioritized Cross-ISA Parity Fix Plan

### P0 — Critical Correctness, Safety, & Wiring Blockers (Fix Immediately)

1. **Unify Low-ZIR Contract & Wire `stage1_driver` -> `arm64_full` + `wasm_full`:**
   - Stop maintaining 3 divergent IRs (`x64_full/ir.zed`, `arm64_full/ir.zed`, `wasm_full/lower_ir.zed`). Either introduce a canonical target-neutral Low-ZIR adapter layer (`stage1_driver/{arm64_bridge,wasm_bridge,rv64_bridge}.zed`) or unify missing opcodes directly into `arm64_full` & `wasm_full` so real Zed programs compile end-to-end without legacy `s3_core/wasm_wat_core.zed` (eliminates P0-5 4 GiB WASI OOM traps).
2. **Fix `arm64_full` Missing Core Low-ZIR Opcodes Required by `stage1_driver`:**
   - Add `IR_OP[#srem]` (unchecked `mod`), `IR_OP[#cmp_ge]` + unsigned `cmp_u*`, `IR_OP[#fcmp_{le,gt,ge,ne}]`, `IR_OP[#load_f64]`/`#store_f64`/`#store_idx`, `IR_OP[#rodata_addr]`, `IR_OP[#sym_addr]`, `IR_OP[#call_word]`/`#word_hi` (2-reg `x0:x1` call capture), and the 5 missing checked BigInt ops (`and/or/xor/shl/sar`) across `arm64_full/{ir_consts,lower_alu,lower_ctrl,lower_step,lower_bigint}.zed`.
   - Wire `ct_verify.verify_ct_dit_with_relocs` and `mop_verify.verify_meets_with_relocs` into `arm64_full/lower.zed` (parity with `x64_full/pipeline.zed`).
3. **Fix `wasm_full` Safety & Correctness Bugs:**
   - `wasm_full/lower_ops.zed:240-241` & `lower_bigint.zed:159-169`: Guard `i64.div_s`/`i64.rem_s` for `b == 0` (and unchecked `INT64_MIN / -1`) with structured Zed error/trap handling; add `i64.trunc_sat_f64_s` (preventing NaN/OOB traps).
   - `wasm_full/lower_ir.zed` + `lower_ops.zed` + `lower.zed`: Add `#f64Eq`, `#f64Ne`, `#f64Ge`, `#f64Min`, `#f64Max`, `#f64Abs`, `#f64Floor`/`#f64Ceil`/`#f64Nearest`, `#i64ReinterpretF64`/`#f64ReinterpretI64`, `#wipe` (+ epilogue secret-local zeroing), multi-value `(i64, i64)` returns in `encode_zir_func_type`, and the 5 missing checked BigInt bitwise/shift ops; wire `validate_ct.verify_wasm_module_ct` into `lower_zir_module`.
4. **Fix Live RV64 Bugs Before Any Wiring:**
   - `mcu_full/rv64_regalloc.zed:47-54, 175`: Fix `s1` vs `s0` callee-save mismatch (include `s0` in alloc pool or start `rv64_callee_saved_reg(0)` at `s1` consistently) and lift the `2032 B` frame cap via `lui+addi` SP adjustment.
   - `riscv64_full/peephole_rvv.zed:162, 240-264`: Decode and remap **`blt`, `bltu`, `bgeu`, and `jal`** (and add `auipc` relocation barriers) so branch displacements are never silently corrupted.

### P1 — High-Impact Performance & Pass-Wiring Parity (Close `3×–50×` Cross-ISA Gaps)

5. **Eliminate `arm64_full` Scratch-Register Bouncing + Wire Wave O29 & Pre-O29 Passes (Safely!):**
   - Refactor `arm64_full/{lower_ops,lower_alu,lower_ctrl}.zed` to emit direct physical-register 3-operand AArch64 instructions (matching `x64_full/lower_ops_direct.zed`), eliminating the 4× `x16`/`x17`/`d29..d31` bounce.
   - Fix `arm64_opt_regalloc_31` **before wiring**: (a) port `extend_if_conv_live` from `regalloc.zed:189-230` (do NOT regress P0-3!); (b) reserve `x16`/`x17`/`d30..d31` scratch (and `x18` on Darwin/Windows); (c) remove `x9`/`x10` hardcoded clobbers from `lower_bigint.zed:242, 327` and move checked-int slow paths to out-of-line cold stubs with per-site live-reg preservation (parity with `x64_cold_stubs.zed`).
   - Wire the **11 Wave O29 `arm64_opt_*` passes** + `ump_elide`, `branch_relax`, `fast_rem_bounds`, `ccmp_fuse`, `loop_idioms`, `pgo_layout_arm64` into `arm64_full/lower.zed` (in safe phase order: IR passes `switch_tbl -> i62_fast -> ump_elide -> tail_shrink -> regalloc_31 -> lower (madd_fmadd/shifted_alu/bitfield/branch_csel/neon_vec) -> post-emit (ldp_stp_pair -> addr_index -> branch_relax)`).
6. **Unblock & Wire `wasm_full` Optimization Pipeline:**
   - `wasm_full/lower.zed:79`: Stop skipping `superopt_zir_func` when `has_bi_fn` is true (guard individual checked ops instead!).
   - `wasm_full/lower_bigint.zed:171-196`: Replace `i64.div_s` multiply-overflow check with a `clz`-guarded fast path; fix `i64Neg` (`lower_ops.zed:239`) from `x * -1` to `0 - x`.
   - Wire the **12 Wave O29 `wasm_opt_*` passes** + `ump_elide` into `wasm_full/lower.zed` (`i62_inline -> const_prop -> loop_licm -> select_cmov -> bitops -> br_table -> tail_call -> mem_offset -> bump_hoist -> stack_tee -> simd128_vec -> dce_strip`), plus a reclaiming linear-memory slab free-list & inline Perceus `rc == 1` fast paths.
7. **Close Remaining `x64_full` & Shared `stage1_driver` Parity Gaps:**
   - `x64_full/regalloc.zed:26, 105, 117, 381`: Wire **`compute_phi_coalesce_hints`** for loop backedges; expand GPR pool `9 -> 12` (`rax, rcx, rdx` with split live ranges); remove `depth_w` cap at `d = 3`; allow `imm_only` folding on `IR_INT_CHECKED`.
   - `x64_full/x64_fp_lower.zed`: Emit 3-operand VEX scalar `vaddsd`/`vsubsd`/`vmulsd`/`vdivsd` + `.rodata` RIP-relative `f64` constants; add `fmin`/`fmax`/`fabs`/`roundsd` & `u8`/`i32` loads/stores across all 4 Low-ZIRs; add `.rodata` jump tables to `x64_switch_opt.zed`.
   - `stage1_driver/lower_ret.zed:53-74, 191-194`: Return 2-tuples in 2 registers (`rax:rdx` / `x0:x1` / Wasm multi-value) and emit static `.rodata` immortal `S1Arr` for constant `[int]`/`[f64]` arrays.

### P2 — Complete `riscv64_full` Production Backend (RV64GC+Zba+Zbb+RVV)

8. **Build Real `zed/backend/riscv64_full/` Backend & Linker Support:**
   - Add `zed.manifest`, RV64D (`fld`/`fsd`/`fadd.d`..`fmadd.d`/`fmv.x.d`/`feq.d`/`flt.d`/`fle.d`) + `Zba`/`Zbb`/`Zkt` encoders, real liveness + 28-GPR/32-FPR linear-scan allocator (with `extend_if_conv_live` + large-frame support), guarded `div`/`rem` (`#101`/`#102`), out-of-line BigInt cold stubs + Perceus `rc == 1` fast paths, `@cryptosafe` `Zkt` CT verifier, and `EM_RISCV (243)` `e_flags = 0x4/0x5` + `R_RISCV_PCREL_LO12_I` local-symbol ELF64 `.o` emission in `zed/backend/link/`.
   - Guard GCC-only `noclone` at `stage1_driver/rt_shim.c:4519` for clean Clang RV64GC `-Werror` builds.

### P3 — Cross-ISA Differential Parity Gate & CI

9. **Add 4-Target Differential CI & Fix `stage2_latest test` Manifest Discovery:**
   - Fix `stage2_latest test` parent `zed.manifest` lookup so all 111 backend test suites run directly via `stage2_latest test`.
   - Add a canonical 4-target differential suite compiling real Zed kernels through `stage1_driver` to `x86_64` (native), `aarch64` (`qemu-aarch64`), `wasm32-wasi` (`wasmtime`), and `riscv64` (`qemu-riscv64`) asserting bit-exact results, zero traps, and `ZED_RT_STRICT=1` zero-leak invariants.
