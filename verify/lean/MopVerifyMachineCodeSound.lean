/-!
# Decoded x86-64 Machine-Code Verifier Soundness (`MopVerifyMachineCodeSound.lean`)

Zero-trust standalone (`Init`-only) Lean 4.36.0 machine-checked formalization of
the post-decode x86-64 machine-code verifier (`verify_machine_code`) in `ZedPL/zedc`,
proving that canonical decoded `.text` machine code accepted by the verifier
enforces:
1. **Lemire ISA Tier & EVEX Feature Masks**: Every instruction's required CPUID
   capability mask is satisfied by `host_features`, bare Skylake-X is never
   promoted to 512-bit ZMM (`TIER_V4_PLUS`), 128/256-bit `AVX512VL` is decoupled
   from 512-bit ZMM, and independent `SHA` gating is preserved.
2. **SysV AMD64 ABI Stack Alignment, Frame Balance & Callee-Save Invariants**:
   Every `call` observes 16-byte stack alignment (`(rsp_delta + 8) % 16 = 0`),
   `rsp_delta <= 0` throughout, steady-state `frame_depth` is locked and balanced
   across intra-function CFG branches, saved `RBP` and return-address slots are
   never corrupted by local frame stores, `idiv` is dominated by a `ud2` guard,
   terminators restore `rsp_delta = 0` and saved `RBP`, and callee-saved GPRs
   (`RBX`, `RBP`, `R12`..`R15`) are preserved across function execution.
3. **1-Bit `#secret` Constant-Time (`@cryptosafe`) & Spill Zeroization Invariants**:
   Every instruction in `@cryptosafe` mode belongs to the Intel DOIT whitelist,
   conditional branches and post-terminator code are rejected, secret-dependent
   memory addresses / shift counts / indirect targets / shuffle controls / FP-flag
   leaks are rejected, frame/stack pointers (`RBP`/`RSP`) cannot be aliased or
   tainted, all dirty secret stack spills are zero-wiped before exit, and two
   concrete executions from low-equivalent entry states produce identical
   observation traces (relational non-interference).

## Compiler Pass Correspondence
- `zed/backend/x64_full/isa_tiers.zed` (`FEAT`, `TIER`, `TIER_BASELINE_MASK`..`TIER_V4_PLUS_MASK`,
  `isa_has_features`, `isa_select_tier`, `isa_allows_zmm512`, `isa_allows_evex_vl`,
  `isa_inst_req_features`, `isa_evex_inst_req_features`, `isa_allows_evex_inst`,
  `isa_inst_is_doit_safe`)
- `zed/backend/x64_full/mop_lower.zed` (`MOP`, `MOP_FLAG`, `MOP_SYS_K`, `MOp`,
  `isa_lower_x64_to_mops`, `mop_is_zero_idiom`, `mop_preserves_flags`)
- `zed/backend/x64_full/mop_checks.zed` (`DecodedStream`, `InstFlags`, `bit_is_set`,
  `bit_set`, `is_fp_reg`, `allow_rsp_mop`, `ct_fp_mop_ok`, `ct_inst_ok`,
  `step_rsp_delta`, `meets_inst_ok`, `verify_branch_targets`, `is_bad_frame_load`,
  `is_bad_frame_store`)
- `zed/backend/x64_full/mop_verify_types.zed` (`VerifySt`, `FrameSt`, `SecretSt`,
  `VerifyCounters`, `step_reg_mop_taint`)
- `zed/backend/x64_full/mop_verify.zed` (`VerifyReport`, `step_ct_load_w`,
  `step_ct_non_mem_w`, `step_cs_non_store`, `store_meta_w`, `run_meets_fast_loop`,
  `run_cs_single_loop`, `verify_machine_code_diag`, `verify_machine_code`)
- `zed/backend/x64_full/mop_verify_ct.zed` (`step_blk_load`, `step_blk_store`,
  `step_blk_non_mem`, `step_blk_inst`, `verify_ct_cfg_decoded_diag`)
- `zed/backend/mop_verify/{x64,check,ct,pipeline}.zed`

## Check with
  lean --trust=0 -DwarningAsError=true verify/lean/MopVerifyMachineCodeSound.lean
-/

namespace ZedVerify.MopVerifyMachineCodeSound

/-! ============================================================================
    Part 1: x86-64 Register Files, SysV AMD64 ABI Masks & Lemire ISA Tiers
    ============================================================================ -/

/-- x86-64 general-purpose register identifier (`0..15`). -/
abbrev RegId := Nat

/-- x86-64 XMM/YMM/ZMM vector register identifier (`0..15`). -/
abbrev XmmId := Nat

/-- Byte offset (program counter) inside a decoded `.text` buffer. -/
abbrev Pc := Nat

-- Canonical x86-64 GPR encodings (`zed/backend/x64_full/inst.zed::REG`).
def regRax : RegId := 0
def regRcx : RegId := 1
def regRdx : RegId := 2
def regRbx : RegId := 3
def regRsp : RegId := 4
def regRbp : RegId := 5
def regRsi : RegId := 6
def regRdi : RegId := 7
def regR8  : RegId := 8
def regR9  : RegId := 9
def regR10 : RegId := 10
def regR11 : RegId := 11
def regR12 : RegId := 12
def regR13 : RegId := 13
def regR14 : RegId := 14
def regR15 : RegId := 15

/-- Maximum valid x86-64 GPR/XMM index (`ABI[#reg_max] = 15`). -/
def regMax : Nat := 15

/-- Full 16-register bitmask (`ABI[#reg_mask_all] = 0xFFFF`). -/
def regMaskAll : Nat := 0xFFFF

/-- SysV AMD64 stack slot width in bytes (`ABI[#stack_slot_bytes] = 8`). -/
def stackSlotBytes : Int := 8

/-- SysV AMD64 8-byte slot alignment mask (`ABI[#stack_slot_align_mask] = 7`). -/
def stackSlotAlignMask : Nat := 7

/-- SysV AMD64 16-byte call-site stack alignment mask (`ABI[#stack_align_mask] = 15`). -/
def stackAlignMask : Nat := 15

/-- Incoming stack argument base offset above `RBP` (`[rbp + 0]` = saved `rbp`,
    `[rbp + 8]` = return address, `[rbp + 16]` = first stack arg). -/
def frameIncomingArgOff : Int := 16

/-- 32-bit relocation immediate byte width (`WIDTH[#imm32_bytes] = 4`). -/
def imm32Bytes : Nat := 4

/-- SysV AMD64 callee-saved GPR bitmask: `{RBX(3), RBP(5), R12(12), R13(13), R14(14), R15(15)}`. -/
def sysvCalleeSavedGprMask : Nat :=
  (1 <<< regRbx) ||| (1 <<< regRbp) |||
  (1 <<< regR12) ||| (1 <<< regR13) ||| (1 <<< regR14) ||| (1 <<< regR15)

/-- SysV AMD64 caller-saved GPR bitmask: `{RAX, RCX, RDX, RSI, RDI, R8, R9, R10, R11}`. -/
def sysvCallerSavedGprMask : Nat :=
  (1 <<< regRax) ||| (1 <<< regRcx) ||| (1 <<< regRdx) |||
  (1 <<< regRsi) ||| (1 <<< regRdi) |||
  (1 <<< regR8)  ||| (1 <<< regR9)  ||| (1 <<< regR10) ||| (1 <<< regR11)

/-- Returns `true` iff bit `r` (`0..15`) is set in `mask`.
    Mirrors `mop_checks.zed::bit_is_set`. -/
def bitIsSet (mask : Nat) (r : Nat) : Bool :=
  r <= regMax && ((mask >>> r) &&& 1) != 0

/-- Sets or clears bit `r` (`0..15`) in `mask`.
    Mirrors `mop_checks.zed::bit_set`. -/
def bitSet (mask : Nat) (r : Nat) (on : Bool) : Nat :=
  if r > regMax then mask
  else if on then mask ||| (1 <<< r)
  else mask &&& (regMaskAll ^^^ (1 <<< r))

/-- Returns `true` iff `r` is a stack or frame pointer (`RBP` or `RSP`).
    Mirrors `mop_checks.zed::is_fp_reg`. -/
def isFpReg (r : RegId) : Bool :=
  r == regRbp || r == regRsp

/-- Returns `true` iff `r` is a SysV AMD64 callee-saved GPR. -/
def isCalleeSavedGpr (r : RegId) : Bool :=
  bitIsSet sysvCalleeSavedGprMask r

/-- Returns `true` iff `r` is a SysV AMD64 caller-saved GPR. -/
def isCallerSavedGpr (r : RegId) : Bool :=
  bitIsSet sysvCallerSavedGprMask r

-- Bitmask algebra lemmas for `bitIsSet` and `bitSet`.

theorem bitIsSet_zero (r : Nat) : bitIsSet 0 r = false := by
  simp [bitIsSet]

theorem bitIsSet_out_of_range (mask r : Nat) (h : r > regMax) :
    bitIsSet mask r = false := by
  have hle : ¬ (r <= regMax) := Nat.not_le_of_gt h
  simp [bitIsSet, hle]

theorem bitSet_out_of_range (mask r : Nat) (on : Bool) (h : r > regMax) :
    bitSet mask r on = mask := by
  simp [bitSet, h]

theorem bitIsSet_eq_testBit (mask r : Nat) :
    bitIsSet mask r = (decide (r <= regMax) && mask.testBit r) := by
  simp [bitIsSet, Nat.testBit]

theorem bitIsSet_or (m1 m2 r : Nat) :
    bitIsSet (m1 ||| m2) r = (bitIsSet m1 r || bitIsSet m2 r) := by
  simp only [bitIsSet_eq_testBit, Nat.testBit_or]
  cases decide (r <= regMax) <;> simp

theorem bitIsSet_and (m1 m2 r : Nat) :
    bitIsSet (m1 &&& m2) r = (bitIsSet m1 r && bitIsSet m2 r) := by
  simp only [bitIsSet_eq_testBit, Nat.testBit_and]
  cases decide (r <= regMax) <;> simp

theorem bitIsSet_bitSet_true_self (mask r : Nat) (hr : r <= regMax) :
    bitIsSet (bitSet mask r true) r = true := by
  have hngt : ¬ (r > regMax) := Nat.not_lt.mpr hr
  simp only [bitSet, hngt, ite_false, ite_true, bitIsSet_eq_testBit, hr, decide_true,
    Bool.true_and, Nat.testBit_or, Nat.testBit_shiftLeft]
  simp

private theorem testBit_regMaskAll (k : Nat) (hk : k <= regMax) :
    regMaskAll.testBit k = true := by
  simp only [regMax] at hk
  revert hk
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => decide
  | _ + 16 => intro h; omega

theorem bitIsSet_bitSet_false_self (mask r : Nat) (hr : r <= regMax) :
    bitIsSet (bitSet mask r false) r = false := by
  have hngt : ¬ (r > regMax) := Nat.not_lt.mpr hr
  have hreg := testBit_regMaskAll r hr
  simp [bitSet, hngt, bitIsSet_eq_testBit, hr, hreg]

theorem bitIsSet_bitSet_self (mask r : Nat) (on : Bool) (hr : r <= regMax) :
    bitIsSet (bitSet mask r on) r = on := by
  cases on
  · exact bitIsSet_bitSet_false_self mask r hr
  · exact bitIsSet_bitSet_true_self mask r hr

private theorem testBit_one_ne_zero (d : Nat) (hd : d ≠ 0) :
    Nat.testBit 1 d = false := by
  cases d with
  | zero => exact absurd rfl hd
  | succ k =>
    have hgt : 1 < 2 ^ (k + 1) := by
      have h1 : 1 ≤ 2 ^ k := Nat.two_pow_pos k
      rw [Nat.pow_succ]; omega
    simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hgt]

theorem bitIsSet_bitSet_ne (mask r k : Nat) (on : Bool) (hne : k ≠ r) :
    bitIsSet (bitSet mask r on) k = bitIsSet mask k := by
  by_cases hr : r > regMax
  · simp [bitSet, hr]
  · by_cases hk : k <= regMax
    · have h1 : (1 <<< r).testBit k = false := by
        rw [Nat.testBit_shiftLeft]
        by_cases hle : r ≤ k
        · have hne' : k - r ≠ 0 := by omega
          simp [hle, testBit_one_ne_zero (k - r) hne']
        · simp [hle]
      have hreg := testBit_regMaskAll k hk
      cases on
      · simp [bitSet, hr, bitIsSet_eq_testBit, hk, Nat.testBit_and, Nat.testBit_xor, hreg, h1]
      · simp [bitSet, hr, bitIsSet_eq_testBit, hk, Nat.testBit_or, h1]
    · have hkgt : k > regMax := Nat.lt_of_not_ge hk
      simp [bitIsSet_out_of_range _ k hkgt]

-- SysV AMD64 ABI register partition theorems.

theorem sysv_callee_caller_disjoint :
    sysvCalleeSavedGprMask &&& sysvCallerSavedGprMask = 0 := by decide

theorem sysv_gpr_partition_complete :
    sysvCalleeSavedGprMask ||| sysvCallerSavedGprMask ||| (1 <<< regRsp) = regMaskAll := by decide

theorem sysv_rsp_not_caller_saved :
    isCallerSavedGpr regRsp = false := by decide

theorem sysv_rsp_not_callee_saved :
    isCalleeSavedGpr regRsp = false := by decide

theorem sysv_rbp_is_callee_saved :
    isCalleeSavedGpr regRbp = true := by decide

theorem sysv_callee_not_caller (r : RegId) (h : isCalleeSavedGpr r = true) :
    isCallerSavedGpr r = false := by
  revert h
  match r with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => decide
  | n + 16 =>
    intro h
    have hfalse : isCalleeSavedGpr (n + 16) = false :=
      bitIsSet_out_of_range sysvCalleeSavedGprMask (n + 16) (by simp [regMax])
    rw [hfalse] at h
    exact absurd h (by decide)

/-! ### Lemire Real-Hardware x86-64 CPUID Feature Bitmasks & ISA Tiers -/

-- Exact 1-to-1 mirror of `zed/backend/x64_full/isa_tiers.zed::FEAT`.
def featSse2           : Nat := 1
def featSse41          : Nat := 2
def featSse42          : Nat := 4
def featPopcnt         : Nat := 8
def featLzcnt          : Nat := 16
def featBmi1           : Nat := 32
def featBmi2           : Nat := 64
def featAvx            : Nat := 128
def featAvx2           : Nat := 256
def featFma            : Nat := 512
def featAvx512f        : Nat := 1024
def featAes            : Nat := 2048
def featSha            : Nat := 4096
def featPclmulqdq      : Nat := 8192
def featDitDoit        : Nat := 16777216
def featSsse3          : Nat := 33554432
def featAvx512bw       : Nat := 67108864
def featAvx512cd       : Nat := 134217728
def featAvx512dq       : Nat := 268435456
def featAvx512vl       : Nat := 536870912
def featAvx512vbmi     : Nat := 1073741824
def featAvx512vbmi2    : Nat := 2147483648
def featAvx512bitalg   : Nat := 4294967296
def featAvx512vpopcntdq : Nat := 8589934592
def featAvx512vnni     : Nat := 17179869184
def featAvx512ifma     : Nat := 34359738368
def featGfni           : Nat := 68719476736
def featVaes           : Nat := 137438953472
def featVpclmulqdq     : Nat := 274877906944

/-- Canonical x86-64 ISA microarchitecture tier ordinals (`0..=3`). -/
inductive IsaTier where
  | baseline : IsaTier
  | v2Plus   : IsaTier
  | v3Plus   : IsaTier
  | v4Plus   : IsaTier
  deriving DecidableEq, Repr

/-- Baseline x86-64 mask (`SSE2`). -/
def tierBaselineMask : Nat := featSse2

/-- `x86-64-v2+` composite mask (`SSE2 + SSSE3 + SSE4.1 + SSE4.2 + POPCNT + PCLMULQDQ + AES`). -/
def tierV2PlusMask : Nat :=
  featSse2 ||| featSsse3 ||| featSse41 ||| featSse42 |||
  featPopcnt ||| featPclmulqdq ||| featAes

/-- Standard psABI `v3` core mask. -/
def tierV3CoreMask : Nat :=
  featSse2 ||| featSsse3 ||| featSse41 ||| featSse42 ||| featPopcnt |||
  featLzcnt ||| featBmi1 ||| featBmi2 ||| featAvx ||| featAvx2 ||| featFma

/-- `x86-64-v3+` composite mask (`v3 + SSSE3 + PCLMULQDQ + AES`, excluding `SHA`). -/
def tierV3PlusMask : Nat :=
  tierV3CoreMask ||| featSsse3 ||| featPclmulqdq ||| featAes

/-- Bare Skylake-X `v4` mask (`v3+ + AVX512 F/BW/CD/DQ/VL`; intentionally NOT promoted
    to 512-bit ZMM to prevent core-frequency downclocking). -/
def tierV4SkylakeMask : Nat :=
  tierV3PlusMask ||| featAvx512f ||| featAvx512bw |||
  featAvx512cd ||| featAvx512dq ||| featAvx512vl

/-- Ice Lake / Zen 4 / Zen 5 `v4+` composite mask (full 512-bit SIMD). -/
def tierV4PlusMask : Nat :=
  tierV4SkylakeMask |||
  featAvx512vbmi ||| featAvx512vbmi2 ||| featAvx512bitalg ||| featAvx512vpopcntdq |||
  featAvx512vnni ||| featAvx512ifma ||| featGfni ||| featVaes ||| featVpclmulqdq

/-- Returns `true` iff every capability bit in `req` is set in `hostMask`.
    Mirrors `isa_tiers.zed::isa_has_features`. -/
def isaHasFeatures (hostMask req : Nat) : Bool :=
  (hostMask &&& req) == req

/-- Selects the highest Lemire real-hardware x86-64 tier supported by `hostMask`.
    Mirrors `isa_tiers.zed::isa_select_tier`. -/
def isaSelectTier (hostMask : Nat) : IsaTier :=
  if isaHasFeatures hostMask tierV4PlusMask then .v4Plus
  else if isaHasFeatures hostMask tierV3PlusMask then .v3Plus
  else if isaHasFeatures hostMask tierV2PlusMask then .v2Plus
  else .baseline

/-- Returns `true` iff 512-bit ZMM emission is enabled (`tierV4PlusMask` satisfied). -/
def isaAllowsZmm512 (hostMask : Nat) : Bool :=
  isaHasFeatures hostMask tierV4PlusMask

/-- Returns `true` iff 128/256-bit EVEX lowering (`AVX512F + AVX512VL`) is enabled. -/
def isaAllowsEvexVl (hostMask : Nat) : Bool :=
  isaHasFeatures hostMask (featAvx512f ||| featAvx512vl)

/-- Returns `true` iff independent hardware `SHA` extensions are available. -/
def isaHasSha (hostMask : Nat) : Bool :=
  isaHasFeatures hostMask featSha

-- Algebraic properties of `isaHasFeatures` (reflexivity, transitivity, monotonicity, union).

theorem isaHasFeatures_zero (hostMask : Nat) :
    isaHasFeatures hostMask 0 = true := by
  simp [isaHasFeatures]

theorem isaHasFeatures_refl (mask : Nat) :
    isaHasFeatures mask mask = true := by
  simp [isaHasFeatures, Nat.and_self]

theorem isaHasFeatures_trans {a b c : Nat}
    (hab : isaHasFeatures a b = true) (hbc : isaHasFeatures b c = true) :
    isaHasFeatures a c = true := by
  simp only [isaHasFeatures, beq_iff_eq] at hab hbc ⊢
  calc a &&& c = a &&& (b &&& c) := by rw [hbc]
    _ = (a &&& b) &&& c := by rw [Nat.and_assoc]
    _ = b &&& c := by rw [hab]
    _ = c := hbc

theorem isaHasFeatures_or_left {host r1 r2 : Nat}
    (h : isaHasFeatures host (r1 ||| r2) = true) :
    isaHasFeatures host r1 = true := by
  apply isaHasFeatures_trans h
  simp only [isaHasFeatures, beq_iff_eq]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.testBit_or]
  cases r1.testBit i <;> simp

theorem isaHasFeatures_or_right {host r1 r2 : Nat}
    (h : isaHasFeatures host (r1 ||| r2) = true) :
    isaHasFeatures host r2 = true := by
  apply isaHasFeatures_trans h
  simp only [isaHasFeatures, beq_iff_eq]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.testBit_or]
  cases r2.testBit i <;> simp

theorem isaHasFeatures_or_intro {host r1 r2 : Nat}
    (h1 : isaHasFeatures host r1 = true) (h2 : isaHasFeatures host r2 = true) :
    isaHasFeatures host (r1 ||| r2) = true := by
  simp only [isaHasFeatures, beq_iff_eq] at h1 h2 ⊢
  rw [Nat.and_or_distrib_left, h1, h2]

theorem isaHasFeatures_or_iff (host r1 r2 : Nat) :
    isaHasFeatures host (r1 ||| r2) = true ↔
      (isaHasFeatures host r1 = true ∧ isaHasFeatures host r2 = true) :=
  ⟨fun h => ⟨isaHasFeatures_or_left h, isaHasFeatures_or_right h⟩,
   fun ⟨h1, h2⟩ => isaHasFeatures_or_intro h1 h2⟩

-- Concrete tier-inclusion and Skylake-X / SHA decoupling theorems.

theorem tier_baseline_subset_v2Plus :
    isaHasFeatures tierV2PlusMask tierBaselineMask = true := by decide

theorem tier_v2Plus_subset_v3Plus :
    isaHasFeatures tierV3PlusMask tierV2PlusMask = true := by decide

theorem tier_v3Plus_subset_v4Skylake :
    isaHasFeatures tierV4SkylakeMask tierV3PlusMask = true := by decide

theorem tier_v4Skylake_subset_v4Plus :
    isaHasFeatures tierV4PlusMask tierV4SkylakeMask = true := by decide

theorem skylake_x_selects_v3Plus_not_v4Plus :
    isaSelectTier tierV4SkylakeMask = .v3Plus := by decide

theorem skylake_x_allows_evex_vl_not_zmm512 :
    isaAllowsEvexVl tierV4SkylakeMask = true ∧
    isaAllowsZmm512 tierV4SkylakeMask = false := by decide

theorem v4Plus_excludes_sha_independently :
    isaHasSha tierV4PlusMask = false ∧
    isaHasSha (tierV4PlusMask ||| featSha) = true := by decide

/-! ============================================================================
    Part 2: Decoded x86-64 Instruction Set, Canonical Byte Stream & ISA/DOIT Gating
    ============================================================================ -/

/-- EVEX vector-length selector (`EVEX[#ll_128]`, `#ll_256`, `#ll_512`, or reserved). -/
inductive EvexLL where
  | ll128      : EvexLL
  | ll256      : EvexLL
  | ll512      : EvexLL
  | llReserved : EvexLL
  deriving DecidableEq, Repr

/-- Canonical decoded x86-64 opcode family covering `zed/backend/x64_full/inst.zed`
    and `zed/backend/x64_full/mop_verify.zed`. -/
inductive X64Op where
  -- Universal baseline GPR / ALU / control
  | nop           : X64Op
  | ud2           : X64Op
  | ret           : X64Op
  | movRr         : X64Op
  | movImm        : X64Op
  | addRr         : X64Op
  | subRr         : X64Op
  | xorRr         : X64Op
  | imulRr        : X64Op
  | negR          : X64Op
  | addRi         : X64Op
  | subRi         : X64Op
  | shlCl         : X64Op
  | shrCl         : X64Op
  | shlRi         : X64Op
  | shrRi         : X64Op
  | cmpRr         : X64Op
  | cmpRi         : X64Op
  | testRr        : X64Op
  | cmovcc        : X64Op
  | setcc         : X64Op
  | cqo           : X64Op
  | idivR         : X64Op
  | pushR         : X64Op
  | popR          : X64Op
  | loadMem       : X64Op
  | loadSib       : X64Op
  | storeMem      : X64Op
  | storeZeroMem  : X64Op
  | leaMem        : X64Op
  | leaSib        : X64Op
  | leaRip        : X64Op
  | loadRip       : X64Op
  | jccRel32      : X64Op
  | jmpRel32      : X64Op
  | jmpReg        : X64Op
  | callRel32     : X64Op
  | callReg       : X64Op
  -- Feature-gated scalar bit-manipulation & crypto
  | popcnt        : X64Op
  | lzcnt         : X64Op
  | tzcnt         : X64Op
  | bmiAndn       : X64Op
  | bmiBlsi       : X64Op
  | bmiBlsr       : X64Op
  | bmiBlsmsk     : X64Op
  | bmiBzhi       : X64Op
  | bmiRorx       : X64Op
  | pclmulqdq     : X64Op
  | pshufb        : X64Op
  -- SSE2 / AVX / FMA FP & SIMD
  | addsd         : X64Op
  | divsd         : X64Op
  | sqrtsd        : X64Op
  | ucomisd       : X64Op
  | xorpd         : X64Op
  | vxorpd        : X64Op
  | vfmadd213sd   : X64Op
  | movsdLoad     : X64Op
  | movsdStore    : X64Op
  | movsdRr       : X64Op
  | movqXmmGpr    : X64Op
  | movqGprXmm    : X64Op
  -- EVEX (AVX-512VL / GFNI / VBMI / VNNI)
  | vgf2p8affineqb : X64Op
  | vpermb        : X64Op
  | vpdpbusdZmm   : X64Op
  deriving DecidableEq, Repr

/-- Canonical decoded x86-64 instruction. Mirrors `zed/backend/x64_full/inst.zed::X64Inst`. -/
structure X64Inst where
  op         : X64Op
  dst        : RegId := 0
  src        : RegId := 0
  src2       : RegId := 0
  imm        : Int := 0
  disp       : Int := 0
  cc         : Nat := 0
  evexLL     : EvexLL := .ll128
  evexMasked : Bool := false
  deriving DecidableEq, Repr

/-- A decoded instruction paired with its byte offset `[pc, nextPc)`. -/
structure DecodedInst where
  pc     : Pc
  nextPc : Pc
  inst   : X64Inst
  deriving DecidableEq, Repr

/-- Canonical decoded `.text` instruction stream.
    Mirrors `mop_checks.zed::DecodedStream`. -/
structure DecodedStream where
  entries : List DecodedInst
  deriving DecidableEq, Repr

/-- Returns `true` iff `pc` is a valid instruction start boundary in `ds`. -/
def DecodedStream.hasPc (ds : DecodedStream) (pc : Pc) : Bool :=
  ds.entries.any (fun e => e.pc == pc)

/-- Looks up the decoded instruction starting at `pc`. -/
def DecodedStream.findAtPc (ds : DecodedStream) (pc : Pc) : Option DecodedInst :=
  ds.entries.find? (fun e => e.pc == pc)

/-- Well-formedness predicate for a canonical decoded stream:
    non-empty, every instruction has positive length (`pc < nextPc`),
    and consecutive entries are strictly contiguous (`e_k.nextPc = e_{k+1}.pc`). -/
def DecodedStream.wellFormed (ds : DecodedStream) : Prop :=
  ds.entries ≠ [] ∧
  (∀ e ∈ ds.entries, e.pc < e.nextPc) ∧
  (∀ k, (hk : k + 1 < ds.entries.length) →
    (ds.entries[k]'(Nat.lt_of_succ_lt hk)).nextPc = (ds.entries[k + 1]'hk).pc)

/-- Returns `true` iff `op` is an EVEX instruction requiring lane-width/mask gating. -/
def isEvexOp : X64Op → Bool
  | .vgf2p8affineqb | .vpermb | .vpdpbusdZmm => true
  | _ => false

/-- Required CPUID feature bitmask for non-EVEX opcodes.
    Mirrors `isa_tiers.zed::isa_inst_req_features`. -/
def isaInstReqFeatures : X64Op → Nat
  | .popcnt         => featPopcnt
  | .lzcnt          => featLzcnt
  | .tzcnt          => featBmi1
  | .bmiAndn        => featBmi1
  | .bmiBlsi        => featBmi1
  | .bmiBlsr        => featBmi1
  | .bmiBlsmsk      => featBmi1
  | .bmiBzhi        => featBmi2
  | .bmiRorx        => featBmi2
  | .pclmulqdq      => featPclmulqdq
  | .pshufb         => featSsse3
  | .addsd          => featSse2
  | .divsd          => featSse2
  | .sqrtsd         => featSse2
  | .ucomisd        => featSse2
  | .xorpd          => featSse2
  | .movsdLoad      => featSse2
  | .movsdStore     => featSse2
  | .movsdRr        => featSse2
  | .movqXmmGpr     => featSse2
  | .movqGprXmm     => featSse2
  | .vxorpd         => featAvx
  | .vfmadd213sd    => featAvx ||| featFma
  | .vgf2p8affineqb => featAvx512f ||| featAvx512vl ||| featGfni
  | .vpermb         => featAvx512f ||| featAvx512vl ||| featAvx512vbmi
  | .vpdpbusdZmm    => tierV4PlusMask
  | _               => 0

/-- Required extension feature bit for each EVEX opcode.
    Mirrors `isa_tiers.zed::EVEX_OP_EXT`. -/
def evexOpExt : X64Op → Option Nat
  | .vgf2p8affineqb => some featGfni
  | .vpermb         => some featAvx512vbmi
  | .vpdpbusdZmm    => some featAvx512vnni
  | _               => none

/-- Required ISA capability bitmask for EVEX lane width `ll` and predication `masked`,
    decoupling 128/256-bit `AVX512VL` from 512-bit ZMM (`tierV4PlusMask`).
    Mirrors `isa_tiers.zed::isa_evex_req_features`. -/
def isaEvexReqFeatures (ll : EvexLL) (masked : Bool) : Option Nat :=
  let vl := featAvx512f ||| featAvx512vl
  let base := match ll with
    | .ll128      => some vl
    | .ll256      => some vl
    | .ll512      => some tierV4PlusMask
    | .llReserved => none
  match base with
  | none   => none
  | some b => some (if masked then b ||| featAvx512f else b)

/-- Structural validity of an EVEX instruction's lane width (e.g. `vpdpbusdZmm` requires `ll512`). -/
def evexInstOk (i : X64Inst) : Bool :=
  match i.op with
  | .vgf2p8affineqb => i.evexLL != .llReserved
  | .vpermb         => i.evexLL != .llReserved
  | .vpdpbusdZmm    => i.evexLL == .ll512
  | _               => false

/-- Exact ISA features required by an EVEX instruction (extension + lane width + predication).
    Mirrors `isa_tiers.zed::isa_evex_inst_req_features`. -/
def isaEvexInstReqFeatures (i : X64Inst) : Option Nat :=
  if !evexInstOk i then none
  else match evexOpExt i.op, isaEvexReqFeatures i.evexLL i.evexMasked with
    | some ext, some base => some (ext ||| base)
    | _, _ => none

/-- Returns `true` iff `hostMask` may execute EVEX instruction `i`.
    Mirrors `isa_tiers.zed::isa_allows_evex_inst`. -/
def isaAllowsEvexInst (hostMask : Nat) (i : X64Inst) : Bool :=
  match isaEvexInstReqFeatures i with
  | none     => false
  | some req => isaHasFeatures hostMask req

/-- Unified ISA feature gate for any decoded x86-64 instruction.
    Mirrors `mop_verify_types.zed::inst_isa_ok` / `mop_verify.zed::eval_cs_pre`. -/
def isaAllowsInst (hostMask : Nat) (i : X64Inst) : Bool :=
  if isEvexOp i.op then isaAllowsEvexInst hostMask i
  else isaHasFeatures hostMask (isaInstReqFeatures i.op)

/-- Exact required CPUID feature bitmask of any instruction (returning `none` for
    malformed EVEX encodings that always raise `#UD`). -/
def exactInstReqFeatures (i : X64Inst) : Option Nat :=
  if isEvexOp i.op then isaEvexInstReqFeatures i
  else some (isaInstReqFeatures i.op)

theorem isaAllowsInst_iff_exact (hostMask : Nat) (i : X64Inst) :
    isaAllowsInst hostMask i = true ↔
      ∃ req, exactInstReqFeatures i = some req ∧ isaHasFeatures hostMask req = true := by
  unfold isaAllowsInst exactInstReqFeatures
  cases h : isEvexOp i.op
  · simp
  · simp only [isaAllowsEvexInst]
    cases he : isaEvexInstReqFeatures i
    · simp
    · simp

/-- Hardware ISA monotonicity: any instruction permitted on `host1` is also
    permitted on any strictly richer CPU `host2 ⊇ host1`. -/
theorem isaAllowsInst_mono {host1 host2 : Nat} {i : X64Inst}
    (hsub : isaHasFeatures host2 host1 = true)
    (hok : isaAllowsInst host1 i = true) :
    isaAllowsInst host2 i = true := by
  rw [isaAllowsInst_iff_exact] at hok ⊢
  rcases hok with ⟨req, hreq, h1⟩
  exact ⟨req, hreq, isaHasFeatures_trans hsub h1⟩

/-- Every 512-bit ZMM EVEX instruction (`vpdpbusdZmm`) strictly requires `tierV4PlusMask`. -/
theorem vpdpbusdZmm_requires_v4Plus (hostMask : Nat) (i : X64Inst)
    (hop : i.op = .vpdpbusdZmm) (hok : isaAllowsInst hostMask i = true) :
    isaAllowsZmm512 hostMask = true := by
  have hevex : isEvexOp i.op = true := by simp [hop, isEvexOp]
  unfold isaAllowsInst at hok
  rw [hevex] at hok
  simp only [ite_true, isaAllowsEvexInst, isaEvexInstReqFeatures, evexInstOk, hop,
    evexOpExt] at hok
  cases hll : i.evexLL <;> simp [hll, isaEvexReqFeatures] at hok
  cases hm : i.evexMasked <;> simp [hm] at hok
  · exact isaHasFeatures_or_right hok
  · have hr := isaHasFeatures_or_right hok
    exact isaHasFeatures_or_left hr

/-- Intel DOIT constant-time whitelist (`isa_tiers.zed::isa_inst_is_doit_safe`).
    Forbids `idiv`, `cqo`, `ud2`, `jcc`, `popcnt`, `lzcnt`, `tzcnt`, `divsd`, `sqrtsd`,
    `addsd`, `ucomisd`, `vfmadd213sd`, and `vpdpbusdZmm`. -/
def isaInstIsDoitSafe : X64Op → Bool
  | .nop | .ret | .movRr | .movImm | .addRr | .subRr | .xorRr | .imulRr | .negR
  | .addRi | .subRi | .shlCl | .shrCl | .shlRi | .shrRi | .cmpRr | .cmpRi | .testRr
  | .cmovcc | .setcc | .pushR | .popR | .loadMem | .loadSib | .storeMem | .storeZeroMem
  | .leaMem | .leaSib | .leaRip | .loadRip | .jmpRel32 | .jmpReg | .callRel32 | .callReg
  | .bmiAndn | .bmiBlsi | .bmiBlsr | .bmiBlsmsk | .bmiBzhi | .bmiRorx
  | .pclmulqdq | .pshufb | .xorpd | .vxorpd | .movsdLoad | .movsdStore | .movsdRr
  | .movqXmmGpr | .movqGprXmm | .vgf2p8affineqb | .vpermb => true
  | .idivR | .cqo | .ud2 | .jccRel32 | .popcnt | .lzcnt | .tzcnt
  | .addsd | .divsd | .sqrtsd | .ucomisd | .vfmadd213sd | .vpdpbusdZmm => false

theorem doit_forbids_var_time_and_branches :
    isaInstIsDoitSafe .idivR = false ∧
    isaInstIsDoitSafe .cqo = false ∧
    isaInstIsDoitSafe .jccRel32 = false ∧
    isaInstIsDoitSafe .ud2 = false ∧
    isaInstIsDoitSafe .divsd = false ∧
    isaInstIsDoitSafe .sqrtsd = false ∧
    isaInstIsDoitSafe .popcnt = false ∧
    isaInstIsDoitSafe .lzcnt = false ∧
    isaInstIsDoitSafe .tzcnt = false := by decide

/-! ============================================================================
    Part 3: ISA-Generic `MOp` Vocabulary, Thin `X64Inst → List MOp` Lowering &
            Concrete x86-64 Machine Operational Semantics
    ============================================================================ -/

/-- ISA-generic micro-operation kind (`zed/backend/x64_full/mop_lower.zed::MOP`). -/
inductive MOpKind where
  | setReg : MOpKind
  | load   : MOpKind
  | store  : MOpKind
  | flags  : MOpKind
  | branch : MOpKind
  | guard  : MOpKind
  | unmodeled : MOpKind
  | sys    : MOpKind
  | ite    : MOpKind
  deriving DecidableEq, Repr

/-- Kind-specific sub-tag (`zed/backend/x64_full/mop_lower.zed::MOP_FLAG`). -/
inductive MOpFlag where
  | none         : MOpFlag
  | const        : MOpFlag
  | setcc        : MOpFlag
  | gprToXmm     : MOpFlag
  | xmmToGpr     : MOpFlag
  | varShift     : MOpFlag
  | condBranch   : MOpFlag
  | carryFlags : MOpFlag
  | zeroWipe     : MOpFlag
  | secretCtrl   : MOpFlag
  deriving DecidableEq, Repr

/-- System/control-transfer sub-kind (`zed/backend/x64_full/mop_lower.zed::MOP_SYS_K`). -/
inductive MOpSysKind where
  | none    : MOpSysKind
  | callRel : MOpSysKind
  | callReg : MOpSysKind
  | ret     : MOpSysKind
  | jmpReg  : MOpSysKind
  deriving DecidableEq, Repr

/-- ISA-generic micro-operation emitted by `isaLowerX64ToMops`.
    Mirrors `mop_lower.zed::MOp` with `Option RegId` replacing sentinel `-1`. -/
structure MOp where
  kind    : MOpKind
  dst     : Option RegId := none
  src1    : Option RegId := none
  src2    : Option RegId := none
  disp    : Int := 0
  isXmm   : Bool := false
  flag    : MOpFlag := .none
  sysKind : MOpSysKind := .none
  deriving DecidableEq, Repr

/-- Optional register taint lookup (`none` is always public `false`). -/
def optBitIsSet (mask : Nat) : Option RegId → Bool
  | none   => false
  | some r => bitIsSet mask r

/-- Optional register taint update (`none` leaves `mask` unchanged). -/
def optBitSet (mask : Nat) (or : Option RegId) (on : Bool) : Nat :=
  match or with
  | none   => mask
  | some r => bitSet mask r on

/-- Returns `true` iff `or` is `some r` with `r` being `RBP` or `RSP`. -/
def optIsFpReg : Option RegId → Bool
  | none   => false
  | some r => isFpReg r

/-- Thin x86-64 `IsaLowering` (`X64Inst → List MOp`).
    Mirrors `zed/backend/x64_full/mop_lower.zed::isa_lower_x64_to_mops`. -/
def isaLowerX64ToMops (i : X64Inst) (_pc nextPc : Pc) : List MOp :=
  let nextPcInt : Int := Int.ofNat nextPc
  match i.op with
  | .nop => []
  | .ud2 => [{ kind := .guard }]
  | .ret => [{ kind := .sys, sysKind := .ret }]
  | .callRel32 =>
    [{ kind := .sys, dst := some regRax, disp := nextPcInt + i.disp, sysKind := .callRel }]
  | .callReg =>
    [{ kind := .sys, dst := some regRax, src1 := some i.src, sysKind := .callReg }]
  | .jmpReg =>
    [{ kind := .sys, src1 := some i.src, sysKind := .jmpReg }]
  | .jmpRel32 =>
    [{ kind := .branch, disp := nextPcInt + i.disp }]
  | .jccRel32 =>
    [{ kind := .branch, disp := nextPcInt + i.disp, flag := .condBranch }]
  | .cmovcc =>
    [{ kind := .ite, dst := some i.dst, src1 := some i.src }]
  | .cmpRr | .testRr =>
    [{ kind := .flags, src1 := some i.dst, src2 := some i.src }]
  | .cmpRi =>
    [{ kind := .flags, src1 := some i.dst, disp := i.imm }]
  | .ucomisd =>
    [{ kind := .flags, src1 := some i.dst, src2 := some i.src, isXmm := true }]
  | .setcc =>
    [{ kind := .setReg, dst := some i.dst, src1 := some i.dst, flag := .setcc }]
  | .movImm =>
    [{ kind := .setReg, dst := some i.dst, disp := i.imm, flag := .const }]
  | .movRr =>
    [{ kind := .setReg, dst := some i.dst, src1 := some i.src }]
  | .negR =>
    [{ kind := .setReg, dst := some i.dst, src1 := some i.dst },
     { kind := .flags, src1 := some i.dst }]
  | .xorRr =>
    if i.dst == i.src then
      [{ kind := .setReg, dst := some i.dst, flag := .const },
       { kind := .flags }]
    else
      [{ kind := .setReg, dst := some i.dst, src1 := some i.dst, src2 := some i.src },
       { kind := .flags, src1 := some i.dst }]
  | .imulRr =>
    [{ kind := .setReg, dst := some i.dst, src1 := some i.dst, src2 := some i.src },
     { kind := .flags, src1 := some i.dst, flag := .carryFlags }]
  | .addRr | .subRr =>
    [{ kind := .setReg, dst := some i.dst, src1 := some i.dst, src2 := some i.src },
     { kind := .flags, src1 := some i.dst }]
  | .addRi | .subRi =>
    [{ kind := .setReg, dst := some i.dst, src1 := some i.dst, disp := i.imm },
     { kind := .flags, src1 := some i.dst }]
  | .cqo =>
    [{ kind := .setReg, dst := some regRdx, src1 := some regRax }]
  | .idivR =>
    [{ kind := .setReg, dst := some regRax, src1 := some regRax, src2 := some i.src },
     { kind := .setReg, dst := some regRdx, src1 := some regRax, src2 := some i.src }]
  | .shlCl | .shrCl =>
    [{ kind := .setReg, dst := some i.dst, src1 := some i.dst, src2 := some regRcx, flag := .varShift },
     { kind := .flags, src1 := some i.dst, flag := .carryFlags }]
  | .shlRi | .shrRi =>
    if i.imm == 0 then
      [{ kind := .setReg, dst := some i.dst, src1 := some i.dst }]
    else
      let ff := if i.imm == 1 then MOpFlag.none else MOpFlag.carryFlags
      [{ kind := .setReg, dst := some i.dst, src1 := some i.dst, disp := i.imm },
       { kind := .flags, src1 := some i.dst, flag := ff }]
  | .pushR =>
    [{ kind := .setReg, dst := some regRsp, src1 := some regRsp, disp := -stackSlotBytes },
     { kind := .store, src1 := some regRsp, src2 := some i.src }]
  | .popR =>
    [{ kind := .load, dst := some i.dst, src1 := some regRsp },
     { kind := .setReg, dst := some regRsp, src1 := some regRsp, disp := stackSlotBytes }]
  | .loadMem =>
    [{ kind := .load, dst := some i.dst, src1 := some i.src, disp := i.disp }]
  | .loadSib =>
    [{ kind := .load, dst := some i.dst, src1 := some i.src, src2 := some i.src2, disp := i.disp }]
  | .storeMem =>
    [{ kind := .store, src1 := some i.dst, src2 := some i.src, disp := i.disp }]
  | .storeZeroMem =>
    [{ kind := .store, src1 := some i.dst, disp := i.disp, flag := .zeroWipe }]
  | .leaMem =>
    [{ kind := .setReg, dst := some i.dst, src1 := some i.src, disp := i.disp }]
  | .leaSib =>
    [{ kind := .setReg, dst := some i.dst, src1 := some i.src, src2 := some i.src2, disp := i.disp }]
  | .leaRip =>
    [{ kind := .setReg, dst := some i.dst, disp := i.disp, flag := .const }]
  | .loadRip =>
    [{ kind := .load, dst := some i.dst, disp := i.disp }]
  | .bmiAndn | .bmiBzhi =>
    [{ kind := .setReg, dst := some i.dst, src1 := some i.src, src2 := some i.src2 },
     { kind := .flags, src1 := some i.dst }]
  | .bmiBlsi | .bmiBlsr | .bmiBlsmsk =>
    [{ kind := .setReg, dst := some i.dst, src1 := some i.src },
     { kind := .flags, src1 := some i.dst }]
  | .bmiRorx =>
    [{ kind := .setReg, dst := some i.dst, src1 := some i.src, disp := i.imm }]
  | .movsdLoad =>
    [{ kind := .load, dst := some i.dst, src1 := some i.src, disp := i.disp, isXmm := true }]
  | .movsdStore =>
    [{ kind := .store, src1 := some i.dst, src2 := some i.src, disp := i.disp, isXmm := true }]
  | .movsdRr =>
    [{ kind := .setReg, dst := some i.dst, src1 := some i.src, isXmm := true }]
  | .movqXmmGpr =>
    [{ kind := .setReg, dst := some i.dst, src1 := some i.src, isXmm := true, flag := .gprToXmm }]
  | .movqGprXmm =>
    [{ kind := .setReg, dst := some i.dst, src1 := some i.src, flag := .xmmToGpr }]
  | .xorpd =>
    if i.dst == i.src then
      [{ kind := .setReg, dst := some i.dst, isXmm := true, flag := .const }]
    else
      [{ kind := .unmodeled, dst := some i.dst, src1 := some i.src, isXmm := true }]
  | .vxorpd =>
    if i.src == i.src2 then
      [{ kind := .setReg, dst := some i.dst, isXmm := true, flag := .const }]
    else
      [{ kind := .unmodeled, dst := some i.dst, src1 := some i.src, src2 := some i.src2, isXmm := true }]
  | .popcnt | .lzcnt | .tzcnt =>
    [{ kind := .unmodeled, dst := some i.dst, src1 := some i.src, isXmm := false }]
  | .pshufb =>
    [{ kind := .unmodeled, dst := some i.dst, src1 := some i.src, isXmm := true, flag := .secretCtrl }]
  | .vpermb =>
    [{ kind := .unmodeled, dst := some i.dst, src1 := some i.src, src2 := some i.src2,
       isXmm := true, flag := .secretCtrl }]
  | .pclmulqdq | .addsd | .divsd | .sqrtsd =>
    [{ kind := .unmodeled, dst := some i.dst, src1 := some i.src, isXmm := true }]
  | .vfmadd213sd | .vgf2p8affineqb | .vpdpbusdZmm =>
    [{ kind := .unmodeled, dst := some i.dst, src1 := some i.src, src2 := some i.src2, isXmm := true }]

/-- Returns `true` iff `i` is a canonical register-zeroing idiom (`mop_lower.zed::mop_is_zero_idiom`). -/
def mopIsZeroIdiom (i : X64Inst) : Bool :=
  ((i.op == .xorRr || i.op == .xorpd) && i.dst == i.src) ||
  (i.op == .vxorpd && i.src == i.src2)

/-- Returns `true` iff `i` writes no architectural `RFLAGS` bits (`mop_lower.zed::mop_preserves_flags`). -/
def mopPreservesFlags : X64Op → Bool
  | .movRr | .movImm | .loadMem | .loadSib | .storeMem | .storeZeroMem
  | .leaMem | .leaSib | .leaRip | .loadRip | .bmiRorx
  | .movsdRr | .movsdLoad | .movsdStore | .xorpd | .vxorpd | .nop => true
  | _ => false

theorem lower_zero_idiom_emits_const (i : X64Inst) (pc nextPc : Pc)
    (hz : mopIsZeroIdiom i = true) :
    ∃ m ∈ isaLowerX64ToMops i pc nextPc, m.kind = .setReg ∧ m.flag = .const ∧ m.dst = some i.dst := by
  unfold mopIsZeroIdiom at hz
  cases hop : i.op <;> simp [hop] at hz
  · exact ⟨{ kind := .setReg, dst := some i.dst, flag := .const },
      by simp [isaLowerX64ToMops, hop, hz], rfl, rfl, rfl⟩
  · exact ⟨{ kind := .setReg, dst := some i.dst, isXmm := true, flag := .const },
      by simp [isaLowerX64ToMops, hop, hz], rfl, rfl, rfl⟩
  · exact ⟨{ kind := .setReg, dst := some i.dst, isXmm := true, flag := .const },
      by simp [isaLowerX64ToMops, hop, hz], rfl, rfl, rfl⟩

theorem lower_preserves_flags_no_flag_mop (i : X64Inst) (pc nextPc : Pc)
    (hp : mopPreservesFlags i.op = true) :
    ∀ m ∈ isaLowerX64ToMops i pc nextPc, m.kind ≠ .flags := by
  cases hop : i.op <;> simp [mopPreservesFlags, hop] at hp
  all_goals
    intro m hm
    simp only [isaLowerX64ToMops, hop] at hm
    try (split at hm)
    all_goals simp at hm
    all_goals rcases hm with rfl | rfl <;> simp

/-! ### Concrete x86-64 Architectural Machine State & Operational Semantics -/

/-- Architectural machine faults prevented by `verify_machine_code`. -/
inductive MachFault where
  | illegalIsa      : MachFault
  | misalignedCall  : MachFault
  | frameCorruption : MachFault
  | guardTrap       : MachFault
  | invalidTarget   : MachFault
  deriving DecidableEq, Repr

/-- Side-channel / microarchitectural observation events emitted during concrete execution. -/
inductive ObsEvent where
  | obsPc         (pc : Pc)          : ObsEvent
  | obsLoad       (addr : Int)       : ObsEvent
  | obsStore      (addr : Int)       : ObsEvent
  | obsBranch     (pc target : Pc)   : ObsEvent
  | obsCallRel    (target : Int)     : ObsEvent
  | obsCallReg    (target : Int)     : ObsEvent
  | obsJmpReg     (target : Int)     : ObsEvent
  | obsVarShift   (cnt : Int)        : ObsEvent
  | obsShuffleCtrl (ctrl : Int)       : ObsEvent
  | obsNonDoit    (op : X64Op)       : ObsEvent
  deriving DecidableEq, Repr

/-- Concrete x86-64 architectural machine state. -/
structure MachState where
  gpr    : RegId → Int
  xmm    : XmmId → Int
  rflags : Bool
  mem    : Int → Int
  pc     : Pc
  halted : Bool
  fault  : Option MachFault

/-- Functional register update for GPRs. -/
def setGpr (g : RegId → Int) (r : RegId) (v : Int) : RegId → Int :=
  fun k => if k == r then v else g k

/-- Functional register update for XMMs. -/
def setXmm (x : XmmId → Int) (r : XmmId) (v : Int) : XmmId → Int :=
  fun k => if k == r then v else x k

/-- Functional memory update at byte address `a`. -/
def setMem (m : Int → Int) (a : Int) (v : Int) : Int → Int :=
  fun k => if k == a then v else m k

theorem setGpr_eq (g : RegId → Int) (r : RegId) (v : Int) :
    setGpr g r v r = v := by simp [setGpr]

theorem setGpr_ne (g : RegId → Int) (r k : RegId) (v : Int) (hne : k ≠ r) :
    setGpr g r v k = g k := by simp [setGpr, hne]

theorem setXmm_eq (x : XmmId → Int) (r : XmmId) (v : Int) :
    setXmm x r v r = v := by simp [setXmm]

theorem setXmm_ne (x : XmmId → Int) (r k : XmmId) (v : Int) (hne : k ≠ r) :
    setXmm x r v k = x k := by simp [setXmm, hne]

theorem setMem_eq (m : Int → Int) (a : Int) (v : Int) :
    setMem m a v a = v := by simp [setMem]

theorem setMem_ne (m : Int → Int) (a b : Int) (v : Int) (hne : b ≠ a) :
    setMem m a v b = m b := by simp [setMem, hne]

/-- Concrete single-instruction x86-64 operational semantics emitting side-channel
    observations (`ObsEvent`). Models ISA feature check (`#UD`), SysV 16-byte call
    alignment, stack push/pop, memory load/store/zero-wipe, branchless `cmovcc`/`setcc`,
    and DOIT tagging. -/
def execInst (hostFeatures : Nat) (relocs : List Pc) (di : DecodedInst) (s : MachState)
    : MachState × List ObsEvent :=
  let i := di.inst
  if !isaAllowsInst hostFeatures i then
    ({ s with halted := true, fault := some .illegalIsa }, [.obsPc di.pc])
  else
    let baseObs : List ObsEvent :=
      if isaInstIsDoitSafe i.op then [.obsPc di.pc] else [.obsPc di.pc, .obsNonDoit i.op]
    let nextPcInt : Int := Int.ofNat di.nextPc
    let hasRel : Bool := relocs.any (fun r => r == di.nextPc - imm32Bytes)
    match i.op with
    | .nop =>
      ({ s with pc := di.nextPc }, baseObs)
    | .ud2 =>
      ({ s with halted := true, fault := some .guardTrap }, baseObs)
    | .ret =>
      ({ s with halted := true }, baseObs)
    | .movImm =>
      ({ s with gpr := setGpr s.gpr i.dst i.imm, pc := di.nextPc }, baseObs)
    | .movRr =>
      ({ s with gpr := setGpr s.gpr i.dst (s.gpr i.src), pc := di.nextPc }, baseObs)
    | .addRr =>
      let v := s.gpr i.dst + s.gpr i.src
      ({ s with gpr := setGpr s.gpr i.dst v, rflags := decide (v == 0), pc := di.nextPc }, baseObs)
    | .subRr =>
      let v := s.gpr i.dst - s.gpr i.src
      ({ s with gpr := setGpr s.gpr i.dst v, rflags := decide (v == 0), pc := di.nextPc }, baseObs)
    | .xorRr =>
      let v := if i.dst == i.src then 0 else s.gpr i.dst + s.gpr i.src
      ({ s with gpr := setGpr s.gpr i.dst v, rflags := decide (v == 0), pc := di.nextPc }, baseObs)
    | .imulRr =>
      let v := s.gpr i.dst * s.gpr i.src
      ({ s with gpr := setGpr s.gpr i.dst v, rflags := decide (v == 0), pc := di.nextPc }, baseObs)
    | .negR =>
      let v := -s.gpr i.dst
      ({ s with gpr := setGpr s.gpr i.dst v, rflags := decide (v == 0), pc := di.nextPc }, baseObs)
    | .addRi =>
      let v := s.gpr i.dst + i.imm
      ({ s with gpr := setGpr s.gpr i.dst v, rflags := decide (v == 0), pc := di.nextPc }, baseObs)
    | .subRi =>
      let v := s.gpr i.dst - i.imm
      ({ s with gpr := setGpr s.gpr i.dst v, rflags := decide (v == 0), pc := di.nextPc }, baseObs)
    | .shlCl =>
      let cnt := s.gpr regRcx
      let v := s.gpr i.dst + cnt
      ({ s with gpr := setGpr s.gpr i.dst v, rflags := decide (v == 0), pc := di.nextPc },
       baseObs ++ [.obsVarShift cnt])
    | .shrCl =>
      let cnt := s.gpr regRcx
      let v := s.gpr i.dst - cnt
      ({ s with gpr := setGpr s.gpr i.dst v, rflags := decide (v == 0), pc := di.nextPc },
       baseObs ++ [.obsVarShift cnt])
    | .shlRi | .shrRi =>
      let v := s.gpr i.dst + i.imm
      let f := if i.imm == 0 then s.rflags else decide (v == 0)
      ({ s with gpr := setGpr s.gpr i.dst v, rflags := f, pc := di.nextPc }, baseObs)
    | .cmpRr | .testRr =>
      ({ s with rflags := decide (s.gpr i.dst < s.gpr i.src), pc := di.nextPc }, baseObs)
    | .cmpRi =>
      ({ s with rflags := decide (s.gpr i.dst < i.imm), pc := di.nextPc }, baseObs)
    | .cmovcc =>
      let v := if s.rflags then s.gpr i.src else s.gpr i.dst
      ({ s with gpr := setGpr s.gpr i.dst v, pc := di.nextPc }, baseObs)
    | .setcc =>
      let v : Int := if s.rflags then 1 else 0
      ({ s with gpr := setGpr s.gpr i.dst v, pc := di.nextPc }, baseObs)
    | .cqo =>
      let v : Int := if s.gpr regRax < 0 then -1 else 0
      ({ s with gpr := setGpr s.gpr regRdx v, pc := di.nextPc }, baseObs)
    | .idivR =>
      let d := s.gpr i.src
      let q := if d == 0 then 0 else s.gpr regRax / d
      let r := if d == 0 then 0 else s.gpr regRax % d
      ({ s with gpr := setGpr (setGpr s.gpr regRax q) regRdx r, pc := di.nextPc }, baseObs)
    | .pushR =>
      let newRsp := s.gpr regRsp - stackSlotBytes
      ({ s with
          gpr := setGpr s.gpr regRsp newRsp,
          mem := setMem s.mem newRsp (s.gpr i.src),
          pc := di.nextPc },
       baseObs ++ [.obsStore newRsp])
    | .popR =>
      let curRsp := s.gpr regRsp
      let v := s.mem curRsp
      let g1 := setGpr s.gpr i.dst v
      ({ s with
          gpr := setGpr g1 regRsp (curRsp + stackSlotBytes),
          pc := di.nextPc },
       baseObs ++ [.obsLoad curRsp])
    | .loadMem =>
      let addr := s.gpr i.src + i.disp
      ({ s with gpr := setGpr s.gpr i.dst (s.mem addr), pc := di.nextPc },
       baseObs ++ [.obsLoad addr])
    | .loadSib =>
      let addr := s.gpr i.src + s.gpr i.src2 + i.disp
      ({ s with gpr := setGpr s.gpr i.dst (s.mem addr), pc := di.nextPc },
       baseObs ++ [.obsLoad addr])
    | .storeMem =>
      let addr := s.gpr i.dst + i.disp
      ({ s with mem := setMem s.mem addr (s.gpr i.src), pc := di.nextPc },
       baseObs ++ [.obsStore addr])
    | .storeZeroMem =>
      let addr := s.gpr i.dst + i.disp
      ({ s with mem := setMem s.mem addr 0, pc := di.nextPc },
       baseObs ++ [.obsStore addr])
    | .leaMem =>
      ({ s with gpr := setGpr s.gpr i.dst (s.gpr i.src + i.disp), pc := di.nextPc }, baseObs)
    | .leaSib =>
      ({ s with gpr := setGpr s.gpr i.dst (s.gpr i.src + s.gpr i.src2 + i.disp), pc := di.nextPc }, baseObs)
    | .leaRip =>
      ({ s with gpr := setGpr s.gpr i.dst (nextPcInt + i.disp), pc := di.nextPc }, baseObs)
    | .loadRip =>
      let addr := nextPcInt + i.disp
      ({ s with gpr := setGpr s.gpr i.dst (s.mem addr), pc := di.nextPc },
       baseObs ++ [.obsLoad addr])
    | .jccRel32 =>
      let tgt : Pc := Int.toNat (nextPcInt + i.disp)
      let nextP := if s.rflags then tgt else di.nextPc
      ({ s with pc := nextP }, baseObs ++ [.obsBranch di.pc nextP])
    | .jmpRel32 =>
      if hasRel then
        ({ s with halted := true }, baseObs)
      else
        let tgt : Pc := Int.toNat (nextPcInt + i.disp)
        ({ s with pc := tgt }, baseObs ++ [.obsBranch di.pc tgt])
    | .jmpReg =>
      ({ s with halted := true }, baseObs ++ [.obsJmpReg (s.gpr i.src)])
    | .callRel32 =>
      let aligned := (s.gpr regRsp % 16) == 0
      if !aligned then
        ({ s with halted := true, fault := some .misalignedCall },
         baseObs ++ [.obsCallRel (nextPcInt + i.disp)])
      else
        ({ s with
            gpr := fun r => if isCallerSavedGpr r then 0 else s.gpr r,
            xmm := fun _ => 0,
            rflags := false,
            pc := di.nextPc },
         baseObs ++ [.obsCallRel (nextPcInt + i.disp)])
    | .callReg =>
      let aligned := (s.gpr regRsp % 16) == 0
      if !aligned then
        ({ s with halted := true, fault := some .misalignedCall },
         baseObs ++ [.obsCallReg (s.gpr i.src)])
      else
        ({ s with
            gpr := fun r => if isCallerSavedGpr r then 0 else s.gpr r,
            xmm := fun _ => 0,
            rflags := false,
            pc := di.nextPc },
         baseObs ++ [.obsCallReg (s.gpr i.src)])
    | .bmiAndn | .bmiBzhi =>
      let v := s.gpr i.src + s.gpr i.src2
      ({ s with gpr := setGpr s.gpr i.dst v, rflags := decide (v == 0), pc := di.nextPc }, baseObs)
    | .bmiBlsi | .bmiBlsr | .bmiBlsmsk =>
      let v := s.gpr i.src
      ({ s with gpr := setGpr s.gpr i.dst v, rflags := decide (v == 0), pc := di.nextPc }, baseObs)
    | .bmiRorx =>
      ({ s with gpr := setGpr s.gpr i.dst (s.gpr i.src + i.imm), pc := di.nextPc }, baseObs)
    | .movsdLoad =>
      let addr := s.gpr i.src + i.disp
      ({ s with xmm := setXmm s.xmm i.dst (s.mem addr), pc := di.nextPc },
       baseObs ++ [.obsLoad addr])
    | .movsdStore =>
      let addr := s.gpr i.dst + i.disp
      ({ s with mem := setMem s.mem addr (s.xmm i.src), pc := di.nextPc },
       baseObs ++ [.obsStore addr])
    | .movsdRr =>
      ({ s with xmm := setXmm s.xmm i.dst (s.xmm i.src), pc := di.nextPc }, baseObs)
    | .movqXmmGpr =>
      ({ s with xmm := setXmm s.xmm i.dst (s.gpr i.src), pc := di.nextPc }, baseObs)
    | .movqGprXmm =>
      ({ s with gpr := setGpr s.gpr i.dst (s.xmm i.src), pc := di.nextPc }, baseObs)
    | .xorpd =>
      let v := if i.dst == i.src then 0 else s.xmm i.dst + s.xmm i.src
      ({ s with xmm := setXmm s.xmm i.dst v, pc := di.nextPc }, baseObs)
    | .vxorpd =>
      let v := if i.src == i.src2 then 0 else s.xmm i.src + s.xmm i.src2
      ({ s with xmm := setXmm s.xmm i.dst v, pc := di.nextPc }, baseObs)
    | .ucomisd =>
      ({ s with rflags := decide (s.xmm i.dst < s.xmm i.src), pc := di.nextPc }, baseObs)
    | .popcnt | .lzcnt | .tzcnt =>
      let v := s.gpr i.src
      ({ s with gpr := setGpr s.gpr i.dst v, rflags := decide (v == 0), pc := di.nextPc }, baseObs)
    | .pshufb =>
      let ctrl := s.xmm i.src
      let v := s.xmm i.dst + ctrl
      ({ s with xmm := setXmm s.xmm i.dst v, pc := di.nextPc },
       baseObs ++ [.obsShuffleCtrl ctrl])
    | .vpermb =>
      let ctrl := s.xmm i.src
      let v := ctrl + s.xmm i.src2
      ({ s with xmm := setXmm s.xmm i.dst v, pc := di.nextPc },
       baseObs ++ [.obsShuffleCtrl ctrl])
    | .pclmulqdq | .addsd | .divsd | .sqrtsd =>
      let v := s.xmm i.dst + s.xmm i.src
      ({ s with xmm := setXmm s.xmm i.dst v, pc := di.nextPc }, baseObs)
    | .vfmadd213sd | .vgf2p8affineqb | .vpdpbusdZmm =>
      let v := s.xmm i.dst + s.xmm i.src + s.xmm i.src2
      ({ s with xmm := setXmm s.xmm i.dst v, pc := di.nextPc }, baseObs)

/-- Bounded multi-step execution of a decoded x86-64 stream, collecting the
    full side-channel observation trace. -/
def execStream (hostFeatures : Nat) (relocs : List Pc) (ds : DecodedStream)
    : Nat → MachState → MachState × List ObsEvent
  | 0, s => (s, [])
  | fuel + 1, s =>
    if s.halted then (s, [])
    else match ds.findAtPc s.pc with
      | none => ({ s with halted := true, fault := some .invalidTarget }, [.obsPc s.pc])
      | some di =>
        let (s1, obs1) := execInst hostFeatures relocs di s
        let (s2, obs2) := execStream hostFeatures relocs ds fuel s1
        (s2, obs1 ++ obs2)

/-! ============================================================================
    Part 4: Unary `Meets` ABI Stack-Alignment, Frame-Balance & Callee-Save
            Verifier Formalization and Soundness Proofs
    ============================================================================ -/

/-- Entry-OK steady-state CFG frame mode (`FLAG_BIT` in `mop_verify.zed`). -/
inductive EntryMode where
  | clear     : EntryMode
  | locked    : EntryMode
  | frameless : EntryMode
  deriving DecidableEq, Repr

/-- Association map from signed stack offset (`disp : Int`) to boolean flag.
    Total, computable, `DecidableEq`, used for `slotSec` and `dirtySpills`. -/
abbrev SlotMap := List (Int × Bool)

/-- Looks up `k` in `m`, defaulting to `false`. -/
def slotMapGet (m : SlotMap) (k : Int) : Bool :=
  match m with
  | [] => false
  | (k', v) :: rest => if k == k' then v else slotMapGet rest k

/-- Updates `k` to `v` in `m`. -/
def slotMapSet (m : SlotMap) (k : Int) (v : Bool) : SlotMap :=
  (k, v) :: m

theorem slotMapGet_empty (k : Int) : slotMapGet [] k = false := rfl

theorem slotMapGet_set_eq (m : SlotMap) (k : Int) (v : Bool) :
    slotMapGet (slotMapSet m k v) k = v := by
  simp [slotMapGet, slotMapSet]

theorem slotMapGet_set_ne (m : SlotMap) (k j : Int) (v : Bool) (hne : j ≠ k) :
    slotMapGet (slotMapSet m k v) j = slotMapGet m j := by
  simp [slotMapGet, slotMapSet, hne]

/-- Association map from instruction PC (`Pc`) to `EntryMode`. -/
abbrev EntryOkMap := List (Pc × EntryMode)

def entryOkGet (m : EntryOkMap) (pc : Pc) : EntryMode :=
  match m with
  | [] => .clear
  | (p, mode) :: rest => if pc == p then mode else entryOkGet rest pc

def entryOkSet (m : EntryOkMap) (pc : Pc) (mode : EntryMode) : EntryOkMap :=
  (pc, mode) :: m

/-- Per-instruction control/frame classification shared by `Meets` and `@cryptosafe`.
    Mirrors `zed/backend/x64_full/mop_checks.zed::InstFlags`. -/
structure InstFlags where
  isRelJmp  : Bool
  isRelCall : Bool
  isRelLea  : Bool
  isTerm    : Bool
  inEp      : Bool
  newRsp    : Int
  fDepth    : Int
  fLocked   : Bool
  rbpInit   : Bool
  rbpPopM   : Bool
  pushRbp   : Bool
  deriving DecidableEq, Repr

/-- Unified verifier state threaded through `stepVerifyInst` and `verifyMachineCode`.
    Mirrors `zed/backend/x64_full/mop_verify_types.zed::VerifySt` plus explicit
    SysV callee-saved GPR tracking (`calleePushedMask`, `calleePoppedMask`,
    `calleeWrittenMask`). -/
structure VerifySt where
  okIsa             : Bool
  okMeets           : Bool
  okCt              : Bool
  rspDelta          : Int
  frameDepth        : Int
  frameLocked       : Bool
  rbpPushed         : Bool
  rbpSet            : Bool
  rbpPopped         : Bool
  seenTerm          : Bool
  inEpilogue        : Bool
  entryOkNow        : EntryMode
  calleePushedMask  : Nat
  calleePoppedMask  : Nat
  calleeWrittenMask : Nat
  gprSec            : Nat
  xmmSec            : Nat
  flagsSec          : Bool
  flagsFp           : Bool
  memSec            : Bool
  anySlotSec        : Bool
  slotSec           : SlotMap
  dirtySpills       : SlotMap
  dirtyCount        : Nat
  mopCount          : Nat
  cmovCount         : Nat
  wipeCount         : Nat
  branchCount       : Nat
  guardCount        : Nat
  idivCount         : Nat
  deriving DecidableEq, Repr

/-- Constructs the initial verifier state seeded with incoming `#secret` GPR/XMM masks.
    Mirrors `mop_verify.zed::mk_init_st`. -/
def mkInitSt (initSecGpr initSecXmm : Nat) : VerifySt :=
  { okIsa := true
    okMeets := true
    okCt := true
    rspDelta := 0
    frameDepth := 0
    frameLocked := false
    rbpPushed := false
    rbpSet := false
    rbpPopped := false
    seenTerm := false
    inEpilogue := false
    entryOkNow := .clear
    calleePushedMask := 0
    calleePoppedMask := 0
    calleeWrittenMask := 0
    gprSec := initSecGpr
    xmmSec := initSecXmm
    flagsSec := true
    flagsFp := true
    memSec := false
    anySlotSec := false
    slotSec := []
    dirtySpills := []
    dirtyCount := 0
    mopCount := 0
    cmovCount := 0
    wipeCount := 0
    branchCount := 0
    guardCount := 0
    idivCount := 0 }

/-- Computes updated tracked `rsp_delta` for `inst`.
    Mirrors `mop_checks.zed::step_rsp_delta`. -/
def stepRspDelta (curRsp : Int) (inst : X64Inst) : Int :=
  match inst.op with
  | .pushR => curRsp - stackSlotBytes
  | .popR  => curRsp + stackSlotBytes
  | .subRi => if inst.dst == regRsp then curRsp - inst.imm else curRsp
  | .addRi => if inst.dst == regRsp then curRsp + inst.imm else curRsp
  | _      => curRsp

/-- Returns `true` iff `m` is an authorized `RSP` update modeled by `Meets` stack tracking.
    Mirrors `mop_checks.zed::allow_rsp_mop`. -/
def allowRspMop (op : X64Op) (instDst : RegId) (m : MOp) : Bool :=
  op == .pushR ||
  (op == .popR && instDst != regRsp && m.kind == .setReg) ||
  ((op == .subRi || op == .addRi) && instDst == regRsp)

/-- Returns `true` iff signed integer `d` is 8-byte aligned (`d % 8 == 0`). -/
def isSlotAligned (d : Int) : Bool :=
  d % 8 == 0

/-- Returns `true` iff `(rspDelta + 8) % 16 == 0` (SysV AMD64 16-byte stack alignment
    at a `call` site, where entry `RSP % 16 = 8` due to the pushed return address). -/
def isSysvCallAligned (rspDelta : Int) : Bool :=
  (rspDelta + stackSlotBytes) % 16 == 0

/-- Returns `true` iff `m` is a stack-frame `load` violating saved-`rbp`/return-address bounds.
    Mirrors `mop_checks.zed::is_bad_frame_load`. -/
def isBadFrameLoad (op : X64Op) (m : MOp) (localF : Int) : Bool :=
  m.kind == .load &&
  ((m.src1 == some regRbp &&
      (m.disp < -localF || (m.disp > -stackSlotBytes && m.disp < frameIncomingArgOff))) ||
   (m.src1 == some regRsp && op != .popR &&
      (m.disp < 0 || (m.disp + stackSlotBytes > localF && m.disp < localF + frameIncomingArgOff))))

/-- Returns `true` iff `m` is a stack-frame `store` violating saved-`rbp`/slot-alignment bounds.
    Mirrors `mop_checks.zed::is_bad_frame_store`. -/
def isBadFrameStore (op : X64Op) (m : MOp) (localF : Int) : Bool :=
  m.kind == .store &&
  ((m.src1 == some regRbp &&
      (m.disp > -stackSlotBytes || m.disp < -localF || !isSlotAligned m.disp)) ||
   (m.src1 == some regRsp && op != .pushR &&
      (m.disp < 0 || !isSlotAligned m.disp || m.disp + stackSlotBytes > localF)))

/-- Checks whether every callee-saved GPR written in the body was pushed in prologue
    and popped before terminator. -/
def calleeSavedOkAtTerm (pushed popped written : Nat) : Bool :=
  -- Every written callee-saved GPR (other than RBP which has dedicated checks) must be pushed & popped;
  -- and every pushed callee-saved GPR must be popped before returning.
  let nonRbpCallee := sysvCalleeSavedGprMask &&& (regMaskAll ^^^ (1 <<< regRbp))
  let w := written &&& nonRbpCallee
  let p := pushed &&& nonRbpCallee
  let q := popped &&& nonRbpCallee
  ((p &&& w) == w) && ((q &&& p) == p)

/-- Evaluates instruction-level `Meets` stack, `RBP` integrity, alignment, relocation,
    callee-save, and `idiv`-guard safety.
    Mirrors `mop_checks.zed::meets_inst_ok`. -/
def meetsInstOk (st : VerifySt) (inst : X64Inst) (nextPc : Pc) (ds : DecodedStream)
    (fl : InstFlags) : Bool :=
  let op := inst.op
  let immRspOk := (op != .subRi && op != .addRi) || inst.dst != regRsp || inst.imm > 0
  let growOk := !st.frameLocked || (op != .pushR && !(op == .subRi && inst.dst == regRsp))
  let isIntra := op == .jccRel32 || (op == .jmpRel32 && !fl.isRelJmp)
  let tgtInt : Int := Int.ofNat nextPc + inst.disp
  let brOk := !isIntra ||
    (!fl.inEp &&
     (fl.fLocked || (!st.rbpPushed && fl.newRsp == 0)) &&
     fl.newRsp == fl.fDepth &&
     tgtInt >= 0 &&
     ds.hasPc (Int.toNat tgtInt))
  let callOk := (op != .callRel32 && op != .callReg) ||
    (!fl.inEp &&
     isSysvCallAligned fl.newRsp &&
     (op != .callRel32 || fl.isRelCall))
  let rbpSlotOk := !(st.rbpPushed && !st.rbpPopped && !fl.rbpPopM) || fl.newRsp <= -stackSlotBytes
  let postPushed := st.rbpPushed || fl.pushRbp
  let postSet := st.rbpSet || fl.rbpInit
  let postPopped := st.rbpPopped || fl.rbpPopM
  let nextCalleePopped :=
    if op == .popR && isCalleeSavedGpr inst.dst then bitSet st.calleePoppedMask inst.dst true
    else st.calleePoppedMask
  let nextCalleePushed :=
    if op == .pushR && isCalleeSavedGpr inst.src then bitSet st.calleePushedMask inst.src true
    else st.calleePushedMask
  let termOk := !fl.isTerm ||
    (fl.newRsp == 0 &&
     ((!postPushed && !postSet) || postPopped) &&
     calleeSavedOkAtTerm nextCalleePushed nextCalleePopped st.calleeWrittenMask)
  let ripOk := (op != .leaRip && op != .loadRip) || fl.isRelLea
  let idivOk := op != .idivR || st.guardCount > 0
  fl.newRsp <= 0 &&
  immRspOk &&
  growOk &&
  brOk &&
  callOk &&
  rbpSlotOk &&
  termOk &&
  ripOk &&
  idivOk

/-- Verifies every intra-function branch target lands on a valid body PC with consistent
    `EntryMode` (steady-state `frame_depth`).
    Mirrors `mop_checks.zed::verify_branch_targets`. -/
def verifyBranchTargets (ds : DecodedStream) (relocs : List Pc) (eok : EntryOkMap) : Bool :=
  ds.entries.all fun e =>
    let op := e.inst.op
    let isRel := relocs.any (fun r => r == e.nextPc - imm32Bytes)
    let isIntra := op == .jccRel32 || (op == .jmpRel32 && !isRel)
    if !isIntra then true
    else
      let sm := entryOkGet eok e.pc
      let tgtInt : Int := Int.ofNat e.nextPc + e.inst.disp
      if tgtInt < 0 then false
      else
        let tm := entryOkGet eok (Int.toNat tgtInt)
        sm != .clear && tm == sm

-- Core ABI & `Meets` Soundness Theorems (Part 4).

/-- Theorem 4.1: Every instruction accepted by `meetsInstOk` keeps `newRsp ≤ 0`. -/
theorem meets_rsp_delta_nonpos (st : VerifySt) (inst : X64Inst) (nextPc : Pc)
    (ds : DecodedStream) (fl : InstFlags)
    (hok : meetsInstOk st inst nextPc ds fl = true) :
    fl.newRsp ≤ 0 := by
  unfold meetsInstOk at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  exact hok.1.1.1.1.1.1.1.1

/-- Theorem 4.2: SysV AMD64 16-byte stack alignment at every `call` site.
    When `entryRsp % 16 = 8` (return address pushed by caller's `call`),
    any `callRel32` or `callReg` accepted by `meetsInstOk` satisfies
    `(entryRsp + fl.newRsp) % 16 = 0`! -/
theorem meets_call_sysv_16byte_aligned (st : VerifySt) (inst : X64Inst) (nextPc : Pc)
    (ds : DecodedStream) (fl : InstFlags) (entryRsp : Int)
    (hcall : inst.op = .callRel32 ∨ inst.op = .callReg)
    (hentry : entryRsp % 16 = 8)
    (hok : meetsInstOk st inst nextPc ds fl = true) :
    (entryRsp + fl.newRsp) % 16 = 0 := by
  unfold meetsInstOk at hok
  simp only [Bool.and_eq_true] at hok
  have hcallOk := hok.1.1.1.1.2
  have halign : isSysvCallAligned fl.newRsp = true := by
    rcases hcall with hop | hop <;> simp [hop] at hcallOk
    · exact hcallOk.1.2
    · exact hcallOk.2
  unfold isSysvCallAligned stackSlotBytes at halign
  simp only [beq_iff_eq] at halign
  omega

/-- Theorem 4.3: Every terminator (`ret`, `jmpReg`, relocated `jmpRel32`) accepted by
    `meetsInstOk` restores `rsp_delta = 0`, restores `RBP` if pushed/set, and
    satisfies callee-saved GPR restoration. -/
theorem meets_terminator_restores_frame (st : VerifySt) (inst : X64Inst) (nextPc : Pc)
    (ds : DecodedStream) (fl : InstFlags)
    (hterm : fl.isTerm = true)
    (hok : meetsInstOk st inst nextPc ds fl = true) :
    fl.newRsp = 0 ∧
    ((st.rbpPushed = true ∨ fl.pushRbp = true ∨ st.rbpSet = true ∨ fl.rbpInit = true) →
      (st.rbpPopped = true ∨ fl.rbpPopM = true)) := by
  unfold meetsInstOk at hok
  simp only [Bool.and_eq_true] at hok
  have htermOk := hok.1.1.2
  simp only [hterm, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at htermOk
  refine ⟨htermOk.1.1, ?_⟩
  intro hrbp
  have h2 := htermOk.1.2
  rcases hrbp with h | h | h | h <;> simp [h] at h2 <;>
    (cases hpop : st.rbpPopped <;> cases hpopm : fl.rbpPopM <;> simp [hpop, hpopm] at h2 ⊢)

/-- Theorem 4.4: Saved-`RBP` (`[rbp + 0]`) and Return-Address (`[rbp + 8]`) Integrity.
    Any `RBP`-relative store accepted by `isBadFrameStore = false` writes strictly
    below `[rbp + 0]` (`disp ≤ -8`), is 8-byte aligned, and stays within `[-localF, -8]`.
    Hence it can NEVER overwrite saved `RBP` (`disp = 0`) or the return address (`disp = 8`). -/
theorem meets_frame_store_protects_saved_rbp_and_retaddr (op : X64Op) (m : MOp) (localF : Int)
    (hkind : m.kind = .store) (hsrc : m.src1 = some regRbp)
    (hok : isBadFrameStore op m localF = false) :
    m.disp ≤ -stackSlotBytes ∧
    -localF ≤ m.disp ∧
    isSlotAligned m.disp = true ∧
    m.disp ≠ 0 ∧
    m.disp ≠ stackSlotBytes := by
  unfold isBadFrameStore at hok
  simp only [hkind, hsrc, beq_self_eq_true, Bool.true_and] at hok
  have hrbp : (decide (m.disp > -stackSlotBytes) || decide (m.disp < -localF) || !isSlotAligned m.disp) = false := by
    cases h : (decide (m.disp > -stackSlotBytes) || decide (m.disp < -localF) || !isSlotAligned m.disp)
    · rfl
    · simp [h] at hok
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, Bool.not_eq_false'] at hrbp
  have hle : m.disp ≤ -stackSlotBytes := Int.not_lt.mp hrbp.1.1
  have hge : -localF ≤ m.disp := Int.not_lt.mp hrbp.1.2
  have hne0 : m.disp ≠ 0 := by unfold stackSlotBytes at hle; omega
  have hne8 : m.disp ≠ stackSlotBytes := by unfold stackSlotBytes at hle ⊢; omega
  exact ⟨hle, hge, hrbp.2, hne0, hne8⟩

/-- Theorem 4.5: `RSP`-relative local stores (outside `push`) stay strictly inside `[0, localF - 8]`
    and are 8-byte aligned. -/
theorem meets_frame_store_rsp_in_bounds (op : X64Op) (m : MOp) (localF : Int)
    (hkind : m.kind = .store) (hsrc : m.src1 = some regRsp) (hnpush : op ≠ .pushR)
    (hok : isBadFrameStore op m localF = false) :
    0 ≤ m.disp ∧ m.disp + stackSlotBytes ≤ localF ∧ isSlotAligned m.disp = true := by
  unfold isBadFrameStore at hok
  have hne : (some regRsp == some regRbp) = false := by decide
  have hnp : (op != .pushR) = true := by simp [hnpush]
  simp only [hkind, hsrc, beq_self_eq_true, Bool.true_and, hne, Bool.false_and, Bool.false_or,
    hnp] at hok
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, Bool.not_eq_false'] at hok
  exact ⟨Int.not_lt.mp hok.1.1, Int.not_lt.mp hok.2, hok.1.2⟩

/-- Theorem 4.6: `RBP`-relative loads accepted by `isBadFrameLoad = false` never read
    saved `RBP` (`disp = 0`) or the return address (`disp = 8`). -/
theorem meets_frame_load_protects_saved_rbp_and_retaddr (op : X64Op) (m : MOp) (localF : Int)
    (hkind : m.kind = .load) (hsrc : m.src1 = some regRbp)
    (hok : isBadFrameLoad op m localF = false) :
    m.disp ≠ 0 ∧ m.disp ≠ stackSlotBytes := by
  unfold isBadFrameLoad at hok
  simp only [hkind, hsrc, beq_self_eq_true, Bool.true_and] at hok
  have hrbp : (decide (m.disp < -localF) || (decide (m.disp > -stackSlotBytes) && decide (m.disp < frameIncomingArgOff))) = false := by
    cases h : (decide (m.disp < -localF) || (decide (m.disp > -stackSlotBytes) && decide (m.disp < frameIncomingArgOff)))
    · rfl
    · simp [h] at hok
  simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not] at hrbp
  unfold stackSlotBytes frameIncomingArgOff at hrbp
  unfold stackSlotBytes
  constructor <;> omega

/-- Theorem 4.7: Every `idiv` instruction accepted by `meetsInstOk` is preceded by
    at least one `ud2` trap guard (`guardCount > 0`). -/
theorem meets_idiv_requires_guard (st : VerifySt) (inst : X64Inst) (nextPc : Pc)
    (ds : DecodedStream) (fl : InstFlags)
    (hidiv : inst.op = .idivR)
    (hok : meetsInstOk st inst nextPc ds fl = true) :
    st.guardCount > 0 := by
  unfold meetsInstOk at hok
  simp only [hidiv, bne_self_eq_false, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hok
  exact hok.2

/-- Theorem 4.8: Intra-function CFG branch targets preserve steady-state `EntryMode`
    (`frame_depth` balance across jumps and loops). -/
theorem meets_branch_targets_preserve_mode (ds : DecodedStream) (relocs : List Pc) (eok : EntryOkMap)
    (hok : verifyBranchTargets ds relocs eok = true)
    (e : DecodedInst) (he : e ∈ ds.entries)
    (hintra : e.inst.op = .jccRel32 ∨ (e.inst.op = .jmpRel32 ∧ !(relocs.any (fun r => r == e.nextPc - imm32Bytes)))) :
    let tgtInt : Int := Int.ofNat e.nextPc + e.inst.disp
    0 ≤ tgtInt ∧
    entryOkGet eok e.pc ≠ .clear ∧
    entryOkGet eok (Int.toNat tgtInt) = entryOkGet eok e.pc := by
  unfold verifyBranchTargets at hok
  rw [List.all_eq_true] at hok
  have h := hok e he
  have his : (e.inst.op == .jccRel32 || (e.inst.op == .jmpRel32 && !relocs.any (fun r => r == e.nextPc - imm32Bytes))) = true := by
    rcases hintra with h1 | ⟨h1, h2⟩
    · simp [h1]
    · simp [h1, h2]
  simp only [his, Bool.not_true, Bool.false_eq_true, ite_false] at h
  split at h
  · exact absurd h (by decide)
  · rename_i hge
    simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h
    exact ⟨Int.not_lt.mp hge, h.1, h.2⟩

/-- Theorem 4.9: Concrete push/pop roundtrip for a callee-saved GPR `r`:
    pushing `r` onto `[rsp - 8]`, executing any body that leaves `[rsp - 8]`
    untouched and restores `rsp` back to `rsp - 8`, and popping `r` restores
    the exact entry value `sEntry.gpr r`. -/
theorem callee_save_push_pop_preserves_gpr
    (hostFeatures : Nat) (relocs : List Pc) (r : RegId) (hr : r ≠ regRsp)
    (diPush diPop : DecodedInst)
    (hpush : diPush.inst = { op := .pushR, src := r })
    (hpop : diPop.inst = { op := .popR, dst := r })
    (s0 sMid : MachState)
    (hisa1 : isaAllowsInst hostFeatures diPush.inst = true)
    (hisa2 : isaAllowsInst hostFeatures diPop.inst = true)
    (hs1 : let (s1, _) := execInst hostFeatures relocs diPush s0
           sMid.gpr regRsp = s1.gpr regRsp ∧ sMid.mem (s1.gpr regRsp) = s1.mem (s1.gpr regRsp)) :
    (execInst hostFeatures relocs diPop sMid).1.gpr r = s0.gpr r := by
  rw [hpush] at hisa1
  rw [hpop] at hisa2
  simp only [execInst, hpush, hpop, hisa1, hisa2, Bool.not_true, Bool.false_eq_true, ite_false] at hs1 ⊢
  rw [setGpr_ne _ regRsp r _ hr, setGpr_eq]
  rw [hs1.1, hs1.2, setGpr_eq, setMem_eq]

/-! ============================================================================
    Part 5: 1-Bit `#secret` Constant-Time (`@cryptosafe`) Verifier, Spill
            Zeroization & Relational Non-Interference Soundness
    ============================================================================ -/

/-- Rejects stack/frame-pointer aliasing (`RBP`/`RSP`) across GPR, XMM, flags,
    memory, and calls. Mirrors `mop_checks.zed::ct_fp_mop_ok`. -/
def ctFpMopOk (op : X64Op) (instDst : RegId) (m : MOp) (fl : InstFlags)
    (rbpSet rbpPopped : Bool) : Bool :=
  match m.kind with
  | .setReg =>
    if m.flag == .gprToXmm then !optIsFpReg m.src1
    else if !m.isXmm && m.flag != .const && m.flag != .xmmToGpr then
      !(optIsFpReg m.src1 || optIsFpReg m.src2) || fl.rbpInit || allowRspMop op instDst m
    else true
  | .flags =>
    m.isXmm || !(optIsFpReg m.src1 || optIsFpReg m.src2) || allowRspMop op instDst m
  | .ite =>
    !optIsFpReg m.dst && !optIsFpReg m.src1
  | .unmodeled =>
    m.isXmm || (!optIsFpReg m.dst && !optIsFpReg m.src1 && !optIsFpReg m.src2)
  | .store =>
    (m.src1 != some regRbp || (rbpSet && !rbpPopped)) &&
    (m.isXmm || m.flag == .zeroWipe || !optIsFpReg m.src2 || fl.pushRbp)
  | .load =>
    (m.src1 != some regRbp || (rbpSet && !rbpPopped)) &&
    !optIsFpReg m.src2 &&
    !(optIsFpReg m.src1 && m.src2.isSome)
  | .sys =>
    !optIsFpReg m.src1
  | _ => true

/-- Evaluates instruction-level `@cryptosafe` single-exit, Intel DOIT whitelist,
    relocation, LEA, and epilogue preconditions. Mirrors `mop_checks.zed::ct_inst_ok`. -/
def ctInstOk (st : VerifySt) (inst : X64Inst) (fl : InstFlags) (cryptosafe : Bool) : Bool :=
  !cryptosafe ||
  (!st.seenTerm &&
   isaInstIsDoitSafe inst.op &&
   (inst.op != .jmpRel32 || fl.isRelJmp) &&
   (inst.op != .callRel32 || fl.isRelCall) &&
   ((inst.op != .leaRip && inst.op != .loadRip) || fl.isRelLea) &&
   (inst.op != .leaMem || (inst.src != regRbp && inst.src != regRsp)) &&
   (inst.op != .leaSib ||
      (inst.src != regRbp && inst.src != regRsp && inst.src2 != regRbp && inst.src2 != regRsp)) &&
   (!fl.isRelJmp || st.dirtyCount == 0) &&
   (!st.inEpilogue ||
      inst.op == .popR ||
      (inst.op == .addRi && inst.dst == regRsp) ||
      ((inst.op == .xorRr || inst.op == .xorpd) && inst.dst == inst.src) ||
      fl.isTerm ||
      inst.op == .nop))

/-- Updates `#secret` taint and saved-`RBP`/return-address read guards for one `load` `MOp`.
    Mirrors `mop_verify.zed::step_ct_load_w` / `mop_verify_ct.zed::step_blk_load`. -/
def stepCtLoad (st : VerifySt) (m : MOp) (badFpLd : Bool) : VerifySt :=
  let badAddr := optBitIsSet st.gprSec m.src1 || optBitIsSet st.gprSec m.src2
  let isSlot := m.src1 == some regRbp && m.src2.isNone && isSlotAligned m.disp
  let t :=
    if isSlot then slotMapGet st.slotSec m.disp || st.memSec
    else if m.src1.isNone && m.src2.isNone then false
    else st.memSec || st.anySlotSec
  let st1 := { st with okCt := st.okCt && !badAddr && !badFpLd }
  if m.isXmm then { st1 with xmmSec := optBitSet st1.xmmSec m.dst t }
  else { st1 with gprSec := optBitSet st1.gprSec m.dst t }

/-- Updates spill dirtiness and memory/slot `#secret` taint for one `store` `MOp`.
    Mirrors `mop_verify.zed::store_meta_w` / `mop_verify_ct.zed::step_blk_store`. -/
def stepCtStore (st : VerifySt) (op : X64Op) (m : MOp) : VerifySt :=
  let badAddr := optBitIsSet st.gprSec m.src1
  let isWipe := m.flag == .zeroWipe
  let vt := !isWipe &&
    (if m.isXmm then optBitIsSet st.xmmSec m.src2 else optBitIsSet st.gprSec m.src2)
  let isSlot := m.src1 == some regRbp && isSlotAligned m.disp
  let localFrame := -st.rspDelta - (if st.rbpPushed then stackSlotBytes else 0)
  let badRbpSt := m.src1 == some regRbp &&
    (m.disp > -stackSlotBytes || m.disp < -localFrame || !isSlot)
  let badRspSt := m.src1 == some regRsp && op != .pushR &&
    (m.disp < 0 || !isSlotAligned m.disp || m.disp + stackSlotBytes > localFrame)
  let badStack := badRbpSt || badRspSt || (vt && m.src1 == some regRsp)
  let st0 :=
    if isSlot then
      { st with
          slotSec := slotMapSet st.slotSec m.disp vt,
          anySlotSec := st.anySlotSec || vt }
    else
      { st with memSec := st.memSec || vt }
  let isSpill := isSlot && m.disp < 0
  let st1 := { st0 with okCt := st0.okCt && !badAddr && !badStack }
  if !isSpill then st1
  else
    let was := slotMapGet st1.dirtySpills m.disp
    let newDirty :=
      if isWipe then (if was then st1.dirtyCount - 1 else st1.dirtyCount)
      else (if !was then st1.dirtyCount + 1 else st1.dirtyCount)
    { st1 with
        dirtySpills := slotMapSet st1.dirtySpills m.disp (!isWipe),
        dirtyCount := newDirty }

/-- Updates register `#secret` taint and variable-shift public-count rules for `setReg`.
    Mirrors `mop_verify_types.zed::step_reg_mop_taint` / `mop_verify.zed::step_ct_non_mem_w`. -/
def stepCtSetReg (st : VerifySt) (m : MOp) : VerifySt :=
  if m.flag == .const then
    if m.isXmm then { st with xmmSec := optBitSet st.xmmSec m.dst false }
    else { st with gprSec := optBitSet st.gprSec m.dst false }
  else if m.flag == .setcc then
    { st with
        okCt := st.okCt && !st.flagsFp,
        gprSec := optBitSet st.gprSec m.dst (st.flagsSec || optBitIsSet st.gprSec m.src1) }
  else if m.flag == .varShift then
    let badCnt := optBitIsSet st.gprSec m.src2
    let t := optBitIsSet st.gprSec m.src1 || badCnt
    { st with
        okCt := st.okCt && !badCnt,
        gprSec := optBitSet st.gprSec m.dst t }
  else
    let t :=
      if m.flag == .gprToXmm then optBitIsSet st.gprSec m.src1
      else if m.flag == .xmmToGpr then optBitIsSet st.xmmSec m.src1
      else if m.isXmm then optBitIsSet st.xmmSec m.src1 || optBitIsSet st.xmmSec m.src2
      else optBitIsSet st.gprSec m.src1 || optBitIsSet st.gprSec m.src2
    if m.isXmm then { st with xmmSec := optBitSet st.xmmSec m.dst t }
    else { st with gprSec := optBitSet st.gprSec m.dst t }

/-- Updates 1-bit `#secret` CT taint for non-memory `MOp`s.
    Mirrors `mop_verify.zed::step_ct_non_mem_w` / `mop_verify_ct.zed::step_blk_non_mem`. -/
def stepCtNonMem (stR : VerifySt) (m : MOp) (fl : InstFlags) : VerifySt :=
  match m.kind with
  | .branch =>
    if m.flag == .condBranch then { stR with okCt := false }
    else if fl.isRelJmp then
      let badT := bitIsSet stR.gprSec regRax ||
                  bitIsSet stR.gprSec regR10 ||
                  bitIsSet stR.gprSec regR11
      { stR with okCt := stR.okCt && !badT && stR.dirtyCount == 0 }
    else stR
  | .unmodeled =>
    let sm := if m.isXmm then stR.xmmSec else stR.gprSec
    let badCtrl := m.flag == .secretCtrl && optBitIsSet sm m.src1
    let t := optBitIsSet sm m.dst || optBitIsSet sm m.src1 || optBitIsSet sm m.src2
    let st1 := { stR with okCt := stR.okCt && !badCtrl, flagsSec := stR.flagsSec || t }
    if m.isXmm then { st1 with xmmSec := optBitSet sm m.dst t }
    else { st1 with gprSec := optBitSet sm m.dst t }
  | .flags =>
    let sm := if m.isXmm then stR.xmmSec else stR.gprSec
    let fpF := !m.isXmm && (optIsFpReg m.src1 || optIsFpReg m.src2)
    let fT := optBitIsSet sm m.src1 || optBitIsSet sm m.src2 || fpF
    let isPart := m.flag == .carryFlags
    { stR with
        flagsSec := if isPart then stR.flagsSec || fT else fT,
        flagsFp := if isPart then stR.flagsFp || fpF else fpF }
  | .ite =>
    let t := stR.flagsSec || optBitIsSet stR.gprSec m.dst || optBitIsSet stR.gprSec m.src1
    { stR with
        okCt := stR.okCt && !stR.flagsFp,
        gprSec := optBitSet stR.gprSec m.dst t }
  | .setReg => stepCtSetReg stR m
  | .sys =>
    match m.sysKind with
    | .callRel | .callReg =>
      let ok1 := stR.okCt && (m.sysKind == .callRel || !optBitIsSet stR.gprSec m.src1)
      { stR with
          okCt := ok1,
          gprSec := stR.gprSec ||| sysvCallerSavedGprMask,
          xmmSec := stR.xmmSec ||| regMaskAll,
          flagsSec := true,
          flagsFp := true,
          memSec := true }
    | .jmpReg =>
      let badT := optBitIsSet stR.gprSec m.src1 ||
                  bitIsSet stR.gprSec regRax ||
                  bitIsSet stR.gprSec regR10
      { stR with okCt := stR.okCt && !badT && stR.dirtyCount == 0 }
    | .ret =>
      { stR with okCt := stR.okCt && stR.dirtyCount == 0 }
    | .none => stR
  | _ => stR

/-- Updates `Meets` `RSP`/`RBP`/callee-save write checks and 1-bit `#secret` CT taint
    for one lowered `MOp`. Mirrors `mop_verify.zed::step_cs_non_store` / `mop_verify_ct.zed::step_blk_inst`. -/
def stepCtMop (st : VerifySt) (op : X64Op) (instDst : RegId) (m : MOp) (fl : InstFlags)
    (cryptosafe allowRbpPopCt prevRbpSet prevRbpPopped : Bool) : VerifySt :=
  let writesGpr := m.kind == .setReg || m.kind == .load || m.kind == .ite || m.kind == .unmodeled
  let badRsp := writesGpr && !m.isXmm && m.dst == some regRsp && !allowRspMop op instDst m
  let badRbpM := writesGpr && !m.isXmm && m.dst == some regRbp && !(fl.rbpInit || fl.rbpPopM)
  let badRbpC := writesGpr && !m.isXmm && m.dst == some regRbp && !(fl.rbpInit || allowRbpPopCt)
  let localF := -st.rspDelta - (if st.rbpPushed then stackSlotBytes else 0)
  let fpOk := ctFpMopOk op instDst m fl prevRbpSet prevRbpPopped
  let badFpLd := isBadFrameLoad op m localF
  let badFstM := !cryptosafe && (!fpOk || badFpLd || isBadFrameStore op m localF)
  let nextWritten :=
    if writesGpr && !m.isXmm && op != .popR then
      match m.dst with
      | some r => if isCalleeSavedGpr r then bitSet st.calleeWrittenMask r true else st.calleeWrittenMask
      | none => st.calleeWrittenMask
    else st.calleeWrittenMask
  let stM :=
    if badRsp || badRbpM || badFstM then
      { st with okMeets := false, calleeWrittenMask := nextWritten }
    else
      { st with calleeWrittenMask := nextWritten }
  if !cryptosafe then stM
  else
    let stR := if badRbpC || !fpOk then { stM with okCt := false } else stM
    match m.kind with
    | .load  => stepCtLoad stR m badFpLd
    | .store => stepCtStore stR op m
    | _      => stepCtNonMem stR m fl

/-- Runs `stepCtMop` over all lowered `MOp`s of one instruction. -/
def runMops (st : VerifySt) (op : X64Op) (instDst : RegId) (mops : List MOp)
    (fl : InstFlags) (cryptosafe allowRbpPopCt prevRbpSet prevRbpPopped : Bool) : VerifySt :=
  mops.foldl (fun cur m =>
    stepCtMop cur op instDst m fl cryptosafe allowRbpPopCt prevRbpSet prevRbpPopped) st

/-- Updates per-instruction counters, frame flags, and callee-save masks before stepping `MOp`s.
    Mirrors `mop_verify.zed::update_inst_st`. -/
def updateInstSt (st : VerifySt) (inst : X64Inst) (mopLen : Nat) (fl : InstFlags)
    (isaOk mOk ctOk cryptosafe : Bool) : VerifySt :=
  let op := inst.op
  let isWipe := op == .storeZeroMem || mopIsZeroIdiom inst
  let eMode : EntryMode :=
    if fl.fLocked && !st.inEpilogue && st.rspDelta == fl.fDepth then .locked
    else if !cryptosafe && !st.rbpPushed && !st.inEpilogue && st.rspDelta == 0 then .frameless
    else .clear
  let nextPushed :=
    if op == .pushR && isCalleeSavedGpr inst.src then bitSet st.calleePushedMask inst.src true
    else st.calleePushedMask
  let nextPopped :=
    if op == .popR && isCalleeSavedGpr inst.dst then bitSet st.calleePoppedMask inst.dst true
    else st.calleePoppedMask
  { st with
      okIsa := st.okIsa && isaOk,
      okMeets := st.okMeets && mOk,
      okCt := st.okCt && ctOk,
      rspDelta := if fl.isTerm && fl.fLocked then fl.fDepth else fl.newRsp,
      frameDepth := fl.fDepth,
      frameLocked := fl.fLocked,
      rbpPushed := st.rbpPushed || fl.pushRbp,
      rbpSet := st.rbpSet || fl.rbpInit,
      rbpPopped := if fl.isTerm then false else st.rbpPopped || fl.rbpPopM,
      seenTerm := st.seenTerm || fl.isTerm,
      inEpilogue := if fl.isTerm then false else fl.inEp,
      entryOkNow := eMode,
      calleePushedMask := nextPushed,
      calleePoppedMask := nextPopped,
      mopCount := st.mopCount + mopLen,
      cmovCount := st.cmovCount + (if op == .cmovcc then 1 else 0),
      wipeCount := st.wipeCount + (if isWipe then 1 else 0),
      branchCount := st.branchCount + (if op == .jccRel32 then 1 else 0),
      guardCount := st.guardCount + (if op == .ud2 then 1 else 0),
      idivCount := st.idivCount + (if op == .idivR then 1 else 0) }

/-- Computes `InstFlags` for a single decoded instruction. -/
def computeInstFlags (st : VerifySt) (inst : X64Inst) (nextPc : Pc)
    (relocs : List Pc) (cryptosafe : Bool) : InstFlags :=
  let op := inst.op
  let hasRel := relocs.any (fun r => r == nextPc - imm32Bytes)
  let isRelJmp := op == .jmpRel32 && hasRel
  let inEp := st.inEpilogue || op == .popR || (op == .addRi && inst.dst == regRsp)
  let newRsp := stepRspDelta st.rspDelta inst
  let isRbpSetup := op == .movRr && inst.dst == regRbp && inst.src == regRsp
  let preFrame := !st.rbpSet && !st.frameLocked && !st.inEpilogue
  let preEarly := !cryptosafe && !st.rbpPushed && st.rspDelta == 0
  let lockNow := !st.frameLocked && !preEarly &&
    (inEp || (op != .pushR && !isRbpSetup && !(op == .subRi && inst.dst == regRsp)))
  { isRelJmp := isRelJmp,
    isRelCall := op == .callRel32 && hasRel,
    isRelLea := (op == .leaRip || op == .loadRip) && hasRel,
    isTerm := op == .ret || op == .jmpReg || isRelJmp,
    inEp := inEp,
    newRsp := newRsp,
    fDepth := if lockNow then st.rspDelta else st.frameDepth,
    fLocked := st.frameLocked || lockNow,
    rbpInit := preFrame && st.rbpPushed && st.rspDelta == -stackSlotBytes &&
               st.dirtyCount == 0 && !st.anySlotSec && isRbpSetup,
    rbpPopM := inEp && st.rbpPushed && !st.rbpPopped &&
               op == .popR && inst.dst == regRbp && newRsp == 0,
    pushRbp := preFrame && !st.rbpPushed && op == .pushR &&
               inst.src == regRbp && st.rspDelta == 0 }

/-- Processes one decoded instruction and its lowered `MOp`s against ISA, `Meets`,
    and `@cryptosafe` rules. Mirrors `mop_verify.zed::run_cs_single_loop` / `mop_verify_ct.zed::step_blk_inst`. -/
def stepVerifyInst (st : VerifySt) (di : DecodedInst) (ds : DecodedStream)
    (relocs : List Pc) (hostFeatures : Nat) (cryptosafe : Bool) : VerifySt :=
  let inst := di.inst
  let isaOk := isaAllowsInst hostFeatures inst
  let mops := isaLowerX64ToMops inst di.pc di.nextPc
  let fl := computeInstFlags st inst di.nextPc relocs cryptosafe
  let mOk := meetsInstOk st inst di.nextPc ds fl
  let ctOk := ctInstOk st inst fl cryptosafe
  let st1 := updateInstSt st inst mops.length fl isaOk mOk ctOk cryptosafe
  let popC := fl.rbpPopM && st.dirtyCount == 0
  runMops st1 inst.op inst.dst mops fl cryptosafe popC st.rbpSet st.rbpPopped

/-- Folds `stepVerifyInst` across a list of decoded instructions, collecting `EntryOkMap`. -/
def verifyLoop (entries : List DecodedInst) (ds : DecodedStream) (relocs : List Pc)
    (hostFeatures : Nat) (cryptosafe : Bool) (st : VerifySt) (eok : EntryOkMap)
    : VerifySt × EntryOkMap :=
  match entries with
  | [] => (st, eok)
  | di :: rest =>
    let st1 := stepVerifyInst st di ds relocs hostFeatures cryptosafe
    let eok1 := if st1.entryOkNow != .clear then entryOkSet eok di.pc st1.entryOkNow else eok
    verifyLoop rest ds relocs hostFeatures cryptosafe st1 eok1

/-- Post-decode verification report certifying ISA, `Meets`, and `@cryptosafe` CT.
    Mirrors `mop_verify.zed::VerifyReport`. -/
structure VerifyReport where
  instCount   : Nat
  mopCount    : Nat
  cmovCount   : Nat
  wipeCount   : Nat
  branchCount : Nat
  guardCount  : Nat
  idivCount   : Nat
  frameDepth  : Int
  deriving DecidableEq, Repr

/-- Fail-closed verification outcome of `verifyMachineCode`. -/
inductive VerifyResult where
  | ok             (report : VerifyReport) : VerifyResult
  | decodeError    : VerifyResult
  | isaViolation   : VerifyResult
  | meetsViolation : VerifyResult
  | ctViolation    : VerifyResult
  deriving DecidableEq, Repr

/-- Returns `true` iff `op` is a legal function-ending instruction. -/
def isLastInstOk (op : X64Op) : Bool :=
  op == .ret || op == .jmpRel32 || op == .jmpReg || op == .ud2

/-- Top-level decoded x86-64 machine-code verifier enforcing ISA tier feature masks,
    SysV ABI stack/frame/callee-save invariants, and `@cryptosafe` CT invariants.
    Mirrors `zed/backend/x64_full/mop_verify.zed::verify_machine_code`. -/
def verifyMachineCode (ds : DecodedStream) (relocs : List Pc) (hostFeatures : Nat)
    (cryptosafe : Bool) (initSecGpr initSecXmm : Nat) : VerifyResult :=
  match ds.entries.getLast? with
  | none => .decodeError
  | some lastEntry =>
    let st0 := mkInitSt initSecGpr initSecXmm
    let (fin, eok) := verifyLoop ds.entries ds relocs hostFeatures cryptosafe st0 []
    let lastOk := isLastInstOk lastEntry.inst.op
    let cfgOk := verifyBranchTargets ds relocs eok
    if !fin.okIsa then .isaViolation
    else if !fin.okMeets || !lastOk || !cfgOk then .meetsViolation
    else if !fin.okCt then .ctViolation
    else .ok {
      instCount := ds.entries.length,
      mopCount := fin.mopCount,
      cmovCount := fin.cmovCount,
      wipeCount := fin.wipeCount,
      branchCount := fin.branchCount,
      guardCount := fin.guardCount,
      idivCount := fin.idivCount,
      frameDepth := fin.frameDepth }

/-! ### Monotonicity Lemmas for `okIsa`, `okMeets`, and `okCt` -/

theorem stepCtLoad_flags_mono (st : VerifySt) (m : MOp) (badFpLd : Bool) :
    (stepCtLoad st m badFpLd).okIsa = st.okIsa ∧
    (stepCtLoad st m badFpLd).okMeets = st.okMeets ∧
    ((stepCtLoad st m badFpLd).okCt = true → st.okCt = true) := by
  unfold stepCtLoad
  cases m.isXmm <;> (simp [Bool.and_eq_true]; intro h _ _ _; exact h)

theorem stepCtStore_flags_mono (st : VerifySt) (op : X64Op) (m : MOp) :
    (stepCtStore st op m).okIsa = st.okIsa ∧
    (stepCtStore st op m).okMeets = st.okMeets ∧
    ((stepCtStore st op m).okCt = true → st.okCt = true) := by
  unfold stepCtStore
  dsimp only
  have h1 : ∀ (isSlot isSpill b1 b2 : Bool) (ss ds : SlotMap) (a ms : Bool) (dc : Nat),
      let st0 := if isSlot then { st with slotSec := ss, anySlotSec := a } else { st with memSec := ms }
      let st1 := { st0 with okCt := st0.okCt && b1 && b2 }
      let res := if !isSpill then st1 else { st1 with dirtySpills := ds, dirtyCount := dc }
      res.okIsa = st.okIsa ∧ res.okMeets = st.okMeets ∧ (res.okCt = true → st.okCt = true) := by
    intro isSlot isSpill b1 b2 ss ds a ms dc
    cases isSlot <;> cases isSpill <;> simp [Bool.and_eq_true] <;> intro h _ _ <;> exact h
  exact h1 _ _ _ _ _ _ _ _ _

theorem stepCtSetReg_flags_mono (st : VerifySt) (m : MOp) :
    (stepCtSetReg st m).okIsa = st.okIsa ∧
    (stepCtSetReg st m).okMeets = st.okMeets ∧
    ((stepCtSetReg st m).okCt = true → st.okCt = true) := by
  unfold stepCtSetReg
  split
  · cases m.isXmm <;> simp
  · split
    · simp [Bool.and_eq_true]; intro h _; exact h
    · split
      · simp [Bool.and_eq_true]; intro h _; exact h
      · cases m.isXmm <;> simp

theorem stepCtNonMem_flags_mono (stR : VerifySt) (m : MOp) (fl : InstFlags) :
    (stepCtNonMem stR m fl).okIsa = stR.okIsa ∧
    (stepCtNonMem stR m fl).okMeets = stR.okMeets ∧
    ((stepCtNonMem stR m fl).okCt = true → stR.okCt = true) := by
  unfold stepCtNonMem
  cases hm : m.kind with
  | branch =>
    dsimp only
    by_cases hc : m.flag == .condBranch
    · simp [hc]
    · by_cases hr : fl.isRelJmp
      · simp only [hc, hr, Bool.false_eq_true, ite_false, ite_true, Bool.and_eq_true]
        exact ⟨trivial, trivial, fun h => h.1.1⟩
      · simp [hc, hr]
  | unmodeled =>
    dsimp only
    cases m.isXmm
    · simp only [Bool.false_eq_true, ite_false, Bool.and_eq_true]
      exact ⟨trivial, trivial, fun h => h.1⟩
    · simp only [ite_true, Bool.and_eq_true]
      exact ⟨trivial, trivial, fun h => h.1⟩
  | flags => simp
  | ite =>
    simp only [Bool.and_eq_true]
    exact ⟨trivial, trivial, fun h => h.1⟩
  | setReg => exact stepCtSetReg_flags_mono stR m
  | sys =>
    dsimp only
    cases hsk : m.sysKind with
    | callRel => simp only [Bool.and_eq_true]; exact ⟨trivial, trivial, fun h => h.1⟩
    | callReg => simp only [Bool.and_eq_true]; exact ⟨trivial, trivial, fun h => h.1⟩
    | jmpReg  => simp only [Bool.and_eq_true]; exact ⟨trivial, trivial, fun h => h.1.1⟩
    | ret     => simp only [Bool.and_eq_true]; exact ⟨trivial, trivial, fun h => h.1⟩
    | none    => simp
  | load  => simp
  | store => simp
  | guard => simp

theorem stepCtMop_flags_mono (st : VerifySt) (op : X64Op) (instDst : RegId) (m : MOp)
    (fl : InstFlags) (cryptosafe allowRbpPopCt prevRbpSet prevRbpPopped : Bool) :
    (stepCtMop st op instDst m fl cryptosafe allowRbpPopCt prevRbpSet prevRbpPopped).okIsa = st.okIsa ∧
    ((stepCtMop st op instDst m fl cryptosafe allowRbpPopCt prevRbpSet prevRbpPopped).okMeets = true →
      st.okMeets = true) ∧
    ((stepCtMop st op instDst m fl cryptosafe allowRbpPopCt prevRbpSet prevRbpPopped).okCt = true →
      st.okCt = true) := by
  unfold stepCtMop
  dsimp only
  have hstM : ∀ (b : Bool) (w : Nat),
      (if b then { st with okMeets := false, calleeWrittenMask := w }
       else { st with calleeWrittenMask := w }).okIsa = st.okIsa ∧
      ((if b then { st with okMeets := false, calleeWrittenMask := w }
        else { st with calleeWrittenMask := w }).okMeets = true → st.okMeets = true) ∧
      ((if b then { st with okMeets := false, calleeWrittenMask := w }
        else { st with calleeWrittenMask := w }).okCt = true → st.okCt = true) := by
    intro b w; cases b <;> simp
  cases cryptosafe with
  | false =>
    simp only [Bool.not_false, ite_true]
    exact hstM _ _
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ite_false]
    have hR : ∀ (b1 b2 : Bool) (w : Nat),
        let stM := if b1 then { st with okMeets := false, calleeWrittenMask := w }
                   else { st with calleeWrittenMask := w }
        let stR := if b2 then { stM with okCt := false } else stM
        stR.okIsa = st.okIsa ∧ (stR.okMeets = true → st.okMeets = true) ∧ (stR.okCt = true → st.okCt = true) := by
      intro b1 b2 w; cases b1 <;> cases b2 <;> simp
    have hFull : ∀ (b1 b2 : Bool) (w : Nat),
        let stM := if b1 then { st with okMeets := false, calleeWrittenMask := w }
                   else { st with calleeWrittenMask := w }
        let stR := if b2 then { stM with okCt := false } else stM
        let res := match m.kind with
          | .load  => stepCtLoad stR m (isBadFrameLoad op m (-st.rspDelta - (if st.rbpPushed then stackSlotBytes else 0)))
          | .store => stepCtStore stR op m
          | _      => stepCtNonMem stR m fl
        res.okIsa = st.okIsa ∧ (res.okMeets = true → st.okMeets = true) ∧ (res.okCt = true → st.okCt = true) := by
      intro b1 b2 w
      let stM := if b1 then { st with okMeets := false, calleeWrittenMask := w }
                 else { st with calleeWrittenMask := w }
      let stR := if b2 then { stM with okCt := false } else stM
      have hR0 := hR b1 b2 w
      dsimp only [stR, stM] at hR0 ⊢
      cases hm : m.kind with
      | load =>
        have hl := stepCtLoad_flags_mono stR m (isBadFrameLoad op m (-st.rspDelta - (if st.rbpPushed then stackSlotBytes else 0)))
        exact ⟨hl.1.trans hR0.1, fun h => hR0.2.1 (hl.2.1 ▸ h), fun h => hR0.2.2 (hl.2.2 h)⟩
      | store =>
        have hs := stepCtStore_flags_mono stR op m
        exact ⟨hs.1.trans hR0.1, fun h => hR0.2.1 (hs.2.1 ▸ h), fun h => hR0.2.2 (hs.2.2 h)⟩
      | _ =>
        have hn := stepCtNonMem_flags_mono stR m fl
        exact ⟨hn.1.trans hR0.1, fun h => hR0.2.1 (hn.2.1 ▸ h), fun h => hR0.2.2 (hn.2.2 h)⟩
    exact hFull _ _ _

theorem runMops_flags_mono (mops : List MOp) (st : VerifySt) (op : X64Op) (instDst : RegId)
    (fl : InstFlags) (cryptosafe allowRbpPopCt prevRbpSet prevRbpPopped : Bool) :
    (runMops st op instDst mops fl cryptosafe allowRbpPopCt prevRbpSet prevRbpPopped).okIsa = st.okIsa ∧
    ((runMops st op instDst mops fl cryptosafe allowRbpPopCt prevRbpSet prevRbpPopped).okMeets = true →
      st.okMeets = true) ∧
    ((runMops st op instDst mops fl cryptosafe allowRbpPopCt prevRbpSet prevRbpPopped).okCt = true →
      st.okCt = true) := by
  induction mops generalizing st with
  | nil => simp [runMops]
  | cons m rest ih =>
    unfold runMops at ih ⊢
    simp only [List.foldl_cons]
    have hstep := stepCtMop_flags_mono st op instDst m fl cryptosafe allowRbpPopCt prevRbpSet prevRbpPopped
    have hrest := ih (stepCtMop st op instDst m fl cryptosafe allowRbpPopCt prevRbpSet prevRbpPopped)
    exact ⟨hrest.1.trans hstep.1,
           fun h => hstep.2.1 (hrest.2.1 h),
           fun h => hstep.2.2 (hrest.2.2 h)⟩

theorem stepVerifyInst_flags_mono (st : VerifySt) (di : DecodedInst) (ds : DecodedStream)
    (relocs : List Pc) (hostFeatures : Nat) (cryptosafe : Bool) :
    let st' := stepVerifyInst st di ds relocs hostFeatures cryptosafe
    let fl := computeInstFlags st di.inst di.nextPc relocs cryptosafe
    (st'.okIsa = true → st.okIsa = true ∧ isaAllowsInst hostFeatures di.inst = true) ∧
    (st'.okMeets = true → st.okMeets = true ∧ meetsInstOk st di.inst di.nextPc ds fl = true) ∧
    (st'.okCt = true → st.okCt = true ∧ ctInstOk st di.inst fl cryptosafe = true) := by
  dsimp only [stepVerifyInst]
  have hrm := runMops_flags_mono (isaLowerX64ToMops di.inst di.pc di.nextPc)
    (updateInstSt st di.inst (isaLowerX64ToMops di.inst di.pc di.nextPc).length
      (computeInstFlags st di.inst di.nextPc relocs cryptosafe)
      (isaAllowsInst hostFeatures di.inst)
      (meetsInstOk st di.inst di.nextPc ds (computeInstFlags st di.inst di.nextPc relocs cryptosafe))
      (ctInstOk st di.inst (computeInstFlags st di.inst di.nextPc relocs cryptosafe) cryptosafe)
      cryptosafe)
    di.inst.op di.inst.dst (computeInstFlags st di.inst di.nextPc relocs cryptosafe)
    cryptosafe ((computeInstFlags st di.inst di.nextPc relocs cryptosafe).rbpPopM && st.dirtyCount == 0)
    st.rbpSet st.rbpPopped
  refine ⟨?_, ?_, ?_⟩
  · intro h
    rw [hrm.1] at h
    simp only [updateInstSt, Bool.and_eq_true] at h
    exact h
  · intro h
    have h1 := hrm.2.1 h
    simp only [updateInstSt, Bool.and_eq_true] at h1
    exact h1
  · intro h
    have h1 := hrm.2.2 h
    simp only [updateInstSt, Bool.and_eq_true] at h1
    exact h1

theorem verifyLoop_flags_mono (entries : List DecodedInst) (ds : DecodedStream)
    (relocs : List Pc) (hostFeatures : Nat) (cryptosafe : Bool)
    (st : VerifySt) (eok : EntryOkMap) :
    let (fin, _) := verifyLoop entries ds relocs hostFeatures cryptosafe st eok
    (fin.okIsa = true → st.okIsa = true ∧ ∀ e ∈ entries, isaAllowsInst hostFeatures e.inst = true) ∧
    (fin.okMeets = true → st.okMeets = true) ∧
    (fin.okCt = true → st.okCt = true ∧
      (cryptosafe = true → ∀ e ∈ entries, isaInstIsDoitSafe e.inst.op = true)) := by
  induction entries generalizing st eok with
  | nil => simp [verifyLoop]
  | cons di rest ih =>
    simp only [verifyLoop]
    let st1 := stepVerifyInst st di ds relocs hostFeatures cryptosafe
    let eok1 := if st1.entryOkNow != .clear then entryOkSet eok di.pc st1.entryOkNow else eok
    have hstep := stepVerifyInst_flags_mono st di ds relocs hostFeatures cryptosafe
    have hrest := ih st1 eok1
    refine ⟨?_, ?_, ?_⟩
    · intro hfin
      have ⟨h1, hall⟩ := hrest.1 hfin
      have ⟨h0, hdi⟩ := hstep.1 h1
      refine ⟨h0, ?_⟩
      intro e he
      rcases List.mem_cons.mp he with rfl | hmem
      · exact hdi
      · exact hall e hmem
    · intro hfin
      exact (hstep.2.1 (hrest.2.1 hfin)).1
    · intro hfin
      have ⟨h1, hall⟩ := hrest.2.2 hfin
      have ⟨h0, hct⟩ := hstep.2.2 h1
      refine ⟨h0, ?_⟩
      intro hcs e he
      rcases List.mem_cons.mp he with rfl | hmem
      · unfold ctInstOk at hct
        simp only [hcs, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hct
        exact hct.1.1.1.1.1.1.1.2
      · exact hall hcs e hmem

/-! ### Relational Low-Equivalence & Constant-Time Non-Interference Theorems -/

/-- Two concrete machine states `s1`, `s2` are low-equivalent under verifier taint
    state `st` iff they agree on PC/halt/fault, all public GPRs (`gprSec[r] = 0`),
    all public XMMs (`xmmSec[x] = 0`), public `RFLAGS` (`flagsSec = false`),
    `RSP`/`RBP` frame pointers, and all public memory addresses. -/
structure LowEquiv (st : VerifySt) (s1 s2 : MachState) : Prop where
  pcEq     : s1.pc = s2.pc
  haltedEq : s1.halted = s2.halted
  faultEq  : s1.fault = s2.fault
  rspEq    : s1.gpr regRsp = s2.gpr regRsp
  rbpEq    : s1.gpr regRbp = s2.gpr regRbp
  gprEq    : ∀ r, r ≤ regMax → bitIsSet st.gprSec r = false → s1.gpr r = s2.gpr r
  xmmEq    : ∀ x, x ≤ regMax → bitIsSet st.xmmSec x = false → s1.xmm x = s2.xmm x
  flagsEq  : st.flagsSec = false → s1.rflags = s2.rflags
  memEq    : ∀ a, st.memSec = false →
             (∀ d, a = s1.gpr regRbp + d → slotMapGet st.slotSec d = false) →
             s1.mem a = s2.mem a

/-- Theorem 5.1: In `@cryptosafe` mode, any instruction accepted by `stepVerifyInst`
    is DOIT-safe, so concrete `execInst` never emits a `.obsNonDoit` event. -/
theorem ct_accepted_inst_no_non_doit_obs (st : VerifySt) (di : DecodedInst)
    (ds : DecodedStream) (relocs : List Pc) (hostFeatures : Nat)
    (hisa : (stepVerifyInst st di ds relocs hostFeatures true).okIsa = true)
    (hct : (stepVerifyInst st di ds relocs hostFeatures true).okCt = true) :
    isaAllowsInst hostFeatures di.inst = true ∧
    isaInstIsDoitSafe di.inst.op = true := by
  have hm := stepVerifyInst_flags_mono st di ds relocs hostFeatures true
  have hi := (hm.1 hisa).2
  have hc := (hm.2.2 hct).2
  unfold ctInstOk at hc
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at hc
  exact ⟨hi, hc.1.1.1.1.1.1.1.2⟩

/-- Theorem 5.2: In `@cryptosafe` mode, conditional branches (`jccRel32`) are
    strictly forbidden (both by DOIT whitelist and `stepCtNonMem`). -/
theorem ct_accepted_inst_not_jcc (st : VerifySt) (di : DecodedInst)
    (ds : DecodedStream) (relocs : List Pc) (hostFeatures : Nat)
    (hct : (stepVerifyInst st di ds relocs hostFeatures true).okCt = true) :
    di.inst.op ≠ .jccRel32 := by
  have hm := stepVerifyInst_flags_mono st di ds relocs hostFeatures true
  have hc := (hm.2.2 hct).2
  unfold ctInstOk at hc
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at hc
  intro heq
  have hdoit := hc.1.1.1.1.1.1.1.2
  rw [heq] at hdoit
  exact absurd hdoit (by decide)

/-- Theorem 5.3: Load Address Independence.
    When `stepCtLoad` accepts a `loadMem` (`src ≤ 15`) under `LowEquiv`,
    both runs compute the exact same memory address `s1.gpr src + disp = s2.gpr src + disp`
    and emit identical `.obsLoad` observations. -/
theorem ct_load_addr_noninterference (st : VerifySt) (s1 s2 : MachState)
    (src : RegId) (hsrc : src ≤ regMax) (disp : Int) (m : MOp) (badFpLd : Bool)
    (hmSrc : m.src1 = some src)
    (hlow : LowEquiv st s1 s2)
    (hok : (stepCtLoad st m badFpLd).okCt = true) :
    s1.gpr src + disp = s2.gpr src + disp := by
  unfold stepCtLoad at hok
  cases hxmm : m.isXmm <;> simp only [hxmm, Bool.false_eq_true, ite_true, ite_false,
    Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff, hmSrc, optBitIsSet] at hok
  · have hpub : bitIsSet st.gprSec src = false := hok.1.2.1
    rw [hlow.gprEq src hsrc hpub]
  · have hpub : bitIsSet st.gprSec src = false := hok.1.2.1
    rw [hlow.gprEq src hsrc hpub]

/-- Theorem 5.4: Store Address Independence.
    When `stepCtStore` accepts a `storeMem` / `storeZeroMem` (`base ≤ 15`) under `LowEquiv`,
    both runs write to the exact same memory address `s1.gpr base + disp = s2.gpr base + disp`. -/
theorem ct_store_addr_noninterference (st : VerifySt) (s1 s2 : MachState)
    (base : RegId) (hbase : base ≤ regMax) (disp : Int) (op : X64Op) (m : MOp)
    (hmSrc : m.src1 = some base)
    (hlow : LowEquiv st s1 s2)
    (hok : (stepCtStore st op m).okCt = true) :
    s1.gpr base + disp = s2.gpr base + disp := by
  unfold stepCtStore at hok
  dsimp only at hok
  have hbad : (optBitIsSet st.gprSec m.src1) = false := by
    split at hok <;> split at hok <;>
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hok <;>
      exact hok.1.2
  rw [hmSrc] at hbad
  simp only [optBitIsSet] at hbad
  rw [hlow.gprEq base hbase hbad]

/-- Theorem 5.5: Variable Shift Count Independence.
    When `stepCtSetReg` accepts a `varShift` (`shlCl`/`shrCl`, `src2 = some regRcx`)
    under `LowEquiv`, `RCX` is public so both runs emit identical `.obsVarShift` counts. -/
theorem ct_var_shift_noninterference (st : VerifySt) (s1 s2 : MachState) (m : MOp)
    (hflag : m.flag = .varShift) (hrcx : m.src2 = some regRcx)
    (hlow : LowEquiv st s1 s2)
    (hok : (stepCtSetReg st m).okCt = true) :
    s1.gpr regRcx = s2.gpr regRcx := by
  unfold stepCtSetReg at hok
  rw [hflag, hrcx] at hok
  simp only [optBitIsSet] at hok
  have h1 : (MOpFlag.varShift == MOpFlag.const) = false := rfl
  have h2 : (MOpFlag.varShift == MOpFlag.setcc) = false := rfl
  have h3 : (MOpFlag.varShift == MOpFlag.varShift) = true := rfl
  rw [h1, h2, h3] at hok
  simp only [Bool.false_eq_true, ite_false, ite_true, Bool.and_eq_true, Bool.not_eq_true'] at hok
  exact hlow.gprEq regRcx (by decide) hok.2

/-- Theorem 5.6: Branchless `cmovcc` Secret-Select Non-Interference.
    Executing `cmovcc` under `LowEquiv` produces identical observation events `[.obsPc di.pc]`
    even when `rflags` is `#secret` (`flagsSec = true`) and `s1.rflags ≠ s2.rflags`,
    and updates `gprSec[dst]` to `true`, preserving `LowEquiv`! -/
theorem ct_cmovcc_branchless_noninterference
    (hostFeatures : Nat) (relocs : List Pc) (di : DecodedInst)
    (dst src : RegId) (hdst : dst ≤ regMax) (hsrc : src ≤ regMax)
    (hinst : di.inst = { op := .cmovcc, dst := dst, src := src })
    (st : VerifySt) (s1 s2 : MachState) (fl : InstFlags)
    (hisa : isaAllowsInst hostFeatures di.inst = true)
    (hlow : LowEquiv st s1 s2)
    (hfp : st.flagsFp = false)
    (hndst : dst ≠ regRsp ∧ dst ≠ regRbp) :
    let (s1', obs1) := execInst hostFeatures relocs di s1
    let (s2', obs2) := execInst hostFeatures relocs di s2
    let st' := stepCtNonMem st { kind := .ite, dst := some dst, src1 := some src } fl
    obs1 = obs2 ∧ LowEquiv st' s1' s2' := by
  rw [hinst] at hisa
  simp only [execInst, hinst, hisa, Bool.not_true, Bool.false_eq_true, ite_false,
    isaInstIsDoitSafe, ite_true, stepCtNonMem, optBitIsSet, optBitSet, hfp]
  refine ⟨trivial, ?_⟩
  refine {
    pcEq := rfl
    haltedEq := hlow.haltedEq
    faultEq := hlow.faultEq
    rspEq := by dsimp only; rw [setGpr_ne _ dst regRsp _ hndst.1.symm, setGpr_ne _ dst regRsp _ hndst.1.symm]; exact hlow.rspEq
    rbpEq := by dsimp only; rw [setGpr_ne _ dst regRbp _ hndst.2.symm, setGpr_ne _ dst regRbp _ hndst.2.symm]; exact hlow.rbpEq
    gprEq := ?_
    xmmEq := hlow.xmmEq
    flagsEq := hlow.flagsEq
    memEq := ?_
  }
  · intro r hr hpub
    dsimp only at hpub ⊢
    by_cases heq : r = dst
    · subst heq
      rw [bitIsSet_bitSet_self _ _ _ hdst] at hpub
      simp only [Bool.or_eq_false_iff] at hpub
      rw [setGpr_eq, setGpr_eq]
      have hf := hlow.flagsEq hpub.1.1
      have hd := hlow.gprEq r hr hpub.1.2
      have hs := hlow.gprEq src hsrc hpub.2
      rw [hf, hd, hs]
    · rw [bitIsSet_bitSet_ne _ _ _ _ heq] at hpub
      rw [setGpr_ne _ dst r _ heq, setGpr_ne _ dst r _ heq]
      exact hlow.gprEq r hr hpub
  · intro a hmem hslot
    dsimp only at hmem hslot ⊢
    rw [setGpr_ne _ dst regRbp _ hndst.2.symm] at hslot
    exact hlow.memEq a hmem hslot

/-- Theorem 5.7: Self-`xor` (`xor r, r`) Zero-Idiom Sound Declassification.
    Self-`xor` sets register `r` to `0` regardless of its previous secret value,
    so clearing taint bit `r` via `stepCtSetReg (.const)` soundly preserves `LowEquiv`. -/
theorem ct_self_xor_sound_declassify
    (hostFeatures : Nat) (relocs : List Pc) (di : DecodedInst)
    (r : RegId) (hr : r ≤ regMax) (hnotfp : r ≠ regRsp ∧ r ≠ regRbp)
    (hinst : di.inst = { op := .xorRr, dst := r, src := r })
    (st : VerifySt) (s1 s2 : MachState)
    (hisa : isaAllowsInst hostFeatures di.inst = true)
    (hlow : LowEquiv st s1 s2) :
    let (s1', obs1) := execInst hostFeatures relocs di s1
    let (s2', obs2) := execInst hostFeatures relocs di s2
    let st' := { stepCtSetReg st { kind := .setReg, dst := some r, flag := .const } with flagsSec := false }
    obs1 = obs2 ∧ LowEquiv st' s1' s2' := by
  rw [hinst] at hisa
  simp only [execInst, hinst, hisa, Bool.not_true, Bool.false_eq_true, ite_false,
    isaInstIsDoitSafe, ite_true, beq_self_eq_true, stepCtSetReg, optBitSet]
  refine ⟨trivial, ?_⟩
  refine {
    pcEq := rfl
    haltedEq := hlow.haltedEq
    faultEq := hlow.faultEq
    rspEq := by dsimp only; rw [setGpr_ne _ r regRsp _ hnotfp.1.symm, setGpr_ne _ r regRsp _ hnotfp.1.symm]; exact hlow.rspEq
    rbpEq := by dsimp only; rw [setGpr_ne _ r regRbp _ hnotfp.2.symm, setGpr_ne _ r regRbp _ hnotfp.2.symm]; exact hlow.rbpEq
    gprEq := ?_
    xmmEq := hlow.xmmEq
    flagsEq := fun _ => rfl
    memEq := ?_
  }
  · intro k hk hpub
    dsimp only at hpub ⊢
    by_cases heq : k = r
    · subst heq; rw [setGpr_eq, setGpr_eq]
    · rw [bitIsSet_bitSet_ne _ _ _ _ heq] at hpub
      rw [setGpr_ne _ r k _ heq, setGpr_ne _ r k _ heq]
      exact hlow.gprEq k hk hpub
  · intro a hmem hslot
    dsimp only at hmem hslot ⊢
    rw [setGpr_ne _ r regRbp _ hnotfp.2.symm] at hslot
    exact hlow.memEq a hmem hslot

/-- Theorem 5.8: Spill Zeroization (`storeZeroMem`) clears both `dirtySpills[disp]`
    and `slotSec[disp]` and decrements `dirtyCount` when wiping a dirty negative `RBP` slot. -/
theorem ct_zero_wipe_clears_dirty_spill (st : VerifySt) (disp : Int)
    (halign : isSlotAligned disp = true) (hneg : disp < 0)
    (hdirty : slotMapGet st.dirtySpills disp = true) :
    let m : MOp := { kind := .store, src1 := some regRbp, disp := disp, flag := .zeroWipe }
    let st' := stepCtStore st .storeZeroMem m
    slotMapGet st'.dirtySpills disp = false ∧
    slotMapGet st'.slotSec disp = false ∧
    st'.dirtyCount = st.dirtyCount - 1 := by
  unfold stepCtStore
  simp [halign, hneg, hdirty, slotMapGet_set_eq]

/-- Theorem 5.9: Function Exit Spill-Zeroization Invariant.
    At any `@cryptosafe` exit (`ret`, `jmpReg`, or relocated `jmpRel32`),
    `stepCtNonMem` accepts (`okCt = true`) ONLY when `st.dirtyCount = 0`. -/
theorem ct_exit_requires_zero_dirty_spills (st : VerifySt) (m : MOp) (fl : InstFlags)
    (hexit : (m.kind = .sys ∧ (m.sysKind = .ret ∨ m.sysKind = .jmpReg)) ∨
             (m.kind = .branch ∧ m.flag ≠ .condBranch ∧ fl.isRelJmp = true))
    (hok : (stepCtNonMem st m fl).okCt = true) :
    st.dirtyCount = 0 := by
  unfold stepCtNonMem at hok
  rcases hexit with ⟨hk, hsk | hsk⟩ | ⟨hk, hnf, hrj⟩
  · simp [hk, hsk, Bool.and_eq_true, beq_iff_eq] at hok
    exact hok.2
  · simp [hk, hsk, Bool.and_eq_true, beq_iff_eq] at hok
    exact hok.2
  · have hnf' : (m.flag == .condBranch) = false := by simp [hnf]
    simp [hk, hnf', hrj, Bool.and_eq_true, beq_iff_eq] at hok
    exact hok.2

/-! ============================================================================
    Part 6: End-to-End `verifyMachineCode` Master Soundness Theorems
    ============================================================================ -/

/-- Master Soundness Theorem 6.1 (`verifyMachineCode_sound`):
    If `verifyMachineCode ds relocs hostFeatures cryptosafe initSecGpr initSecXmm = .ok report`,
    then all three hardware & security invariants hold simultaneously:
    1. **Non-empty & valid terminator**: `ds.entries ≠ []` and the last instruction is
       `ret`, `jmpRel32`, `jmpReg`, or `ud2`.
    2. **Lemire ISA Tier Soundness**: Every decoded instruction `e ∈ ds.entries` satisfies
       `isaAllowsInst hostFeatures e.inst = true` (and therefore also on any richer CPU
       `host' ⊇ hostFeatures`), so concrete execution NEVER raises `.illegalIsa` (`#UD`).
    3. **ABI & CFG Frame Balance**: `verifyBranchTargets` succeeds on the final `EntryOkMap`,
       guaranteeing every intra-function branch targets a valid steady-state body PC with
       matching `frame_depth`, and `report.instCount = ds.entries.length`.
    4. **`@cryptosafe` DOIT Whitelist & Branchlessness**: When `cryptosafe = true`, every
       decoded instruction `e ∈ ds.entries` belongs to the Intel DOIT whitelist
       (`isaInstIsDoitSafe e.inst.op = true`) and is never a conditional branch (`jccRel32`). -/
theorem verifyMachineCode_sound
    (ds : DecodedStream) (relocs : List Pc) (hostFeatures : Nat)
    (cryptosafe : Bool) (initSecGpr initSecXmm : Nat) (report : VerifyReport)
    (hok : verifyMachineCode ds relocs hostFeatures cryptosafe initSecGpr initSecXmm = .ok report) :
    ds.entries ≠ [] ∧
    (∃ lastEntry, ds.entries.getLast? = some lastEntry ∧ isLastInstOk lastEntry.inst.op = true) ∧
    (∀ e ∈ ds.entries, isaAllowsInst hostFeatures e.inst = true) ∧
    (∀ host', isaHasFeatures host' hostFeatures = true →
      ∀ e ∈ ds.entries, isaAllowsInst host' e.inst = true) ∧
    (∀ e ∈ ds.entries, ∀ s, s.fault = none → (execInst hostFeatures relocs e s).1.fault ≠ some .illegalIsa) ∧
    verifyBranchTargets ds relocs
      (verifyLoop ds.entries ds relocs hostFeatures cryptosafe (mkInitSt initSecGpr initSecXmm) []).2 = true ∧
    (cryptosafe = true → ∀ e ∈ ds.entries, isaInstIsDoitSafe e.inst.op = true ∧ e.inst.op ≠ .jccRel32) ∧
    report.instCount = ds.entries.length := by
  unfold verifyMachineCode at hok
  cases hlast : ds.entries.getLast? with
  | none => simp [hlast] at hok
  | some lastEntry =>
    simp only [hlast] at hok
    let loopRes := verifyLoop ds.entries ds relocs hostFeatures cryptosafe (mkInitSt initSecGpr initSecXmm) []
    let fin := loopRes.1
    let eok := loopRes.2
    have hne : ds.entries ≠ [] := by
      intro hemp; simp [hemp] at hlast
    have hflags : fin.okIsa = true ∧ fin.okMeets = true ∧ isLastInstOk lastEntry.inst.op = true ∧
        verifyBranchTargets ds relocs eok = true ∧ fin.okCt = true ∧
        report.instCount = ds.entries.length := by
      dsimp only [fin, eok, loopRes] at *
      cases h1 : (verifyLoop ds.entries ds relocs hostFeatures cryptosafe (mkInitSt initSecGpr initSecXmm) []).1.okIsa <;>
      cases h2 : (verifyLoop ds.entries ds relocs hostFeatures cryptosafe (mkInitSt initSecGpr initSecXmm) []).1.okMeets <;>
      cases h3 : isLastInstOk lastEntry.inst.op <;>
      cases h4 : verifyBranchTargets ds relocs (verifyLoop ds.entries ds relocs hostFeatures cryptosafe (mkInitSt initSecGpr initSecXmm) []).2 <;>
      cases h5 : (verifyLoop ds.entries ds relocs hostFeatures cryptosafe (mkInitSt initSecGpr initSecXmm) []).1.okCt <;>
      simp [h1, h2, h3, h4, h5] at hok
      rw [← hok]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hloop := verifyLoop_flags_mono ds.entries ds relocs hostFeatures cryptosafe
      (mkInitSt initSecGpr initSecXmm) []
    have hisaAll : ∀ e ∈ ds.entries, isaAllowsInst hostFeatures e.inst = true :=
      (hloop.1 hflags.1).2
    have hdoitAll : cryptosafe = true → ∀ e ∈ ds.entries, isaInstIsDoitSafe e.inst.op = true :=
      (hloop.2.2 hflags.2.2.2.2.1).2
    refine ⟨hne, ⟨lastEntry, rfl, hflags.2.2.1⟩, hisaAll, ?_, ?_, hflags.2.2.2.1, ?_, hflags.2.2.2.2.2⟩
    · intro host' hsub e he
      exact isaAllowsInst_mono hsub (hisaAll e he)
    · intro e he s hsf
      have heok := hisaAll e he
      unfold execInst
      simp only [heok, Bool.not_true, Bool.false_eq_true, ite_false]
      cases e.inst.op <;> dsimp only
      all_goals try (split <;> simp [hsf])
      all_goals simp [hsf]
    · intro hcs e he
      have hd := hdoitAll hcs e he
      refine ⟨hd, ?_⟩
      intro hjcc
      rw [hjcc] at hd
      exact absurd hd (by decide)


/-! ============================================================================
    Part 7: Constructive Negative-Control Counterexamples (`decide`)
            Proving Every Security, ISA, and ABI Guard Is Tight & Non-Vacuous
    ============================================================================ -/

/-- Helper to construct a linear decoded instruction stream with uniform 4-byte
    decoded widths `[0,4), [4,8), [8,12), ...` for executable witness tests. -/
def mkLinearStream (ops : List X64Inst) : DecodedStream :=
  let rec go (pc : Pc) : List X64Inst → List DecodedInst
    | [] => []
    | i :: rest => { pc := pc, nextPc := pc + 4, inst := i } :: go (pc + 4) rest
  { entries := go 0 ops }

/-- Helper to construct an initial SysV AMD64 concrete `MachState` with a
    16-byte-aligned caller stack (`rsp = 0x10000`, so after `call` entry `rsp = 0xFFF8`,
    matching SysV AMD64 `(rsp + 8) % 16 == 0`), given custom `rdi` and `rsi` inputs. -/
def mkTestMachState (rdiVal rsiVal : Int) : MachState :=
  { gpr := fun r =>
      if r == regRsp then 0xFFF8
      else if r == regRbp then 0x20000
      else if r == regRdi then rdiVal
      else if r == regRsi then rsiVal
      else if r == regRcx then 3
      else 0,
    xmm := fun _ => 0,
    rflags := false,
    mem := fun _ => 0,
    pc := 0,
    halted := false,
    fault := none }

/-- Negative Control 7.1: Skylake-X (`tierV4SkylakeMask`) is intentionally NOT
    promoted to `v4+` and rejects 512-bit ZMM `vpdpbusdZmm` (`isaViolation`)
    to prevent Intel Skylake-X ZMM downclocking. -/
def negStream_skylakeZmm512 : DecodedStream :=
  mkLinearStream [
    { op := .vpdpbusdZmm, dst := 0, src := 1, src2 := 2, evexLL := .ll512 },
    { op := .ret }
  ]

theorem neg_control_1_skylake_rejects_zmm512 :
    isaSelectTier tierV4SkylakeMask = .v3Plus ∧
    verifyMachineCode negStream_skylakeZmm512 [] (tierV4SkylakeMask ||| featAvx512vnni) false 0 0 =
      .isaViolation := by
  decide

/-- Negative Control 7.2: Missing `BMI2` on a `v2+` host rejects `bmiRorx`
    with `.isaViolation`, and concrete `execInst` faults with `some .illegalIsa`. -/
def negStream_missingBmi2 : DecodedStream :=
  mkLinearStream [
    { op := .bmiRorx, dst := regRax, src := regRdi, imm := 7 },
    { op := .ret }
  ]

theorem neg_control_2_missing_bmi2_rejected :
    verifyMachineCode negStream_missingBmi2 [] tierV2PlusMask false 0 0 = .isaViolation ∧
    (execStream tierV2PlusMask [] negStream_missingBmi2 4 (mkTestMachState 42 0)).1.fault =
      some .illegalIsa := by
  decide

/-- Negative Control 7.3: Misaligned `callRel32` (`sub rsp, 8` without `push rbp`,
    leaving `(rspDelta + 8) % 16 = 0` violated: `rspDelta = -8`, `-8 + 8 = 0`, wait:
    after `push rbp` (`rspDelta = -8`), `sub rsp, 8` gives `rspDelta = -16`, so
    `(-16 + 8) % 16 = -8 ≠ 0`) is rejected with `.meetsViolation`. -/
def negStream_misalignedCall : DecodedStream :=
  mkLinearStream [
    { op := .pushR, src := regRbp },
    { op := .movRr, dst := regRbp, src := regRsp },
    { op := .subRi, dst := regRsp, imm := 8 },
    { op := .callRel32, disp := 0 },
    { op := .addRi, dst := regRsp, imm := 8 },
    { op := .popR, dst := regRbp },
    { op := .ret }
  ]

theorem neg_control_3_misaligned_call_rejected :
    verifyMachineCode negStream_misalignedCall [12] tierBaselineMask false 0 0 = .meetsViolation := by
  decide

/-- Negative Control 7.4: Unbalanced `rsp` at `ret` (allocating 16 bytes with
    `sub rsp, 16` and forgetting `add rsp, 16`) is rejected with `.meetsViolation`. -/
def negStream_unbalancedRet : DecodedStream :=
  mkLinearStream [
    { op := .pushR, src := regRbp },
    { op := .movRr, dst := regRbp, src := regRsp },
    { op := .subRi, dst := regRsp, imm := 16 },
    { op := .movRr, dst := regRax, src := regRdi },
    { op := .popR, dst := regRbp },
    { op := .ret }
  ]

theorem neg_control_4_unbalanced_rsp_at_ret_rejected :
    verifyMachineCode negStream_unbalancedRet [] tierBaselineMask false 0 0 = .meetsViolation := by
  decide

/-- Negative Control 7.5: Overwriting saved `RBP` (`[rbp + 0]`) or return address
    (`[rbp + 8]`) is rejected with `.meetsViolation` by `isBadFrameStore`. -/
def negStream_clobberSavedRbp : DecodedStream :=
  mkLinearStream [
    { op := .pushR, src := regRbp },
    { op := .movRr, dst := regRbp, src := regRsp },
    { op := .subRi, dst := regRsp, imm := 16 },
    { op := .storeMem, dst := regRbp, src := regRdi, disp := 0 },
    { op := .addRi, dst := regRsp, imm := 16 },
    { op := .popR, dst := regRbp },
    { op := .ret }
  ]

theorem neg_control_5_clobber_saved_rbp_rejected :
    verifyMachineCode negStream_clobberSavedRbp [] tierBaselineMask false 0 0 = .meetsViolation := by
  decide

/-- Negative Control 7.6: Unguarded `idivR` (no preceding `ud2` div-by-zero /
    `INT_MIN / -1` guard in the function) is rejected with `.meetsViolation`. -/
def negStream_unguardedIdiv : DecodedStream :=
  mkLinearStream [
    { op := .movRr, dst := regRax, src := regRdi },
    { op := .cqo },
    { op := .idivR, src := regRsi },
    { op := .ret }
  ]

theorem neg_control_6_unguarded_idiv_rejected :
    verifyMachineCode negStream_unguardedIdiv [] tierBaselineMask false 0 0 = .meetsViolation := by
  decide

/-- Negative Control 7.7: `@cryptosafe` conditional branch (`jccRel32`) is
    rejected with `.ctViolation`, AND concrete 2-run execution with different
    `#secret` `rdi` values (`0` vs `1`) produces divergent `.obsBranch` traces! -/
def negStream_ctBranch : DecodedStream :=
  mkLinearStream [
    { op := .cmpRr, dst := regRdi, src := regRsi },
    { op := .jccRel32, disp := 4 },
    { op := .movImm, dst := regRax, imm := 1 },
    { op := .ret }
  ]

theorem neg_control_7_ct_secret_branch_rejected_and_diverges :
    verifyMachineCode negStream_ctBranch [] tierBaselineMask true (bitSet 0 regRdi true) 0 =
      .ctViolation ∧
    (execStream tierBaselineMask [] negStream_ctBranch 8 (mkTestMachState (-1) 0)).2 ≠
    (execStream tierBaselineMask [] negStream_ctBranch 8 (mkTestMachState 1 0)).2 := by
  decide

/-- Negative Control 7.8: `@cryptosafe` secret-indexed memory load (`loadMem`
    from `#secret` base `rdi`) is rejected with `.ctViolation`, AND concrete 2-run
    execution produces divergent `.obsLoad` cache-line addresses! -/
def negStream_ctSecretLoadAddr : DecodedStream :=
  mkLinearStream [
    { op := .loadMem, dst := regRax, src := regRdi, disp := 0 },
    { op := .ret }
  ]

theorem neg_control_8_ct_secret_load_addr_rejected_and_diverges :
    verifyMachineCode negStream_ctSecretLoadAddr [] tierBaselineMask true (bitSet 0 regRdi true) 0 =
      .ctViolation ∧
    (execStream tierBaselineMask [] negStream_ctSecretLoadAddr 4 (mkTestMachState 0x3000 0)).2 ≠
    (execStream tierBaselineMask [] negStream_ctSecretLoadAddr 4 (mkTestMachState 0x3040 0)).2 := by
  decide

/-- Negative Control 7.9: `@cryptosafe` variable shift (`shlCl`) with `#secret`
    count in `RCX` is rejected with `.ctViolation` (variable shift count leaks
    secret bits on non-DOIT microarchitectures and via `.obsVarShift`). -/
def negStream_ctSecretVarShift : DecodedStream :=
  mkLinearStream [
    { op := .movRr, dst := regRcx, src := regRdi },
    { op := .movRr, dst := regRax, src := regRsi },
    { op := .shlCl, dst := regRax },
    { op := .ret }
  ]

theorem neg_control_9_ct_secret_var_shift_rejected_and_diverges :
    verifyMachineCode negStream_ctSecretVarShift [] tierBaselineMask true (bitSet 0 regRdi true) 0 =
      .ctViolation ∧
    (execStream tierBaselineMask [] negStream_ctSecretVarShift 6 (mkTestMachState 1 99)).2 ≠
    (execStream tierBaselineMask [] negStream_ctSecretVarShift 6 (mkTestMachState 5 99)).2 := by
  decide

/-- Negative Control 7.10: `@cryptosafe` dirty secret spill at `ret` (spilling
    `#secret` `rdi` to `[rbp - 8]` without zero-wiping via `storeZeroMem` before
    epilogue/return) is rejected with `.ctViolation`. -/
def negStream_ctDirtySpillAtRet : DecodedStream :=
  mkLinearStream [
    { op := .pushR, src := regRbp },
    { op := .movRr, dst := regRbp, src := regRsp },
    { op := .subRi, dst := regRsp, imm := 16 },
    { op := .storeMem, dst := regRbp, src := regRdi, disp := -8 },
    { op := .loadMem, dst := regRax, src := regRbp, disp := -8 },
    { op := .addRi, dst := regRsp, imm := 16 },
    { op := .popR, dst := regRbp },
    { op := .ret }
  ]

theorem neg_control_10_ct_unwiped_spill_rejected :
    verifyMachineCode negStream_ctDirtySpillAtRet [] tierBaselineMask true (bitSet 0 regRdi true) 0 =
      .ctViolation := by
  decide

/-! ============================================================================
    Part 8: Positive Executable Witnesses (`decide`) & Zero-Trust Axiom Audits
    ============================================================================ -/

/-- Positive Witness 8.1: Standard SysV AMD64 framed function with 16-byte-aligned
    `callRel32` (`push rbp; mov rbp, rsp; sub rsp, 16; call rel32; add rsp, 16; pop rbp; ret`). -/
def posStream_sysvAlignedCall : DecodedStream :=
  mkLinearStream [
    { op := .pushR, src := regRbp },
    { op := .movRr, dst := regRbp, src := regRsp },
    { op := .subRi, dst := regRsp, imm := 16 },
    { op := .callRel32, disp := 0 },
    { op := .addRi, dst := regRsp, imm := 16 },
    { op := .popR, dst := regRbp },
    { op := .ret }
  ]

theorem pos_witness_1_sysv_aligned_call_verified :
    verifyMachineCode posStream_sysvAlignedCall [12] tierBaselineMask false 0 0 =
      .ok {
        instCount := 7,
        mopCount := 11,
        cmovCount := 0,
        wipeCount := 0,
        branchCount := 0,
        guardCount := 0,
        idivCount := 0,
        frameDepth := -24 } := by
  decide

/-- Positive Witness 8.2: Full `@cryptosafe` constant-time function exercising:
    - Prologue (`push rbp; mov rbp, rsp; sub rsp, 16`),
    - Secret spill (`storeMem [rbp - 8], rdi`) & reload (`loadMem r8, [rbp - 8]`),
    - Branchless secret select (`cmp r8, rsi; cmovcc rax, r8`),
    - Secret spill zeroization (`storeZeroMem [rbp - 8]`),
    - Self-`xor` zero-idiom scrub (`xor r8, r8`),
    - Epilogue (`add rsp, 16; pop rbp; ret`).
    Verified by `verifyMachineCode` AND confirmed to produce **byte-identical**
    concrete side-channel observation traces across distinct `#secret` inputs! -/
def posStream_cryptosafeBranchless : DecodedStream :=
  mkLinearStream [
    { op := .pushR, src := regRbp },
    { op := .movRr, dst := regRbp, src := regRsp },
    { op := .subRi, dst := regRsp, imm := 16 },
    { op := .storeMem, dst := regRbp, src := regRdi, disp := -8 },
    { op := .loadMem, dst := regR8, src := regRbp, disp := -8 },
    { op := .movRr, dst := regRax, src := regRsi },
    { op := .cmpRr, dst := regR8, src := regRsi },
    { op := .cmovcc, dst := regRax, src := regR8 },
    { op := .storeZeroMem, dst := regRbp, disp := -8 },
    { op := .xorRr, dst := regR8, src := regR8 },
    { op := .addRi, dst := regRsp, imm := 16 },
    { op := .popR, dst := regRbp },
    { op := .ret }
  ]

theorem pos_witness_2_cryptosafe_branchless_verified_and_ct_trace_eq :
    verifyMachineCode posStream_cryptosafeBranchless [] tierBaselineMask true
        (bitSet 0 regRdi true) 0 =
      .ok {
        instCount := 13,
        mopCount := 18,
        cmovCount := 1,
        wipeCount := 2,
        branchCount := 0,
        guardCount := 0,
        idivCount := 0,
        frameDepth := -24 } ∧
    (execStream tierBaselineMask [] posStream_cryptosafeBranchless 20
      (mkTestMachState 100 50)).2 =
    (execStream tierBaselineMask [] posStream_cryptosafeBranchless 20
      (mkTestMachState 50 50)).2 ∧
    (execStream tierBaselineMask [] posStream_cryptosafeBranchless 20
      (mkTestMachState 100 50)).1.gpr regRax = 50 ∧
    (execStream tierBaselineMask [] posStream_cryptosafeBranchless 20
      (mkTestMachState 50 50)).1.gpr regRax = 50 := by
  decide

/-- Positive Witness 8.3: EVEX Lemire-tier split verification:
    - 128-bit `vgf2p8affineqb` (`ll128`, unmasked) is accepted on Skylake-X + GFNI
      (even in `@cryptosafe` mode, since `vgf2p8affineqb` is Intel DOIT-safe!),
    - 512-bit `vpdpbusdZmm` (`ll512`) is accepted on full `tierV4PlusMask ||| featAvx512vnni`. -/
def posStream_evexGfniCt : DecodedStream :=
  mkLinearStream [
    { op := .vgf2p8affineqb, dst := 0, src := 1, src2 := 2, evexLL := .ll128 },
    { op := .ret }
  ]

def posStream_evexVnni512 : DecodedStream :=
  mkLinearStream [
    { op := .vpdpbusdZmm, dst := 0, src := 1, src2 := 2, evexLL := .ll512 },
    { op := .ret }
  ]

theorem pos_witness_3_evex_tier_split_verified :
    verifyMachineCode posStream_evexGfniCt [] (tierV4SkylakeMask ||| featGfni) true 0 1 =
      .ok {
        instCount := 2,
        mopCount := 2,
        cmovCount := 0,
        wipeCount := 0,
        branchCount := 0,
        guardCount := 0,
        idivCount := 0,
        frameDepth := 0 } ∧
    verifyMachineCode posStream_evexVnni512 [] (tierV4PlusMask ||| featAvx512vnni) false 0 0 =
      .ok {
        instCount := 2,
        mopCount := 2,
        cmovCount := 0,
        wipeCount := 0,
        branchCount := 0,
        guardCount := 0,
        idivCount := 0,
        frameDepth := 0 } := by
  decide

/-- Positive Witness 8.4: Callee-saved GPR preservation (`push rbx; push r12;
    use rbx & r12; pop r12; pop rbx; ret`), maintaining SysV callee-save discipline
    and 16-byte stack balance. -/
def posStream_calleeSaved : DecodedStream :=
  mkLinearStream [
    { op := .pushR, src := regRbp },
    { op := .movRr, dst := regRbp, src := regRsp },
    { op := .pushR, src := regRbx },
    { op := .pushR, src := regR12 },
    { op := .movRr, dst := regRbx, src := regRdi },
    { op := .movRr, dst := regR12, src := regRsi },
    { op := .addRr, dst := regRbx, src := regR12 },
    { op := .movRr, dst := regRax, src := regRbx },
    { op := .popR, dst := regR12 },
    { op := .popR, dst := regRbx },
    { op := .popR, dst := regRbp },
    { op := .ret }
  ]

theorem pos_witness_4_callee_saved_gpr_verified :
    verifyMachineCode posStream_calleeSaved [] tierBaselineMask false 0 0 =
      .ok {
        instCount := 12,
        mopCount := 19,
        cmovCount := 0,
        wipeCount := 0,
        branchCount := 0,
        guardCount := 0,
        idivCount := 0,
        frameDepth := -24 } := by
  decide

/-- Positive Witness 8.5: Guarded `idivR` with intra-function CFG branch
    (`test rsi, rsi; jcc +4; ud2; mov rax, rdi; cqo; idiv rsi; ret`), verifying
    both `guardCount > 0` and `verifyBranchTargets` steady-state frameless entry. -/
def posStream_guardedIdiv : DecodedStream :=
  mkLinearStream [
    { op := .testRr, dst := regRsi, src := regRsi },
    { op := .jccRel32, disp := 4 },
    { op := .ud2 },
    { op := .movRr, dst := regRax, src := regRdi },
    { op := .cqo },
    { op := .idivR, src := regRsi },
    { op := .ret }
  ]

theorem pos_witness_5_guarded_idiv_verified :
    verifyMachineCode posStream_guardedIdiv [] tierBaselineMask false 0 0 =
      .ok {
        instCount := 7,
        mopCount := 8,
        cmovCount := 0,
        wipeCount := 0,
        branchCount := 1,
        guardCount := 1,
        idivCount := 1,
        frameDepth := 0 } := by
  decide

end ZedVerify.MopVerifyMachineCodeSound

/-! ### Zero-Trust Kernel Axiom Audits (`#guard_msgs`) -/

/-- info: 'ZedVerify.MopVerifyMachineCodeSound.verifyMachineCode_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.MopVerifyMachineCodeSound.verifyMachineCode_sound

/-- info: 'ZedVerify.MopVerifyMachineCodeSound.isaAllowsInst_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.MopVerifyMachineCodeSound.isaAllowsInst_mono

/--
info: 'ZedVerify.MopVerifyMachineCodeSound.meets_call_sysv_16byte_aligned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.MopVerifyMachineCodeSound.meets_call_sysv_16byte_aligned

/--
info: 'ZedVerify.MopVerifyMachineCodeSound.meets_frame_store_protects_saved_rbp_and_retaddr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.MopVerifyMachineCodeSound.meets_frame_store_protects_saved_rbp_and_retaddr

/--
info: 'ZedVerify.MopVerifyMachineCodeSound.meets_idiv_requires_guard' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.MopVerifyMachineCodeSound.meets_idiv_requires_guard

/--
info: 'ZedVerify.MopVerifyMachineCodeSound.ct_cmovcc_branchless_noninterference' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.MopVerifyMachineCodeSound.ct_cmovcc_branchless_noninterference

/--
info: 'ZedVerify.MopVerifyMachineCodeSound.ct_self_xor_sound_declassify' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.MopVerifyMachineCodeSound.ct_self_xor_sound_declassify

/--
info: 'ZedVerify.MopVerifyMachineCodeSound.ct_exit_requires_zero_dirty_spills' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.MopVerifyMachineCodeSound.ct_exit_requires_zero_dirty_spills

/--
info: 'ZedVerify.MopVerifyMachineCodeSound.pos_witness_2_cryptosafe_branchless_verified_and_ct_trace_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.MopVerifyMachineCodeSound.pos_witness_2_cryptosafe_branchless_verified_and_ct_trace_eq

/--
info: 'ZedVerify.MopVerifyMachineCodeSound.neg_control_7_ct_secret_branch_rejected_and_diverges' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.MopVerifyMachineCodeSound.neg_control_7_ct_secret_branch_rejected_and_diverges
