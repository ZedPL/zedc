/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Early-Exit Shrink-Wrapping, SysV AMD64 Callee-Saved Register Preservation,
  16-Byte Call-Site Stack Alignment, and Red-Zone / Frame Safety
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/ShrinkWrapCalleeSaveFrameSound.lean
  Mirrors:
    - `zed/backend/x64_full/shrink_wrap.zed`
        (`X64EarlyReturnPlan`, `x64_count_block_preds`, `entry_prefix_is_pure`,
         `match_x64_cmp_imm`, `try_base_blk`, `has_self_tail`,
         `x64_detect_early_return_prefix`, `x64_emit_early_return_prefix`)
    - `zed/backend/x64_full/x64_shrink_ifconv_helpers.zed`
        (`CC_SWAP_MAP`, `sw_if_swap_cc`, `sw_match_base_ret_ext`,
         `sw_emit_early_prefix_ext`;
         former helpers sw_classify_i64_ret, emit_word_rr_ret, sw_emit_ret_value were removed/refactored)
    - `zed/backend/x64_full/opt_shrinkwrap_cmov.zed`
        (`X64ShrinkCmovPlan`, `sw_cmov_analyze_impl`, `x64_sw_cmov_emit_early_prefix`,
         `x64_sw_cmov_next_blk`, entry-block exclusivity with `CMOV` and `fused_cmp`)
    - `zed/backend/x64_full/regalloc.zed`, `lower_abi.zed`, `lower_ops.zed`, `lower.zed`
        (`sub_rsp` 16-byte alignment formula, `emit_prologue_lean`, `emit_epilogue_teardown`,
         `frameless` guard `!cplan.early_has && is_frameless_leaf`)

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs covering:

    Part 1 — SysV AMD64 Register Model, ABI Partition, 16-Byte Alignment & Red-Zone Geometry
      - 16-register GPR model `Gpr` & 16-register XMM model `Xmm`
      - Exact SysV AMD64 register classes: callee-saved (`rbx, rbp, r12, r13, r14, r15`),
        argument GPRs (`rdi, rsi, rdx, rcx, r8, r9`), early-return scratch (`rax, rdx, r10`),
        caller-saved GPRs, and stack pointer (`rsp`)
      - Disjointness and ABI partition theorems
      - Exact `FrameLayout` matching `regalloc.zed` (`calleeRegs`, `spillSlots`, `coldSlots`,
        `maxOutStack`, `rawFrameBytes`, `alignedTotalBytes`, `subRspBytes`)
      - 16-byte stack alignment algebra (`CallEntryAligned`, `CallSiteAligned`, `alignUp16`)
      - SysV AMD64 128-byte red-zone geometry (`RED_ZONE_BYTES = 128`, `inRedZone`,
        `inCallerStack`, `inFrameRegion`) and pairwise region disjointness proofs

    Part 2 — Condition-Code Algebra, Machine State & Dynamic Call-Site/Red-Zone Semantics
      - `CondCode`, `evalCond`, `swapCond` (`CC_SWAP_MAP`), `invertCond` (`bitXor cc 1`)
      - Involutive, swap, and inversion laws
      - `MachState`, `CalleeSpec`, `TrapReason`, `ExecOutcome`, `MachInstr`
      - Dynamic enforcement of 16-byte stack alignment at every `callTarget` call site
        (traps with `TrapReason.misalignedCallSite` if `sp % 16 ≠ 0`) and adversarial
        callee clobbering of all caller-saved GPRs, XMMs, and the 128-byte red zone
        `[sp - 128, sp)` while preserving `rsp`, all 6 callee-saved GPRs, and `addr ≥ sp`
      - Inductive `StepRel` / `MultiStep` small-step relations and `execSeq` big-step evaluator
      - LIFO `push_pop_list_roundtrip` and framed `prologue_epilogue_roundtrip`

    Part 3 — Formalization of `shrink_wrap.zed`, `x64_shrink_ifconv_helpers.zed` &
             `opt_shrinkwrap_cmov.zed`
      - `EarlyCmpKind`, `EarlyRetKind`, `EarlyReturnPlan`
      - `emitWordRRRet` parallel 2-word register copy (including `(rdx, rax)` swap via `r10`)
        with full soundness, callee-save preservation, and zero memory/red-zone writes
      - `emitRetValue` covering all 9 `i64`/`f64`/`IR_RET_WORD` return encodings
      - `IrOp`, `IrFunc`, `countBlockPreds`, `entryPrefixIsPure`, `hasSelfTail`,
        `detectEarlyReturnPrefix`, and `ShrinkWrapLegal`
      - `SwCmovPlan` entry-block exclusivity theorem mirroring `opt_shrinkwrap_cmov.zed`

    Part 4 — Frame Invariant Preservation, Progress, Fast/Slow-Path & All-Paths Soundness
      - `FrameInvariant` over slow-path body execution
      - `bodyInstr_preserves_frameInvariant`, `bodySeq_preserves_frameInvariant`
      - `bodyInstr_progress`, `earlyExit_progress`
      - `shrinkWrap_fastPath_sound`: exact return value, all 6 callee-saved GPRs preserved,
        `rsp` restored to `entrySp + 8` (`% 16 = 0`), caller stack & 128-byte red zone untouched
      - `shrinkWrap_slowPath_sound`: delayed prologue establishes 16-byte call-site alignment,
        zero misalignment traps under adversarial callees, epilogue restores all 6 callee-saved
        GPRs and caller stack
      - `shrinkWrap_calleeSave_frame_sound`: universal all-paths soundness & bisimulation
        against standard un-shrink-wrapped framed execution
      - `multiExit_shrinkWrap_frame_sound`: inductive generalization to `n`-exit prefix chains

    Part 5 — Explicit Negative-Control Counterexample Theorems (`¬ ...`)
      - 10 constructive counterexamples proving strict necessity of every guard and side-condition

    Part 6 — Executable Positive Witnesses (`rfl` / `decide`) & Zero-Trust Kernel Audits

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/ShrinkWrapCalleeSaveFrameSound.lean
-/

namespace ZedVerify.ShrinkWrapCalleeSaveFrameSound

/-! ============================================================================
    Part 1: SysV AMD64 Register Model, ABI Partition, 16-Byte Alignment & Red-Zone Geometry
    ============================================================================ -/

/-- General-purpose 64-bit architectural registers of x86-64 (SysV AMD64 ABI). -/
inductive Gpr where
  | rax | rcx | rdx | rbx | rsp | rbp | rsi | rdi
  | r8  | r9  | r10 | r11 | r12 | r13 | r14 | r15
  deriving DecidableEq, Repr

/-- Hardware 4-bit encoding (`0..15`) matching `zed/backend/x64_full/inst.zed`. -/
def Gpr.toNat : Gpr → Nat
  | .rax => 0  | .rcx => 1  | .rdx => 2  | .rbx => 3
  | .rsp => 4  | .rbp => 5  | .rsi => 6  | .rdi => 7
  | .r8  => 8  | .r9  => 9  | .r10 => 10 | .r11 => 11
  | .r12 => 12 | .r13 => 13 | .r14 => 14 | .r15 => 15

/-- Inverse hardware encoding decoder. -/
def Gpr.ofNat? : Nat → Option Gpr
  | 0  => some .rax | 1  => some .rcx | 2  => some .rdx | 3  => some .rbx
  | 4  => some .rsp | 5  => some .rbp | 6  => some .rsi | 7  => some .rdi
  | 8  => some .r8  | 9  => some .r9  | 10 => some .r10 | 11 => some .r11
  | 12 => some .r12 | 13 => some .r13 | 14 => some .r14 | 15 => some .r15
  | _  => none

theorem Gpr.ofNat?_toNat (r : Gpr) : Gpr.ofNat? r.toNat = some r := by
  cases r <;> rfl

theorem Gpr.toNat_injective {r₁ r₂ : Gpr} (h : r₁.toNat = r₂.toNat) : r₁ = r₂ := by
  have h1 := congrArg Gpr.ofNat? h
  rw [Gpr.ofNat?_toNat, Gpr.ofNat?_toNat] at h1
  exact Option.some.inj h1

theorem Gpr.toNat_lt_16 (r : Gpr) : r.toNat < 16 := by
  cases r <;> decide

/-- Architectural XMM vector/scalar floating-point registers (`xmm0..xmm15`). -/
inductive Xmm where
  | xmm0  | xmm1  | xmm2  | xmm3  | xmm4  | xmm5  | xmm6  | xmm7
  | xmm8  | xmm9  | xmm10 | xmm11 | xmm12 | xmm13 | xmm14 | xmm15
  deriving DecidableEq, Repr

/-- Hardware 4-bit encoding for XMM registers (`0..15`). -/
def Xmm.toNat : Xmm → Nat
  | .xmm0  => 0  | .xmm1  => 1  | .xmm2  => 2  | .xmm3  => 3
  | .xmm4  => 4  | .xmm5  => 5  | .xmm6  => 6  | .xmm7  => 7
  | .xmm8  => 8  | .xmm9  => 9  | .xmm10 => 10 | .xmm11 => 11
  | .xmm12 => 12 | .xmm13 => 13 | .xmm14 => 14 | .xmm15 => 15

/-- SysV AMD64 callee-saved GPR predicate (`{rbx, rbp, r12, r13, r14, r15}`). -/
def isCalleeSavedGpr : Gpr → Bool
  | .rbx | .rbp | .r12 | .r13 | .r14 | .r15 => true
  | _ => false

/-- Canonical list of all 6 SysV AMD64 callee-saved GPRs. -/
def allCalleeSavedGprs : List Gpr :=
  [.rbx, .rbp, .r12, .r13, .r14, .r15]

/-- Allocatable callee-saved GPRs pushed after `rbp` (`{rbx, r12, r13, r14, r15}`). -/
def isAllocCalleeSavedGpr : Gpr → Bool
  | .rbx | .r12 | .r13 | .r14 | .r15 => true
  | _ => false

/-- SysV AMD64 integer argument GPRs (`{rdi, rsi, rdx, rcx, r8, r9}`). -/
def isSysVArgGpr : Gpr → Bool
  | .rdi | .rsi | .rdx | .rcx | .r8 | .r9 => true
  | _ => false

/-- SysV AMD64 argument index (`0..5`) to architectural GPR mapping (`ra_sysv_gpr_arg`). -/
def sysVArgGpr : Nat → Option Gpr
  | 0 => some .rdi
  | 1 => some .rsi
  | 2 => some .rdx
  | 3 => some .rcx
  | 4 => some .r8
  | 5 => some .r9
  | _ => none

/-- Exact set of GPRs written by `sw_emit_ret_value` / `emit_word_rr_ret` (`{rax, rdx, r10}`). -/
def isEarlyRetScratchGpr : Gpr → Bool
  | .rax | .rdx | .r10 => true
  | _ => false

/-- SysV AMD64 caller-saved GPRs (`{rax, rcx, rdx, rsi, rdi, r8, r9, r10, r11}`). -/
def isCallerSavedGpr : Gpr → Bool
  | .rax | .rcx | .rdx | .rsi | .rdi | .r8 | .r9 | .r10 | .r11 => true
  | _ => false

/-- SysV AMD64 floating-point argument XMM registers (`xmm0..xmm7`). -/
def isSysVArgXmm : Xmm → Bool
  | .xmm0 | .xmm1 | .xmm2 | .xmm3 | .xmm4 | .xmm5 | .xmm6 | .xmm7 => true
  | _ => false

theorem allCalleeSavedGprs_complete (r : Gpr) :
    r ∈ allCalleeSavedGprs ↔ isCalleeSavedGpr r = true := by
  cases r <;> simp [allCalleeSavedGprs, isCalleeSavedGpr]

theorem sysVArgGpr_is_arg {idx : Nat} {r : Gpr} (h : sysVArgGpr idx = some r) :
    isSysVArgGpr r = true := by
  match idx with
  | 0 => simp [sysVArgGpr] at h; subst h; rfl
  | 1 => simp [sysVArgGpr] at h; subst h; rfl
  | 2 => simp [sysVArgGpr] at h; subst h; rfl
  | 3 => simp [sysVArgGpr] at h; subst h; rfl
  | 4 => simp [sysVArgGpr] at h; subst h; rfl
  | 5 => simp [sysVArgGpr] at h; subst h; rfl
  | n + 6 => simp [sysVArgGpr] at h

theorem sysVArgGpr_not_calleeSaved (r : Gpr) (h : isSysVArgGpr r = true) :
    isCalleeSavedGpr r = false := by
  cases r <;> simp [isSysVArgGpr, isCalleeSavedGpr] at h ⊢

theorem earlyRetScratch_not_calleeSaved (r : Gpr) (h : isEarlyRetScratchGpr r = true) :
    isCalleeSavedGpr r = false := by
  cases r <;> simp [isEarlyRetScratchGpr, isCalleeSavedGpr] at h ⊢

theorem earlyRetScratch_not_rsp (r : Gpr) (h : isEarlyRetScratchGpr r = true) :
    r ≠ .rsp := by
  cases r <;> simp [isEarlyRetScratchGpr] at h ⊢

theorem calleeSaved_not_rsp (r : Gpr) (h : isCalleeSavedGpr r = true) :
    r ≠ .rsp := by
  cases r <;> simp [isCalleeSavedGpr] at h ⊢

theorem callerSaved_not_calleeSaved (r : Gpr) (h : isCallerSavedGpr r = true) :
    isCalleeSavedGpr r = false := by
  cases r <;> simp [isCallerSavedGpr, isCalleeSavedGpr] at h ⊢

theorem callerSaved_not_rsp (r : Gpr) (h : isCallerSavedGpr r = true) :
    r ≠ .rsp := by
  cases r <;> simp [isCallerSavedGpr] at h ⊢

theorem allocCalleeSaved_is_calleeSaved (r : Gpr) (h : isAllocCalleeSavedGpr r = true) :
    isCalleeSavedGpr r = true := by
  cases r <;> simp [isAllocCalleeSavedGpr, isCalleeSavedGpr] at h ⊢

theorem allocCalleeSaved_ne_rbp (r : Gpr) (h : isAllocCalleeSavedGpr r = true) :
    r ≠ .rbp := by
  cases r <;> simp [isAllocCalleeSavedGpr] at h ⊢

/-- Exact 3-way partition of all 16 x86-64 GPRs under the SysV AMD64 ABI. -/
theorem gpr_abi_partition (r : Gpr) :
    (r = .rsp ∧ isCalleeSavedGpr r = false ∧ isCallerSavedGpr r = false) ∨
    (r ≠ .rsp ∧ isCalleeSavedGpr r = true  ∧ isCallerSavedGpr r = false) ∨
    (r ≠ .rsp ∧ isCalleeSavedGpr r = false ∧ isCallerSavedGpr r = true) := by
  cases r <;> simp [isCalleeSavedGpr, isCallerSavedGpr]

/-! ### Stack-Frame & SysV AMD64 Red-Zone Address Geometry -/

/-- Byte-addressed stack/memory address. -/
abbrev Addr := Nat

/-- Architectural 8-byte stack slot size (`ABI[#stack_slot_bytes]`). -/
abbrev SLOT_BYTES : Nat := 8

/-- SysV AMD64 mandatory 16-byte stack alignment (`ABI[#stack_align_bytes]`). -/
abbrev ALIGN_BYTES : Nat := 16

/-- SysV AMD64 red-zone size below `%rsp` (128 bytes). -/
abbrev RED_ZONE_BYTES : Nat := 128

/-- Address `addr` lies in the 128-byte SysV AMD64 red zone `[sp - 128, sp)`. -/
def inRedZone (sp addr : Nat) : Prop :=
  sp - RED_ZONE_BYTES ≤ addr ∧ addr < sp

/-- Decidable check for red-zone membership `[sp - 128, sp)`. -/
def inRedZoneBool (sp addr : Nat) : Bool :=
  decide (sp - RED_ZONE_BYTES ≤ addr) && decide (addr < sp)

theorem inRedZoneBool_eq_true_iff (sp addr : Addr) :
    inRedZoneBool sp addr = true ↔ inRedZone sp addr := by
  simp [inRedZoneBool, inRedZone]

/-- Address `addr` lies in the caller's stack frame `[entrySp, ∞)` (including the return address at `entrySp`). -/
def inCallerStack (entrySp addr : Nat) : Prop :=
  entrySp ≤ addr

/-- Address `addr` lies in the callee's allocated frame `[bodySp, entrySp)`. -/
def inFrameRegion (bodySp entrySp addr : Nat) : Prop :=
  bodySp ≤ addr ∧ addr < entrySp

/-- Function-entry alignment invariant immediately after `call` pushes the 8-byte return address: `rsp ≡ 8 (mod 16)`. -/
def CallEntryAligned (sp : Nat) : Prop :=
  sp % ALIGN_BYTES = 8

/-- Call-site alignment invariant immediately before executing `call`: `rsp ≡ 0 (mod 16)`. -/
def CallSiteAligned (sp : Nat) : Prop :=
  sp % ALIGN_BYTES = 0

/-- Rounds `n` up to the smallest multiple of 16 (`raw_bytes + align_pad(raw_bytes, 16)` in `regalloc.zed`). -/
def alignUp16 (n : Nat) : Nat :=
  let rem := n % 16
  if rem == 0 then n else n + (16 - rem)

theorem alignUp16_mod_zero (n : Nat) : alignUp16 n % 16 = 0 := by
  unfold alignUp16
  dsimp only
  split
  · rename_i h
    exact beq_iff_eq.mp h
  · rename_i h
    have hlt : n % 16 < 16 := Nat.mod_lt n (by decide)
    have hne : n % 16 ≠ 0 := fun heq => h (beq_iff_eq.mpr heq)
    omega

theorem alignUp16_ge (n : Nat) : n ≤ alignUp16 n := by
  unfold alignUp16
  dsimp only
  split <;> omega

theorem alignUp16_eq_self_of_mod_zero {n : Nat} (h : n % 16 = 0) : alignUp16 n = n := by
  unfold alignUp16
  simp [h]

theorem alignUp16_lt_add_16 (n : Nat) : alignUp16 n < n + 16 := by
  unfold alignUp16
  dsimp only
  split
  · omega
  · have hlt : n % 16 < 16 := Nat.mod_lt n (by decide)
    have hne : n % 16 ≠ 0 := by
      rename_i h
      exact fun heq => h (beq_iff_eq.mpr heq)
    omega

/-- Frame layout plan mirroring `RegAllocPlan` in `zed/backend/x64_full/regalloc.zed`. -/
structure FrameLayout where
  calleeRegs  : List Gpr
  spillSlots  : Nat
  coldSlots   : Nat
  maxOutStack : Nat
  deriving DecidableEq, Repr

/-- Well-formedness of a `FrameLayout`: every saved register is an allocatable callee-saved GPR with no duplicates. -/
def FrameLayout.wf (fl : FrameLayout) : Prop :=
  fl.calleeRegs.Nodup ∧ ∀ r ∈ fl.calleeRegs, isAllocCalleeSavedGpr r = true

/-- Raw stack bytes below saved `rbp` (`(callee_count + spills + cold_slots + max_out_stack) * 8`). -/
def FrameLayout.rawFrameBytes (fl : FrameLayout) : Nat :=
  (fl.calleeRegs.length + fl.spillSlots + fl.coldSlots + fl.maxOutStack) * SLOT_BYTES

/-- 16-byte aligned total frame bytes below saved `rbp`. -/
def FrameLayout.alignedTotalBytes (fl : FrameLayout) : Nat :=
  alignUp16 fl.rawFrameBytes

/-- `sub rsp, sub_rsp` immediate computed by `regalloc.zed`: `aligned_total - callee_count * 8`. -/
def FrameLayout.subRspBytes (fl : FrameLayout) : Nat :=
  fl.alignedTotalBytes - fl.calleeRegs.length * SLOT_BYTES

/-- Total bytes subtracted from `entrySp` by framed prologue (`push rbp` + `push calleeRegs` + `sub rsp, subRsp`). -/
def FrameLayout.totalDropBytes (fl : FrameLayout) : Nat :=
  SLOT_BYTES + fl.calleeRegs.length * SLOT_BYTES + fl.subRspBytes

theorem FrameLayout.calleeBytes_le_rawFrameBytes (fl : FrameLayout) :
    fl.calleeRegs.length * SLOT_BYTES ≤ fl.rawFrameBytes := by
  simp only [FrameLayout.rawFrameBytes, SLOT_BYTES]
  omega

theorem FrameLayout.calleeBytes_le_alignedTotal (fl : FrameLayout) :
    fl.calleeRegs.length * SLOT_BYTES ≤ fl.alignedTotalBytes :=
  Nat.le_trans fl.calleeBytes_le_rawFrameBytes (alignUp16_ge fl.rawFrameBytes)

theorem FrameLayout.subRsp_plus_callee_eq_alignedTotal (fl : FrameLayout) :
    fl.calleeRegs.length * SLOT_BYTES + fl.subRspBytes = fl.alignedTotalBytes := by
  unfold FrameLayout.subRspBytes
  have h := fl.calleeBytes_le_alignedTotal
  omega

theorem FrameLayout.totalDropBytes_eq (fl : FrameLayout) :
    fl.totalDropBytes = SLOT_BYTES + fl.alignedTotalBytes := by
  unfold FrameLayout.totalDropBytes
  have h := fl.subRsp_plus_callee_eq_alignedTotal
  omega

theorem FrameLayout.alignedTotalBytes_mod_16 (fl : FrameLayout) :
    fl.alignedTotalBytes % 16 = 0 :=
  alignUp16_mod_zero fl.rawFrameBytes

theorem FrameLayout.subRspBytes_ge_localBytes (fl : FrameLayout) :
    (fl.spillSlots + fl.coldSlots + fl.maxOutStack) * SLOT_BYTES ≤ fl.subRspBytes := by
  have h1 : fl.calleeRegs.length * SLOT_BYTES +
      (fl.spillSlots + fl.coldSlots + fl.maxOutStack) * SLOT_BYTES = fl.rawFrameBytes := by
    simp only [FrameLayout.rawFrameBytes, SLOT_BYTES]
    omega
  have h2 : fl.rawFrameBytes ≤ fl.alignedTotalBytes := alignUp16_ge fl.rawFrameBytes
  have h3 := fl.subRsp_plus_callee_eq_alignedTotal
  omega

/-- Framed prologue transitions `CallEntryAligned entrySp` (`% 16 = 8`) to `CallSiteAligned bodySp` (`% 16 = 0`). -/
theorem prologue_establishes_callSiteAligned
    (fl : FrameLayout) (entrySp : Nat)
    (hEntry : CallEntryAligned entrySp)
    (hDepth : fl.totalDropBytes ≤ entrySp) :
    CallSiteAligned (entrySp - fl.totalDropBytes) := by
  unfold CallSiteAligned ALIGN_BYTES
  unfold CallEntryAligned ALIGN_BYTES at hEntry
  rw [fl.totalDropBytes_eq] at hDepth ⊢
  have hMod := fl.alignedTotalBytes_mod_16
  simp only [SLOT_BYTES] at hDepth ⊢
  omega

/-- Executing `call` from a 16-byte aligned call site (`% 16 = 0`) pushes the 8-byte return address,
    establishing `CallEntryAligned` (`% 16 = 8`) in the callee. -/
theorem call_establishes_callEntryAligned
    (callSiteSp : Nat) (hSite : CallSiteAligned callSiteSp) (hGe : SLOT_BYTES ≤ callSiteSp) :
    CallEntryAligned (callSiteSp - SLOT_BYTES) := by
  simp only [CallEntryAligned, CallSiteAligned, ALIGN_BYTES, SLOT_BYTES] at *
  omega

/-- Executing `ret` from `CallEntryAligned` (`% 16 = 8`) pops the 8-byte return address,
    restoring `CallSiteAligned` (`% 16 = 0`) in the caller. -/
theorem ret_restores_callSiteAligned
    (entrySp : Nat) (hEntry : CallEntryAligned entrySp) :
    CallSiteAligned (entrySp + SLOT_BYTES) := by
  simp only [CallEntryAligned, CallSiteAligned, ALIGN_BYTES, SLOT_BYTES] at *
  omega

/-- Frame region `[bodySp, entrySp)` is strictly disjoint from the caller's stack `[entrySp, ∞)`. -/
theorem frameRegion_disjoint_callerStack (bodySp entrySp addr : Nat) :
    inFrameRegion bodySp entrySp addr → ¬ inCallerStack entrySp addr := by
  intro hFrame hCaller
  simp only [inFrameRegion, inCallerStack] at *
  omega

/-- Callee's own 128-byte red zone `[bodySp - 128, bodySp)` is strictly disjoint from both
    its allocated frame `[bodySp, entrySp)` and the caller's stack `[entrySp, ∞)`. -/
theorem bodyRedZone_disjoint_frameAndCaller
    (bodySp entrySp addr : Nat) (hLe : bodySp ≤ entrySp) :
    inRedZone bodySp addr → ¬ inFrameRegion bodySp entrySp addr ∧ ¬ inCallerStack entrySp addr := by
  intro hRz
  simp only [inRedZone, inFrameRegion, inCallerStack] at *
  constructor <;> omega

/-- Callee-save slot addresses `[rbp - 8*k, rbp)` where `rbp = entrySp - 8` are strictly disjoint
    from both the caller stack `[entrySp, ∞)` and the local-spill/out-arg area `[bodySp, rbp - 8*k)`. -/
theorem calleeSaveSlots_disjoint_localAndCaller
    (fl : FrameLayout) (entrySp addr : Nat)
    (hDepth : fl.totalDropBytes ≤ entrySp) :
    let rbp := entrySp - SLOT_BYTES
    let bodySp := entrySp - fl.totalDropBytes
    let saveLo := rbp - fl.calleeRegs.length * SLOT_BYTES
    (saveLo ≤ addr ∧ addr < rbp) →
      ¬ inCallerStack entrySp addr ∧ ¬ (bodySp ≤ addr ∧ addr < saveLo) := by
  dsimp only
  intro hSave
  have hDrop : fl.totalDropBytes = SLOT_BYTES + fl.calleeRegs.length * SLOT_BYTES + fl.subRspBytes := rfl
  simp only [inCallerStack] at *
  constructor <;> omega

/-- Every legal frame-local offset `off < fl.subRspBytes` addresses inside `[bodySp, saveLo)`,
    strictly disjoint from saved `rbp`, all callee-save slots, the return address, and caller stack. -/
theorem localFrameOffset_disjoint_savedState
    (fl : FrameLayout) (entrySp off : Nat)
    (hDepth : fl.totalDropBytes ≤ entrySp)
    (hOff : off < fl.subRspBytes) :
    let bodySp := entrySp - fl.totalDropBytes
    let rbp := entrySp - SLOT_BYTES
    let saveLo := rbp - fl.calleeRegs.length * SLOT_BYTES
    let addr := bodySp + off
    bodySp ≤ addr ∧ addr < saveLo ∧ addr < rbp ∧ addr < entrySp := by
  dsimp only
  have hDrop : fl.totalDropBytes = SLOT_BYTES + fl.calleeRegs.length * SLOT_BYTES + fl.subRspBytes := rfl
  simp only [SLOT_BYTES] at *
  omega

/-! ============================================================================
    Part 2: Condition-Code Algebra, Machine State & Dynamic Call-Site/Red-Zone Semantics
    ============================================================================ -/

/-- x86-64 condition codes (`inst.CC`) supported by `shrink_wrap.zed` and `CC_SWAP_MAP`. -/
inductive CondCode where
  | b   -- 2:  unsigned below (<)
  | ae  -- 3:  unsigned above-or-equal (>=)
  | e   -- 4:  equal (==)
  | ne  -- 5:  not-equal (!=)
  | be  -- 6:  unsigned below-or-equal (<=)
  | a   -- 7:  unsigned above (>)
  | l   -- 12: signed less (<)
  | ge  -- 13: signed greater-or-equal (>=)
  | le  -- 14: signed less-or-equal (<=)
  | g   -- 15: signed greater (>)
  deriving DecidableEq, Repr

/-- Hardware 4-bit x86-64 condition code encoding. -/
def CondCode.toNat : CondCode → Nat
  | .b  => 2  | .ae => 3  | .e  => 4  | .ne => 5
  | .be => 6  | .a  => 7  | .l  => 12 | .ge => 13
  | .le => 14 | .g  => 15

/-- Bijective involution swapping operands (`C cmp x` ↔ `x swap(cmp) C`), mirroring `CC_SWAP_MAP`. -/
def swapCond : CondCode → CondCode
  | .b  => .a  | .a  => .b
  | .ae => .be | .be => .ae
  | .e  => .e  | .ne => .ne
  | .l  => .g  | .g  => .l
  | .ge => .le | .le => .ge

/-- Condition-code negation (`bitXor cc 1` in `shrink_wrap.zed`). -/
def invertCond : CondCode → CondCode
  | .b  => .ae | .ae => .b
  | .e  => .ne | .ne => .e
  | .be => .a  | .a  => .be
  | .l  => .ge | .ge => .l
  | .le => .g  | .g  => .le

/-- Semantic evaluation of `lhs cc rhs` (signed comparison on `Int`, unsigned via `Int.toNat` on non-negative or `UInt64`-style 64-bit wrap).
    Here we model 64-bit architectural unsigned projection `u64 (x : Int) : Nat := (x % (2^64)).toNat`. -/
def u64Val (x : Int) : Nat :=
  (x.emod (2 ^ 64)).toNat

/-- Semantic evaluation of an x86-64 condition code on two 64-bit register values. -/
def evalCond (cc : CondCode) (lhs rhs : Int) : Bool :=
  match cc with
  | .b  => decide (u64Val lhs <  u64Val rhs)
  | .ae => decide (u64Val lhs ≥  u64Val rhs)
  | .e  => decide (lhs == rhs)
  | .ne => decide (lhs ≠ rhs)
  | .be => decide (u64Val lhs ≤  u64Val rhs)
  | .a  => decide (u64Val lhs >  u64Val rhs)
  | .l  => decide (lhs <  rhs)
  | .ge => decide (lhs ≥  rhs)
  | .le => decide (lhs ≤  rhs)
  | .g  => decide (lhs >  rhs)

theorem swapCond_involutive (cc : CondCode) : swapCond (swapCond cc) = cc := by
  cases cc <;> rfl

theorem invertCond_involutive (cc : CondCode) : invertCond (invertCond cc) = cc := by
  cases cc <;> rfl

theorem evalCond_swap (cc : CondCode) (lhs rhs : Int) :
    evalCond (swapCond cc) rhs lhs = evalCond cc lhs rhs := by
  cases cc <;> simp only [swapCond, evalCond, beq_iff_eq]
  · by_cases h : lhs = rhs <;> simp [h, eq_comm]
  · by_cases h : lhs = rhs <;> simp [h, eq_comm]

theorem evalCond_invert (cc : CondCode) (lhs rhs : Int) :
    evalCond (invertCond cc) lhs rhs = !(evalCond cc lhs rhs) := by
  cases cc <;> simp only [invertCond, evalCond, beq_iff_eq]
  · by_cases h : u64Val lhs < u64Val rhs <;> simp [h] <;> omega
  · by_cases h : u64Val lhs ≥ u64Val rhs <;> simp [h] <;> omega
  · by_cases h : lhs = rhs <;> simp [h]
  · by_cases h : lhs = rhs <;> simp [h]
  · by_cases h : u64Val lhs ≤ u64Val rhs <;> simp [h] <;> omega
  · by_cases h : u64Val lhs > u64Val rhs <;> simp [h] <;> omega
  · by_cases h : lhs < rhs <;> simp [h] <;> omega
  · by_cases h : lhs ≥ rhs <;> simp [h] <;> omega
  · by_cases h : lhs ≤ rhs <;> simp [h] <;> omega
  · by_cases h : lhs > rhs <;> simp [h] <;> omega

theorem evalCond_invert_swap (cc : CondCode) (lhs rhs : Int) :
    evalCond (invertCond (swapCond cc)) rhs lhs = !(evalCond cc lhs rhs) := by
  rw [evalCond_invert, evalCond_swap]

/-! ### x86-64 Machine State, Adversarial SysV Callee Model & Operational Semantics -/

/-- Architectural x86-64 machine state with 16 GPRs, 16 XMMs, explicit `sp`, byte-addressed memory,
    and condition-code flags. -/
structure MachState where
  gprs  : Gpr → Int
  xmms  : Xmm → Int
  sp    : Nat
  mem   : Nat → Int
  flags : CondCode → Bool

/-- Functional register update for GPRs. -/
def MachState.setGpr (st : MachState) (r : Gpr) (v : Int) : MachState :=
  { st with gprs := fun x => if x == r then v else st.gprs x }

/-- Functional register update for XMMs. -/
def MachState.setXmm (st : MachState) (x : Xmm) (v : Int) : MachState :=
  { st with xmms := fun y => if y == x then v else st.xmms y }

/-- Functional memory word update at byte address `addr`. -/
def MachState.writeMem (st : MachState) (addr : Nat) (v : Int) : MachState :=
  { st with mem := fun a => if a == addr then v else st.mem a }

theorem MachState.setGpr_same (st : MachState) (r : Gpr) (v : Int) :
    (st.setGpr r v).gprs r = v := by
  simp [MachState.setGpr]

theorem MachState.setGpr_other (st : MachState) (r r' : Gpr) (v : Int) (h : r' ≠ r) :
    (st.setGpr r v).gprs r' = st.gprs r' := by
  simp [MachState.setGpr, h]

theorem MachState.writeMem_same (st : MachState) (a : Nat) (v : Int) :
    (st.writeMem a v).mem a = v := by
  simp [MachState.writeMem]

theorem MachState.writeMem_other (st : MachState) (a a' : Nat) (v : Int) (h : a' ≠ a) :
    (st.writeMem a v).mem a' = st.mem a' := by
  simp [MachState.writeMem, h]

/-- Abstract specification of an arbitrary SysV AMD64-compliant callee invoked via `call`.
    It may arbitrarily overwrite all caller-saved GPRs, all XMM registers, `RFLAGS`, and every
    memory location strictly below `callSiteSp` (including the caller's entire 128-byte red zone
    `[callSiteSp - 128, callSiteSp)`), while preserving `sp`, all 6 callee-saved GPRs, and
    every memory location at `addr ≥ callSiteSp`. -/
structure CalleeSpec where
  clobberCallerGpr : Gpr → Int → Int
  clobberXmm       : Xmm → Int → Int
  clobberBelowSp   : Nat → Int → Int
  clobberFlags     : CondCode → Bool

/-- Apply a SysV AMD64-compliant callee to a 16-byte aligned call-site state. -/
def applyCallee (spec : CalleeSpec) (st : MachState) : MachState :=
  { gprs  := fun r => if isCallerSavedGpr r then spec.clobberCallerGpr r (st.gprs r) else st.gprs r
    xmms  := fun x => spec.clobberXmm x (st.xmms x)
    sp    := st.sp
    mem   := fun a => if a < st.sp then spec.clobberBelowSp a (st.mem a) else st.mem a
    flags := spec.clobberFlags }

theorem applyCallee_preserves_calleeSaved (spec : CalleeSpec) (st : MachState)
    (r : Gpr) (h : isCalleeSavedGpr r = true) :
    (applyCallee spec st).gprs r = st.gprs r := by
  unfold applyCallee
  have hNotCaller : isCallerSavedGpr r = false := by
    cases r <;> simp [isCalleeSavedGpr, isCallerSavedGpr] at h ⊢
  simp [hNotCaller]

theorem applyCallee_preserves_sp (spec : CalleeSpec) (st : MachState) :
    (applyCallee spec st).sp = st.sp := rfl

theorem applyCallee_preserves_mem_ge_sp (spec : CalleeSpec) (st : MachState)
    (a : Nat) (h : st.sp ≤ a) :
    (applyCallee spec st).mem a = st.mem a := by
  unfold applyCallee
  have hNotLt : ¬ (a < st.sp) := Nat.not_lt.mpr h
  simp [hNotLt]

/-- Dynamic trap reasons enforced by the operational semantics. -/
inductive TrapReason where
  | misalignedCallSite
  | stackUnderflow
  | invalidFrameStore
  deriving DecidableEq, Repr

/-- Outcome of executing an instruction or instruction sequence. -/
inductive ExecOutcome where
  | running  (st : MachState)
  | returned (retAddr : Int) (st : MachState)
  | trapped  (reason : TrapReason)

/-- Core x86-64 machine instructions modeled for shrink-wrapping, prologue/epilogue,
    frame spills, red-zone accesses, and SysV AMD64 calls. -/
inductive MachInstr where
  | cmpImm     (r : Gpr) (imm : Int)
  | cmpReg     (r0 r1 : Gpr)
  | movImm     (dst : Gpr) (imm : Int)
  | xorZero    (dst : Gpr)
  | movReg     (dst src : Gpr)
  | movqXmmGpr (dst : Xmm) (src : Gpr)
  | xorpdZero  (dst : Xmm)
  | movsdReg   (dst src : Xmm)
  | pushReg    (r : Gpr)
  | popReg     (r : Gpr)
  | subRsp     (bytes : Nat)
  | addRsp     (bytes : Nat)
  | storeSp    (off : Nat) (src : Gpr)
  | loadSp     (dst : Gpr) (off : Nat)
  | storeRedZone (negOff : Nat) (src : Gpr)
  | loadRedZone  (dst : Gpr) (negOff : Nat)
  | callTarget (spec : CalleeSpec)
  | retInst

/-- Single-instruction deterministic operational semantics. -/
def stepInstr (ins : MachInstr) (st : MachState) : ExecOutcome :=
  match ins with
  | .cmpImm r imm =>
      .running { st with flags := fun cc => evalCond cc (st.gprs r) imm }
  | .cmpReg r0 r1 =>
      .running { st with flags := fun cc => evalCond cc (st.gprs r0) (st.gprs r1) }
  | .movImm dst imm =>
      .running (st.setGpr dst imm)
  | .xorZero dst =>
      .running (st.setGpr dst 0)
  | .movReg dst src =>
      let v := if src == .rsp then (st.sp : Int) else st.gprs src
      .running (st.setGpr dst v)
  | .movqXmmGpr dst src =>
      .running (st.setXmm dst (st.gprs src))
  | .xorpdZero dst =>
      .running (st.setXmm dst 0)
  | .movsdReg dst src =>
      .running (st.setXmm dst (st.xmms src))
  | .pushReg r =>
      if st.sp < SLOT_BYTES then .trapped .stackUnderflow
      else
        let newSp := st.sp - SLOT_BYTES
        let v := if r == .rsp then (st.sp : Int) else st.gprs r
        .running { (st.writeMem newSp v) with sp := newSp }
  | .popReg r =>
      let v := st.mem st.sp
      let newSp := st.sp + SLOT_BYTES
      .running { (st.setGpr r v) with sp := newSp }
  | .subRsp bytes =>
      if st.sp < bytes then .trapped .stackUnderflow
      else .running { st with sp := st.sp - bytes }
  | .addRsp bytes =>
      .running { st with sp := st.sp + bytes }
  | .storeSp off src =>
      .running (st.writeMem (st.sp + off) (st.gprs src))
  | .loadSp dst off =>
      .running (st.setGpr dst (st.mem (st.sp + off)))
  | .storeRedZone negOff src =>
      if st.sp < negOff then .trapped .stackUnderflow
      else .running (st.writeMem (st.sp - negOff) (st.gprs src))
  | .loadRedZone dst negOff =>
      if st.sp < negOff then .trapped .stackUnderflow
      else .running (st.setGpr dst (st.mem (st.sp - negOff)))
  | .callTarget spec =>
      if st.sp % ALIGN_BYTES ≠ 0 then .trapped .misalignedCallSite
      else if st.sp < RED_ZONE_BYTES then .trapped .stackUnderflow
      else .running (applyCallee spec st)
  | .retInst =>
      .returned (st.mem st.sp) { st with sp := st.sp + SLOT_BYTES }

/-- Sequential big-step execution of a list of machine instructions. -/
def execSeq : List MachInstr → MachState → ExecOutcome
  | [], st => .running st
  | ins :: rest, st =>
      match stepInstr ins st with
      | .running st' => execSeq rest st'
      | .returned ra st' => .returned ra st'
      | .trapped r => .trapped r

theorem execSeq_nil (st : MachState) : execSeq [] st = .running st := rfl

theorem execSeq_cons_running {ins : MachInstr} {rest : List MachInstr} {st st' : MachState}
    (h : stepInstr ins st = .running st') :
    execSeq (ins :: rest) st = execSeq rest st' := by
  simp [execSeq, h]

theorem execSeq_append_running (xs ys : List MachInstr) (st st' : MachState)
    (h : execSeq xs st = .running st') :
    execSeq (xs ++ ys) st = execSeq ys st' := by
  induction xs generalizing st with
  | nil =>
      simp [execSeq] at h
      subst h
      rfl
  | cons ins rest ih =>
      simp only [List.cons_append, execSeq] at h ⊢
      cases hStep : stepInstr ins st with
      | running s1 =>
          rw [hStep] at h
          exact ih s1 h
      | returned ra s1 =>
          rw [hStep] at h
          cases h
      | trapped r =>
          rw [hStep] at h
          cases h

theorem execSeq_append_returned (xs ys : List MachInstr) (st st' : MachState) (ra : Int)
    (h : execSeq xs st = .returned ra st') :
    execSeq (xs ++ ys) st = .returned ra st' := by
  induction xs generalizing st with
  | nil => simp [execSeq] at h
  | cons ins rest ih =>
      simp only [List.cons_append, execSeq] at h ⊢
      cases hStep : stepInstr ins st with
      | running s1 =>
          rw [hStep] at h
          exact ih s1 h
      | returned ra' s1 =>
          rw [hStep] at h
          exact h
      | trapped r =>
          rw [hStep] at h
          cases h

/-- Small-step inductive execution relation for machine instruction streams. -/
inductive StepRel : List MachInstr × MachState → ExecOutcome → Prop where
  | stepRunning {ins : MachInstr} {rest : List MachInstr} {st st' : MachState}
      (h : stepInstr ins st = .running st') :
      StepRel (ins :: rest, st) (.running st')
  | stepReturned {ins : MachInstr} {rest : List MachInstr} {st st' : MachState} {ra : Int}
      (h : stepInstr ins st = .returned ra st') :
      StepRel (ins :: rest, st) (.returned ra st')

/-! ### LIFO Callee-Saved Push / Pop Frame Round-Trip Lemmas -/

/-- Sequence of `push r` instructions for a list of registers. -/
def pushRegsSeq (regs : List Gpr) : List MachInstr :=
  regs.map MachInstr.pushReg

/-- Sequence of `pop r` instructions in LIFO reverse order. -/
def popRegsRevSeq (regs : List Gpr) : List MachInstr :=
  regs.reverse.map MachInstr.popReg

/-- Exact characterization of executing `pushRegsSeq regs`:
    decrements `sp` by `8 * regs.length`, preserves all GPRs and XMMs, preserves all memory
    outside `[sp - 8 * regs.length, sp)`, and stores each `regs[i]` at `sp - 8 * (i + 1)`. -/
theorem execSeq_pushRegsSeq (regs : List Gpr) (st : MachState)
    (hNoRsp : ∀ r ∈ regs, r ≠ .rsp)
    (hDepth : regs.length * SLOT_BYTES ≤ st.sp) :
    ∃ st', execSeq (pushRegsSeq regs) st = .running st' ∧
      st'.sp = st.sp - regs.length * SLOT_BYTES ∧
      st'.gprs = st.gprs ∧
      st'.xmms = st.xmms ∧
      (∀ a, a < st.sp - regs.length * SLOT_BYTES ∨ st.sp ≤ a → st'.mem a = st.mem a) ∧
      (∀ (i : Nat) (hi : i < regs.length),
        st'.mem (st.sp - (i + 1) * SLOT_BYTES) = st.gprs (regs[i]'hi)) := by
  induction regs generalizing st with
  | nil =>
      refine ⟨st, rfl, by simp, rfl, rfl, fun _ _ => rfl, fun i hi => by simp at hi⟩
  | cons r rest ih =>
      have hSlotLe : SLOT_BYTES ≤ st.sp := by
        simp only [List.length_cons, SLOT_BYTES] at hDepth ⊢
        omega
      have hNotLt : ¬ (st.sp < SLOT_BYTES) := Nat.not_lt.mpr hSlotLe
      have hNeRsp : r ≠ .rsp := hNoRsp r (List.mem_cons_self)
      have hBeqFalse : (r == Gpr.rsp) = false := beq_false_of_ne hNeRsp
      have hStep : stepInstr (.pushReg r) st =
          .running { (st.writeMem (st.sp - SLOT_BYTES) (st.gprs r)) with sp := st.sp - SLOT_BYTES } := by
        simp [stepInstr, hNotLt, hBeqFalse]
      let st1 : MachState := { (st.writeMem (st.sp - SLOT_BYTES) (st.gprs r)) with sp := st.sp - SLOT_BYTES }
      have hDepth1 : rest.length * SLOT_BYTES ≤ st1.sp := by
        simp only [st1, List.length_cons, SLOT_BYTES] at hDepth ⊢
        omega
      have hNoRsp1 : ∀ x ∈ rest, x ≠ .rsp := fun x hx => hNoRsp x (List.mem_cons_of_mem r hx)
      obtain ⟨st', hExec, hSp, hGprs, hXmms, hMemOut, hMemSlot⟩ := ih st1 hNoRsp1 hDepth1
      refine ⟨st', ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [pushRegsSeq, List.map_cons]
        rw [execSeq_cons_running hStep]
        exact hExec
      · simp only [st1, List.length_cons, SLOT_BYTES] at hSp hDepth ⊢
        omega
      · exact hGprs
      · exact hXmms
      · intro a ha
        have ha1 : a < st1.sp - rest.length * SLOT_BYTES ∨ st1.sp ≤ a := by
          simp only [st1, List.length_cons, SLOT_BYTES] at ha hDepth ⊢
          omega
        rw [hMemOut a ha1]
        have hNeAddr : a ≠ st.sp - SLOT_BYTES := by
          simp only [List.length_cons, SLOT_BYTES] at ha hDepth ⊢
          omega
        exact MachState.writeMem_other st (st.sp - SLOT_BYTES) a (st.gprs r) hNeAddr
      · intro i hi
        cases i with
        | zero =>
            have ha1 : st1.sp ≤ st.sp - SLOT_BYTES := by
              simp [st1]
            have hEq := hMemOut (st.sp - SLOT_BYTES) (Or.inr ha1)
            simpa [st1, MachState.writeMem_same] using hEq
        | succ j =>
            have hj : j < rest.length := Nat.lt_of_succ_lt_succ hi
            have hAddrEq : st.sp - (j + 1 + 1) * SLOT_BYTES = st1.sp - (j + 1) * SLOT_BYTES := by
              simp only [st1, SLOT_BYTES]
              omega
            rw [hAddrEq]
            exact hMemSlot j hj

/-- Exact LIFO pop theorem: if memory at `[st.sp, st.sp + 8 * regs.length)` holds `saved (regs[i])`
    at `st.sp + (regs.length - 1 - i) * 8`, and `regs` has no duplicates, then `popRegsRevSeq regs`
    restores every register in `regs` to `saved r`, leaves all other GPRs, XMMs, and memory untouched,
    and advances `sp` by `8 * regs.length`. -/
theorem execSeq_popRegsRevSeq (regs : List Gpr) (st : MachState) (saved : Gpr → Int)
    (hNodup : regs.Nodup)
    (hSlots : ∀ (i : Nat) (hi : i < regs.length),
      st.mem (st.sp + (regs.length - 1 - i) * SLOT_BYTES) = saved (regs[i]'hi)) :
    ∃ st', execSeq (popRegsRevSeq regs) st = .running st' ∧
      st'.sp = st.sp + regs.length * SLOT_BYTES ∧
      st'.mem = st.mem ∧
      st'.xmms = st.xmms ∧
      (∀ r ∈ regs, st'.gprs r = saved r) ∧
      (∀ r, r ∉ regs → st'.gprs r = st.gprs r) := by
  induction regs generalizing st with
  | nil =>
      refine ⟨st, rfl, by simp, rfl, rfl, (fun _ h => by cases h), (fun _ _ => rfl)⟩
  | cons r rest ih =>
      have hNodupPair := List.nodup_cons.mp hNodup
      have hNotMem : r ∉ rest := hNodupPair.1
      have hNodupRest : rest.Nodup := hNodupPair.2
      have hSlotsRest : ∀ (j : Nat) (hj : j < rest.length),
          st.mem (st.sp + (rest.length - 1 - j) * SLOT_BYTES) = saved (rest[j]'hj) := by
        intro j hj
        have hj1 : j + 1 < (r :: rest).length := Nat.succ_lt_succ hj
        have hEq := hSlots (j + 1) hj1
        have hIdx : (r :: rest).length - 1 - (j + 1) = rest.length - 1 - j := by
          simp only [List.length_cons]
          omega
        rw [hIdx] at hEq
        exact hEq
      obtain ⟨st1, hExecRest, hSp1, hMem1, hXmms1, hInRest, hOutRest⟩ := ih st hNodupRest hSlotsRest
      have hSlot0 : st1.mem st1.sp = saved r := by
        rw [hMem1, hSp1]
        have h0 := hSlots 0 (Nat.zero_lt_succ rest.length)
        have hIdx0 : (r :: rest).length - 1 - 0 = rest.length := by
          simp only [List.length_cons]
          omega
        rw [hIdx0] at h0
        exact h0
      have hPopR : stepInstr (.popReg r) st1 =
          .running { (st1.setGpr r (saved r)) with sp := st1.sp + SLOT_BYTES } := by
        simp [stepInstr, hSlot0]
      let st' : MachState := { (st1.setGpr r (saved r)) with sp := st1.sp + SLOT_BYTES }
      refine ⟨st', ?_, ?_, ?_, ?_, ?_, ?_⟩
      · have hApp : popRegsRevSeq (r :: rest) = popRegsRevSeq rest ++ [.popReg r] := by
          simp [popRegsRevSeq]
        rw [hApp]
        rw [execSeq_append_running (popRegsRevSeq rest) [.popReg r] st st1 hExecRest]
        rw [execSeq_cons_running hPopR]
        rfl
      · simp only [st', hSp1, List.length_cons, SLOT_BYTES]
        omega
      · exact hMem1
      · exact hXmms1
      · intro x hx
        cases List.mem_cons.mp hx with
        | inl hEq =>
            subst hEq
            simp [st', MachState.setGpr_same]
        | inr hxRest =>
            have hNe : x ≠ r := fun hEq => hNotMem (hEq ▸ hxRest)
            simp only [st', MachState.setGpr_other st1 r x (saved r) hNe]
            exact hInRest x hxRest
      · intro x hx
        have hNe : x ≠ r := fun hEq => hx (hEq ▸ List.mem_cons_self)
        have hNotInRest : x ∉ rest := fun hMem => hx (List.mem_cons_of_mem r hMem)
        simp only [st', MachState.setGpr_other st1 r x (saved r) hNe]
        exact hOutRest x hNotInRest

/-! ============================================================================
    Part 3: Formalization of `shrink_wrap.zed`, `x64_shrink_ifconv_helpers.zed` &
            `opt_shrinkwrap_cmov.zed`
    ============================================================================ -/

/-- Entry-block comparison forms accepted by `match_x64_cmp_imm` in `shrink_wrap.zed`. -/
inductive EarlyCmpKind where
  | cmpArgImm  (arg : Gpr) (imm : Int) (cc : CondCode)
  | cmpImmArg  (imm : Int) (arg : Gpr) (cc : CondCode)
  | cmpArgPair (arg0 arg1 : Gpr) (cc : CondCode)
  deriving DecidableEq, Repr

/-- Semantic guard predicate evaluated in entry block 0 before `br_if`. -/
def evalEarlyCmp (cmp : EarlyCmpKind) (st : MachState) : Bool :=
  match cmp with
  | .cmpArgImm arg imm cc    => evalCond cc (st.gprs arg) imm
  | .cmpImmArg imm arg cc    => evalCond cc imm (st.gprs arg)
  | .cmpArgPair arg0 arg1 cc => evalCond cc (st.gprs arg0) (st.gprs arg1)

/-- Lowers `EarlyCmpKind` to a single x86-64 `cmp` instruction and the effective condition code
    triggering the early-return base block (applying `swapCond` for `C cmp arg`). -/
def emitEarlyCmp (cmp : EarlyCmpKind) : MachInstr × CondCode :=
  match cmp with
  | .cmpArgImm arg imm cc    => (.cmpImm arg imm, cc)
  | .cmpImmArg imm arg cc    => (.cmpImm arg imm, swapCond cc)
  | .cmpArgPair arg0 arg1 cc => (.cmpReg arg0 arg1, cc)

/-- Executing the lowered early-exit `cmp` instruction never traps, preserves every GPR, XMM, `sp`,
    and memory word (including the caller stack and 128-byte red zone), and sets `RFLAGS` to match
    both `evalEarlyCmp` and its negated `j!cc slow` condition. -/
theorem emitEarlyCmp_sound (cmp : EarlyCmpKind) (st : MachState) :
    let (ins, trigCc) := emitEarlyCmp cmp
    ∃ st', stepInstr ins st = .running st' ∧
      st'.gprs = st.gprs ∧
      st'.xmms = st.xmms ∧
      st'.sp = st.sp ∧
      st'.mem = st.mem ∧
      st'.flags trigCc = evalEarlyCmp cmp st ∧
      st'.flags (invertCond trigCc) = !(evalEarlyCmp cmp st) := by
  cases cmp with
  | cmpArgImm arg imm cc =>
      refine ⟨{ st with flags := fun c => evalCond c (st.gprs arg) imm }, rfl, rfl, rfl, rfl, rfl,
        rfl, ?_⟩
      exact evalCond_invert cc (st.gprs arg) imm
  | cmpImmArg imm arg cc =>
      refine ⟨{ st with flags := fun c => evalCond c (st.gprs arg) imm }, rfl, rfl, rfl, rfl, rfl,
        ?_, ?_⟩
      · exact evalCond_swap cc imm (st.gprs arg)
      · exact evalCond_invert_swap cc imm (st.gprs arg)
  | cmpArgPair arg0 arg1 cc =>
      refine ⟨{ st with flags := fun c => evalCond c (st.gprs arg0) (st.gprs arg1) }, rfl, rfl,
        rfl, rfl, rfl, rfl, ?_⟩
      exact evalCond_invert cc (st.gprs arg0) (st.gprs arg1)

/-- All 9 pure base-case return encodings supported by `sw_match_base_ret_ext` & `sw_emit_ret_value`. -/
inductive EarlyRetKind where
  | i64Const      (v : Int)
  | i64Reg        (r : Gpr)
  | f64Const      (bits : Int)
  | f64Reg        (x : Xmm)
  | wordConstZero (lo : Int)
  | wordConstDup  (v : Int)
  | wordRegReg    (rLo rHi : Gpr)
  | wordConstReg  (lo : Int) (rHi : Gpr)
  | wordRegConst  (rLo : Gpr) (hi : Int)
  deriving DecidableEq, Repr

/-- Well-formedness predicate ensuring return-value source registers are never `rsp`. -/
def EarlyRetKind.wf : EarlyRetKind → Prop
  | .i64Reg r           => r ≠ .rsp
  | .wordRegReg rLo rHi => rLo ≠ .rsp ∧ rHi ≠ .rsp
  | .wordConstReg _ rHi => rHi ≠ .rsp
  | .wordRegConst rLo _ => rLo ≠ .rsp
  | _                   => True

/-- Exact semantic return-value specification for `EarlyRetKind` evaluated against entry state `entrySt`. -/
def MatchesRetVal (rk : EarlyRetKind) (entrySt outSt : MachState) : Prop :=
  match rk with
  | .i64Const v         => outSt.gprs .rax = v
  | .i64Reg r           => outSt.gprs .rax = entrySt.gprs r
  | .f64Const bits      => outSt.xmms .xmm0 = bits
  | .f64Reg x           => outSt.xmms .xmm0 = entrySt.xmms x
  | .wordConstZero lo   => outSt.gprs .rax = lo ∧ outSt.gprs .rdx = 0
  | .wordConstDup v     => outSt.gprs .rax = v ∧ outSt.gprs .rdx = v
  | .wordRegReg rLo rHi => outSt.gprs .rax = entrySt.gprs rLo ∧ outSt.gprs .rdx = entrySt.gprs rHi
  | .wordConstReg lo rH => outSt.gprs .rax = lo ∧ outSt.gprs .rdx = entrySt.gprs rH
  | .wordRegConst rL hi => outSt.gprs .rax = entrySt.gprs rL ∧ outSt.gprs .rdx = hi

/-- Canonical shortest constant load (`xor32 rd, rd` for `0`, else `mov rd, imm`), mirroring `emit_const_short`. -/
def emitConstShort (dst : Gpr) (v : Int) : MachInstr :=
  if v == 0 then .xorZero dst else .movImm dst v

theorem stepInstr_emitConstShort (dst : Gpr) (v : Int) (st : MachState) :
    stepInstr (emitConstShort dst v) st = .running (st.setGpr dst v) := by
  unfold emitConstShort
  split
  · rename_i h
    have hv : v = 0 := beq_iff_eq.mp h
    subst hv
    rfl
  · rfl

/-- Parallel 2-word register return `(rax <- rLo, rdx <- rHi)` without clobbering either input or
    any callee-saved register, mirroring `emit_word_rr_ret` in `x64_shrink_ifconv_helpers.zed`. -/
def emitWordRRRet (rLo rHi : Gpr) : List MachInstr :=
  if rLo == .rdx && rHi == .rax then
    [.movReg .r10 .rax, .movReg .rax .rdx, .movReg .rdx .r10]
  else if rHi == .rax then
    if rLo == .rax then [.movReg .rdx .rax]
    else [.movReg .rdx .rax, .movReg .rax rLo]
  else
    let b1 := if rLo == .rax then [] else [.movReg .rax rLo]
    if rHi == .rdx then b1 else b1 ++ [.movReg .rdx rHi]

/-- Exact soundness of `emitWordRRRet` for ALL non-`rsp` register pairs `(rLo, rHi)` (including
    the swap cycle `(.rdx, .rax)`, alias `(.rax, .rax)`, and `(.rdi, .rax)`): sets
    `(rax, rdx) = (rLo, rHi)`, preserves `sp`, `mem`, `xmms`, and all 6 SysV AMD64 callee-saved GPRs. -/
theorem emitWordRRRet_sound (rLo rHi : Gpr) (hLoRsp : rLo ≠ .rsp) (hHiRsp : rHi ≠ .rsp)
    (st : MachState) :
    ∃ st', execSeq (emitWordRRRet rLo rHi) st = .running st' ∧
      st'.gprs .rax = st.gprs rLo ∧
      st'.gprs .rdx = st.gprs rHi ∧
      st'.sp = st.sp ∧
      st'.mem = st.mem ∧
      st'.xmms = st.xmms ∧
      (∀ r, isCalleeSavedGpr r = true → st'.gprs r = st.gprs r) := by
  unfold emitWordRRRet
  have hLoRspF : (rLo == .rsp) = false := beq_false_of_ne hLoRsp
  have hHiRspF : (rHi == .rsp) = false := beq_false_of_ne hHiRsp
  by_cases hSwap : rLo = .rdx ∧ rHi = .rax
  · obtain ⟨hLo, hHi⟩ := hSwap
    subst hLo; subst hHi
    refine ⟨((st.setGpr .r10 (st.gprs .rax)).setGpr .rax (st.gprs .rdx)).setGpr .rdx (st.gprs .rax),
      ?_, ?_, ?_, rfl, rfl, rfl, ?_⟩
    · simp [execSeq, stepInstr, MachState.setGpr]
    · simp [MachState.setGpr]
    · simp [MachState.setGpr]
    · intro r hCs
      have h1 : r ≠ .rdx := fun h => by subst h; cases hCs
      have h2 : r ≠ .rax := fun h => by subst h; cases hCs
      have h3 : r ≠ .r10 := fun h => by subst h; cases hCs
      simp [MachState.setGpr, h1, h2, h3]
  · have hSwapBool : (rLo == .rdx && rHi == .rax) = false := by
      cases h1 : (rLo == .rdx) <;> cases h2 : (rHi == .rax) <;> simp
      exact hSwap ⟨beq_iff_eq.mp h1, beq_iff_eq.mp h2⟩
    simp only [hSwapBool, Bool.false_eq_true, ↓reduceIte]
    by_cases hHiRax : rHi = .rax
    · subst hHiRax
      have hLoNeRdx : rLo ≠ .rdx := fun h => hSwap ⟨h, rfl⟩
      simp only [beq_self_eq_true, ↓reduceIte]
      by_cases hLoRax : rLo = .rax
      · subst hLoRax
        refine ⟨st.setGpr .rdx (st.gprs .rax), by simp [execSeq, stepInstr],
          by simp [MachState.setGpr], by simp [MachState.setGpr], rfl, rfl, rfl, ?_⟩
        intro r hCs
        have hNe : r ≠ .rdx := fun h => by subst h; cases hCs
        simp [MachState.setGpr, hNe]
      · have hLoRaxF : (rLo == .rax) = false := beq_false_of_ne hLoRax
        simp only [hLoRaxF, Bool.false_eq_true, ↓reduceIte]
        refine ⟨(st.setGpr .rdx (st.gprs .rax)).setGpr .rax (st.gprs rLo),
          by simp [execSeq, stepInstr, hLoRspF, MachState.setGpr, hLoNeRdx],
          by simp [MachState.setGpr], by simp [MachState.setGpr], rfl, rfl, rfl, ?_⟩
        intro r hCs
        have h1 : r ≠ .rax := fun h => by subst h; cases hCs
        have h2 : r ≠ .rdx := fun h => by subst h; cases hCs
        simp [MachState.setGpr, h1, h2]
    · have hHiRaxF : (rHi == .rax) = false := beq_false_of_ne hHiRax
      simp only [hHiRaxF, Bool.false_eq_true, ↓reduceIte]
      by_cases hLoRax : rLo = .rax
      · subst hLoRax
        simp only [beq_self_eq_true, ↓reduceIte, List.nil_append]
        by_cases hHiRdx : rHi = .rdx
        · subst hHiRdx
          exact ⟨st, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
        · have hHiRdxF : (rHi == .rdx) = false := beq_false_of_ne hHiRdx
          simp only [hHiRdxF, Bool.false_eq_true, ↓reduceIte]
          refine ⟨st.setGpr .rdx (st.gprs rHi), by simp [execSeq, stepInstr, hHiRspF],
            by simp [MachState.setGpr], by simp [MachState.setGpr], rfl, rfl, rfl, ?_⟩
          intro r hCs
          have hNe : r ≠ .rdx := fun h => by subst h; cases hCs
          simp [MachState.setGpr, hNe]
      · have hLoRaxF : (rLo == .rax) = false := beq_false_of_ne hLoRax
        simp only [hLoRaxF, Bool.false_eq_true, ↓reduceIte]
        by_cases hHiRdx : rHi = .rdx
        · subst hHiRdx
          simp only [beq_self_eq_true, ↓reduceIte]
          refine ⟨st.setGpr .rax (st.gprs rLo), by simp [execSeq, stepInstr, hLoRspF],
            by simp [MachState.setGpr], by simp [MachState.setGpr], rfl, rfl, rfl, ?_⟩
          intro r hCs
          have hNe : r ≠ .rax := fun h => by subst h; cases hCs
          simp [MachState.setGpr, hNe]
        · have hHiRdxF : (rHi == .rdx) = false := beq_false_of_ne hHiRdx
          simp only [hHiRdxF, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append]
          refine ⟨(st.setGpr .rax (st.gprs rLo)).setGpr .rdx (st.gprs rHi),
            by simp [execSeq, stepInstr, hLoRspF, hHiRspF, MachState.setGpr, hHiRax],
            by simp [MachState.setGpr], by simp [MachState.setGpr], rfl, rfl, rfl, ?_⟩
          intro r hCs
          have h1 : r ≠ .rdx := fun h => by subst h; cases hCs
          have h2 : r ≠ .rax := fun h => by subst h; cases hCs
          simp [MachState.setGpr, h1, h2]

/-- Return-value materialization emitter mirroring `sw_emit_ret_value` in `x64_shrink_ifconv_helpers.zed`. -/
def emitRetValue (rk : EarlyRetKind) : List MachInstr :=
  match rk with
  | .i64Const v => [emitConstShort .rax v]
  | .i64Reg r => if r == .rax then [] else [.movReg .rax r]
  | .f64Const bits =>
      if bits == 0 then [.xorpdZero .xmm0]
      else [.movImm .r10 bits, .movqXmmGpr .xmm0 .r10]
  | .f64Reg x => if x == .xmm0 then [] else [.movsdReg .xmm0 x]
  | .wordConstZero lo => [emitConstShort .rax lo, .xorZero .rdx]
  | .wordConstDup v =>
      if v == 0 then [emitConstShort .rax 0, .xorZero .rdx]
      else [emitConstShort .rax v, .movReg .rdx .rax]
  | .wordRegReg rLo rHi => emitWordRRRet rLo rHi
  | .wordConstReg lo rHi =>
      let b1 := if rHi == .rdx then [] else [.movReg .rdx rHi]
      b1 ++ [emitConstShort .rax lo]
  | .wordRegConst rLo hi =>
      let b1 := if rLo == .rax then [] else [.movReg .rax rLo]
      b1 ++ [emitConstShort .rdx hi]

/-- Master return-value materialization soundness theorem across all 9 `EarlyRetKind` encodings:
    never traps, establishes `MatchesRetVal rk st st'`, preserves `sp`, preserves ALL memory
    (zero writes to caller stack or 128-byte red zone), and preserves all 6 SysV AMD64
    callee-saved GPRs (`rbx, rbp, r12, r13, r14, r15`). -/
theorem emitRetValue_sound (rk : EarlyRetKind) (hWf : rk.wf) (st : MachState) :
    ∃ st', execSeq (emitRetValue rk) st = .running st' ∧
      MatchesRetVal rk st st' ∧
      st'.sp = st.sp ∧
      st'.mem = st.mem ∧
      (∀ r, isCalleeSavedGpr r = true → st'.gprs r = st.gprs r) := by
  cases rk with
  | i64Const v =>
      refine ⟨st.setGpr .rax v, ?_, by simp [MatchesRetVal, MachState.setGpr], rfl, rfl, ?_⟩
      · simp [emitRetValue, execSeq, stepInstr_emitConstShort]
      · intro r hCs
        have hNe : r ≠ .rax := fun h => by subst h; cases hCs
        simp [MachState.setGpr, hNe]
  | i64Reg r =>
      unfold emitRetValue
      have hRspF : (r == .rsp) = false := beq_false_of_ne hWf
      by_cases hEq : r = .rax
      · subst hEq
        exact ⟨st, by simp [execSeq], rfl, rfl, rfl, fun _ _ => rfl⟩
      · have hF : (r == .rax) = false := beq_false_of_ne hEq
        simp only [hF, Bool.false_eq_true, ↓reduceIte]
        refine ⟨st.setGpr .rax (st.gprs r), by simp [execSeq, stepInstr, hRspF],
          by simp [MatchesRetVal, MachState.setGpr], rfl, rfl, ?_⟩
        intro x hCs
        have hNe : x ≠ .rax := fun h => by subst h; cases hCs
        simp [MachState.setGpr, hNe]
  | f64Const bits =>
      unfold emitRetValue
      by_cases hZero : bits = 0
      · subst hZero
        exact ⟨st.setXmm .xmm0 0, by simp [execSeq, stepInstr],
          by simp [MatchesRetVal, MachState.setXmm], rfl, rfl, fun _ _ => rfl⟩
      · have hF : (bits == 0) = false := beq_false_of_ne hZero
        simp only [hF, Bool.false_eq_true, ↓reduceIte]
        refine ⟨(st.setGpr .r10 bits).setXmm .xmm0 bits,
          by simp [execSeq, stepInstr, MachState.setGpr],
          by simp [MatchesRetVal, MachState.setXmm], rfl, rfl, ?_⟩
        intro r hCs
        have hNe : r ≠ .r10 := fun h => by subst h; cases hCs
        simp [MachState.setXmm, MachState.setGpr, hNe]
  | f64Reg x =>
      unfold emitRetValue
      by_cases hEq : x = .xmm0
      · subst hEq
        exact ⟨st, by simp [execSeq], rfl, rfl, rfl, fun _ _ => rfl⟩
      · have hF : (x == .xmm0) = false := beq_false_of_ne hEq
        simp only [hF, Bool.false_eq_true, ↓reduceIte]
        exact ⟨st.setXmm .xmm0 (st.xmms x), by simp [execSeq, stepInstr],
          by simp [MatchesRetVal, MachState.setXmm], rfl, rfl, fun _ _ => rfl⟩
  | wordConstZero lo =>
      refine ⟨(st.setGpr .rax lo).setGpr .rdx 0,
        by simp only [emitRetValue, execSeq, stepInstr_emitConstShort]; simp [stepInstr],
        by simp [MatchesRetVal, MachState.setGpr], rfl, rfl, ?_⟩
      intro r hCs
      have h1 : r ≠ .rdx := fun h => by subst h; cases hCs
      have h2 : r ≠ .rax := fun h => by subst h; cases hCs
      simp [MachState.setGpr, h1, h2]
  | wordConstDup v =>
      unfold emitRetValue
      by_cases hZero : v = 0
      · subst hZero
        refine ⟨(st.setGpr .rax 0).setGpr .rdx 0,
          by simp [execSeq, emitConstShort, stepInstr],
          by simp [MatchesRetVal, MachState.setGpr], rfl, rfl, ?_⟩
        intro r hCs
        have h1 : r ≠ .rdx := fun h => by subst h; cases hCs
        have h2 : r ≠ .rax := fun h => by subst h; cases hCs
        simp [MachState.setGpr, h1, h2]
      · have hF : (v == 0) = false := beq_false_of_ne hZero
        simp only [hF, Bool.false_eq_true, ↓reduceIte]
        refine ⟨(st.setGpr .rax v).setGpr .rdx v,
          by simp only [execSeq, stepInstr_emitConstShort]; simp [stepInstr, MachState.setGpr],
          by simp [MatchesRetVal, MachState.setGpr], rfl, rfl, ?_⟩
        intro r hCs
        have h1 : r ≠ .rdx := fun h => by subst h; cases hCs
        have h2 : r ≠ .rax := fun h => by subst h; cases hCs
        simp [MachState.setGpr, h1, h2]
  | wordRegReg rLo rHi =>
      obtain ⟨st', hExec, hRax, hRdx, hSp, hMem, _, hCs⟩ := emitWordRRRet_sound rLo rHi hWf.1 hWf.2 st
      exact ⟨st', hExec, ⟨hRax, hRdx⟩, hSp, hMem, hCs⟩
  | wordConstReg lo rHi =>
      unfold emitRetValue
      have hRspF : (rHi == .rsp) = false := beq_false_of_ne hWf
      by_cases hEq : rHi = .rdx
      · subst hEq
        simp only [beq_self_eq_true, ↓reduceIte, List.nil_append]
        refine ⟨st.setGpr .rax lo, by simp [execSeq, stepInstr_emitConstShort],
          by simp [MatchesRetVal, MachState.setGpr], rfl, rfl, ?_⟩
        intro r hCs
        have hNe : r ≠ .rax := fun h => by subst h; cases hCs
        simp [MachState.setGpr, hNe]
      · have hF : (rHi == .rdx) = false := beq_false_of_ne hEq
        simp only [hF, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append]
        refine ⟨(st.setGpr .rdx (st.gprs rHi)).setGpr .rax lo,
          by
            have h1 : stepInstr (.movReg .rdx rHi) st = .running (st.setGpr .rdx (st.gprs rHi)) := by
              simp [stepInstr, hRspF]
            rw [execSeq_cons_running h1]
            simp only [execSeq, stepInstr_emitConstShort],
          by simp [MatchesRetVal, MachState.setGpr], rfl, rfl, ?_⟩
        intro r hCs
        have h1 : r ≠ .rax := fun h => by subst h; cases hCs
        have h2 : r ≠ .rdx := fun h => by subst h; cases hCs
        simp [MachState.setGpr, h1, h2]
  | wordRegConst rLo hi =>
      unfold emitRetValue
      have hRspF : (rLo == .rsp) = false := beq_false_of_ne hWf
      by_cases hEq : rLo = .rax
      · subst hEq
        simp only [beq_self_eq_true, ↓reduceIte, List.nil_append]
        refine ⟨st.setGpr .rdx hi, by simp [execSeq, stepInstr_emitConstShort],
          by simp [MatchesRetVal, MachState.setGpr], rfl, rfl, ?_⟩
        intro r hCs
        have hNe : r ≠ .rdx := fun h => by subst h; cases hCs
        simp [MachState.setGpr, hNe]
      · have hF : (rLo == .rax) = false := beq_false_of_ne hEq
        simp only [hF, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append]
        refine ⟨(st.setGpr .rax (st.gprs rLo)).setGpr .rdx hi,
          by
            have h1 : stepInstr (.movReg .rax rLo) st = .running (st.setGpr .rax (st.gprs rLo)) := by
              simp [stepInstr, hRspF]
            rw [execSeq_cons_running h1]
            simp only [execSeq, stepInstr_emitConstShort],
          by simp [MatchesRetVal, MachState.setGpr], rfl, rfl, ?_⟩
        intro r hCs
        have h1 : r ≠ .rdx := fun h => by subst h; cases hCs
        have h2 : r ≠ .rax := fun h => by subst h; cases hCs
        simp [MachState.setGpr, h1, h2]

/-! ### Static CFG Detection Gate (`shrink_wrap.zed`) & `opt_shrinkwrap_cmov.zed` Coordination -/

/-- Signed 32-bit immediate range check (`fits_i32` in `bytes_util.zed`). -/
def fitsI32 (v : Int) : Bool :=
  decide (-2147483648 ≤ v) && decide (v ≤ 2147483647)

/-- Low-ZIR opcode subset modeled for `shrink_wrap.zed` CFG analysis. -/
inductive IrOp where
  | param     (idx : Nat) (isF64 : Bool)
  | constI64  (v : Int)
  | constF64  (bits : Int)
  | cmp       (lhs rhs : Nat) (cc : CondCode) (checked : Bool)
  | brIf      (cmpIdx tb fb : Nat)
  | jmp       (target : Nat)
  | ret       (v : Nat)
  | retWord   (v0 v1 : Nat)
  | tailSelf
  | sideEffect
  deriving DecidableEq, Repr

/-- Basic block in a Low-ZIR function. -/
structure IrBlock where
  insts : List IrOp
  deriving DecidableEq, Repr

/-- Low-ZIR function model for `x64_detect_early_return_prefix`. -/
structure IrFunc where
  cryptosafe : Bool
  blocks     : List IrBlock
  deriving DecidableEq, Repr

/-- Counts incoming CFG edges targeting block `target` across all blocks (`x64_count_block_preds`). -/
def countBlockPreds (fn : IrFunc) (target : Nat) : Nat :=
  fn.blocks.foldl (fun acc blk =>
    match blk.insts.getLast? with
    | some (.jmp t0) => if t0 == target then acc + 1 else acc
    | some (.brIf _ t1 t2) =>
        let a1 := if t1 == target then acc + 1 else acc
        if t2 == target then a1 + 1 else a1
    | _ => acc) 0

/-- Returns `true` iff any instruction in `fn` is `IR_TAIL_SELF` (`has_self_tail`). -/
def hasSelfTail (fn : IrFunc) : Bool :=
  fn.blocks.any (fun blk => blk.insts.any (fun op => op == .tailSelf))

/-- Pure entry-block prefix check (`entry_prefix_is_pure` in `shrink_wrap.zed`). -/
def opIsPureEntryPrefix (op : IrOp) (isCmpSlot : Bool) : Bool :=
  match op with
  | .param _ _ | .constI64 _ | .constF64 _ => true
  | .cmp _ _ _ _ => isCmpSlot
  | _ => false

/-- Checks that all instructions strictly before the terminator in block 0 are pure prefix ops. -/
def entryPrefixIsPure (insts : List IrOp) (cmpIdx : Nat) : Bool :=
  let rec go (idx : Nat) : List IrOp → Bool
    | [] => true
    | [_] => true
    | op :: rest => opIsPureEntryPrefix op (idx == cmpIdx) && go (idx + 1) rest
  go 0 insts

/-- Verified pre-prologue early-return plan mirroring `X64EarlyReturnPlan`. -/
structure EarlyReturnPlan where
  cmp     : EarlyCmpKind
  retKind : EarlyRetKind
  baseBlk : Nat
  slowBlk : Nat
  cmpVreg : Nat
  deriving DecidableEq, Repr

/-- Static legality gate bundling all guards enforced by `x64_detect_early_return_prefix`. -/
def ShrinkWrapGate (fn : IrFunc) (plan : EarlyReturnPlan) : Bool :=
  (!fn.cryptosafe) &&
  decide (3 ≤ fn.blocks.length) &&
  (!hasSelfTail fn) &&
  (countBlockPreds fn 0 == 0) &&
  (countBlockPreds fn plan.baseBlk == 1) &&
  decide (0 < plan.baseBlk) &&
  decide (0 < plan.slowBlk) &&
  decide (plan.baseBlk ≠ plan.slowBlk) &&
  match fn.blocks[0]? with
  | none => false
  | some b0 =>
      decide (2 ≤ b0.insts.length) &&
      entryPrefixIsPure b0.insts plan.cmpVreg &&
      match plan.cmp with
      | .cmpArgImm arg imm _ => isSysVArgGpr arg && fitsI32 imm
      | .cmpImmArg imm arg _ => isSysVArgGpr arg && fitsI32 imm
      | .cmpArgPair a0 a1 _  => isSysVArgGpr a0 && isSysVArgGpr a1

/-- `x64_detect_early_return_prefix` gate wrapper returning `some plan` iff all guards pass. -/
def validateEarlyReturnPlan (fn : IrFunc) (cand : EarlyReturnPlan) : Option EarlyReturnPlan :=
  if ShrinkWrapGate fn cand then some cand else none

theorem validateEarlyReturnPlan_rejects_cryptosafe (fn : IrFunc) (cand : EarlyReturnPlan)
    (h : fn.cryptosafe = true) :
    validateEarlyReturnPlan fn cand = none := by
  simp [validateEarlyReturnPlan, ShrinkWrapGate, h]

theorem validateEarlyReturnPlan_rejects_selfTail (fn : IrFunc) (cand : EarlyReturnPlan)
    (h : hasSelfTail fn = true) :
    validateEarlyReturnPlan fn cand = none := by
  simp [validateEarlyReturnPlan, ShrinkWrapGate, h]

theorem validateEarlyReturnPlan_rejects_few_blocks (fn : IrFunc) (cand : EarlyReturnPlan)
    (h : fn.blocks.length < 3) :
    validateEarlyReturnPlan fn cand = none := by
  have hFalse : decide (3 ≤ fn.blocks.length) = false := decide_eq_false (Nat.not_le.mpr h)
  simp [validateEarlyReturnPlan, ShrinkWrapGate, hFalse]

theorem validateEarlyReturnPlan_rejects_entry_pred (fn : IrFunc) (cand : EarlyReturnPlan)
    (h : countBlockPreds fn 0 ≠ 0) :
    validateEarlyReturnPlan fn cand = none := by
  have hF : (countBlockPreds fn 0 == 0) = false := beq_false_of_ne h
  simp [validateEarlyReturnPlan, ShrinkWrapGate, hF]

theorem validateEarlyReturnPlan_rejects_multi_base_pred (fn : IrFunc) (cand : EarlyReturnPlan)
    (h : countBlockPreds fn cand.baseBlk ≠ 1) :
    validateEarlyReturnPlan fn cand = none := by
  have hF : (countBlockPreds fn cand.baseBlk == 1) = false := beq_false_of_ne h
  simp [validateEarlyReturnPlan, ShrinkWrapGate, hF]

/-- Unified §10.5 shrink-wrap / `CMOV` / `fused_cmp` coordination plan (`X64ShrinkCmovPlan`). -/
structure SwCmovPlan where
  enableOpt : Bool
  earlyHas  : Bool
  earlyPlan : Option EarlyReturnPlan
  skipBlk   : Nat → Bool
  skipInst  : Nat → Bool
  ifConvBlk : Nat → Bool
  fusedCmp  : Nat → Bool

/-- Mirrors `sw_cmov_analyze_impl` in `opt_shrinkwrap_cmov.zed`: when `earlyHas = true`, block 0 is
    strictly excluded from `ifConvBlk` and `fusedCmp`, `baseBlk` is marked skipped, and `cmpVreg`
    is marked skipped. -/
def buildSwCmovPlan
    (enableOpt : Bool)
    (earlyOpt : Option EarlyReturnPlan)
    (rawIfConv : Nat → Bool)
    (rawFusedCmp : Nat → Bool) : SwCmovPlan :=
  if !enableOpt then
    { enableOpt := false, earlyHas := false, earlyPlan := none,
      skipBlk := fun _ => false, skipInst := fun _ => false,
      ifConvBlk := fun _ => false, fusedCmp := fun _ => false }
  else
    match earlyOpt with
    | none =>
        { enableOpt := true, earlyHas := false, earlyPlan := none,
          skipBlk := fun _ => false, skipInst := fun _ => false,
          ifConvBlk := rawIfConv,
          fusedCmp := fun b => (!rawIfConv b) && rawFusedCmp b }
    | some p =>
        { enableOpt := true, earlyHas := true, earlyPlan := some p,
          skipBlk := fun b => b == p.baseBlk,
          skipInst := fun i => i == p.cmpVreg,
          ifConvBlk := fun b => if b == 0 then false else rawIfConv b,
          fusedCmp := fun b => if b == 0 then false else (!rawIfConv b) && rawFusedCmp b }

/-- Entry-block exclusivity theorem mirroring `if !(b == 0 && eh)` in `opt_shrinkwrap_cmov.zed`. -/
theorem swCmov_entry_block_exclusivity
    (p : EarlyReturnPlan) (rawIfConv rawFusedCmp : Nat → Bool) :
    let plan := buildSwCmovPlan true (some p) rawIfConv rawFusedCmp
    plan.earlyHas = true ∧
    plan.ifConvBlk 0 = false ∧
    plan.fusedCmp 0 = false ∧
    plan.skipBlk p.baseBlk = true ∧
    plan.skipInst p.cmpVreg = true := by
  simp [buildSwCmovPlan]

/-- Frameless leaf guard mirroring `frameless = !cplan.early_has && is_frameless_leaf(...)` in `lower.zed`. -/
def isFramelessLowering (earlyHas isLeaf : Bool) : Bool :=
  (!earlyHas) && isLeaf

theorem earlyHas_disables_frameless (isLeaf : Bool) :
    isFramelessLowering true isLeaf = false := rfl

/-! ============================================================================
    Part 4: Frame Invariant Preservation, Progress, Fast/Slow-Path & All-Paths Soundness
    ============================================================================ -/

/-- Standard SysV AMD64 framed prologue matching `emit_prologue_lean` (`frameless = false`):
    `push rbp; mov rbp, rsp; push calleeRegs[0..k-1]; sub rsp, subRspBytes`. -/
def buildPrologue (fl : FrameLayout) : List MachInstr :=
  [.pushReg .rbp, .movReg .rbp .rsp] ++ pushRegsSeq fl.calleeRegs ++ [.subRsp fl.subRspBytes]

/-- Standard SysV AMD64 framed epilogue matching `emit_epilogue_teardown`:
    `add rsp, subRspBytes; pop calleeRegs[k-1..0]; pop rbp; ret`. -/
def buildEpilogue (fl : FrameLayout) : List MachInstr :=
  [.addRsp fl.subRspBytes] ++ popRegsRevSeq fl.calleeRegs ++ [.popReg .rbp, .retInst]

/-- Static legality predicate for a slow-path body instruction under `FrameLayout`:
    - Any GPR write targets a caller-saved GPR or a register saved in `fl.calleeRegs` (never `rsp`,
      never `rbp`, never an unsaved callee-saved GPR).
    - Any stack store `storeSp off src` stays strictly within `[bodySp, bodySp + fl.subRspBytes)`,
      disjoint from saved `rbp`, callee-save slots, return address, and caller stack.
    - No direct red-zone stores or unbalanced `sp` mutations.
    - Any `callTarget spec` (with arbitrary SysV-compliant `CalleeSpec`) is permitted! -/
def BodyInstrSafe (fl : FrameLayout) : MachInstr → Prop
  | .cmpImm _ _      => True
  | .cmpReg _ _      => True
  | .movImm dst _    => dst ≠ .rsp ∧ dst ≠ .rbp ∧ (isCalleeSavedGpr dst = true → dst ∈ fl.calleeRegs)
  | .xorZero dst     => dst ≠ .rsp ∧ dst ≠ .rbp ∧ (isCalleeSavedGpr dst = true → dst ∈ fl.calleeRegs)
  | .movReg dst _    => dst ≠ .rsp ∧ dst ≠ .rbp ∧ (isCalleeSavedGpr dst = true → dst ∈ fl.calleeRegs)
  | .movqXmmGpr _ _  => True
  | .xorpdZero _     => True
  | .movsdReg _ _    => True
  | .storeSp off _   => off < fl.subRspBytes
  | .loadSp dst _    => dst ≠ .rsp ∧ dst ≠ .rbp ∧ (isCalleeSavedGpr dst = true → dst ∈ fl.calleeRegs)
  | .callTarget _    => True
  | _                => False

/-- Inductive lifting of `BodyInstrSafe` to an entire slow-path body sequence. -/
def BodySeqSafe (fl : FrameLayout) (body : List MachInstr) : Prop :=
  ∀ ins ∈ body, BodyInstrSafe fl ins

/-- Core slow-path frame invariant maintained from the end of `buildPrologue` through every body
    instruction (including arbitrary `callTarget` calls) up to `buildEpilogue`. -/
structure FrameInvariant
    (entrySp : Nat) (fl : FrameLayout) (entryGprs : Gpr → Int) (entryMem : Nat → Int)
    (st : MachState) : Prop where
  spEq          : st.sp = entrySp - fl.totalDropBytes
  aligned       : CallSiteAligned st.sp
  redZoneRoom   : RED_ZONE_BYTES ≤ st.sp
  rbpEq         : st.gprs .rbp = (entrySp - SLOT_BYTES : Int)
  savedRbpIntact : st.mem (entrySp - SLOT_BYTES) = entryGprs .rbp
  savedCalleeSlots :
    ∀ (i : Nat) (hi : i < fl.calleeRegs.length),
      st.mem (entrySp - SLOT_BYTES - (i + 1) * SLOT_BYTES) = entryGprs (fl.calleeRegs[i]'hi)
  unsavedCalleeIntact :
    ∀ r, isCalleeSavedGpr r = true → r ≠ .rbp → r ∉ fl.calleeRegs → st.gprs r = entryGprs r
  callerStackIntact :
    ∀ a, entrySp ≤ a → st.mem a = entryMem a

/-- Executing `buildPrologue fl` from a `CallEntryAligned` state with sufficient stack headroom
    establishes `FrameInvariant` (including 16-byte `CallSiteAligned` stack alignment!). -/
theorem execSeq_buildPrologue_establishes_frameInvariant
    (fl : FrameLayout) (st : MachState)
    (hWf : fl.wf)
    (hEntry : CallEntryAligned st.sp)
    (hDepth : fl.totalDropBytes + RED_ZONE_BYTES ≤ st.sp) :
    ∃ stBody, execSeq (buildPrologue fl) st = .running stBody ∧
      FrameInvariant st.sp fl st.gprs st.mem stBody ∧
      (∀ r, r ≠ .rbp → stBody.gprs r = st.gprs r) ∧
      stBody.xmms = st.xmms := by
  have hDropDef : fl.totalDropBytes = SLOT_BYTES + fl.calleeRegs.length * SLOT_BYTES + fl.subRspBytes := rfl
  have hDropLe : fl.totalDropBytes ≤ st.sp := by omega
  have hSlotLe : SLOT_BYTES ≤ st.sp := by
    simp only [SLOT_BYTES] at hDropDef hDropLe ⊢
    omega
  have hNotLtSlot : ¬ (st.sp < SLOT_BYTES) := Nat.not_lt.mpr hSlotLe
  let st1 : MachState := { (st.writeMem (st.sp - SLOT_BYTES) (st.gprs .rbp)) with sp := st.sp - SLOT_BYTES }
  have hStep1 : stepInstr (.pushReg .rbp) st = .running st1 := by
    simp [stepInstr, hNotLtSlot, st1]
  let st2 : MachState := st1.setGpr .rbp (st1.sp : Int)
  have hStep2 : stepInstr (.movReg .rbp .rsp) st1 = .running st2 := by
    simp [stepInstr, st2]
  have hNoRsp : ∀ r ∈ fl.calleeRegs, r ≠ .rsp := fun r hr =>
    calleeSaved_not_rsp r (allocCalleeSaved_is_calleeSaved r (hWf.2 r hr))
  have hDepth2 : fl.calleeRegs.length * SLOT_BYTES ≤ st2.sp := by
    simp only [st2, st1, MachState.setGpr, SLOT_BYTES] at hDropDef hDropLe ⊢
    omega
  obtain ⟨st3, hPushSeq, hSp3, hGprs3, hXmms3, hMemOut3, hMemSlot3⟩ :=
    execSeq_pushRegsSeq fl.calleeRegs st2 hNoRsp hDepth2
  have hSubLe : fl.subRspBytes ≤ st3.sp := by
    rw [hSp3]
    simp only [st2, st1, MachState.setGpr, SLOT_BYTES] at hDropDef hDropLe ⊢
    omega
  have hNotLtSub : ¬ (st3.sp < fl.subRspBytes) := Nat.not_lt.mpr hSubLe
  let stBody : MachState := { st3 with sp := st3.sp - fl.subRspBytes }
  have hStepSub : stepInstr (.subRsp fl.subRspBytes) st3 = .running stBody := by
    simp [stepInstr, hNotLtSub, stBody]
  have hExecPro : execSeq (buildPrologue fl) st = .running stBody := by
    unfold buildPrologue
    rw [List.append_assoc]
    have hPre : execSeq [.pushReg .rbp, .movReg .rbp .rsp] st = .running st2 := by
      rw [execSeq_cons_running hStep1, execSeq_cons_running hStep2]
      rfl
    rw [execSeq_append_running _ _ _ _ hPre]
    rw [execSeq_append_running _ _ _ _ hPushSeq]
    rw [execSeq_cons_running hStepSub]
    rfl
  have hBodySp : stBody.sp = st.sp - fl.totalDropBytes := by
    simp only [stBody, hSp3, st2, st1, MachState.setGpr, hDropDef, SLOT_BYTES]
    omega
  refine ⟨stBody, hExecPro, ?_, ?_, ?_⟩
  · refine {
      spEq := hBodySp
      aligned := by
        rw [hBodySp]
        exact prologue_establishes_callSiteAligned fl st.sp hEntry hDropLe
      redZoneRoom := by
        rw [hBodySp]
        simp only [RED_ZONE_BYTES] at hDepth ⊢
        omega
      rbpEq := by
        simp only [stBody, hGprs3, st2, MachState.setGpr_same, st1, SLOT_BYTES] at hSlotLe ⊢
        omega
      savedRbpIntact := by
        simp only [stBody]
        have hGe : st2.sp ≤ st.sp - SLOT_BYTES := by
          simp [st2, st1, MachState.setGpr]
        rw [hMemOut3 (st.sp - SLOT_BYTES) (Or.inr hGe)]
        simp [st2, st1, MachState.setGpr, MachState.writeMem_same]
      savedCalleeSlots := by
        intro i hi
        simp only [stBody]
        have hAddr : st.sp - SLOT_BYTES - (i + 1) * SLOT_BYTES = st2.sp - (i + 1) * SLOT_BYTES := by
          simp [st2, st1, MachState.setGpr]
        rw [hAddr, hMemSlot3 i hi]
        have hRegMem : fl.calleeRegs[i]'hi ∈ fl.calleeRegs := List.getElem_mem hi
        have hNeRbp : fl.calleeRegs[i]'hi ≠ .rbp :=
          allocCalleeSaved_ne_rbp _ (hWf.2 _ hRegMem)
        simp [st2, st1, MachState.setGpr_other _ .rbp _ _ hNeRbp, MachState.writeMem]
      unsavedCalleeIntact := by
        intro r _ hNeRbp _
        simp [stBody, hGprs3, st2, st1, MachState.setGpr_other _ .rbp _ _ hNeRbp, MachState.writeMem]
      callerStackIntact := by
        intro a ha
        simp only [stBody]
        have hGe2 : st2.sp ≤ a := by
          simp only [st2, st1, MachState.setGpr, SLOT_BYTES]
          omega
        rw [hMemOut3 a (Or.inr hGe2)]
        have hNeRbpAddr : a ≠ st.sp - SLOT_BYTES := by
          simp only [SLOT_BYTES] at hSlotLe ⊢
          omega
        exact MachState.writeMem_other st (st.sp - SLOT_BYTES) a (st.gprs .rbp) hNeRbpAddr
    }
  · intro r hNeRbp
    simp [stBody, hGprs3, st2, st1, MachState.setGpr_other _ .rbp _ _ hNeRbp, MachState.writeMem]
  · exact hXmms3

/-- Helper: updating a single safe GPR preserves `FrameInvariant`. -/
theorem frameInvariant_setGpr
    {entrySp : Nat} {fl : FrameLayout} {entryGprs : Gpr → Int} {entryMem : Nat → Int}
    {st : MachState} (hInv : FrameInvariant entrySp fl entryGprs entryMem st)
    (dst : Gpr) (v : Int)
    (hNeRbp : dst ≠ .rbp)
    (hCallee : isCalleeSavedGpr dst = true → dst ∈ fl.calleeRegs) :
    FrameInvariant entrySp fl entryGprs entryMem (st.setGpr dst v) := by
  refine {
    spEq := hInv.spEq
    aligned := hInv.aligned
    redZoneRoom := hInv.redZoneRoom
    rbpEq := by
      rw [MachState.setGpr_other st dst .rbp v hNeRbp.symm]
      exact hInv.rbpEq
    savedRbpIntact := hInv.savedRbpIntact
    savedCalleeSlots := hInv.savedCalleeSlots
    unsavedCalleeIntact := by
      intro r hCs hRNeRbp hNotIn
      have hNeDst : r ≠ dst := fun hEq => hNotIn (hEq ▸ hCallee (hEq ▸ hCs))
      rw [MachState.setGpr_other st dst r v hNeDst]
      exact hInv.unsavedCalleeIntact r hCs hRNeRbp hNotIn
    callerStackIntact := hInv.callerStackIntact
  }

/-- Preservation + Progress for a single safe body instruction (including arbitrary `callTarget`!):
    never traps (zero misaligned call-site traps!), and preserves `FrameInvariant`. -/
theorem bodyInstrSafe_preserves_frameInvariant
    {entrySp : Nat} {fl : FrameLayout} {entryGprs : Gpr → Int} {entryMem : Nat → Int}
    {st : MachState} {ins : MachInstr}
    (hDepth : fl.totalDropBytes ≤ entrySp)
    (hInv : FrameInvariant entrySp fl entryGprs entryMem st)
    (hSafe : BodyInstrSafe fl ins) :
    ∃ st', stepInstr ins st = .running st' ∧
      FrameInvariant entrySp fl entryGprs entryMem st' := by
  cases ins with
  | cmpImm r imm =>
      exact ⟨{ st with flags := fun cc => evalCond cc (st.gprs r) imm }, rfl,
        { spEq := hInv.spEq, aligned := hInv.aligned, redZoneRoom := hInv.redZoneRoom,
          rbpEq := hInv.rbpEq, savedRbpIntact := hInv.savedRbpIntact,
          savedCalleeSlots := hInv.savedCalleeSlots,
          unsavedCalleeIntact := hInv.unsavedCalleeIntact,
          callerStackIntact := hInv.callerStackIntact }⟩
  | cmpReg r0 r1 =>
      exact ⟨{ st with flags := fun cc => evalCond cc (st.gprs r0) (st.gprs r1) }, rfl,
        { spEq := hInv.spEq, aligned := hInv.aligned, redZoneRoom := hInv.redZoneRoom,
          rbpEq := hInv.rbpEq, savedRbpIntact := hInv.savedRbpIntact,
          savedCalleeSlots := hInv.savedCalleeSlots,
          unsavedCalleeIntact := hInv.unsavedCalleeIntact,
          callerStackIntact := hInv.callerStackIntact }⟩
  | movImm dst imm =>
      exact ⟨st.setGpr dst imm, rfl, frameInvariant_setGpr hInv dst imm hSafe.2.1 hSafe.2.2⟩
  | xorZero dst =>
      exact ⟨st.setGpr dst 0, rfl, frameInvariant_setGpr hInv dst 0 hSafe.2.1 hSafe.2.2⟩
  | movReg dst src =>
      let v := if src == .rsp then (st.sp : Int) else st.gprs src
      exact ⟨st.setGpr dst v, rfl, frameInvariant_setGpr hInv dst v hSafe.2.1 hSafe.2.2⟩
  | movqXmmGpr dst src =>
      exact ⟨st.setXmm dst (st.gprs src), rfl,
        { spEq := hInv.spEq, aligned := hInv.aligned, redZoneRoom := hInv.redZoneRoom,
          rbpEq := hInv.rbpEq, savedRbpIntact := hInv.savedRbpIntact,
          savedCalleeSlots := hInv.savedCalleeSlots,
          unsavedCalleeIntact := hInv.unsavedCalleeIntact,
          callerStackIntact := hInv.callerStackIntact }⟩
  | xorpdZero dst =>
      exact ⟨st.setXmm dst 0, rfl,
        { spEq := hInv.spEq, aligned := hInv.aligned, redZoneRoom := hInv.redZoneRoom,
          rbpEq := hInv.rbpEq, savedRbpIntact := hInv.savedRbpIntact,
          savedCalleeSlots := hInv.savedCalleeSlots,
          unsavedCalleeIntact := hInv.unsavedCalleeIntact,
          callerStackIntact := hInv.callerStackIntact }⟩
  | movsdReg dst src =>
      exact ⟨st.setXmm dst (st.xmms src), rfl,
        { spEq := hInv.spEq, aligned := hInv.aligned, redZoneRoom := hInv.redZoneRoom,
          rbpEq := hInv.rbpEq, savedRbpIntact := hInv.savedRbpIntact,
          savedCalleeSlots := hInv.savedCalleeSlots,
          unsavedCalleeIntact := hInv.unsavedCalleeIntact,
          callerStackIntact := hInv.callerStackIntact }⟩
  | storeSp off src =>
      have hOff : off < fl.subRspBytes := hSafe
      have hBounds := localFrameOffset_disjoint_savedState fl entrySp off hDepth hOff
      have hAddrEq : st.sp + off = entrySp - fl.totalDropBytes + off := by rw [hInv.spEq]
      refine ⟨st.writeMem (st.sp + off) (st.gprs src), rfl, ?_⟩
      refine {
        spEq := hInv.spEq
        aligned := hInv.aligned
        redZoneRoom := hInv.redZoneRoom
        rbpEq := hInv.rbpEq
        savedRbpIntact := by
          have hNe : entrySp - SLOT_BYTES ≠ st.sp + off := by
            rw [hAddrEq]; dsimp only at hBounds; omega
          rw [MachState.writeMem_other st _ _ _ hNe]
          exact hInv.savedRbpIntact
        savedCalleeSlots := by
          intro i hi
          have hNe : entrySp - SLOT_BYTES - (i + 1) * SLOT_BYTES ≠ st.sp + off := by
            rw [hAddrEq]; dsimp only at hBounds
            have hLe : (i + 1) * SLOT_BYTES ≤ fl.calleeRegs.length * SLOT_BYTES := by
              simp only [SLOT_BYTES]; omega
            omega
          rw [MachState.writeMem_other st _ _ _ hNe]
          exact hInv.savedCalleeSlots i hi
        unsavedCalleeIntact := hInv.unsavedCalleeIntact
        callerStackIntact := by
          intro a ha
          have hNe : a ≠ st.sp + off := by
            rw [hAddrEq]; dsimp only at hBounds; omega
          rw [MachState.writeMem_other st _ _ _ hNe]
          exact hInv.callerStackIntact a ha
      }
  | loadSp dst off =>
      exact ⟨st.setGpr dst (st.mem (st.sp + off)), rfl,
        frameInvariant_setGpr hInv dst (st.mem (st.sp + off)) hSafe.2.1 hSafe.2.2⟩
  | callTarget spec =>
      have hMod0 : st.sp % ALIGN_BYTES = 0 := hInv.aligned
      have hNotLtRz : ¬ (st.sp < RED_ZONE_BYTES) := Nat.not_lt.mpr hInv.redZoneRoom
      have hStepCall : stepInstr (.callTarget spec) st = .running (applyCallee spec st) := by
        simp [stepInstr, hMod0, hNotLtRz]
      have hDropDef : fl.totalDropBytes = SLOT_BYTES + fl.calleeRegs.length * SLOT_BYTES + fl.subRspBytes := rfl
      refine ⟨applyCallee spec st, hStepCall, ?_⟩
      refine {
        spEq := hInv.spEq
        aligned := hInv.aligned
        redZoneRoom := hInv.redZoneRoom
        rbpEq := by
          rw [applyCallee_preserves_calleeSaved spec st .rbp rfl]
          exact hInv.rbpEq
        savedRbpIntact := by
          have hGe : st.sp ≤ entrySp - SLOT_BYTES := by
            rw [hInv.spEq]; simp only [SLOT_BYTES] at hDropDef hDepth ⊢; omega
          rw [applyCallee_preserves_mem_ge_sp spec st _ hGe]
          exact hInv.savedRbpIntact
        savedCalleeSlots := by
          intro i hi
          have hGe : st.sp ≤ entrySp - SLOT_BYTES - (i + 1) * SLOT_BYTES := by
            rw [hInv.spEq]; simp only [SLOT_BYTES] at hDropDef hDepth ⊢; omega
          rw [applyCallee_preserves_mem_ge_sp spec st _ hGe]
          exact hInv.savedCalleeSlots i hi
        unsavedCalleeIntact := by
          intro r hCs hNeRbp hNotIn
          rw [applyCallee_preserves_calleeSaved spec st r hCs]
          exact hInv.unsavedCalleeIntact r hCs hNeRbp hNotIn
        callerStackIntact := by
          intro a ha
          have hGe : st.sp ≤ a := by rw [hInv.spEq]; omega
          rw [applyCallee_preserves_mem_ge_sp spec st a hGe]
          exact hInv.callerStackIntact a ha
      }
  | pushReg _ | popReg _ | subRsp _ | addRsp _ | storeRedZone _ _ | loadRedZone _ _ | retInst =>
      exact False.elim hSafe

/-- Inductive preservation & progress over an arbitrary safe slow-path body sequence. -/
theorem bodySeqSafe_preserves_frameInvariant
    {entrySp : Nat} {fl : FrameLayout} {entryGprs : Gpr → Int} {entryMem : Nat → Int}
    (body : List MachInstr) {st : MachState}
    (hDepth : fl.totalDropBytes ≤ entrySp)
    (hInv : FrameInvariant entrySp fl entryGprs entryMem st)
    (hSafe : BodySeqSafe fl body) :
    ∃ st', execSeq body st = .running st' ∧
      FrameInvariant entrySp fl entryGprs entryMem st' := by
  induction body generalizing st with
  | nil => exact ⟨st, rfl, hInv⟩
  | cons ins rest ih =>
      have hSafeIns : BodyInstrSafe fl ins := hSafe ins List.mem_cons_self
      have hSafeRest : BodySeqSafe fl rest := fun x hx => hSafe x (List.mem_cons_of_mem ins hx)
      obtain ⟨st1, hStep, hInv1⟩ := bodyInstrSafe_preserves_frameInvariant hDepth hInv hSafeIns
      obtain ⟨st', hRest, hInv'⟩ := ih hInv1 hSafeRest
      rw [execSeq_cons_running hStep]
      exact ⟨st', hRest, hInv'⟩

/-- Executing `buildEpilogue fl` from any state satisfying `FrameInvariant` terminates cleanly
    with `.returned (entryMem entrySp) outSt`, restoring ALL 6 SysV AMD64 callee-saved GPRs
    (`rbx, rbp, r12, r13, r14, r15`), `rsp = entrySp + 8` (`CallSiteAligned`), and the entire
    caller stack `[entrySp, ∞)`. -/
theorem execSeq_buildEpilogue_from_frameInvariant
    {entrySp : Nat} {fl : FrameLayout} {entryGprs : Gpr → Int} {entryMem : Nat → Int}
    {st : MachState}
    (hWf : fl.wf)
    (hEntry : CallEntryAligned entrySp)
    (hDepth : fl.totalDropBytes ≤ entrySp)
    (hInv : FrameInvariant entrySp fl entryGprs entryMem st) :
    ∃ outSt, execSeq (buildEpilogue fl) st = .returned (entryMem entrySp) outSt ∧
      outSt.sp = entrySp + SLOT_BYTES ∧
      CallSiteAligned outSt.sp ∧
      (∀ r, isCalleeSavedGpr r = true → outSt.gprs r = entryGprs r) ∧
      (∀ a, entrySp ≤ a → outSt.mem a = entryMem a) ∧
      outSt.gprs .rax = st.gprs .rax ∧
      outSt.gprs .rdx = st.gprs .rdx ∧
      outSt.xmms = st.xmms := by
  have hDropDef : fl.totalDropBytes = SLOT_BYTES + fl.calleeRegs.length * SLOT_BYTES + fl.subRspBytes := rfl
  let st1 : MachState := { st with sp := st.sp + fl.subRspBytes }
  have hStepAdd : stepInstr (.addRsp fl.subRspBytes) st = .running st1 := rfl
  have hSp1 : st1.sp = entrySp - SLOT_BYTES - fl.calleeRegs.length * SLOT_BYTES := by
    simp only [st1, hInv.spEq, hDropDef, SLOT_BYTES] at hDepth ⊢
    omega
  have hSlots : ∀ (i : Nat) (hi : i < fl.calleeRegs.length),
      st1.mem (st1.sp + (fl.calleeRegs.length - 1 - i) * SLOT_BYTES) = entryGprs (fl.calleeRegs[i]'hi) := by
    intro i hi
    have hAddr : st1.sp + (fl.calleeRegs.length - 1 - i) * SLOT_BYTES =
        entrySp - SLOT_BYTES - (i + 1) * SLOT_BYTES := by
      rw [hSp1]
      simp only [SLOT_BYTES] at hDropDef hDepth ⊢
      omega
    rw [hAddr]
    exact hInv.savedCalleeSlots i hi
  obtain ⟨st2, hPopSeq, hSp2, hMem2, hXmms2, hInPop, hOutPop⟩ :=
    execSeq_popRegsRevSeq fl.calleeRegs st1 entryGprs hWf.1 hSlots
  have hSp2Eq : st2.sp = entrySp - SLOT_BYTES := by
    rw [hSp2, hSp1]
    simp only [SLOT_BYTES] at hDropDef hDepth ⊢
    omega
  have hMemRbp : st2.mem st2.sp = entryGprs .rbp := by
    rw [hMem2, hSp2Eq]
    exact hInv.savedRbpIntact
  let st3 : MachState := { (st2.setGpr .rbp (entryGprs .rbp)) with sp := st2.sp + SLOT_BYTES }
  have hStepPopRbp : stepInstr (.popReg .rbp) st2 = .running st3 := by
    simp [stepInstr, hMemRbp, st3]
  have hSp3Eq : st3.sp = entrySp := by
    simp only [st3, hSp2Eq, SLOT_BYTES] at hDropDef hDepth ⊢
    omega
  have hRetAddr : st3.mem st3.sp = entryMem entrySp := by
    rw [hSp3Eq]
    simp only [st3, MachState.setGpr, hMem2]
    exact hInv.callerStackIntact entrySp (Nat.le_refl entrySp)
  let outSt : MachState := { st3 with sp := st3.sp + SLOT_BYTES }
  have hStepRet : stepInstr .retInst st3 = .returned (entryMem entrySp) outSt := by
    simp [stepInstr, hRetAddr, outSt]
  have hExecEpi : execSeq (buildEpilogue fl) st = .returned (entryMem entrySp) outSt := by
    unfold buildEpilogue
    rw [List.append_assoc]
    have hAddSeq : execSeq [.addRsp fl.subRspBytes] st = .running st1 := by
      simp [execSeq, hStepAdd]
    rw [execSeq_append_running _ _ _ _ hAddSeq]
    rw [execSeq_append_running _ _ _ _ hPopSeq]
    rw [execSeq_cons_running hStepPopRbp]
    simp [execSeq, hStepRet]
  have hRaxNotIn : Gpr.rax ∉ fl.calleeRegs := fun hMem => by
    have h := hWf.2 .rax hMem; cases h
  have hRdxNotIn : Gpr.rdx ∉ fl.calleeRegs := fun hMem => by
    have h := hWf.2 .rdx hMem; cases h
  refine ⟨outSt, hExecEpi, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [outSt, hSp3Eq]
  · simp only [outSt, hSp3Eq]
    exact ret_restores_callSiteAligned entrySp hEntry
  · intro r hCs
    by_cases hRbp : r = .rbp
    · subst hRbp
      simp [outSt, st3, MachState.setGpr_same]
    · simp only [outSt, st3, MachState.setGpr_other st2 .rbp r (entryGprs .rbp) hRbp]
      by_cases hIn : r ∈ fl.calleeRegs
      · exact hInPop r hIn
      · rw [hOutPop r hIn]
        exact hInv.unsavedCalleeIntact r hCs hRbp hIn
  · intro a ha
    simp only [outSt, st3, MachState.setGpr, hMem2]
    exact hInv.callerStackIntact a ha
  · have hNe : Gpr.rax ≠ .rbp := by decide
    simp only [outSt, st3, MachState.setGpr_other st2 .rbp .rax _ hNe]
    exact hOutPop .rax hRaxNotIn
  · have hNe : Gpr.rdx ≠ .rbp := by decide
    simp only [outSt, st3, MachState.setGpr_other st2 .rbp .rdx _ hNe]
    exact hOutPop .rdx hRdxNotIn
  · exact hXmms2

/-! ### Shrink-Wrapped vs. Standard Function Operational Semantics & Master Soundness -/

/-- Complete function model combining a verified `EarlyReturnPlan`, framed slow-path `FrameLayout`,
    and slow-path body instruction stream. -/
structure ShrinkWrapFunc where
  plan     : EarlyReturnPlan
  fl       : FrameLayout
  slowBody : List MachInstr

/-- Pre-prologue shrink-wrapped execution (`x64_emit_early_return_prefix ++ prologue ++ slowBody ++ epilogue`):
    1. Evaluates `cmp` + `j!cc slow` before any prologue instruction.
    2. If the early-exit guard holds (`flags trigCc = true`), emits `emitRetValue` + `ret` directly
       with ZERO stack pushes, ZERO `rsp` decrements, and ZERO red-zone writes.
    3. Otherwise (`flags (invertCond trigCc) = true`), jumps to `slow:` and executes the delayed
       framed prologue, `slowBody`, and epilogue. -/
def evalShrinkWrapped (f : ShrinkWrapFunc) (st : MachState) : ExecOutcome :=
  let (cmpIns, trigCc) := emitEarlyCmp f.plan.cmp
  match stepInstr cmpIns st with
  | .running stCmp =>
      if stCmp.flags trigCc then
        execSeq (emitRetValue f.plan.retKind ++ [.retInst]) stCmp
      else
        execSeq (buildPrologue f.fl ++ f.slowBody ++ buildEpilogue f.fl) stCmp
  | other => other

/-- Un-shrink-wrapped standard framed execution (`prologue ++ cmp ++ branch(earlyRet | slowBody) ++ epilogue`):
    always executes the full prologue and epilogue even on the early-exit path. -/
def evalStandard (f : ShrinkWrapFunc) (st : MachState) : ExecOutcome :=
  match execSeq (buildPrologue f.fl) st with
  | .running stPro =>
      let (cmpIns, trigCc) := emitEarlyCmp f.plan.cmp
      match stepInstr cmpIns stPro with
      | .running stCmp =>
          if stCmp.flags trigCc then
            execSeq (emitRetValue f.plan.retKind ++ buildEpilogue f.fl) stCmp
          else
            execSeq (f.slowBody ++ buildEpilogue f.fl) stCmp
      | other => other
  | other => other

/-- Helper: `EarlyCmpKind` only reads non-`rbp` argument GPRs when well-formed. -/
def EarlyCmpKind.wf : EarlyCmpKind → Prop
  | .cmpArgImm arg _ _   => isSysVArgGpr arg = true
  | .cmpImmArg _ arg _   => isSysVArgGpr arg = true
  | .cmpArgPair a0 a1 _  => isSysVArgGpr a0 = true ∧ isSysVArgGpr a1 = true

/-- Helper: `EarlyRetKind` reads only SysV argument GPRs / XMMs (never `rbp` or `rsp`) when ABI-clean. -/
def EarlyRetKind.abiClean : EarlyRetKind → Prop
  | .i64Reg r           => isSysVArgGpr r = true
  | .wordRegReg rLo rHi => isSysVArgGpr rLo = true ∧ isSysVArgGpr rHi = true
  | .wordConstReg _ rHi => isSysVArgGpr rHi = true
  | .wordRegConst rLo _ => isSysVArgGpr rLo = true
  | _                   => True

theorem EarlyRetKind.abiClean_implies_wf {rk : EarlyRetKind} (h : rk.abiClean) : rk.wf := by
  cases rk with
  | i64Reg r =>
      exact callerSaved_not_rsp r (by cases r <;> simp [EarlyRetKind.abiClean, isSysVArgGpr, isCallerSavedGpr] at h ⊢)
  | wordRegReg rLo rHi =>
      constructor
      · exact callerSaved_not_rsp rLo (by cases rLo <;> simp [EarlyRetKind.abiClean, isSysVArgGpr, isCallerSavedGpr] at h ⊢)
      · exact callerSaved_not_rsp rHi (by cases rHi <;> simp [EarlyRetKind.abiClean, isSysVArgGpr, isCallerSavedGpr] at h ⊢)
  | wordConstReg _ rHi =>
      exact callerSaved_not_rsp rHi (by cases rHi <;> simp [EarlyRetKind.abiClean, isSysVArgGpr, isCallerSavedGpr] at h ⊢)
  | wordRegConst rLo _ =>
      exact callerSaved_not_rsp rLo (by cases rLo <;> simp [EarlyRetKind.abiClean, isSysVArgGpr, isCallerSavedGpr] at h ⊢)
  | _ => trivial

/-- **Theorem (Early-Exit Fast-Path Soundness)**:
    When `evalEarlyCmp f.plan.cmp st = true`, `evalShrinkWrapped f st` returns cleanly with:
    1. Exact return address `st.mem st.sp`
    2. Exact return value (`MatchesRetVal f.plan.retKind st outSt`)
    3. `outSt.sp = st.sp + 8` (`CallSiteAligned outSt.sp`)
    4. ALL 6 SysV AMD64 callee-saved GPRs (`rbx, rbp, r12, r13, r14, r15`) bit-for-bit preserved
    5. Caller stack `[st.sp, ∞)` completely untouched
    6. Entire 128-byte SysV AMD64 red zone `[st.sp - 128, st.sp)` completely untouched
    7. In fact, ZERO memory writes anywhere (`outSt.mem = st.mem`)! -/
theorem shrinkWrap_fastPath_sound
    (f : ShrinkWrapFunc) (st : MachState)
    (hRetWf : f.plan.retKind.wf)
    (hEntry : CallEntryAligned st.sp)
    (hGuard : evalEarlyCmp f.plan.cmp st = true) :
    ∃ outSt, evalShrinkWrapped f st = .returned (st.mem st.sp) outSt ∧
      MatchesRetVal f.plan.retKind st outSt ∧
      outSt.sp = st.sp + SLOT_BYTES ∧
      CallSiteAligned outSt.sp ∧
      (∀ r, isCalleeSavedGpr r = true → outSt.gprs r = st.gprs r) ∧
      (∀ a, inCallerStack st.sp a → outSt.mem a = st.mem a) ∧
      (∀ a, inRedZone st.sp a → outSt.mem a = st.mem a) ∧
      outSt.mem = st.mem := by
  unfold evalShrinkWrapped
  have hCmp := emitEarlyCmp_sound f.plan.cmp st
  dsimp only at hCmp ⊢
  obtain ⟨stCmp, hStepCmp, hGprsCmp, hXmmsCmp, hSpCmp, hMemCmp, hFlagT, _⟩ := hCmp
  rw [hStepCmp]
  dsimp only
  rw [hFlagT, hGuard]
  simp only [↓reduceIte]
  obtain ⟨stRet, hExecRet, hMatch, hSpRet, hMemRet, hCsRet⟩ :=
    emitRetValue_sound f.plan.retKind hRetWf stCmp
  let outSt : MachState := { stRet with sp := stRet.sp + SLOT_BYTES }
  have hRetAddr : stRet.mem stRet.sp = st.mem st.sp := by
    rw [hMemRet, hSpRet, hMemCmp, hSpCmp]
  have hStepRet : stepInstr .retInst stRet = .returned (st.mem st.sp) outSt := by
    simp [stepInstr, hRetAddr, outSt]
  have hExecAll : execSeq (emitRetValue f.plan.retKind ++ [.retInst]) stCmp =
      .returned (st.mem st.sp) outSt := by
    rw [execSeq_append_running (emitRetValue f.plan.retKind) [.retInst] stCmp stRet hExecRet]
    simp [execSeq, hStepRet]
  refine ⟨outSt, hExecAll, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases rk : f.plan.retKind <;> rw [rk] at hMatch <;>
      simpa [MatchesRetVal, outSt, hGprsCmp, hXmmsCmp] using hMatch
  · simp [outSt, hSpRet, hSpCmp]
  · simp only [outSt, hSpRet, hSpCmp]
    exact ret_restores_callSiteAligned st.sp hEntry
  · intro r hCs
    simp only [outSt]
    rw [hCsRet r hCs, hGprsCmp]
  · intro a _
    simp only [outSt, hMemRet, hMemCmp]
  · intro a _
    simp only [outSt, hMemRet, hMemCmp]
  · simp only [outSt, hMemRet, hMemCmp]

/-- **Theorem (Slow-Path Soundness with 16-Byte Call-Site Alignment & Callee-Save Restoration)**:
    When `evalEarlyCmp f.plan.cmp st = false`, `evalShrinkWrapped f st` executes the delayed
    prologue (establishing `sp % 16 = 0` at every call site), runs `f.slowBody` with zero
    misalignment traps under arbitrary SysV-compliant callees, and restores all 6 callee-saved
    GPRs, `rsp = st.sp + 8`, return address, and caller stack via `buildEpilogue`. -/
theorem shrinkWrap_slowPath_sound
    (f : ShrinkWrapFunc) (st : MachState)
    (hWf : f.fl.wf)
    (hBodySafe : BodySeqSafe f.fl f.slowBody)
    (hEntry : CallEntryAligned st.sp)
    (hDepth : f.fl.totalDropBytes + RED_ZONE_BYTES ≤ st.sp)
    (hGuard : evalEarlyCmp f.plan.cmp st = false) :
    ∃ outSt, evalShrinkWrapped f st = .returned (st.mem st.sp) outSt ∧
      outSt.sp = st.sp + SLOT_BYTES ∧
      CallSiteAligned outSt.sp ∧
      (∀ r, isCalleeSavedGpr r = true → outSt.gprs r = st.gprs r) ∧
      (∀ a, inCallerStack st.sp a → outSt.mem a = st.mem a) := by
  unfold evalShrinkWrapped
  have hCmp := emitEarlyCmp_sound f.plan.cmp st
  dsimp only at hCmp ⊢
  obtain ⟨stCmp, hStepCmp, hGprsCmp, _, hSpCmp, hMemCmp, hFlagT, _⟩ := hCmp
  rw [hStepCmp]
  dsimp only
  rw [hFlagT, hGuard]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hEntryCmp : CallEntryAligned stCmp.sp := by rw [hSpCmp]; exact hEntry
  have hDepthCmp : f.fl.totalDropBytes + RED_ZONE_BYTES ≤ stCmp.sp := by rw [hSpCmp]; exact hDepth
  obtain ⟨stPro, hExecPro, hInvPro, _, _⟩ :=
    execSeq_buildPrologue_establishes_frameInvariant f.fl stCmp hWf hEntryCmp hDepthCmp
  have hDropLe : f.fl.totalDropBytes ≤ stCmp.sp := by omega
  obtain ⟨stBody, hExecBody, hInvBody⟩ :=
    bodySeqSafe_preserves_frameInvariant f.slowBody hDropLe hInvPro hBodySafe
  obtain ⟨outSt, hExecEpi, hOutSp, hOutAligned, hOutCs, hOutCaller, _, _, _⟩ :=
    execSeq_buildEpilogue_from_frameInvariant hWf hEntryCmp hDropLe hInvBody
  have hFull : execSeq (buildPrologue f.fl ++ f.slowBody ++ buildEpilogue f.fl) stCmp =
      .returned (stCmp.mem stCmp.sp) outSt := by
    rw [List.append_assoc]
    rw [execSeq_append_running (buildPrologue f.fl) (f.slowBody ++ buildEpilogue f.fl) stCmp stPro hExecPro]
    rw [execSeq_append_running f.slowBody (buildEpilogue f.fl) stPro stBody hExecBody]
    exact hExecEpi
  rw [hMemCmp, hSpCmp] at hFull hOutCaller
  rw [hSpCmp] at hOutSp
  rw [hGprsCmp] at hOutCs
  exact ⟨outSt, hFull, hOutSp, hOutAligned, hOutCs, hOutCaller⟩

/-- **Master Theorem (All-Paths Soundness & Standard-Execution Equivalence)**:
    For EVERY entry state `st` with `CallEntryAligned st.sp` and sufficient stack depth,
    `evalShrinkWrapped f st` never traps, preserves all 6 SysV AMD64 callee-saved GPRs
    (`rbx, rbp, r12, r13, r14, r15`), preserves 16-byte stack alignment at every call site
    and upon return, preserves caller stack memory (and the 128-byte red zone on early exits),
    AND agrees on observable return values, return address, `rsp`, callee-saved registers, and
    caller stack with un-shrink-wrapped `evalStandard f st`! -/
theorem shrinkWrap_calleeSave_frame_sound
    (f : ShrinkWrapFunc) (st : MachState)
    (hWf : f.fl.wf)
    (hCmpWf : f.plan.cmp.wf)
    (hRetClean : f.plan.retKind.abiClean)
    (hBodySafe : BodySeqSafe f.fl f.slowBody)
    (hEntry : CallEntryAligned st.sp)
    (hDepth : f.fl.totalDropBytes + RED_ZONE_BYTES ≤ st.sp) :
    ∃ outSw outStd,
      evalShrinkWrapped f st = .returned (st.mem st.sp) outSw ∧
      evalStandard f st = .returned (st.mem st.sp) outStd ∧
      outSw.sp = st.sp + SLOT_BYTES ∧
      CallSiteAligned outSw.sp ∧
      outSw.sp = outStd.sp ∧
      (∀ r, isCalleeSavedGpr r = true → outSw.gprs r = st.gprs r ∧ outStd.gprs r = st.gprs r) ∧
      (∀ a, inCallerStack st.sp a → outSw.mem a = st.mem a ∧ outStd.mem a = st.mem a) ∧
      (evalEarlyCmp f.plan.cmp st = true →
        MatchesRetVal f.plan.retKind st outSw ∧
        MatchesRetVal f.plan.retKind st outStd ∧
        (∀ a, inRedZone st.sp a → outSw.mem a = st.mem a)) := by
  have hRetWf : f.plan.retKind.wf := EarlyRetKind.abiClean_implies_wf hRetClean
  have hDropLe : f.fl.totalDropBytes ≤ st.sp := by omega
  obtain ⟨stPro, hExecPro, hInvPro, hProGprs, hProXmms⟩ :=
    execSeq_buildPrologue_establishes_frameInvariant f.fl st hWf hEntry hDepth
  have hCmpEq : evalEarlyCmp f.plan.cmp stPro = evalEarlyCmp f.plan.cmp st := by
    cases hC : f.plan.cmp with
    | cmpArgImm arg imm cc =>
        rw [hC] at hCmpWf
        have hNeRbp : arg ≠ .rbp := fun h => by subst h; cases hCmpWf
        simp [evalEarlyCmp, hProGprs arg hNeRbp]
    | cmpImmArg imm arg cc =>
        rw [hC] at hCmpWf
        have hNeRbp : arg ≠ .rbp := fun h => by subst h; cases hCmpWf
        simp [evalEarlyCmp, hProGprs arg hNeRbp]
    | cmpArgPair a0 a1 cc =>
        rw [hC] at hCmpWf
        have h0 : a0 ≠ .rbp := fun h => by subst h; cases hCmpWf.1
        have h1 : a1 ≠ .rbp := fun h => by subst h; cases hCmpWf.2
        simp [evalEarlyCmp, hProGprs a0 h0, hProGprs a1 h1]
  cases hGuard : evalEarlyCmp f.plan.cmp st with
  | true =>
      obtain ⟨outSw, hSwExec, hSwMatch, hSwSp, hSwAlign, hSwCs, hSwCaller, hSwRz, _⟩ :=
        shrinkWrap_fastPath_sound f st hRetWf hEntry hGuard
      -- Standard path also takes the early-return branch after prologue, then runs epilogue.
      have hCmpPro := emitEarlyCmp_sound f.plan.cmp stPro
      dsimp only at hCmpPro
      obtain ⟨stCmpPro, hStepCmpPro, hGprsCmpPro, hXmmsCmpPro, hSpCmpPro, hMemCmpPro, hFlagPro, _⟩ :=
        hCmpPro
      have hFlagTrue : stCmpPro.flags (emitEarlyCmp f.plan.cmp).2 = true := by
        rw [hFlagPro, hCmpEq, hGuard]
      obtain ⟨stRetPro, hExecRetPro, hMatchPro, hSpRetPro, hMemRetPro, hCsRetPro⟩ :=
        emitRetValue_sound f.plan.retKind hRetWf stCmpPro
      -- FrameInvariant is preserved through cmp + emitRetValue (which touches only caller-saved/xmm/flags)
      have hInvRet : FrameInvariant st.sp f.fl st.gprs st.mem stRetPro := {
        spEq := by rw [hSpRetPro, hSpCmpPro]; exact hInvPro.spEq
        aligned := by rw [hSpRetPro, hSpCmpPro]; exact hInvPro.aligned
        redZoneRoom := by rw [hSpRetPro, hSpCmpPro]; exact hInvPro.redZoneRoom
        rbpEq := by rw [hCsRetPro .rbp rfl, hGprsCmpPro]; exact hInvPro.rbpEq
        savedRbpIntact := by rw [hMemRetPro, hMemCmpPro]; exact hInvPro.savedRbpIntact
        savedCalleeSlots := by
          intro i hi; rw [hMemRetPro, hMemCmpPro]; exact hInvPro.savedCalleeSlots i hi
        unsavedCalleeIntact := by
          intro r hCs hNeRbp hNotIn
          rw [hCsRetPro r hCs, hGprsCmpPro]
          exact hInvPro.unsavedCalleeIntact r hCs hNeRbp hNotIn
        callerStackIntact := by
          intro a ha; rw [hMemRetPro, hMemCmpPro]; exact hInvPro.callerStackIntact a ha
      }
      obtain ⟨outStd, hExecEpiStd, hStdSp, _, hStdCs, hStdCaller, hStdRax, hStdRdx, hStdXmms⟩ :=
        execSeq_buildEpilogue_from_frameInvariant hWf hEntry hDropLe hInvRet
      have hStdExec : evalStandard f st = .returned (st.mem st.sp) outStd := by
        unfold evalStandard
        rw [hExecPro]
        dsimp only
        rw [hStepCmpPro]
        dsimp only
        rw [hFlagTrue]
        simp only [↓reduceIte]
        rw [execSeq_append_running (emitRetValue f.plan.retKind) (buildEpilogue f.fl)
          stCmpPro stRetPro hExecRetPro]
        exact hExecEpiStd
      have hMatchStd : MatchesRetVal f.plan.retKind st outStd := by
        cases hRk : f.plan.retKind <;> rw [hRk] at hMatchPro hRetClean
        · simp [MatchesRetVal, hStdRax]; exact hMatchPro
        · rename_i r
          have hNeRbp : r ≠ .rbp := fun h => by subst h; cases hRetClean
          simp only [MatchesRetVal, hStdRax]
          rw [hMatchPro, hGprsCmpPro, hProGprs r hNeRbp]
        · simp [MatchesRetVal, hStdXmms]; exact hMatchPro
        · rename_i x
          simp only [MatchesRetVal, hStdXmms]
          rw [hMatchPro, hXmmsCmpPro, hProXmms]
        · simp [MatchesRetVal, hStdRax, hStdRdx]; exact hMatchPro
        · simp [MatchesRetVal, hStdRax, hStdRdx]; exact hMatchPro
        · rename_i rLo rHi
          have hLoNe : rLo ≠ .rbp := fun h => by subst h; cases hRetClean.1
          have hHiNe : rHi ≠ .rbp := fun h => by subst h; cases hRetClean.2
          simp only [MatchesRetVal, hStdRax, hStdRdx]
          exact ⟨by rw [hMatchPro.1, hGprsCmpPro, hProGprs rLo hLoNe],
                 by rw [hMatchPro.2, hGprsCmpPro, hProGprs rHi hHiNe]⟩
        · rename_i lo rHi
          have hHiNe : rHi ≠ .rbp := fun h => by subst h; cases hRetClean
          simp only [MatchesRetVal, hStdRax, hStdRdx]
          exact ⟨hMatchPro.1, by rw [hMatchPro.2, hGprsCmpPro, hProGprs rHi hHiNe]⟩
        · rename_i rLo hi
          have hLoNe : rLo ≠ .rbp := fun h => by subst h; cases hRetClean
          simp only [MatchesRetVal, hStdRax, hStdRdx]
          exact ⟨by rw [hMatchPro.1, hGprsCmpPro, hProGprs rLo hLoNe], hMatchPro.2⟩
      refine ⟨outSw, outStd, hSwExec, hStdExec, hSwSp, hSwAlign, ?_, ?_, ?_, ?_⟩
      · rw [hSwSp, hStdSp]
      · intro r hCs; exact ⟨hSwCs r hCs, hStdCs r hCs⟩
      · intro a ha; exact ⟨hSwCaller a ha, hStdCaller a ha⟩
      · intro _; exact ⟨hSwMatch, hMatchStd, hSwRz⟩
  | false =>
      obtain ⟨outSw, hSwExec, hSwSp, hSwAlign, hSwCs, hSwCaller⟩ :=
        shrinkWrap_slowPath_sound f st hWf hBodySafe hEntry hDepth hGuard
      have hCmpPro := emitEarlyCmp_sound f.plan.cmp stPro
      dsimp only at hCmpPro
      obtain ⟨stCmpPro, hStepCmpPro, hGprsCmpPro, _, hSpCmpPro, hMemCmpPro, hFlagPro, _⟩ := hCmpPro
      have hFlagFalse : stCmpPro.flags (emitEarlyCmp f.plan.cmp).2 = false := by
        rw [hFlagPro, hCmpEq, hGuard]
      have hInvCmpPro : FrameInvariant st.sp f.fl st.gprs st.mem stCmpPro := {
        spEq := by rw [hSpCmpPro]; exact hInvPro.spEq
        aligned := by rw [hSpCmpPro]; exact hInvPro.aligned
        redZoneRoom := by rw [hSpCmpPro]; exact hInvPro.redZoneRoom
        rbpEq := by rw [hGprsCmpPro]; exact hInvPro.rbpEq
        savedRbpIntact := by rw [hMemCmpPro]; exact hInvPro.savedRbpIntact
        savedCalleeSlots := by intro i hi; rw [hMemCmpPro]; exact hInvPro.savedCalleeSlots i hi
        unsavedCalleeIntact := by
          intro r hCs hNeRbp hNotIn; rw [hGprsCmpPro]
          exact hInvPro.unsavedCalleeIntact r hCs hNeRbp hNotIn
        callerStackIntact := by intro a ha; rw [hMemCmpPro]; exact hInvPro.callerStackIntact a ha
      }
      obtain ⟨stBodyStd, hExecBodyStd, hInvBodyStd⟩ :=
        bodySeqSafe_preserves_frameInvariant f.slowBody hDropLe hInvCmpPro hBodySafe
      obtain ⟨outStd, hExecEpiStd, hStdSp, _, hStdCs, hStdCaller, _, _, _⟩ :=
        execSeq_buildEpilogue_from_frameInvariant hWf hEntry hDropLe hInvBodyStd
      have hStdExec : evalStandard f st = .returned (st.mem st.sp) outStd := by
        unfold evalStandard
        rw [hExecPro]
        dsimp only
        rw [hStepCmpPro]
        dsimp only
        rw [hFlagFalse]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [execSeq_append_running f.slowBody (buildEpilogue f.fl) stCmpPro stBodyStd hExecBodyStd]
        exact hExecEpiStd
      refine ⟨outSw, outStd, hSwExec, hStdExec, hSwSp, hSwAlign, ?_, ?_, ?_, ?_⟩
      · rw [hSwSp, hStdSp]
      · intro r hCs; exact ⟨hSwCs r hCs, hStdCs r hCs⟩
      · intro a ha; exact ⟨hSwCaller a ha, hStdCaller a ha⟩
      · intro hAbsurd; cases hAbsurd

/-! ### Multi-Exit Guarded Prefix Chain Generalization -/

/-- Evaluates an arbitrary chain of `k` guarded pre-prologue early-exit prefixes before falling
    through to the delayed framed slow path. -/
def evalMultiExitShrinkWrapped
    (exits : List (EarlyCmpKind × EarlyRetKind))
    (fl : FrameLayout) (slowBody : List MachInstr) (st : MachState) : ExecOutcome :=
  match exits with
  | [] => execSeq (buildPrologue fl ++ slowBody ++ buildEpilogue fl) st
  | (cmp, rk) :: rest =>
      let (cmpIns, trigCc) := emitEarlyCmp cmp
      match stepInstr cmpIns st with
      | .running stCmp =>
          if stCmp.flags trigCc then
            execSeq (emitRetValue rk ++ [.retInst]) stCmp
          else
            evalMultiExitShrinkWrapped rest fl slowBody stCmp
      | other => other

/-- **Theorem (Multi-Exit Shrink-Wrapping Soundness)**:
    Inductively generalizes pre-prologue shrink-wrapping to ANY chain of `k` guarded early exits:
    every path terminates without trapping, preserves all 6 SysV AMD64 callee-saved GPRs,
    restores `rsp = st.sp + 8` (`CallSiteAligned`), and preserves caller stack memory. -/
theorem multiExit_shrinkWrap_frame_sound
    (exits : List (EarlyCmpKind × EarlyRetKind))
    (fl : FrameLayout) (slowBody : List MachInstr) (st : MachState)
    (hExitsWf : ∀ e ∈ exits, e.2.wf)
    (hWf : fl.wf)
    (hBodySafe : BodySeqSafe fl slowBody)
    (hEntry : CallEntryAligned st.sp)
    (hDepth : fl.totalDropBytes + RED_ZONE_BYTES ≤ st.sp) :
    ∃ outSt, evalMultiExitShrinkWrapped exits fl slowBody st = .returned (st.mem st.sp) outSt ∧
      outSt.sp = st.sp + SLOT_BYTES ∧
      CallSiteAligned outSt.sp ∧
      (∀ r, isCalleeSavedGpr r = true → outSt.gprs r = st.gprs r) ∧
      (∀ a, inCallerStack st.sp a → outSt.mem a = st.mem a) := by
  induction exits generalizing st with
  | nil =>
      unfold evalMultiExitShrinkWrapped
      have hDropLe : fl.totalDropBytes ≤ st.sp := by omega
      obtain ⟨stPro, hExecPro, hInvPro, _, _⟩ :=
        execSeq_buildPrologue_establishes_frameInvariant fl st hWf hEntry hDepth
      obtain ⟨stBody, hExecBody, hInvBody⟩ :=
        bodySeqSafe_preserves_frameInvariant slowBody hDropLe hInvPro hBodySafe
      obtain ⟨outSt, hExecEpi, hOutSp, hOutAlign, hOutCs, hOutCaller, _, _, _⟩ :=
        execSeq_buildEpilogue_from_frameInvariant hWf hEntry hDropLe hInvBody
      refine ⟨outSt, ?_, hOutSp, hOutAlign, hOutCs, hOutCaller⟩
      rw [List.append_assoc]
      rw [execSeq_append_running (buildPrologue fl) (slowBody ++ buildEpilogue fl) st stPro hExecPro]
      rw [execSeq_append_running slowBody (buildEpilogue fl) stPro stBody hExecBody]
      exact hExecEpi
  | cons hd rest ih =>
      obtain ⟨cmp, rk⟩ := hd
      have hRkWf : rk.wf := hExitsWf (cmp, rk) List.mem_cons_self
      have hRestWf : ∀ e ∈ rest, e.2.wf := fun e he => hExitsWf e (List.mem_cons_of_mem _ he)
      unfold evalMultiExitShrinkWrapped
      have hCmp := emitEarlyCmp_sound cmp st
      dsimp only at hCmp ⊢
      obtain ⟨stCmp, hStepCmp, hGprsCmp, _, hSpCmp, hMemCmp, hFlagT, _⟩ := hCmp
      rw [hStepCmp]
      dsimp only
      rw [hFlagT]
      cases hGuard : evalEarlyCmp cmp st with
      | true =>
          simp only [↓reduceIte]
          obtain ⟨stRet, hExecRet, _, hSpRet, hMemRet, hCsRet⟩ := emitRetValue_sound rk hRkWf stCmp
          let outSt : MachState := { stRet with sp := stRet.sp + SLOT_BYTES }
          have hRetAddr : stRet.mem stRet.sp = st.mem st.sp := by
            rw [hMemRet, hSpRet, hMemCmp, hSpCmp]
          have hStepRet : stepInstr .retInst stRet = .returned (st.mem st.sp) outSt := by
            simp [stepInstr, hRetAddr, outSt]
          refine ⟨outSt, ?_, ?_, ?_, ?_, ?_⟩
          · rw [execSeq_append_running (emitRetValue rk) [.retInst] stCmp stRet hExecRet]
            simp [execSeq, hStepRet]
          · simp [outSt, hSpRet, hSpCmp]
          · simp only [outSt, hSpRet, hSpCmp]
            exact ret_restores_callSiteAligned st.sp hEntry
          · intro r hCs
            simp only [outSt]
            rw [hCsRet r hCs, hGprsCmp]
          · intro a _
            simp only [outSt, hMemRet, hMemCmp]
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hEntryCmp : CallEntryAligned stCmp.sp := by rw [hSpCmp]; exact hEntry
          have hDepthCmp : fl.totalDropBytes + RED_ZONE_BYTES ≤ stCmp.sp := by rw [hSpCmp]; exact hDepth
          obtain ⟨outSt, hExecRest, hOutSp, hOutAlign, hOutCs, hOutCaller⟩ :=
            ih stCmp hRestWf hEntryCmp hDepthCmp
          rw [hMemCmp, hSpCmp] at hExecRest hOutCaller
          rw [hSpCmp] at hOutSp
          rw [hGprsCmp] at hOutCs
          exact ⟨outSt, hExecRest, hOutSp, hOutAlign, hOutCs, hOutCaller⟩

/-! ============================================================================
    Part 5: Explicit Negative-Control Counterexample Theorems (`¬ ...`)
    ============================================================================ -/

/-- Canonical entry state at `entrySp = 408` (`408 % 16 = 8`, `CallEntryAligned 408`) with
    distinct sentinel values in every GPR, XMM, caller stack, and red zone. -/
def negEntryState : MachState :=
  { gprs := fun
      | .rax => 100 | .rcx => 101 | .rdx => 102 | .rbx => 203
      | .rsp => 408 | .rbp => 205 | .rsi => 106 | .rdi => 20
      | .r8  => 108 | .r9  => 109 | .r10 => 110 | .r11 => 111
      | .r12 => 212 | .r13 => 213 | .r14 => 214 | .r15 => 215
    xmms  := fun x => (x.toNat : Int) + 500
    sp    := 408
    mem   := fun a => if a == 408 then 9999 else (a : Int) + 1000
    flags := fun _ => false }

/-- Adversarial SysV-compliant callee that clobbers every caller-saved GPR to `-1`,
    every XMM to `-2`, and every byte strictly below `callSiteSp` (including the entire
    128-byte red zone) to `-999`. -/
def adversarialCallee : CalleeSpec :=
  { clobberCallerGpr := fun _ _ => -1
    clobberXmm       := fun _ _ => -2
    clobberBelowSp   := fun _ _ => -999
    clobberFlags     := fun _ => false }

/-- **Negative Control 1**: Omitting 16-byte stack alignment padding (`subRsp` off by 8 bytes,
    e.g., 1 callee-saved reg pushed + `sub rsp, 0` leaves `sp = 392`, `392 % 16 = 8 ≠ 0`) causes
    a subsequent `callTarget` instruction to trap with `TrapReason.misalignedCallSite`. -/
theorem neg_ctrl_unaligned_sub_rsp_traps_at_call :
    let badPrologue : List MachInstr :=
      [.pushReg .rbp, .movReg .rbp .rsp, .pushReg .rbx, .subRsp 0]
    execSeq (badPrologue ++ [.callTarget adversarialCallee]) negEntryState =
      .trapped .misalignedCallSite ∧
    ¬ (∃ st', execSeq (badPrologue ++ [.callTarget adversarialCallee]) negEntryState = .running st') := by
  constructor
  · rfl
  · intro ⟨st', h⟩
    have hTrap : execSeq
        ([.pushReg .rbp, .movReg .rbp .rsp, .pushReg .rbx, .subRsp 0] ++ [.callTarget adversarialCallee])
        negEntryState = .trapped .misalignedCallSite := rfl
    rw [hTrap] at h
    cases h

/-- **Negative Control 2**: Clobbering `r12` inside the slow-path body without saving `r12` in
    `fl.calleeRegs` violates SysV AMD64 callee-saved register preservation (`r12` returns `-777`
    instead of `212`). -/
theorem neg_ctrl_missing_callee_save_corrupts_r12 :
    let flNoR12 : FrameLayout := { calleeRegs := [], spillSlots := 0, coldSlots := 0, maxOutStack := 0 }
    let badBody : List MachInstr := [.movImm .r12 (-777)]
    ¬ (∃ outSt, execSeq (buildPrologue flNoR12 ++ badBody ++ buildEpilogue flNoR12) negEntryState =
        .returned (negEntryState.mem negEntryState.sp) outSt ∧
        outSt.gprs .r12 = negEntryState.gprs .r12) := by
  intro flNoR12 badBody ⟨outSt, hExec, hR12⟩
  have hActual : ∃ s, execSeq (buildPrologue flNoR12 ++ badBody ++ buildEpilogue flNoR12) negEntryState =
      .returned 9999 s ∧ s.gprs .r12 = -777 := by
    refine ⟨_, rfl, rfl⟩
  obtain ⟨s, hS, hSR12⟩ := hActual
  rw [hS] at hExec
  cases hExec
  have hEntryR12 : negEntryState.gprs .r12 = 212 := rfl
  rw [hSR12, hEntryR12] at hR12
  omega

/-- Helper projecting a GPR value from a `.returned` execution outcome. -/
def returnedGpr (r : Gpr) : ExecOutcome → Option Int
  | .returned _ st => some (st.gprs r)
  | _              => none

/-- **Negative Control 3**: Popping saved callee-saved registers `[.rbx, .r12]` in forward order
    (FIFO instead of LIFO reverse order) swaps `rbx` and `r12` upon return! -/
theorem neg_ctrl_wrong_pop_order_swaps_callee_regs :
    let flTwo : FrameLayout :=
      { calleeRegs := [.rbx, .r12], spillSlots := 0, coldSlots := 0, maxOutStack := 0 }
    let badEpilogue : List MachInstr :=
      [.addRsp flTwo.subRspBytes, .popReg .rbx, .popReg .r12, .popReg .rbp, .retInst]
    ¬ (∃ outSt, execSeq (buildPrologue flTwo ++ badEpilogue) negEntryState =
        .returned 9999 outSt ∧
        outSt.gprs .rbx = negEntryState.gprs .rbx ∧
        outSt.gprs .r12 = negEntryState.gprs .r12) := by
  intro flTwo badEpilogue ⟨outSt, hExec, hRbx, _⟩
  have hActual : returnedGpr .rbx (execSeq (buildPrologue flTwo ++ badEpilogue) negEntryState) = some 212 := by decide
  rw [hExec] at hActual
  simp only [returnedGpr, Option.some.injEq] at hActual
  have hEntryRbx : negEntryState.gprs .rbx = 203 := rfl
  rw [hActual, hEntryRbx] at hRbx
  omega

/-- **Negative Control 4**: Allowing an impure entry-block instruction (writing callee-saved `rbx`)
    before `br_if` corrupts `rbx` on the pre-prologue early-exit path (since prologue was skipped). -/
theorem neg_ctrl_impure_early_prefix_corrupts_rbx :
    let impureEarly : List MachInstr := [.movImm .rbx 999, .movImm .rax 1, .retInst]
    ¬ (∃ outSt, execSeq impureEarly negEntryState = .returned 9999 outSt ∧
        outSt.gprs .rbx = negEntryState.gprs .rbx) := by
  intro impureEarly ⟨outSt, hExec, hRbx⟩
  have hActual : ∃ s, execSeq impureEarly negEntryState = .returned 9999 s ∧ s.gprs .rbx = 999 :=
    ⟨_, rfl, rfl⟩
  obtain ⟨s, hS, hSRbx⟩ := hActual
  rw [hS] at hExec
  cases hExec
  have hEntryRbx : negEntryState.gprs .rbx = 203 := rfl
  rw [hSRbx, hEntryRbx] at hRbx
  omega

/-- **Negative Control 5**: Writing to the 128-byte SysV AMD64 red zone (`[entrySp - 8]`) on an
    early-exit path violates red-zone preservation! -/
theorem neg_ctrl_early_exit_redzone_write_corrupts_redzone :
    let badEarly : List MachInstr := [.storeRedZone 8 .rdi, .movImm .rax 1, .retInst]
    ¬ (∃ outSt, execSeq badEarly negEntryState = .returned 9999 outSt ∧
        ∀ a, inRedZone negEntryState.sp a → outSt.mem a = negEntryState.mem a) := by
  intro badEarly ⟨outSt, hExec, hRz⟩
  have hActual : ∃ s, execSeq badEarly negEntryState = .returned 9999 s ∧ s.mem 400 = 20 :=
    ⟨_, rfl, rfl⟩
  obtain ⟨s, hS, hMem400⟩ := hActual
  rw [hS] at hExec
  cases hExec
  have hInRz : inRedZone negEntryState.sp 400 := by
    simp [inRedZone, negEntryState, RED_ZONE_BYTES]
  have hEq := hRz 400 hInRz
  have hEntry400 : negEntryState.mem 400 = 1400 := rfl
  rw [hMem400, hEntry400] at hEq
  omega

/-- **Negative Control 6**: Keeping a value live in the callee's 128-byte red zone `[bodySp - 8]`
    across a `callTarget` fails because a SysV-compliant callee may clobber `[bodySp - 128, bodySp)`. -/
theorem neg_ctrl_redzone_live_across_call_corrupted :
    let flEmpty : FrameLayout := { calleeRegs := [], spillSlots := 0, coldSlots := 0, maxOutStack := 0 }
    let badBody : List MachInstr :=
      [.movImm .rax 42, .storeRedZone 8 .rax, .callTarget adversarialCallee, .loadRedZone .rax 8]
    ¬ (∃ outSt, execSeq (buildPrologue flEmpty ++ badBody ++ buildEpilogue flEmpty) negEntryState =
        .returned 9999 outSt ∧ outSt.gprs .rax = 42) := by
  intro flEmpty badBody ⟨outSt, hExec, hRax⟩
  have hActual : returnedGpr .rax (execSeq (buildPrologue flEmpty ++ badBody ++ buildEpilogue flEmpty) negEntryState) = some (-999) := by decide
  rw [hExec] at hActual
  simp only [returnedGpr, Option.some.injEq] at hActual
  rw [hActual] at hRax
  omega

/-- **Negative Control 7**: Naive sequential 2-word register return `[mov rax, rdx; mov rdx, rax]`
    for the swap cycle `(rLo = rdx, rHi = rax)` clobbers `rax` before moving it to `rdx`,
    proving why `emit_word_rr_ret`'s `r10` 3-move swap is strictly necessary! -/
theorem neg_ctrl_word_rr_naive_clobbers_swap_cycle :
    let naiveSwap : List MachInstr := [.movReg .rax .rdx, .movReg .rdx .rax]
    ¬ (∃ st', execSeq naiveSwap negEntryState = .running st' ∧
        MatchesRetVal (.wordRegReg .rdx .rax) negEntryState st') := by
  intro naiveSwap ⟨st', hExec, hMatch⟩
  have hActual : ∃ s, execSeq naiveSwap negEntryState = .running s ∧ s.gprs .rdx = 102 :=
    ⟨_, rfl, rfl⟩
  obtain ⟨s, hS, hRdx⟩ := hActual
  rw [hS] at hExec
  cases hExec
  have hWant : negEntryState.gprs .rax = 100 := rfl
  have hGot := hMatch.2
  rw [hRdx, hWant] at hGot
  omega

/-- **Negative Control 8**: Rewriting `C < arg` (`10 < rdi`) into `cmp rdi, 10` WITHOUT applying
    `swapCond` (using `.l` instead of `swapCond .l = .g`) diverges from `evalEarlyCmp` on `rdi = 20`. -/
theorem neg_ctrl_unswapped_cc_diverges :
    let cmp : EarlyCmpKind := .cmpImmArg 10 .rdi .l
    evalCond .l (negEntryState.gprs .rdi) 10 ≠ evalEarlyCmp cmp negEntryState := by
  decide

/-- **Negative Control 9**: `@cryptosafe` functions MUST fail closed (`validateEarlyReturnPlan = none`)
    even when all CFG, purity, and immediate-range conditions otherwise hold. -/
def demoValidIrFunc (crypto : Bool) : IrFunc :=
  { cryptosafe := crypto
    blocks := [
      { insts := [.param 0 false, .constI64 1, .cmp 0 1 .le false, .brIf 2 1 2] },
      { insts := [.constI64 1, .ret 0] },
      { insts := [.constI64 99, .ret 0] }
    ] }

def demoValidPlan : EarlyReturnPlan :=
  { cmp := .cmpArgImm .rdi 1 .le
    retKind := .i64Const 1
    baseBlk := 1
    slowBlk := 2
    cmpVreg := 2 }

theorem neg_ctrl_cryptosafe_shrinkwrap_rejected :
    validateEarlyReturnPlan (demoValidIrFunc true) demoValidPlan = none := by
  exact validateEarlyReturnPlan_rejects_cryptosafe (demoValidIrFunc true) demoValidPlan rfl

/-- **Negative Control 10**: A base-return block with `preds = 2` (reachable from inside the framed
    slow path!) MUST be rejected by `validateEarlyReturnPlan`, AND executing a bare pre-prologue
    `retInst` from a framed slow-path state leaves `rsp` misaligned/unpopped (`outSt.sp ≠ entrySp + 8`)! -/
def demoMultiPredIrFunc : IrFunc :=
  { cryptosafe := false
    blocks := [
      { insts := [.param 0 false, .constI64 1, .cmp 0 1 .le false, .brIf 2 1 2] },
      { insts := [.constI64 1, .ret 0] },
      { insts := [.jmp 1] }
    ] }

theorem neg_ctrl_multi_pred_base_blk_rejected :
    validateEarlyReturnPlan demoMultiPredIrFunc demoValidPlan = none ∧
    let flOne : FrameLayout := { calleeRegs := [.rbx], spillSlots := 0, coldSlots := 0, maxOutStack := 0 }
    ¬ (∃ outSt, execSeq (buildPrologue flOne ++ [.retInst]) negEntryState =
        .returned (negEntryState.mem negEntryState.sp) outSt ∧
        outSt.sp = negEntryState.sp + SLOT_BYTES) := by
  constructor
  · exact validateEarlyReturnPlan_rejects_multi_base_pred demoMultiPredIrFunc demoValidPlan (by decide)
  · intro flOne ⟨outSt, hExec, hSp⟩
    have hActual : ∃ s, execSeq (buildPrologue flOne ++ [.retInst]) negEntryState =
        .returned 1384 s ∧ s.sp = 392 := ⟨_, rfl, rfl⟩
    obtain ⟨s, hS, hSSp⟩ := hActual
    rw [hS] at hExec
    cases hExec

/-! ============================================================================
    Part 6: Executable Positive Witnesses (`rfl` / `decide`) & Zero-Trust Kernel Audits
    ============================================================================ -/

/-- Witness 1: Valid `i64` constant early-return CFG (`if rdi <= 1 { return 1 }`) passes
    `validateEarlyReturnPlan`, executes on `rdi = 1` via fast path with zero stack traffic,
    and preserves all 6 SysV AMD64 callee-saved GPRs, caller stack, and 128-byte red zone. -/
def witnessFastEntryState : MachState :=
  { negEntryState with gprs := fun r => if r == .rdi then 1 else negEntryState.gprs r }

def witnessFunc : ShrinkWrapFunc :=
  { plan := demoValidPlan
    fl := { calleeRegs := [.rbx, .r12], spillSlots := 1, coldSlots := 0, maxOutStack := 0 }
    slowBody := [
      .movImm .rbx 77,
      .movImm .r12 88,
      .storeSp 0 .rbx,
      .callTarget adversarialCallee,
      .loadSp .rax 0
    ] }

theorem witness_valid_plan_accepted :
    validateEarlyReturnPlan (demoValidIrFunc false) demoValidPlan = some demoValidPlan := by
  decide

theorem witness_fastPath_preserves_all_abi_invariants :
    ∃ outSt, evalShrinkWrapped witnessFunc witnessFastEntryState = .returned 9999 outSt ∧
      outSt.gprs .rax = 1 ∧
      outSt.sp = 416 ∧
      outSt.gprs .rbx = 203 ∧
      outSt.gprs .rbp = 205 ∧
      outSt.gprs .r12 = 212 ∧
      outSt.gprs .r13 = 213 ∧
      outSt.gprs .r14 = 214 ∧
      outSt.gprs .r15 = 215 ∧
      outSt.mem 400 = 1400 := by
  refine ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Witness 2: Slow path (`rdi = 20 > 1`) executes delayed prologue (`subRsp = 16`, total drop = 40,
    `bodySp = 368`, `368 % 16 = 0`), clobbers `rbx`/`r12`, spills `rbx` to `[rsp + 0]`, calls
    `adversarialCallee` (which wipes all caller-saved GPRs, all XMMs, and `[bodySp - 128, bodySp)`),
    reloads `rax = 77`, and restores all 6 callee-saved GPRs and `rsp = 416` cleanly! -/
theorem witness_slowPath_with_adversarial_call_sound :
    ∃ outSt, evalShrinkWrapped witnessFunc negEntryState = .returned 9999 outSt ∧
      outSt.gprs .rax = 77 ∧
      outSt.sp = 416 ∧
      outSt.gprs .rbx = 203 ∧
      outSt.gprs .rbp = 205 ∧
      outSt.gprs .r12 = 212 ∧
      outSt.gprs .r13 = 213 ∧
      outSt.gprs .r14 = 214 ∧
      outSt.gprs .r15 = 215 := by
  refine ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Witness 3: Parallel 2-word register swap `(rLo = rdx, rHi = rax)` via `emitWordRRRet`
    swaps `(rax, rdx)` from `(100, 102)` to `(102, 100)` using `r10` scratch while preserving
    all 6 callee-saved GPRs and touching zero memory. -/
theorem witness_word_rr_swap_exact :
    ∃ st', execSeq (emitWordRRRet .rdx .rax) negEntryState = .running st' ∧
      st'.gprs .rax = 102 ∧
      st'.gprs .rdx = 100 ∧
      st'.gprs .rbx = 203 ∧
      st'.gprs .rbp = 205 ∧
      st'.gprs .r12 = 212 ∧
      st'.sp = 408 := by
  refine ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Witness 4: `opt_shrinkwrap_cmov.zed` coordination excludes block 0 from `CMOV` and `fused_cmp`
    when `earlyHas = true`, and marks `baseBlk = 1` and `cmpVreg = 2` skipped. -/
theorem witness_swCmov_entry_exclusivity :
    let plan := buildSwCmovPlan true (some demoValidPlan) (fun _ => true) (fun _ => true)
    plan.earlyHas = true ∧
    plan.ifConvBlk 0 = false ∧
    plan.fusedCmp 0 = false ∧
    plan.skipBlk 1 = true ∧
    plan.skipInst 2 = true ∧
    plan.ifConvBlk 2 = true := by
  decide

end ZedVerify.ShrinkWrapCalleeSaveFrameSound

/-! ### Zero-Trust Kernel Audits (`#guard_msgs in #print axioms`) -/

/-- info: 'ZedVerify.ShrinkWrapCalleeSaveFrameSound.prologue_establishes_callSiteAligned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.ShrinkWrapCalleeSaveFrameSound.prologue_establishes_callSiteAligned

/-- info: 'ZedVerify.ShrinkWrapCalleeSaveFrameSound.execSeq_pushRegsSeq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.ShrinkWrapCalleeSaveFrameSound.execSeq_pushRegsSeq

/-- info: 'ZedVerify.ShrinkWrapCalleeSaveFrameSound.execSeq_popRegsRevSeq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.ShrinkWrapCalleeSaveFrameSound.execSeq_popRegsRevSeq

/-- info: 'ZedVerify.ShrinkWrapCalleeSaveFrameSound.emitWordRRRet_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.ShrinkWrapCalleeSaveFrameSound.emitWordRRRet_sound

/-- info: 'ZedVerify.ShrinkWrapCalleeSaveFrameSound.emitRetValue_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.ShrinkWrapCalleeSaveFrameSound.emitRetValue_sound

/-- info: 'ZedVerify.ShrinkWrapCalleeSaveFrameSound.swCmov_entry_block_exclusivity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.ShrinkWrapCalleeSaveFrameSound.swCmov_entry_block_exclusivity

/-- info: 'ZedVerify.ShrinkWrapCalleeSaveFrameSound.execSeq_buildPrologue_establishes_frameInvariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.ShrinkWrapCalleeSaveFrameSound.execSeq_buildPrologue_establishes_frameInvariant

/-- info: 'ZedVerify.ShrinkWrapCalleeSaveFrameSound.bodySeqSafe_preserves_frameInvariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.ShrinkWrapCalleeSaveFrameSound.bodySeqSafe_preserves_frameInvariant

/-- info: 'ZedVerify.ShrinkWrapCalleeSaveFrameSound.execSeq_buildEpilogue_from_frameInvariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.ShrinkWrapCalleeSaveFrameSound.execSeq_buildEpilogue_from_frameInvariant

/-- info: 'ZedVerify.ShrinkWrapCalleeSaveFrameSound.shrinkWrap_fastPath_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.ShrinkWrapCalleeSaveFrameSound.shrinkWrap_fastPath_sound

/-- info: 'ZedVerify.ShrinkWrapCalleeSaveFrameSound.shrinkWrap_slowPath_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.ShrinkWrapCalleeSaveFrameSound.shrinkWrap_slowPath_sound

/-- info: 'ZedVerify.ShrinkWrapCalleeSaveFrameSound.shrinkWrap_calleeSave_frame_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.ShrinkWrapCalleeSaveFrameSound.shrinkWrap_calleeSave_frame_sound

/-- info: 'ZedVerify.ShrinkWrapCalleeSaveFrameSound.multiExit_shrinkWrap_frame_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.ShrinkWrapCalleeSaveFrameSound.multiExit_shrinkWrap_frame_sound

/-- info: 'ZedVerify.ShrinkWrapCalleeSaveFrameSound.neg_ctrl_unaligned_sub_rsp_traps_at_call' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.ShrinkWrapCalleeSaveFrameSound.neg_ctrl_unaligned_sub_rsp_traps_at_call

/-- info: 'ZedVerify.ShrinkWrapCalleeSaveFrameSound.neg_ctrl_missing_callee_save_corrupts_r12' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.ShrinkWrapCalleeSaveFrameSound.neg_ctrl_missing_callee_save_corrupts_r12

/-- info: 'ZedVerify.ShrinkWrapCalleeSaveFrameSound.neg_ctrl_redzone_live_across_call_corrupted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.ShrinkWrapCalleeSaveFrameSound.neg_ctrl_redzone_live_across_call_corrupted

/-- info: 'ZedVerify.ShrinkWrapCalleeSaveFrameSound.neg_ctrl_multi_pred_base_blk_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.ShrinkWrapCalleeSaveFrameSound.neg_ctrl_multi_pred_base_blk_rejected
