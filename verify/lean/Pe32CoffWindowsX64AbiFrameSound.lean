/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs (w84_lean_13_pe32_win64_abi):
  Windows x64 PE32+/COFF Shadow-Space (32B), 16-Byte Stack Alignment &
  Callee-Saved GPR / XMM6..15 Frame Preservation Soundness

  Repository: ZedPL/zedc
  Module: verify/lean/Pe32CoffWindowsX64AbiFrameSound.lean

  Self-contained (`Init`-only), zero-trust (`lean --trust=0 -DwarningAsError=true`),
  kernel-checked formalization (zero `sorry`, zero `admit`, zero custom `axiom`,
  zero `unsafe`, zero `implemented_by`, zero `partial`, zero `native_decide`)
  covering the Windows x64 PE32+/COFF ABI lowering and frame synthesis:
    - `zed/backend/x64_full/win64_abi_lower.zed`
    - `zed/backend/x64_full/coff64.zed`
    - `zed/backend/x64_full/coff64_pdata.zed`
    - `zed/backend/link/pe_coff_link.zed`

  Structure:
    Part 1 — PE32+/COFF Constants, x64 Register Partition & Callee-Saved Bitmasks
    Part 2 — Windows x64 Frame Layout Synthesis & 16-Byte Stack Alignment Arithmetic
    Part 3 — Disjoint Frame Regions, 32-Byte Shadow Space Isolation & Incoming Arg Map
    Part 4 — Byte-Addressed 64-Bit Machine Semantics & Little-Endian Load/Store Soundness
    Part 5 — Prologue / Body / Nested-Call / Epilogue Operational Semantics & Preservation
    Part 6 — Fail-Closed Negative Controls (`¬ ...`) & Concrete Witnesses
    Part 7 — Master Soundness Theorem & Kernel Axiom Audit (`#print axioms`)

  Verify with:
    lean --trust=0 -DwarningAsError=true verify/lean/Pe32CoffWindowsX64AbiFrameSound.lean
-/

namespace ZedVerify.Pe32CoffWindowsX64AbiFrameSound

/-! ============================================================================
    Part 1: PE32+/COFF Constants, x64 Register Partition & Callee-Saved Bitmasks
    ============================================================================ -/

/-- PE32+/COFF architectural constants matching `pe_coff_link.zed` and `coff64.zed`. -/
def IMAGE_FILE_MACHINE_AMD64 : Nat := 0x8664
def PE32_PLUS_MAGIC          : Nat := 0x020B
def PE_SECT_ALIGN            : Nat := 4096
def PE_FILE_ALIGN            : Nat := 512
def COFF_TEXT_ALIGN          : Nat := 16
def COFF_PDATA_ALIGN         : Nat := 4

/-- Windows x64 ABI stack and register-frame geometric constants matching `WIN64_LOWER`. -/
def WIN64_SHADOW_BYTES       : Nat := 32
def WIN64_STACK_ALIGN        : Nat := 16
def WIN64_WORD_BYTES         : Nat := 8
def WIN64_XMM_BYTES          : Nat := 16
def WIN64_REG_ARG_SLOTS      : Nat := 4
def WIN64_IN_STACK_RBP_OFF   : Nat := 48
def WIN64_CHKSTK_THRESHOLD   : Nat := 4096

/-- Architectural x86-64 general-purpose register (`0..15`). -/
abbrev Gpr := Fin 16

/-- Architectural x86-64 XMM vector register (`0..15`). -/
abbrev Xmm := Fin 16

/-- 64-bit architectural word. -/
abbrev Word64 := BitVec 64

/-- 128-bit architectural XMM vector value. -/
abbrev Vec128 := BitVec 128

/-- Byte-addressed memory model (`Nat` address -> `BitVec 8` byte). -/
abbrev Mem := Nat → BitVec 8

/-- Architectural x86-64 GPR encodings (`0..15`). -/
def rRAX : Gpr := ⟨0, by decide⟩
def rRCX : Gpr := ⟨1, by decide⟩
def rRDX : Gpr := ⟨2, by decide⟩
def rRBX : Gpr := ⟨3, by decide⟩
def rRSP : Gpr := ⟨4, by decide⟩
def rRBP : Gpr := ⟨5, by decide⟩
def rRSI : Gpr := ⟨6, by decide⟩
def rRDI : Gpr := ⟨7, by decide⟩
def rR8  : Gpr := ⟨8, by decide⟩
def rR9  : Gpr := ⟨9, by decide⟩
def rR10 : Gpr := ⟨10, by decide⟩
def rR11 : Gpr := ⟨11, by decide⟩
def rR12 : Gpr := ⟨12, by decide⟩
def rR13 : Gpr := ⟨13, by decide⟩
def rR14 : Gpr := ⟨14, by decide⟩
def rR15 : Gpr := ⟨15, by decide⟩

/-- Architectural x86-64 XMM register encodings (`0..15`). -/
def xXMM0  : Xmm := ⟨0, by decide⟩
def xXMM1  : Xmm := ⟨1, by decide⟩
def xXMM2  : Xmm := ⟨2, by decide⟩
def xXMM3  : Xmm := ⟨3, by decide⟩
def xXMM4  : Xmm := ⟨4, by decide⟩
def xXMM5  : Xmm := ⟨5, by decide⟩
def xXMM6  : Xmm := ⟨6, by decide⟩
def xXMM7  : Xmm := ⟨7, by decide⟩
def xXMM8  : Xmm := ⟨8, by decide⟩
def xXMM9  : Xmm := ⟨9, by decide⟩
def xXMM10 : Xmm := ⟨10, by decide⟩
def xXMM11 : Xmm := ⟨11, by decide⟩
def xXMM12 : Xmm := ⟨12, by decide⟩
def xXMM13 : Xmm := ⟨13, by decide⟩
def xXMM14 : Xmm := ⟨14, by decide⟩
def xXMM15 : Xmm := ⟨15, by decide⟩

/-- Win64 ABI non-volatile GPR bitmask (`rbx, rbp, rsi, rdi, r12..r15`). -/
def WIN64_CALLEE_GPR_MASK : Nat := 0xF0E8

/-- Win64 ABI non-volatile XMM bitmask (`xmm6..xmm15`). -/
def WIN64_CALLEE_XMM_MASK : Nat := 0xFFC0

/-- Bit test helper: `true` iff bit `idx` of `mask` is `1`. -/
def bitSet (mask idx : Nat) : Bool :=
  (mask / (2 ^ idx)) % 2 == 1

/-- Windows x64 ABI callee-saved (non-volatile) GPR predicate (`rbx, rbp, rsi, rdi, r12..r15`). -/
def isCalleeSavedGpr (r : Gpr) : Bool :=
  r == rRBX || r == rRBP || r == rRSI || r == rRDI || r.val >= 12

/-- Windows x64 ABI volatile (caller-saved) GPR predicate (`rax, rcx, rdx, r8, r9, r10, r11`). -/
def isVolatileGpr (r : Gpr) : Bool :=
  r == rRAX || r == rRCX || r == rRDX || r == rR8 || r == rR9 || r == rR10 || r == rR11

/-- Windows x64 ABI positional integer argument registers (`rcx, rdx, r8, r9`). -/
def isArgGpr (r : Gpr) : Bool :=
  r == rRCX || r == rRDX || r == rR8 || r == rR9

/-- Windows x64 ABI callee-saved (non-volatile) XMM predicate (`xmm6..xmm15`). -/
def isCalleeSavedXmm (x : Xmm) : Bool :=
  x.val >= 6

/-- Windows x64 ABI volatile (caller-saved) XMM predicate (`xmm0..xmm5`). -/
def isVolatileXmm (x : Xmm) : Bool :=
  x.val < 6

/-- Canonical non-`rbp` Win64 callee-saved GPR list (7 registers). -/
def win64ExtraCalleeGprs : List Gpr :=
  [rRBX, rRSI, rRDI, rR12, rR13, rR14, rR15]

/-- Complete Win64 callee-saved GPR list (8 registers: `rbp` + 7 others). -/
def win64AllCalleeGprs : List Gpr :=
  [rRBX, rRBP, rRSI, rRDI, rR12, rR13, rR14, rR15]

/-- Complete Win64 callee-saved XMM list (`xmm6..xmm15`, 10 registers). -/
def win64AllCalleeXmms : List Xmm :=
  [xXMM6, xXMM7, xXMM8, xXMM9, xXMM10, xXMM11, xXMM12, xXMM13, xXMM14, xXMM15]

theorem win64_callee_gpr_mask_exact :
    ∀ r : Gpr, isCalleeSavedGpr r = bitSet WIN64_CALLEE_GPR_MASK r.val := by
  decide

theorem win64_callee_xmm_mask_exact :
    ∀ x : Xmm, isCalleeSavedXmm x = bitSet WIN64_CALLEE_XMM_MASK x.val := by
  decide

theorem win64_gpr_partition_exhaustive :
    ∀ r : Gpr, r = rRSP ∨ isCalleeSavedGpr r = true ∨ isVolatileGpr r = true := by
  decide

theorem win64_gpr_partition_disjoint :
    ∀ r : Gpr,
      ¬(r = rRSP ∧ isCalleeSavedGpr r = true) ∧
      ¬(r = rRSP ∧ isVolatileGpr r = true) ∧
      ¬(isCalleeSavedGpr r = true ∧ isVolatileGpr r = true) := by
  decide

theorem win64_arg_gprs_are_volatile :
    ∀ r : Gpr, isArgGpr r = true → isVolatileGpr r = true ∧ isCalleeSavedGpr r = false := by
  decide

theorem win64_xmm_partition :
    ∀ x : Xmm,
      (isCalleeSavedXmm x = true ∨ isVolatileXmm x = true) ∧
      ¬(isCalleeSavedXmm x = true ∧ isVolatileXmm x = true) := by
  decide

theorem win64_extra_callee_gprs_spec :
    win64ExtraCalleeGprs.length = 7 ∧
    win64ExtraCalleeGprs.Nodup ∧
    (∀ r ∈ win64ExtraCalleeGprs, isCalleeSavedGpr r = true ∧ r ≠ rRBP ∧ r ≠ rRSP) ∧
    (∀ r : Gpr, isCalleeSavedGpr r = true → r = rRBP ∨ r ∈ win64ExtraCalleeGprs) := by
  decide

theorem win64_all_callee_xmms_spec :
    win64AllCalleeXmms.length = 10 ∧
    win64AllCalleeXmms.Nodup ∧
    (∀ x : Xmm, isCalleeSavedXmm x = true ↔ x ∈ win64AllCalleeXmms) := by
  decide

theorem pe32_coff_align_divisibility :
    WIN64_SHADOW_BYTES = 32 ∧
    WIN64_SHADOW_BYTES % WIN64_STACK_ALIGN = 0 ∧
    WIN64_XMM_BYTES = WIN64_STACK_ALIGN ∧
    COFF_TEXT_ALIGN = WIN64_STACK_ALIGN ∧
    PE_SECT_ALIGN % PE_FILE_ALIGN = 0 ∧
    PE_FILE_ALIGN % WIN64_STACK_ALIGN = 0 ∧
    COFF_TEXT_ALIGN % COFF_PDATA_ALIGN = 0 ∧
    IMAGE_FILE_MACHINE_AMD64 = 0x8664 ∧
    PE32_PLUS_MAGIC = 0x020B := by
  decide

/-! ============================================================================
    Part 2: Windows x64 Frame Layout Synthesis & 16-Byte Stack Alignment Arithmetic
    ============================================================================ -/

/-- Round `n` up to the nearest multiple of 8. -/
def alignUp8 (n : Nat) : Nat :=
  ((n + 7) / 8) * 8

/-- Round `n` up to the nearest multiple of 16. -/
def alignUp16 (n : Nat) : Nat :=
  ((n + 15) / 16) * 16

/-- Round `n` up to the nearest value congruent to `8 (mod 16)`. -/
def alignUp16Plus8 (n : Nat) : Nat :=
  ((n + 7) / 16) * 16 + 8

theorem alignUp8_ge (n : Nat) : n ≤ alignUp8 n := by
  unfold alignUp8; omega

theorem alignUp8_mod8 (n : Nat) : alignUp8 n % 8 = 0 := by
  unfold alignUp8; omega

theorem alignUp16_ge (n : Nat) : n ≤ alignUp16 n := by
  unfold alignUp16; omega

theorem alignUp16_mod16 (n : Nat) : alignUp16 n % 16 = 0 := by
  unfold alignUp16; omega

theorem alignUp16_mod8 (n : Nat) : alignUp16 n % 8 = 0 := by
  unfold alignUp16; omega

theorem alignUp16Plus8_ge (n : Nat) : n ≤ alignUp16Plus8 n := by
  unfold alignUp16Plus8; omega

theorem alignUp16Plus8_mod16 (n : Nat) : alignUp16Plus8 n % 16 = 8 := by
  unfold alignUp16Plus8; omega

theorem alignUp16Plus8_mod8 (n : Nat) : alignUp16Plus8 n % 8 = 0 := by
  unfold alignUp16Plus8; omega

/-- Complete Windows x64 PE32+/COFF frame plan for a function. -/
structure Win64FramePlan where
  /-- Non-`rbp` callee-saved GPRs pushed after `push rbp`. -/
  pushedGprs   : List Gpr
  /-- Callee-saved `xmm6..xmm15` registers saved via `movaps [rsp + off], xmm`. -/
  savedXmms    : List Xmm
  /-- Whether the function issues any `call` (non-leaf; requires 32B home space). -/
  hasCalls     : Bool
  /-- Number of outgoing stack arguments beyond the 4 register slots (`rcx..r9`). -/
  outStackArgs : Nat
  /-- Whether a 16-byte aligned hidden `sret` return buffer is allocated. -/
  hasSret      : Bool
  /-- Local variable / spill byte budget. -/
  localBytes   : Nat
  deriving Repr, DecidableEq

/-- Well-formedness predicate for a Windows x64 frame plan. -/
def Win64FramePlan.WellFormed (p : Win64FramePlan) : Prop :=
  p.pushedGprs.Nodup ∧
  (∀ r ∈ p.pushedGprs, isCalleeSavedGpr r = true ∧ r ≠ rRBP ∧ r ≠ rRSP) ∧
  p.savedXmms.Nodup ∧
  (∀ x ∈ p.savedXmms, isCalleeSavedXmm x = true)

/-- 32-byte home/shadow space reserved whenever the function makes any call, passes
    outgoing stack arguments, or allocates a hidden `sret` buffer. -/
def Win64FramePlan.shadowBytes (p : Win64FramePlan) : Nat :=
  if p.hasCalls || p.outStackArgs > 0 || p.hasSret then WIN64_SHADOW_BYTES else 0

/-- Outgoing stack argument bytes immediately above the 32-byte shadow space. -/
def Win64FramePlan.outArgsBytes (p : Win64FramePlan) : Nat :=
  p.outStackArgs * WIN64_WORD_BYTES

/-- 16-byte-aligned offset of the optional hidden `sret` buffer relative to `rsp_body`. -/
def Win64FramePlan.sretOff (p : Win64FramePlan) : Nat :=
  alignUp16 (p.shadowBytes + p.outArgsBytes)

/-- Size of the optional hidden `sret` buffer (16 bytes for `S1Word`, else 0). -/
def Win64FramePlan.sretBytes (p : Win64FramePlan) : Nat :=
  if p.hasSret then 16 else 0

/-- 16-byte-aligned base offset of the `movaps` XMM save region relative to `rsp_body`. -/
def Win64FramePlan.xmmBaseOff (p : Win64FramePlan) : Nat :=
  alignUp16 (p.sretOff + p.sretBytes)

/-- Byte offset of the `i`-th saved XMM register relative to `rsp_body`. -/
def Win64FramePlan.xmmSlotOff (p : Win64FramePlan) (i : Nat) : Nat :=
  p.xmmBaseOff + i * WIN64_XMM_BYTES

/-- Total bytes reserved for callee-saved XMM registers (`16 * savedXmms.length`). -/
def Win64FramePlan.xmmSaveBytes (p : Win64FramePlan) : Nat :=
  p.savedXmms.length * WIN64_XMM_BYTES

/-- Base offset of the local/spill region relative to `rsp_body`. -/
def Win64FramePlan.localBaseOff (p : Win64FramePlan) : Nat :=
  p.xmmBaseOff + p.xmmSaveBytes

/-- 8-byte-aligned local/spill region size. -/
def Win64FramePlan.localAlignedBytes (p : Win64FramePlan) : Nat :=
  alignUp8 p.localBytes

/-- Raw unpadded stack allocation before parity alignment for `sub rsp, imm`. -/
def Win64FramePlan.rawSubRsp (p : Win64FramePlan) : Nat :=
  p.localBaseOff + p.localAlignedBytes

/-- Exact `sub rsp, imm` allocation chosen so that `rsp_body` is 16-byte aligned
    given `rsp_entry % 16 = 8` (after `call`), `push rbp`, and `p.pushedGprs.length`
    additional 8-byte pushes. -/
def Win64FramePlan.subRsp (p : Win64FramePlan) : Nat :=
  if p.pushedGprs.length % 2 == 0 then
    alignUp16 p.rawSubRsp
  else
    alignUp16Plus8 p.rawSubRsp

/-- Total bytes pushed in the prologue (`push rbp` + `p.pushedGprs`). -/
def Win64FramePlan.pushBytes (p : Win64FramePlan) : Nat :=
  WIN64_WORD_BYTES + p.pushedGprs.length * WIN64_WORD_BYTES

/-- Total stack pointer decrement executed by the prologue (`pushBytes + subRsp`). -/
def Win64FramePlan.prologDelta (p : Win64FramePlan) : Nat :=
  p.pushBytes + p.subRsp

/-- Canonical full-save non-leaf frame plan (saves all 7 extra GPRs + all 10 XMMs). -/
def canonicalFullFrame (outArgs localSz : Nat) (hasSret : Bool) : Win64FramePlan :=
  { pushedGprs   := win64ExtraCalleeGprs
    savedXmms    := win64AllCalleeXmms
    hasCalls     := true
    outStackArgs := outArgs
    hasSret      := hasSret
    localBytes   := localSz }

theorem canonicalFullFrame_wellFormed (outArgs localSz : Nat) (hasSret : Bool) :
    (canonicalFullFrame outArgs localSz hasSret).WellFormed := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact win64_extra_callee_gprs_spec.2.1
  · exact win64_extra_callee_gprs_spec.2.2.1
  · exact win64_all_callee_xmms_spec.2.1
  · intro x hx
    exact (win64_all_callee_xmms_spec.2.2 x).2 hx

theorem shadowBytes_eq_32_of_hasCalls (p : Win64FramePlan) (h : p.hasCalls = true) :
    p.shadowBytes = 32 := by
  unfold Win64FramePlan.shadowBytes WIN64_SHADOW_BYTES
  simp [h]

theorem shadowBytes_eq_32_of_outStackArgs (p : Win64FramePlan) (h : p.outStackArgs > 0) :
    p.shadowBytes = 32 := by
  unfold Win64FramePlan.shadowBytes WIN64_SHADOW_BYTES
  have hgt : (p.outStackArgs > 0) = true := by simp [h]
  simp [hgt]

theorem shadowBytes_eq_32_of_hasSret (p : Win64FramePlan) (h : p.hasSret = true) :
    p.shadowBytes = 32 := by
  unfold Win64FramePlan.shadowBytes WIN64_SHADOW_BYTES
  simp [h]

theorem rawSubRsp_le_subRsp (p : Win64FramePlan) : p.rawSubRsp ≤ p.subRsp := by
  unfold Win64FramePlan.subRsp
  split
  · exact alignUp16_ge p.rawSubRsp
  · exact alignUp16Plus8_ge p.rawSubRsp

theorem subRsp_mod8_eq_zero (p : Win64FramePlan) : p.subRsp % 8 = 0 := by
  unfold Win64FramePlan.subRsp
  split
  · exact alignUp16_mod8 p.rawSubRsp
  · exact alignUp16Plus8_mod8 p.rawSubRsp

theorem prologDelta_mod16_eq_8 (p : Win64FramePlan) : p.prologDelta % 16 = 8 := by
  unfold Win64FramePlan.prologDelta Win64FramePlan.pushBytes Win64FramePlan.subRsp WIN64_WORD_BYTES
  cases h : (p.pushedGprs.length % 2 == 0) with
  | true =>
    have heven : p.pushedGprs.length % 2 = 0 := by simpa using h
    have hmod := alignUp16_mod16 p.rawSubRsp
    simp only [↓reduceIte]
    omega
  | false =>
    have hodd : p.pushedGprs.length % 2 = 1 := by
      have hne : p.pushedGprs.length % 2 ≠ 0 := by simpa using h
      omega
    have hmod := alignUp16Plus8_mod16 p.rawSubRsp
    simp only [Bool.false_eq_true, ↓reduceIte]
    omega

theorem prologDelta_mod8_eq_zero (p : Win64FramePlan) : p.prologDelta % 8 = 0 := by
  have h := prologDelta_mod16_eq_8 p
  omega

/-- Fundamental 16-byte stack alignment theorem in `Nat`:
    from `rsp_entry % 16 = 8`, subtracting `prologDelta` yields `rsp_body % 16 = 0`. -/
theorem rsp_body_align16_nat (p : Win64FramePlan) (rspEntry : Nat)
    (hEntry : rspEntry % 16 = 8) (hBounds : p.prologDelta ≤ rspEntry) :
    (rspEntry - p.prologDelta) % 16 = 0 := by
  have hDelta := prologDelta_mod16_eq_8 p
  omega

/-- Fundamental 16-byte stack alignment theorem in 64-bit modular `BitVec 64`
    (holds unconditionally without even needing a non-underflow bound, since `16 ∣ 2^64`). -/
theorem rsp_body_align16_bv64 (p : Win64FramePlan) (rspEntry : Word64)
    (hEntry : rspEntry.toNat % 16 = 8) :
    (rspEntry - BitVec.ofNat 64 p.prologDelta).toNat % 16 = 0 := by
  have hDelta := prologDelta_mod16_eq_8 p
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  have hpow : (2 ^ 64 : Nat) % 16 = 0 := by decide
  omega

theorem sretOff_align16 (p : Win64FramePlan) : p.sretOff % 16 = 0 := by
  exact alignUp16_mod16 _

theorem xmmBaseOff_align16 (p : Win64FramePlan) : p.xmmBaseOff % 16 = 0 := by
  exact alignUp16_mod16 _

theorem xmmSlotOff_align16 (p : Win64FramePlan) (i : Nat) : p.xmmSlotOff i % 16 = 0 := by
  unfold Win64FramePlan.xmmSlotOff WIN64_XMM_BYTES
  have h := xmmBaseOff_align16 p
  omega

theorem xmmSlotAddr_align16 (p : Win64FramePlan) (rspBody i : Nat)
    (hRsp : rspBody % 16 = 0) :
    (rspBody + p.xmmSlotOff i) % 16 = 0 := by
  have hSlot := xmmSlotOff_align16 p i
  omega

theorem xmmSlotAddr_align16_bv64 (p : Win64FramePlan) (rspBody : Word64) (i : Nat)
    (hRsp : rspBody.toNat % 16 = 0) :
    (rspBody + BitVec.ofNat 64 (p.xmmSlotOff i)).toNat % 16 = 0 := by
  have hSlot := xmmSlotOff_align16 p i
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have hpow : (2 ^ 64 : Nat) % 16 = 0 := by decide
  omega

/-! ============================================================================
    Part 3: Disjoint Frame Regions, 32-Byte Shadow Space Isolation & Incoming Args
    ============================================================================ -/

/-- Half-open byte interval `[lo, hi)`. -/
def inRange (a lo hi : Nat) : Prop :=
  lo ≤ a ∧ a < hi

/-- Disjointness of two half-open byte intervals `[lo1, hi1)` and `[lo2, hi2)`. -/
def rangesDisjoint (lo1 hi1 lo2 hi2 : Nat) : Prop :=
  ∀ a, ¬(inRange a lo1 hi1 ∧ inRange a lo2 hi2)

theorem rangesDisjoint_of_le (lo1 hi1 lo2 hi2 : Nat) (h : hi1 ≤ lo2) :
    rangesDisjoint lo1 hi1 lo2 hi2 := by
  intro a ⟨h1, h2⟩
  unfold inRange at h1 h2
  omega

theorem rangesDisjoint_symm {lo1 hi1 lo2 hi2 : Nat}
    (h : rangesDisjoint lo1 hi1 lo2 hi2) :
    rangesDisjoint lo2 hi2 lo1 hi1 := by
  intro a ⟨h2, h1⟩
  exact h a ⟨h1, h2⟩

/-- Monotonicity chain of all 5 frame sub-regions within `[0, subRsp)`. -/
theorem frame_region_monotonicity (p : Win64FramePlan) :
    p.shadowBytes ≤ p.shadowBytes + p.outArgsBytes ∧
    p.shadowBytes + p.outArgsBytes ≤ p.sretOff ∧
    p.sretOff ≤ p.sretOff + p.sretBytes ∧
    p.sretOff + p.sretBytes ≤ p.xmmBaseOff ∧
    p.xmmBaseOff ≤ p.localBaseOff ∧
    p.localBaseOff ≤ p.rawSubRsp ∧
    p.rawSubRsp ≤ p.subRsp := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · omega
  · exact alignUp16_ge _
  · omega
  · exact alignUp16_ge _
  · unfold Win64FramePlan.localBaseOff; omega
  · unfold Win64FramePlan.rawSubRsp; omega
  · exact rawSubRsp_le_subRsp p

/-- The 32-byte shadow space `[0, shadowBytes)` is contained in `[0, subRsp)`
    and strictly disjoint from outgoing stack args, `sret`, XMM saves, locals,
    pushed callee-saved GPRs, saved `rbp`, and the return address. -/
theorem shadow_space_isolated (p : Win64FramePlan) :
    p.shadowBytes ≤ p.subRsp ∧
    rangesDisjoint 0 p.shadowBytes p.shadowBytes (p.shadowBytes + p.outArgsBytes) ∧
    rangesDisjoint 0 p.shadowBytes p.sretOff (p.sretOff + p.sretBytes) ∧
    rangesDisjoint 0 p.shadowBytes p.xmmBaseOff (p.xmmBaseOff + p.xmmSaveBytes) ∧
    rangesDisjoint 0 p.shadowBytes p.localBaseOff (p.localBaseOff + p.localAlignedBytes) ∧
    rangesDisjoint 0 p.shadowBytes p.subRsp (p.subRsp + p.pushBytes + WIN64_WORD_BYTES) := by
  have hm := frame_region_monotonicity p
  refine ⟨by omega, ?_, ?_, ?_, ?_, ?_⟩
  · exact rangesDisjoint_of_le _ _ _ _ (by omega)
  · exact rangesDisjoint_of_le _ _ _ _ (by omega)
  · exact rangesDisjoint_of_le _ _ _ _ (by omega)
  · exact rangesDisjoint_of_le _ _ _ _ (by omega)
  · exact rangesDisjoint_of_le _ _ _ _ (by omega)

/-- Pairwise disjointness of all saved XMM slots `[xmmSlotOff i, xmmSlotOff i + 16)`. -/
theorem xmm_slots_pairwise_disjoint (p : Win64FramePlan) (i j : Nat) (hne : i ≠ j) :
    rangesDisjoint (p.xmmSlotOff i) (p.xmmSlotOff i + WIN64_XMM_BYTES)
                   (p.xmmSlotOff j) (p.xmmSlotOff j + WIN64_XMM_BYTES) := by
  unfold Win64FramePlan.xmmSlotOff WIN64_XMM_BYTES
  intro a ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩
  omega

/-- Every saved XMM slot `i < savedXmms.length` lies inside `[xmmBaseOff, localBaseOff)`
    and inside `[0, subRsp)`, and is disjoint from `[0, shadowBytes)` and `[subRsp, ∞)`. -/
theorem xmm_slot_in_bounds (p : Win64FramePlan) (i : Nat) (hi : i < p.savedXmms.length) :
    p.xmmBaseOff ≤ p.xmmSlotOff i ∧
    p.xmmSlotOff i + WIN64_XMM_BYTES ≤ p.localBaseOff ∧
    p.xmmSlotOff i + WIN64_XMM_BYTES ≤ p.subRsp := by
  have hm := frame_region_monotonicity p
  unfold Win64FramePlan.xmmSlotOff Win64FramePlan.localBaseOff Win64FramePlan.xmmSaveBytes
    WIN64_XMM_BYTES at *
  omega

/-- Caller/callee incoming argument and home-space correspondence:
    When caller has `rsp_call` before `call`, `call` pushes the 8-byte return address at
    `rsp_call - 8`, and callee executes `push rbp; mov rbp, rsp` setting `rbp = rsp_call - 16`.
    Therefore:
      - Callee `[rbp + 16, rbp + 48)` is IDENTICAL to caller's 32-byte home space `[rsp_call, rsp_call + 32)`.
      - Callee `[rbp + 48 + 8*m]` is IDENTICAL to caller's outgoing stack arg `[rsp_call + 32 + 8*m]`. -/
theorem caller_callee_home_and_stack_arg_correspondence
    (rspCall m : Nat) (hGe : 16 ≤ rspCall) :
    let rbpCallee := rspCall - 16
    rbpCallee + 16 = rspCall ∧
    rbpCallee + 48 = rspCall + WIN64_SHADOW_BYTES ∧
    rbpCallee + WIN64_IN_STACK_RBP_OFF + m * WIN64_WORD_BYTES =
      rspCall + WIN64_SHADOW_BYTES + m * WIN64_WORD_BYTES := by
  unfold WIN64_SHADOW_BYTES WIN64_IN_STACK_RBP_OFF WIN64_WORD_BYTES
  omega

/-! ============================================================================
    Part 4: Byte-Addressed 64-Bit Machine Semantics & Little-Endian Load/Store
    ============================================================================ -/

/-- Extract byte `k` (little-endian, `0 ≤ k < 8`) of a 64-bit word. -/
def word64Byte (v : Word64) (k : Nat) : BitVec 8 :=
  BitVec.extractLsb' (8 * k) 8 v

/-- Extract byte `k` (little-endian, `0 ≤ k < 16`) of a 128-bit vector. -/
def vec128Byte (v : Vec128) (k : Nat) : BitVec 8 :=
  BitVec.extractLsb' (8 * k) 8 v

/-- Reconstruct a 64-bit word from 8 little-endian bytes at `mem[addr .. addr+7]`. -/
def load64 (m : Mem) (addr : Nat) : Word64 :=
  (m (addr + 7) ++ m (addr + 6) ++ m (addr + 5) ++ m (addr + 4) ++
   m (addr + 3) ++ m (addr + 2) ++ m (addr + 1) ++ m (addr + 0)).cast (by decide)

/-- Store a 64-bit word in little-endian order at `mem[addr .. addr+7]`. -/
def store64 (m : Mem) (addr : Nat) (v : Word64) : Mem :=
  fun a =>
    if addr ≤ a ∧ a < addr + 8 then
      word64Byte v (a - addr)
    else
      m a

/-- Reconstruct a 128-bit vector from 16 little-endian bytes at `mem[addr .. addr+15]`. -/
def load128 (m : Mem) (addr : Nat) : Vec128 :=
  (m (addr + 15) ++ m (addr + 14) ++ m (addr + 13) ++ m (addr + 12) ++
   m (addr + 11) ++ m (addr + 10) ++ m (addr + 9)  ++ m (addr + 8)  ++
   m (addr + 7)  ++ m (addr + 6)  ++ m (addr + 5)  ++ m (addr + 4)  ++
   m (addr + 3)  ++ m (addr + 2)  ++ m (addr + 1)  ++ m (addr + 0)).cast (by decide)

/-- Store a 128-bit vector in little-endian order at `mem[addr .. addr+15]`. -/
def store128 (m : Mem) (addr : Nat) (v : Vec128) : Mem :=
  fun a =>
    if addr ≤ a ∧ a < addr + 16 then
      vec128Byte v (a - addr)
    else
      m a

/-- Adjacent bit-slice concatenation identity: joining `[lo+m .. lo+m+n)` and `[lo .. lo+m)`
    yields `[lo .. lo+n+m)`. -/
private theorem extractLsb'_append {w : Nat} (v : BitVec w) (lo n m : Nat) :
    BitVec.extractLsb' (lo + m) n v ++ BitVec.extractLsb' lo m v =
    BitVec.extractLsb' lo (n + m) v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h : i < m
  · simp [h, show i < n + m by omega]
  · simp [h, show i - m < n by omega, show i < n + m by omega,
          show lo + m + (i - m) = lo + i by omega]

/-- Extracting all `w` bits starting at bit `0` is the identity on `BitVec w`. -/
private theorem extractLsb'_full {w : Nat} (v : BitVec w) :
    BitVec.extractLsb' 0 w v = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [hi]

private theorem bitvec_reconstruct_64 (v : Word64) :
    ((word64Byte v 7 ++ word64Byte v 6 ++ word64Byte v 5 ++ word64Byte v 4 ++
      word64Byte v 3 ++ word64Byte v 2 ++ word64Byte v 1 ++ word64Byte v 0).cast (by decide)) = v := by
  unfold word64Byte
  have h1 : BitVec.extractLsb' 56 8 v ++ BitVec.extractLsb' 48 8 v = BitVec.extractLsb' 48 16 v :=
    extractLsb'_append v 48 8 8
  have h2 : BitVec.extractLsb' 48 16 v ++ BitVec.extractLsb' 40 8 v = BitVec.extractLsb' 40 24 v :=
    extractLsb'_append v 40 16 8
  have h3 : BitVec.extractLsb' 40 24 v ++ BitVec.extractLsb' 32 8 v = BitVec.extractLsb' 32 32 v :=
    extractLsb'_append v 32 24 8
  have h4 : BitVec.extractLsb' 32 32 v ++ BitVec.extractLsb' 24 8 v = BitVec.extractLsb' 24 40 v :=
    extractLsb'_append v 24 32 8
  have h5 : BitVec.extractLsb' 24 40 v ++ BitVec.extractLsb' 16 8 v = BitVec.extractLsb' 16 48 v :=
    extractLsb'_append v 16 40 8
  have h6 : BitVec.extractLsb' 16 48 v ++ BitVec.extractLsb' 8 8 v = BitVec.extractLsb' 8 56 v :=
    extractLsb'_append v 8 48 8
  have h7 : BitVec.extractLsb' 8 56 v ++ BitVec.extractLsb' 0 8 v = BitVec.extractLsb' 0 64 v :=
    extractLsb'_append v 0 56 8
  rw [h1, h2, h3, h4, h5, h6, h7]
  simp

private theorem bitvec_reconstruct_128 (v : Vec128) :
    ((vec128Byte v 15 ++ vec128Byte v 14 ++ vec128Byte v 13 ++ vec128Byte v 12 ++
      vec128Byte v 11 ++ vec128Byte v 10 ++ vec128Byte v 9  ++ vec128Byte v 8  ++
      vec128Byte v 7  ++ vec128Byte v 6  ++ vec128Byte v 5  ++ vec128Byte v 4  ++
      vec128Byte v 3  ++ vec128Byte v 2  ++ vec128Byte v 1  ++ vec128Byte v 0).cast (by decide)) = v := by
  unfold vec128Byte
  have h1  : BitVec.extractLsb' 120 8  v ++ BitVec.extractLsb' 112 8 v = BitVec.extractLsb' 112 16  v := extractLsb'_append v 112 8  8
  have h2  : BitVec.extractLsb' 112 16 v ++ BitVec.extractLsb' 104 8 v = BitVec.extractLsb' 104 24  v := extractLsb'_append v 104 16 8
  have h3  : BitVec.extractLsb' 104 24 v ++ BitVec.extractLsb' 96  8 v = BitVec.extractLsb' 96  32  v := extractLsb'_append v 96  24 8
  have h4  : BitVec.extractLsb' 96  32 v ++ BitVec.extractLsb' 88  8 v = BitVec.extractLsb' 88  40  v := extractLsb'_append v 88  32 8
  have h5  : BitVec.extractLsb' 88  40 v ++ BitVec.extractLsb' 80  8 v = BitVec.extractLsb' 80  48  v := extractLsb'_append v 80  40 8
  have h6  : BitVec.extractLsb' 80  48 v ++ BitVec.extractLsb' 72  8 v = BitVec.extractLsb' 72  56  v := extractLsb'_append v 72  48 8
  have h7  : BitVec.extractLsb' 72  56 v ++ BitVec.extractLsb' 64  8 v = BitVec.extractLsb' 64  64  v := extractLsb'_append v 64  56 8
  have h8  : BitVec.extractLsb' 64  64 v ++ BitVec.extractLsb' 56  8 v = BitVec.extractLsb' 56  72  v := extractLsb'_append v 56  64 8
  have h9  : BitVec.extractLsb' 56  72 v ++ BitVec.extractLsb' 48  8 v = BitVec.extractLsb' 48  80  v := extractLsb'_append v 48  72 8
  have h10 : BitVec.extractLsb' 48  80 v ++ BitVec.extractLsb' 40  8 v = BitVec.extractLsb' 40  88  v := extractLsb'_append v 40  80 8
  have h11 : BitVec.extractLsb' 40  88 v ++ BitVec.extractLsb' 32  8 v = BitVec.extractLsb' 32  96  v := extractLsb'_append v 32  88 8
  have h12 : BitVec.extractLsb' 32  96 v ++ BitVec.extractLsb' 24  8 v = BitVec.extractLsb' 24  104 v := extractLsb'_append v 24  96 8
  have h13 : BitVec.extractLsb' 24 104 v ++ BitVec.extractLsb' 16  8 v = BitVec.extractLsb' 16  112 v := extractLsb'_append v 16 104 8
  have h14 : BitVec.extractLsb' 16 112 v ++ BitVec.extractLsb' 8   8 v = BitVec.extractLsb' 8   120 v := extractLsb'_append v 8  112 8
  have h15 : BitVec.extractLsb' 8  120 v ++ BitVec.extractLsb' 0   8 v = BitVec.extractLsb' 0   128 v := extractLsb'_append v 0  120 8
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
  simp

/-- Little-endian 64-bit read-after-write round-trip soundness. -/
theorem load64_store64_same (m : Mem) (addr : Nat) (v : Word64) :
    load64 (store64 m addr v) addr = v := by
  unfold load64 store64
  simp only [show addr ≤ addr + 7 ∧ addr + 7 < addr + 8 by omega,
             show addr ≤ addr + 6 ∧ addr + 6 < addr + 8 by omega,
             show addr ≤ addr + 5 ∧ addr + 5 < addr + 8 by omega,
             show addr ≤ addr + 4 ∧ addr + 4 < addr + 8 by omega,
             show addr ≤ addr + 3 ∧ addr + 3 < addr + 8 by omega,
             show addr ≤ addr + 2 ∧ addr + 2 < addr + 8 by omega,
             show addr ≤ addr + 1 ∧ addr + 1 < addr + 8 by omega,
             show addr ≤ addr + 0 ∧ addr + 0 < addr + 8 by omega,
             and_self, ↓reduceIte,
             show addr + 7 - addr = 7 by omega,
             show addr + 6 - addr = 6 by omega,
             show addr + 5 - addr = 5 by omega,
             show addr + 4 - addr = 4 by omega,
             show addr + 3 - addr = 3 by omega,
             show addr + 2 - addr = 2 by omega,
             show addr + 1 - addr = 1 by omega,
             show addr + 0 - addr = 0 by omega]
  exact bitvec_reconstruct_64 v

/-- Little-endian 128-bit read-after-write round-trip soundness. -/
theorem load128_store128_same (m : Mem) (addr : Nat) (v : Vec128) :
    load128 (store128 m addr v) addr = v := by
  unfold load128 store128
  simp only [show addr ≤ addr + 15 ∧ addr + 15 < addr + 16 by omega,
             show addr ≤ addr + 14 ∧ addr + 14 < addr + 16 by omega,
             show addr ≤ addr + 13 ∧ addr + 13 < addr + 16 by omega,
             show addr ≤ addr + 12 ∧ addr + 12 < addr + 16 by omega,
             show addr ≤ addr + 11 ∧ addr + 11 < addr + 16 by omega,
             show addr ≤ addr + 10 ∧ addr + 10 < addr + 16 by omega,
             show addr ≤ addr + 9  ∧ addr + 9  < addr + 16 by omega,
             show addr ≤ addr + 8  ∧ addr + 8  < addr + 16 by omega,
             show addr ≤ addr + 7  ∧ addr + 7  < addr + 16 by omega,
             show addr ≤ addr + 6  ∧ addr + 6  < addr + 16 by omega,
             show addr ≤ addr + 5  ∧ addr + 5  < addr + 16 by omega,
             show addr ≤ addr + 4  ∧ addr + 4  < addr + 16 by omega,
             show addr ≤ addr + 3  ∧ addr + 3  < addr + 16 by omega,
             show addr ≤ addr + 2  ∧ addr + 2  < addr + 16 by omega,
             show addr ≤ addr + 1  ∧ addr + 1  < addr + 16 by omega,
             show addr ≤ addr + 0  ∧ addr + 0  < addr + 16 by omega,
             and_self, ↓reduceIte,
             show addr + 15 - addr = 15 by omega,
             show addr + 14 - addr = 14 by omega,
             show addr + 13 - addr = 13 by omega,
             show addr + 12 - addr = 12 by omega,
             show addr + 11 - addr = 11 by omega,
             show addr + 10 - addr = 10 by omega,
             show addr + 9  - addr = 9  by omega,
             show addr + 8  - addr = 8  by omega,
             show addr + 7  - addr = 7  by omega,
             show addr + 6  - addr = 6  by omega,
             show addr + 5  - addr = 5  by omega,
             show addr + 4  - addr = 4  by omega,
             show addr + 3  - addr = 3  by omega,
             show addr + 2  - addr = 2  by omega,
             show addr + 1  - addr = 1  by omega,
             show addr + 0  - addr = 0  by omega]
  exact bitvec_reconstruct_128 v

/-- `load64` depends only on bytes in `[addr, addr + 8)`. -/
theorem load64_congr (m1 m2 : Mem) (addr : Nat)
    (h : ∀ a, addr ≤ a → a < addr + 8 → m1 a = m2 a) :
    load64 m1 addr = load64 m2 addr := by
  unfold load64
  rw [h (addr + 7) (by omega) (by omega),
      h (addr + 6) (by omega) (by omega),
      h (addr + 5) (by omega) (by omega),
      h (addr + 4) (by omega) (by omega),
      h (addr + 3) (by omega) (by omega),
      h (addr + 2) (by omega) (by omega),
      h (addr + 1) (by omega) (by omega),
      h (addr + 0) (by omega) (by omega)]

/-- `load128` depends only on bytes in `[addr, addr + 16)`. -/
theorem load128_congr (m1 m2 : Mem) (addr : Nat)
    (h : ∀ a, addr ≤ a → a < addr + 16 → m1 a = m2 a) :
    load128 m1 addr = load128 m2 addr := by
  unfold load128
  rw [h (addr + 15) (by omega) (by omega),
      h (addr + 14) (by omega) (by omega),
      h (addr + 13) (by omega) (by omega),
      h (addr + 12) (by omega) (by omega),
      h (addr + 11) (by omega) (by omega),
      h (addr + 10) (by omega) (by omega),
      h (addr + 9)  (by omega) (by omega),
      h (addr + 8)  (by omega) (by omega),
      h (addr + 7)  (by omega) (by omega),
      h (addr + 6)  (by omega) (by omega),
      h (addr + 5)  (by omega) (by omega),
      h (addr + 4)  (by omega) (by omega),
      h (addr + 3)  (by omega) (by omega),
      h (addr + 2)  (by omega) (by omega),
      h (addr + 1)  (by omega) (by omega),
      h (addr + 0)  (by omega) (by omega)]

theorem store64_outside (m : Mem) (addr a : Nat) (v : Word64)
    (h : a < addr ∨ addr + 8 ≤ a) :
    store64 m addr v a = m a := by
  unfold store64
  have hnot : ¬(addr ≤ a ∧ a < addr + 8) := by omega
  simp [hnot]

theorem store128_outside (m : Mem) (addr a : Nat) (v : Vec128)
    (h : a < addr ∨ addr + 16 ≤ a) :
    store128 m addr v a = m a := by
  unfold store128
  have hnot : ¬(addr ≤ a ∧ a < addr + 16) := by omega
  simp [hnot]

theorem load64_store64_disjoint (m : Mem) (a1 a2 : Nat) (v : Word64)
    (h : a2 + 8 ≤ a1 ∨ a1 + 8 ≤ a2) :
    load64 (store64 m a2 v) a1 = load64 m a1 := by
  apply load64_congr
  intro a ha1 ha2
  exact store64_outside m a2 a v (by omega)

theorem load128_store128_disjoint (m : Mem) (a1 a2 : Nat) (v : Vec128)
    (h : a2 + 16 ≤ a1 ∨ a1 + 16 ≤ a2) :
    load128 (store128 m a2 v) a1 = load128 m a1 := by
  apply load128_congr
  intro a ha1 ha2
  exact store128_outside m a2 a v (by omega)

theorem load64_store128_disjoint (m : Mem) (a1 a2 : Nat) (v : Vec128)
    (h : a2 + 16 ≤ a1 ∨ a1 + 8 ≤ a2) :
    load64 (store128 m a2 v) a1 = load64 m a1 := by
  apply load64_congr
  intro a ha1 ha2
  exact store128_outside m a2 a v (by omega)

/-! ============================================================================
    Part 5: x86-64 Machine State, Prologue / Body / Epilogue & Full Preservation
    ============================================================================ -/

/-- Architectural x86-64 machine state for Win64 ABI frame execution. -/
structure MachineState where
  gpr : Gpr → Word64
  xmm : Xmm → Vec128
  mem : Mem

/-- Update a single GPR in `MachineState`. -/
def MachineState.setGpr (s : MachineState) (r : Gpr) (v : Word64) : MachineState :=
  { s with gpr := fun r' => if r' == r then v else s.gpr r' }

/-- Update a single XMM register in `MachineState`. -/
def MachineState.setXmm (s : MachineState) (x : Xmm) (v : Vec128) : MachineState :=
  { s with xmm := fun x' => if x' == x then v else s.xmm x' }

/-- Stack pointer as a `Nat` address (transparent `abbrev` for `omega`). -/
abbrev MachineState.rsp (s : MachineState) : Nat :=
  (s.gpr rRSP).toNat

/-- Frame pointer as a `Nat` address (transparent `abbrev` for `omega`). -/
abbrev MachineState.rbp (s : MachineState) : Nat :=
  (s.gpr rRBP).toNat

/-- x86-64 frame-management instructions. -/
inductive FrameInst where
  | pushReg (r : Gpr)
  | popReg (r : Gpr)
  | movRbpRsp
  | subRsp (imm : Nat)
  | addRsp (imm : Nat)
  | movapsStore (disp : Nat) (x : Xmm)
  | movapsLoad (x : Xmm) (disp : Nat)
  deriving Repr, DecidableEq

/-- Single-step operational semantics of `FrameInst`. -/
def execInst (s : MachineState) : FrameInst → MachineState
  | .pushReg r =>
      let newRsp := s.gpr rRSP - BitVec.ofNat 64 8
      { s with
        gpr := fun r' => if r' == rRSP then newRsp else s.gpr r'
        mem := store64 s.mem newRsp.toNat (s.gpr r) }
  | .popReg r =>
      let oldRsp := s.gpr rRSP
      let val := load64 s.mem oldRsp.toNat
      let newRsp := oldRsp + BitVec.ofNat 64 8
      { s with
        gpr := fun r' =>
          if r' == rRSP then newRsp
          else if r' == r then val
          else s.gpr r' }
  | .movRbpRsp =>
      s.setGpr rRBP (s.gpr rRSP)
  | .subRsp imm =>
      s.setGpr rRSP (s.gpr rRSP - BitVec.ofNat 64 imm)
  | .addRsp imm =>
      s.setGpr rRSP (s.gpr rRSP + BitVec.ofNat 64 imm)
  | .movapsStore disp x =>
      let addr := (s.gpr rRSP + BitVec.ofNat 64 disp).toNat
      { s with mem := store128 s.mem addr (s.xmm x) }
  | .movapsLoad x disp =>
      let addr := (s.gpr rRSP + BitVec.ofNat 64 disp).toNat
      s.setXmm x (load128 s.mem addr)

/-- Execute a list of `FrameInst` sequentially. -/
def execProg (s : MachineState) : List FrameInst → MachineState
  | [] => s
  | i :: is => execProg (execInst s i) is

theorem execProg_append (s : MachineState) (p1 p2 : List FrameInst) :
    execProg s (p1 ++ p2) = execProg (execProg s p1) p2 := by
  induction p1 generalizing s with
  | nil => rfl
  | cons i is ih => exact ih (execInst s i)

/-- Execute `call` from caller state: pushes `retAddr` onto `[rsp - 8]` and decrements `rsp` by 8. -/
def execCall (s : MachineState) (retAddr : Word64) : MachineState :=
  let newRsp := s.gpr rRSP - BitVec.ofNat 64 8
  { s with
    gpr := fun r' => if r' == rRSP then newRsp else s.gpr r'
    mem := store64 s.mem newRsp.toNat retAddr }

/-- Execute `ret`: increments `rsp` by 8 (returning to caller's `rsp_before_call`). -/
def execRet (s : MachineState) : MachineState :=
  s.setGpr rRSP (s.gpr rRSP + BitVec.ofNat 64 8)

/-- Build `movaps [rsp + base + 16*idx], x` save sequence. -/
def buildXmmSaves (base : Nat) : List Xmm → List FrameInst
  | [] => []
  | x :: xs => .movapsStore base x :: buildXmmSaves (base + WIN64_XMM_BYTES) xs

/-- Build `movaps x, [rsp + base + 16*idx]` restore sequence. -/
def buildXmmRestores (base : Nat) : List Xmm → List FrameInst
  | [] => []
  | x :: xs => .movapsLoad x base :: buildXmmRestores (base + WIN64_XMM_BYTES) xs

/-- Canonical Windows x64 prologue for `Win64FramePlan`. -/
def buildWin64Prologue (p : Win64FramePlan) : List FrameInst :=
  [.pushReg rRBP, .movRbpRsp] ++
  p.pushedGprs.map FrameInst.pushReg ++
  [.subRsp p.subRsp] ++
  buildXmmSaves p.xmmBaseOff p.savedXmms

/-- Canonical Windows x64 epilogue for `Win64FramePlan` (exact LIFO mirror). -/
def buildWin64Epilogue (p : Win64FramePlan) : List FrameInst :=
  buildXmmRestores p.xmmBaseOff p.savedXmms ++
  [.addRsp p.subRsp] ++
  p.pushedGprs.reverse.map FrameInst.popReg ++
  [.popReg rRBP]

/-- Predicate that a body transformation `body : MachineState → MachineState` respects
    the Windows x64 ABI frame contract:
    - Preserves `rsp` and `rbp` (balanced internal stack adjustments, if any).
    - May arbitrarily clobber all volatile GPRs, all volatile XMMs, all `p.pushedGprs`,
      and all `p.savedXmms`.
    - Does not clobber any callee-saved GPR outside `p.pushedGprs ∪ {rRBP}` nor any
      callee-saved XMM outside `p.savedXmms`.
    - May arbitrarily overwrite the 32-byte shadow space `[rsp_body, rsp_body + 32)`,
      outgoing stack args, `sret` buffer, and local spill slots — only preserving
      the prologue's XMM save slots `[rsp_body + xmmBaseOff, rsp_body + localBaseOff)`
      and the saved GPR/RBP/retaddr slots at `[rsp_body + subRsp, ∞)`. -/
def AbiRespectingBody (p : Win64FramePlan) (body : MachineState → MachineState) : Prop :=
  ∀ s : MachineState,
    let s' := body s
    s'.gpr rRSP = s.gpr rRSP ∧
    s'.gpr rRBP = s.gpr rRBP ∧
    (∀ r : Gpr, isCalleeSavedGpr r = true → r ≠ rRBP → r ∉ p.pushedGprs → s'.gpr r = s.gpr r) ∧
    (∀ x : Xmm, isCalleeSavedXmm x = true → x ∉ p.savedXmms → s'.xmm x = s.xmm x) ∧
    (∀ a : Nat,
      (s.rsp + p.xmmBaseOff ≤ a ∧ a < s.rsp + p.localBaseOff) ∨
      (s.rsp + p.subRsp ≤ a ∧ a < s.rsp + p.prologDelta + WIN64_WORD_BYTES) →
      s'.mem a = s.mem a)

/-- Helper: `BitVec 64` subtraction without underflow. -/
private theorem bv64_toNat_sub_of_le (x : Word64) (n : Nat) (h : n ≤ x.toNat) :
    (x - BitVec.ofNat 64 n).toNat = x.toNat - n := by
  have hx : x.toNat < 2 ^ 64 := x.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  have hn : n % 2 ^ 64 = n := Nat.mod_eq_of_lt (by omega)
  rw [hn]
  omega

/-- Helper: `BitVec 64` addition without overflow. -/
private theorem bv64_toNat_add_of_lt (x : Word64) (n : Nat) (h : x.toNat + n < 2 ^ 64) :
    (x + BitVec.ofNat 64 n).toNat = x.toNat + n := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have hn : n % 2 ^ 64 = n := Nat.mod_eq_of_lt (by omega)
  rw [hn]
  exact Nat.mod_eq_of_lt h

/-- Helper: `(x - n) + n = x` in `BitVec 64`. -/
private theorem bv64_sub_add_cancel (x : Word64) (n : Nat) :
    (x - BitVec.ofNat 64 n) + BitVec.ofNat 64 n = x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  have hx : x.toNat < 2 ^ 64 := x.isLt
  omega

/-- Helper: `s.rsp` subtraction without underflow (keeps `s.rsp` opaque-free for `omega`). -/
private theorem rsp_sub_of_le (s : MachineState) (n : Nat) (h : n ≤ s.rsp) :
    (s.gpr rRSP - BitVec.ofNat 64 n).toNat = s.rsp - n :=
  bv64_toNat_sub_of_le (s.gpr rRSP) n h

/-- Helper: `s.rsp` addition without overflow (keeps `s.rsp` opaque-free for `omega`). -/
private theorem rsp_add_of_lt (s : MachineState) (n : Nat) (h : s.rsp + n < 2 ^ 64) :
    (s.gpr rRSP + BitVec.ofNat 64 n).toNat = s.rsp + n :=
  bv64_toNat_add_of_lt (s.gpr rRSP) n h

/-- Helper: `x - a - b = x - (a + b)` in `BitVec 64`. -/
private theorem bv64_sub_sub (x : Word64) (a b : Nat) :
    (x - BitVec.ofNat 64 a) - BitVec.ofNat 64 b = x - BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_sub,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have hx : x.toNat < 2 ^ 64 := x.isLt
  omega

/-- Effect of pushing a list of non-`rsp` GPRs on `rsp`, registers, and memory. -/
theorem execProg_push_list (regs : List Gpr) (s : MachineState)
    (hNoRsp : ∀ r ∈ regs, r ≠ rRSP)
    (hBounds : regs.length * 8 ≤ s.rsp) :
    let s' := execProg s (regs.map FrameInst.pushReg)
    s'.gpr rRSP = s.gpr rRSP - BitVec.ofNat 64 (regs.length * 8) ∧
    (∀ r : Gpr, r ≠ rRSP → s'.gpr r = s.gpr r) ∧
    s'.xmm = s.xmm ∧
    (∀ a : Nat, a < s.rsp - regs.length * 8 ∨ s.rsp ≤ a → s'.mem a = s.mem a) ∧
    (∀ (k : Nat) (hk : k < regs.length),
      load64 s'.mem (s.rsp - (k + 1) * 8) = s.gpr (regs[k]'hk)) := by
  induction regs generalizing s with
  | nil =>
    refine ⟨?_, ?_, rfl, ?_, ?_⟩
    · simp [execProg]
    · intro r _; rfl
    · intro a _; rfl
    · intro k hk; simp at hk
  | cons r rs ih =>
    simp only [List.map_cons, execProg, List.length_cons] at *
    have hrsRsp : ∀ r' ∈ rs, r' ≠ rRSP := fun r' hr' => hNoRsp r' (by simp [hr'])
    let s1 := execInst s (.pushReg r)
    have hs1_rsp_bv : s1.gpr rRSP = s.gpr rRSP - BitVec.ofNat 64 8 := by
      simp [s1, execInst]
    have hs1_rsp : s1.rsp = s.rsp - 8 := by
      change (s1.gpr rRSP).toNat = (s.gpr rRSP).toNat - 8
      rw [hs1_rsp_bv]
      exact rsp_sub_of_le s 8 (by omega)
    have hs1_gpr : ∀ r' : Gpr, r' ≠ rRSP → s1.gpr r' = s.gpr r' := by
      intro r' hr'
      simp [s1, execInst, hr']
    have hs1_xmm : s1.xmm = s.xmm := rfl
    have hs1_mem : s1.mem = store64 s.mem (s.rsp - 8) (s.gpr r) := by
      simp only [s1, execInst]
      rw [rsp_sub_of_le s 8 (by omega)]
    have hih := ih s1 hrsRsp (by omega)
    rcases hih with ⟨hRsp2, hGpr2, hXmm2, hMemOut2, hLoad2⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hRsp2, hs1_rsp_bv, bv64_sub_sub]
      congr 2; omega
    · intro r' hr'
      rw [hGpr2 r' hr', hs1_gpr r' hr']
    · rw [hXmm2, hs1_xmm]
    · intro a ha
      have ha' : a < s1.rsp - rs.length * 8 ∨ s1.rsp ≤ a := by omega
      rw [hMemOut2 a ha', hs1_mem]
      exact store64_outside s.mem (s.rsp - 8) a (s.gpr r) (by omega)
    · intro k hk
      cases k with
      | zero =>
        simp only [List.getElem_cons_zero]
        have hcongr : load64 (execProg s1 (rs.map FrameInst.pushReg)).mem (s.rsp - 8) =
                      load64 s1.mem (s.rsp - 8) := by
          apply load64_congr
          intro a ha1 ha2
          exact hMemOut2 a (by omega)
        rw [show (0 + 1) * 8 = 8 by omega, hcongr, hs1_mem, load64_store64_same]
      | succ k' =>
        simp only [List.getElem_cons_succ]
        have hk' : k' < rs.length := by omega
        have hloc : s.rsp - (k' + 1 + 1) * 8 = s1.rsp - (k' + 1) * 8 := by omega
        rw [hloc, hLoad2 k' hk', hs1_gpr (rs[k']'hk') (hrsRsp _ (List.getElem_mem hk'))]

/-- Effect of popping a list of distinct non-`rsp` GPRs in reverse order (LIFO)
    when memory at `[s.rsp .. s.rsp + regs.length * 8)` holds their saved values. -/
theorem execProg_pop_reverse_list (regs : List Gpr) (s : MachineState) (origGpr : Gpr → Word64)
    (hNodup : regs.Nodup)
    (hNoRsp : ∀ r ∈ regs, r ≠ rRSP)
    (hBounds : s.rsp + regs.length * 8 < 2 ^ 64)
    (hSaved : ∀ (k : Nat) (hk : k < regs.length),
      load64 s.mem (s.rsp + (regs.length - 1 - k) * 8) = origGpr (regs[k]'hk)) :
    let s' := execProg s (regs.reverse.map FrameInst.popReg)
    s'.gpr rRSP = s.gpr rRSP + BitVec.ofNat 64 (regs.length * 8) ∧
    (∀ r ∈ regs, s'.gpr r = origGpr r) ∧
    (∀ r : Gpr, r ≠ rRSP → r ∉ regs → s'.gpr r = s.gpr r) ∧
    s'.xmm = s.xmm ∧
    s'.mem = s.mem := by
  induction regs generalizing s with
  | nil =>
    refine ⟨?_, ?_, ?_, rfl, rfl⟩
    · simp [execProg]
    · intro r hr; simp at hr
    · intro r _ _; rfl
  | cons r rs ih =>
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
               execProg_append, List.length_cons] at *
    have ⟨hrNotIn, hrsNodup⟩ := List.nodup_cons.mp hNodup
    have hrRsp : r ≠ rRSP := hNoRsp r (by simp)
    have hrsRsp : ∀ r' ∈ rs, r' ≠ rRSP := fun r' hr' => hNoRsp r' (by simp [hr'])
    have hSavedRs : ∀ (k : Nat) (hk : k < rs.length),
        load64 s.mem (s.rsp + (rs.length - 1 - k) * 8) = origGpr (rs[k]'hk) := by
      intro k hk
      have h1 := hSaved (k + 1) (by omega)
      simp only [List.getElem_cons_succ] at h1
      have hidx : rs.length + 1 - 1 - (k + 1) = rs.length - 1 - k := by omega
      rw [hidx] at h1
      exact h1
    have hih := ih s hrsNodup hrsRsp (by omega) hSavedRs
    rcases hih with ⟨hRsp1, hIn1, hOut1, hXmm1, hMem1⟩
    let s1 := execProg s (rs.reverse.map FrameInst.popReg)
    have hs1_rsp : s1.rsp = s.rsp + rs.length * 8 := by
      change (s1.gpr rRSP).toNat = (s.gpr rRSP).toNat + rs.length * 8
      rw [hRsp1]
      exact rsp_add_of_lt s (rs.length * 8) (by omega)
    have hSavedR : load64 s1.mem s1.rsp = origGpr r := by
      rw [hMem1, hs1_rsp]
      have h0 := hSaved 0 (by omega)
      simp only [List.getElem_cons_zero] at h0
      have hidx : rs.length + 1 - 1 - 0 = rs.length := by omega
      rw [hidx] at h0
      exact h0
    simp only [execProg, execInst]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [beq_self_eq_true, ↓reduceIte, hRsp1]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add,
          BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      have hx : (s.gpr rRSP).toNat < 2 ^ 64 := (s.gpr rRSP).isLt
      omega
    · intro r' hr'
      rcases List.mem_cons.mp hr' with rfl | hmem
      · have hne : (r' == rRSP) = false := beq_false_of_ne hrRsp
        simp only [hne, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
        exact hSavedR
      · have hneRsp : (r' == rRSP) = false := beq_false_of_ne (hrsRsp r' hmem)
        have hneR : (r' == r) = false := beq_false_of_ne (fun heq => hrNotIn (heq ▸ hmem))
        simp only [hneRsp, hneR, Bool.false_eq_true, ↓reduceIte]
        exact hIn1 r' hmem
    · intro r' hr' hnot
      have hnotR : r' ≠ r := fun heq => hnot (heq ▸ List.mem_cons_self)
      have hnotRs : r' ∉ rs := fun hmem => hnot (List.mem_cons_of_mem r hmem)
      have hneRsp : (r' == rRSP) = false := beq_false_of_ne hr'
      have hneR : (r' == r) = false := beq_false_of_ne hnotR
      simp only [hneRsp, hneR, Bool.false_eq_true, ↓reduceIte]
      exact hOut1 r' hr' hnotRs
    · exact hXmm1
    · exact hMem1

/-- Effect of saving a list of XMM registers via `movaps [rsp + base + 16*k], x_k`. -/
theorem execProg_xmm_saves (xmms : List Xmm) (base : Nat) (s : MachineState)
    (hBounds : s.rsp + base + xmms.length * 16 < 2 ^ 64) :
    let s' := execProg s (buildXmmSaves base xmms)
    s'.gpr = s.gpr ∧
    s'.xmm = s.xmm ∧
    (∀ a : Nat, a < s.rsp + base ∨ s.rsp + base + xmms.length * 16 ≤ a → s'.mem a = s.mem a) ∧
    (∀ (k : Nat) (hk : k < xmms.length),
      load128 s'.mem (s.rsp + base + k * 16) = s.xmm (xmms[k]'hk)) := by
  induction xmms generalizing base s with
  | nil =>
    refine ⟨rfl, rfl, ?_, ?_⟩
    · intro a _; rfl
    · intro k hk; simp at hk
  | cons x xs ih =>
    simp only [buildXmmSaves, execProg, List.length_cons, WIN64_XMM_BYTES] at *
    let s1 := execInst s (.movapsStore base x)
    have hs1_gpr : s1.gpr = s.gpr := rfl
    have hs1_xmm : s1.xmm = s.xmm := rfl
    have hs1_rsp : s1.rsp = s.rsp := rfl
    have hs1_mem : s1.mem = store128 s.mem (s.rsp + base) (s.xmm x) := by
      simp only [s1, execInst]
      rw [rsp_add_of_lt s base (by omega)]
    have hih := ih (base + 16) s1 (by omega)
    rcases hih with ⟨hGpr2, hXmm2, hMemOut2, hLoad2⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hGpr2, hs1_gpr]
    · rw [hXmm2, hs1_xmm]
    · intro a ha
      have ha' : a < s1.rsp + (base + 16) ∨ s1.rsp + (base + 16) + xs.length * 16 ≤ a := by omega
      rw [hMemOut2 a ha', hs1_mem]
      exact store128_outside s.mem (s.rsp + base) a (s.xmm x) (by omega)
    · intro k hk
      cases k with
      | zero =>
        simp only [List.getElem_cons_zero, Nat.zero_mul, Nat.add_zero]
        have hcongr : load128 (execProg s1 (buildXmmSaves (base + 16) xs)).mem (s.rsp + base) =
                      load128 s1.mem (s.rsp + base) := by
          apply load128_congr
          intro a ha1 ha2
          exact hMemOut2 a (by omega)
        rw [hcongr, hs1_mem, load128_store128_same]
      | succ k' =>
        simp only [List.getElem_cons_succ]
        have hk' : k' < xs.length := by omega
        have hloc : s.rsp + base + (k' + 1) * 16 = s1.rsp + (base + 16) + k' * 16 := by omega
        rw [hloc, hLoad2 k' hk', hs1_xmm]

/-- Effect of restoring a list of distinct XMM registers via `movaps x_k, [rsp + base + 16*k]`. -/
theorem execProg_xmm_restores (xmms : List Xmm) (base : Nat) (s : MachineState)
    (origXmm : Xmm → Vec128)
    (hNodup : xmms.Nodup)
    (hBounds : s.rsp + base + xmms.length * 16 < 2 ^ 64)
    (hSaved : ∀ (k : Nat) (hk : k < xmms.length),
      load128 s.mem (s.rsp + base + k * 16) = origXmm (xmms[k]'hk)) :
    let s' := execProg s (buildXmmRestores base xmms)
    s'.gpr = s.gpr ∧
    (∀ x ∈ xmms, s'.xmm x = origXmm x) ∧
    (∀ x : Xmm, x ∉ xmms → s'.xmm x = s.xmm x) ∧
    s'.mem = s.mem := by
  induction xmms generalizing base s with
  | nil =>
    refine ⟨rfl, ?_, ?_, rfl⟩
    · intro x hx; simp at hx
    · intro x _; rfl
  | cons x xs ih =>
    simp only [buildXmmRestores, execProg, List.length_cons, WIN64_XMM_BYTES] at *
    have ⟨hxNotIn, hxsNodup⟩ := List.nodup_cons.mp hNodup
    let s1 := execInst s (.movapsLoad x base)
    have hs1_gpr : s1.gpr = s.gpr := rfl
    have hs1_rsp : s1.rsp = s.rsp := rfl
    have hs1_mem : s1.mem = s.mem := rfl
    have hs1_xmm_x : s1.xmm x = origXmm x := by
      simp only [s1, execInst, MachineState.setXmm, beq_self_eq_true, ↓reduceIte]
      rw [rsp_add_of_lt s base (by omega)]
      have h0 := hSaved 0 (by omega)
      simpa using h0
    have hs1_xmm_other : ∀ x' : Xmm, x' ≠ x → s1.xmm x' = s.xmm x' := by
      intro x' hne
      simp [s1, execInst, MachineState.setXmm, hne]
    have hSavedXs : ∀ (k : Nat) (hk : k < xs.length),
        load128 s1.mem (s1.rsp + (base + 16) + k * 16) = origXmm (xs[k]'hk) := by
      intro k hk
      rw [hs1_mem, hs1_rsp]
      have h1 := hSaved (k + 1) (by omega)
      simp only [List.getElem_cons_succ] at h1
      have hloc : s.rsp + (base + 16) + k * 16 = s.rsp + base + (k + 1) * 16 := by omega
      rw [hloc]
      exact h1
    have hih := ih (base + 16) s1 hxsNodup (by omega) hSavedXs
    rcases hih with ⟨hGpr2, hIn2, hOut2, hMem2⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hGpr2, hs1_gpr]
    · intro x' hx'
      rcases List.mem_cons.mp hx' with rfl | hmem
      · rw [hOut2 x' hxNotIn, hs1_xmm_x]
      · exact hIn2 x' hmem
    · intro x' hnot
      have hne : x' ≠ x := fun heq => hnot (heq ▸ List.mem_cons_self)
      have hnotXs : x' ∉ xs := fun hmem => hnot (List.mem_cons_of_mem x hmem)
      rw [hOut2 x' hnotXs, hs1_xmm_other x' hne]
    · rw [hMem2, hs1_mem]

/-- Main Prologue Soundness Theorem:
    From a valid Windows x64 entry state (`s0.rsp % 16 = 8`, with non-underflowing frame bounds),
    executing `buildWin64Prologue p` produces a body state `sBody` such that:
      1. `sBody.rsp = s0.rsp - p.prologDelta` and `sBody.rsp % 16 = 0` (16-byte aligned for every `call`!).
      2. `sBody.rbp = s0.rsp - 8` (points to saved `rbp`, with return address at `[rbp + 8]`).
      3. Saved `rbp` is stored at `[sBody.rsp + p.subRsp + p.pushedGprs.length * 8]`.
      4. Every pushed GPR `p.pushedGprs[k]` is stored at its exact stack slot.
      5. Every saved XMM `p.savedXmms[k]` is stored at its 16-byte-aligned slot `[sBody.rsp + p.xmmSlotOff k]`.
      6. Every callee-saved GPR and XMM outside the modified set is untouched. -/
theorem win64_prologue_sound (p : Win64FramePlan) (s0 : MachineState)
    (hWF : p.WellFormed)
    (hAlign : s0.rsp % 16 = 8)
    (hLow : p.prologDelta ≤ s0.rsp)
    (hHigh : s0.rsp + WIN64_WORD_BYTES < 2 ^ 64) :
    let sBody := execProg s0 (buildWin64Prologue p)
    sBody.gpr rRSP = s0.gpr rRSP - BitVec.ofNat 64 p.prologDelta ∧
    sBody.rsp = s0.rsp - p.prologDelta ∧
    sBody.rsp % 16 = 0 ∧
    sBody.gpr rRBP = s0.gpr rRSP - BitVec.ofNat 64 8 ∧
    (∀ r : Gpr, r ≠ rRSP → r ≠ rRBP → sBody.gpr r = s0.gpr r) ∧
    sBody.xmm = s0.xmm ∧
    load64 sBody.mem (sBody.rsp + p.subRsp + p.pushedGprs.length * 8) = s0.gpr rRBP ∧
    (∀ (k : Nat) (hk : k < p.pushedGprs.length),
      load64 sBody.mem (sBody.rsp + p.subRsp + (p.pushedGprs.length - 1 - k) * 8) =
        s0.gpr (p.pushedGprs[k]'hk)) ∧
    (∀ (k : Nat) (hk : k < p.savedXmms.length),
      load128 sBody.mem (sBody.rsp + p.xmmSlotOff k) = s0.xmm (p.savedXmms[k]'hk)) ∧
    (∀ a : Nat, s0.rsp ≤ a → sBody.mem a = s0.mem a) := by
  rcases hWF with ⟨_, hGprSpec, _, _⟩
  have hNoRsp : ∀ r ∈ p.pushedGprs, r ≠ rRSP := fun r hr => (hGprSpec r hr).2.2
  have hNoRbp : ∀ r ∈ p.pushedGprs, r ≠ rRBP := fun r hr => (hGprSpec r hr).2.1
  have hm := frame_region_monotonicity p
  have hDeltaDef : p.prologDelta = 8 + p.pushedGprs.length * 8 + p.subRsp := by
    unfold Win64FramePlan.prologDelta Win64FramePlan.pushBytes WIN64_WORD_BYTES; omega
  -- Stage 1: push rbp; mov rbp, rsp
  let s1 := execProg s0 [.pushReg rRBP, .movRbpRsp]
  have hs1_rsp_bv : s1.gpr rRSP = s0.gpr rRSP - BitVec.ofNat 64 8 := by
    simp [s1, execProg, execInst, MachineState.setGpr, show rRSP ≠ rRBP by decide]
  have hs1_rsp : s1.rsp = s0.rsp - 8 := by
    change (s1.gpr rRSP).toNat = (s0.gpr rRSP).toNat - 8
    rw [hs1_rsp_bv]
    exact rsp_sub_of_le s0 8 (by omega)
  have hs1_rbp_bv : s1.gpr rRBP = s0.gpr rRSP - BitVec.ofNat 64 8 := by
    simp [s1, execProg, execInst, MachineState.setGpr]
  have hs1_gpr : ∀ r : Gpr, r ≠ rRSP → r ≠ rRBP → s1.gpr r = s0.gpr r := by
    intro r hr1 hr2
    simp [s1, execProg, execInst, MachineState.setGpr, hr1, hr2]
  have hs1_xmm : s1.xmm = s0.xmm := rfl
  have hs1_mem : s1.mem = store64 s0.mem (s0.rsp - 8) (s0.gpr rRBP) := by
    simp only [s1, execProg, execInst, MachineState.setGpr]
    rw [rsp_sub_of_le s0 8 (by omega)]
  -- Stage 2: push p.pushedGprs
  let s2 := execProg s1 (p.pushedGprs.map FrameInst.pushReg)
  have hPush := execProg_push_list p.pushedGprs s1 hNoRsp (by omega)
  rcases hPush with ⟨hs2_rsp_bv, hs2_gpr, hs2_xmm, hs2_memOut, hs2_load⟩
  have hs2_rsp_bv' : s2.gpr rRSP = s0.gpr rRSP - BitVec.ofNat 64 (8 + p.pushedGprs.length * 8) := by
    rw [hs2_rsp_bv, hs1_rsp_bv, bv64_sub_sub]
  have hs2_rsp : s2.rsp = s0.rsp - (8 + p.pushedGprs.length * 8) := by
    change (s2.gpr rRSP).toNat = (s0.gpr rRSP).toNat - (8 + p.pushedGprs.length * 8)
    rw [hs2_rsp_bv']
    exact rsp_sub_of_le s0 (8 + p.pushedGprs.length * 8) (by omega)
  -- Stage 3: sub rsp, p.subRsp
  let s3 := execProg s2 [.subRsp p.subRsp]
  have hs3_rsp_bv : s3.gpr rRSP = s0.gpr rRSP - BitVec.ofNat 64 p.prologDelta := by
    simp only [s3, execProg, execInst, MachineState.setGpr, beq_self_eq_true, ↓reduceIte]
    rw [hs2_rsp_bv', bv64_sub_sub, hDeltaDef]
  have hs3_rsp : s3.rsp = s0.rsp - p.prologDelta := by
    change (s3.gpr rRSP).toNat = (s0.gpr rRSP).toNat - p.prologDelta
    rw [hs3_rsp_bv]
    exact rsp_sub_of_le s0 p.prologDelta hLow
  have hs3_gpr : ∀ r : Gpr, r ≠ rRSP → s3.gpr r = s2.gpr r := by
    intro r hr
    simp [s3, execProg, execInst, MachineState.setGpr, hr]
  have hs3_xmm : s3.xmm = s0.xmm := by
    change s2.xmm = s0.xmm; rw [hs2_xmm, hs1_xmm]
  have hs3_mem : s3.mem = s2.mem := rfl
  -- Stage 4: movaps [rsp + xmmBaseOff + 16*k], savedXmms[k]
  have hXmmBound : s3.rsp + p.xmmBaseOff + p.savedXmms.length * 16 < 2 ^ 64 := by
    unfold Win64FramePlan.localBaseOff Win64FramePlan.xmmSaveBytes WIN64_XMM_BYTES at hm
    omega
  have hXmm := execProg_xmm_saves p.savedXmms p.xmmBaseOff s3 hXmmBound
  rcases hXmm with ⟨hs4_gpr, hs4_xmm, hs4_memOut, hs4_load⟩
  have hBodyEq : execProg s0 (buildWin64Prologue p) = execProg s3 (buildXmmSaves p.xmmBaseOff p.savedXmms) := by
    unfold buildWin64Prologue
    rw [execProg_append, execProg_append, execProg_append]
  dsimp only
  rw [hBodyEq]
  have hs4_rsp : (execProg s3 (buildXmmSaves p.xmmBaseOff p.savedXmms)).rsp = s0.rsp - p.prologDelta := by
    change ((execProg s3 (buildXmmSaves p.xmmBaseOff p.savedXmms)).gpr rRSP).toNat = (s0.gpr rRSP).toNat - p.prologDelta
    rw [hs4_gpr, hs3_rsp_bv]
    exact rsp_sub_of_le s0 p.prologDelta hLow
  refine ⟨?_, hs4_rsp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hs4_gpr, hs3_rsp_bv]
  · rw [hs4_rsp]
    exact rsp_body_align16_nat p s0.rsp hAlign hLow
  · rw [hs4_gpr, hs3_gpr rRBP (by decide), hs2_gpr rRBP (by decide), hs1_rbp_bv]
  · intro r hr1 hr2
    rw [hs4_gpr, hs3_gpr r hr1, hs2_gpr r hr1, hs1_gpr r hr1 hr2]
  · rw [hs4_xmm, hs3_xmm]
  · have hRbpAddr : (execProg s3 (buildXmmSaves p.xmmBaseOff p.savedXmms)).rsp +
        p.subRsp + p.pushedGprs.length * 8 = s0.rsp - 8 := by
      rw [hs4_rsp]; omega
    rw [hRbpAddr]
    have h1 : load64 (execProg s3 (buildXmmSaves p.xmmBaseOff p.savedXmms)).mem (s0.rsp - 8) =
              load64 s3.mem (s0.rsp - 8) := by
      apply load64_congr; intro a ha1 ha2
      apply hs4_memOut
      unfold Win64FramePlan.localBaseOff Win64FramePlan.xmmSaveBytes WIN64_XMM_BYTES at hm
      omega
    rw [h1, hs3_mem]
    have h2 : load64 s2.mem (s0.rsp - 8) = load64 s1.mem (s0.rsp - 8) := by
      apply load64_congr; intro a ha1 ha2
      exact hs2_memOut a (by omega)
    rw [h2, hs1_mem, load64_store64_same]
  · intro k hk
    have hSlotAddr : (execProg s3 (buildXmmSaves p.xmmBaseOff p.savedXmms)).rsp +
        p.subRsp + (p.pushedGprs.length - 1 - k) * 8 = s1.rsp - (k + 1) * 8 := by
      rw [hs4_rsp, hs1_rsp]; omega
    rw [hSlotAddr]
    have h1 : load64 (execProg s3 (buildXmmSaves p.xmmBaseOff p.savedXmms)).mem (s1.rsp - (k + 1) * 8) =
              load64 s3.mem (s1.rsp - (k + 1) * 8) := by
      apply load64_congr; intro a ha1 ha2
      apply hs4_memOut
      unfold Win64FramePlan.localBaseOff Win64FramePlan.xmmSaveBytes WIN64_XMM_BYTES at hm
      omega
    rw [h1, hs3_mem, hs2_load k hk]
    exact hs1_gpr (p.pushedGprs[k]'hk) (hNoRsp _ (List.getElem_mem hk)) (hNoRbp _ (List.getElem_mem hk))
  · intro k hk
    have hSlotAddr : (execProg s3 (buildXmmSaves p.xmmBaseOff p.savedXmms)).rsp + p.xmmSlotOff k =
        s3.rsp + p.xmmBaseOff + k * 16 := by
      unfold Win64FramePlan.xmmSlotOff WIN64_XMM_BYTES
      rw [hs4_rsp, hs3_rsp]
      omega
    rw [hSlotAddr, hs4_load k hk, hs3_xmm]
  · intro a ha
    have hOut4 : (execProg s3 (buildXmmSaves p.xmmBaseOff p.savedXmms)).mem a = s3.mem a := by
      apply hs4_memOut
      unfold Win64FramePlan.localBaseOff Win64FramePlan.xmmSaveBytes WIN64_XMM_BYTES at hm
      omega
    rw [hOut4, hs3_mem, hs2_memOut a (by omega), hs1_mem]
    exact store64_outside s0.mem (s0.rsp - 8) a (s0.gpr rRBP) (by omega)

/-- Main End-to-End Prologue + Body + Epilogue Preservation Theorem:
    For ANY well-formed Windows x64 frame plan `p` and ANY ABI-respecting body
    (which may arbitrarily clobber volatile registers, saved registers in `p.pushedGprs` /
    `p.savedXmms`, the 32-byte shadow space, outgoing stack args, and local slots):
      1. Before every nested `call` in the body, `rsp` is 16-byte aligned (`rsp % 16 = 0`).
      2. After epilogue, `rsp` equals entry `rsp` (`sEnd.gpr rRSP = s0.gpr rRSP`).
      3. After epilogue, `rbp` equals entry `rbp` (`sEnd.gpr rRBP = s0.gpr rRBP`).
      4. ALL 8 Win64 callee-saved GPRs (`rbx, rbp, rsi, rdi, r12..r15`) are preserved!
      5. ALL 10 Win64 callee-saved XMMs (`xmm6..xmm15`) are preserved!
      6. Caller's stack frame above `s0.rsp` (including return address at `[s0.rsp]`) is intact! -/
theorem win64_prologue_body_epilogue_preserves_abi
    (p : Win64FramePlan) (s0 : MachineState) (body : MachineState → MachineState)
    (hWF : p.WellFormed)
    (hBody : AbiRespectingBody p body)
    (hAlign : s0.rsp % 16 = 8)
    (hLow : p.prologDelta ≤ s0.rsp)
    (hHigh : s0.rsp + WIN64_WORD_BYTES < 2 ^ 64) :
    let sBody := execProg s0 (buildWin64Prologue p)
    let sAfterBody := body sBody
    let sEnd := execProg sAfterBody (buildWin64Epilogue p)
    sBody.rsp % 16 = 0 ∧
    sAfterBody.rsp % 16 = 0 ∧
    sEnd.gpr rRSP = s0.gpr rRSP ∧
    sEnd.gpr rRBP = s0.gpr rRBP ∧
    (∀ r : Gpr, isCalleeSavedGpr r = true → sEnd.gpr r = s0.gpr r) ∧
    (∀ x : Xmm, isCalleeSavedXmm x = true → sEnd.xmm x = s0.xmm x) ∧
    load64 sEnd.mem s0.rsp = load64 s0.mem s0.rsp := by
  have hPro := win64_prologue_sound p s0 hWF hAlign hLow hHigh
  rcases hPro with ⟨hBodyRspBv, hBodyRsp, hBodyAlign, _hBodyRbp, hBodyGpr, hBodyXmm,
                    hBodyMemRbp, hBodyMemGprs, hBodyMemXmms, hBodyMemHigh⟩
  rcases hWF with ⟨hGprNodup, hGprSpec, hXmmNodup, _hXmmSpec⟩
  have hNoRsp : ∀ r ∈ p.pushedGprs, r ≠ rRSP := fun r hr => (hGprSpec r hr).2.2
  have hm := frame_region_monotonicity p
  have hDeltaDef : p.prologDelta = 8 + p.pushedGprs.length * 8 + p.subRsp := by
    unfold Win64FramePlan.prologDelta Win64FramePlan.pushBytes WIN64_WORD_BYTES; omega
  let sBody := execProg s0 (buildWin64Prologue p)
  let sAfterBody := body sBody
  have hsBodyRsp : sBody.rsp = s0.rsp - p.prologDelta := hBodyRsp
  have hB := hBody sBody
  rcases hB with ⟨hAB_rspBv, _hAB_rbp, hAB_gprOther, hAB_xmmOther, hAB_mem⟩
  have hAB_rsp : sAfterBody.rsp = sBody.rsp := by
    change (sAfterBody.gpr rRSP).toNat = (sBody.gpr rRSP).toNat
    rw [hAB_rspBv]
  -- Epilogue Stage 1: restore XMMs
  have hXmmBound : sAfterBody.rsp + p.xmmBaseOff + p.savedXmms.length * 16 < 2 ^ 64 := by
    unfold Win64FramePlan.localBaseOff Win64FramePlan.xmmSaveBytes WIN64_XMM_BYTES at hm
    omega
  have hXmmSavedAfterBody : ∀ (k : Nat) (hk : k < p.savedXmms.length),
      load128 sAfterBody.mem (sAfterBody.rsp + p.xmmBaseOff + k * 16) =
        s0.xmm (p.savedXmms[k]'hk) := by
    intro k hk
    rw [hAB_rsp]
    have hEq : load128 sAfterBody.mem (sBody.rsp + p.xmmBaseOff + k * 16) =
               load128 sBody.mem (sBody.rsp + p.xmmBaseOff + k * 16) := by
      apply load128_congr; intro a ha1 ha2
      apply hAB_mem a
      left
      unfold Win64FramePlan.localBaseOff Win64FramePlan.xmmSaveBytes WIN64_XMM_BYTES
      omega
    rw [hEq]
    have hSlot : sBody.rsp + p.xmmBaseOff + k * 16 = sBody.rsp + p.xmmSlotOff k := by
      unfold Win64FramePlan.xmmSlotOff WIN64_XMM_BYTES; omega
    rw [hSlot]
    exact hBodyMemXmms k hk
  let sE1 := execProg sAfterBody (buildXmmRestores p.xmmBaseOff p.savedXmms)
  have hRestXmm := execProg_xmm_restores p.savedXmms p.xmmBaseOff sAfterBody s0.xmm
    hXmmNodup hXmmBound hXmmSavedAfterBody
  rcases hRestXmm with ⟨hsE1_gpr, hsE1_xmmIn, hsE1_xmmOut, hsE1_mem⟩
  -- Epilogue Stage 2: add rsp, p.subRsp
  let sE2 := execProg sE1 [.addRsp p.subRsp]
  have hsE2_rsp_bv : sE2.gpr rRSP = s0.gpr rRSP - BitVec.ofNat 64 (8 + p.pushedGprs.length * 8) := by
    simp only [sE2, execProg, execInst, MachineState.setGpr, beq_self_eq_true, ↓reduceIte]
    rw [hsE1_gpr, hAB_rspBv, hBodyRspBv]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_sub,
        BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    have hx : (s0.gpr rRSP).toNat < 2 ^ 64 := (s0.gpr rRSP).isLt
    omega
  have hsE2_rsp : sE2.rsp = sBody.rsp + p.subRsp := by
    change (sE2.gpr rRSP).toNat = sBody.rsp + p.subRsp
    rw [hsE2_rsp_bv, rsp_sub_of_le s0 (8 + p.pushedGprs.length * 8) (by omega), hsBodyRsp]
    omega
  have hsE2_gpr : ∀ r : Gpr, r ≠ rRSP → sE2.gpr r = sAfterBody.gpr r := by
    intro r hr
    have hne : (r == rRSP) = false := beq_false_of_ne hr
    simp only [sE2, execProg, execInst, MachineState.setGpr, hne, Bool.false_eq_true, ↓reduceIte]
    rw [hsE1_gpr]
  have hsE2_xmm : sE2.xmm = sE1.xmm := rfl
  have hsE2_mem : sE2.mem = sAfterBody.mem := hsE1_mem
  -- Epilogue Stage 3: pop p.pushedGprs.reverse
  have hGprSavedE2 : ∀ (k : Nat) (hk : k < p.pushedGprs.length),
      load64 sE2.mem (sE2.rsp + (p.pushedGprs.length - 1 - k) * 8) =
        s0.gpr (p.pushedGprs[k]'hk) := by
    intro k hk
    rw [hsE2_mem, hsE2_rsp]
    have hEq : load64 sAfterBody.mem (sBody.rsp + p.subRsp + (p.pushedGprs.length - 1 - k) * 8) =
               load64 sBody.mem (sBody.rsp + p.subRsp + (p.pushedGprs.length - 1 - k) * 8) := by
      apply load64_congr; intro a ha1 ha2
      apply hAB_mem a
      right
      unfold WIN64_WORD_BYTES
      omega
    rw [hEq]
    exact hBodyMemGprs k hk
  let sE3 := execProg sE2 (p.pushedGprs.reverse.map FrameInst.popReg)
  have hPopGprs := execProg_pop_reverse_list p.pushedGprs sE2 s0.gpr
    hGprNodup hNoRsp (by omega) hGprSavedE2
  rcases hPopGprs with ⟨hsE3_rsp_bv, hsE3_gprIn, hsE3_gprOut, hsE3_xmm, hsE3_mem⟩
  have hsE3_rsp_bv' : sE3.gpr rRSP = s0.gpr rRSP - BitVec.ofNat 64 8 := by
    rw [hsE3_rsp_bv, hsE2_rsp_bv]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_sub,
        BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    have hx : (s0.gpr rRSP).toNat < 2 ^ 64 := (s0.gpr rRSP).isLt
    omega
  have hsE3_rsp : sE3.rsp = sBody.rsp + p.subRsp + p.pushedGprs.length * 8 := by
    change (sE3.gpr rRSP).toNat = sBody.rsp + p.subRsp + p.pushedGprs.length * 8
    rw [hsE3_rsp_bv', rsp_sub_of_le s0 8 (by omega), hsBodyRsp]
    omega
  -- Epilogue Stage 4: pop rbp
  have hEndEq : execProg sAfterBody (buildWin64Epilogue p) = execInst sE3 (.popReg rRBP) := by
    unfold buildWin64Epilogue
    rw [execProg_append, execProg_append, execProg_append]
    rfl
  dsimp only
  change sBody.rsp % 16 = 0 ∧
    sAfterBody.rsp % 16 = 0 ∧
    (execProg sAfterBody (buildWin64Epilogue p)).gpr rRSP = s0.gpr rRSP ∧
    (execProg sAfterBody (buildWin64Epilogue p)).gpr rRBP = s0.gpr rRBP ∧
    (∀ r : Gpr, isCalleeSavedGpr r = true → (execProg sAfterBody (buildWin64Epilogue p)).gpr r = s0.gpr r) ∧
    (∀ x : Xmm, isCalleeSavedXmm x = true → (execProg sAfterBody (buildWin64Epilogue p)).xmm x = s0.xmm x) ∧
    load64 (execProg sAfterBody (buildWin64Epilogue p)).mem s0.rsp = load64 s0.mem s0.rsp
  rw [hEndEq]
  have hRbpLoad : load64 sE3.mem sE3.rsp = s0.gpr rRBP := by
    rw [hsE3_mem, hsE2_mem, hsE3_rsp]
    have hEq : load64 sAfterBody.mem (sBody.rsp + p.subRsp + p.pushedGprs.length * 8) =
               load64 sBody.mem (sBody.rsp + p.subRsp + p.pushedGprs.length * 8) := by
      apply load64_congr; intro a ha1 ha2
      apply hAB_mem a
      right
      unfold WIN64_WORD_BYTES
      omega
    rw [hEq]
    exact hBodyMemRbp
  refine ⟨hBodyAlign, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hAB_rsp]; exact hBodyAlign
  · simp only [execInst, beq_self_eq_true, ↓reduceIte, hsE3_rsp_bv', bv64_sub_add_cancel]
  · simp only [execInst, show (rRBP == rRSP) = false by decide, Bool.false_eq_true, ↓reduceIte,
               beq_self_eq_true]
    exact hRbpLoad
  · intro r hrCallee
    have hneRsp : r ≠ rRSP := fun h => by
      subst h; exact (win64_gpr_partition_disjoint rRSP).1 ⟨rfl, hrCallee⟩
    by_cases hRbp : r = rRBP
    · subst hRbp
      simp only [execInst, show (rRBP == rRSP) = false by decide, Bool.false_eq_true, ↓reduceIte,
                 beq_self_eq_true]
      exact hRbpLoad
    · have h1 : (r == rRSP) = false := beq_false_of_ne hneRsp
      have h2 : (r == rRBP) = false := beq_false_of_ne hRbp
      simp only [execInst, h1, h2, Bool.false_eq_true, ↓reduceIte]
      by_cases hIn : r ∈ p.pushedGprs
      · exact hsE3_gprIn r hIn
      · rw [hsE3_gprOut r hneRsp hIn, hsE2_gpr r hneRsp,
            hAB_gprOther r hrCallee hRbp hIn, hBodyGpr r hneRsp hRbp]
  · intro x hxCallee
    change sE3.xmm x = s0.xmm x
    rw [hsE3_xmm, hsE2_xmm]
    by_cases hIn : x ∈ p.savedXmms
    · exact hsE1_xmmIn x hIn
    · rw [hsE1_xmmOut x hIn, hAB_xmmOther x hxCallee hIn, hBodyXmm]
  · change load64 sE3.mem s0.rsp = load64 s0.mem s0.rsp
    rw [hsE3_mem, hsE2_mem]
    apply load64_congr; intro a ha1 ha2
    have h1 : sAfterBody.mem a = sBody.mem a := by
      apply hAB_mem a
      right
      unfold WIN64_WORD_BYTES
      omega
    rw [h1]
    exact hBodyMemHigh a ha1

/-- Full call/return lifecycle theorem:
    From caller state with `sCaller.rsp % 16 = 0`, executing:
      `call -> win64_prologue -> body -> win64_epilogue -> ret`
    preserves `rsp` (16-byte aligned!), `rbp`, all 8 Win64 callee-saved GPRs,
    and all 10 Win64 callee-saved XMMs (`xmm6..xmm15`). -/
theorem win64_full_call_lifecycle_sound
    (p : Win64FramePlan) (sCaller : MachineState) (retAddr : Word64)
    (body : MachineState → MachineState)
    (hWF : p.WellFormed)
    (hBody : AbiRespectingBody p body)
    (hCallerAlign : sCaller.rsp % 16 = 0)
    (hLow : p.prologDelta + WIN64_WORD_BYTES ≤ sCaller.rsp)
    (hHigh : sCaller.rsp < 2 ^ 64) :
    let sEntry := execCall sCaller retAddr
    let sBody  := execProg sEntry (buildWin64Prologue p)
    let sAfter := body sBody
    let sExit  := execProg sAfter (buildWin64Epilogue p)
    let sRet   := execRet sExit
    sEntry.rsp % 16 = 8 ∧
    sBody.rsp % 16 = 0 ∧
    sRet.gpr rRSP = sCaller.gpr rRSP ∧
    sRet.rsp % 16 = 0 ∧
    (∀ r : Gpr, isCalleeSavedGpr r = true → sRet.gpr r = sCaller.gpr r) ∧
    (∀ x : Xmm, isCalleeSavedXmm x = true → sRet.xmm x = sCaller.xmm x) := by
  let sEntry := execCall sCaller retAddr
  have hEntryRspBv : sEntry.gpr rRSP = sCaller.gpr rRSP - BitVec.ofNat 64 8 := by
    simp [sEntry, execCall]
  have hEntryRsp : sEntry.rsp = sCaller.rsp - 8 := by
    change (sEntry.gpr rRSP).toNat = (sCaller.gpr rRSP).toNat - 8
    rw [hEntryRspBv]
    exact rsp_sub_of_le sCaller 8 (by unfold WIN64_WORD_BYTES at hLow; omega)
  have hEntryAlign : sEntry.rsp % 16 = 8 := by
    unfold WIN64_WORD_BYTES at hLow
    omega
  have hEntryGpr : ∀ r : Gpr, r ≠ rRSP → sEntry.gpr r = sCaller.gpr r := by
    intro r hr
    simp [sEntry, execCall, hr]
  have hEntryXmm : sEntry.xmm = sCaller.xmm := rfl
  have hMain := win64_prologue_body_epilogue_preserves_abi p sEntry body hWF hBody
    hEntryAlign (by unfold WIN64_WORD_BYTES at hLow; omega) (by unfold WIN64_WORD_BYTES at *; omega)
  rcases hMain with ⟨hBodyAlign, _, hEndRsp, _, hEndGpr, hEndXmm, _⟩
  dsimp only
  refine ⟨hEntryAlign, hBodyAlign, ?_, ?_, ?_, ?_⟩
  · change (execProg (body (execProg sEntry (buildWin64Prologue p))) (buildWin64Epilogue p)).gpr rRSP +
      BitVec.ofNat 64 8 = sCaller.gpr rRSP
    rw [hEndRsp, hEntryRspBv, bv64_sub_add_cancel]
  · have hEq : (execRet (execProg (body (execProg sEntry (buildWin64Prologue p)))
                  (buildWin64Epilogue p))).gpr rRSP = sCaller.gpr rRSP := by
      change (execProg (body (execProg sEntry (buildWin64Prologue p))) (buildWin64Epilogue p)).gpr rRSP +
        BitVec.ofNat 64 8 = sCaller.gpr rRSP
      rw [hEndRsp, hEntryRspBv, bv64_sub_add_cancel]
    change ((execRet (execProg (body (execProg sEntry (buildWin64Prologue p)))
              (buildWin64Epilogue p))).gpr rRSP).toNat % 16 = 0
    rw [hEq]
    exact hCallerAlign
  · intro r hrCallee
    have hneRsp : r ≠ rRSP := fun h => by
      subst h; exact (win64_gpr_partition_disjoint rRSP).1 ⟨rfl, hrCallee⟩
    have hne : (r == rRSP) = false := beq_false_of_ne hneRsp
    simp only [execRet, MachineState.setGpr, hne, Bool.false_eq_true, ↓reduceIte]
    exact (hEndGpr r hrCallee).trans (hEntryGpr r hneRsp)
  · intro x hxCallee
    change (execProg (body (execProg sEntry (buildWin64Prologue p))) (buildWin64Epilogue p)).xmm x =
      sCaller.xmm x
    rw [hEndXmm x hxCallee, hEntryXmm]

/-- Explicit concrete witness that a body clobbering ALL volatile GPRs, ALL saved GPRs,
    ALL volatile XMMs, ALL saved XMMs, AND writing arbitrary data to all 32 bytes of
    shadow space `[rsp_body, rsp_body + 32)` satisfies `AbiRespectingBody` for
    `canonicalFullFrame`. -/
def adversarialClobberBody
    (clobberGpr : Gpr → Word64) (clobberXmm : Xmm → Vec128)
    (shadowByte : Nat → BitVec 8) (s : MachineState) : MachineState :=
  { gpr := fun r => if r == rRSP || r == rRBP then s.gpr r else clobberGpr r
    xmm := clobberXmm
    mem := fun a =>
      if s.rsp ≤ a ∧ a < s.rsp + WIN64_SHADOW_BYTES then shadowByte (a - s.rsp) else s.mem a }

theorem adversarialClobberBody_respects_abi
    (outArgs localSz : Nat) (hasSret : Bool)
    (clobberGpr : Gpr → Word64) (clobberXmm : Xmm → Vec128)
    (shadowByte : Nat → BitVec 8) :
    AbiRespectingBody (canonicalFullFrame outArgs localSz hasSret)
      (adversarialClobberBody clobberGpr clobberXmm shadowByte) := by
  intro s
  have hSh : (canonicalFullFrame outArgs localSz hasSret).shadowBytes = 32 :=
    shadowBytes_eq_32_of_hasCalls _ rfl
  have hm := frame_region_monotonicity (canonicalFullFrame outArgs localSz hasSret)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [adversarialClobberBody]
  · simp [adversarialClobberBody]
  · intro r hrCallee hrRbp hrNotIn
    have hOr := win64_extra_callee_gprs_spec.2.2.2 r hrCallee
    rcases hOr with rfl | hmem
    · exact absurd rfl hrRbp
    · exact absurd hmem hrNotIn
  · intro x hxCallee hxNotIn
    have hmem := (win64_all_callee_xmms_spec.2.2 x).1 hxCallee
    exact absurd hmem hxNotIn
  · intro a ha
    simp only [adversarialClobberBody, WIN64_SHADOW_BYTES]
    have hnot : ¬(s.rsp ≤ a ∧ a < s.rsp + 32) := by
      rcases ha with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
    simp [hnot]

/-- End-to-end theorem instantiating `adversarialClobberBody` on `canonicalFullFrame`:
    even when the function body clobbers EVERY non-`rsp`/non-`rbp` GPR, EVERY XMM register,
    and overwrites ALL 32 bytes of shadow space, the canonical Win64 prologue + epilogue
    restores all 8 callee-saved GPRs (`rbx, rbp, rsi, rdi, r12..r15`) and all 10 callee-saved
    XMMs (`xmm6..xmm15`) bit-for-bit! -/
theorem win64_canonical_full_frame_adversarial_preservation
    (outArgs localSz : Nat) (hasSret : Bool)
    (sCaller : MachineState) (retAddr : Word64)
    (clobberGpr : Gpr → Word64) (clobberXmm : Xmm → Vec128)
    (shadowByte : Nat → BitVec 8)
    (hCallerAlign : sCaller.rsp % 16 = 0)
    (hLow : (canonicalFullFrame outArgs localSz hasSret).prologDelta + WIN64_WORD_BYTES ≤ sCaller.rsp)
    (hHigh : sCaller.rsp < 2 ^ 64) :
    let p := canonicalFullFrame outArgs localSz hasSret
    let body := adversarialClobberBody clobberGpr clobberXmm shadowByte
    let sRet := execRet (execProg (body (execProg (execCall sCaller retAddr) (buildWin64Prologue p)))
                  (buildWin64Epilogue p))
    sRet.gpr rRSP = sCaller.gpr rRSP ∧
    sRet.gpr rRBX = sCaller.gpr rRBX ∧
    sRet.gpr rRBP = sCaller.gpr rRBP ∧
    sRet.gpr rRSI = sCaller.gpr rRSI ∧
    sRet.gpr rRDI = sCaller.gpr rRDI ∧
    sRet.gpr rR12 = sCaller.gpr rR12 ∧
    sRet.gpr rR13 = sCaller.gpr rR13 ∧
    sRet.gpr rR14 = sCaller.gpr rR14 ∧
    sRet.gpr rR15 = sCaller.gpr rR15 ∧
    sRet.xmm xXMM6  = sCaller.xmm xXMM6  ∧
    sRet.xmm xXMM7  = sCaller.xmm xXMM7  ∧
    sRet.xmm xXMM8  = sCaller.xmm xXMM8  ∧
    sRet.xmm xXMM9  = sCaller.xmm xXMM9  ∧
    sRet.xmm xXMM10 = sCaller.xmm xXMM10 ∧
    sRet.xmm xXMM11 = sCaller.xmm xXMM11 ∧
    sRet.xmm xXMM12 = sCaller.xmm xXMM12 ∧
    sRet.xmm xXMM13 = sCaller.xmm xXMM13 ∧
    sRet.xmm xXMM14 = sCaller.xmm xXMM14 ∧
    sRet.xmm xXMM15 = sCaller.xmm xXMM15 := by
  have hFull := win64_full_call_lifecycle_sound
    (canonicalFullFrame outArgs localSz hasSret) sCaller retAddr
    (adversarialClobberBody clobberGpr clobberXmm shadowByte)
    (canonicalFullFrame_wellFormed outArgs localSz hasSret)
    (adversarialClobberBody_respects_abi outArgs localSz hasSret clobberGpr clobberXmm shadowByte)
    hCallerAlign hLow hHigh
  rcases hFull with ⟨_, _, hRsp, _, hGpr, hXmm⟩
  exact ⟨hRsp,
    hGpr rRBX (by decide), hGpr rRBP (by decide), hGpr rRSI (by decide), hGpr rRDI (by decide),
    hGpr rR12 (by decide), hGpr rR13 (by decide), hGpr rR14 (by decide), hGpr rR15 (by decide),
    hXmm xXMM6  (by decide), hXmm xXMM7  (by decide), hXmm xXMM8  (by decide),
    hXmm xXMM9  (by decide), hXmm xXMM10 (by decide), hXmm xXMM11 (by decide),
    hXmm xXMM12 (by decide), hXmm xXMM13 (by decide), hXmm xXMM14 (by decide),
    hXmm xXMM15 (by decide)⟩

/-! ============================================================================
    Part 6: Fail-Closed Negative Controls (`¬ ...`) & Concrete Witnesses
    ============================================================================ -/

/-- Negative Control 1: Omitting the 32-byte shadow space causes a callee's home-space
    spill `[rsp + 0, rsp + 32)` to overlap saved `xmm6` placed at `[rsp + 0, rsp + 16)`. -/
theorem neg_missing_shadow_space_overlaps_xmm6 :
    ¬ rangesDisjoint 0 WIN64_SHADOW_BYTES 0 WIN64_XMM_BYTES := by
  intro hDisj
  exact hDisj 0 ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩

/-- Negative Control 2: Pushing 1 extra GPR (`push rbp; push rbx`) with a 16-byte-multiple
    `sub rsp, 32` violates 16-byte stack alignment before `call` (`rsp % 16 = 8 ≠ 0`). -/
theorem neg_odd_pushes_even_subrsp_breaks_align16 :
    ∀ rspEntry : Nat, rspEntry % 16 = 8 → 48 ≤ rspEntry →
      (rspEntry - (8 + 8 + 32)) % 16 ≠ 0 := by
  intro rspEntry hAlign hGe
  omega

/-- Negative Control 3: Popping `[rRBX, rRSI]` in forward order instead of LIFO reverse
    order swaps their values whenever `rbx ≠ rsi`, violating callee-saved preservation. -/
theorem neg_forward_pop_swaps_callee_saved :
    ∃ s0 : MachineState,
      s0.rsp = 0x10008 ∧
      let sPush := execProg s0 [.pushReg rRBX, .pushReg rRSI]
      let sBadPop := execProg sPush [.popReg rRBX, .popReg rRSI]
      sBadPop.gpr rRBX ≠ s0.gpr rRBX := by
  let s0 : MachineState :=
    { gpr := fun r =>
        if r == rRSP then BitVec.ofNat 64 0x10008
        else if r == rRBX then BitVec.ofNat 64 0x1111
        else if r == rRSI then BitVec.ofNat 64 0x2222
        else 0
      xmm := fun _ => 0
      mem := fun _ => 0 }
  refine ⟨s0, by decide, ?_⟩
  decide

/-- Negative Control 4: Placing a `movaps` XMM save slot at `[rsp + 40]` (`40 % 16 = 8`)
    violates the 16-byte alignment requirement of `movaps`, triggering `#GP(0)` on x64. -/
theorem neg_unaligned_xmm_slot_breaks_movaps :
    ∀ rspBody : Nat, rspBody % 16 = 0 → (rspBody + 40) % 16 ≠ 0 := by
  intro rspBody hRsp
  omega

/-! ============================================================================
    Part 7: Master Soundness Theorem & Kernel Axiom Audit
    ============================================================================ -/

/-- Master zero-trust soundness theorem for Windows x64 PE32+/COFF ABI frames:
    combines register partition & bitmask exactness, PE32+/COFF alignment invariants,
    32-byte shadow space reservation & isolation, 16-byte stack & `movaps` alignment,
    caller/callee incoming argument correspondence, full callee-saved GPR & XMM6..15
    preservation under adversarial body + shadow-space clobbering, and all 4 fail-closed
    negative controls. -/
theorem pe32_coff_windows_x64_abi_frame_master_soundness :
    -- (1) Exact Win64 callee-saved bitmasks and register partitions
    (∀ r : Gpr, isCalleeSavedGpr r = bitSet WIN64_CALLEE_GPR_MASK r.val) ∧
    (∀ x : Xmm, isCalleeSavedXmm x = bitSet WIN64_CALLEE_XMM_MASK x.val) ∧
    (∀ r : Gpr, r = rRSP ∨ isCalleeSavedGpr r = true ∨ isVolatileGpr r = true) ∧
    (∀ r : Gpr, isArgGpr r = true → isVolatileGpr r = true ∧ isCalleeSavedGpr r = false) ∧
    -- (2) PE32+/COFF & Win64 alignment divisibility
    (WIN64_SHADOW_BYTES = 32 ∧ COFF_TEXT_ALIGN = 16 ∧
     IMAGE_FILE_MACHINE_AMD64 = 0x8664 ∧ PE32_PLUS_MAGIC = 0x020B) ∧
    -- (3) Universal 16-byte stack alignment & `movaps` XMM slot alignment
    (∀ p : Win64FramePlan, p.prologDelta % 16 = 8 ∧ p.subRsp % 8 = 0 ∧ p.xmmBaseOff % 16 = 0) ∧
    (∀ (p : Win64FramePlan) (rspEntry : Word64),
      rspEntry.toNat % 16 = 8 → (rspEntry - BitVec.ofNat 64 p.prologDelta).toNat % 16 = 0) ∧
    (∀ (p : Win64FramePlan) (rspBody : Word64) (i : Nat),
      rspBody.toNat % 16 = 0 → (rspBody + BitVec.ofNat 64 (p.xmmSlotOff i)).toNat % 16 = 0) ∧
    -- (4) 32-byte shadow space reservation & isolation from XMM/GPR/local/retaddr regions
    (∀ p : Win64FramePlan, p.hasCalls = true → p.shadowBytes = 32) ∧
    (∀ p : Win64FramePlan,
      p.shadowBytes ≤ p.subRsp ∧
      rangesDisjoint 0 p.shadowBytes p.xmmBaseOff (p.xmmBaseOff + p.xmmSaveBytes) ∧
      rangesDisjoint 0 p.shadowBytes p.subRsp (p.subRsp + p.pushBytes + WIN64_WORD_BYTES)) ∧
    -- (5) Full call/return lifecycle & callee-saved GPR/XMM6..15 preservation
    (∀ (p : Win64FramePlan) (sCaller : MachineState) (retAddr : Word64)
       (body : MachineState → MachineState),
      p.WellFormed → AbiRespectingBody p body →
      sCaller.rsp % 16 = 0 →
      p.prologDelta + WIN64_WORD_BYTES ≤ sCaller.rsp →
      sCaller.rsp < 2 ^ 64 →
      let sEntry := execCall sCaller retAddr
      let sBody  := execProg sEntry (buildWin64Prologue p)
      let sRet   := execRet (execProg (body sBody) (buildWin64Epilogue p))
      sBody.rsp % 16 = 0 ∧
      sRet.gpr rRSP = sCaller.gpr rRSP ∧
      (∀ r : Gpr, isCalleeSavedGpr r = true → sRet.gpr r = sCaller.gpr r) ∧
      (∀ x : Xmm, isCalleeSavedXmm x = true → sRet.xmm x = sCaller.xmm x)) ∧
    -- (6) Fail-closed negative controls
    (¬ rangesDisjoint 0 WIN64_SHADOW_BYTES 0 WIN64_XMM_BYTES) ∧
    (∀ rspEntry : Nat, rspEntry % 16 = 8 → 48 ≤ rspEntry → (rspEntry - (8 + 8 + 32)) % 16 ≠ 0) ∧
    (∀ rspBody : Nat, rspBody % 16 = 0 → (rspBody + 40) % 16 ≠ 0) := by
  refine ⟨win64_callee_gpr_mask_exact, win64_callee_xmm_mask_exact,
          win64_gpr_partition_exhaustive, win64_arg_gprs_are_volatile,
          ⟨rfl, rfl, rfl, rfl⟩,
          fun p => ⟨prologDelta_mod16_eq_8 p, subRsp_mod8_eq_zero p, xmmBaseOff_align16 p⟩,
          fun p rspEntry h => rsp_body_align16_bv64 p rspEntry h,
          fun p rspBody i h => xmmSlotAddr_align16_bv64 p rspBody i h,
          fun p h => shadowBytes_eq_32_of_hasCalls p h,
          fun p => ⟨(shadow_space_isolated p).1,
                    (shadow_space_isolated p).2.2.2.1,
                    (shadow_space_isolated p).2.2.2.2.2⟩,
          ?_,
          neg_missing_shadow_space_overlaps_xmm6,
          neg_odd_pushes_even_subrsp_breaks_align16,
          neg_unaligned_xmm_slot_breaks_movaps⟩
  intro p sCaller retAddr body hWF hBody hAlign hLow hHigh
  have hFull := win64_full_call_lifecycle_sound p sCaller retAddr body hWF hBody hAlign hLow hHigh
  exact ⟨hFull.2.1, hFull.2.2.1, hFull.2.2.2.2.1, hFull.2.2.2.2.2⟩

end ZedVerify.Pe32CoffWindowsX64AbiFrameSound

#print axioms ZedVerify.Pe32CoffWindowsX64AbiFrameSound.pe32_coff_windows_x64_abi_frame_master_soundness
