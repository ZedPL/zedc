/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  RISC-V 64 LP64D Calling Convention
  (a0-a7, fa0-fa7, s0-s11 / fs0-fs11 Preservation & 16-Byte Stack Alignment)

  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/Rv64Lp64dCallingConventionSound.lean
  Mirrors:
    - `zed/backend/mcu_full/rv64_linux_abi.zed` (LP64D `stackAlign = 16`, `a0..a7`, `fa0..fa7`)
    - `zed/backend/mcu_full/rv64_regalloc.zed` (`s0..s11` / `fs0..fs11` save/restore discipline)

  Standalone (zero imports beyond Lean 4 core `Init`), zero-trust checked with:
    lean --trust=0 -DwarningAsError=true verify/lean/Rv64Lp64dCallingConventionSound.lean

  Zero `sorry`, zero custom `axiom`, zero `admit`, zero `unsafe`, zero `implemented_by`,
  zero `native_decide`, zero `partial`, zero warnings.
-/

namespace ZedVerify.Rv64Lp64dCallingConventionSound

/-! ============================================================================
    Part 1: RV64 LP64D Architectural Registers, Classes & Partition Invariants
    ============================================================================ -/

/-- 64-bit architectural word (GPR integer, IEEE-754 `f64` bit-pattern, or stack word). -/
abbrev Word64 := BitVec 64

/-- 5-bit RV64 general-purpose register index (`x0`..`x31`). -/
abbrev GprIdx := Fin 32

/-- 5-bit RV64 floating-point register index (`f0`..`f31`). -/
abbrev FprIdx := Fin 32

-- Special GPRs
def REG_ZERO : GprIdx := ⟨0, by decide⟩
def REG_RA   : GprIdx := ⟨1, by decide⟩
def REG_SP   : GprIdx := ⟨2, by decide⟩
def REG_GP   : GprIdx := ⟨3, by decide⟩
def REG_TP   : GprIdx := ⟨4, by decide⟩

-- Temporary (caller-saved) GPRs
def REG_T0   : GprIdx := ⟨5, by decide⟩
def REG_T1   : GprIdx := ⟨6, by decide⟩
def REG_T2   : GprIdx := ⟨7, by decide⟩
def REG_T3   : GprIdx := ⟨28, by decide⟩
def REG_T4   : GprIdx := ⟨29, by decide⟩
def REG_T5   : GprIdx := ⟨30, by decide⟩
def REG_T6   : GprIdx := ⟨31, by decide⟩

-- Callee-saved GPRs (`s0`/`fp`, `s1`, `s2`..`s11`)
def REG_S0   : GprIdx := ⟨8, by decide⟩
def REG_S1   : GprIdx := ⟨9, by decide⟩
def REG_S2   : GprIdx := ⟨18, by decide⟩
def REG_S3   : GprIdx := ⟨19, by decide⟩
def REG_S4   : GprIdx := ⟨20, by decide⟩
def REG_S5   : GprIdx := ⟨21, by decide⟩
def REG_S6   : GprIdx := ⟨22, by decide⟩
def REG_S7   : GprIdx := ⟨23, by decide⟩
def REG_S8   : GprIdx := ⟨24, by decide⟩
def REG_S9   : GprIdx := ⟨25, by decide⟩
def REG_S10  : GprIdx := ⟨26, by decide⟩
def REG_S11  : GprIdx := ⟨27, by decide⟩

-- Integer argument / return GPRs (`a0`..`a7`)
def REG_A0   : GprIdx := ⟨10, by decide⟩
def REG_A1   : GprIdx := ⟨11, by decide⟩
def REG_A2   : GprIdx := ⟨12, by decide⟩
def REG_A3   : GprIdx := ⟨13, by decide⟩
def REG_A4   : GprIdx := ⟨14, by decide⟩
def REG_A5   : GprIdx := ⟨15, by decide⟩
def REG_A6   : GprIdx := ⟨16, by decide⟩
def REG_A7   : GprIdx := ⟨17, by decide⟩

-- Floating-point argument / return FPRs (`fa0`..`fa7`)
def FREG_FA0 : FprIdx := ⟨10, by decide⟩
def FREG_FA1 : FprIdx := ⟨11, by decide⟩
def FREG_FA2 : FprIdx := ⟨12, by decide⟩
def FREG_FA3 : FprIdx := ⟨13, by decide⟩
def FREG_FA4 : FprIdx := ⟨14, by decide⟩
def FREG_FA5 : FprIdx := ⟨15, by decide⟩
def FREG_FA6 : FprIdx := ⟨16, by decide⟩
def FREG_FA7 : FprIdx := ⟨17, by decide⟩

-- Callee-saved FPRs (`fs0`..`fs11`)
def FREG_FS0  : FprIdx := ⟨8, by decide⟩
def FREG_FS1  : FprIdx := ⟨9, by decide⟩
def FREG_FS2  : FprIdx := ⟨18, by decide⟩
def FREG_FS3  : FprIdx := ⟨19, by decide⟩
def FREG_FS4  : FprIdx := ⟨20, by decide⟩
def FREG_FS5  : FprIdx := ⟨21, by decide⟩
def FREG_FS6  : FprIdx := ⟨22, by decide⟩
def FREG_FS7  : FprIdx := ⟨23, by decide⟩
def FREG_FS8  : FprIdx := ⟨24, by decide⟩
def FREG_FS9  : FprIdx := ⟨25, by decide⟩
def FREG_FS10 : FprIdx := ⟨26, by decide⟩
def FREG_FS11 : FprIdx := ⟨27, by decide⟩

/-- Architectural special GPRs (`x0`, `ra`, `sp`, `gp`, `tp`). -/
def isSpecialGpr (r : GprIdx) : Bool :=
  r.val ≤ 4

/-- LP64D integer argument registers (`a0`..`a7` = `x10`..`x17`). -/
def isGprArgReg (r : GprIdx) : Bool :=
  10 ≤ r.val && r.val ≤ 17

/-- LP64D integer return registers (`a0`, `a1` = `x10`, `x11`). -/
def isGprRetReg (r : GprIdx) : Bool :=
  r.val == 10 || r.val == 11

/-- LP64D caller-saved GPRs (`t0..t2`, `a0..a7`, `t3..t6`). -/
def isCallerSavedGpr (r : GprIdx) : Bool :=
  (5 ≤ r.val && r.val ≤ 7) || (10 ≤ r.val && r.val ≤ 17) || (28 ≤ r.val)

/-- LP64D callee-saved GPRs (`s0..s1` = `x8..x9`, `s2..s11` = `x18..x27`). -/
def isCalleeSavedGpr (r : GprIdx) : Bool :=
  (8 ≤ r.val && r.val ≤ 9) || (18 ≤ r.val && r.val ≤ 27)

/-- LP64D floating-point argument registers (`fa0`..`fa7` = `f10`..`f17`). -/
def isFprArgReg (f : FprIdx) : Bool :=
  10 ≤ f.val && f.val ≤ 17

/-- LP64D floating-point return registers (`fa0`, `fa1` = `f10`, `f11`). -/
def isFprRetReg (f : FprIdx) : Bool :=
  f.val == 10 || f.val == 11

/-- LP64D caller-saved FPRs (`ft0..ft7`, `fa0..fa7`, `ft8..ft11`). -/
def isCallerSavedFpr (f : FprIdx) : Bool :=
  (f.val ≤ 7) || (10 ≤ f.val && f.val ≤ 17) || (28 ≤ f.val)

/-- LP64D callee-saved FPRs (`fs0..fs1` = `f8..f9`, `fs2..fs11` = `f18..f27`). -/
def isCalleeSavedFpr (f : FprIdx) : Bool :=
  (8 ≤ f.val && f.val ≤ 9) || (18 ≤ f.val && f.val ≤ 27)

/-- Canonical ordered list of all 8 integer argument registers (`a0..a7`). -/
def ARG_GPRS : List GprIdx :=
  [REG_A0, REG_A1, REG_A2, REG_A3, REG_A4, REG_A5, REG_A6, REG_A7]

/-- Canonical ordered list of all 8 floating-point argument registers (`fa0..fa7`). -/
def ARG_FPRS : List FprIdx :=
  [FREG_FA0, FREG_FA1, FREG_FA2, FREG_FA3, FREG_FA4, FREG_FA5, FREG_FA6, FREG_FA7]

/-- Canonical ordered list of all 12 callee-saved GPRs (`s0..s11`). -/
def CALLEE_SAVED_GPRS : List GprIdx :=
  [REG_S0, REG_S1, REG_S2, REG_S3, REG_S4, REG_S5,
   REG_S6, REG_S7, REG_S8, REG_S9, REG_S10, REG_S11]

/-- Canonical ordered list of all 12 callee-saved FPRs (`fs0..fs11`). -/
def CALLEE_SAVED_FPRS : List FprIdx :=
  [FREG_FS0, FREG_FS1, FREG_FS2, FREG_FS3, FREG_FS4, FREG_FS5,
   FREG_FS6, FREG_FS7, FREG_FS8, FREG_FS9, FREG_FS10, FREG_FS11]

theorem gpr_partition_exhaustive (r : GprIdx) :
    isSpecialGpr r = true ∨ isCallerSavedGpr r = true ∨ isCalleeSavedGpr r = true := by
  revert r; decide

theorem gpr_special_caller_disjoint (r : GprIdx) :
    !(isSpecialGpr r && isCallerSavedGpr r) = true := by
  revert r; decide

theorem gpr_special_callee_disjoint (r : GprIdx) :
    !(isSpecialGpr r && isCalleeSavedGpr r) = true := by
  revert r; decide

theorem gpr_caller_callee_disjoint (r : GprIdx) :
    !(isCallerSavedGpr r && isCalleeSavedGpr r) = true := by
  revert r; decide

theorem fpr_partition_exhaustive (f : FprIdx) :
    isCallerSavedFpr f = true ∨ isCalleeSavedFpr f = true := by
  revert f; decide

theorem fpr_caller_callee_disjoint (f : FprIdx) :
    !(isCallerSavedFpr f && isCalleeSavedFpr f) = true := by
  revert f; decide

theorem gprArgReg_is_callerSaved (r : GprIdx) (h : isGprArgReg r = true) :
    isCallerSavedGpr r = true := by
  revert r h; decide

theorem fprArgReg_is_callerSaved (f : FprIdx) (h : isFprArgReg f = true) :
    isCallerSavedFpr f = true := by
  revert f h; decide

theorem gprRetReg_not_calleeSaved (r : GprIdx) (h : isGprRetReg r = true) :
    isCalleeSavedGpr r = false ∧ r ≠ REG_RA ∧ r ≠ REG_ZERO ∧ r ≠ REG_SP := by
  revert r h; decide

theorem fprRetReg_not_calleeSaved (f : FprIdx) (h : isFprRetReg f = true) :
    isCalleeSavedFpr f = false := by
  revert f h; decide

theorem calleeSavedGpr_not_special (r : GprIdx) (h : isCalleeSavedGpr r = true) :
    r ≠ REG_ZERO ∧ r ≠ REG_RA ∧ r ≠ REG_SP := by
  revert r h; decide

theorem calleeSavedGpr_mem_canonical (r : GprIdx) :
    r ∈ CALLEE_SAVED_GPRS ↔ isCalleeSavedGpr r = true := by
  revert r; decide

theorem calleeSavedFpr_mem_canonical (f : FprIdx) :
    f ∈ CALLEE_SAVED_FPRS ↔ isCalleeSavedFpr f = true := by
  revert f; decide

theorem argGpr_mem_canonical (r : GprIdx) :
    r ∈ ARG_GPRS ↔ isGprArgReg r = true := by
  revert r; decide

theorem argFpr_mem_canonical (f : FprIdx) :
    f ∈ ARG_FPRS ↔ isFprArgReg f = true := by
  revert f; decide

theorem canonical_list_cardinalities :
    ARG_GPRS.length = 8 ∧
    ARG_FPRS.length = 8 ∧
    CALLEE_SAVED_GPRS.length = 12 ∧
    CALLEE_SAVED_FPRS.length = 12 ∧
    ARG_GPRS.Nodup ∧
    ARG_FPRS.Nodup ∧
    CALLEE_SAVED_GPRS.Nodup ∧
    CALLEE_SAVED_FPRS.Nodup := by
  decide

/-! ============================================================================
    Part 2: LP64D Parameter & Return Value Placement (a0-a7, fa0-fa7, Stack)
    ============================================================================ -/

/-- Scalar parameter ABI class under RV64 LP64D. -/
inductive AbiArgClass where
  | int64
  | f64
  deriving DecidableEq, Repr

/-- Assigned ABI location for a scalar argument. -/
inductive ParamLoc where
  | gpr (r : GprIdx)
  | fpr (f : FprIdx)
  | stack (slot : Nat)
  deriving DecidableEq, Repr

/-- Return value ABI class under RV64 LP64D (up to 2 registers / 16 bytes). -/
inductive AbiRetClass where
  | void
  | int64
  | f64
  | intPair
  | f64Pair
  | intF64Pair
  deriving DecidableEq, Repr

/-- Assigned ABI return registers for a function result. -/
inductive RetLoc where
  | none
  | oneGpr (r : GprIdx)
  | oneFpr (f : FprIdx)
  | twoGpr (r0 r1 : GprIdx)
  | twoFpr (f0 f1 : FprIdx)
  | gprAndFpr (r : GprIdx) (f : FprIdx)
  deriving DecidableEq, Repr

/-- LP64D return value register assignment (`a0`/`a1`, `fa0`/`fa1`, or `(a0, fa0)`). -/
def assignReturn : AbiRetClass → RetLoc
  | .void       => .none
  | .int64      => .oneGpr REG_A0
  | .f64        => .oneFpr FREG_FA0
  | .intPair    => .twoGpr REG_A0 REG_A1
  | .f64Pair    => .twoFpr FREG_FA0 FREG_FA1
  | .intF64Pair => .gprAndFpr REG_A0 FREG_FA0

theorem assignReturn_uses_only_ret_regs (rc : AbiRetClass) :
    match assignReturn rc with
    | .none => True
    | .oneGpr r => isGprRetReg r = true
    | .oneFpr f => isFprRetReg f = true
    | .twoGpr r0 r1 => isGprRetReg r0 = true ∧ isGprRetReg r1 = true ∧ r0 ≠ r1
    | .twoFpr f0 f1 => isFprRetReg f0 = true ∧ isFprRetReg f1 = true ∧ f0 ≠ f1
    | .gprAndFpr r f => isGprRetReg r = true ∧ isFprRetReg f = true := by
  cases rc <;> dsimp [assignReturn] <;> decide

/-- Running allocator cursor for LP64D parameter placement. -/
structure AllocCursor where
  nextGpr   : Nat := 0
  nextFpr   : Nat := 0
  nextStack : Nat := 0
  deriving DecidableEq, Repr

/-- Byte offset from `sp` for 8-byte stack argument slot `slot`. -/
def stackSlotByteOffset (slot : Nat) : Nat := slot * 8

theorem stackSlotByteOffset_aligned8 (slot : Nat) :
    stackSlotByteOffset slot % 8 = 0 := by
  simp [stackSlotByteOffset]

/-- Construct the `k`-th integer argument register `a0 + k` for `k < 8`. -/
def gprArgAt (k : Nat) (hk : k < 8) : GprIdx :=
  ⟨10 + k, by omega⟩

/-- Construct the `k`-th floating-point argument register `fa0 + k` for `k < 8`. -/
def fprArgAt (k : Nat) (hk : k < 8) : FprIdx :=
  ⟨10 + k, by omega⟩

theorem gprArgAt_is_arg (k : Nat) (hk : k < 8) :
    isGprArgReg (gprArgAt k hk) = true := by
  simp only [isGprArgReg, gprArgAt, Bool.and_eq_true]
  exact ⟨decide_eq_true (by omega), decide_eq_true (by omega)⟩

theorem fprArgAt_is_arg (k : Nat) (hk : k < 8) :
    isFprArgReg (fprArgAt k hk) = true := by
  simp only [isFprArgReg, fprArgAt, Bool.and_eq_true]
  exact ⟨decide_eq_true (by omega), decide_eq_true (by omega)⟩

/--
  Single-parameter LP64D hardware floating-point calling convention step:
  - `int64`: uses `a0..a7` while `nextGpr < 8`, else spills to `stack nextStack`.
  - `f64`: uses `fa0..fa7` while `nextFpr < 8`; if FP arg regs are exhausted,
    falls back to `a0..a7` while `nextGpr < 8`; otherwise spills to `stack nextStack`.
-/
def allocOne (c : AllocCursor) (k : AbiArgClass) : ParamLoc × AllocCursor :=
  match k with
  | .int64 =>
    if h : c.nextGpr < 8 then
      (.gpr (gprArgAt c.nextGpr h), { c with nextGpr := c.nextGpr + 1 })
    else
      (.stack c.nextStack, { c with nextStack := c.nextStack + 1 })
  | .f64 =>
    if hf : c.nextFpr < 8 then
      (.fpr (fprArgAt c.nextFpr hf), { c with nextFpr := c.nextFpr + 1 })
    else if hg : c.nextGpr < 8 then
      (.gpr (gprArgAt c.nextGpr hg), { c with nextGpr := c.nextGpr + 1 })
    else
      (.stack c.nextStack, { c with nextStack := c.nextStack + 1 })

/-- Allocate LP64D locations for a parameter signature starting from cursor `c`. -/
def allocParamsFrom (c : AllocCursor) : List AbiArgClass → List ParamLoc × AllocCursor
  | [] => ([], c)
  | k :: ks =>
    let (loc, c1) := allocOne c k
    let (rest, c2) := allocParamsFrom c1 ks
    (loc :: rest, c2)

/-- Top-level LP64D parameter placement starting from fresh counters `(0, 0, 0)`. -/
def allocParams (sig : List AbiArgClass) : List ParamLoc × AllocCursor :=
  allocParamsFrom {} sig

/-- Predicate asserting that `loc` lies strictly at or above cursor `c`'s frontier. -/
def LocAtOrAbove (c : AllocCursor) : ParamLoc → Prop
  | .gpr r     => 10 + c.nextGpr ≤ r.val ∧ r.val ≤ 17
  | .fpr f     => 10 + c.nextFpr ≤ f.val ∧ f.val ≤ 17
  | .stack s   => c.nextStack ≤ s

/-- Predicate asserting that `loc` is strictly below cursor `c`'s frontier. -/
def LocBelow (c : AllocCursor) : ParamLoc → Prop
  | .gpr r     => 10 ≤ r.val ∧ r.val < 10 + c.nextGpr
  | .fpr f     => 10 ≤ f.val ∧ f.val < 10 + c.nextFpr
  | .stack s   => s < c.nextStack

theorem locBelow_not_atOrAbove (c : AllocCursor) (loc : ParamLoc)
    (hb : LocBelow c loc) (ha : LocAtOrAbove c loc) : False := by
  cases loc with
  | gpr r   => simp [LocBelow, LocAtOrAbove] at hb ha; omega
  | fpr f   => simp [LocBelow, LocAtOrAbove] at hb ha; omega
  | stack s => simp [LocBelow, LocAtOrAbove] at hb ha; omega

theorem allocOne_cursor_mono (c : AllocCursor) (k : AbiArgClass) :
    let (_, c') := allocOne c k
    c.nextGpr ≤ c'.nextGpr ∧ c.nextFpr ≤ c'.nextFpr ∧ c.nextStack ≤ c'.nextStack := by
  cases k with
  | int64 =>
    dsimp only [allocOne]
    split <;> simp
  | f64 =>
    dsimp only [allocOne]
    split
    · simp
    · split <;> simp

theorem allocOne_loc_valid_and_below (c : AllocCursor) (k : AbiArgClass) :
    let (loc, c') := allocOne c k
    LocAtOrAbove c loc ∧ LocBelow c' loc := by
  cases k with
  | int64 =>
    dsimp only [allocOne]
    split
    · rename_i h
      simp only [LocAtOrAbove, LocBelow, gprArgAt]
      omega
    · simp only [LocAtOrAbove, LocBelow]
      omega
  | f64 =>
    dsimp only [allocOne]
    split
    · rename_i hf
      simp only [LocAtOrAbove, LocBelow, fprArgAt]
      omega
    · split
      · rename_i hg
        simp only [LocAtOrAbove, LocBelow, gprArgAt]
        omega
      · simp only [LocAtOrAbove, LocBelow]
        omega

theorem locAtOrAbove_mono {c1 c2 : AllocCursor} {loc : ParamLoc}
    (hg : c1.nextGpr ≤ c2.nextGpr)
    (hf : c1.nextFpr ≤ c2.nextFpr)
    (hs : c1.nextStack ≤ c2.nextStack)
    (ha : LocAtOrAbove c2 loc) : LocAtOrAbove c1 loc := by
  cases loc with
  | gpr r   => simp [LocAtOrAbove] at ha ⊢; omega
  | fpr f   => simp [LocAtOrAbove] at ha ⊢; omega
  | stack s => simp [LocAtOrAbove] at ha ⊢; omega

theorem allocParamsFrom_all_atOrAbove (c : AllocCursor) (sig : List AbiArgClass) :
    ∀ loc ∈ (allocParamsFrom c sig).1, LocAtOrAbove c loc := by
  induction sig generalizing c with
  | nil =>
    intro loc hmem
    simp [allocParamsFrom] at hmem
  | cons k ks ih =>
    intro loc hmem
    simp only [allocParamsFrom] at hmem
    rcases List.mem_cons.mp hmem with rfl | htail
    · exact (allocOne_loc_valid_and_below c k).1
    · have hmono := allocOne_cursor_mono c k
      have hrest := ih (allocOne c k).2 loc htail
      exact locAtOrAbove_mono hmono.1 hmono.2.1 hmono.2.2 hrest

theorem allocParamsFrom_nodup (c : AllocCursor) (sig : List AbiArgClass) :
    (allocParamsFrom c sig).1.Nodup := by
  induction sig generalizing c with
  | nil =>
    simp [allocParamsFrom]
  | cons k ks ih =>
    simp only [allocParamsFrom]
    rw [List.nodup_cons]
    constructor
    · intro hmem
      have hb := (allocOne_loc_valid_and_below c k).2
      have ha := allocParamsFrom_all_atOrAbove (allocOne c k).2 ks (allocOne c k).1 hmem
      exact locBelow_not_atOrAbove (allocOne c k).2 (allocOne c k).1 hb ha
    · exact ih (allocOne c k).2

theorem allocParams_length (sig : List AbiArgClass) :
    (allocParams sig).1.length = sig.length := by
  suffices ∀ c, (allocParamsFrom c sig).1.length = sig.length from this {}
  induction sig with
  | nil => intro c; simp [allocParamsFrom]
  | cons k ks ih =>
    intro c
    simp [allocParamsFrom, ih]

/-- Every allocated register is a valid LP64D argument register (`a0..a7` or `fa0..fa7`),
    and all allocated locations are pairwise distinct. -/
theorem allocParams_sound (sig : List AbiArgClass) :
    (allocParams sig).1.Nodup ∧
    (∀ r, ParamLoc.gpr r ∈ (allocParams sig).1 → isGprArgReg r = true) ∧
    (∀ f, ParamLoc.fpr f ∈ (allocParams sig).1 → isFprArgReg f = true) := by
  refine ⟨allocParamsFrom_nodup {} sig, ?_, ?_⟩
  · intro r hmem
    have ha := allocParamsFrom_all_atOrAbove {} sig (.gpr r) hmem
    simp [LocAtOrAbove, isGprArgReg] at ha ⊢
    omega
  · intro f hmem
    have ha := allocParamsFrom_all_atOrAbove {} sig (.fpr f) hmem
    simp [LocAtOrAbove, isFprArgReg] at ha ⊢
    omega

/-- Count of `int64` parameters in a signature. -/
def countInt : List AbiArgClass → Nat
  | [] => 0
  | .int64 :: ks => 1 + countInt ks
  | .f64 :: ks => countInt ks

/-- Count of `f64` parameters in a signature. -/
def countF64 : List AbiArgClass → Nat
  | [] => 0
  | .int64 :: ks => countF64 ks
  | .f64 :: ks => 1 + countF64 ks

/-- Independent dual-bank theorem: whenever a signature has at most 8 `int64` and at most
    8 `f64` parameters (up to 16 register arguments total), ZERO stack slots are used and
    every parameter is placed in its native register bank (`a0..a7` or `fa0..fa7`). -/
theorem allocParamsFrom_zero_spill (c : AllocCursor) (sig : List AbiArgClass)
    (hi : c.nextGpr + countInt sig ≤ 8)
    (hf : c.nextFpr + countF64 sig ≤ 8) :
    (allocParamsFrom c sig).2.nextStack = c.nextStack ∧
    (allocParamsFrom c sig).2.nextGpr = c.nextGpr + countInt sig ∧
    (allocParamsFrom c sig).2.nextFpr = c.nextFpr + countF64 sig ∧
    (∀ s, ParamLoc.stack s ∉ (allocParamsFrom c sig).1) := by
  induction sig generalizing c with
  | nil =>
    simp [allocParamsFrom, countInt, countF64]
  | cons k ks ih =>
    cases k with
    | int64 =>
      simp only [countInt, countF64] at hi hf
      have hlt : c.nextGpr < 8 := by omega
      have hstep : allocOne c .int64 = (.gpr (gprArgAt c.nextGpr hlt), { c with nextGpr := c.nextGpr + 1 }) := by
        simp [allocOne, hlt]
      have hrec := ih { c with nextGpr := c.nextGpr + 1 } (by dsimp; omega) (by dsimp; omega)
      simp only [allocParamsFrom, hstep]
      refine ⟨hrec.1, ?_, hrec.2.2.1, ?_⟩
      · dsimp at hrec; simp [countInt]; omega
      · intro s hmem
        rcases List.mem_cons.mp hmem with h | h
        · cases h
        · exact hrec.2.2.2 s h
    | f64 =>
      simp only [countInt, countF64] at hi hf
      have hlt : c.nextFpr < 8 := by omega
      have hstep : allocOne c .f64 = (.fpr (fprArgAt c.nextFpr hlt), { c with nextFpr := c.nextFpr + 1 }) := by
        simp [allocOne, hlt]
      have hrec := ih { c with nextFpr := c.nextFpr + 1 } (by dsimp; omega) (by dsimp; omega)
      simp only [allocParamsFrom, hstep]
      refine ⟨hrec.1, hrec.2.1, ?_, ?_⟩
      · dsimp at hrec; simp [countF64]; omega
      · intro s hmem
        rcases List.mem_cons.mp hmem with h | h
        · cases h
        · exact hrec.2.2.2 s h

theorem allocParams_dual_bank_zero_spill (sig : List AbiArgClass)
    (hi : countInt sig ≤ 8) (hf : countF64 sig ≤ 8) :
    (allocParams sig).2.nextStack = 0 ∧
    (∀ s, ParamLoc.stack s ∉ (allocParams sig).1) := by
  have h := allocParamsFrom_zero_spill {} sig (by simpa using hi) (by simpa using hf)
  exact ⟨h.1, h.2.2.2⟩

/-! ============================================================================
    Part 3: 16-Byte Stack Alignment & RV64 Operational Semantics
    ============================================================================ -/

/-- LP64D 16-byte stack pointer alignment invariant (`sp % 16 = 0`). -/
def Aligned16 (n : Nat) : Prop :=
  n % 16 = 0

/-- Round `n` up to the nearest multiple of 16 bytes. -/
def alignUp16 (n : Nat) : Nat :=
  ((n + 15) / 16) * 16

theorem alignUp16_aligned (n : Nat) : Aligned16 (alignUp16 n) := by
  simp [Aligned16, alignUp16]

theorem alignUp16_ge (n : Nat) : n ≤ alignUp16 n := by
  unfold alignUp16
  omega

theorem alignUp16_lt_add16 (n : Nat) : alignUp16 n < n + 16 := by
  unfold alignUp16
  omega

theorem alignUp16_idempotent (n : Nat) (h : Aligned16 n) : alignUp16 n = n := by
  unfold Aligned16 at h
  unfold alignUp16
  omega

theorem aligned16_sub (sp frame : Nat) (hsp : Aligned16 sp) (hf : Aligned16 frame)
    (hle : frame ≤ sp) : Aligned16 (sp - frame) := by
  unfold Aligned16 at *
  omega

theorem aligned16_add (sp frame : Nat) (hsp : Aligned16 sp) (hf : Aligned16 frame) :
    Aligned16 (sp + frame) := by
  unfold Aligned16 at *
  omega

/-- Concrete RV64 architectural machine state for ABI verification. -/
structure Rv64State where
  gpr : GprIdx → Word64
  fpr : FprIdx → Word64
  sp  : Nat
  mem : Nat → Word64

/-- Update a GPR, enforcing hardwired `x0 = 0`. -/
def Rv64State.writeGpr (st : Rv64State) (r : GprIdx) (v : Word64) : Rv64State :=
  if r == REG_ZERO then st
  else { st with gpr := fun x => if x == r then v else st.gpr x }

/-- Update an FPR. -/
def Rv64State.writeFpr (st : Rv64State) (f : FprIdx) (v : Word64) : Rv64State :=
  { st with fpr := fun x => if x == f then v else st.fpr x }

/-- Update 64-bit word memory at byte address `addr`. -/
def Rv64State.writeMem (st : Rv64State) (addr : Nat) (v : Word64) : Rv64State :=
  { st with mem := fun a => if a == addr then v else st.mem a }

/-- RV64 ABI instruction subset covering stack framing, register save/restore, and moves. -/
inductive Rv64Inst where
  | addiSpNeg (n : Nat)
  | addiSpPos (n : Nat)
  | sdSp      (r : GprIdx) (off : Nat)
  | ldSp      (r : GprIdx) (off : Nat)
  | fsdSp     (f : FprIdx) (off : Nat)
  | fldSp     (f : FprIdx) (off : Nat)
  | mvGpr     (dst src : GprIdx)
  | fmvFpr    (dst src : FprIdx)
  | liGpr     (dst : GprIdx) (imm : Word64)
  | fliFpr    (dst : FprIdx) (imm : Word64)
  deriving DecidableEq, Repr

/-- Single-step small-step operational semantics. -/
def execInst (st : Rv64State) : Rv64Inst → Rv64State
  | .addiSpNeg n    => { st with sp := st.sp - n }
  | .addiSpPos n    => { st with sp := st.sp + n }
  | .sdSp r off     => st.writeMem (st.sp + off) (st.gpr r)
  | .ldSp r off     => st.writeGpr r (st.mem (st.sp + off))
  | .fsdSp f off    => st.writeMem (st.sp + off) (st.fpr f)
  | .fldSp f off    => st.writeFpr f (st.mem (st.sp + off))
  | .mvGpr dst src  => st.writeGpr dst (st.gpr src)
  | .fmvFpr dst src => st.writeFpr dst (st.fpr src)
  | .liGpr dst imm  => st.writeGpr dst imm
  | .fliFpr dst imm => st.writeFpr dst imm

/-- Multi-step instruction sequence execution. -/
def execProg (prog : List Rv64Inst) (st : Rv64State) : Rv64State :=
  prog.foldl execInst st

theorem execProg_nil (st : Rv64State) : execProg [] st = st := rfl

theorem execProg_cons (i : Rv64Inst) (is : List Rv64Inst) (st : Rv64State) :
    execProg (i :: is) st = execProg is (execInst st i) := rfl

theorem execProg_append (p1 p2 : List Rv64Inst) (st : Rv64State) :
    execProg (p1 ++ p2) st = execProg p2 (execProg p1 st) := by
  simp [execProg, List.foldl_append]

theorem writeGpr_x0_zero (st : Rv64State) (r : GprIdx) (v : Word64)
    (hx0 : st.gpr REG_ZERO = 0) :
    (st.writeGpr r v).gpr REG_ZERO = 0 := by
  unfold Rv64State.writeGpr
  split
  · exact hx0
  · rename_i hne
    have hneq : (REG_ZERO == r) = false := by
      cases h : (REG_ZERO == r)
      · rfl
      · have heq : REG_ZERO = r := eq_of_beq h
        subst heq
        simp at hne
    simp [hneq, hx0]

theorem execInst_x0_zero (st : Rv64State) (i : Rv64Inst) (hx0 : st.gpr REG_ZERO = 0) :
    (execInst st i).gpr REG_ZERO = 0 := by
  cases i <;> simp [execInst, Rv64State.writeMem, Rv64State.writeFpr, hx0, writeGpr_x0_zero]

theorem execProg_x0_zero (prog : List Rv64Inst) (st : Rv64State) (hx0 : st.gpr REG_ZERO = 0) :
    (execProg prog st).gpr REG_ZERO = 0 := by
  induction prog generalizing st with
  | nil => exact hx0
  | cons i is ih =>
    rw [execProg_cons]
    exact ih (execInst st i) (execInst_x0_zero st i hx0)

/-! ============================================================================
    Part 4: Stack Frame Layout, Prologue/Epilogue & Callee-Saved Preservation
    ============================================================================ -/

/--
  RV64 LP64D frame layout configuration:
    `[sp1, sp1 + outArgBytes)`                        : outgoing stack arguments
    `[sp1 + outArgBytes, sp1 + saveBase)`             : local stack slots / spills
    `[sp1 + saveBase, sp1 + saveGprOff)`              : saved FPRs (`fs*`)
    `[sp1 + saveGprOff, sp1 + saveRaOff)`             : saved GPRs (`s*`)
    `[sp1 + saveRaOff, sp1 + rawBytes)`               : saved `ra` (if `saveRa = true`)
    `[sp1 + rawBytes, sp1 + frameBytes)`              : 16-byte alignment padding (0 or 8 B)
-/
structure FrameConfig where
  saveRa      : Bool
  savedGprs   : List GprIdx
  savedFprs   : List FprIdx
  localBytes  : Nat
  outArgBytes : Nat
  deriving DecidableEq, Repr

def FrameConfig.saveBase (cfg : FrameConfig) : Nat :=
  cfg.outArgBytes + cfg.localBytes

def FrameConfig.saveFprOff (cfg : FrameConfig) : Nat :=
  cfg.saveBase

def FrameConfig.saveGprOff (cfg : FrameConfig) : Nat :=
  cfg.saveFprOff + cfg.savedFprs.length * 8

def FrameConfig.saveRaOff (cfg : FrameConfig) : Nat :=
  cfg.saveGprOff + cfg.savedGprs.length * 8

def FrameConfig.raBytes (cfg : FrameConfig) : Nat :=
  if cfg.saveRa then 8 else 0

def FrameConfig.rawBytes (cfg : FrameConfig) : Nat :=
  cfg.saveRaOff + cfg.raBytes

def FrameConfig.frameBytes (cfg : FrameConfig) : Nat :=
  alignUp16 cfg.rawBytes

/-- Well-formedness predicate for an LP64D frame configuration. -/
structure FrameConfig.Wf (cfg : FrameConfig) : Prop where
  gprsNodup     : cfg.savedGprs.Nodup
  fprsNodup     : cfg.savedFprs.Nodup
  gprsCallee    : ∀ r ∈ cfg.savedGprs, isCalleeSavedGpr r = true
  fprsCallee    : ∀ f ∈ cfg.savedFprs, isCalleeSavedFpr f = true
  localAlign8   : cfg.localBytes % 8 = 0
  outArgAlign8  : cfg.outArgBytes % 8 = 0

theorem FrameConfig.frameBytes_aligned16 (cfg : FrameConfig) :
    Aligned16 cfg.frameBytes :=
  alignUp16_aligned cfg.rawBytes

theorem FrameConfig.rawBytes_le_frameBytes (cfg : FrameConfig) :
    cfg.rawBytes ≤ cfg.frameBytes :=
  alignUp16_ge cfg.rawBytes

/-- Emit consecutive 8-byte stores for GPR list starting at `baseOff`. -/
def emitSaveGprs (baseOff : Nat) : List GprIdx → List Rv64Inst
  | [] => []
  | r :: rs => .sdSp r baseOff :: emitSaveGprs (baseOff + 8) rs

/-- Emit consecutive 8-byte loads for GPR list starting at `baseOff`. -/
def emitRestoreGprs (baseOff : Nat) : List GprIdx → List Rv64Inst
  | [] => []
  | r :: rs => .ldSp r baseOff :: emitRestoreGprs (baseOff + 8) rs

/-- Emit consecutive 8-byte stores for FPR list starting at `baseOff`. -/
def emitSaveFprs (baseOff : Nat) : List FprIdx → List Rv64Inst
  | [] => []
  | f :: fs => .fsdSp f baseOff :: emitSaveFprs (baseOff + 8) fs

/-- Emit consecutive 8-byte loads for FPR list starting at `baseOff`. -/
def emitRestoreFprs (baseOff : Nat) : List FprIdx → List Rv64Inst
  | [] => []
  | f :: fs => .fldSp f baseOff :: emitRestoreFprs (baseOff + 8) fs

/-- Emit LP64D function prologue. -/
def emitPrologue (cfg : FrameConfig) : List Rv64Inst :=
  [.addiSpNeg cfg.frameBytes] ++
  emitSaveFprs cfg.saveFprOff cfg.savedFprs ++
  emitSaveGprs cfg.saveGprOff cfg.savedGprs ++
  (if cfg.saveRa then [.sdSp REG_RA cfg.saveRaOff] else [])

/-- Emit LP64D function epilogue. -/
def emitEpilogue (cfg : FrameConfig) : List Rv64Inst :=
  (if cfg.saveRa then [.ldSp REG_RA cfg.saveRaOff] else []) ++
  emitRestoreGprs cfg.saveGprOff cfg.savedGprs ++
  emitRestoreFprs cfg.saveFprOff cfg.savedFprs ++
  [.addiSpPos cfg.frameBytes]

/-! ### Helper lemmas for `emitSaveGprs`, `emitSaveFprs`, `emitRestoreGprs`, `emitRestoreFprs` -/

theorem execSaveGprs_props (baseOff : Nat) (rs : List GprIdx) (st : Rv64State) :
    let st' := execProg (emitSaveGprs baseOff rs) st
    st'.sp = st.sp ∧
    st'.gpr = st.gpr ∧
    st'.fpr = st.fpr ∧
    (∀ a, a < st.sp + baseOff ∨ st.sp + baseOff + rs.length * 8 ≤ a → st'.mem a = st.mem a) ∧
    (∀ (i : Nat) (hi : i < rs.length), st'.mem (st.sp + baseOff + i * 8) = st.gpr rs[i]) := by
  induction rs generalizing baseOff st with
  | nil =>
    simp [emitSaveGprs, execProg]
  | cons r rs ih =>
    simp only [emitSaveGprs, execProg_cons, execInst, Rv64State.writeMem]
    let st1 : Rv64State := { st with mem := fun a => if a == st.sp + baseOff then st.gpr r else st.mem a }
    have hrec := ih (baseOff + 8) st1
    refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, ?_, ?_⟩
    · intro a ha
      have ha' : a < st1.sp + (baseOff + 8) ∨ st1.sp + (baseOff + 8) + rs.length * 8 ≤ a := by
        simp only [st1, List.length_cons] at ha ⊢
        omega
      rw [hrec.2.2.2.1 a ha']
      have hne : (a == st.sp + baseOff) = false := by
        simp only [List.length_cons] at ha
        exact beq_false_of_ne (by omega)
      simp [st1, hne]
    · intro i hi
      cases i with
      | zero =>
        have hlt : st.sp + baseOff < st1.sp + (baseOff + 8) := by
          simp only [st1]; omega
        have hmem := hrec.2.2.2.1 (st.sp + baseOff) (Or.inl hlt)
        simp only [Nat.zero_mul, Nat.add_zero, List.getElem_cons_zero]
        rw [hmem]
        simp [st1]
      | succ j =>
        have hj : j < rs.length := by simp at hi; omega
        have haddr : st.sp + baseOff + (j + 1) * 8 = st1.sp + (baseOff + 8) + j * 8 := by
          simp only [st1]; omega
        rw [haddr]
        exact hrec.2.2.2.2 j hj

theorem execSaveFprs_props (baseOff : Nat) (fs : List FprIdx) (st : Rv64State) :
    let st' := execProg (emitSaveFprs baseOff fs) st
    st'.sp = st.sp ∧
    st'.gpr = st.gpr ∧
    st'.fpr = st.fpr ∧
    (∀ a, a < st.sp + baseOff ∨ st.sp + baseOff + fs.length * 8 ≤ a → st'.mem a = st.mem a) ∧
    (∀ (i : Nat) (hi : i < fs.length), st'.mem (st.sp + baseOff + i * 8) = st.fpr fs[i]) := by
  induction fs generalizing baseOff st with
  | nil =>
    simp [emitSaveFprs, execProg]
  | cons f fs ih =>
    simp only [emitSaveFprs, execProg_cons, execInst, Rv64State.writeMem]
    let st1 : Rv64State := { st with mem := fun a => if a == st.sp + baseOff then st.fpr f else st.mem a }
    have hrec := ih (baseOff + 8) st1
    refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, ?_, ?_⟩
    · intro a ha
      have ha' : a < st1.sp + (baseOff + 8) ∨ st1.sp + (baseOff + 8) + fs.length * 8 ≤ a := by
        simp only [st1, List.length_cons] at ha ⊢
        omega
      rw [hrec.2.2.2.1 a ha']
      have hne : (a == st.sp + baseOff) = false := by
        simp only [List.length_cons] at ha
        exact beq_false_of_ne (by omega)
      simp [st1, hne]
    · intro i hi
      cases i with
      | zero =>
        have hlt : st.sp + baseOff < st1.sp + (baseOff + 8) := by
          simp only [st1]; omega
        have hmem := hrec.2.2.2.1 (st.sp + baseOff) (Or.inl hlt)
        simp only [Nat.zero_mul, Nat.add_zero, List.getElem_cons_zero]
        rw [hmem]
        simp [st1]
      | succ j =>
        have hj : j < fs.length := by simp at hi; omega
        have haddr : st.sp + baseOff + (j + 1) * 8 = st1.sp + (baseOff + 8) + j * 8 := by
          simp only [st1]; omega
        rw [haddr]
        exact hrec.2.2.2.2 j hj

theorem execRestoreGprs_props (baseOff : Nat) (rs : List GprIdx) (st : Rv64State)
    (hnodup : rs.Nodup) (hnozero : ∀ r ∈ rs, r ≠ REG_ZERO) :
    let st' := execProg (emitRestoreGprs baseOff rs) st
    st'.sp = st.sp ∧
    st'.fpr = st.fpr ∧
    st'.mem = st.mem ∧
    (∀ r, r ∉ rs → st'.gpr r = st.gpr r) ∧
    (∀ (i : Nat) (hi : i < rs.length), st'.gpr rs[i] = st.mem (st.sp + baseOff + i * 8)) := by
  induction rs generalizing baseOff st with
  | nil =>
    simp [emitRestoreGprs, execProg]
  | cons r rs ih =>
    rw [List.nodup_cons] at hnodup
    have hrne0 : r ≠ REG_ZERO := hnozero r (by simp)
    have hrsne0 : ∀ x ∈ rs, x ≠ REG_ZERO := fun x hx => hnozero x (by simp [hx])
    simp only [emitRestoreGprs, execProg_cons, execInst]
    have hbeq0 : (r == REG_ZERO) = false := beq_false_of_ne hrne0
    let st1 : Rv64State := st.writeGpr r (st.mem (st.sp + baseOff))
    have hst1_sp : st1.sp = st.sp := by simp [st1, Rv64State.writeGpr, hbeq0]
    have hst1_fpr : st1.fpr = st.fpr := by simp [st1, Rv64State.writeGpr, hbeq0]
    have hst1_mem : st1.mem = st.mem := by simp [st1, Rv64State.writeGpr, hbeq0]
    have hrec := ih (baseOff + 8) st1 hnodup.2 hrsne0
    refine ⟨by rw [hrec.1, hst1_sp], by rw [hrec.2.1, hst1_fpr], by rw [hrec.2.2.1, hst1_mem], ?_, ?_⟩
    · intro x hx
      have hxr : x ≠ r := fun h => hx (by simp [h])
      have hxrs : x ∉ rs := fun h => hx (by simp [h])
      rw [hrec.2.2.2.1 x hxrs]
      simp [st1, Rv64State.writeGpr, hbeq0, hxr]
    · intro i hi
      cases i with
      | zero =>
        simp only [Nat.zero_mul, Nat.add_zero, List.getElem_cons_zero]
        rw [hrec.2.2.2.1 r hnodup.1]
        simp [st1, Rv64State.writeGpr, hbeq0]
      | succ j =>
        have hj : j < rs.length := by simp at hi; omega
        have haddr : st.sp + baseOff + (j + 1) * 8 = st1.sp + (baseOff + 8) + j * 8 := by
          rw [hst1_sp]; omega
        rw [List.getElem_cons_succ, hrec.2.2.2.2 j hj, hst1_mem, haddr]

theorem execRestoreFprs_props (baseOff : Nat) (fs : List FprIdx) (st : Rv64State)
    (hnodup : fs.Nodup) :
    let st' := execProg (emitRestoreFprs baseOff fs) st
    st'.sp = st.sp ∧
    st'.gpr = st.gpr ∧
    st'.mem = st.mem ∧
    (∀ f, f ∉ fs → st'.fpr f = st.fpr f) ∧
    (∀ (i : Nat) (hi : i < fs.length), st'.fpr fs[i] = st.mem (st.sp + baseOff + i * 8)) := by
  induction fs generalizing baseOff st with
  | nil =>
    simp [emitRestoreFprs, execProg]
  | cons f fs ih =>
    rw [List.nodup_cons] at hnodup
    simp only [emitRestoreFprs, execProg_cons, execInst]
    let st1 : Rv64State := st.writeFpr f (st.mem (st.sp + baseOff))
    have hrec := ih (baseOff + 8) st1 hnodup.2
    refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, ?_, ?_⟩
    · intro x hx
      have hxf : x ≠ f := fun h => hx (by simp [h])
      have hxfs : x ∉ fs := fun h => hx (by simp [h])
      rw [hrec.2.2.2.1 x hxfs]
      simp [st1, Rv64State.writeFpr, hxf]
    · intro i hi
      cases i with
      | zero =>
        simp only [Nat.zero_mul, Nat.add_zero, List.getElem_cons_zero]
        rw [hrec.2.2.2.1 f hnodup.1]
        simp [st1, Rv64State.writeFpr]
      | succ j =>
        have hj : j < fs.length := by simp at hi; omega
        have haddr : st.sp + baseOff + (j + 1) * 8 = st1.sp + (baseOff + 8) + j * 8 := by
          simp only [st1, Rv64State.writeFpr]; omega
        rw [List.getElem_cons_succ, hrec.2.2.2.2 j hj]
        simp only [st1, Rv64State.writeFpr] at haddr ⊢
        rw [haddr]

/--
  Prologue Soundness Theorem:
  Executing `emitPrologue cfg` on `st0` (with 16-byte aligned `sp0 ≥ cfg.frameBytes`)
  decrements `sp` by `cfg.frameBytes`, maintains `Aligned16 sp1`, saves all `savedFprs`,
  `savedGprs`, and `ra` (if `saveRa`) into disjoint 8-byte slots in `[sp1 + saveBase, sp0)`,
  leaves all registers unchanged, and leaves memory outside `[sp1 + saveBase, sp1 + rawBytes)`
  untouched.
-/
theorem prologue_sound (cfg : FrameConfig) (st0 : Rv64State)
    (halign : Aligned16 st0.sp) (hle : cfg.frameBytes ≤ st0.sp) :
    let st1 := execProg (emitPrologue cfg) st0
    st1.sp = st0.sp - cfg.frameBytes ∧
    Aligned16 st1.sp ∧
    st1.gpr = st0.gpr ∧
    st1.fpr = st0.fpr ∧
    (∀ (i : Nat) (hi : i < cfg.savedFprs.length),
      st1.mem (st1.sp + cfg.saveFprOff + i * 8) = st0.fpr cfg.savedFprs[i]) ∧
    (∀ (i : Nat) (hi : i < cfg.savedGprs.length),
      st1.mem (st1.sp + cfg.saveGprOff + i * 8) = st0.gpr cfg.savedGprs[i]) ∧
    (cfg.saveRa = true → st1.mem (st1.sp + cfg.saveRaOff) = st0.gpr REG_RA) ∧
    (∀ a, a < st1.sp + cfg.saveBase ∨ st0.sp ≤ a → st1.mem a = st0.mem a) := by
  let sA := execInst st0 (.addiSpNeg cfg.frameBytes)
  let sB := execProg (emitSaveFprs cfg.saveFprOff cfg.savedFprs) sA
  let sC := execProg (emitSaveGprs cfg.saveGprOff cfg.savedGprs) sB
  let sD := execProg (if cfg.saveRa then [.sdSp REG_RA cfg.saveRaOff] else []) sC
  have hst1 : execProg (emitPrologue cfg) st0 = sD := by
    simp [emitPrologue, execProg_append, execProg_cons, sA, sB, sC, sD]
  have hsA_sp : sA.sp = st0.sp - cfg.frameBytes := rfl
  have hsA_gpr : sA.gpr = st0.gpr := rfl
  have hsA_fpr : sA.fpr = st0.fpr := rfl
  have hsA_mem : sA.mem = st0.mem := rfl
  have hB := execSaveFprs_props cfg.saveFprOff cfg.savedFprs sA
  have hC := execSaveGprs_props cfg.saveGprOff cfg.savedGprs sB
  have hraw_le : cfg.rawBytes ≤ cfg.frameBytes := cfg.rawBytes_le_frameBytes
  have hD_sp : sD.sp = sC.sp := by
    cases h : cfg.saveRa <;> simp [sD, h, execProg, execInst, Rv64State.writeMem]
  have hD_gpr : sD.gpr = sC.gpr := by
    cases h : cfg.saveRa <;> simp [sD, h, execProg, execInst, Rv64State.writeMem]
  have hD_fpr : sD.fpr = sC.fpr := by
    cases h : cfg.saveRa <;> simp [sD, h, execProg, execInst, Rv64State.writeMem]
  have hsp_eq : sD.sp = st0.sp - cfg.frameBytes := by
    rw [hD_sp, hC.1, hB.1, hsA_sp]
  rw [hst1]
  refine ⟨hsp_eq, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hsp_eq]
    exact aligned16_sub st0.sp cfg.frameBytes halign cfg.frameBytes_aligned16 hle
  · rw [hD_gpr, hC.2.1, hB.2.1, hsA_gpr]
  · rw [hD_fpr, hC.2.2.1, hB.2.2.1, hsA_fpr]
  · intro i hi
    have haddr_lt_gpr : sD.sp + cfg.saveFprOff + i * 8 < sB.sp + cfg.saveGprOff := by
      rw [hsp_eq, hB.1, hsA_sp]; simp only [FrameConfig.saveGprOff]; omega
    have haddr_ne_ra : sD.sp + cfg.saveFprOff + i * 8 ≠ sC.sp + cfg.saveRaOff := by
      rw [hsp_eq, hC.1, hB.1, hsA_sp]; simp only [FrameConfig.saveRaOff, FrameConfig.saveGprOff]; omega
    have hmemD : sD.mem (sD.sp + cfg.saveFprOff + i * 8) = sC.mem (sD.sp + cfg.saveFprOff + i * 8) := by
      cases h : cfg.saveRa
      · simp [sD, h, execProg]
      · simp only [sD, h, ↓reduceIte, execProg, List.foldl, execInst, Rv64State.writeMem]
        rw [hD_sp] at haddr_ne_ra
        have hne : (sC.sp + cfg.saveFprOff + i * 8 == sC.sp + cfg.saveRaOff) = false := beq_false_of_ne haddr_ne_ra
        rw [hne]; rfl
    rw [hmemD, hC.2.2.2.1 _ (Or.inl haddr_lt_gpr)]
    have heqsp : sD.sp = sA.sp := by rw [hsp_eq, hsA_sp]
    rw [heqsp, hB.2.2.2.2 i hi, hsA_fpr]
  · intro i hi
    have haddr_ne_ra : sD.sp + cfg.saveGprOff + i * 8 ≠ sC.sp + cfg.saveRaOff := by
      rw [hsp_eq, hC.1, hB.1, hsA_sp]; simp only [FrameConfig.saveRaOff]; omega
    have hmemD : sD.mem (sD.sp + cfg.saveGprOff + i * 8) = sC.mem (sD.sp + cfg.saveGprOff + i * 8) := by
      cases h : cfg.saveRa
      · simp [sD, h, execProg]
      · simp only [sD, h, ↓reduceIte, execProg, List.foldl, execInst, Rv64State.writeMem]
        rw [hD_sp] at haddr_ne_ra
        have hne : (sC.sp + cfg.saveGprOff + i * 8 == sC.sp + cfg.saveRaOff) = false := beq_false_of_ne haddr_ne_ra
        rw [hne]; rfl
    rw [hmemD]
    have heqsp : sD.sp = sB.sp := by rw [hsp_eq, hB.1, hsA_sp]
    rw [heqsp, hC.2.2.2.2 i hi, hB.2.1, hsA_gpr]
  · intro hra
    simp only [sD, hra, ↓reduceIte, execProg, List.foldl, execInst, Rv64State.writeMem, beq_self_eq_true]
    rw [hC.2.1, hB.2.1, hsA_gpr]
  · intro a ha
    have hne_ra : cfg.saveRa = true → a ≠ sC.sp + cfg.saveRaOff := by
      intro hra
      rw [hC.1, hB.1, hsA_sp]
      rw [hsp_eq] at ha
      simp only [FrameConfig.rawBytes, FrameConfig.raBytes, hra, ↓reduceIte,
        FrameConfig.saveRaOff, FrameConfig.saveGprOff, FrameConfig.saveFprOff] at hraw_le ⊢
      omega
    have hmemD : sD.mem a = sC.mem a := by
      cases h : cfg.saveRa
      · simp [sD, h, execProg]
      · simp only [sD, h, ↓reduceIte, execProg, List.foldl, execInst, Rv64State.writeMem]
        have hne : (a == sC.sp + cfg.saveRaOff) = false := beq_false_of_ne (hne_ra h)
        rw [hne]; rfl
    have haC : a < sB.sp + cfg.saveGprOff ∨ sB.sp + cfg.saveGprOff + cfg.savedGprs.length * 8 ≤ a := by
      rw [hB.1, hsA_sp]; rw [hsp_eq] at ha
      simp only [FrameConfig.rawBytes, FrameConfig.saveRaOff, FrameConfig.saveGprOff,
        FrameConfig.saveFprOff] at hraw_le ⊢
      omega
    have haB : a < sA.sp + cfg.saveFprOff ∨ sA.sp + cfg.saveFprOff + cfg.savedFprs.length * 8 ≤ a := by
      rw [hsA_sp]; rw [hsp_eq] at ha
      simp only [FrameConfig.rawBytes, FrameConfig.saveRaOff, FrameConfig.saveGprOff,
        FrameConfig.saveFprOff] at hraw_le ⊢
      omega
    rw [hmemD, hC.2.2.2.1 a haC, hB.2.2.2.1 a haB, hsA_mem]

/--
  Contract for an arbitrary function body executing between `emitPrologue cfg` and
  `emitEpilogue cfg`:
  - preserves `sp = st1.sp` and `x0 = 0`,
  - preserves the prologue's register-save area `[st1.sp + saveBase, st0.sp)`,
  - preserves caller memory `≥ st0.sp`,
  - does not clobber any callee-saved register that was NOT saved in `cfg` (nor `ra` if `!saveRa`).
-/
structure BodyRespectsFrame (cfg : FrameConfig) (st0 st1 st2 : Rv64State) : Prop where
  spEq          : st2.sp = st1.sp
  x0Zero        : st2.gpr REG_ZERO = 0
  saveMemEq     : ∀ a, st1.sp + cfg.saveBase ≤ a → a < st0.sp → st2.mem a = st1.mem a
  callerMemEq   : ∀ a, st0.sp ≤ a → st2.mem a = st1.mem a
  unsavedGprEq  : ∀ r, isCalleeSavedGpr r = true → r ∉ cfg.savedGprs → st2.gpr r = st0.gpr r
  unsavedFprEq  : ∀ f, isCalleeSavedFpr f = true → f ∉ cfg.savedFprs → st2.fpr f = st0.fpr f
  unsavedRaEq   : cfg.saveRa = false → st2.gpr REG_RA = st0.gpr REG_RA

/--
  Epilogue & Full Frame Preservation Theorem:
  For any well-formed `cfg` and any body transition `st1 ↦ st2` satisfying `BodyRespectsFrame`,
  executing `emitEpilogue cfg` on `st2` restores:
  1. `sp = st0.sp` and `Aligned16 st3.sp`,
  2. ALL 12 callee-saved GPRs `s0..s11` to their entry values `st0.gpr r`,
  3. ALL 12 callee-saved FPRs `fs0..fs11` to their entry values `st0.fpr f`,
  4. `ra` to `st0.gpr REG_RA`,
  5. `x0 = 0`,
  6. ALL return registers (`a0`, `a1`, `fa0`, `fa1`) equal to the body's computed values `st2`,
  7. ALL caller memory `addr ≥ st0.sp` equal to `st0.mem addr`.
-/
theorem epilogue_sound (cfg : FrameConfig) (hwf : cfg.Wf)
    (st0 st2 : Rv64State)
    (halign : Aligned16 st0.sp) (hle : cfg.frameBytes ≤ st0.sp)
    (hbody : BodyRespectsFrame cfg st0 (execProg (emitPrologue cfg) st0) st2) :
    let st3 := execProg (emitEpilogue cfg) st2
    st3.sp = st0.sp ∧
    Aligned16 st3.sp ∧
    (∀ r, isCalleeSavedGpr r = true → st3.gpr r = st0.gpr r) ∧
    (∀ f, isCalleeSavedFpr f = true → st3.fpr f = st0.fpr f) ∧
    st3.gpr REG_RA = st0.gpr REG_RA ∧
    st3.gpr REG_ZERO = 0 ∧
    (∀ r, isGprRetReg r = true → st3.gpr r = st2.gpr r) ∧
    (∀ f, isFprRetReg f = true → st3.fpr f = st2.fpr f) ∧
    (∀ a, st0.sp ≤ a → st3.mem a = st0.mem a) := by
  let st1 := execProg (emitPrologue cfg) st0
  have hP := prologue_sound cfg st0 halign hle
  have hst1_sp : st1.sp = st0.sp - cfg.frameBytes := hP.1
  have hraw_le : cfg.rawBytes ≤ cfg.frameBytes := cfg.rawBytes_le_frameBytes
  let eA := execProg (if cfg.saveRa then [.ldSp REG_RA cfg.saveRaOff] else []) st2
  let eB := execProg (emitRestoreGprs cfg.saveGprOff cfg.savedGprs) eA
  let eC := execProg (emitRestoreFprs cfg.saveFprOff cfg.savedFprs) eB
  let eD := execInst eC (.addiSpPos cfg.frameBytes)
  have hst3 : execProg (emitEpilogue cfg) st2 = eD := by
    simp [emitEpilogue, execProg_append, execProg_cons, execProg_nil, eA, eB, eC, eD]
  have hnozero : ∀ r ∈ cfg.savedGprs, r ≠ REG_ZERO :=
    fun r hr => (calleeSavedGpr_not_special r (hwf.gprsCallee r hr)).1
  have hnoRa : REG_RA ∉ cfg.savedGprs := by
    intro hmem
    exact (calleeSavedGpr_not_special REG_RA (hwf.gprsCallee REG_RA hmem)).2.1 rfl
  have hRaNe0 : REG_RA ≠ REG_ZERO := by decide
  have heA_sp : eA.sp = st2.sp := by
    cases h : cfg.saveRa <;> simp [eA, h, execProg, execInst, Rv64State.writeGpr, hRaNe0]
  have heA_fpr : eA.fpr = st2.fpr := by
    cases h : cfg.saveRa <;> simp [eA, h, execProg, execInst, Rv64State.writeGpr, hRaNe0]
  have heA_mem : eA.mem = st2.mem := by
    cases h : cfg.saveRa <;> simp [eA, h, execProg, execInst, Rv64State.writeGpr, hRaNe0]
  have heA_gpr_other : ∀ r, r ≠ REG_RA → eA.gpr r = st2.gpr r := by
    intro r hrne
    cases h : cfg.saveRa
    · simp [eA, h, execProg]
    · simp [eA, h, execProg, execInst, Rv64State.writeGpr, hRaNe0, hrne]
  have heA_ra : eA.gpr REG_RA = st0.gpr REG_RA := by
    cases h : cfg.saveRa
    · simp only [eA, h, Bool.false_eq_true, ↓reduceIte, execProg]
      exact hbody.unsavedRaEq h
    · simp only [eA, h, ↓reduceIte, execProg, List.foldl, execInst, Rv64State.writeGpr]
      have hbeq0 : (REG_RA == REG_ZERO) = false := by decide
      simp only [hbeq0, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
      rw [hbody.spEq]
      have hlo : st1.sp + cfg.saveBase ≤ st1.sp + cfg.saveRaOff := by
        simp only [FrameConfig.saveRaOff, FrameConfig.saveGprOff, FrameConfig.saveFprOff]; omega
      have hhi : st1.sp + cfg.saveRaOff < st0.sp := by
        rw [hst1_sp]
        simp only [FrameConfig.rawBytes, FrameConfig.raBytes, h, ↓reduceIte] at hraw_le
        omega
      rw [hbody.saveMemEq _ hlo hhi]
      exact hP.2.2.2.2.2.2.1 h
  have hB := execRestoreGprs_props cfg.saveGprOff cfg.savedGprs eA hwf.gprsNodup hnozero
  have hC := execRestoreFprs_props cfg.saveFprOff cfg.savedFprs eB hwf.fprsNodup
  have heD_sp : eD.sp = st0.sp := by
    simp only [eD, execInst]
    rw [hC.1, hB.1, heA_sp, hbody.spEq, hst1_sp]
    omega
  rw [hst3]
  refine ⟨heD_sp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [heD_sp]; exact halign
  · -- All callee-saved GPRs `s0..s11` preserved
    intro r hr
    simp only [eD, execInst]
    rw [hC.2.1]
    by_cases hmem : r ∈ cfg.savedGprs
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
      rw [hB.2.2.2.2 i hi, heA_mem, heA_sp, hbody.spEq]
      have hlo : st1.sp + cfg.saveBase ≤ st1.sp + cfg.saveGprOff + i * 8 := by
        simp only [FrameConfig.saveGprOff, FrameConfig.saveFprOff]; omega
      have hhi : st1.sp + cfg.saveGprOff + i * 8 < st0.sp := by
        rw [hst1_sp]
        simp only [FrameConfig.rawBytes, FrameConfig.saveRaOff] at hraw_le
        omega
      rw [hbody.saveMemEq _ hlo hhi]
      exact hP.2.2.2.2.2.1 i hi
    · rw [hB.2.2.2.1 r hmem]
      rw [heA_gpr_other r (calleeSavedGpr_not_special r hr).2.1]
      exact hbody.unsavedGprEq r hr hmem
  · -- All callee-saved FPRs `fs0..fs11` preserved
    intro f hf
    simp only [eD, execInst]
    by_cases hmem : f ∈ cfg.savedFprs
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
      rw [hC.2.2.2.2 i hi, hB.2.2.1, heA_mem, hB.1, heA_sp, hbody.spEq]
      have hlo : st1.sp + cfg.saveBase ≤ st1.sp + cfg.saveFprOff + i * 8 := by
        simp only [FrameConfig.saveFprOff]; omega
      have hhi : st1.sp + cfg.saveFprOff + i * 8 < st0.sp := by
        rw [hst1_sp]
        simp only [FrameConfig.rawBytes, FrameConfig.saveRaOff, FrameConfig.saveGprOff] at hraw_le
        omega
      rw [hbody.saveMemEq _ hlo hhi]
      exact hP.2.2.2.2.1 i hi
    · rw [hC.2.2.2.1 f hmem, hB.2.1, heA_fpr]
      exact hbody.unsavedFprEq f hf hmem
  · -- `ra` preserved
    simp only [eD, execInst]
    rw [hC.2.1, hB.2.2.2.1 REG_RA hnoRa, heA_ra]
  · -- `x0 = 0` preserved
    have hno0 : REG_ZERO ∉ cfg.savedGprs := by
      intro hmem
      exact hnozero REG_ZERO hmem rfl
    simp only [eD, execInst]
    rw [hC.2.1, hB.2.2.2.1 REG_ZERO hno0, heA_gpr_other REG_ZERO (by decide), hbody.x0Zero]
  · -- Return GPRs (`a0`, `a1`) untouched by epilogue
    intro r hr
    have hnotSaved : r ∉ cfg.savedGprs := by
      intro hmem
      have hc := hwf.gprsCallee r hmem
      have hnc := (gprRetReg_not_calleeSaved r hr).1
      rw [hc] at hnc; cases hnc
    simp only [eD, execInst]
    rw [hC.2.1, hB.2.2.2.1 r hnotSaved, heA_gpr_other r (gprRetReg_not_calleeSaved r hr).2.1]
  · -- Return FPRs (`fa0`, `fa1`) untouched by epilogue
    intro f hf
    have hnotSaved : f ∉ cfg.savedFprs := by
      intro hmem
      have hc := hwf.fprsCallee f hmem
      have hnc := fprRetReg_not_calleeSaved f hf
      rw [hc] at hnc; cases hnc
    simp only [eD, execInst]
    rw [hC.2.2.2.1 f hnotSaved, hB.2.1, heA_fpr]
  · -- Caller memory `≥ st0.sp` untouched
    intro a ha
    simp only [eD, execInst]
    rw [hC.2.2.1, hB.2.2.1, heA_mem, hbody.callerMemEq a ha]
    exact hP.2.2.2.2.2.2.2 a (Or.inr ha)

/-! ============================================================================
    Part 5: Compositional Callee Contract, Nested Calls & Master Soundness Theorem
    ============================================================================ -/

/--
  Abstract LP64D callee contract: any ABI-compliant callee `fn : Rv64State → Rv64State`
  entered with `Aligned16 st.sp` and `st.gpr REG_ZERO = 0` returns a state preserving
  `sp`, `Aligned16 sp`, `x0 = 0`, `ra`, all `s0..s11`, all `fs0..fs11`, and all caller
  memory at addresses `≥ st.sp`.
-/
structure CalleeContract (fn : Rv64State → Rv64State) : Prop where
  preserves :
    ∀ st, Aligned16 st.sp → st.gpr REG_ZERO = 0 →
      let st' := fn st
      st'.sp = st.sp ∧
      Aligned16 st'.sp ∧
      st'.gpr REG_ZERO = 0 ∧
      st'.gpr REG_RA = st.gpr REG_RA ∧
      (∀ r, isCalleeSavedGpr r = true → st'.gpr r = st.gpr r) ∧
      (∀ f, isCalleeSavedFpr f = true → st'.fpr f = st.fpr f) ∧
      (∀ a, st.sp ≤ a → st'.mem a = st.mem a)

/--
  Nested-Call Frame Composition Theorem:
  If a non-leaf function (`cfg.saveRa = true`) executes its prologue, then calls an arbitrary
  ABI-compliant callee `sub` (which may clobber all caller-saved registers `a0..a7`, `fa0..fa7`,
  `t0..t6`, `ft0..ft11` and freely use stack memory `< st1.sp`), then executes its epilogue,
  the outer function's `sp`, `Aligned16 sp`, `s0..s11`, `fs0..fs11`, `ra`, `x0 = 0`, and caller
  memory `≥ st0.sp` are ALL preserved, and the sub-callee's return values in `a0, a1, fa0, fa1`
  are passed through untouched.
-/
theorem nested_call_frame_sound (cfg : FrameConfig) (hwf : cfg.Wf)
    (sub : Rv64State → Rv64State) (hsub : CalleeContract sub)
    (st0 : Rv64State)
    (halign : Aligned16 st0.sp) (hle : cfg.frameBytes ≤ st0.sp)
    (hx0 : st0.gpr REG_ZERO = 0) :
    let st1 := execProg (emitPrologue cfg) st0
    let st2 := sub st1
    let st3 := execProg (emitEpilogue cfg) st2
    st3.sp = st0.sp ∧
    Aligned16 st3.sp ∧
    (∀ r, isCalleeSavedGpr r = true → st3.gpr r = st0.gpr r) ∧
    (∀ f, isCalleeSavedFpr f = true → st3.fpr f = st0.fpr f) ∧
    st3.gpr REG_RA = st0.gpr REG_RA ∧
    st3.gpr REG_ZERO = 0 ∧
    (∀ r, isGprRetReg r = true → st3.gpr r = st2.gpr r) ∧
    (∀ f, isFprRetReg f = true → st3.fpr f = st2.fpr f) ∧
    (∀ a, st0.sp ≤ a → st3.mem a = st0.mem a) := by
  let st1 := execProg (emitPrologue cfg) st0
  have hP := prologue_sound cfg st0 halign hle
  have hst1_x0 : st1.gpr REG_ZERO = 0 := by rw [hP.2.2.1]; exact hx0
  have hSub := hsub.preserves st1 hP.2.1 hst1_x0
  have hbody : BodyRespectsFrame cfg st0 st1 (sub st1) := {
    spEq := hSub.1
    x0Zero := hSub.2.2.1
    saveMemEq := fun a hlo _ => hSub.2.2.2.2.2.2 a (by omega)
    callerMemEq := fun a ha => hSub.2.2.2.2.2.2 a (by rw [hP.1]; omega)
    unsavedGprEq := fun r hr _ => by rw [hSub.2.2.2.2.1 r hr, hP.2.2.1]
    unsavedFprEq := fun f hf _ => by rw [hSub.2.2.2.2.2.1 f hf, hP.2.2.2.1]
    unsavedRaEq := fun _ => by rw [hSub.2.2.2.1, hP.2.2.1]
  }
  exact epilogue_sound cfg hwf st0 (sub st1) halign hle hbody

/--
  Master Soundness Theorem for the RISC-V 64 LP64D Calling Convention:
  Unifies:
  1. Register classification completeness & disjointness (`a0..a7`, `fa0..fa7`, `s0..s11`, `fs0..fs11`),
  2. Dual-bank parameter allocation (`a0..a7`, `fa0..fa7`, 8-byte aligned stack overflow) with
     no-duplicate locations and 0-spill guarantee for `≤ 8` integer and `≤ 8` floating-point arguments,
  3. 16-byte stack alignment (`sp % 16 = 0`) across prologue, body, nested call, and epilogue,
  4. Full callee-saved register (`s0..s11`, `fs0..fs11`, `ra`, `sp`, `x0`) and caller-memory
     preservation while passing return values (`a0`, `a1`, `fa0`, `fa1`) through unmodified.
-/
theorem rv64_lp64d_calling_convention_sound
    (sig : List AbiArgClass)
    (cfg : FrameConfig) (hwf : cfg.Wf)
    (st0 st2 : Rv64State)
    (halign : Aligned16 st0.sp) (hle : cfg.frameBytes ≤ st0.sp)
    (hbody : BodyRespectsFrame cfg st0 (execProg (emitPrologue cfg) st0) st2) :
    -- (1) Parameter placement soundness & disjointness
    (allocParams sig).1.Nodup ∧
    (∀ r, ParamLoc.gpr r ∈ (allocParams sig).1 → isGprArgReg r = true ∧ isCallerSavedGpr r = true) ∧
    (∀ f, ParamLoc.fpr f ∈ (allocParams sig).1 → isFprArgReg f = true ∧ isCallerSavedFpr f = true) ∧
    (countInt sig ≤ 8 → countF64 sig ≤ 8 → (allocParams sig).2.nextStack = 0) ∧
    -- (2) Prologue 16-byte stack alignment
    Aligned16 (execProg (emitPrologue cfg) st0).sp ∧
    -- (3) Full epilogue preservation of sp, s0..s11, fs0..fs11, ra, x0, return regs, caller mem
    (let st3 := execProg (emitEpilogue cfg) st2
     st3.sp = st0.sp ∧
     Aligned16 st3.sp ∧
     (∀ r, isCalleeSavedGpr r = true → st3.gpr r = st0.gpr r) ∧
     (∀ f, isCalleeSavedFpr f = true → st3.fpr f = st0.fpr f) ∧
     st3.gpr REG_RA = st0.gpr REG_RA ∧
     st3.gpr REG_ZERO = 0 ∧
     (∀ r, isGprRetReg r = true → st3.gpr r = st2.gpr r) ∧
     (∀ f, isFprRetReg f = true → st3.fpr f = st2.fpr f) ∧
     (∀ a, st0.sp ≤ a → st3.mem a = st0.mem a)) := by
  have hA := allocParams_sound sig
  have hP := prologue_sound cfg st0 halign hle
  have hE := epilogue_sound cfg hwf st0 st2 halign hle hbody
  refine ⟨hA.1, ?_, ?_, ?_, hP.2.1, hE⟩
  · intro r hmem
    have harg := hA.2.1 r hmem
    exact ⟨harg, gprArgReg_is_callerSaved r harg⟩
  · intro f hmem
    have harg := hA.2.2 f hmem
    exact ⟨harg, fprArgReg_is_callerSaved f harg⟩
  · intro hi hf
    exact (allocParams_dual_bank_zero_spill sig hi hf).1

/-! ============================================================================
    Part 6: Constructive Negative-Control Counterexample / Refutation Theorems
    ============================================================================ -/

/-- Baseline well-formed state with `sp = 4096` (16-byte aligned) and distinct register seeds. -/
def baseState : Rv64State := {
  gpr := fun r => if r == REG_ZERO then 0#64 else BitVec.ofNat 64 (0x1000 + r.val)
  fpr := fun f => BitVec.ofNat 64 (0x2000 + f.val)
  sp  := 4096
  mem := fun _ => 0#64
}

/--
  Negative Control 1:
  Subtracting an 8-byte (non-16-byte-aligned) frame size from a 16-byte aligned `sp = 4096`
  violates the LP64D 16-byte stack alignment invariant (`4088 % 16 = 8 ≠ 0`).
-/
theorem neg_ctrl_unaligned_frame_breaks_sp_align16 :
    ¬ Aligned16 (execInst baseState (.addiSpNeg 8)).sp := by
  unfold Aligned16
  decide

/--
  Negative Control 2:
  If a callee body clobbers callee-saved `s0` without `REG_S0` being included in `cfg.savedGprs`,
  the epilogue fails to preserve `s0` across the call.
-/
theorem neg_ctrl_unsaved_s0_clobbered_by_body :
    let cfg : FrameConfig := {
      saveRa := true, savedGprs := [REG_S1], savedFprs := [], localBytes := 0, outArgBytes := 0
    }
    let st1 := execProg (emitPrologue cfg) baseState
    let st2 := execInst st1 (.liGpr REG_S0 0xDEAD#64)
    let st3 := execProg (emitEpilogue cfg) st2
    st3.gpr REG_S0 ≠ baseState.gpr REG_S0 := by
  decide

/--
  Negative Control 3:
  If a callee body clobbers callee-saved `fs0` without `FREG_FS0` being included in `cfg.savedFprs`,
  the epilogue fails to preserve `fs0` across the call.
-/
theorem neg_ctrl_unsaved_fs0_clobbered_by_body :
    let cfg : FrameConfig := {
      saveRa := true, savedGprs := [], savedFprs := [FREG_FS1], localBytes := 0, outArgBytes := 0
    }
    let st1 := execProg (emitPrologue cfg) baseState
    let st2 := execInst st1 (.fliFpr FREG_FS0 0xBEEF#64)
    let st3 := execProg (emitEpilogue cfg) st2
    st3.fpr FREG_FS0 ≠ baseState.fpr FREG_FS0 := by
  decide

/--
  Negative Control 4:
  A 9th integer argument cannot be placed in any integer argument register `a0..a7`;
  LP64D forces it to spill to stack slot 0 (`ParamLoc.stack 0`).
-/
theorem neg_ctrl_ninth_int_arg_cannot_fit_in_gpr :
    let sig9 : List AbiArgClass := List.replicate 9 .int64
    let locs := (allocParams sig9).1
    locs[8]? = some (.stack 0) ∧ ¬ (∃ r : GprIdx, locs[8]? = some (.gpr r)) := by
  constructor
  · rfl
  · rintro ⟨r, hr⟩
    cases hr

/--
  Negative Control 5:
  If a buggy frame configuration violates `FrameConfig.Wf` by placing caller-saved return
  register `a0` in `savedGprs`, the epilogue clobbers the function's computed return value.
-/
theorem neg_ctrl_saving_a0_clobbers_return_value :
    let badCfg : FrameConfig := {
      saveRa := true, savedGprs := [REG_A0], savedFprs := [], localBytes := 0, outArgBytes := 0
    }
    let st1 := execProg (emitPrologue badCfg) baseState
    let retVal : Word64 := 0x42424242#64
    let st2 := execInst st1 (.liGpr REG_A0 retVal)
    let st3 := execProg (emitEpilogue badCfg) st2
    st3.gpr REG_A0 ≠ retVal := by
  decide

/-! ============================================================================
    Part 7: Kernel-Checked Executable Witnesses (`rfl`)
    ============================================================================ -/

/-- Witness 1: 9 `int64` + 9 `f64` signature fills `a0..a7`, `fa0..fa7`, and spills the
    9th int and 9th f64 to stack slots 0 and 1 (since `a0..a7` are already exhausted). -/
def witnessMixedSig : List AbiArgClass :=
  [.int64, .f64, .int64, .f64, .int64, .f64, .int64, .f64,
   .int64, .f64, .int64, .f64, .int64, .f64, .int64, .f64,
   .int64, .f64]

theorem witness_mixed_18_arg_placement :
    (allocParams witnessMixedSig).1 =
      [.gpr REG_A0, .fpr FREG_FA0, .gpr REG_A1, .fpr FREG_FA1,
       .gpr REG_A2, .fpr FREG_FA2, .gpr REG_A3, .fpr FREG_FA3,
       .gpr REG_A4, .fpr FREG_FA4, .gpr REG_A5, .fpr FREG_FA5,
       .gpr REG_A6, .fpr FREG_FA6, .gpr REG_A7, .fpr FREG_FA7,
       .stack 0, .stack 1] ∧
    (allocParams witnessMixedSig).2 = { nextGpr := 8, nextFpr := 8, nextStack := 2 } :=
  ⟨rfl, rfl⟩

/-- Witness 2: 9 `f64` arguments with 0 `int64` arguments — the 9th `f64` falls back to `a0`
    per the RV64 LP64D hardware floating-point calling convention before spilling to stack. -/
theorem witness_9_f64_falls_back_to_a0 :
    (allocParams (List.replicate 9 .f64)).1 =
      [.fpr FREG_FA0, .fpr FREG_FA1, .fpr FREG_FA2, .fpr FREG_FA3,
       .fpr FREG_FA4, .fpr FREG_FA5, .fpr FREG_FA6, .fpr FREG_FA7,
       .gpr REG_A0] :=
  rfl

/-- Witness 3: Full-frame save/clobber/restore of all 12 `s0..s11`, `ra`, and return in `a0`/`fa0`. -/
def witnessFullCfg : FrameConfig := {
  saveRa      := true
  savedGprs   := CALLEE_SAVED_GPRS
  savedFprs   := [FREG_FS0, FREG_FS1]
  localBytes  := 24
  outArgBytes := 16
}

def witnessBodyProg : List Rv64Inst :=
  [.liGpr REG_S0 0x11#64, .liGpr REG_S1 0x22#64, .liGpr REG_S11 0x33#64,
   .fliFpr FREG_FS0 0x44#64, .liGpr REG_RA 0x9999#64,
   .liGpr REG_A0 0xCAFEBABE#64, .fliFpr FREG_FA0 0x3FF0000000000000#64]

def witnessFinalState : Rv64State :=
  execProg (emitEpilogue witnessFullCfg)
    (execProg witnessBodyProg
      (execProg (emitPrologue witnessFullCfg) baseState))

theorem witness_full_frame_roundtrip :
    witnessFullCfg.frameBytes = 160 ∧
    witnessFullCfg.frameBytes % 16 = 0 ∧
    witnessFinalState.sp = 4096 ∧
    witnessFinalState.sp % 16 = 0 ∧
    witnessFinalState.gpr REG_RA = baseState.gpr REG_RA ∧
    witnessFinalState.gpr REG_S0 = baseState.gpr REG_S0 ∧
    witnessFinalState.gpr REG_S1 = baseState.gpr REG_S1 ∧
    witnessFinalState.gpr REG_S11 = baseState.gpr REG_S11 ∧
    witnessFinalState.fpr FREG_FS0 = baseState.fpr FREG_FS0 ∧
    witnessFinalState.gpr REG_A0 = 0xCAFEBABE#64 ∧
    witnessFinalState.fpr FREG_FA0 = 0x3FF0000000000000#64 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end ZedVerify.Rv64Lp64dCallingConventionSound

/-! ============================================================================
    Part 8: Zero-Trust Kernel Axiom Audits
    ============================================================================ -/

#print axioms ZedVerify.Rv64Lp64dCallingConventionSound.allocParams_sound
#print axioms ZedVerify.Rv64Lp64dCallingConventionSound.prologue_sound
#print axioms ZedVerify.Rv64Lp64dCallingConventionSound.epilogue_sound
#print axioms ZedVerify.Rv64Lp64dCallingConventionSound.nested_call_frame_sound
#print axioms ZedVerify.Rv64Lp64dCallingConventionSound.neg_ctrl_unaligned_frame_breaks_sp_align16
#print axioms ZedVerify.Rv64Lp64dCallingConventionSound.neg_ctrl_unsaved_s0_clobbered_by_body
#print axioms ZedVerify.Rv64Lp64dCallingConventionSound.neg_ctrl_unsaved_fs0_clobbered_by_body
#print axioms ZedVerify.Rv64Lp64dCallingConventionSound.neg_ctrl_ninth_int_arg_cannot_fit_in_gpr
#print axioms ZedVerify.Rv64Lp64dCallingConventionSound.neg_ctrl_saving_a0_clobbers_return_value
#print axioms ZedVerify.Rv64Lp64dCallingConventionSound.rv64_lp64d_calling_convention_sound
