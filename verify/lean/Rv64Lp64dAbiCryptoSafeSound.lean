/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  RISC-V RV64 LP64D Unified Parameter Placement (B7/R4) &
  `@cryptosafe` Complete Epilogue Erasure (R2)

  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/Rv64Lp64dAbiCryptoSafeSound.lean
  Mirrors:
    - `zed/selfhost/stage1_driver/riscv64_lp64d_abi.zed` (B7/R4 unified LP64D ABI allocator)
    - `zed/selfhost/stage1_driver/riscv64_bridge.zed` &
      `zed/selfhost/stage1_driver/riscv64_bridge_helpers.zed` (R2 `@cryptosafe` epilogue erasure)

  Standalone (zero imports beyond Lean 4 `Init`), zero-trust checked with:
    lean --trust=0 -DwarningAsError=true verify/lean/Rv64Lp64dAbiCryptoSafeSound.lean
-/

namespace ZedVerify.Rv64Lp64dAbiCryptoSafeSound

/-! ============================================================================
    Part 1: RV64 Architectural Primitives & LP64D Register Partitions
    ============================================================================ -/

/-- 64-bit architectural word (GPR value, IEEE-754 `f64` raw bit-pattern, or stack word). -/
abbrev Word64 := BitVec 64

/-- 5-bit RV64 integer register index (`x0`..`x31`). -/
abbrev GprIdx := Fin 32

/-- 5-bit RV64 floating-point register index (`f0`..`f31`). -/
abbrev FprIdx := Fin 32

-- Canonical RV64 LP64D GPR indices
def REG_ZERO : GprIdx := ⟨0, by decide⟩
def REG_RA   : GprIdx := ⟨1, by decide⟩
def REG_SP   : GprIdx := ⟨2, by decide⟩
def REG_GP   : GprIdx := ⟨3, by decide⟩
def REG_TP   : GprIdx := ⟨4, by decide⟩
def REG_A0   : GprIdx := ⟨10, by decide⟩
def REG_A7   : GprIdx := ⟨17, by decide⟩

-- Canonical RV64 LP64D FPR indices
def FREG_FA0 : FprIdx := ⟨10, by decide⟩
def FREG_FA7 : FprIdx := ⟨17, by decide⟩

/-- 8-byte stack slot width on RV64 LP64D. -/
def SLOT_BYTES : Nat := 8

/-- Byte offset from `sp` of 8-byte aligned stack slot `slot`. -/
def stackByteOffset (slot : Nat) : Nat := slot * SLOT_BYTES

theorem stackByteOffset_aligned8 (slot : Nat) : stackByteOffset slot % 8 = 0 := by
  simp [stackByteOffset, SLOT_BYTES]

/-- True iff `r` is an LP64D integer argument register (`a0..a7` = `x10..x17`). -/
def isGprArgReg (r : GprIdx) : Bool :=
  10 ≤ r.val && r.val ≤ 17

/-- True iff `f` is an LP64D floating-point argument register (`fa0..fa7` = `f10..f17`). -/
def isFprArgReg (f : FprIdx) : Bool :=
  10 ≤ f.val && f.val ≤ 17

/-- Special architectural GPRs (`x0`, `ra`, `sp`, `gp`, `tp`). -/
def isSpecialGpr (r : GprIdx) : Bool :=
  r.val ≤ 4

/-- LP64D caller-saved GPRs (`t0..t2` = `x5..x7`, `a0..a7` = `x10..x17`, `t3..t6` = `x28..x31`). -/
def isCallerSavedGpr (r : GprIdx) : Bool :=
  (5 ≤ r.val && r.val ≤ 7) || (10 ≤ r.val && r.val ≤ 17) || (28 ≤ r.val)

/-- LP64D callee-saved GPRs (`s0..s1` = `x8..x9`, `s2..s11` = `x18..x27`). -/
def isCalleeSavedGpr (r : GprIdx) : Bool :=
  (8 ≤ r.val && r.val ≤ 9) || (18 ≤ r.val && r.val ≤ 27)

/-- LP64D caller-saved FPRs (`ft0..ft7` = `f0..f7`, `fa0..fa7` = `f10..f17`, `ft8..ft11` = `f28..f31`). -/
def isCallerSavedFpr (f : FprIdx) : Bool :=
  (f.val ≤ 7) || (10 ≤ f.val && f.val ≤ 17) || (28 ≤ f.val)

/-- LP64D callee-saved FPRs (`fs0..fs1` = `f8..f9`, `fs2..fs11` = `f18..f27`). -/
def isCalleeSavedFpr (f : FprIdx) : Bool :=
  (8 ≤ f.val && f.val ≤ 9) || (18 ≤ f.val && f.val ≤ 27)

theorem gpr_partition_exhaustive (r : GprIdx) :
    isSpecialGpr r = true ∨ isCallerSavedGpr r = true ∨ isCalleeSavedGpr r = true := by
  revert r; decide

theorem gpr_caller_callee_disjoint (r : GprIdx) :
    !(isCallerSavedGpr r && isCalleeSavedGpr r) = true := by
  revert r; decide

theorem gpr_caller_special_disjoint (r : GprIdx) :
    !(isCallerSavedGpr r && isSpecialGpr r) = true := by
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

theorem regA0_isCallerSaved : isCallerSavedGpr REG_A0 = true := by decide
theorem fregFa0_isCallerSaved : isCallerSavedFpr FREG_FA0 = true := by decide

/-! ============================================================================
    Part 2: B7/R4 LP64D Unified Parameter Placement Allocator
    ============================================================================ -/

/-- Scalar parameter class under RV64 LP64D. -/
inductive ArgKind where
  | int64
  | f64
  deriving DecidableEq, Repr

/-- Physical ABI location assigned to a single argument. -/
inductive ParamLoc where
  | gpr (r : GprIdx)
  | fpr (f : FprIdx)
  | stack (slot : Nat)
  deriving DecidableEq, Repr

/-- Transfer instruction kind for caller marshaling / callee unmarshaling. -/
inductive TransferMode where
  | gprDirect      -- integer arg in `a0..a7`
  | fprDirect      -- 1st..8th `f64` arg in `fa0..fa7`
  | fmvFprToGpr    -- 9th+ `f64` arg in free `a0..a7` via `fmv.x.d` / `fmv.d.x`
  | stackWord      -- integer arg on 8-byte aligned stack slot (`sd` / `ld`)
  | stackFloat     -- `f64` arg on 8-byte aligned stack slot (`fsd` / `fld`)
  deriving DecidableEq, Repr

/-- Complete ABI placement record for one parameter. -/
structure ParamPlacement where
  kind : ArgKind
  loc  : ParamLoc
  mode : TransferMode
  deriving DecidableEq, Repr

/-- Unified LP64D allocator state `(gn, fi, sn)`. -/
structure AbiState where
  gn : Nat  -- integer argument registers consumed (`0..8`)
  fi : Nat  -- floating-point argument registers consumed (`0..8`)
  sn : Nat  -- 8-byte stack slots consumed (`0, 1, ...`)
  deriving DecidableEq, Repr

/-- Initial empty LP64D allocator state. -/
def AbiState.init : AbiState := ⟨0, 0, 0⟩

/--
  Unified LP64D single-parameter placement step (B7/R4):
  - `int64`: uses next free `a0..a7` (`gn < 8`), else next 8-byte stack slot `sn`.
  - `f64`: uses next free `fa0..fa7` (`fi < 8`), else next free `a0..a7` (`gn < 8`)
    via `fmv.x.d`/`fmv.d.x`, else next 8-byte stack slot `sn`.
-/
def allocOne (st : AbiState) (k : ArgKind) : ParamPlacement × AbiState :=
  match k with
  | .int64 =>
    if h : st.gn < 8 then
      (⟨.int64, .gpr ⟨10 + st.gn, by omega⟩, .gprDirect⟩, { st with gn := st.gn + 1 })
    else
      (⟨.int64, .stack st.sn, .stackWord⟩, { st with sn := st.sn + 1 })
  | .f64 =>
    if h1 : st.fi < 8 then
      (⟨.f64, .fpr ⟨10 + st.fi, by omega⟩, .fprDirect⟩, { st with fi := st.fi + 1 })
    else if h2 : st.gn < 8 then
      (⟨.f64, .gpr ⟨10 + st.gn, by omega⟩, .fmvFprToGpr⟩, { st with gn := st.gn + 1 })
    else
      (⟨.f64, .stack st.sn, .stackFloat⟩, { st with sn := st.sn + 1 })

/-- Allocates LP64D placements for an entire parameter signature from state `st`. -/
def allocParamsFrom (st : AbiState) : List ArgKind → List ParamPlacement × AbiState
  | [] => ([], st)
  | k :: ks =>
    let (p, st1) := allocOne st k
    let (ps, st2) := allocParamsFrom st1 ks
    (p :: ps, st2)

/-- Top-level unified LP64D parameter placement list. -/
def allocParams (sig : List ArgKind) : List ParamPlacement :=
  (allocParamsFrom AbiState.init sig).1

/-- Final LP64D allocator state after placing `sig`. -/
def allocFinalState (sig : List ArgKind) : AbiState :=
  (allocParamsFrom AbiState.init sig).2

/-- Well-formedness invariant on `AbiState`: register counters never exceed 8. -/
def AbiState.Wf (st : AbiState) : Prop :=
  st.gn ≤ 8 ∧ st.fi ≤ 8

theorem abiState_init_wf : AbiState.init.Wf := by
  exact ⟨by decide, by decide⟩

/-- A `ParamLoc` lies strictly at or above the current watermarks of `st`. -/
def LocGeState (st : AbiState) : ParamLoc → Prop
  | .gpr r   => 10 + st.gn ≤ r.val ∧ r.val ≤ 17
  | .fpr f   => 10 + st.fi ≤ f.val ∧ f.val ≤ 17
  | .stack s => st.sn ≤ s

/-- A `ParamLoc` lies strictly below the watermarks of `st` (within the used LP64D resource range). -/
def InUsedRange (st : AbiState) : ParamLoc → Prop
  | .gpr r   => 10 ≤ r.val ∧ r.val < 10 + st.gn
  | .fpr f   => 10 ≤ f.val ∧ f.val < 10 + st.fi
  | .stack s => s < st.sn

/-- A `ParamLoc` is strictly valid under LP64D (in `a0..a7`, `fa0..fa7`, or an 8-byte stack slot). -/
def ValidLoc : ParamLoc → Prop
  | .gpr r   => isGprArgReg r = true
  | .fpr f   => isFprArgReg f = true
  | .stack s => stackByteOffset s % 8 = 0

theorem allocOne_wf (st : AbiState) (k : ArgKind) (hwf : st.Wf) :
    (allocOne st k).2.Wf := by
  rcases hwf with ⟨hgn, hfi⟩
  cases k with
  | int64 =>
    simp only [allocOne]
    split <;> exact ⟨by dsimp only; omega, by dsimp only; omega⟩
  | f64 =>
    simp only [allocOne]
    split
    · exact ⟨by dsimp only; omega, by dsimp only; omega⟩
    · split <;> exact ⟨by dsimp only; omega, by dsimp only; omega⟩

theorem allocOne_mono (st : AbiState) (k : ArgKind) :
    st.gn ≤ (allocOne st k).2.gn ∧
    st.fi ≤ (allocOne st k).2.fi ∧
    st.sn ≤ (allocOne st k).2.sn := by
  cases k with
  | int64 =>
    simp only [allocOne]
    split <;> exact ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩
  | f64 =>
    simp only [allocOne]
    split
    · exact ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩
    · split <;> exact ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩

theorem allocOne_kind (st : AbiState) (k : ArgKind) :
    (allocOne st k).1.kind = k := by
  cases k with
  | int64 =>
    simp only [allocOne]
    split <;> rfl
  | f64 =>
    simp only [allocOne]
    split
    · rfl
    · split <;> rfl

theorem allocOne_validLoc (st : AbiState) (k : ArgKind) :
    ValidLoc (allocOne st k).1.loc := by
  cases k with
  | int64 =>
    simp only [allocOne]
    split
    · simp only [ValidLoc, isGprArgReg, Bool.and_eq_true, decide_eq_true_eq]
      omega
    · exact stackByteOffset_aligned8 st.sn
  | f64 =>
    simp only [allocOne]
    split
    · simp only [ValidLoc, isFprArgReg, Bool.and_eq_true, decide_eq_true_eq]
      omega
    · split
      · simp only [ValidLoc, isGprArgReg, Bool.and_eq_true, decide_eq_true_eq]
        omega
      · exact stackByteOffset_aligned8 st.sn

theorem allocOne_locGe (st : AbiState) (k : ArgKind) :
    LocGeState st (allocOne st k).1.loc := by
  cases k with
  | int64 =>
    simp only [allocOne]
    split
    · simp only [LocGeState]; omega
    · simp only [LocGeState]; omega
  | f64 =>
    simp only [allocOne]
    split
    · simp only [LocGeState]; omega
    · split
      · simp only [LocGeState]; omega
      · simp only [LocGeState]; omega

theorem allocOne_strictly_below_next (st : AbiState) (k : ArgKind) :
    ¬ LocGeState (allocOne st k).2 (allocOne st k).1.loc := by
  cases k with
  | int64 =>
    simp only [allocOne]
    split
    · simp only [LocGeState]; omega
    · simp only [LocGeState]; omega
  | f64 =>
    simp only [allocOne]
    split
    · simp only [LocGeState]; omega
    · split
      · simp only [LocGeState]; omega
      · simp only [LocGeState]; omega

theorem allocOne_inUsedRange_next (st : AbiState) (k : ArgKind) :
    InUsedRange (allocOne st k).2 (allocOne st k).1.loc := by
  cases k with
  | int64 =>
    simp only [allocOne]
    split
    · simp only [InUsedRange]; omega
    · simp only [InUsedRange]; omega
  | f64 =>
    simp only [allocOne]
    split
    · simp only [InUsedRange]; omega
    · split
      · simp only [InUsedRange]; omega
      · simp only [InUsedRange]; omega

theorem locGeState_of_le {st1 st2 : AbiState} {loc : ParamLoc}
    (hgn : st1.gn ≤ st2.gn) (hfi : st1.fi ≤ st2.fi) (hsn : st1.sn ≤ st2.sn)
    (h : LocGeState st2 loc) : LocGeState st1 loc := by
  cases loc with
  | gpr r   => simp only [LocGeState] at h ⊢; omega
  | fpr f   => simp only [LocGeState] at h ⊢; omega
  | stack s => simp only [LocGeState] at h ⊢; omega

theorem inUsedRange_of_le {st1 st2 : AbiState} {loc : ParamLoc}
    (hgn : st1.gn ≤ st2.gn) (hfi : st1.fi ≤ st2.fi) (hsn : st1.sn ≤ st2.sn)
    (h : InUsedRange st1 loc) : InUsedRange st2 loc := by
  cases loc with
  | gpr r   => simp only [InUsedRange] at h ⊢; omega
  | fpr f   => simp only [InUsedRange] at h ⊢; omega
  | stack s => simp only [InUsedRange] at h ⊢; omega

theorem allocParamsFrom_length (st : AbiState) (sig : List ArgKind) :
    (allocParamsFrom st sig).1.length = sig.length := by
  induction sig generalizing st with
  | nil => rfl
  | cons k ks ih =>
    simp only [allocParamsFrom, List.length_cons]
    exact congrArg Nat.succ (ih (allocOne st k).2)

theorem allocParams_length (sig : List ArgKind) :
    (allocParams sig).length = sig.length :=
  allocParamsFrom_length AbiState.init sig

theorem allocParamsFrom_mono (st : AbiState) (sig : List ArgKind) :
    st.gn ≤ (allocParamsFrom st sig).2.gn ∧
    st.fi ≤ (allocParamsFrom st sig).2.fi ∧
    st.sn ≤ (allocParamsFrom st sig).2.sn := by
  induction sig generalizing st with
  | nil => exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩
  | cons k ks ih =>
    have h1 := allocOne_mono st k
    have h2 := ih (allocOne st k).2
    simp only [allocParamsFrom]
    exact ⟨Nat.le_trans h1.1 h2.1, Nat.le_trans h1.2.1 h2.2.1, Nat.le_trans h1.2.2 h2.2.2⟩

theorem allocParamsFrom_wf (st : AbiState) (sig : List ArgKind) (hwf : st.Wf) :
    (allocParamsFrom st sig).2.Wf := by
  induction sig generalizing st with
  | nil => exact hwf
  | cons k ks ih =>
    simp only [allocParamsFrom]
    exact ih (allocOne st k).2 (allocOne_wf st k hwf)

theorem allocParamsFrom_mem_locGe (st : AbiState) (sig : List ArgKind) :
    ∀ p ∈ (allocParamsFrom st sig).1, LocGeState st p.loc := by
  induction sig generalizing st with
  | nil => intro p hp; cases hp
  | cons k ks ih =>
    intro p hp
    simp only [allocParamsFrom, List.mem_cons] at hp
    rcases hp with rfl | hmem
    · exact allocOne_locGe st k
    · have hmono := allocOne_mono st k
      exact locGeState_of_le hmono.1 hmono.2.1 hmono.2.2 (ih (allocOne st k).2 p hmem)

theorem allocParamsFrom_mem_inUsedRange (st : AbiState) (sig : List ArgKind) :
    ∀ p ∈ (allocParamsFrom st sig).1, InUsedRange (allocParamsFrom st sig).2 p.loc := by
  induction sig generalizing st with
  | nil => intro p hp; cases hp
  | cons k ks ih =>
    intro p hp
    simp only [allocParamsFrom, List.mem_cons] at hp
    rcases hp with rfl | hmem
    · have hmono := allocParamsFrom_mono (allocOne st k).2 ks
      exact inUsedRange_of_le hmono.1 hmono.2.1 hmono.2.2 (allocOne_inUsedRange_next st k)
    · exact ih (allocOne st k).2 p hmem

theorem allocParamsFrom_mem_validLoc (st : AbiState) (sig : List ArgKind) :
    ∀ p ∈ (allocParamsFrom st sig).1, ValidLoc p.loc := by
  induction sig generalizing st with
  | nil => intro p hp; cases hp
  | cons k ks ih =>
    intro p hp
    simp only [allocParamsFrom, List.mem_cons] at hp
    rcases hp with rfl | hmem
    · exact allocOne_validLoc st k
    · exact ih (allocOne st k).2 p hmem

/-- Pairwise distinctness of all locations produced by `allocParamsFrom`. -/
theorem allocParamsFrom_pairwise_ne (st : AbiState) (sig : List ArgKind) :
    ((allocParamsFrom st sig).1.map ParamPlacement.loc).Pairwise (· ≠ ·) := by
  induction sig generalizing st with
  | nil => simp [allocParamsFrom]
  | cons k ks ih =>
    simp only [allocParamsFrom, List.map_cons, List.pairwise_cons]
    constructor
    · intro loc hloc
      rw [List.mem_map] at hloc
      rcases hloc with ⟨p, hp, rfl⟩
      have hge := allocParamsFrom_mem_locGe (allocOne st k).2 ks p hp
      have hnot := allocOne_strictly_below_next st k
      intro heq
      rw [← heq] at hge
      exact hnot hge
    · exact ih (allocOne st k).2

/-- Helper: `List.Pairwise (· ≠ ·)` implies index-level injectivity. -/
theorem pairwise_ne_getElem {α : Type} {l : List α} (hp : l.Pairwise (· ≠ ·))
    {i j : Nat} (hi : i < l.length) (hj : j < l.length) (hij : i ≠ j) :
    l[i] ≠ l[j] := by
  induction l generalizing i j with
  | nil => cases hi
  | cons x xs ih =>
    rw [List.pairwise_cons] at hp
    cases i with
    | zero =>
      cases j with
      | zero => exact absurd rfl hij
      | succ j' =>
        have hj' : j' < xs.length := Nat.lt_of_succ_lt_succ hj
        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        exact hp.1 xs[j'] (List.getElem_mem hj')
    | succ i' =>
      cases j with
      | zero =>
        have hi' : i' < xs.length := Nat.lt_of_succ_lt_succ hi
        simp only [List.getElem_cons_succ, List.getElem_cons_zero]
        exact Ne.symm (hp.1 xs[i'] (List.getElem_mem hi'))
      | succ j' =>
        simp only [List.getElem_cons_succ]
        exact ih hp.2 (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) (by omega)

/--
  **B7/R4 Collision-Freedom / Injectivity**:
  No two distinct arguments `i ≠ j` in any signature ever map to the same LP64D location.
-/
theorem allocParams_injective (sig : List ArgKind)
    {i j : Nat} (hi : i < (allocParams sig).length) (hj : j < (allocParams sig).length)
    (hij : i ≠ j) :
    (allocParams sig)[i].loc ≠ (allocParams sig)[j].loc := by
  have hp : ((allocParams sig).map ParamPlacement.loc).Pairwise (· ≠ ·) :=
    allocParamsFrom_pairwise_ne AbiState.init sig
  have hi' : i < ((allocParams sig).map ParamPlacement.loc).length := by
    rw [List.length_map]; exact hi
  have hj' : j < ((allocParams sig).map ParamPlacement.loc).length := by
    rw [List.length_map]; exact hj
  have hne := pairwise_ne_getElem hp hi' hj' hij
  rw [List.getElem_map, List.getElem_map] at hne
  exact hne

/-- Surjectivity helper: every location strictly between `st` and `stFinal` is emitted. -/
theorem allocParamsFrom_surjective (st : AbiState) (sig : List ArgKind)
    (loc : ParamLoc)
    (hge : LocGeState st loc)
    (hlt : InUsedRange (allocParamsFrom st sig).2 loc) :
    ∃ p ∈ (allocParamsFrom st sig).1, p.loc = loc := by
  induction sig generalizing st with
  | nil =>
    simp only [allocParamsFrom] at hlt
    cases loc with
    | gpr r   => simp only [LocGeState, InUsedRange] at hge hlt; omega
    | fpr f   => simp only [LocGeState, InUsedRange] at hge hlt; omega
    | stack s => simp only [LocGeState, InUsedRange] at hge hlt; omega
  | cons k ks ih =>
    simp only [allocParamsFrom] at hlt ⊢
    by_cases heq : (allocOne st k).1.loc = loc
    · exact ⟨(allocOne st k).1, List.mem_cons_self, heq⟩
    · have hge1 : LocGeState (allocOne st k).2 loc := by
        cases k with
        | int64 =>
          simp only [allocOne] at heq ⊢
          split at heq
          · rename_i h
            simp only [h, ↓reduceDIte]
            cases loc with
            | gpr r =>
              simp only [LocGeState] at hge ⊢
              have hne : r.val ≠ 10 + st.gn := by
                intro hv
                apply heq
                dsimp only
                congr 1
                exact Fin.ext (a := (⟨10 + st.gn, by omega⟩ : GprIdx)) (b := r) hv.symm
              omega
            | fpr f   => exact hge
            | stack s => exact hge
          · rename_i h
            simp only [h, ↓reduceDIte]
            cases loc with
            | gpr r   => exact hge
            | fpr f   => exact hge
            | stack s =>
              simp only [LocGeState] at hge ⊢
              have hne : s ≠ st.sn := by
                intro hv
                apply heq
                exact congrArg ParamLoc.stack hv.symm
              omega
        | f64 =>
          simp only [allocOne] at heq ⊢
          split at heq
          · rename_i h1
            simp only [h1, ↓reduceDIte]
            cases loc with
            | gpr r => exact hge
            | fpr f =>
              simp only [LocGeState] at hge ⊢
              have hne : f.val ≠ 10 + st.fi := by
                intro hv
                apply heq
                dsimp only
                congr 1
                exact Fin.ext (a := (⟨10 + st.fi, by omega⟩ : FprIdx)) (b := f) hv.symm
              omega
            | stack s => exact hge
          · rename_i h1
            simp only [h1, ↓reduceDIte]
            split at heq
            · rename_i h2
              simp only [h2, ↓reduceDIte]
              cases loc with
              | gpr r =>
                simp only [LocGeState] at hge ⊢
                have hne : r.val ≠ 10 + st.gn := by
                  intro hv
                  apply heq
                  dsimp only
                  congr 1
                  exact Fin.ext (a := (⟨10 + st.gn, by omega⟩ : GprIdx)) (b := r) hv.symm
                omega
              | fpr f   => exact hge
              | stack s => exact hge
            · rename_i h2
              simp only [h2, ↓reduceDIte]
              cases loc with
              | gpr r   => exact hge
              | fpr f   => exact hge
              | stack s =>
                simp only [LocGeState] at hge ⊢
                have hne : s ≠ st.sn := by
                  intro hv
                  apply heq
                  exact congrArg ParamLoc.stack hv.symm
                omega
      rcases ih (allocOne st k).2 hge1 hlt with ⟨p, hp, rfl⟩
      exact ⟨p, List.mem_cons_of_mem _ hp, rfl⟩

/--
  **B7/R4 Bijectivity onto Used LP64D Resource Set**:
  For every signature `sig`, every location in `InUsedRange (allocFinalState sig)` is
  assigned to a UNIQUE parameter index `i < sig.length`, and every parameter index maps
  into `InUsedRange (allocFinalState sig)` with a valid LP64D location.
-/
theorem allocParams_bijective_used_range (sig : List ArgKind) :
    (∀ i (hi : i < (allocParams sig).length),
      InUsedRange (allocFinalState sig) (allocParams sig)[i].loc ∧
      ValidLoc (allocParams sig)[i].loc) ∧
    (∀ loc, InUsedRange (allocFinalState sig) loc →
      ∃ i, ∃ (hi : i < (allocParams sig).length),
        (allocParams sig)[i].loc = loc ∧
        ∀ j (hj : j < (allocParams sig).length), (allocParams sig)[j].loc = loc → j = i) := by
  constructor
  · intro i hi
    have hmem : (allocParams sig)[i] ∈ allocParams sig := List.getElem_mem hi
    exact ⟨allocParamsFrom_mem_inUsedRange AbiState.init sig _ hmem,
           allocParamsFrom_mem_validLoc AbiState.init sig _ hmem⟩
  · intro loc hloc
    have ⟨hgn, hfi⟩ := allocParamsFrom_wf AbiState.init sig abiState_init_wf
    have hge0 : LocGeState AbiState.init loc := by
      simp only [allocFinalState] at hloc
      cases loc with
      | gpr r =>
        simp only [InUsedRange] at hloc
        simp only [LocGeState, AbiState.init]
        omega
      | fpr f =>
        simp only [InUsedRange] at hloc
        simp only [LocGeState, AbiState.init]
        omega
      | stack s =>
        simp only [LocGeState, AbiState.init]
        omega
    rcases allocParamsFrom_surjective AbiState.init sig loc hge0 hloc with ⟨p, hp, hploc⟩
    rcases List.getElem_of_mem hp with ⟨i, hi, rfl⟩
    refine ⟨i, hi, hploc, ?_⟩
    intro j hj hjloc
    by_cases hji : j = i
    · exact hji
    · exfalso
      exact allocParams_injective sig hj hi hji (hjloc.trans hploc.symm)

/-- Count of `int64` arguments in `sig`. -/
def intCount : List ArgKind → Nat
  | [] => 0
  | .int64 :: ks => 1 + intCount ks
  | .f64 :: ks   => intCount ks

/-- Count of `f64` arguments in `sig`. -/
def f64Count : List ArgKind → Nat
  | [] => 0
  | .int64 :: ks => f64Count ks
  | .f64 :: ks   => 1 + f64Count ks

theorem count_add_eq_length (sig : List ArgKind) :
    intCount sig + f64Count sig = sig.length := by
  induction sig with
  | nil => rfl
  | cons k ks ih =>
    cases k <;> simp [intCount, f64Count] <;> omega

/-- Exact closed-form LP64D resource consumption theorem (arbitrary starting state). -/
theorem allocParamsFrom_counts (st : AbiState) (sig : List ArgKind) (hwf : st.Wf) :
    let stF := (allocParamsFrom st sig).2
    let fOverflow := (st.fi + f64Count sig) - 8
    stF.fi = min 8 (st.fi + f64Count sig) ∧
    stF.gn = min 8 (st.gn + intCount sig + fOverflow) ∧
    stF.sn = st.sn + ((st.gn + intCount sig + fOverflow) - 8) := by
  induction sig generalizing st with
  | nil =>
    rcases hwf with ⟨hgn, hfi⟩
    simp only [allocParamsFrom, intCount, f64Count]
    omega
  | cons k ks ih =>
    rcases hwf with ⟨hgn, hfi⟩
    have hwf1 := allocOne_wf st k ⟨hgn, hfi⟩
    have hih := ih (allocOne st k).2 hwf1
    cases k with
    | int64 =>
      simp only [allocParamsFrom, intCount, f64Count]
      simp only [allocOne] at hih ⊢
      split at hih
      · rename_i h
        simp only [h, ↓reduceDIte]
        dsimp only at hih ⊢
        omega
      · rename_i h
        simp only [h, ↓reduceDIte]
        dsimp only at hih ⊢
        omega
    | f64 =>
      simp only [allocParamsFrom, intCount, f64Count]
      simp only [allocOne] at hih ⊢
      split at hih
      · rename_i h1
        simp only [h1, ↓reduceDIte]
        dsimp only at hih ⊢
        omega
      · rename_i h1
        simp only [h1, ↓reduceDIte]
        split at hih
        · rename_i h2
          simp only [h2, ↓reduceDIte]
          dsimp only at hih ⊢
          omega
        · rename_i h2
          simp only [h2, ↓reduceDIte]
          dsimp only at hih ⊢
          omega

/--
  **LP64D Spec Resource Formula**:
  - `fa0..fa7` hold `min 8 (#f64)` floating-point args,
  - `a0..a7` hold `min 8 (#int64 + (#f64 - 8))` integer + overflow-`f64` args,
  - Stack holds `(#int64 + (#f64 - 8)) - 8` 8-byte aligned slots,
  - Total allocated locations = `sig.length`.
-/
theorem allocFinalState_lp64d_spec (sig : List ArgKind) :
    let stF := allocFinalState sig
    stF.fi = min 8 (f64Count sig) ∧
    stF.gn = min 8 (intCount sig + (f64Count sig - 8)) ∧
    stF.sn = (intCount sig + (f64Count sig - 8)) - 8 ∧
    stF.fi + stF.gn + stF.sn = sig.length := by
  have h := allocParamsFrom_counts AbiState.init sig abiState_init_wf
  have hlen := count_add_eq_length sig
  simp only [allocFinalState, AbiState.init, Nat.zero_add] at h ⊢
  omega

/-- Exact characterization of `fmv.x.d` / `fmv.d.x` placement: iff an `f64` lands in a GPR. -/
theorem allocOne_fmv_iff (st : AbiState) (k : ArgKind) :
    (allocOne st k).1.mode = .fmvFprToGpr ↔
    (allocOne st k).1.kind = .f64 ∧ ∃ r, (allocOne st k).1.loc = .gpr r := by
  cases k with
  | int64 =>
    simp only [allocOne]
    split <;> simp
  | f64 =>
    simp only [allocOne]
    split
    · simp
    · split <;> simp

/-- Integer arguments never land in an FPR. -/
theorem allocOne_int_never_fpr (st : AbiState) :
    ∀ f, (allocOne st .int64).1.loc ≠ .fpr f := by
  simp only [allocOne]
  split <;> simp

/-! ============================================================================
    Part 3: RV64 Machine State, Caller Marshaling & Callee Unmarshaling Agreement
    ============================================================================ -/

/-- RV64 machine state: 32 GPRs, 32 FPRs, and 8-byte-addressed stack slots. -/
structure Rv64State where
  gpr   : GprIdx → Word64
  fpr   : FprIdx → Word64
  stack : Nat → Word64

/-- Update a single GPR (`x0` remains hardwired to `0`). -/
def Rv64State.setGpr (st : Rv64State) (r : GprIdx) (v : Word64) : Rv64State :=
  if r == REG_ZERO then st
  else { st with gpr := fun r' => if r' == r then v else st.gpr r' }

/-- Update a single FPR. -/
def Rv64State.setFpr (st : Rv64State) (f : FprIdx) (v : Word64) : Rv64State :=
  { st with fpr := fun f' => if f' == f then v else st.fpr f' }

/-- Update a single 8-byte stack slot. -/
def Rv64State.setStack (st : Rv64State) (slot : Nat) (v : Word64) : Rv64State :=
  { st with stack := fun s' => if s' == slot then v else st.stack s' }

/-- RV64D `fmv.x.d`: exact 64-bit bit-pattern move from FPR to GPR. -/
def fmvXD (w : Word64) : Word64 := w

/-- RV64D `fmv.d.x`: exact 64-bit bit-pattern move from GPR to FPR. -/
def fmvDX (w : Word64) : Word64 := w

theorem fmvDX_fmvXD (w : Word64) : fmvDX (fmvXD w) = w := rfl

/-- Write one marshaled argument into RV64 machine state according to its LP64D placement. -/
def writePlacement (st : Rv64State) (p : ParamPlacement) (val : Word64) : Rv64State :=
  match p.loc, p.mode with
  | .gpr r, .fmvFprToGpr => st.setGpr r (fmvXD val)
  | .gpr r, _            => st.setGpr r val
  | .fpr f, _            => st.setFpr f val
  | .stack s, _          => st.setStack s val

/-- Read one unmarshaled argument from RV64 machine state according to its LP64D placement. -/
def readPlacement (st : Rv64State) (p : ParamPlacement) : Word64 :=
  match p.loc, p.mode with
  | .gpr r, .fmvFprToGpr => fmvDX (st.gpr r)
  | .gpr r, _            => st.gpr r
  | .fpr f, _            => st.fpr f
  | .stack s, _          => st.stack s

theorem read_write_same (st : Rv64State) (p : ParamPlacement) (val : Word64)
    (hvalid : ValidLoc p.loc) :
    readPlacement (writePlacement st p val) p = val := by
  cases hloc : p.loc with
  | gpr r =>
    rw [hloc] at hvalid
    have hr0 : r ≠ REG_ZERO := by
      simp only [ValidLoc, isGprArgReg, Bool.and_eq_true, decide_eq_true_eq] at hvalid
      intro heq
      have hv : r.val = 0 := congrArg Fin.val heq
      omega
    cases hmode : p.mode <;>
      simp [writePlacement, readPlacement, hloc, hmode, Rv64State.setGpr, hr0, fmvXD, fmvDX]
  | fpr f =>
    cases hmode : p.mode <;>
      simp [writePlacement, readPlacement, hloc, hmode, Rv64State.setFpr]
  | stack s =>
    cases hmode : p.mode <;>
      simp [writePlacement, readPlacement, hloc, hmode, Rv64State.setStack]

theorem read_write_other (st : Rv64State) (p1 p2 : ParamPlacement) (val : Word64)
    (hne : p1.loc ≠ p2.loc) :
    readPlacement (writePlacement st p2 val) p1 = readPlacement st p1 := by
  cases h1 : p1.loc <;> cases h2 : p2.loc <;> rw [h1, h2] at hne
  · rename_i r1 r2
    have hneq : r1 ≠ r2 := fun heq => hne (congrArg ParamLoc.gpr heq)
    cases hm1 : p1.mode <;> cases hm2 : p2.mode <;>
      simp only [writePlacement, readPlacement, h1, h2, hm1, hm2, Rv64State.setGpr, fmvXD, fmvDX] <;>
      split <;> simp [hneq]
  · cases hm1 : p1.mode <;> cases hm2 : p2.mode <;>
      simp [writePlacement, readPlacement, h1, h2, hm1, hm2, Rv64State.setFpr]
  · cases hm1 : p1.mode <;> cases hm2 : p2.mode <;>
      simp [writePlacement, readPlacement, h1, h2, hm1, hm2, Rv64State.setStack]
  · cases hm1 : p1.mode <;> cases hm2 : p2.mode <;>
      simp only [writePlacement, readPlacement, h1, h2, hm1, hm2, Rv64State.setGpr] <;>
      split <;> rfl
  · rename_i f1 f2
    have hneq : f1 ≠ f2 := fun heq => hne (congrArg ParamLoc.fpr heq)
    cases hm1 : p1.mode <;> cases hm2 : p2.mode <;>
      simp [writePlacement, readPlacement, h1, h2, hm1, hm2, Rv64State.setFpr, hneq]
  · cases hm1 : p1.mode <;> cases hm2 : p2.mode <;>
      simp [writePlacement, readPlacement, h1, h2, hm1, hm2, Rv64State.setStack]
  · cases hm1 : p1.mode <;> cases hm2 : p2.mode <;>
      simp only [writePlacement, readPlacement, h1, h2, hm1, hm2, Rv64State.setGpr] <;>
      split <;> rfl
  · cases hm1 : p1.mode <;> cases hm2 : p2.mode <;>
      simp [writePlacement, readPlacement, h1, h2, hm1, hm2, Rv64State.setFpr]
  · rename_i s1 s2
    have hneq : s1 ≠ s2 := fun heq => hne (congrArg ParamLoc.stack heq)
    cases hm1 : p1.mode <;> cases hm2 : p2.mode <;>
      simp [writePlacement, readPlacement, h1, h2, hm1, hm2, Rv64State.setStack, hneq]

/-- Caller marshaling loop: writes each `(placement, value)` pair into machine state. -/
def writePlacements (st : Rv64State) : List (ParamPlacement × Word64) → Rv64State
  | [] => st
  | (p, v) :: rest => writePlacements (writePlacement st p v) rest

/-- Caller marshaling: places `args : List (ArgKind × Word64)` using unified `allocParams`. -/
def callerMarshal (args : List (ArgKind × Word64)) (st0 : Rv64State) : Rv64State :=
  let placements := allocParams (args.map Prod.fst)
  writePlacements st0 (placements.zip (args.map Prod.snd))

/-- Callee prologue unmarshaling: reads all arguments using unified `allocParams`. -/
def calleeUnmarshal (sig : List ArgKind) (st : Rv64State) : List Word64 :=
  (allocParams sig).map (readPlacement st)

theorem read_writePlacements_disjoint (st : Rv64State) (p : ParamPlacement)
    (items : List (ParamPlacement × Word64))
    (hdisj : ∀ q ∈ items, p.loc ≠ q.1.loc) :
    readPlacement (writePlacements st items) p = readPlacement st p := by
  induction items generalizing st with
  | nil => rfl
  | cons hd tl ih =>
    simp only [writePlacements]
    rw [ih (writePlacement st hd.1 hd.2) (fun q hq => hdisj q (List.mem_cons_of_mem _ hq))]
    exact read_write_other st p hd.1 hd.2 (hdisj hd List.mem_cons_self)

theorem unmarshal_writePlacements_exact (st : Rv64State)
    (ps : List ParamPlacement) (vs : List Word64)
    (hlen : ps.length = vs.length)
    (hvalid : ∀ p ∈ ps, ValidLoc p.loc)
    (hpair : (ps.map ParamPlacement.loc).Pairwise (· ≠ ·)) :
    ps.map (readPlacement (writePlacements st (ps.zip vs))) = vs := by
  induction ps generalizing st vs with
  | nil =>
    cases vs with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons p ps ih =>
    cases vs with
    | nil => simp at hlen
    | cons v vs =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      rw [List.map_cons, List.pairwise_cons] at hpair
      simp only [List.zip_cons_cons, writePlacements, List.map_cons]
      congr 1
      · have hdisj : ∀ q ∈ ps.zip vs, p.loc ≠ q.1.loc := by
          intro q hq
          have hmem : q.1 ∈ ps := (List.of_mem_zip hq).1
          exact hpair.1 q.1.loc (List.mem_map.mpr ⟨q.1, hmem, rfl⟩)
        rw [read_writePlacements_disjoint _ p (ps.zip vs) hdisj]
        exact read_write_same st p v (hvalid p List.mem_cons_self)
      · exact ih (writePlacement st p v) vs hlen
          (fun q hq => hvalid q (List.mem_cons_of_mem _ hq)) hpair.2

/-- Frame preservation helper for `writePlacement` on non-argument registers & untouched stack. -/
theorem writePlacement_preserves_outside (st : Rv64State) (p : ParamPlacement) (val : Word64)
    (stBound : AbiState) (hin : InUsedRange stBound p.loc) (hvalid : ValidLoc p.loc) :
    (∀ r, isGprArgReg r = false → (writePlacement st p val).gpr r = st.gpr r) ∧
    (∀ f, isFprArgReg f = false → (writePlacement st p val).fpr f = st.fpr f) ∧
    (∀ s, stBound.sn ≤ s → (writePlacement st p val).stack s = st.stack s) := by
  cases hloc : p.loc with
  | gpr r0 =>
    rw [hloc] at hvalid
    refine ⟨?_, ?_, ?_⟩
    · intro r hr
      have hne : r ≠ r0 := by
        intro heq
        rw [heq] at hr
        simp [ValidLoc] at hvalid
        rw [hvalid] at hr
        exact Bool.noConfusion hr
      cases hm : p.mode <;>
        simp only [writePlacement, hloc, hm, Rv64State.setGpr] <;>
        split <;> simp [hne]
    · intro f _
      cases hm : p.mode <;>
        simp only [writePlacement, hloc, hm, Rv64State.setGpr] <;>
        split <;> rfl
    · intro s _
      cases hm : p.mode <;>
        simp only [writePlacement, hloc, hm, Rv64State.setGpr] <;>
        split <;> rfl
  | fpr f0 =>
    rw [hloc] at hvalid
    refine ⟨?_, ?_, ?_⟩
    · intro r _
      cases hm : p.mode <;> simp [writePlacement, hloc, hm, Rv64State.setFpr]
    · intro f hf
      have hne : f ≠ f0 := by
        intro heq
        rw [heq] at hf
        simp [ValidLoc] at hvalid
        rw [hvalid] at hf
        exact Bool.noConfusion hf
      cases hm : p.mode <;> simp [writePlacement, hloc, hm, Rv64State.setFpr, hne]
    · intro s _
      cases hm : p.mode <;> simp [writePlacement, hloc, hm, Rv64State.setFpr]
  | stack s0 =>
    rw [hloc] at hin
    refine ⟨?_, ?_, ?_⟩
    · intro r _
      cases hm : p.mode <;> simp [writePlacement, hloc, hm, Rv64State.setStack]
    · intro f _
      cases hm : p.mode <;> simp [writePlacement, hloc, hm, Rv64State.setStack]
    · intro s hs
      have hne : s ≠ s0 := by
        simp only [InUsedRange] at hin
        omega
      cases hm : p.mode <;> simp [writePlacement, hloc, hm, Rv64State.setStack, hne]

theorem writePlacements_preserves_outside (st : Rv64State)
    (items : List (ParamPlacement × Word64)) (stBound : AbiState)
    (hin : ∀ q ∈ items, InUsedRange stBound q.1.loc ∧ ValidLoc q.1.loc) :
    (∀ r, isGprArgReg r = false → (writePlacements st items).gpr r = st.gpr r) ∧
    (∀ f, isFprArgReg f = false → (writePlacements st items).fpr f = st.fpr f) ∧
    (∀ s, stBound.sn ≤ s → (writePlacements st items).stack s = st.stack s) := by
  induction items generalizing st with
  | nil => exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  | cons hd tl ih =>
    have hhd := hin hd List.mem_cons_self
    have h1 := writePlacement_preserves_outside st hd.1 hd.2 stBound hhd.1 hhd.2
    have h2 := ih (writePlacement st hd.1 hd.2) (fun q hq => hin q (List.mem_cons_of_mem _ hq))
    exact ⟨fun r hr => (h2.1 r hr).trans (h1.1 r hr),
           fun f hf => (h2.2.1 f hf).trans (h1.2.1 f hf),
           fun s hs => (h2.2.2 s hs).trans (h1.2.2 s hs)⟩

/--
  **Main Theorem 1 (B7/R4 LP64D Unified Caller-Callee Agreement)**:
  For ANY argument list `args : List (ArgKind × Word64)` and ANY initial RV64 machine state `st0`:
  1. Callee prologue unmarshaling recovers the EXACT bit-identical 64-bit value of every
     argument marshaled by the caller (including `fmv.x.d`/`fmv.d.x` 9th+ `f64` in `a0..a7`
     and 8-byte aligned stack slots).
  2. Every non-argument GPR, non-argument FPR, and stack slot `≥ (allocFinalState sig).sn`
     is strictly preserved.
-/
theorem lp64d_caller_callee_agreement (args : List (ArgKind × Word64)) (st0 : Rv64State) :
    let sig := args.map Prod.fst
    let st1 := callerMarshal args st0
    calleeUnmarshal sig st1 = args.map Prod.snd ∧
    (∀ r, isGprArgReg r = false → st1.gpr r = st0.gpr r) ∧
    (∀ f, isFprArgReg f = false → st1.fpr f = st0.fpr f) ∧
    (∀ s, (allocFinalState sig).sn ≤ s → st1.stack s = st0.stack s) := by
  let sig := args.map Prod.fst
  have hlen : (allocParams sig).length = (args.map Prod.snd).length := by
    rw [allocParams_length]
    simp [sig]
  have hvalid : ∀ p ∈ allocParams sig, ValidLoc p.loc :=
    allocParamsFrom_mem_validLoc AbiState.init sig
  have hpair : ((allocParams sig).map ParamPlacement.loc).Pairwise (· ≠ ·) :=
    allocParamsFrom_pairwise_ne AbiState.init sig
  have hroundtrip : calleeUnmarshal sig (callerMarshal args st0) = args.map Prod.snd := by
    unfold calleeUnmarshal callerMarshal
    exact unmarshal_writePlacements_exact st0 (allocParams sig) (args.map Prod.snd) hlen hvalid hpair
  have hin : ∀ q ∈ (allocParams sig).zip (args.map Prod.snd),
      InUsedRange (allocFinalState sig) q.1.loc ∧ ValidLoc q.1.loc := by
    intro q hq
    have hmem : q.1 ∈ allocParams sig := (List.of_mem_zip hq).1
    exact ⟨allocParamsFrom_mem_inUsedRange AbiState.init sig q.1 hmem, hvalid q.1 hmem⟩
  have hpres := writePlacements_preserves_outside st0 ((allocParams sig).zip (args.map Prod.snd))
    (allocFinalState sig) hin
  exact ⟨hroundtrip, hpres.1, hpres.2.1, hpres.2.2⟩

/-! ============================================================================
    Part 4: R2 `@cryptosafe` Complete Epilogue Erasure
    ============================================================================ -/

/-- Stack frame scratch-region dimensions for a `@cryptosafe` RV64 function. -/
structure CryptoSafeFrame where
  outSlots   : Nat  -- outgoing-argument stack slots `[0, outSlots)`
  spillSlots : Nat  -- local spill stack slots `[outSlots, outSlots + spillSlots)`
  deriving DecidableEq, Repr

/-- Zero a contiguous range of stack slots `[base, base + n)` (`sd x0, (slot * 8)(sp)`). -/
def zeroStackRange (base : Nat) : Nat → Rv64State → Rv64State
  | 0, st     => st
  | n + 1, st => (zeroStackRange base n st).setStack (base + n) 0

theorem zeroStackRange_spec (base n : Nat) (st : Rv64State) :
    (∀ r, (zeroStackRange base n st).gpr r = st.gpr r) ∧
    (∀ f, (zeroStackRange base n st).fpr f = st.fpr f) ∧
    (∀ s, (zeroStackRange base n st).stack s =
      if base ≤ s ∧ s < base + n then 0 else st.stack s) := by
  induction n with
  | zero =>
    refine ⟨fun _ => rfl, fun _ => rfl, fun s => ?_⟩
    simp only [zeroStackRange]
    split
    · omega
    · rfl
  | succ n ih =>
    refine ⟨fun r => ih.1 r, fun f => ih.2.1 f, fun s => ?_⟩
    simp only [zeroStackRange, Rv64State.setStack]
    by_cases hs : s = base + n
    · subst hs
      have hcond : base ≤ base + n ∧ base + n < base + (n + 1) := by omega
      simp [hcond]
    · have hbeq : (s == base + n) = false := beq_false_of_ne hs
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      rw [ih.2.2 s]
      by_cases h1 : base ≤ s ∧ s < base + n
      · have h2 : base ≤ s ∧ s < base + (n + 1) := by omega
        simp [h1, h2]
      · have h2 : ¬ (base ≤ s ∧ s < base + (n + 1)) := by omega
        simp [h1, h2]

/-- Predicate: should GPR `r` be wiped by the `@cryptosafe` epilogue? -/
def shouldWipeGpr (retIsF64 : Bool) (r : GprIdx) : Bool :=
  isCallerSavedGpr r && !(!retIsF64 && r == REG_A0)

/-- Predicate: should FPR `f` be wiped by the `@cryptosafe` epilogue? -/
def shouldWipeFpr (retIsF64 : Bool) (f : FprIdx) : Bool :=
  isCallerSavedFpr f && !(retIsF64 && f == FREG_FA0)

/-- Operational loop wiping caller-saved GPRs `0 .. k - 1` (`addi r, x0, 0`). -/
def zeroGprPrefix (retIsF64 : Bool) : (k : Nat) → k ≤ 32 → Rv64State → Rv64State
  | 0, _, st     => st
  | k + 1, hk, st =>
    let st1 := zeroGprPrefix retIsF64 k (by omega) st
    let r : GprIdx := ⟨k, by omega⟩
    if shouldWipeGpr retIsF64 r then st1.setGpr r 0 else st1

/-- Operational loop wiping caller-saved FPRs `0 .. k - 1` (`fmv.d.x f, x0`). -/
def zeroFprPrefix (retIsF64 : Bool) : (k : Nat) → k ≤ 32 → Rv64State → Rv64State
  | 0, _, st     => st
  | k + 1, hk, st =>
    let st1 := zeroFprPrefix retIsF64 k (by omega) st
    let f : FprIdx := ⟨k, by omega⟩
    if shouldWipeFpr retIsF64 f then st1.setFpr f 0 else st1

theorem shouldWipeGpr_ne_zero (retIsF64 : Bool) (r : GprIdx)
    (hw : shouldWipeGpr retIsF64 r = true) : r ≠ REG_ZERO := by
  revert retIsF64 r hw; decide

theorem zeroGprPrefix_spec (retIsF64 : Bool) (k : Nat) (hk : k ≤ 32) (st : Rv64State) :
    (∀ r : GprIdx, (zeroGprPrefix retIsF64 k hk st).gpr r =
      if r.val < k ∧ shouldWipeGpr retIsF64 r = true then 0 else st.gpr r) ∧
    (∀ f : FprIdx, (zeroGprPrefix retIsF64 k hk st).fpr f = st.fpr f) ∧
    (∀ s : Nat, (zeroGprPrefix retIsF64 k hk st).stack s = st.stack s) := by
  induction k with
  | zero =>
    refine ⟨fun r => by simp [zeroGprPrefix], fun _ => rfl, fun _ => rfl⟩
  | succ k ih =>
    have ih' := ih (by omega)
    refine ⟨?_, ?_, ?_⟩
    · intro r
      dsimp only [zeroGprPrefix]
      by_cases hw : shouldWipeGpr retIsF64 ⟨k, by omega⟩ = true
      · have hne0 : (⟨k, by omega⟩ : GprIdx) ≠ REG_ZERO :=
          shouldWipeGpr_ne_zero retIsF64 ⟨k, by omega⟩ hw
        have hbeq0 : ((⟨k, by omega⟩ : GprIdx) == REG_ZERO) = false := beq_false_of_ne hne0
        simp only [hw, ↓reduceIte, Rv64State.setGpr, hbeq0, Bool.false_eq_true]
        by_cases hreq : r = ⟨k, by omega⟩
        · subst hreq
          simp [hw]
        · have hbeq : (r == ⟨k, by omega⟩) = false := beq_false_of_ne hreq
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
          rw [ih'.1 r]
          have hneval : r.val ≠ k := fun h => hreq (Fin.ext h)
          by_cases hlt : r.val < k
          · have hlt' : r.val < k + 1 := by omega
            simp [hlt, hlt']
          · have hlt' : ¬ r.val < k + 1 := by omega
            simp [hlt, hlt']
      · simp only [hw, Bool.false_eq_true, ↓reduceIte]
        rw [ih'.1 r]
        by_cases hreq : r = ⟨k, by omega⟩
        · subst hreq
          simp [hw]
        · have hneval : r.val ≠ k := fun h => hreq (Fin.ext h)
          by_cases hlt : r.val < k
          · have hlt' : r.val < k + 1 := by omega
            simp [hlt, hlt']
          · have hlt' : ¬ r.val < k + 1 := by omega
            simp [hlt, hlt']
    · intro f
      dsimp only [zeroGprPrefix]
      split
      · simp only [Rv64State.setGpr]
        split <;> exact ih'.2.1 f
      · exact ih'.2.1 f
    · intro s
      dsimp only [zeroGprPrefix]
      split
      · simp only [Rv64State.setGpr]
        split <;> exact ih'.2.2 s
      · exact ih'.2.2 s

theorem zeroFprPrefix_spec (retIsF64 : Bool) (k : Nat) (hk : k ≤ 32) (st : Rv64State) :
    (∀ r : GprIdx, (zeroFprPrefix retIsF64 k hk st).gpr r = st.gpr r) ∧
    (∀ f : FprIdx, (zeroFprPrefix retIsF64 k hk st).fpr f =
      if f.val < k ∧ shouldWipeFpr retIsF64 f = true then 0 else st.fpr f) ∧
    (∀ s : Nat, (zeroFprPrefix retIsF64 k hk st).stack s = st.stack s) := by
  induction k with
  | zero =>
    refine ⟨fun _ => rfl, fun f => by simp [zeroFprPrefix], fun _ => rfl⟩
  | succ k ih =>
    have ih' := ih (by omega)
    refine ⟨?_, ?_, ?_⟩
    · intro r
      dsimp only [zeroFprPrefix]
      split <;> exact ih'.1 r
    · intro f
      dsimp only [zeroFprPrefix]
      by_cases hw : shouldWipeFpr retIsF64 ⟨k, by omega⟩ = true
      · simp only [hw, ↓reduceIte, Rv64State.setFpr]
        by_cases hfeq : f = ⟨k, by omega⟩
        · subst hfeq
          simp [hw]
        · have hbeq : (f == ⟨k, by omega⟩) = false := beq_false_of_ne hfeq
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
          rw [ih'.2.1 f]
          have hneval : f.val ≠ k := fun h => hfeq (Fin.ext h)
          by_cases hlt : f.val < k
          · have hlt' : f.val < k + 1 := by omega
            simp [hlt, hlt']
          · have hlt' : ¬ f.val < k + 1 := by omega
            simp [hlt, hlt']
      · simp only [hw, Bool.false_eq_true, ↓reduceIte]
        rw [ih'.2.1 f]
        by_cases hfeq : f = ⟨k, by omega⟩
        · subst hfeq
          simp [hw]
        · have hneval : f.val ≠ k := fun h => hfeq (Fin.ext h)
          by_cases hlt : f.val < k
          · have hlt' : f.val < k + 1 := by omega
            simp [hlt, hlt']
          · have hlt' : ¬ f.val < k + 1 := by omega
            simp [hlt, hlt']
    · intro s
      dsimp only [zeroFprPrefix]
      split <;> exact ih'.2.2 s

/--
  Complete R2 `@cryptosafe` epilogue erasure sequence parameterized by `retIsF64 : Bool`:
  1. Zero every outgoing-argument stack slot `[0, cfg.outSlots)`,
  2. Zero every local spill stack slot `[cfg.outSlots, cfg.outSlots + cfg.spillSlots)`,
  3. Zero every caller-saved GPR (preserving `a0` iff `retIsF64 = false`),
  4. Zero every caller-saved FPR (preserving `fa0` iff `retIsF64 = true`).
-/
def execCryptoSafeEpilogue (cfg : CryptoSafeFrame) (retIsF64 : Bool) (st : Rv64State) : Rv64State :=
  let st1 := zeroStackRange 0 cfg.outSlots st
  let st2 := zeroStackRange cfg.outSlots cfg.spillSlots st1
  let st3 := zeroGprPrefix retIsF64 32 (Nat.le_refl 32) st2
  zeroFprPrefix retIsF64 32 (Nat.le_refl 32) st3

theorem execCryptoSafeEpilogue_eval (cfg : CryptoSafeFrame) (retIsF64 : Bool) (st : Rv64State) :
    (∀ r : GprIdx, (execCryptoSafeEpilogue cfg retIsF64 st).gpr r =
      if shouldWipeGpr retIsF64 r = true then 0 else st.gpr r) ∧
    (∀ f : FprIdx, (execCryptoSafeEpilogue cfg retIsF64 st).fpr f =
      if shouldWipeFpr retIsF64 f = true then 0 else st.fpr f) ∧
    (∀ s : Nat, (execCryptoSafeEpilogue cfg retIsF64 st).stack s =
      if s < cfg.outSlots + cfg.spillSlots then 0 else st.stack s) := by
  unfold execCryptoSafeEpilogue
  have h1 := zeroStackRange_spec 0 cfg.outSlots st
  have h2 := zeroStackRange_spec cfg.outSlots cfg.spillSlots (zeroStackRange 0 cfg.outSlots st)
  have h3 := zeroGprPrefix_spec retIsF64 32 (Nat.le_refl 32)
    (zeroStackRange cfg.outSlots cfg.spillSlots (zeroStackRange 0 cfg.outSlots st))
  have h4 := zeroFprPrefix_spec retIsF64 32 (Nat.le_refl 32)
    (zeroGprPrefix retIsF64 32 (Nat.le_refl 32)
      (zeroStackRange cfg.outSlots cfg.spillSlots (zeroStackRange 0 cfg.outSlots st)))
  refine ⟨?_, ?_, ?_⟩
  · intro r
    rw [h4.1 r, h3.1 r, h2.1 r, h1.1 r]
    simp [r.isLt]
  · intro f
    rw [h4.2.1 f, h3.2.1 f, h2.2.1 f, h1.2.1 f]
    simp [f.isLt]
  · intro s
    rw [h4.2.2 s, h3.2.2 s, h2.2.2 s, h1.2.2 s]
    split <;> (try split) <;> (try split) <;> first | rfl | omega

/--
  **Main Theorem 2 (R2 `@cryptosafe` Complete Epilogue Erasure)**:
  After `execCryptoSafeEpilogue cfg retIsF64 st`:
  1. Every caller-saved GPR (other than `a0` when `retIsF64 = false`) is strictly `0`,
  2. Every caller-saved FPR (other than `fa0` when `retIsF64 = true`) is strictly `0`,
  3. Every outgoing-argument stack slot `o < cfg.outSlots` is strictly `0`,
  4. Every local spill stack slot `cfg.outSlots + s` (`s < cfg.spillSlots`) is strictly `0`,
  5. When `retIsF64 = false`: `fa0 = 0` AND `a0` is preserved,
  6. When `retIsF64 = true`: `a0 = 0` AND `fa0` is preserved,
  7. Every callee-saved GPR, special GPR, callee-saved FPR, and caller stack slot
     `s ≥ cfg.outSlots + cfg.spillSlots` is strictly preserved.
-/
theorem cryptosafe_epilogue_complete_erasure (cfg : CryptoSafeFrame) (retIsF64 : Bool)
    (st : Rv64State) :
    let st' := execCryptoSafeEpilogue cfg retIsF64 st
    (∀ r : GprIdx, isCallerSavedGpr r = true → (retIsF64 = false → r ≠ REG_A0) → st'.gpr r = 0) ∧
    (∀ f : FprIdx, isCallerSavedFpr f = true → (retIsF64 = true → f ≠ FREG_FA0) → st'.fpr f = 0) ∧
    (∀ o, o < cfg.outSlots → st'.stack o = 0) ∧
    (∀ s, s < cfg.spillSlots → st'.stack (cfg.outSlots + s) = 0) ∧
    (retIsF64 = false → st'.fpr FREG_FA0 = 0 ∧ st'.gpr REG_A0 = st.gpr REG_A0) ∧
    (retIsF64 = true  → st'.gpr REG_A0 = 0 ∧ st'.fpr FREG_FA0 = st.fpr FREG_FA0) ∧
    (∀ r : GprIdx, isCallerSavedGpr r = false → st'.gpr r = st.gpr r) ∧
    (∀ f : FprIdx, isCallerSavedFpr f = false → st'.fpr f = st.fpr f) ∧
    (∀ s, cfg.outSlots + cfg.spillSlots ≤ s → st'.stack s = st.stack s) := by
  have heval := execCryptoSafeEpilogue_eval cfg retIsF64 st
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hcs hne
    rw [heval.1 r]
    have hw : shouldWipeGpr retIsF64 r = true := by
      cases retIsF64 with
      | false =>
        have hne' : (r == REG_A0) = false := beq_false_of_ne (hne rfl)
        simp [shouldWipeGpr, hcs, hne']
      | true =>
        simp [shouldWipeGpr, hcs]
    simp [hw]
  · intro f hcs hne
    rw [heval.2.1 f]
    have hw : shouldWipeFpr retIsF64 f = true := by
      cases retIsF64 with
      | false =>
        simp [shouldWipeFpr, hcs]
      | true =>
        have hne' : (f == FREG_FA0) = false := beq_false_of_ne (hne rfl)
        simp [shouldWipeFpr, hcs, hne']
    simp [hw]
  · intro o ho
    rw [heval.2.2 o]
    have hlt : o < cfg.outSlots + cfg.spillSlots := by omega
    simp [hlt]
  · intro s hs
    rw [heval.2.2 (cfg.outSlots + s)]
    have hlt : cfg.outSlots + s < cfg.outSlots + cfg.spillSlots := by omega
    simp [hlt]
  · intro hret
    subst hret
    rw [heval.2.1 FREG_FA0, heval.1 REG_A0]
    simp [shouldWipeFpr, shouldWipeGpr, fregFa0_isCallerSaved, regA0_isCallerSaved]
  · intro hret
    subst hret
    rw [heval.1 REG_A0, heval.2.1 FREG_FA0]
    simp [shouldWipeGpr, shouldWipeFpr, regA0_isCallerSaved, fregFa0_isCallerSaved]
  · intro r hncs
    rw [heval.1 r]
    simp [shouldWipeGpr, hncs]
  · intro f hncs
    rw [heval.2.1 f]
    simp [shouldWipeFpr, hncs]
  · intro s hs
    rw [heval.2.2 s]
    have hnot : ¬ s < cfg.outSlots + cfg.spillSlots := by omega
    simp [hnot]

/--
  Public (non-secret) architectural equivalence before function return:
  two machine states agree on the single declared return register (`a0` or `fa0`),
  all non-caller-saved GPRs/FPRs, and caller stack slots outside the frame,
  while EVERY caller-saved register, the unused return register, every local spill slot,
  and every outgoing-argument stack slot may hold arbitrary secret values.
-/
def PublicStateEq (cfg : CryptoSafeFrame) (retIsF64 : Bool) (st1 st2 : Rv64State) : Prop :=
  (retIsF64 = false → st1.gpr REG_A0 = st2.gpr REG_A0) ∧
  (retIsF64 = true  → st1.fpr FREG_FA0 = st2.fpr FREG_FA0) ∧
  (∀ r : GprIdx, isCallerSavedGpr r = false → st1.gpr r = st2.gpr r) ∧
  (∀ f : FprIdx, isCallerSavedFpr f = false → st1.fpr f = st2.fpr f) ∧
  (∀ s : Nat, cfg.outSlots + cfg.spillSlots ≤ s → st1.stack s = st2.stack s)

/-- Extensionality for `Rv64State`. -/
theorem Rv64State.ext {st1 st2 : Rv64State}
    (hg : ∀ r, st1.gpr r = st2.gpr r)
    (hf : ∀ f, st1.fpr f = st2.fpr f)
    (hs : ∀ s, st1.stack s = st2.stack s) :
    st1 = st2 := by
  cases st1; cases st2
  congr 1
  · exact funext hg
  · exact funext hf
  · exact funext hs

/--
  **Main Theorem 3 (R2 Zero Secret-Dependent State Survival / Non-Interference)**:
  If two pre-epilogue states agree on the single declared return register and non-secret
  architectural state, then regardless of ANY arbitrary secret values in caller-saved
  GPRs, caller-saved FPRs, the unused return register, local spill slots, or outgoing-arg
  stack slots, the post-epilogue RV64 machine states are **identically equal**.
-/
theorem cryptosafe_epilogue_zero_secret_survival (cfg : CryptoSafeFrame) (retIsF64 : Bool)
    (st1 st2 : Rv64State) (hpub : PublicStateEq cfg retIsF64 st1 st2) :
    execCryptoSafeEpilogue cfg retIsF64 st1 = execCryptoSafeEpilogue cfg retIsF64 st2 := by
  rcases hpub with ⟨ha0, hfa0, hng, hnf, hns⟩
  have he1 := execCryptoSafeEpilogue_eval cfg retIsF64 st1
  have he2 := execCryptoSafeEpilogue_eval cfg retIsF64 st2
  apply Rv64State.ext
  · intro r
    rw [he1.1 r, he2.1 r]
    by_cases hw : shouldWipeGpr retIsF64 r = true
    · simp [hw]
    · simp only [hw, Bool.false_eq_true, ↓reduceIte]
      by_cases hcs : isCallerSavedGpr r = true
      · cases retIsF64 with
        | false =>
          have hreq : r = REG_A0 := by
            simp only [shouldWipeGpr, hcs, Bool.true_and, Bool.not_eq_true',
              Bool.not_false, Bool.true_and] at hw
            cases hbeq : (r == REG_A0)
            · simp [hbeq] at hw
            · exact eq_of_beq hbeq
          subst hreq
          exact ha0 rfl
        | true =>
          simp [shouldWipeGpr, hcs] at hw
      · exact hng r (Bool.eq_false_iff.mpr hcs)
  · intro f
    rw [he1.2.1 f, he2.2.1 f]
    by_cases hw : shouldWipeFpr retIsF64 f = true
    · simp [hw]
    · simp only [hw, Bool.false_eq_true, ↓reduceIte]
      by_cases hcs : isCallerSavedFpr f = true
      · cases retIsF64 with
        | false =>
          simp [shouldWipeFpr, hcs] at hw
        | true =>
          have hfeq : f = FREG_FA0 := by
            simp only [shouldWipeFpr, hcs, Bool.true_and, Bool.not_eq_true',
              Bool.true_and] at hw
            cases hbeq : (f == FREG_FA0)
            · simp [hbeq] at hw
            · exact eq_of_beq hbeq
          subst hfeq
          exact hfa0 rfl
      · exact hnf f (Bool.eq_false_iff.mpr hcs)
  · intro s
    rw [he1.2.2 s, he2.2.2 s]
    by_cases hlt : s < cfg.outSlots + cfg.spillSlots
    · simp [hlt]
    · simp only [hlt, ↓reduceIte]
      exact hns s (Nat.le_of_not_lt hlt)

/-! ============================================================================
    Part 5: Master Combined Soundness Theorem
    ============================================================================ -/

/--
  **Master Soundness Theorem (`rv64_lp64d_abi_cryptosafe_sound`)**:
  Combines:
  - (B7/R4) Unified LP64D parameter placement bijectivity, collision-freedom, spec resource
    counts, and bit-exact caller-callee agreement (including 9th+ `f64` via `fmv.x.d`/`fmv.d.x`),
  - (R2) Complete `@cryptosafe` epilogue erasure of caller-saved GPRs/FPRs, unused return
    register (`fa0` or `a0`), outgoing-arg stack slots, and local spill slots, with full
    non-interference (zero secret-dependent state survival).
-/
theorem rv64_lp64d_abi_cryptosafe_sound
    (args : List (ArgKind × Word64)) (stCall : Rv64State)
    (cfg : CryptoSafeFrame) (retIsF64 : Bool) (st1 st2 : Rv64State)
    (hpub : PublicStateEq cfg retIsF64 st1 st2) :
    let sig := args.map Prod.fst
    calleeUnmarshal sig (callerMarshal args stCall) = args.map Prod.snd ∧
    (∀ i j (hi : i < (allocParams sig).length) (hj : j < (allocParams sig).length),
      i ≠ j → (allocParams sig)[i].loc ≠ (allocParams sig)[j].loc) ∧
    execCryptoSafeEpilogue cfg retIsF64 st1 = execCryptoSafeEpilogue cfg retIsF64 st2 := by
  exact ⟨(lp64d_caller_callee_agreement args stCall).1,
         fun i j hi hj hij => allocParams_injective (args.map Prod.fst) hi hj hij,
         cryptosafe_epilogue_zero_secret_survival cfg retIsF64 st1 st2 hpub⟩

/-! ============================================================================
    Part 6: Constructive Negative-Control Counterexamples (`¬ ...`)
    ============================================================================ -/

/-- Buggy naive pre-B7 allocator: sends 9th+ `f64` straight to stack even when `a0..a7` are free. -/
def buggyAllocOne (st : AbiState) (k : ArgKind) : ParamLoc × AbiState :=
  match k with
  | .int64 =>
    if h : st.gn < 8 then (.gpr ⟨10 + st.gn, by omega⟩, { st with gn := st.gn + 1 })
    else (.stack st.sn, { st with sn := st.sn + 1 })
  | .f64 =>
    if h : st.fi < 8 then (.fpr ⟨10 + st.fi, by omega⟩, { st with fi := st.fi + 1 })
    else (.stack st.sn, { st with sn := st.sn + 1 })

def buggyAllocParamsFrom (st : AbiState) : List ArgKind → List ParamLoc
  | [] => []
  | k :: ks =>
    let (loc, st1) := buggyAllocOne st k
    loc :: buggyAllocParamsFrom st1 ks

/-- Counterexample 1 (B7/R4): 9 `f64` args — LP64D places arg 8 in `a0`, naive spills to `stack 0`. -/
theorem counterexample_naive_f64_spill_disagrees_lp64d :
    let sig9f := List.replicate 9 ArgKind.f64
    (allocParams sig9f).map ParamPlacement.loc ≠ buggyAllocParamsFrom AbiState.init sig9f := by
  decide

/-- Helper: zeroed state for counterexamples. -/
def zeroState : Rv64State :=
  ⟨fun _ => 0, fun _ => 0, fun _ => 0⟩

/-- Buggy pre-R2 epilogue that skips wiping `fa0` even when `retIsF64 = false`. -/
def buggyEpilogueSkipFa0 (cfg : CryptoSafeFrame) (st : Rv64State) : Rv64State :=
  let st1 := zeroStackRange 0 cfg.outSlots st
  let st2 := zeroStackRange cfg.outSlots cfg.spillSlots st1
  let st3 := zeroGprPrefix false 32 (Nat.le_refl 32) st2
  zeroFprPrefix true 32 (Nat.le_refl 32) st3

/-- Counterexample 2 (R2): omitting `fa0` wipe on integer return leaks a secret in `fa0`. -/
theorem counterexample_missing_fa0_wipe_leaks_secret :
    let cfg : CryptoSafeFrame := ⟨0, 0⟩
    let st1 := zeroState
    let st2 := zeroState.setFpr FREG_FA0 (BitVec.ofNat 64 0xDEADBEEF)
    PublicStateEq cfg false st1 st2 ∧
    buggyEpilogueSkipFa0 cfg st1 ≠ buggyEpilogueSkipFa0 cfg st2 := by
  refine ⟨?_, ?_⟩
  · refine ⟨fun _ => rfl, fun h => Bool.noConfusion h, fun _ _ => rfl, fun f hf => ?_, fun _ _ => rfl⟩
    have hne : f ≠ FREG_FA0 := by
      intro heq; subst heq; exact Bool.noConfusion (hf.symm.trans fregFa0_isCallerSaved)
    simp [zeroState, Rv64State.setFpr, hne]
  · intro heq
    have hfa0 := congrArg (fun s => s.fpr FREG_FA0) heq
    have hv1 : (buggyEpilogueSkipFa0 ⟨0, 0⟩ zeroState).fpr FREG_FA0 = 0 := by
      simp [buggyEpilogueSkipFa0, zeroStackRange,
        (zeroFprPrefix_spec true 32 (Nat.le_refl 32) _).2.1,
        (zeroGprPrefix_spec false 32 (Nat.le_refl 32) _).2.1,
        shouldWipeFpr, zeroState]
    have hv2 : (buggyEpilogueSkipFa0 ⟨0, 0⟩ (zeroState.setFpr FREG_FA0 (BitVec.ofNat 64 0xDEADBEEF))).fpr FREG_FA0 =
        BitVec.ofNat 64 0xDEADBEEF := by
      simp [buggyEpilogueSkipFa0, zeroStackRange,
        (zeroFprPrefix_spec true 32 (Nat.le_refl 32) _).2.1,
        (zeroGprPrefix_spec false 32 (Nat.le_refl 32) _).2.1,
        shouldWipeFpr, Rv64State.setFpr]
    rw [hv1, hv2] at hfa0
    exact absurd hfa0 (by decide)

/-- Buggy pre-R2 epilogue that skips wiping `a0` even when `retIsF64 = true`. -/
def buggyEpilogueSkipA0 (cfg : CryptoSafeFrame) (st : Rv64State) : Rv64State :=
  let st1 := zeroStackRange 0 cfg.outSlots st
  let st2 := zeroStackRange cfg.outSlots cfg.spillSlots st1
  let st3 := zeroGprPrefix false 32 (Nat.le_refl 32) st2
  zeroFprPrefix true 32 (Nat.le_refl 32) st3

/-- Counterexample 3 (R2): omitting `a0` wipe on `f64` return leaks a secret in `a0`. -/
theorem counterexample_missing_a0_wipe_leaks_secret :
    let cfg : CryptoSafeFrame := ⟨0, 0⟩
    let st1 := zeroState
    let st2 := zeroState.setGpr REG_A0 (BitVec.ofNat 64 0xCAFEBABE)
    PublicStateEq cfg true st1 st2 ∧
    buggyEpilogueSkipA0 cfg st1 ≠ buggyEpilogueSkipA0 cfg st2 := by
  refine ⟨?_, ?_⟩
  · refine ⟨fun h => Bool.noConfusion h, fun _ => rfl, fun r hr => ?_, fun _ _ => rfl, fun _ _ => rfl⟩
    have hne : r ≠ REG_A0 := by
      intro heq; subst heq; exact Bool.noConfusion (hr.symm.trans regA0_isCallerSaved)
    have hr0 : REG_A0 ≠ REG_ZERO := by decide
    simp [zeroState, Rv64State.setGpr, hr0, hne]
  · intro heq
    have ha0 := congrArg (fun s => s.gpr REG_A0) heq
    have hv1 : (buggyEpilogueSkipA0 ⟨0, 0⟩ zeroState).gpr REG_A0 = 0 := by
      simp [buggyEpilogueSkipA0, zeroStackRange,
        (zeroFprPrefix_spec true 32 (Nat.le_refl 32) _).1,
        (zeroGprPrefix_spec false 32 (Nat.le_refl 32) _).1,
        shouldWipeGpr, zeroState]
    have hv2 : (buggyEpilogueSkipA0 ⟨0, 0⟩ (zeroState.setGpr REG_A0 (BitVec.ofNat 64 0xCAFEBABE))).gpr REG_A0 =
        BitVec.ofNat 64 0xCAFEBABE := by
      have hr0 : REG_A0 ≠ REG_ZERO := by decide
      simp [buggyEpilogueSkipA0, zeroStackRange,
        (zeroFprPrefix_spec true 32 (Nat.le_refl 32) _).1,
        (zeroGprPrefix_spec false 32 (Nat.le_refl 32) _).1,
        shouldWipeGpr, Rv64State.setGpr, hr0]
    rw [hv1, hv2] at ha0
    exact absurd ha0 (by decide)

/-- Buggy pre-R2 epilogue that wipes spill slots `[outSlots, outSlots + spillSlots)` but skips `[0, outSlots)`. -/
def buggyEpilogueSkipOutSlots (cfg : CryptoSafeFrame) (retIsF64 : Bool) (st : Rv64State) : Rv64State :=
  let st1 := zeroStackRange cfg.outSlots cfg.spillSlots st
  let st2 := zeroGprPrefix retIsF64 32 (Nat.le_refl 32) st1
  zeroFprPrefix retIsF64 32 (Nat.le_refl 32) st2

/-- Counterexample 4 (R2): omitting outgoing-argument stack slot wipe leaks secret at `stack 0`. -/
theorem counterexample_missing_out_slot_wipe_leaks_secret :
    let cfg : CryptoSafeFrame := ⟨1, 1⟩
    let st1 := zeroState
    let st2 := zeroState.setStack 0 (BitVec.ofNat 64 0x1337C0DE)
    PublicStateEq cfg false st1 st2 ∧
    buggyEpilogueSkipOutSlots cfg false st1 ≠ buggyEpilogueSkipOutSlots cfg false st2 := by
  refine ⟨?_, ?_⟩
  · refine ⟨fun _ => rfl, fun h => Bool.noConfusion h, fun _ _ => rfl, fun _ _ => rfl, fun s hs => ?_⟩
    dsimp only at hs
    have hne : s ≠ 0 := by omega
    simp [zeroState, Rv64State.setStack, hne]
  · intro heq
    have hs0 := congrArg (fun s => s.stack 0) heq
    have hv1 : (buggyEpilogueSkipOutSlots ⟨1, 1⟩ false zeroState).stack 0 = 0 := by
      simp [buggyEpilogueSkipOutSlots,
        (zeroFprPrefix_spec false 32 (Nat.le_refl 32) _).2.2,
        (zeroGprPrefix_spec false 32 (Nat.le_refl 32) _).2.2,
        (zeroStackRange_spec 1 1 _).2.2, zeroState]
    have hv2 : (buggyEpilogueSkipOutSlots ⟨1, 1⟩ false (zeroState.setStack 0 (BitVec.ofNat 64 0x1337C0DE))).stack 0 =
        BitVec.ofNat 64 0x1337C0DE := by
      simp [buggyEpilogueSkipOutSlots,
        (zeroFprPrefix_spec false 32 (Nat.le_refl 32) _).2.2,
        (zeroGprPrefix_spec false 32 (Nat.le_refl 32) _).2.2,
        (zeroStackRange_spec 1 1 _).2.2, Rv64State.setStack]
    rw [hv1, hv2] at hs0
    exact absurd hs0 (by decide)

/-! ============================================================================
    Part 7: Kernel-Checked Executable Witnesses (`rfl`)
    ============================================================================ -/

/-- Witness 1: 9 `f64` args -> `fa0..fa7`, then 9th `f64` in `a0` via `fmv.x.d`/`fmv.d.x`. -/
theorem witness_9_f64_uses_a0_fmv :
    (allocParams (List.replicate 9 ArgKind.f64))[8]? =
      some ⟨.f64, .gpr REG_A0, .fmvFprToGpr⟩ := by
  rfl

/-- Witness 2: 8 `f64` + 4 `int64` + 5 `f64` -> `fi = 8, gn = 8, sn = 1`, 17th arg at `stack 0`. -/
theorem witness_mixed_17_args_lp64d :
    let sig := List.replicate 8 ArgKind.f64 ++ List.replicate 4 ArgKind.int64 ++ List.replicate 5 ArgKind.f64
    allocFinalState sig = ⟨8, 8, 1⟩ ∧
    (allocParams sig)[12]? = some ⟨.f64, .gpr ⟨14, by decide⟩, .fmvFprToGpr⟩ ∧
    (allocParams sig)[16]? = some ⟨.f64, .stack 0, .stackFloat⟩ := by
  exact ⟨rfl, rfl, rfl⟩

/-- Witness 3: 10 `int64` + 10 `f64` -> `fi = 8, gn = 8, sn = 4`. -/
theorem witness_10_int_10_f64_counts :
    allocFinalState (List.replicate 10 ArgKind.int64 ++ List.replicate 10 ArgKind.f64) = ⟨8, 8, 4⟩ := by
  rfl

end ZedVerify.Rv64Lp64dAbiCryptoSafeSound

/-! ============================================================================
    Part 8: Zero-Trust Axiom Audits (`#print axioms`)
    ============================================================================ -/

#print axioms ZedVerify.Rv64Lp64dAbiCryptoSafeSound.allocParams_injective
#print axioms ZedVerify.Rv64Lp64dAbiCryptoSafeSound.allocParams_bijective_used_range
#print axioms ZedVerify.Rv64Lp64dAbiCryptoSafeSound.allocFinalState_lp64d_spec
#print axioms ZedVerify.Rv64Lp64dAbiCryptoSafeSound.lp64d_caller_callee_agreement
#print axioms ZedVerify.Rv64Lp64dAbiCryptoSafeSound.cryptosafe_epilogue_complete_erasure
#print axioms ZedVerify.Rv64Lp64dAbiCryptoSafeSound.cryptosafe_epilogue_zero_secret_survival
#print axioms ZedVerify.Rv64Lp64dAbiCryptoSafeSound.rv64_lp64d_abi_cryptosafe_sound
#print axioms ZedVerify.Rv64Lp64dAbiCryptoSafeSound.counterexample_naive_f64_spill_disagrees_lp64d
#print axioms ZedVerify.Rv64Lp64dAbiCryptoSafeSound.counterexample_missing_fa0_wipe_leaks_secret
#print axioms ZedVerify.Rv64Lp64dAbiCryptoSafeSound.counterexample_missing_a0_wipe_leaks_secret
#print axioms ZedVerify.Rv64Lp64dAbiCryptoSafeSound.counterexample_missing_out_slot_wipe_leaks_secret
