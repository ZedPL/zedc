/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  CODEX_AUDIT B7 & B8 — RISC-V 64 LP64D Dual Integer/Floating-Point Argument Register Assignment
  (a0..a7, fa0..fa7) and Precomputed O(1) Block-Offset Branch Dispatch Soundness.

  Repository: ZedPL/zedc
  Module: verify/lean/CodexB7B8Rv64Lp64dAbiAndO1BranchSound.lean
  Mirrors:
    - `zed/selfhost/stage1_driver/riscv64_lp64d_abi.zed` (`plan_lp64d_args`, `lp64d_tail_call_ok`)
    - `zed/backend/riscv64_full/lp64d_abi.zed`
    - `zed/backend/riscv64_full/branch_cfg.zed`
      (`rv64_blk_off_lookup`, `rv64_encode_br_checked`, `rv64_encode_jal_checked`,
       `emit_cond_edge`, `emit_uncond_edge`, `rv64_lower_cfg_branches`)

  Standalone (zero imports beyond Lean 4 `Init`), zero-trust checked with:
    lean --trust=0 -DwarningAsError=true verify/lean/CodexB7B8Rv64Lp64dAbiAndO1BranchSound.lean
-/

namespace ZedVerify.CodexB7B8Rv64Lp64dAbiAndO1BranchSound

/-! ============================================================================
    Part 1: RISC-V 64 LP64D Dual Integer / Floating-Point Argument Assignment (B7)
    ============================================================================ -/

/-- 64-bit architectural word (GPR integer/pointer value, IEEE-754 `f64` bits, or stack slot). -/
abbrev Word64 := BitVec 64

/-- LP64D architectural constants: `a0..a7` = `x10..x17`, `fa0..fa7` = `f10..f17`, 8-byte stack slots. -/
def LP64D_ARG_BASE : Nat := 10
def LP64D_ARG_COUNT : Nat := 8
def LP64D_STACK_SLOT_BYTES : Nat := 8

/-- Argument ABI classification in RV64 LP64D (`int64`/pointer vs IEEE-754 `f64`). -/
inductive AbiArgClass where
  | int64
  | f64
  deriving DecidableEq, Repr

/-- LP64D argument placement mirroring `LP64D_LOC` in `riscv64_lp64d_abi.zed`. -/
inductive Lp64dLoc where
  | gpr      (reg : Nat)   -- integer argument in `a0..a7` (`x10..x17`)
  | fpr      (reg : Nat)   -- `f64` argument in `fa0..fa7` (`f10..f17`)
  | f64InGpr (reg : Nat)   -- overflow `f64` bit-cast into remaining `a0..a7` (`x10..x17`)
  | stk      (slot : Nat)  -- stack argument at `[sp + 8 * slot]`
  deriving DecidableEq, Repr

/-- Underlying physical storage cell (collapsing `.gpr r` and `.f64InGpr r` to the same GPR). -/
inductive PhysCell where
  | gprCell (reg : Nat)
  | fprCell (reg : Nat)
  | stkCell (slot : Nat)
  deriving DecidableEq, Repr

def Lp64dLoc.physCell : Lp64dLoc → PhysCell
  | .gpr r      => .gprCell r
  | .fpr r      => .fprCell r
  | .f64InGpr r => .gprCell r
  | .stk s      => .stkCell s

/-- Byte offset from `sp` for outgoing/incoming stack slot `slot`. -/
def stackByteOffset (slot : Nat) : Nat := slot * LP64D_STACK_SLOT_BYTES

/-- Running LP64D argument assignment state (dual GPR/FPR counters + stack slot counter). -/
structure Lp64dState where
  locs     : List Lp64dLoc
  gprUsed  : Nat
  fprUsed  : Nat
  stkCount : Nat
  deriving DecidableEq, Repr

/-- Single-argument LP64D transition mirroring `plan_lp64d_args`. -/
def lp64dStep (st : Lp64dState) (cls : AbiArgClass) : Lp64dState :=
  match cls with
  | .f64 =>
    if st.fprUsed < LP64D_ARG_COUNT then
      { st with
        locs    := st.locs ++ [.fpr (LP64D_ARG_BASE + st.fprUsed)]
        fprUsed := st.fprUsed + 1 }
    else if st.gprUsed < LP64D_ARG_COUNT then
      { st with
        locs    := st.locs ++ [.f64InGpr (LP64D_ARG_BASE + st.gprUsed)]
        gprUsed := st.gprUsed + 1 }
    else
      { st with
        locs     := st.locs ++ [.stk st.stkCount]
        stkCount := st.stkCount + 1 }
  | .int64 =>
    if st.gprUsed < LP64D_ARG_COUNT then
      { st with
        locs    := st.locs ++ [.gpr (LP64D_ARG_BASE + st.gprUsed)]
        gprUsed := st.gprUsed + 1 }
    else
      { st with
        locs     := st.locs ++ [.stk st.stkCount]
        stkCount := st.stkCount + 1 }

/-- Full LP64D argument planner from a given initial state. -/
def planLp64dFrom (st : Lp64dState) : List AbiArgClass → Lp64dState
  | []      => st
  | c :: cs => planLp64dFrom (lp64dStep st c) cs

/-- Canonical LP64D argument planner starting from empty counters. -/
def planLp64dArgs (args : List AbiArgClass) : Lp64dState :=
  planLp64dFrom { locs := [], gprUsed := 0, fprUsed := 0, stkCount := 0 } args

/-- Sibling tail-call eligibility predicate mirroring `lp64d_tail_call_ok`: zero stack spills. -/
def lp64dTailCallOk (args : List AbiArgClass) : Bool :=
  (planLp64dArgs args).stkCount == 0

/-- Well-formedness invariant for `Lp64dState`:
    counters are bounded by 8, every assigned location is strictly below the current counter,
    and all assigned physical storage cells are pairwise distinct. -/
structure Lp64dInv (st : Lp64dState) : Prop where
  gpr_le     : st.gprUsed ≤ LP64D_ARG_COUNT
  fpr_le     : st.fprUsed ≤ LP64D_ARG_COUNT
  len_eq     : st.locs.length = st.gprUsed + st.fprUsed + st.stkCount
  loc_bounds : ∀ l ∈ st.locs,
    match l with
    | .gpr r      => LP64D_ARG_BASE ≤ r ∧ r < LP64D_ARG_BASE + st.gprUsed
    | .f64InGpr r => LP64D_ARG_BASE ≤ r ∧ r < LP64D_ARG_BASE + st.gprUsed
    | .fpr r      => LP64D_ARG_BASE ≤ r ∧ r < LP64D_ARG_BASE + st.fprUsed
    | .stk s      => s < st.stkCount
  phys_nodup : (st.locs.map Lp64dLoc.physCell).Nodup

private theorem nodup_append_singleton {α : Type} {xs : List α} {x : α}
    (hnd : xs.Nodup) (hnot : x ∉ xs) : (xs ++ [x]).Nodup := by
  induction xs with
  | nil => simp
  | cons a tl ih =>
    simp only [List.cons_append, List.nodup_cons] at hnd ⊢
    constructor
    · intro hmem
      simp only [List.mem_append, List.mem_singleton] at hmem
      cases hmem with
      | inl h => exact hnd.1 h
      | inr h => exact hnot (by simp [h])
    · exact ih hnd.2 (fun h => hnot (List.mem_cons_of_mem a h))

private theorem lp64dInv_init :
    Lp64dInv { locs := [], gprUsed := 0, fprUsed := 0, stkCount := 0 } where
  gpr_le := by simp [LP64D_ARG_COUNT]
  fpr_le := by simp [LP64D_ARG_COUNT]
  len_eq := by simp
  loc_bounds := by intro l h; cases h
  phys_nodup := by simp

private theorem lp64dStep_preserves_inv (st : Lp64dState) (cls : AbiArgClass)
    (h : Lp64dInv st) : Lp64dInv (lp64dStep st cls) := by
  cases cls with
  | f64 =>
    unfold lp64dStep
    by_cases hf : st.fprUsed < LP64D_ARG_COUNT
    · simp only [hf, ↓reduceIte]
      refine ⟨h.gpr_le, Nat.succ_le_of_lt hf, ?_, ?_, ?_⟩
      · simp [h.len_eq]; omega
      · intro l hl
        simp only [List.mem_append, List.mem_singleton] at hl
        cases hl with
        | inl hmem =>
          have hb := h.loc_bounds l hmem
          cases l with
          | gpr r => exact hb
          | f64InGpr r => exact hb
          | fpr r => exact ⟨hb.1, Nat.lt_succ_of_lt hb.2⟩
          | stk s => exact hb
        | inr heq =>
          subst heq
          exact ⟨Nat.le_add_right _ _, Nat.lt_succ_self _⟩
      · simp only [List.map_append, List.map_cons, List.map_nil, Lp64dLoc.physCell]
        apply nodup_append_singleton h.phys_nodup
        intro hmem
        rw [List.mem_map] at hmem
        rcases hmem with ⟨l, hl, hcell⟩
        have hb := h.loc_bounds l hl
        cases l with
        | fpr r =>
          simp only [Lp64dLoc.physCell, PhysCell.fprCell.injEq] at hcell
          omega
        | gpr _ => simp [Lp64dLoc.physCell] at hcell
        | f64InGpr _ => simp [Lp64dLoc.physCell] at hcell
        | stk _ => simp [Lp64dLoc.physCell] at hcell
    · simp only [hf, ↓reduceIte]
      by_cases hg : st.gprUsed < LP64D_ARG_COUNT
      · simp only [hg, ↓reduceIte]
        refine ⟨Nat.succ_le_of_lt hg, h.fpr_le, ?_, ?_, ?_⟩
        · simp [h.len_eq]; omega
        · intro l hl
          simp only [List.mem_append, List.mem_singleton] at hl
          cases hl with
          | inl hmem =>
            have hb := h.loc_bounds l hmem
            cases l with
            | gpr r => exact ⟨hb.1, Nat.lt_succ_of_lt hb.2⟩
            | f64InGpr r => exact ⟨hb.1, Nat.lt_succ_of_lt hb.2⟩
            | fpr r => exact hb
            | stk s => exact hb
          | inr heq =>
            subst heq
            exact ⟨Nat.le_add_right _ _, Nat.lt_succ_self _⟩
        · simp only [List.map_append, List.map_cons, List.map_nil, Lp64dLoc.physCell]
          apply nodup_append_singleton h.phys_nodup
          intro hmem
          rw [List.mem_map] at hmem
          rcases hmem with ⟨l, hl, hcell⟩
          have hb := h.loc_bounds l hl
          cases l with
          | gpr r =>
            simp only [Lp64dLoc.physCell, PhysCell.gprCell.injEq] at hcell
            omega
          | f64InGpr r =>
            simp only [Lp64dLoc.physCell, PhysCell.gprCell.injEq] at hcell
            omega
          | fpr _ => simp [Lp64dLoc.physCell] at hcell
          | stk _ => simp [Lp64dLoc.physCell] at hcell
      · simp only [hg, ↓reduceIte]
        refine ⟨h.gpr_le, h.fpr_le, ?_, ?_, ?_⟩
        · simp [h.len_eq]; omega
        · intro l hl
          simp only [List.mem_append, List.mem_singleton] at hl
          cases hl with
          | inl hmem =>
            have hb := h.loc_bounds l hmem
            cases l with
            | gpr r => exact hb
            | f64InGpr r => exact hb
            | fpr r => exact hb
            | stk s => exact Nat.lt_succ_of_lt hb
          | inr heq =>
            subst heq
            exact Nat.lt_succ_self _
        · simp only [List.map_append, List.map_cons, List.map_nil, Lp64dLoc.physCell]
          apply nodup_append_singleton h.phys_nodup
          intro hmem
          rw [List.mem_map] at hmem
          rcases hmem with ⟨l, hl, hcell⟩
          have hb := h.loc_bounds l hl
          cases l with
          | stk s =>
            simp only [Lp64dLoc.physCell, PhysCell.stkCell.injEq] at hcell
            omega
          | gpr _ => simp [Lp64dLoc.physCell] at hcell
          | f64InGpr _ => simp [Lp64dLoc.physCell] at hcell
          | fpr _ => simp [Lp64dLoc.physCell] at hcell
  | int64 =>
    unfold lp64dStep
    by_cases hg : st.gprUsed < LP64D_ARG_COUNT
    · simp only [hg, ↓reduceIte]
      refine ⟨Nat.succ_le_of_lt hg, h.fpr_le, ?_, ?_, ?_⟩
      · simp [h.len_eq]; omega
      · intro l hl
        simp only [List.mem_append, List.mem_singleton] at hl
        cases hl with
        | inl hmem =>
          have hb := h.loc_bounds l hmem
          cases l with
          | gpr r => exact ⟨hb.1, Nat.lt_succ_of_lt hb.2⟩
          | f64InGpr r => exact ⟨hb.1, Nat.lt_succ_of_lt hb.2⟩
          | fpr r => exact hb
          | stk s => exact hb
        | inr heq =>
          subst heq
          exact ⟨Nat.le_add_right _ _, Nat.lt_succ_self _⟩
      · simp only [List.map_append, List.map_cons, List.map_nil, Lp64dLoc.physCell]
        apply nodup_append_singleton h.phys_nodup
        intro hmem
        rw [List.mem_map] at hmem
        rcases hmem with ⟨l, hl, hcell⟩
        have hb := h.loc_bounds l hl
        cases l with
        | gpr r =>
          simp only [Lp64dLoc.physCell, PhysCell.gprCell.injEq] at hcell
          omega
        | f64InGpr r =>
          simp only [Lp64dLoc.physCell, PhysCell.gprCell.injEq] at hcell
          omega
        | fpr _ => simp [Lp64dLoc.physCell] at hcell
        | stk _ => simp [Lp64dLoc.physCell] at hcell
    · simp only [hg, ↓reduceIte]
      refine ⟨h.gpr_le, h.fpr_le, ?_, ?_, ?_⟩
      · simp [h.len_eq]; omega
      · intro l hl
        simp only [List.mem_append, List.mem_singleton] at hl
        cases hl with
        | inl hmem =>
          have hb := h.loc_bounds l hmem
          cases l with
          | gpr r => exact hb
          | f64InGpr r => exact hb
          | fpr r => exact hb
          | stk s => exact Nat.lt_succ_of_lt hb
        | inr heq =>
          subst heq
          exact Nat.lt_succ_self _
      · simp only [List.map_append, List.map_cons, List.map_nil, Lp64dLoc.physCell]
        apply nodup_append_singleton h.phys_nodup
        intro hmem
        rw [List.mem_map] at hmem
        rcases hmem with ⟨l, hl, hcell⟩
        have hb := h.loc_bounds l hl
        cases l with
        | stk s =>
          simp only [Lp64dLoc.physCell, PhysCell.stkCell.injEq] at hcell
          omega
        | gpr _ => simp [Lp64dLoc.physCell] at hcell
        | f64InGpr _ => simp [Lp64dLoc.physCell] at hcell
        | fpr _ => simp [Lp64dLoc.physCell] at hcell

private theorem planLp64dFrom_preserves_inv (st : Lp64dState) (args : List AbiArgClass)
    (h : Lp64dInv st) : Lp64dInv (planLp64dFrom st args) := by
  induction args generalizing st with
  | nil => exact h
  | cons c cs ih => exact ih (lp64dStep st c) (lp64dStep_preserves_inv st c h)

private theorem planLp64dFrom_length (st : Lp64dState) (args : List AbiArgClass) :
    (planLp64dFrom st args).locs.length = st.locs.length + args.length := by
  induction args generalizing st with
  | nil => simp [planLp64dFrom]
  | cons c cs ih =>
    simp only [planLp64dFrom, ih]
    cases c <;> simp only [lp64dStep] <;> split
    all_goals try split
    all_goals simp; omega

/-- Theorem 1 (LP64D Window & Counter Soundness):
    For any argument list, `planLp64dArgs` assigns exactly one location per argument,
    uses at most 8 GPRs (`a0..a7`) and 8 FPRs (`fa0..fa7`), places all register arguments
    within `[10, 17]`, and produces pairwise disjoint physical storage cells. -/
theorem planLp64dArgs_sound (args : List AbiArgClass) :
    let plan := planLp64dArgs args
    plan.locs.length = args.length ∧
    plan.gprUsed ≤ 8 ∧
    plan.fprUsed ≤ 8 ∧
    plan.gprUsed + plan.fprUsed + plan.stkCount = args.length ∧
    (plan.locs.map Lp64dLoc.physCell).Nodup ∧
    (∀ l ∈ plan.locs,
      match l with
      | .gpr r      => 10 ≤ r ∧ r ≤ 17
      | .f64InGpr r => 10 ≤ r ∧ r ≤ 17
      | .fpr r      => 10 ≤ r ∧ r ≤ 17
      | .stk s      => s < plan.stkCount ∧ stackByteOffset s % 8 = 0) := by
  have hinv := planLp64dFrom_preserves_inv _ args lp64dInv_init
  have hlen := planLp64dFrom_length { locs := [], gprUsed := 0, fprUsed := 0, stkCount := 0 } args
  simp only [List.length_nil, Nat.zero_add] at hlen
  have hsum : (planLp64dArgs args).locs.length =
      (planLp64dArgs args).gprUsed + (planLp64dArgs args).fprUsed + (planLp64dArgs args).stkCount :=
    hinv.len_eq
  refine ⟨hlen, hinv.gpr_le, hinv.fpr_le, ?_, hinv.phys_nodup, ?_⟩
  · exact hsum.symm.trans hlen
  · intro l hl
    have hb := hinv.loc_bounds l hl
    cases l with
    | gpr r => exact ⟨hb.1, by have := hinv.gpr_le; unfold LP64D_ARG_BASE LP64D_ARG_COUNT at *; omega⟩
    | f64InGpr r => exact ⟨hb.1, by have := hinv.gpr_le; unfold LP64D_ARG_BASE LP64D_ARG_COUNT at *; omega⟩
    | fpr r => exact ⟨hb.1, by have := hinv.fpr_le; unfold LP64D_ARG_BASE LP64D_ARG_COUNT at *; omega⟩
    | stk s => exact ⟨hb, by simp [stackByteOffset, LP64D_STACK_SLOT_BYTES]⟩

/-! ============================================================================
    Part 2: Operational RV64 Machine State & Caller-to-Callee Roundtrip Soundness
    ============================================================================ -/

/-- Minimal RV64 architectural state for ABI marshaling and CFG execution. -/
structure Rv64Machine where
  pc  : Nat
  gpr : Nat → Word64
  fpr : Nat → Word64
  stk : Nat → Word64

/-- Write a 64-bit value to an LP64D argument location. -/
def writeLoc (m : Rv64Machine) (loc : Lp64dLoc) (v : Word64) : Rv64Machine :=
  match loc with
  | .gpr r      => { m with gpr := fun k => if k = r then v else m.gpr k }
  | .f64InGpr r => { m with gpr := fun k => if k = r then v else m.gpr k }
  | .fpr r      => { m with fpr := fun k => if k = r then v else m.fpr k }
  | .stk s      => { m with stk := fun k => if k = s then v else m.stk k }

/-- Read a 64-bit value from an LP64D argument location. -/
def readLoc (m : Rv64Machine) (loc : Lp64dLoc) : Word64 :=
  match loc with
  | .gpr r      => m.gpr r
  | .f64InGpr r => m.gpr r
  | .fpr r      => m.fpr r
  | .stk s      => m.stk s

/-- Marshal a list of `(location, value)` pairs into machine state in order. -/
def marshalPairs (m : Rv64Machine) : List (Lp64dLoc × Word64) → Rv64Machine
  | []              => m
  | (loc, v) :: rem => marshalPairs (writeLoc m loc v) rem

/-- Full caller argument marshaling for typed arguments `(AbiArgClass × Word64)`. -/
def marshalLp64dCall (m : Rv64Machine) (args : List (AbiArgClass × Word64)) : Rv64Machine :=
  let plan := planLp64dArgs (args.map Prod.fst)
  marshalPairs m (plan.locs.zip (args.map Prod.snd))

/-- Callee prologue parameter extraction reading back all planned locations. -/
def readLp64dParams (m : Rv64Machine) (classes : List AbiArgClass) : List Word64 :=
  (planLp64dArgs classes).locs.map (readLoc m)

private theorem readLoc_writeLoc_same (m : Rv64Machine) (loc : Lp64dLoc) (v : Word64) :
    readLoc (writeLoc m loc v) loc = v := by
  cases loc <;> simp [readLoc, writeLoc]

private theorem readLoc_writeLoc_ne (m : Rv64Machine) (l1 l2 : Lp64dLoc) (v : Word64)
    (hne : l1.physCell ≠ l2.physCell) :
    readLoc (writeLoc m l1 v) l2 = readLoc m l2 := by
  cases l1 <;> cases l2
  all_goals simp only [readLoc, writeLoc, Lp64dLoc.physCell, ne_eq,
    PhysCell.gprCell.injEq, PhysCell.fprCell.injEq, PhysCell.stkCell.injEq] at hne ⊢
  all_goals try rfl
  all_goals simp [Ne.symm hne]

private theorem readLoc_marshalPairs_fresh (m : Rv64Machine)
    (pairs : List (Lp64dLoc × Word64)) (loc : Lp64dLoc)
    (hfresh : loc.physCell ∉ pairs.map (fun p => p.1.physCell)) :
    readLoc (marshalPairs m pairs) loc = readLoc m loc := by
  induction pairs generalizing m with
  | nil => rfl
  | cons p rem ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hfresh
    simp only [marshalPairs]
    rw [ih (writeLoc m p.1 p.2) hfresh.2]
    exact readLoc_writeLoc_ne m p.1 loc p.2 (Ne.symm hfresh.1)

private theorem readPairs_after_marshalPairs (m : Rv64Machine)
    (pairs : List (Lp64dLoc × Word64))
    (hnd : (pairs.map (fun p => p.1.physCell)).Nodup) :
    (pairs.map Prod.fst).map (readLoc (marshalPairs m pairs)) = pairs.map Prod.snd := by
  induction pairs generalizing m with
  | nil => rfl
  | cons p rem ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd ⊢
    simp only [marshalPairs]
    rw [readLoc_marshalPairs_fresh (writeLoc m p.1 p.2) rem p.1 hnd.1,
        readLoc_writeLoc_same,
        ih (writeLoc m p.1 p.2) hnd.2]

private theorem map_fst_zip_eq {α β : Type} (xs : List α) (ys : List β)
    (hlen : xs.length = ys.length) :
    (xs.zip ys).map Prod.fst = xs := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp at hlen ⊢
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.zip_cons_cons, List.map_cons]
      exact congrArg (x :: ·) (ih ys (Nat.succ.inj hlen))

private theorem map_snd_zip_eq {α β : Type} (xs : List α) (ys : List β)
    (hlen : xs.length = ys.length) :
    (xs.zip ys).map Prod.snd = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp at hlen ⊢
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.zip_cons_cons, List.map_cons]
      exact congrArg (y :: ·) (ih ys (Nat.succ.inj hlen))

/-- Theorem 2 (Caller-to-Callee Exact LP64D Roundtrip Soundness):
    Marshaling any list of typed 64-bit arguments according to `planLp64dArgs` and reading
    them back in the callee prologue recovers every argument bit-for-bit identically. -/
theorem lp64d_caller_callee_roundtrip (m : Rv64Machine)
    (args : List (AbiArgClass × Word64)) :
    readLp64dParams (marshalLp64dCall m args) (args.map Prod.fst) = args.map Prod.snd := by
  unfold readLp64dParams marshalLp64dCall
  have hs := planLp64dArgs_sound (args.map Prod.fst)
  have hlen : (planLp64dArgs (args.map Prod.fst)).locs.length = (args.map Prod.snd).length := by
    simp [hs.1]
  have hfst : ((planLp64dArgs (args.map Prod.fst)).locs.zip (args.map Prod.snd)).map Prod.fst =
      (planLp64dArgs (args.map Prod.fst)).locs := map_fst_zip_eq _ _ hlen
  have hsnd : ((planLp64dArgs (args.map Prod.fst)).locs.zip (args.map Prod.snd)).map Prod.snd =
      args.map Prod.snd := map_snd_zip_eq _ _ hlen
  have hnd : (((planLp64dArgs (args.map Prod.fst)).locs.zip (args.map Prod.snd)).map
      (fun p => p.1.physCell)).Nodup := by
    have hcomp : (((planLp64dArgs (args.map Prod.fst)).locs.zip (args.map Prod.snd)).map
        (fun p => p.1.physCell)) =
        (((planLp64dArgs (args.map Prod.fst)).locs.zip (args.map Prod.snd)).map Prod.fst).map
          Lp64dLoc.physCell := by
      rw [List.map_map]; rfl
    rw [hcomp, hfst]
    exact hs.2.2.2.2.1
  have hrt := readPairs_after_marshalPairs m
    ((planLp64dArgs (args.map Prod.fst)).locs.zip (args.map Prod.snd)) hnd
  rw [hfst, hsnd] at hrt
  exact hrt

private theorem marshalPairs_preserves_pc (m : Rv64Machine)
    (pairs : List (Lp64dLoc × Word64)) :
    (marshalPairs m pairs).pc = m.pc := by
  induction pairs generalizing m with
  | nil => rfl
  | cons p rem ih =>
    simp only [marshalPairs]
    rw [ih (writeLoc m p.1 p.2)]
    cases p.1 <;> rfl

private theorem marshalPairs_preserves_non_arg_gpr (m : Rv64Machine)
    (pairs : List (Lp64dLoc × Word64)) (r : Nat)
    (hguard : ∀ p ∈ pairs, p.1.physCell ≠ .gprCell r) :
    (marshalPairs m pairs).gpr r = m.gpr r := by
  induction pairs generalizing m with
  | nil => rfl
  | cons p rem ih =>
    simp only [marshalPairs]
    rw [ih (writeLoc m p.1 p.2) (fun q hq => hguard q (List.mem_cons_of_mem p hq))]
    have hp := hguard p (List.mem_cons_self ..)
    cases hloc : p.1 with
    | gpr k =>
      simp only [hloc, Lp64dLoc.physCell, ne_eq, PhysCell.gprCell.injEq] at hp
      simp [writeLoc, Ne.symm hp]
    | f64InGpr k =>
      simp only [hloc, Lp64dLoc.physCell, ne_eq, PhysCell.gprCell.injEq] at hp
      simp [writeLoc, Ne.symm hp]
    | fpr _ => simp [writeLoc]
    | stk _ => simp [writeLoc]

private theorem marshalPairs_preserves_non_arg_fpr (m : Rv64Machine)
    (pairs : List (Lp64dLoc × Word64)) (r : Nat)
    (hguard : ∀ p ∈ pairs, p.1.physCell ≠ .fprCell r) :
    (marshalPairs m pairs).fpr r = m.fpr r := by
  induction pairs generalizing m with
  | nil => rfl
  | cons p rem ih =>
    simp only [marshalPairs]
    rw [ih (writeLoc m p.1 p.2) (fun q hq => hguard q (List.mem_cons_of_mem p hq))]
    have hp := hguard p (List.mem_cons_self ..)
    cases hloc : p.1 with
    | fpr k =>
      simp only [hloc, Lp64dLoc.physCell, ne_eq, PhysCell.fprCell.injEq] at hp
      simp [writeLoc, Ne.symm hp]
    | gpr _ => simp [writeLoc]
    | f64InGpr _ => simp [writeLoc]
    | stk _ => simp [writeLoc]

private theorem mem_fst_of_mem_zip {α β : Type} {xs : List α} {ys : List β} {p : α × β}
    (hp : p ∈ xs.zip ys) : p.1 ∈ xs := by
  induction xs generalizing ys with
  | nil => cases hp
  | cons x xs ih =>
    cases ys with
    | nil => cases hp
    | cons y ys =>
      simp only [List.zip_cons_cons, List.mem_cons] at hp
      cases hp with
      | inl heq => subst heq; exact List.mem_cons_self ..
      | inr htl => exact List.mem_cons_of_mem x (ih htl)

/-- Theorem 3 (Non-Interference / Callee-Saved Register Preservation):
    LP64D call marshaling preserves `pc` and every GPR/FPR outside the argument window `[10, 17]`
    (including `ra`, `sp`, `s0..s11`, `fs0..fs11`). -/
theorem marshalLp64dCall_preserves_non_arg_regs (m : Rv64Machine)
    (args : List (AbiArgClass × Word64)) (r : Nat) (hout : r < 10 ∨ 17 < r) :
    (marshalLp64dCall m args).pc = m.pc ∧
    (marshalLp64dCall m args).gpr r = m.gpr r ∧
    (marshalLp64dCall m args).fpr r = m.fpr r := by
  unfold marshalLp64dCall
  have hs := planLp64dArgs_sound (args.map Prod.fst)
  refine ⟨marshalPairs_preserves_pc _ _, ?_, ?_⟩
  · apply marshalPairs_preserves_non_arg_gpr
    intro p hp
    have hl := hs.2.2.2.2.2 p.1 (mem_fst_of_mem_zip hp)
    cases hloc : p.1 with
    | gpr k =>
      rw [hloc] at hl
      simp only [Lp64dLoc.physCell, ne_eq, PhysCell.gprCell.injEq]
      omega
    | f64InGpr k =>
      rw [hloc] at hl
      simp only [Lp64dLoc.physCell, ne_eq, PhysCell.gprCell.injEq]
      omega
    | fpr _ => simp [Lp64dLoc.physCell]
    | stk _ => simp [Lp64dLoc.physCell]
  · apply marshalPairs_preserves_non_arg_fpr
    intro p hp
    have hl := hs.2.2.2.2.2 p.1 (mem_fst_of_mem_zip hp)
    cases hloc : p.1 with
    | fpr k =>
      rw [hloc] at hl
      simp only [Lp64dLoc.physCell, ne_eq, PhysCell.fprCell.injEq]
      omega
    | gpr _ => simp [Lp64dLoc.physCell]
    | f64InGpr _ => simp [Lp64dLoc.physCell]
    | stk _ => simp [Lp64dLoc.physCell]

/-- Theorem 4 (Tail-Call Register-Only Soundness):
    When `lp64dTailCallOk args = true`, zero stack slots are used and every argument is placed
    strictly in `a0..a7` or `fa0..fa7`, leaving the caller's stack frame completely untouched. -/
theorem lp64dTailCallOk_no_stack_mutation (m : Rv64Machine)
    (args : List (AbiArgClass × Word64))
    (hok : lp64dTailCallOk (args.map Prod.fst) = true) :
    (∀ l ∈ (planLp64dArgs (args.map Prod.fst)).locs, ∀ s, l ≠ .stk s) ∧
    (∀ s, (marshalLp64dCall m args).stk s = m.stk s) := by
  have hstk0 : (planLp64dArgs (args.map Prod.fst)).stkCount = 0 := by
    unfold lp64dTailCallOk at hok
    exact beq_iff_eq.mp hok
  have hs := planLp64dArgs_sound (args.map Prod.fst)
  have hnostk : ∀ l ∈ (planLp64dArgs (args.map Prod.fst)).locs, ∀ s, l ≠ .stk s := by
    intro l hl s heq
    have hb := hs.2.2.2.2.2 l hl
    rw [heq, hstk0] at hb
    omega
  refine ⟨hnostk, ?_⟩
  intro s
  unfold marshalLp64dCall
  have hpres : ∀ (m0 : Rv64Machine) (ps : List (Lp64dLoc × Word64)),
      (∀ p ∈ ps, ∀ k, p.1 ≠ .stk k) → (marshalPairs m0 ps).stk s = m0.stk s := by
    intro m0 ps
    induction ps generalizing m0 with
    | nil => intro _; rfl
    | cons p rem ih =>
      intro hall
      simp only [marshalPairs]
      rw [ih (writeLoc m0 p.1 p.2) (fun q hq => hall q (List.mem_cons_of_mem p hq))]
      have hp := hall p (List.mem_cons_self ..)
      cases hloc : p.1 with
      | stk k => exact absurd hloc (hp k)
      | gpr _ => simp [writeLoc]
      | fpr _ => simp [writeLoc]
      | f64InGpr _ => simp [writeLoc]
  exact hpres m _ (fun p hp => hnostk p.1 (mem_fst_of_mem_zip hp))

/-! ============================================================================
    Part 3: Precomputed O(1) Block-Offset Table & Fail-Closed Branch Dispatch (B8)
    ============================================================================ -/

/-- Architectural RV64 B-type (`±4 KiB`) and J-type (`±1 MiB`) signed byte displacement bounds. -/
def RV64_B_MIN : Int := -4096
def RV64_B_MAX : Int := 4094
def RV64_J_MIN : Int := -1048576
def RV64_J_MAX : Int := 1048574

/-- Fail-closed CFG branch dispatch errors mirroring `Rv64BranchErr` in `branch_cfg.zed`. -/
inductive Rv64BranchErr where
  | invalidBlock      (blk : Nat)
  | misalignedTarget  (rel : Int)
  | jumpRangeExceeded (rel : Int)
  deriving DecidableEq, Repr

/-- Reference O(B) linear prefix-sum byte offset of block `b` given per-block 32-bit word counts. -/
def linearScanBlockOff (blockWords : List Nat) (b : Nat) : Option Nat :=
  if b < blockWords.length then
    some (4 * (blockWords.take b).foldl (· + ·) 0)
  else
    none

/-- Single-pass O(B) builder producing the precomputed block-offset table (`Array Nat`). -/
def buildBlockOffsAux (acc : Array Nat) (curOff : Nat) : List Nat → Array Nat
  | []      => acc
  | w :: ws => buildBlockOffsAux (acc.push curOff) (curOff + 4 * w) ws

def buildBlockOffs (blockWords : List Nat) : Array Nat :=
  buildBlockOffsAux #[] 0 blockWords

/-- O(1) direct indexed block-offset lookup mirroring `rv64_blk_off_lookup`. -/
def o1BlockOffLookup (blockOffs : Array Nat) (b : Nat) : Option Nat :=
  blockOffs[b]?

private theorem foldl_add_init (xs : List Nat) (init : Nat) :
    xs.foldl (· + ·) init = init + xs.foldl (· + ·) 0 := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (init + x), ih x]
    omega

private theorem buildBlockOffsAux_size (acc : Array Nat) (cur : Nat) (ws : List Nat) :
    (buildBlockOffsAux acc cur ws).size = acc.size + ws.length := by
  induction ws generalizing acc cur with
  | nil => simp [buildBlockOffsAux]
  | cons w ws ih =>
    simp only [buildBlockOffsAux, ih, Array.size_push, List.length_cons]
    omega

private theorem buildBlockOffsAux_get_old (acc : Array Nat) (cur : Nat) (ws : List Nat)
    (i : Nat) (hi : i < acc.size) :
    (buildBlockOffsAux acc cur ws)[i]? = acc[i]? := by
  induction ws generalizing acc cur with
  | nil => rfl
  | cons w ws ih =>
    simp only [buildBlockOffsAux]
    have hi' : i < (acc.push cur).size := by simp; omega
    rw [ih (acc.push cur) (cur + 4 * w) hi']
    rw [Array.getElem?_push]
    have hne : i ≠ acc.size := Nat.ne_of_lt hi
    simp [hi, hne]

private theorem buildBlockOffsAux_get_new (acc : Array Nat) (cur : Nat) (ws : List Nat)
    (k : Nat) (hk : k < ws.length) :
    (buildBlockOffsAux acc cur ws)[acc.size + k]? =
      some (cur + 4 * (ws.take k).foldl (· + ·) 0) := by
  induction ws generalizing acc cur k with
  | nil => cases hk
  | cons w ws ih =>
    cases k with
    | zero =>
      simp only [Nat.add_zero, List.take_zero, List.foldl_nil, Nat.mul_zero]
      simp only [buildBlockOffsAux]
      have hsz : acc.size < (acc.push cur).size := by simp
      rw [buildBlockOffsAux_get_old (acc.push cur) (cur + 4 * w) ws acc.size hsz]
      simp
    | succ k' =>
      simp only [buildBlockOffsAux, List.take_succ_cons, List.foldl_cons, Nat.zero_add]
      have hk' : k' < ws.length := Nat.lt_of_succ_lt_succ hk
      have heq : acc.size + (k' + 1) = (acc.push cur).size + k' := by simp; omega
      rw [heq, ih (acc.push cur) (cur + 4 * w) k' hk', foldl_add_init (ws.take k') w]
      congr 1
      omega

/-- Theorem 5 (O(1) Precomputed Block-Offset Lookup = Linear Scan Exact Equivalence):
    For every block index `b` (in-bounds or out-of-bounds), the O(1) indexed lookup in
    `buildBlockOffs blockWords` returns the exact same result as the O(B) linear prefix sum. -/
theorem o1BlockOffLookup_eq_linearScan (blockWords : List Nat) (b : Nat) :
    o1BlockOffLookup (buildBlockOffs blockWords) b = linearScanBlockOff blockWords b := by
  unfold o1BlockOffLookup buildBlockOffs linearScanBlockOff
  by_cases hb : b < blockWords.length
  · simp only [hb, ↓reduceIte]
    have h := buildBlockOffsAux_get_new #[] 0 blockWords b hb
    simp only [Array.size_empty, Nat.zero_add] at h
    exact h
  · simp only [hb, ↓reduceIte]
    have hsz : (buildBlockOffsAux #[] 0 blockWords).size = blockWords.length := by
      rw [buildBlockOffsAux_size]; simp
    exact Array.getElem?_eq_none (by omega)

/-- Theorem 6 (4-Byte Alignment & Strict Monotonicity of Precomputed Block Offsets):
    Every valid block offset is 4-byte aligned, and if all blocks contain at least one 32-bit
    instruction, strictly earlier blocks have strictly smaller byte offsets. -/
theorem blockOffs_aligned4_and_mono (blockWords : List Nat) :
    (∀ b off, o1BlockOffLookup (buildBlockOffs blockWords) b = some off → off % 4 = 0) ∧
    ((∀ w ∈ blockWords, 0 < w) →
      ∀ b1 b2 o1 o2,
        b1 < b2 →
        o1BlockOffLookup (buildBlockOffs blockWords) b1 = some o1 →
        o1BlockOffLookup (buildBlockOffs blockWords) b2 = some o2 →
        o1 < o2) := by
  constructor
  · intro b off h
    rw [o1BlockOffLookup_eq_linearScan] at h
    unfold linearScanBlockOff at h
    split at h
    · cases h; omega
    · cases h
  · intro hpos b1 b2 o1 o2 hlt h1 h2
    rw [o1BlockOffLookup_eq_linearScan] at h1 h2
    unfold linearScanBlockOff at h1 h2
    split at h1
    · split at h2
      · cases h1; cases h2
        have hsum : ∀ (xs : List Nat) (i j : Nat),
            (∀ w ∈ xs, 0 < w) → i < j → j ≤ xs.length →
            (xs.take i).foldl (· + ·) 0 < (xs.take j).foldl (· + ·) 0 := by
          intro xs
          induction xs with
          | nil => intro i j _ _ hj; simp at hj; omega
          | cons x xs ih =>
            intro i j hp hij hj
            have hx : 0 < x := hp x (List.mem_cons_self ..)
            have htl : ∀ w ∈ xs, 0 < w := fun w hw => hp w (List.mem_cons_of_mem x hw)
            cases i with
            | zero =>
              cases j with
              | zero => omega
              | succ j' =>
                simp only [List.take_zero, List.foldl_nil, List.take_succ_cons,
                  List.foldl_cons, Nat.zero_add]
                rw [foldl_add_init (xs.take j') x]
                omega
            | succ i' =>
              cases j with
              | zero => omega
              | succ j' =>
                simp only [List.take_succ_cons, List.foldl_cons, Nat.zero_add]
                rw [foldl_add_init (xs.take i') x, foldl_add_init (xs.take j') x]
                have := ih i' j' htl (Nat.lt_of_succ_lt_succ hij) (Nat.le_of_succ_le_succ hj)
                omega
        have := hsum blockWords b1 b2 hpos hlt (Nat.le_of_lt ‹b2 < blockWords.length›)
        omega
      · cases h2
    · cases h1

/-! ### Checked B-Type / J-Type Encoding & Relaxed Long-Branch Operational Semantics -/

/-- Checked B-type branch encoder mirroring `rv64_encode_br_checked`. -/
def encodeBChecked (relBytes : Int) : Except Rv64BranchErr Int :=
  if relBytes % 4 ≠ 0 then
    .error (.misalignedTarget relBytes)
  else if relBytes < RV64_B_MIN || relBytes > RV64_B_MAX then
    .error (.jumpRangeExceeded relBytes)
  else
    .ok relBytes

/-- Checked J-type `jal` encoder mirroring `rv64_encode_jal_checked`. -/
def encodeJChecked (relBytes : Int) : Except Rv64BranchErr Int :=
  if relBytes % 4 ≠ 0 then
    .error (.misalignedTarget relBytes)
  else if relBytes < RV64_J_MIN || relBytes > RV64_J_MAX then
    .error (.jumpRangeExceeded relBytes)
  else
    .ok relBytes

/-- Emitted conditional branch sequence from `emit_cond_edge`:
    either a single short B-type branch (`bcc rel`) or a 2-word relaxed long branch
    (`b!cc +8; jal relJal`). -/
inductive EmittedCondBranch where
  | shortBr   (rel : Int)
  | relaxedBr (relJal : Int)
  deriving DecidableEq, Repr

/-- Lower one conditional branch from `curPc` to `targetBlk` using O(1) `blockOffs`,
    automatically relaxing to `b!cc +8; jal` when B-type `[-4096, 4094]` overflows,
    and failing closed on invalid blocks, misalignment, or J-type overflow. -/
def lowerCondBranchO1 (blockOffs : Array Nat) (curPc : Nat) (targetBlk : Nat) :
    Except Rv64BranchErr EmittedCondBranch :=
  match o1BlockOffLookup blockOffs targetBlk with
  | none => .error (.invalidBlock targetBlk)
  | some tgtOff =>
    let rel : Int := (tgtOff : Int) - (curPc : Int)
    match encodeBChecked rel with
    | .ok d => .ok (.shortBr d)
    | .error (.misalignedTarget r) => .error (.misalignedTarget r)
    | .error (.invalidBlock b) => .error (.invalidBlock b)
    | .error (.jumpRangeExceeded _) =>
      -- Relaxed sequence: word 0 at `curPc` is `b!cc +8`, word 1 at `curPc + 4` is `jal relJal`
      let jalPc : Int := (curPc : Int) + 4
      let relJal : Int := (tgtOff : Int) - jalPc
      match encodeJChecked relJal with
      | .ok dj => .ok (.relaxedBr dj)
      | .error e => .error e

/-- Concrete RV64 PC semantics of an `EmittedCondBranch` starting at `curPc` under condition `cond`.
    Returns the resulting PC (as an `Int` to make signed displacement arithmetic exact). -/
def execCondBranchPc (curPc : Nat) (br : EmittedCondBranch) (cond : Bool) : Int :=
  match br with
  | .shortBr d =>
    if cond then (curPc : Int) + d else (curPc : Int) + 4
  | .relaxedBr dj =>
    -- `b!cc +8` jumps to `curPc + 8` when `!cond`; otherwise falls through to `curPc + 4`
    -- where `jal dj` jumps to `(curPc + 4) + dj`.
    if !cond then (curPc : Int) + 8 else ((curPc : Int) + 4) + dj

/-- Fallthrough PC immediately after the emitted conditional branch sequence. -/
def branchFallthroughPc (curPc : Nat) : EmittedCondBranch → Int
  | .shortBr _   => (curPc : Int) + 4
  | .relaxedBr _ => (curPc : Int) + 8

/-- Theorem 7 (O(1) Branch Dispatch & Long-Branch Relaxation Exact Target Soundness):
    Whenever `lowerCondBranchO1` succeeds on `(blockOffs, curPc, targetBlk)`, executing the
    emitted instruction sequence (whether short B-type or relaxed `b!cc +8; jal`) lands on
    the exact precomputed target block offset when `cond = true`, and on the exact
    fallthrough PC when `cond = false`. -/
theorem lowerCondBranchO1_exec_sound (blockOffs : Array Nat) (curPc targetBlk : Nat)
    (br : EmittedCondBranch)
    (hok : lowerCondBranchO1 blockOffs curPc targetBlk = .ok br) :
    ∃ tgtOff,
      o1BlockOffLookup blockOffs targetBlk = some tgtOff ∧
      execCondBranchPc curPc br true = (tgtOff : Int) ∧
      execCondBranchPc curPc br false = branchFallthroughPc curPc br := by
  unfold lowerCondBranchO1 at hok
  cases hlk : o1BlockOffLookup blockOffs targetBlk with
  | none =>
    rw [hlk] at hok; cases hok
  | some tgtOff =>
    rw [hlk] at hok
    dsimp only at hok
    refine ⟨tgtOff, rfl, ?_⟩
    cases hb : encodeBChecked ((tgtOff : Int) - (curPc : Int)) with
    | ok d =>
      rw [hb] at hok
      cases hok
      unfold encodeBChecked at hb
      split at hb
      · cases hb
      · split at hb
        · cases hb
        · cases hb
          simp [execCondBranchPc, branchFallthroughPc]
          omega
    | error e =>
      rw [hb] at hok
      cases e with
      | invalidBlock _ => cases hok
      | misalignedTarget _ => cases hok
      | jumpRangeExceeded _ =>
        dsimp only at hok
        cases hj : encodeJChecked ((tgtOff : Int) - ((curPc : Int) + 4)) with
        | error _ => rw [hj] at hok; cases hok
        | ok dj =>
          rw [hj] at hok
          cases hok
          unfold encodeJChecked at hj
          split at hj
          · cases hj
          · split at hj
            · cases hj
            · cases hj
              simp [execCondBranchPc, branchFallthroughPc]
              omega

/-- Theorem 8 (End-to-End Combined B7 + B8 Soundness):
    Marshaling typed LP64D arguments into an RV64 machine state and then dispatching an O(1)
    conditional branch to a valid target block `targetBlk` (with `cond = true`) lands at the
    exact linear-scan byte offset of `targetBlk` while preserving every marshaled argument
    bit-for-bit identically for the callee prologue. -/
theorem rv64_lp64d_and_o1_branch_dispatch_sound
    (m : Rv64Machine) (args : List (AbiArgClass × Word64))
    (blockWords : List Nat) (curPc targetBlk : Nat) (br : EmittedCondBranch)
    (hok : lowerCondBranchO1 (buildBlockOffs blockWords) curPc targetBlk = .ok br) :
    ∃ tgtOff,
      linearScanBlockOff blockWords targetBlk = some tgtOff ∧
      let mCall := marshalLp64dCall m args
      let mNext : Rv64Machine := { mCall with pc := tgtOff }
      execCondBranchPc curPc br true = (mNext.pc : Int) ∧
      readLp64dParams mNext (args.map Prod.fst) = args.map Prod.snd := by
  rcases lowerCondBranchO1_exec_sound (buildBlockOffs blockWords) curPc targetBlk br hok with
    ⟨tgtOff, hlk, htrue, _⟩
  rw [o1BlockOffLookup_eq_linearScan] at hlk
  refine ⟨tgtOff, hlk, ?_, ?_⟩
  · exact htrue
  · exact lp64d_caller_callee_roundtrip m args

/-! ============================================================================
    Part 4: Fail-Closed Negative-Control Theorems (Counterexamples)
    ============================================================================ -/

/-- Negative Control 1 (Dual-Bank Separation vs. Naive Single-Counter Bug):
    Under LP64D, 1 `int64` followed by 1 `f64` occupies `a0` (`gpr 10`) and `fa0` (`fpr 10`)
    with distinct physical cells, never aliasing `a0` and never spilling. -/
theorem neg_dual_bank_no_alias_int_and_f64 :
    let p := planLp64dArgs [.int64, .f64]
    p.locs = [.gpr 10, .fpr 10] ∧
    (Lp64dLoc.gpr 10).physCell ≠ (Lp64dLoc.fpr 10).physCell ∧
    p.stkCount = 0 := by
  decide

/-- Negative Control 2 (9th `f64` Overflows into `a0`, NOT Stack Slot 0):
    When all 8 FPRs (`fa0..fa7`) are full and GPRs remain free, the 9th `f64` must be
    placed in `.f64InGpr 10` (`a0`), NOT `.stk 0`. -/
theorem neg_ninth_f64_uses_gpr_not_stack :
    let nineF64 := List.replicate 9 AbiArgClass.f64
    let p := planLp64dArgs nineF64
    p.locs[8]? = some (.f64InGpr 10) ∧
    p.locs[8]? ≠ some (.stk 0) ∧
    lp64dTailCallOk nineF64 = true := by
  decide

/-- Negative Control 3 (17th Argument Exceeds 16-Register Capacity and Rejects Tail Call):
    8 `f64` + 8 `int64` fills both banks with 0 spills, but a 17th argument spills to
    stack slot 0 (`[sp + 0]`) and fails `lp64dTailCallOk`. -/
theorem neg_seventeenth_arg_rejects_tailcall :
    let sixteen := List.replicate 8 AbiArgClass.f64 ++ List.replicate 8 AbiArgClass.int64
    let seventeen := sixteen ++ [.int64]
    lp64dTailCallOk sixteen = true ∧
    lp64dTailCallOk seventeen = false ∧
    (planLp64dArgs seventeen).stkCount = 1 := by
  decide

/-- Negative Control 4 (Out-of-Bounds Block Index Fails Closed):
    Dispatching to a block index `≥ blockWords.length` returns `.error (.invalidBlock b)`. -/
theorem neg_oob_block_fails_closed :
    lowerCondBranchO1 (buildBlockOffs [2, 3, 1]) 0 3 = .error (.invalidBlock 3) := rfl

/-- Negative Control 5 (Misaligned Displacement Fails Closed):
    A non-4-byte-aligned displacement (`rel = 6`) is rejected by both B-type and J-type encoders. -/
theorem neg_misaligned_target_fails_closed :
    encodeBChecked 6 = .error (.misalignedTarget 6) ∧
    encodeJChecked 6 = .error (.misalignedTarget 6) := ⟨rfl, rfl⟩

/-- Negative Control 6 (B-Type Overflow Triggers Automatic `b!cc +8; jal` Relaxation):
    A 4096-byte forward target exceeds B-type `+4094` max (`encodeBChecked 4096` fails closed),
    so `lowerCondBranchO1` automatically relaxes to `relaxedBr 4092` which lands exactly at `4096`. -/
theorem neg_b_type_overflow_relaxes_to_jal :
    encodeBChecked 4096 = .error (.jumpRangeExceeded 4096) ∧
    lowerCondBranchO1 (buildBlockOffs [1024, 1]) 0 1 = .ok (.relaxedBr 4092) ∧
    execCondBranchPc 0 (.relaxedBr 4092) true = 4096 ∧
    execCondBranchPc 0 (.relaxedBr 4092) false = 8 := ⟨rfl, rfl, rfl, rfl⟩

/-- Negative Control 7 (J-Type Overflow Beyond ±1 MiB Fails Closed):
    A target beyond `+1048574` bytes fails closed with `.error (.jumpRangeExceeded _)`. -/
theorem neg_j_type_overflow_fails_closed :
    encodeJChecked 1048576 = .error (.jumpRangeExceeded 1048576) ∧
    lowerCondBranchO1 (buildBlockOffs [262145, 1]) 0 1 = .error (.jumpRangeExceeded 1048576) :=
  ⟨rfl, rfl⟩

/-! ============================================================================
    Part 5: Zero-Trust Kernel Axiom Audits (`#guard_msgs in #print axioms`)
    ============================================================================ -/

/--
info: 'ZedVerify.CodexB7B8Rv64Lp64dAbiAndO1BranchSound.planLp64dArgs_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.CodexB7B8Rv64Lp64dAbiAndO1BranchSound.planLp64dArgs_sound

/--
info: 'ZedVerify.CodexB7B8Rv64Lp64dAbiAndO1BranchSound.lp64d_caller_callee_roundtrip' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.CodexB7B8Rv64Lp64dAbiAndO1BranchSound.lp64d_caller_callee_roundtrip

/--
info: 'ZedVerify.CodexB7B8Rv64Lp64dAbiAndO1BranchSound.marshalLp64dCall_preserves_non_arg_regs' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.CodexB7B8Rv64Lp64dAbiAndO1BranchSound.marshalLp64dCall_preserves_non_arg_regs

/--
info: 'ZedVerify.CodexB7B8Rv64Lp64dAbiAndO1BranchSound.lp64dTailCallOk_no_stack_mutation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.CodexB7B8Rv64Lp64dAbiAndO1BranchSound.lp64dTailCallOk_no_stack_mutation

/--
info: 'ZedVerify.CodexB7B8Rv64Lp64dAbiAndO1BranchSound.o1BlockOffLookup_eq_linearScan' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.CodexB7B8Rv64Lp64dAbiAndO1BranchSound.o1BlockOffLookup_eq_linearScan

/--
info: 'ZedVerify.CodexB7B8Rv64Lp64dAbiAndO1BranchSound.blockOffs_aligned4_and_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.CodexB7B8Rv64Lp64dAbiAndO1BranchSound.blockOffs_aligned4_and_mono

/--
info: 'ZedVerify.CodexB7B8Rv64Lp64dAbiAndO1BranchSound.lowerCondBranchO1_exec_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.CodexB7B8Rv64Lp64dAbiAndO1BranchSound.lowerCondBranchO1_exec_sound

/--
info: 'ZedVerify.CodexB7B8Rv64Lp64dAbiAndO1BranchSound.rv64_lp64d_and_o1_branch_dispatch_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.CodexB7B8Rv64Lp64dAbiAndO1BranchSound.rv64_lp64d_and_o1_branch_dispatch_sound

end ZedVerify.CodexB7B8Rv64Lp64dAbiAndO1BranchSound
