/-
  CLAUDE R1/R2/R4 RISC-V 64 LP64D ABI, Fail-Closed Opcode Lowering & `@cryptosafe` Epilogue Zeroization.
  Pure Lean 4 core + `Init` (zero external imports, zero axioms):
  1. R1: RISC-V 64 LP64D argument placement (`gpr`, `fpr`, `f64InGpr`, `stk`), including `>= 9` `f64`
     arguments spilling into free `a0..a7` before stack, accounting invariants, register-range & disjointness
     soundness, tail-call register-fit validation, and negative counterexamples.
  2. R2: Fail-closed Low-ZIR integer/FP condition-code and opcode lowering (`rvCmpBrF3`, `lowerRvFcmpCC`,
     `lowerRvIntOp`, `lowerRvF64Op`), exact signed/unsigned branch semantics, `bitXor(_, 1)` branch
     inversion involution, and fail-closed rejection / missing-swap counterexamples.
  3. R4: `@cryptosafe` epilogue zeroization of non-return caller-saved GPRs/FPRs plus spill & outgoing-arg
     stack slots, return-register & tail-call argument preservation, callee-saved & saved-frame isolation,
     frameless suppression, spilled-FMA below-SP scratch-slot wipe, idempotence, and leak counterexamples.
-/

namespace Riscv64Lp64dCryptosafeZeroizeSound

/-! ## 1. R1: RISC-V 64 LP64D Argument Passing & Tail-Call Register Fit -/

inductive Lp64dLoc where
  | gpr | fpr | f64InGpr | stk
  deriving DecidableEq, Repr

/-- Physical storage bank for non-aliasing proofs (`gpr` and `f64InGpr` share `a0..a7`). -/
inductive PhysBank where
  | gprBank | fprBank | stkBank
  deriving DecidableEq, Repr

structure ArgPlacement where
  loc  : Lp64dLoc
  slot : Nat
  deriving DecidableEq, Repr

def ArgPlacement.bank : ArgPlacement → PhysBank
  | ⟨.gpr, _⟩ | ⟨.f64InGpr, _⟩ => .gprBank
  | ⟨.fpr, _⟩                  => .fprBank
  | ⟨.stk, _⟩                  => .stkBank

def ArgPlacement.physKey (p : ArgPlacement) : PhysBank × Nat := (p.bank, p.slot)

structure Lp64dPlan where
  placements : List ArgPlacement
  gprUsed    : Nat
  fprUsed    : Nat
  stkCount   : Nat
  deriving DecidableEq, Repr

/-- Single-step state transition mirroring `plan_lp64d_args` in `riscv64_lp64d_abi.zed`. -/
def stepLp64d (st : Lp64dPlan) (isF64 : Bool) : Lp64dPlan :=
  match isF64 with
  | true =>
    if st.fprUsed < 8 then
      ⟨st.placements ++ [⟨.fpr, 10 + st.fprUsed⟩], st.gprUsed, st.fprUsed + 1, st.stkCount⟩
    else if st.gprUsed < 8 then
      ⟨st.placements ++ [⟨.f64InGpr, 10 + st.gprUsed⟩], st.gprUsed + 1, st.fprUsed, st.stkCount⟩
    else
      ⟨st.placements ++ [⟨.stk, st.stkCount⟩], st.gprUsed, st.fprUsed, st.stkCount + 1⟩
  | false =>
    if st.gprUsed < 8 then
      ⟨st.placements ++ [⟨.gpr, 10 + st.gprUsed⟩], st.gprUsed + 1, st.fprUsed, st.stkCount⟩
    else
      ⟨st.placements ++ [⟨.stk, st.stkCount⟩], st.gprUsed, st.fprUsed, st.stkCount + 1⟩

def emptyPlan : Lp64dPlan := ⟨[], 0, 0, 0⟩
def planLp64dFrom (st : Lp64dPlan) (isF64s : List Bool) : Lp64dPlan := isF64s.foldl stepLp64d st
def planLp64dArgs (isF64s : List Bool) : Lp64dPlan := planLp64dFrom emptyPlan isF64s
def lp64dTailCallOk (isF64s : List Bool) : Bool := (planLp64dArgs isF64s).stkCount == 0

/-- Core structural invariant preserved across every LP64D placement step. -/
structure PlanInv (st : Lp64dPlan) : Prop where
  gpr_le    : st.gprUsed ≤ 8
  fpr_le    : st.fprUsed ≤ 8
  len_eq    : st.placements.length = st.gprUsed + st.fprUsed + st.stkCount
  slot_bnd  : ∀ p ∈ st.placements,
    match p.loc with
    | .gpr      => 10 ≤ p.slot ∧ p.slot < 10 + st.gprUsed
    | .f64InGpr => 10 ≤ p.slot ∧ p.slot < 10 + st.gprUsed
    | .fpr      => 10 ≤ p.slot ∧ p.slot < 10 + st.fprUsed
    | .stk      => p.slot < st.stkCount
  nodup_key : (st.placements.map ArgPlacement.physKey).Nodup

private theorem nodup_append_singleton {α : Type} {l : List α} {x : α}
    (hnd : l.Nodup) (hx : x ∉ l) : (l ++ [x]).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.cons_append, List.nodup_cons]
    rw [List.nodup_cons] at hnd
    refine ⟨?_, ih hnd.2 (fun h => hx (List.mem_cons_of_mem a h))⟩
    intro hmem
    cases List.mem_append.mp hmem with
    | inl h => exact hnd.1 h
    | inr h =>
      have ha : a = x := List.mem_singleton.mp h
      exact hx (ha ▸ List.mem_cons_self)

private theorem key_not_mem_of_slot_ge {st : Lp64dPlan} (b : PhysBank) (s : Nat)
    (hb : ∀ p ∈ st.placements, p.bank = b → p.slot < s) :
    (b, s) ∉ st.placements.map ArgPlacement.physKey := by
  intro hmem
  rcases List.mem_map.mp hmem with ⟨p, hp, hpeq⟩
  unfold ArgPlacement.physKey at hpeq
  have hbk : p.bank = b := congrArg Prod.fst hpeq
  have hsl : p.slot = s := congrArg Prod.snd hpeq
  have hlt := hb p hp hbk
  omega

private theorem stepLp64d_preserves_inv (st : Lp64dPlan) (isF64 : Bool)
    (hinv : PlanInv st) : PlanInv (stepLp64d st isF64) := by
  cases isF64 with
  | true =>
    unfold stepLp64d
    by_cases hfn : st.fprUsed < 8
    · simp only [hfn, ite_true]
      refine ⟨hinv.gpr_le, by dsimp; omega, by simp [hinv.len_eq]; omega, ?_, ?_⟩
      · intro p hp
        cases List.mem_append.mp hp with
        | inl h =>
          have h0 := hinv.slot_bnd p h
          cases p with | mk loc sl => cases loc <;> simp at h0 ⊢ <;> omega
        | inr h =>
          have h0 := List.mem_singleton.mp h; subst h0; simp
      · dsimp; rw [List.map_append, List.map_singleton]
        refine nodup_append_singleton hinv.nodup_key (key_not_mem_of_slot_ge .fprBank (10 + st.fprUsed) ?_)
        intro p hp hbk
        have h0 := hinv.slot_bnd p hp
        cases p with | mk loc sl => cases loc <;> simp [ArgPlacement.bank] at hbk h0 ⊢ <;> omega
    · simp only [hfn, ite_false]
      by_cases hgn : st.gprUsed < 8
      · simp only [hgn, ite_true]
        refine ⟨by dsimp; omega, hinv.fpr_le, by simp [hinv.len_eq]; omega, ?_, ?_⟩
        · intro p hp
          cases List.mem_append.mp hp with
          | inl h =>
            have h0 := hinv.slot_bnd p h
            cases p with | mk loc sl => cases loc <;> simp at h0 ⊢ <;> omega
          | inr h =>
            have h0 := List.mem_singleton.mp h; subst h0; simp
        · dsimp; rw [List.map_append, List.map_singleton]
          refine nodup_append_singleton hinv.nodup_key (key_not_mem_of_slot_ge .gprBank (10 + st.gprUsed) ?_)
          intro p hp hbk
          have h0 := hinv.slot_bnd p hp
          cases p with | mk loc sl => cases loc <;> simp [ArgPlacement.bank] at hbk h0 ⊢ <;> omega
      · simp only [hgn, ite_false]
        refine ⟨hinv.gpr_le, hinv.fpr_le, by simp [hinv.len_eq]; omega, ?_, ?_⟩
        · intro p hp
          cases List.mem_append.mp hp with
          | inl h =>
            have h0 := hinv.slot_bnd p h
            cases p with | mk loc sl => cases loc <;> simp at h0 ⊢ <;> omega
          | inr h =>
            have h0 := List.mem_singleton.mp h; subst h0; simp
        · dsimp; rw [List.map_append, List.map_singleton]
          refine nodup_append_singleton hinv.nodup_key (key_not_mem_of_slot_ge .stkBank st.stkCount ?_)
          intro p hp hbk
          have h0 := hinv.slot_bnd p hp
          cases p with | mk loc sl => cases loc <;> simp [ArgPlacement.bank] at hbk h0 ⊢ <;> omega
  | false =>
    unfold stepLp64d
    by_cases hgn : st.gprUsed < 8
    · simp only [hgn, ite_true]
      refine ⟨by dsimp; omega, hinv.fpr_le, by simp [hinv.len_eq]; omega, ?_, ?_⟩
      · intro p hp
        cases List.mem_append.mp hp with
        | inl h =>
          have h0 := hinv.slot_bnd p h
          cases p with | mk loc sl => cases loc <;> simp at h0 ⊢ <;> omega
        | inr h =>
          have h0 := List.mem_singleton.mp h; subst h0; simp
      · dsimp; rw [List.map_append, List.map_singleton]
        refine nodup_append_singleton hinv.nodup_key (key_not_mem_of_slot_ge .gprBank (10 + st.gprUsed) ?_)
        intro p hp hbk
        have h0 := hinv.slot_bnd p hp
        cases p with | mk loc sl => cases loc <;> simp [ArgPlacement.bank] at hbk h0 ⊢ <;> omega
    · simp only [hgn, ite_false]
      refine ⟨hinv.gpr_le, hinv.fpr_le, by simp [hinv.len_eq]; omega, ?_, ?_⟩
      · intro p hp
        cases List.mem_append.mp hp with
        | inl h =>
          have h0 := hinv.slot_bnd p h
          cases p with | mk loc sl => cases loc <;> simp at h0 ⊢ <;> omega
        | inr h =>
          have h0 := List.mem_singleton.mp h; subst h0; simp
      · dsimp; rw [List.map_append, List.map_singleton]
        refine nodup_append_singleton hinv.nodup_key (key_not_mem_of_slot_ge .stkBank st.stkCount ?_)
        intro p hp hbk
        have h0 := hinv.slot_bnd p hp
        cases p with | mk loc sl => cases loc <;> simp [ArgPlacement.bank] at hbk h0 ⊢ <;> omega

private theorem planLp64dFrom_preserves_inv (isF64s : List Bool) (st : Lp64dPlan)
    (hinv : PlanInv st) : PlanInv (planLp64dFrom st isF64s) := by
  induction isF64s generalizing st with
  | nil => exact hinv
  | cons b bs ih => exact ih (stepLp64d st b) (stepLp64d_preserves_inv st b hinv)

private theorem planLp64dFrom_len (isF64s : List Bool) (st : Lp64dPlan) :
    (planLp64dFrom st isF64s).placements.length = st.placements.length + isF64s.length := by
  induction isF64s generalizing st with
  | nil => simp [planLp64dFrom]
  | cons b bs ih =>
    have hstep : (stepLp64d st b).placements.length = st.placements.length + 1 := by
      cases b <;> dsimp [stepLp64d] <;> split <;> first | simp | (split <;> simp)
    simpa [planLp64dFrom, hstep, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      ih (stepLp64d st b)

/-- Theorem 1 (R1): `planLp64dArgs` establishes the full LP64D structural invariant for any signature. -/
theorem planLp64dArgs_inv (isF64s : List Bool) : PlanInv (planLp64dArgs isF64s) :=
  planLp64dFrom_preserves_inv isF64s emptyPlan ⟨by decide, by decide, rfl, by simp [emptyPlan], by simp [emptyPlan]⟩

/-- Theorem 2 (R1): Placement count matches argument count, and `gprUsed + fprUsed + stkCount = len`. -/
theorem planLp64dArgs_conservation (isF64s : List Bool) :
    (planLp64dArgs isF64s).placements.length = isF64s.length ∧
    (planLp64dArgs isF64s).gprUsed + (planLp64dArgs isF64s).fprUsed + (planLp64dArgs isF64s).stkCount =
      isF64s.length := by
  have hlen : (planLp64dArgs isF64s).placements.length = isF64s.length := by
    simpa [planLp64dArgs, emptyPlan] using planLp64dFrom_len isF64s emptyPlan
  have hinv := (planLp64dArgs_inv isF64s).len_eq
  exact ⟨hlen, by omega⟩

/-- Theorem 3 (R1): Every register placement lands in hardware `a0..a7` or `fa0..fa7` (`10..17`),
    and no two arguments ever alias the same physical `(bank, slot)` (even across `gpr` and `f64InGpr`). -/
theorem planLp64dArgs_reg_bounds_and_disjoint (isF64s : List Bool) :
    ((planLp64dArgs isF64s).placements.map ArgPlacement.physKey).Nodup ∧
    (∀ p ∈ (planLp64dArgs isF64s).placements, p.loc ≠ .stk → 10 ≤ p.slot ∧ p.slot ≤ 17) := by
  have hinv := planLp64dArgs_inv isF64s
  refine ⟨hinv.nodup_key, fun p hp hns => ?_⟩
  have hb := hinv.slot_bnd p hp
  cases p with
  | mk loc sl =>
    cases loc <;> simp at hb hns ⊢
    · exact ⟨hb.1, by have := hinv.gpr_le; omega⟩
    · exact ⟨hb.1, by have := hinv.fpr_le; omega⟩
    · exact ⟨hb.1, by have := hinv.gpr_le; omega⟩

/-- Theorem 4 (R1): Register usage never exceeds 8 GPRs and 8 FPRs, and any call with `> 16` args
    spills at least `isF64s.length - 16` arguments to the stack. -/
theorem planLp64dArgs_stack_lower_bound (isF64s : List Bool) :
    (planLp64dArgs isF64s).gprUsed ≤ 8 ∧
    (planLp64dArgs isF64s).fprUsed ≤ 8 ∧
    isF64s.length - 16 ≤ (planLp64dArgs isF64s).stkCount := by
  have hinv := planLp64dArgs_inv isF64s
  have hgl := hinv.gpr_le
  have hfl := hinv.fpr_le
  have hcons := (planLp64dArgs_conservation isF64s).2
  exact ⟨hgl, hfl, by omega⟩

/-- Theorem 5 (R1): All-`f64` calls with `9` arguments spill the 9th `f64` into `a0` (`f64InGpr`, slot 10)
    with zero stack slots, satisfying LP64D's GPR-spill rule before stack. -/
theorem planLp64dArgs_nine_f64_uses_a0_no_stack :
    let p := planLp64dArgs (List.replicate 9 true)
    p.fprUsed = 8 ∧ p.gprUsed = 1 ∧ p.stkCount = 0 ∧
    p.placements[8]? = some ⟨.f64InGpr, 10⟩ ∧ lp64dTailCallOk (List.replicate 9 true) = true := by
  decide

/-- Theorem 6 (R1): All-`f64` calls with `16` arguments fill `fa0..fa7` and `a0..a7` (`f64InGpr`),
    with zero stack slots and `lp64dTailCallOk = true`. -/
theorem planLp64dArgs_sixteen_f64_fits_all_regs :
    let p := planLp64dArgs (List.replicate 16 true)
    p.fprUsed = 8 ∧ p.gprUsed = 8 ∧ p.stkCount = 0 ∧
    p.placements[15]? = some ⟨.f64InGpr, 17⟩ ∧ lp64dTailCallOk (List.replicate 16 true) = true := by
  decide

/-- Theorem 7 (R1 Negative): A `17`-`f64` call exhausts `fa0..fa7` and `a0..a7`, spills the 17th arg
    to stack slot `0`, and is rejected by `lp64dTailCallOk`. -/
theorem planLp64dArgs_seventeen_f64_spills_rejects_tailcall :
    let p := planLp64dArgs (List.replicate 17 true)
    p.fprUsed = 8 ∧ p.gprUsed = 8 ∧ p.stkCount = 1 ∧
    p.placements[16]? = some ⟨.stk, 0⟩ ∧ lp64dTailCallOk (List.replicate 17 true) = false := by
  decide

/-- Theorem 8 (R1 Negative): When `8` integer args already consume `a0..a7`, the 9th `f64` arg
    cannot use `f64InGpr` and must spill directly to stack slot `0` (rejecting sibling tail call). -/
theorem planLp64dArgs_eight_int_nine_f64_spills_direct :
    let sig := List.replicate 8 false ++ List.replicate 9 true
    let p := planLp64dArgs sig
    p.gprUsed = 8 ∧ p.fprUsed = 8 ∧ p.stkCount = 1 ∧
    p.placements[16]? = some ⟨.stk, 0⟩ ∧ lp64dTailCallOk sig = false := by
  decide

/-- Naive buggy planner that skips `f64InGpr` and spills the 9th `f64` straight to stack. -/
def stepNaiveNoF64InGpr (st : Lp64dPlan) (isF64 : Bool) : Lp64dPlan :=
  match isF64 with
  | true =>
    if st.fprUsed < 8 then
      ⟨st.placements ++ [⟨.fpr, 10 + st.fprUsed⟩], st.gprUsed, st.fprUsed + 1, st.stkCount⟩
    else
      ⟨st.placements ++ [⟨.stk, st.stkCount⟩], st.gprUsed, st.fprUsed, st.stkCount + 1⟩
  | false =>
    if st.gprUsed < 8 then
      ⟨st.placements ++ [⟨.gpr, 10 + st.gprUsed⟩], st.gprUsed + 1, st.fprUsed, st.stkCount⟩
    else
      ⟨st.placements ++ [⟨.stk, st.stkCount⟩], st.gprUsed, st.fprUsed, st.stkCount + 1⟩

/-- Theorem 9 (R1 Negative Counterexample): A naive planner without `f64InGpr` disagrees with LP64D
    on 9 `f64` arguments (`stkCount = 1 ≠ 0`). -/
theorem naive_planner_disagrees_with_lp64d_on_9_f64 :
    ((List.replicate 9 true).foldl stepNaiveNoF64InGpr emptyPlan).stkCount ≠
    (planLp64dArgs (List.replicate 9 true)).stkCount := by
  decide

/-- Theorem 10 (R1): No call with `> 16` arguments can ever satisfy `lp64dTailCallOk`. -/
theorem lp64dTailCallOk_false_of_gt_16 (isF64s : List Bool) (h : isF64s.length > 16) :
    lp64dTailCallOk isF64s = false := by
  have hstk := (planLp64dArgs_stack_lower_bound isF64s).2.2
  have hpos : (planLp64dArgs isF64s).stkCount ≠ 0 := by omega
  unfold lp64dTailCallOk
  exact beq_false_of_ne hpos

/-! ## 2. R2: Fail-Closed Opcode & Condition-Code Lowering -/

abbrev ccE  : Nat := 0
abbrev ccNE : Nat := 1
abbrev ccL  : Nat := 2
abbrev ccGE : Nat := 3
abbrev ccLE : Nat := 4
abbrev ccG  : Nat := 5
abbrev ccB  : Nat := 6
abbrev ccAE : Nat := 7
abbrev ccBE : Nat := 8
abbrev ccA  : Nat := 9
abbrev ccP  : Nat := 10
abbrev ccNP : Nat := 11

inductive RvBrF3 where
  | eq | ne | lt | ge | ltu | geu
  deriving DecidableEq, Repr

def RvBrF3.bits : RvBrF3 → Nat
  | .eq => 0 | .ne => 1 | .lt => 4 | .ge => 5 | .ltu => 6 | .geu => 7

def RvBrF3.invert : RvBrF3 → RvBrF3
  | .eq => .ne | .ne => .eq | .lt => .ge | .ge => .lt | .ltu => .geu | .geu => .ltu

/-- Fail-closed `rv_cmp_br_f3` matching `riscv64_ops_lower.zed` lines 48–55. -/
def rvCmpBrF3 : Nat → Option (RvBrF3 × Bool)
  | 0 => some (.eq, false)
  | 1 => some (.ne, false)
  | 2 => some (.lt, false)
  | 3 => some (.ge, false)
  | 4 => some (.ge, true)
  | 5 => some (.lt, true)
  | 6 => some (.ltu, false)
  | 7 => some (.geu, false)
  | 8 => some (.geu, true)
  | 9 => some (.ltu, true)
  | _ => none

def evalZirSignedCC (c : Nat) (a b : Int) : Option Bool :=
  match c with
  | 0 => some (decide (a = b))
  | 1 => some (decide (a ≠ b))
  | 2 => some (decide (a < b))
  | 3 => some (decide (a ≥ b))
  | 4 => some (decide (a ≤ b))
  | 5 => some (decide (a > b))
  | _ => none

def evalZirUnsignedCC (c : Nat) (a b : Nat) : Option Bool :=
  match c with
  | 6 => some (decide (a < b))
  | 7 => some (decide (a ≥ b))
  | 8 => some (decide (a ≤ b))
  | 9 => some (decide (a > b))
  | _ => none

def evalRvBrSigned (f3 : RvBrF3) (sw : Bool) (a b : Int) : Bool :=
  let lhs := if sw then b else a
  let rhs := if sw then a else b
  match f3 with
  | .eq  => decide (lhs = rhs)
  | .ne  => decide (lhs ≠ rhs)
  | .lt  => decide (lhs < rhs)
  | .ge  => decide (lhs ≥ rhs)
  | .ltu => decide (lhs < rhs)
  | .geu => decide (lhs ≥ rhs)

def evalRvBrUnsigned (f3 : RvBrF3) (sw : Bool) (a b : Nat) : Bool :=
  let lhs := if sw then b else a
  let rhs := if sw then a else b
  match f3 with
  | .eq  => decide (lhs = rhs)
  | .ne  => decide (lhs ≠ rhs)
  | .lt  => decide (lhs < rhs)
  | .ge  => decide (lhs ≥ rhs)
  | .ltu => decide (lhs < rhs)
  | .geu => decide (lhs ≥ rhs)

/-- Theorem 11 (R2): `RvBrF3.invert` is an involution matching hardware `bitXor(f3, 1)` semantics. -/
theorem rvBrF3_invert_involution_and_bits (f3 : RvBrF3) :
    f3.invert.invert = f3 ∧ (f3.bits ^^^ 1) = f3.invert.bits := by
  cases f3 <;> decide

private theorem bool_not_decide_lt_int (x y : Int) : (!decide (x < y)) = decide (y ≤ x) := by
  by_cases h : x < y
  · have h2 : ¬(y ≤ x) := by omega
    simp [h, h2]
  · have h2 : y ≤ x := by omega
    simp [h, h2]

private theorem bool_not_decide_le_int (x y : Int) : (!decide (y ≤ x)) = decide (x < y) := by
  by_cases h : y ≤ x
  · have h2 : ¬(x < y) := by omega
    simp [h, h2]
  · have h2 : x < y := by omega
    simp [h, h2]

private theorem bool_not_decide_lt_nat (x y : Nat) : (!decide (x < y)) = decide (y ≤ x) := by
  by_cases h : x < y
  · have h2 : ¬(y ≤ x) := by omega
    simp [h, h2]
  · have h2 : y ≤ x := by omega
    simp [h, h2]

private theorem bool_not_decide_le_nat (x y : Nat) : (!decide (y ≤ x)) = decide (x < y) := by
  by_cases h : y ≤ x
  · have h2 : ¬(x < y) := by omega
    simp [h, h2]
  · have h2 : x < y := by omega
    simp [h, h2]

/-- Theorem 12 (R2): Inverting a branch `funct3` exactly negates its signed and unsigned branch condition. -/
theorem rvBrF3_invert_negates_semantics (f3 : RvBrF3) (sw : Bool) (ai bi : Int) (au bu : Nat) :
    evalRvBrSigned f3.invert sw ai bi = !(evalRvBrSigned f3 sw ai bi) ∧
    evalRvBrUnsigned f3.invert sw au bu = !(evalRvBrUnsigned f3 sw au bu) := by
  constructor
  · cases f3 <;> cases sw <;>
      simp [RvBrF3.invert, evalRvBrSigned, bool_not_decide_lt_int, bool_not_decide_le_int]
  · cases f3 <;> cases sw <;>
      simp [RvBrF3.invert, evalRvBrUnsigned, bool_not_decide_lt_nat, bool_not_decide_le_nat]

/-- Theorem 13 (R2): Exact semantic soundness of `rvCmpBrF3` for all signed integer condition codes. -/
theorem rvCmpBrF3_signed_sound (c : Nat) (a b : Int) (res : Bool)
    (heval : evalZirSignedCC c a b = some res) :
    ∃ f3 sw, rvCmpBrF3 c = some (f3, sw) ∧ evalRvBrSigned f3 sw a b = res := by
  match c with
  | 0 => simp [evalZirSignedCC] at heval; exact ⟨.eq, false, rfl, by simp [evalRvBrSigned, ← heval]⟩
  | 1 => simp [evalZirSignedCC] at heval; exact ⟨.ne, false, rfl, by simp [evalRvBrSigned]; exact heval⟩
  | 2 => simp [evalZirSignedCC] at heval; exact ⟨.lt, false, rfl, by simp [evalRvBrSigned, ← heval]⟩
  | 3 => simp [evalZirSignedCC] at heval; exact ⟨.ge, false, rfl, by simp [evalRvBrSigned, ← heval]⟩
  | 4 => simp [evalZirSignedCC] at heval; exact ⟨.ge, true, rfl, by simp [evalRvBrSigned, ← heval]⟩
  | 5 => simp [evalZirSignedCC] at heval; exact ⟨.lt, true, rfl, by simp [evalRvBrSigned, ← heval]⟩
  | n + 6 => simp [evalZirSignedCC] at heval

/-- Theorem 14 (R2): Exact semantic soundness of `rvCmpBrF3` for all unsigned integer condition codes. -/
theorem rvCmpBrF3_unsigned_sound (c : Nat) (a b : Nat) (res : Bool)
    (heval : evalZirUnsignedCC c a b = some res) :
    ∃ f3 sw, rvCmpBrF3 c = some (f3, sw) ∧ evalRvBrUnsigned f3 sw a b = res := by
  match c with
  | 6 => simp [evalZirUnsignedCC] at heval; exact ⟨.ltu, false, rfl, by simp [evalRvBrUnsigned, ← heval]⟩
  | 7 => simp [evalZirUnsignedCC] at heval; exact ⟨.geu, false, rfl, by simp [evalRvBrUnsigned, ← heval]⟩
  | 8 => simp [evalZirUnsignedCC] at heval; exact ⟨.geu, true, rfl, by simp [evalRvBrUnsigned, ← heval]⟩
  | 9 => simp [evalZirUnsignedCC] at heval; exact ⟨.ltu, true, rfl, by simp [evalRvBrUnsigned, ← heval]⟩
  | 0 | 1 | 2 | 3 | 4 | 5 | _ + 10 => simp [evalZirUnsignedCC] at heval

/-- Theorem 15 (R2 Negative): `rvCmpBrF3` is fail-closed — it rejects parity codes `ccP`/`ccNP`
    and every out-of-range tag `c ≥ 10`. -/
theorem rvCmpBrF3_fail_closed (c : Nat) (hc : c ≥ 10) : rvCmpBrF3 c = none := by
  match c, hc with
  | n + 10, _ => rfl

/-- Theorem 16 (R2 Negative Counterexample): Omitting operand swap on `ccLE` (`bge` instead of swapped
    `bge`) produces the wrong branch decision on `(1, 2)`. -/
theorem missing_swap_on_le_counterexample :
    evalRvBrSigned .ge false (1 : Int) (2 : Int) ≠ evalRvBrSigned .ge true (1 : Int) (2 : Int) := by
  decide

/-- Fail-closed FP condition-code lowering (`emit_rv_fcmp` in `riscv64_ops_lower.zed` lines 201–225). -/
inductive RvFpCmpKind where
  | feq (invert : Bool) | flt (swap : Bool) | fle (swap : Bool) | unordered (invert : Bool)
  deriving DecidableEq, Repr

def lowerRvFcmpCC : Nat → Option RvFpCmpKind
  | 0  => some (.feq false)
  | 1  => some (.feq true)
  | 2  => some (.flt false)
  | 3  => some (.fle true)
  | 4  => some (.fle false)
  | 5  => some (.flt true)
  | 6  => some (.flt false)
  | 7  => some (.fle true)
  | 8  => some (.fle false)
  | 9  => some (.flt true)
  | 10 => some (.unordered true)
  | 11 => some (.unordered false)
  | _  => none

/-- Theorem 17 (R2): `lowerRvFcmpCC` succeeds iff `c < 12`, and fails closed for all `c ≥ 12`. -/
theorem lowerRvFcmpCC_iff_valid (c : Nat) :
    (lowerRvFcmpCC c).isSome = true ↔ c < 12 := by
  match c with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => decide
  | n + 12 => simp [lowerRvFcmpCC]

inductive IntLowerResult where
  | alu | bitcount | select | cmp (f3 : RvBrF3) (sw : Bool) | divMod
  deriving DecidableEq, Repr

inductive F64LowerResult where
  | falu | fconv | fmem | fma | fcmp (k : RvFpCmpKind)
  deriving DecidableEq, Repr

def lowerRvIntOp (op cc : Nat) : Option IntLowerResult :=
  if op ≤ 2 || (6 ≤ op && op ≤ 11) || op == 5 then some .alu
  else if op == 3 || op == 4 then some .divMod
  else if 12 ≤ op && op ≤ 14 then some .bitcount
  else if op == 15 then some .select
  else if op == 16 then
    match rvCmpBrF3 cc with
    | some (f3, sw) => some (.cmp f3 sw)
    | none          => none
  else none

def lowerRvF64Op (op cc : Nat) : Option F64LowerResult :=
  if 20 ≤ op && op ≤ 23 then some .falu
  else if 24 ≤ op && op ≤ 28 then some .fconv
  else if op == 29 then some .fma
  else if op == 30 || op == 31 then some .fmem
  else if op == 32 then
    match lowerRvFcmpCC cc with
    | some k => some (.fcmp k)
    | none   => none
  else none

/-- Theorem 18 (R2): Integer and FP lowering domains are strictly disjoint — no opcode lowers in both banks. -/
theorem lowerRv_int_f64_disjoint (op cc : Nat) :
    ¬((lowerRvIntOp op cc).isSome = true ∧ (lowerRvF64Op op cc).isSome = true) := by
  intro ⟨hi, hf⟩
  unfold lowerRvIntOp at hi; unfold lowerRvF64Op at hf
  by_cases h16 : op ≤ 16
  · have h20 : ¬(20 ≤ op) := by omega
    have h24 : ¬(24 ≤ op) := by omega
    have h29 : (op == 29) = false := beq_false_of_ne (by omega)
    have h30 : (op == 30) = false := beq_false_of_ne (by omega)
    have h31 : (op == 31) = false := beq_false_of_ne (by omega)
    have h32 : (op == 32) = false := beq_false_of_ne (by omega)
    simp [h20, h24, h29, h30, h31, h32] at hf
  · have h2  : ¬(op ≤ 2) := by omega
    have h6  : ¬(6 ≤ op ∧ op ≤ 11) := by omega
    have h5  : (op == 5) = false := beq_false_of_ne (by omega)
    have h3  : (op == 3) = false := beq_false_of_ne (by omega)
    have h4  : (op == 4) = false := beq_false_of_ne (by omega)
    have h12 : ¬(12 ≤ op ∧ op ≤ 14) := by omega
    have h15 : (op == 15) = false := beq_false_of_ne (by omega)
    have h16e : (op == 16) = false := beq_false_of_ne (by omega)
    simp [h2, h6, h5, h3, h4, h12, h15, h16e] at hi

/-- Theorem 19 (R2 Negative): Unknown opcodes (`op ≥ 33`) fail closed in both lowerers,
    and invalid CC codes fail closed on `cmp` (`op = 16`) and `fcmp` (`op = 32`). -/
theorem lowerRv_fail_closed_unknown_and_bad_cc (op cc : Nat) :
    (op ≥ 33 → lowerRvIntOp op cc = none ∧ lowerRvF64Op op cc = none) ∧
    (cc ≥ 10 → lowerRvIntOp 16 cc = none) ∧
    (cc ≥ 12 → lowerRvF64Op 32 cc = none) := by
  refine ⟨fun hop => ⟨?_, ?_⟩, fun hcc => ?_, fun hcc => ?_⟩
  · unfold lowerRvIntOp
    have h2  : ¬(op ≤ 2) := by omega
    have h6  : ¬(6 ≤ op ∧ op ≤ 11) := by omega
    have h5  : (op == 5) = false := beq_false_of_ne (by omega)
    have h3  : (op == 3) = false := beq_false_of_ne (by omega)
    have h4  : (op == 4) = false := beq_false_of_ne (by omega)
    have h12 : ¬(12 ≤ op ∧ op ≤ 14) := by omega
    have h15 : (op == 15) = false := beq_false_of_ne (by omega)
    have h16 : (op == 16) = false := beq_false_of_ne (by omega)
    simp [h2, h6, h5, h3, h4, h12, h15, h16]
  · unfold lowerRvF64Op
    have h20 : ¬(20 ≤ op ∧ op ≤ 23) := by omega
    have h24 : ¬(24 ≤ op ∧ op ≤ 28) := by omega
    have h29 : (op == 29) = false := beq_false_of_ne (by omega)
    have h30 : (op == 30) = false := beq_false_of_ne (by omega)
    have h31 : (op == 31) = false := beq_false_of_ne (by omega)
    have h32 : (op == 32) = false := beq_false_of_ne (by omega)
    simp [h20, h24, h29, h30, h31, h32]
  · simp [lowerRvIntOp, rvCmpBrF3_fail_closed cc hcc]
  · have hnone : lowerRvFcmpCC cc = none := by
      match cc, hcc with | _ + 12, _ => rfl
    simp [lowerRvF64Op, hnone]

/-! ## 3. R4: `@cryptosafe` Epilogue Zeroization & Scratch-Slot Hygiene -/

structure Rv64State where
  gpr   : Nat → Nat
  fpr   : Nat → Nat
  stack : Nat → Nat

/-- Epilogue configuration mirroring `emit_rv_epilogue` in `riscv64_bridge_helpers.zed` lines 214–242. -/
structure EpilogueCfg where
  cryptosafe  : Bool
  ka1         : Bool
  kargs       : Bool
  kt5         : Bool
  retIsF64    : Bool
  maxOutStack : Nat
  spillSlots  : Nat
  deriving DecidableEq, Repr

def isCallerSavedGpr (r : Nat) : Bool := (5 ≤ r && r ≤ 7) || (10 ≤ r && r ≤ 17) || (28 ≤ r && r ≤ 31)
def isCalleeSavedGpr (r : Nat) : Bool := r == 8 || r == 9 || (18 ≤ r && r ≤ 27)
def isCallerSavedFpr (r : Nat) : Bool := r ≤ 7 || (10 ≤ r && r ≤ 17) || (28 ≤ r && r ≤ 31)
def isCalleeSavedFpr (r : Nat) : Bool := r == 8 || r == 9 || (18 ≤ r && r ≤ 27)

def isKeptGpr (cfg : EpilogueCfg) (r : Nat) : Bool :=
  (!cfg.kargs && !cfg.retIsF64 && r == 10) || (cfg.ka1 && r == 11) ||
  (cfg.kargs && 10 ≤ r && r ≤ 17) || (cfg.kt5 && r == 30)

def isKeptFpr (cfg : EpilogueCfg) (r : Nat) : Bool :=
  (!cfg.kargs && cfg.retIsF64 && r == 10) || (cfg.kargs && 10 ≤ r && r ≤ 17)

def execEpilogueScrub (cfg : EpilogueCfg) (st : Rv64State) : Rv64State :=
  if !cfg.cryptosafe then st
  else
    { gpr   := fun r => if r < 32 && isCallerSavedGpr r && !isKeptGpr cfg r then 0 else st.gpr r
      fpr   := fun r => if r < 32 && isCallerSavedFpr r && !isKeptFpr cfg r then 0 else st.fpr r
      stack := fun s => if s < cfg.maxOutStack + cfg.spillSlots then 0 else st.stack s }

def framelessAllowed (hasCall cryptosafe : Bool) (cgLen cfLen spLen mo : Nat) : Bool :=
  !hasCall && !cryptosafe && cgLen == 0 && cfLen == 0 && spLen == 0 && mo == 0

/-- Theorem 20 (R4): Caller-saved and callee-saved register sets are strictly disjoint in both banks. -/
theorem caller_callee_saved_disjoint (r : Nat) :
    (isCallerSavedGpr r = true → isCalleeSavedGpr r = false) ∧
    (isCallerSavedFpr r = true → isCalleeSavedFpr r = false) := by
  constructor
  · intro h; simp [isCallerSavedGpr] at h; simp [isCalleeSavedGpr]; omega
  · intro h; simp [isCallerSavedFpr] at h; simp [isCalleeSavedFpr]; omega

/-- Theorem 21 (R4): In `@cryptosafe` mode, every non-kept caller-saved GPR (`r < 32`) is zeroized. -/
theorem cryptosafe_zeroes_nonkept_caller_gprs (cfg : EpilogueCfg) (st : Rv64State) (r : Nat)
    (hcs : cfg.cryptosafe = true) (hr : r < 32)
    (hcg : isCallerSavedGpr r = true) (hnsg : isKeptGpr cfg r = false) :
    (execEpilogueScrub cfg st).gpr r = 0 := by
  simp [execEpilogueScrub, hcs, hr, hcg, hnsg]

/-- Theorem 22 (R4): In `@cryptosafe` mode, every non-kept caller-saved FPR (`r < 32`) is zeroized. -/
theorem cryptosafe_zeroes_nonkept_caller_fprs (cfg : EpilogueCfg) (st : Rv64State) (r : Nat)
    (hcs : cfg.cryptosafe = true) (hr : r < 32)
    (hcf : isCallerSavedFpr r = true) (hnsf : isKeptFpr cfg r = false) :
    (execEpilogueScrub cfg st).fpr r = 0 := by
  simp [execEpilogueScrub, hcs, hr, hcf, hnsf]

/-- Theorem 23 (R4): In `@cryptosafe` mode, every outgoing-arg slot (`0 .. maxOutStack - 1`) and
    every spill slot (`maxOutStack .. maxOutStack + spillSlots - 1`) is zeroized. -/
theorem cryptosafe_zeroes_out_and_spill_slots (cfg : EpilogueCfg) (st : Rv64State) (s : Nat)
    (hcs : cfg.cryptosafe = true) (hs : s < cfg.maxOutStack + cfg.spillSlots) :
    (execEpilogueScrub cfg st).stack s = 0 := by
  simp [execEpilogueScrub, hcs, hs]

/-- Theorem 24 (R4): Callee-saved GPRs (`s0..s11`), ABI fixed GPRs (`x0..x4`), and callee-saved
    FPRs (`fs0..fs11`) are never clobbered by `execEpilogueScrub`. -/
theorem cryptosafe_preserves_callee_saved_and_abi_regs (cfg : EpilogueCfg) (st : Rv64State) (r : Nat) :
    (isCalleeSavedGpr r = true → (execEpilogueScrub cfg st).gpr r = st.gpr r) ∧
    (r ≤ 4 → (execEpilogueScrub cfg st).gpr r = st.gpr r) ∧
    (isCalleeSavedFpr r = true → (execEpilogueScrub cfg st).fpr r = st.fpr r) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · cases hcs : cfg.cryptosafe with
    | false => simp [execEpilogueScrub, hcs]
    | true =>
      have hnc : isCallerSavedGpr r = false := by
        cases hc : isCallerSavedGpr r with
        | false => rfl
        | true => exact absurd h (by rw [(caller_callee_saved_disjoint r).1 hc]; decide)
      simp [execEpilogueScrub, hcs, hnc]
  · cases hcs : cfg.cryptosafe with
    | false => simp [execEpilogueScrub, hcs]
    | true =>
      have hnc : isCallerSavedGpr r = false := by simp [isCallerSavedGpr]; omega
      simp [execEpilogueScrub, hcs, hnc]
  · cases hcs : cfg.cryptosafe with
    | false => simp [execEpilogueScrub, hcs]
    | true =>
      have hnc : isCallerSavedFpr r = false := by
        cases hc : isCallerSavedFpr r with
        | false => rfl
        | true => exact absurd h (by rw [(caller_callee_saved_disjoint r).2 hc]; decide)
      simp [execEpilogueScrub, hcs, hnc]

/-- Theorem 25 (R4): Saved-register and return-address stack slots (`s ≥ maxOutStack + spillSlots`)
    are strictly untouched by the `@cryptosafe` scrub so callee-save restores stay intact. -/
theorem cryptosafe_preserves_saved_frame_slots (cfg : EpilogueCfg) (st : Rv64State) (s : Nat)
    (hs : cfg.maxOutStack + cfg.spillSlots ≤ s) :
    (execEpilogueScrub cfg st).stack s = st.stack s := by
  cases hcs : cfg.cryptosafe with
  | false => simp [execEpilogueScrub, hcs]
  | true =>
    have hnot : ¬(s < cfg.maxOutStack + cfg.spillSlots) := by omega
    simp [execEpilogueScrub, hcs, hnot]

/-- Theorem 26 (R4): Standard int-returning `@cryptosafe` epilogue preserves `a0` (`x10`) while
    zeroizing `fa0` (`f10`). -/
theorem cryptosafe_int_return_preserves_a0_zeroes_fa0 (cfg : EpilogueCfg) (st : Rv64State)
    (hcs : cfg.cryptosafe = true) (hka : cfg.kargs = false) (hrf : cfg.retIsF64 = false) :
    (execEpilogueScrub cfg st).gpr 10 = st.gpr 10 ∧ (execEpilogueScrub cfg st).fpr 10 = 0 := by
  simp [execEpilogueScrub, hcs, hka, hrf, isCallerSavedFpr, isKeptGpr, isKeptFpr]

/-- Theorem 27 (R4): 2-tuple int-returning `@cryptosafe` epilogue (`ka1 = true`) preserves `a0` and `a1`,
    while zeroizing `a2..a7` and `fa0..fa7`. -/
theorem cryptosafe_tuple_return_preserves_a0_a1_zeroes_rest (cfg : EpilogueCfg) (st : Rv64State)
    (hcs : cfg.cryptosafe = true) (hka1 : cfg.ka1 = true)
    (hka : cfg.kargs = false) (hrf : cfg.retIsF64 = false) :
    (execEpilogueScrub cfg st).gpr 10 = st.gpr 10 ∧
    (execEpilogueScrub cfg st).gpr 11 = st.gpr 11 ∧
    (∀ r, 12 ≤ r → r ≤ 17 → (execEpilogueScrub cfg st).gpr r = 0) ∧
    (∀ r, 10 ≤ r → r ≤ 17 → (execEpilogueScrub cfg st).fpr r = 0) := by
  refine ⟨?_, ?_, fun r hlo hhi => ?_, fun r hlo hhi => ?_⟩
  · simp [execEpilogueScrub, hcs, hka, hrf, isKeptGpr]
  · simp [execEpilogueScrub, hcs, hka1, isKeptGpr]
  · exact cryptosafe_zeroes_nonkept_caller_gprs cfg st r hcs (by omega)
      (by simp [isCallerSavedGpr]; omega) (by simp [isKeptGpr, hka]; omega)
  · exact cryptosafe_zeroes_nonkept_caller_fprs cfg st r hcs (by omega)
      (by simp [isCallerSavedFpr]; omega) (by simp [isKeptFpr, hka, hrf])

/-- Theorem 28 (R4): `f64`-returning `@cryptosafe` epilogue (`retIsF64 = true, ka1 = false`)
    preserves `fa0` (`f10`) while zeroizing `a0..a7` and `fa1..fa7`. -/
theorem cryptosafe_f64_return_preserves_fa0_zeroes_a0 (cfg : EpilogueCfg) (st : Rv64State)
    (hcs : cfg.cryptosafe = true) (hka : cfg.kargs = false)
    (hka1 : cfg.ka1 = false) (hrf : cfg.retIsF64 = true) :
    (execEpilogueScrub cfg st).fpr 10 = st.fpr 10 ∧
    (∀ r, 10 ≤ r → r ≤ 17 → (execEpilogueScrub cfg st).gpr r = 0) ∧
    (∀ r, 11 ≤ r → r ≤ 17 → (execEpilogueScrub cfg st).fpr r = 0) := by
  refine ⟨?_, fun r hlo hhi => ?_, fun r hlo hhi => ?_⟩
  · simp [execEpilogueScrub, hcs, hka, hrf, isKeptFpr]
  · exact cryptosafe_zeroes_nonkept_caller_gprs cfg st r hcs (by omega)
      (by simp [isCallerSavedGpr]; omega) (by simp [isKeptGpr, hka, hka1, hrf]; omega)
  · exact cryptosafe_zeroes_nonkept_caller_fprs cfg st r hcs (by omega)
      (by simp [isCallerSavedFpr]; omega) (by simp [isKeptFpr, hka, hrf]; omega)

/-- Theorem 29 (R4): Indirect tail-call `@cryptosafe` epilogue (`kargs = true, kt5 = true`) preserves
    `a0..a7`, `fa0..fa7`, and `t5` (`x30`), while zeroizing non-arg temporaries (`t0, t3, t6, ft0, ft11`). -/
theorem cryptosafe_tailcall_preserves_args_t5_zeroes_temps (cfg : EpilogueCfg) (st : Rv64State)
    (hcs : cfg.cryptosafe = true) (hka : cfg.kargs = true) (hkt5 : cfg.kt5 = true) :
    (∀ r, 10 ≤ r → r ≤ 17 → (execEpilogueScrub cfg st).gpr r = st.gpr r) ∧
    (∀ r, 10 ≤ r → r ≤ 17 → (execEpilogueScrub cfg st).fpr r = st.fpr r) ∧
    (execEpilogueScrub cfg st).gpr 30 = st.gpr 30 ∧
    (execEpilogueScrub cfg st).gpr 5 = 0 ∧ (execEpilogueScrub cfg st).gpr 28 = 0 ∧
    (execEpilogueScrub cfg st).gpr 31 = 0 ∧ (execEpilogueScrub cfg st).fpr 0 = 0 ∧
    (execEpilogueScrub cfg st).fpr 31 = 0 := by
  refine ⟨fun r hlo hhi => ?_, fun r hlo hhi => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hk : isKeptGpr cfg r = true := by simp [isKeptGpr, hka, hlo, hhi]
    simp [execEpilogueScrub, hcs, hk]
  · have hk : isKeptFpr cfg r = true := by simp [isKeptFpr, hka, hlo, hhi]
    simp [execEpilogueScrub, hcs, hk]
  · simp [execEpilogueScrub, hcs, hkt5, isKeptGpr]
  · simp [execEpilogueScrub, hcs, hka, isCallerSavedGpr, isKeptGpr]
  · simp [execEpilogueScrub, hcs, hka, isCallerSavedGpr, isKeptGpr]
  · simp [execEpilogueScrub, hcs, hka, isCallerSavedGpr, isKeptGpr]
  · simp [execEpilogueScrub, hcs, hka, isCallerSavedFpr, isKeptFpr]
  · simp [execEpilogueScrub, hcs, hka, isCallerSavedFpr, isKeptFpr]

/-- Theorem 30 (R4): Epilogue scrubbing is idempotent. -/
theorem execEpilogueScrub_idempotent (cfg : EpilogueCfg) (st : Rv64State) :
    execEpilogueScrub cfg (execEpilogueScrub cfg st) = execEpilogueScrub cfg st := by
  cases hcs : cfg.cryptosafe with
  | false => simp [execEpilogueScrub, hcs]
  | true =>
    unfold execEpilogueScrub
    simp only [hcs, Bool.not_true, Bool.false_eq_true, ite_false]
    congr 1
    · funext r; split <;> rfl
    · funext r; split <;> rfl
    · funext s; split <;> rfl

/-- Theorem 31 (R4): `@cryptosafe` functions can never take the frameless shortcut. -/
theorem cryptosafe_forbids_frameless (hasCall : Bool) (cgLen cfLen spLen mo : Nat) :
    framelessAllowed hasCall true cgLen cfLen spLen mo = false := by
  simp [framelessAllowed]

/-- Spilled-FMA below-SP `f0` scratch-slot wipe (`emit_rv_fma` in `riscv64_ops_lower.zed` lines 251–258). -/
def execFmaScratchSlot (cs : Bool) (savedF0 : Nat) : Nat := if cs then 0 else savedF0

/-- Theorem 32 (R4): Spilled `fma` wipes its below-SP scratch slot under `@cryptosafe`, and leaves
    a nonzero `f0` secret unzeroed when `cs = false`. -/
theorem fma_below_sp_scratch_wipe (secret : Nat) (hsec : secret ≠ 0) :
    execFmaScratchSlot true secret = 0 ∧ execFmaScratchSlot false secret ≠ 0 :=
  ⟨rfl, hsec⟩

/-- Theorem 33 (R4 Negative Counterexample): When `cryptosafe = false`, secret values in caller-saved
    registers (`t0 = x5`, `ft0 = f0`) and spill/outgoing slots survive unzeroed. -/
theorem non_cryptosafe_epilogue_leaks_secrets :
    let cfg : EpilogueCfg := ⟨false, false, false, false, false, 1, 1⟩
    let st : Rv64State := ⟨fun _ => 0xDEAD, fun _ => 0xBEEF, fun _ => 0xCAFE⟩
    let st' := execEpilogueScrub cfg st
    st'.gpr 5 = 0xDEAD ∧ st'.fpr 0 = 0xBEEF ∧ st'.stack 0 = 0xCAFE ∧ st'.stack 1 = 0xCAFE := by
  decide

/-- Broken `@cryptosafe` epilogue that zeroes registers only and omits stack-slot scrubbing. -/
def buggyRegOnlyScrub (cfg : EpilogueCfg) (st : Rv64State) : Rv64State :=
  if !cfg.cryptosafe then st
  else
    { gpr   := fun r => if r < 32 && isCallerSavedGpr r && !isKeptGpr cfg r then 0 else st.gpr r
      fpr   := fun r => if r < 32 && isCallerSavedFpr r && !isKeptFpr cfg r then 0 else st.fpr r
      stack := st.stack }

/-- Theorem 34 (R4 Negative Counterexample): Register-only scrubbing leaks a spilled stack secret,
    whereas `execEpilogueScrub` zeroes it. -/
theorem buggy_reg_only_scrub_leaks_spill_slot :
    let cfg : EpilogueCfg := ⟨true, false, false, false, false, 1, 2⟩
    let st : Rv64State := ⟨fun _ => 42, fun _ => 42, fun _ => 0x5EC7⟩
    (buggyRegOnlyScrub cfg st).stack 1 = 0x5EC7 ∧ (execEpilogueScrub cfg st).stack 1 = 0 := by
  decide

/-- Theorem 35 (R4 End-to-End Composition): Every outgoing stack slot assigned by `planLp64dArgs sig`
    is guaranteed to be zeroized by a `@cryptosafe` epilogue sized with `maxOutStack = stkCount`. -/
theorem lp64d_call_stack_slots_all_zeroed_by_cryptosafe (sig : List Bool) (spillSlots : Nat)
    (ka1 kargs kt5 retIsF64 : Bool) (st : Rv64State) (p : ArgPlacement)
    (hp : p ∈ (planLp64dArgs sig).placements) (hstk : p.loc = .stk) :
    let cfg : EpilogueCfg := ⟨true, ka1, kargs, kt5, retIsF64, (planLp64dArgs sig).stkCount, spillSlots⟩
    (execEpilogueScrub cfg st).stack p.slot = 0 := by
  have hinv := planLp64dArgs_inv sig
  have hb := hinv.slot_bnd p hp
  rw [hstk] at hb
  dsimp at hb
  exact cryptosafe_zeroes_out_and_spill_slots
    ⟨true, ka1, kargs, kt5, retIsF64, (planLp64dArgs sig).stkCount, spillSlots⟩
    st p.slot rfl (by dsimp; omega)

end Riscv64Lp64dCryptosafeZeroizeSound
