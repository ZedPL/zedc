/-
  Wave 5D-36 — Negated-Inequality Guard Extraction (`!(a != b)`) &
  Dead-`ElseArm` `rc_restitute_else` Unique-Owner Reuse Soundness.
  Zero-trust Lean 4 formalization (`lean --trust=0 -DwarningAsError=true`).
-/

namespace ZedVerify.DeadElseCowBounds

/-! ## Part 1: Negated-Inequality Guard Extraction (`zed/selfhost/opt/bounds_elim.zed`) -/
/-- SSA value identifier modeled as `Nat`. -/
abbrev Var := Nat
/-- Concrete runtime valuation mapping SSA values to integers. -/
abbrev Env := Var → Int
/-- Primitive integer comparison operators handled by `extract_guard`. -/
inductive CmpOp where
  | lt | le | gt | ge | eq | ne
  deriving DecidableEq, Repr
/-- Pure boolean guard expression extracted from `Gamma` / `PrimOp` nodes. -/
inductive Pred where
  | cmp       (op : CmpOp) (a b : Var)
  | not       (p : Pred)
  | and       (p q : Pred)
  | or        (p q : Pred)
  | constBool (b : Bool)
  deriving DecidableEq, Repr
/-- Exact runtime evaluation of integer comparisons. -/
def evalCmp (op : CmpOp) (x y : Int) : Bool :=
  match op with
  | .lt => decide (x < y)
  | .le => decide (x ≤ y)
  | .gt => decide (x > y)
  | .ge => decide (x ≥ y)
  | .eq => decide (x = y)
  | .ne => decide (x ≠ y)
/-- Exact runtime evaluation of pure boolean guard predicates. -/
def evalPred (env : Env) : Pred → Bool
  | .cmp op a b  => evalCmp op (env a) (env b)
  | .not p       => !(evalPred env p)
  | .and p q     => evalPred env p && evalPred env q
  | .or p q      => evalPred env p || evalPred env q
  | .constBool b => b

/-- Normalized difference-logic fact emitted by `record_cmp_lt(lhs, rhs, extra)`:
    `lhs + extra < rhs` (`extra = 0` encodes `<`, `extra = -1` encodes `≤`). -/
structure CmpLtFact where
  lhs   : Var
  rhs   : Var
  extra : Int
  deriving DecidableEq, Repr

/-- Semantic meaning of a `CmpLtFact` under valuation `env`. -/
def CmpLtFact.holds (env : Env) (f : CmpLtFact) : Prop :=
  env f.lhs + f.extra < env f.rhs

/-- Models `BoundsCtx::extract_guard` with Wave 5D-36 negated-inequality
    extraction `(PrimOp::Ne, [a, b], true) => { a <= b, b <= a }`. -/
def extractGuard : Pred → Bool → List CmpLtFact
  | .not a, neg => extractGuard a (!neg)
  | .and a b, false => extractGuard a false ++ extractGuard b false
  | .or a b, true => extractGuard a true ++ extractGuard b true
  | .cmp .lt a b, false => [{ lhs := a, rhs := b, extra := 0 }]
  | .cmp .ge a b, true  => [{ lhs := a, rhs := b, extra := 0 }]
  | .cmp .le a b, false => [{ lhs := a, rhs := b, extra := -1 }]
  | .cmp .gt a b, true  => [{ lhs := a, rhs := b, extra := -1 }]
  | .cmp .gt a b, false => [{ lhs := b, rhs := a, extra := 0 }]
  | .cmp .le a b, true  => [{ lhs := b, rhs := a, extra := 0 }]
  | .cmp .ge a b, false => [{ lhs := b, rhs := a, extra := -1 }]
  | .cmp .lt a b, true  => [{ lhs := b, rhs := a, extra := -1 }]
  | .cmp .eq a b, false =>
      [{ lhs := a, rhs := b, extra := -1 }, { lhs := b, rhs := a, extra := -1 }]
  | .cmp .ne a b, true  =>
      [{ lhs := a, rhs := b, extra := -1 }, { lhs := b, rhs := a, extra := -1 }]
  | _, _ => []

/-- Theorem 1: Negated inequality `!(a != b)` is equivalent to `a = b`, and
    precisely equivalent to the two `record_cmp_lt(_, _, -1)` bounds. -/
theorem neg_ne_iff_eq_and_bounds (a b : Int) :
    ((!(decide (a ≠ b))) = true ↔ a = b) ∧
    (a + (-1) < b ∧ b + (-1) < a ↔ a = b) := by
  constructor
  · by_cases h : a = b <;> simp [h]
  · constructor <;> intro h <;> omega

/-- info: 'ZedVerify.DeadElseCowBounds.neg_ne_iff_eq_and_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.DeadElseCowBounds.neg_ne_iff_eq_and_bounds

/-- Theorem 2: Full soundness of `extractGuard` (including `!(a != b)`):
    whenever `evalPred env p = !neg`, every emitted `CmpLtFact` holds in `env`. -/
theorem extractGuard_sound (env : Env) (p : Pred) :
    ∀ (neg : Bool), evalPred env p = !neg →
      ∀ f ∈ extractGuard p neg, f.holds env := by
  induction p with
  | constBool b =>
      intro neg _ f hf
      simp [extractGuard] at hf
  | not a ih =>
      intro neg h f hf
      simp only [extractGuard] at hf
      apply ih (!neg) _ f hf
      cases neg <;> simp_all [evalPred]
  | and a b iha ihb =>
      intro neg h f hf
      cases neg with
      | true => simp [extractGuard] at hf
      | false =>
          simp only [extractGuard, List.mem_append] at hf
          simp only [evalPred, Bool.not_false, Bool.and_eq_true] at h
          rcases hf with hfa | hfb
          · exact iha false (by simp [h.1]) f hfa
          · exact ihb false (by simp [h.2]) f hfb
  | or a b iha ihb =>
      intro neg h f hf
      cases neg with
      | false => simp [extractGuard] at hf
      | true =>
          simp only [extractGuard, List.mem_append] at hf
          simp only [evalPred, Bool.not_true, Bool.or_eq_false_iff] at h
          rcases hf with hfa | hfb
          · exact iha true (by simp [h.1]) f hfa
          · exact ihb true (by simp [h.2]) f hfb
  | cmp op a b =>
      intro neg h f hf
      cases op <;> cases neg <;>
        simp only [extractGuard, List.mem_cons, List.not_mem_nil, or_false] at hf <;>
        simp only [evalPred, evalCmp, Bool.not_false, Bool.not_true,
                   decide_eq_true_eq, decide_eq_false_iff_not] at h
      all_goals
        rcases hf with rfl | rfl
        all_goals
          simp only [CmpLtFact.holds]
          omega

/-- info: 'ZedVerify.DeadElseCowBounds.extractGuard_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.DeadElseCowBounds.extractGuard_sound

/-- Theorem 3: End-to-end bounds-elimination soundness on
    `if n <= 0 || px.len != n { ... } else { ... }`:
    on the `else` branch, `extractGuard` yields `0 < n` and `px.len = n`,
    so any loop index `0 <= i < n` satisfies `0 <= i < px.len`. -/
theorem else_branch_or_ne_proves_bounds
    (env : Env) (vZero vN vLen : Var) (hZero : env vZero = 0)
    (hElse : evalPred env (.or (.cmp .le vN vZero) (.cmp .ne vLen vN)) = false)
    (i : Int) (hLo : 0 ≤ i) (hHi : i < env vN) :
    0 < env vN ∧ env vLen = env vN ∧ (0 ≤ i ∧ i < env vLen) := by
  have hFacts := extractGuard_sound env (.or (.cmp .le vN vZero) (.cmp .ne vLen vN)) true hElse
  have h1 : CmpLtFact.holds env { lhs := vZero, rhs := vN, extra := 0 } :=
    hFacts _ (by simp [extractGuard])
  have h2 : CmpLtFact.holds env { lhs := vLen, rhs := vN, extra := -1 } :=
    hFacts _ (by simp [extractGuard])
  have h3 : CmpLtFact.holds env { lhs := vN, rhs := vLen, extra := -1 } :=
    hFacts _ (by simp [extractGuard])
  simp only [CmpLtFact.holds, hZero] at h1 h2 h3
  omega

/-- info: 'ZedVerify.DeadElseCowBounds.else_branch_or_ne_proves_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.DeadElseCowBounds.else_branch_or_ne_proves_bounds

/-- Theorem 4 (Negative Control — Dropped Negation on `!=`):
    Without negation (`neg = false`), `px.len != n` does NOT imply `i < px.len`. -/
theorem neg_ctrl_unnegated_ne_unsound :
    ∃ (env : Env) (i : Int),
      evalPred env (.cmp .ne 1 2) = true ∧
      0 ≤ i ∧ i < env 2 ∧ ¬ (i < env 1) := by
  refine ⟨fun v => if v = 1 then 1 else 2, 1, by decide, by decide, by decide, by decide⟩

/-- info: 'ZedVerify.DeadElseCowBounds.neg_ctrl_unnegated_ne_unsound' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.DeadElseCowBounds.neg_ctrl_unnegated_ne_unsound

/-- Theorem 5 (Negative Control — Negated `==` Must Not Emit Bounds):
    `!(a == b)` (`neg = true` on `Eq`) does NOT imply `a <= b`. -/
theorem neg_ctrl_negated_eq_unsound :
    ∃ (env : Env),
      evalPred env (.cmp .eq 0 1) = false ∧
      ¬ (CmpLtFact.holds env { lhs := 0, rhs := 1, extra := -1 }) := by
  refine ⟨fun v => if v = 0 then 2 else 1, by decide, by simp [CmpLtFact.holds]⟩

/-- info: 'ZedVerify.DeadElseCowBounds.neg_ctrl_negated_eq_unsound' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.DeadElseCowBounds.neg_ctrl_negated_eq_unsound

/-- Theorem 6 (Negative Control — `&&` Instead of `||` on `else` Branch):
    Taking the `else` branch of `n <= 0 && px.len != n` does NOT imply `px.len = n`. -/
theorem neg_ctrl_and_else_unsound :
    ∃ (env : Env) (i : Int),
      env 0 = 0 ∧
      evalPred env (.and (.cmp .le 1 0) (.cmp .ne 2 1)) = false ∧
      0 ≤ i ∧ i < env 1 ∧ ¬ (i < env 2) := by
  refine ⟨fun v => if v = 0 then 0 else if v = 1 then 2 else 1, 1,
          rfl, by decide, by decide, by decide, by decide⟩

/-- info: 'ZedVerify.DeadElseCowBounds.neg_ctrl_and_else_unsound' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.DeadElseCowBounds.neg_ctrl_and_else_unsound
/-! ## Part 2: Dead-`ElseArm` `rc_restitute_else` Unique-Owner Reuse Soundness -/

abbrev Atom := Nat
abbrev Val := Int

/-- Heap-allocated array cell with reference count and payload. -/
structure ArrayCell where
  rc    : Nat
  elems : List Val
  deriving DecidableEq, Repr

/-- Result of `ModuleOutcomes::node_possible_atoms(module, call_nid)`. -/
structure OutcomeSummary where
  allAtoms : List Atom
  unknown  : Bool
  deriving DecidableEq, Repr

/-- Soundness contract of `node_possible_atoms`: every dynamically raised atom
    is either covered by `unknown = true` or present in `allAtoms`. -/
def OutcomeSummary.soundFor (os : OutcomeSummary) (raised : Option Atom) : Prop :=
  ∀ a, raised = some a → os.unknown = true ∨ a ∈ os.allAtoms

/-- Explicit `ElseArm` handler specification `(atom, handler_uses(h_rid))`. -/
structure ElseArmSpec where
  atom   : Atom
  usesPx : Bool
  deriving DecidableEq, Repr

/-- Wave 5D-36 dead-`ElseArm` predicate:
    statically unreachable when `!unknown && !all_atoms.contains(atom)`. -/
def isDeadElseArm (os : OutcomeSummary) (atom : Atom) : Bool :=
  (!os.unknown) && !(os.allAtoms.contains atom)

/-- Wave 5D-36 per-arm soundness check in `check_else_handlers_sound`. -/
def armSound (os : OutcomeSummary) (untouchedTags : List Atom) (arm : ElseArmSpec) : Bool :=
  (!arm.usesPx) || untouchedTags.contains arm.atom || isDeadElseArm os arm.atom

/-- Whole-node `rc_restitute_else` check permitting `Dup(px)` omission before `ArraySet`. -/
def canOmitDup (os : OutcomeSummary) (untouchedTags : List Atom)
    (arms : List ElseArmSpec) (liveAfter : Bool) : Bool :=
  (!liveAfter) && arms.all (armSound os untouchedTags)

/-- Look up the first matching explicit `ElseArm` for raised atom `a`. -/
def findArm (arms : List ElseArmSpec) (a : Atom) : Option ElseArmSpec :=
  arms.find? (fun arm => arm.atom == a)

/-- Observable outcome of `ElseHandle { ArraySet(px, idx, v); raise? } else { arms }`. -/
inductive ObsOutcome where
  | ok       (elems : List Val)
  | handled  (observed : Option (List Val))
  | uncaught (a : Atom)
  deriving DecidableEq, Repr

/-- Execution trace tracking observable outcome, final `rc`, fresh COW
    allocations, and memory-safety fault flags (UAF, double-free, alias corruption). -/
structure ExecTrace where
  obs          : ObsOutcome
  finalRc      : Nat
  freshAllocs  : Nat
  uaf          : Bool
  doubleFree   : Bool
  aliasCorrupt : Bool
  deriving DecidableEq, Repr

/-- Reference COW execution with `Dup(px)` before `ArraySet` (`freshAllocs = 1`). -/
def execWithDup (px : ArrayCell) (idx : Nat) (v : Val)
    (arms : List ElseArmSpec) (raised : Option Atom) : ExecTrace :=
  let mutated := px.elems.set idx v
  match raised with
  | none =>
      { obs := .ok mutated, finalRc := 1, freshAllocs := 1,
        uaf := false, doubleFree := false, aliasCorrupt := false }
  | some a =>
      match findArm arms a with
      | some arm =>
          { obs := .handled (if arm.usesPx then some px.elems else none),
            finalRc := 0, freshAllocs := 1,
            uaf := false, doubleFree := false, aliasCorrupt := false }
      | none =>
          { obs := .uncaught a, finalRc := 0, freshAllocs := 1,
            uaf := false, doubleFree := false, aliasCorrupt := false }

/-- Optimized execution omitting `Dup(px)` before `ArraySet`:
    when `px.rc = 1`, `ArraySet` mutates in place (`freshAllocs = 0`).
    If a live `ElseArm` uses `px` on an atom NOT in `untouchedTags`, it reads
    the mutated buffer (`aliasCorrupt := mutated != px.elems`). -/
def execOmitDup (px : ArrayCell) (idx : Nat) (v : Val)
    (untouchedTags : List Atom) (arms : List ElseArmSpec)
    (raised : Option Atom) : ExecTrace :=
  let mutated := px.elems.set idx v
  if px.rc = 0 then
    { obs := .ok mutated, finalRc := 0, freshAllocs := 0,
      uaf := true, doubleFree := false, aliasCorrupt := false }
  else if px.rc > 1 then
    { obs := .ok mutated, finalRc := px.rc, freshAllocs := 0,
      uaf := false, doubleFree := false, aliasCorrupt := decide (mutated ≠ px.elems) }
  else
    match raised with
    | none =>
        { obs := .ok mutated, finalRc := 1, freshAllocs := 0,
          uaf := false, doubleFree := false, aliasCorrupt := false }
    | some a =>
        match findArm arms a with
        | some arm =>
            if !arm.usesPx then
              { obs := .handled none, finalRc := 0, freshAllocs := 0,
                uaf := false, doubleFree := false, aliasCorrupt := false }
            else if untouchedTags.contains a then
              { obs := .handled (some px.elems), finalRc := 0, freshAllocs := 0,
                uaf := false, doubleFree := false, aliasCorrupt := false }
            else
              { obs := .handled (some mutated), finalRc := 0, freshAllocs := 0,
                uaf := false, doubleFree := false, aliasCorrupt := decide (mutated ≠ px.elems) }
        | none =>
            { obs := .uncaught a, finalRc := 0, freshAllocs := 0,
              uaf := false, doubleFree := false, aliasCorrupt := false }

/-- Theorem 7: Static unreachability of a dead `ElseArm`:
    if `os.soundFor (some a)` and `isDeadElseArm os a = true`, then `False`. -/
theorem dead_else_arm_unreachable (os : OutcomeSummary) (a : Atom)
    (hSound : os.soundFor (some a)) (hDead : isDeadElseArm os a = true) : False := by
  have hPoss := hSound a rfl
  simp only [isDeadElseArm, Bool.and_eq_true, Bool.not_eq_true'] at hDead
  rcases hPoss with hUnk | hMem
  · rw [hUnk] at hDead
    exact Bool.false_ne_true hDead.1.symm
  · have hCont : os.allAtoms.contains a = true := List.contains_iff_mem.mpr hMem
    rw [hCont] at hDead
    exact Bool.false_ne_true hDead.2.symm

/-- info: 'ZedVerify.DeadElseCowBounds.dead_else_arm_unreachable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.DeadElseCowBounds.dead_else_arm_unreachable

/-- Helper: if `findArm arms a = some arm`, then `arm ∈ arms` and `arm.atom = a`. -/
theorem findArm_spec (arms : List ElseArmSpec) (a : Atom) (arm : ElseArmSpec)
    (h : findArm arms a = some arm) : arm ∈ arms ∧ arm.atom = a := by
  unfold findArm at h
  have hEq := List.find?_some h
  exact ⟨List.mem_of_find?_eq_some h, beq_iff_eq.mp hEq⟩

/-- info: 'ZedVerify.DeadElseCowBounds.findArm_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.DeadElseCowBounds.findArm_spec

/-- Theorem 8: Observational equivalence & zero-allocation in-place reuse:
    when `px.rc = 1`, `os.soundFor raised`, and `canOmitDup os untouchedTags arms false = true`,
    omitting `Dup(px)` before `ArraySet` yields the exact same `ObsOutcome` as
    reference COW `execWithDup` while performing strictly `0` fresh allocations. -/
theorem dead_else_arm_restitute_obs_equiv
    (px : ArrayCell) (hUnique : px.rc = 1) (idx : Nat) (v : Val)
    (os : OutcomeSummary) (untouchedTags : List Atom) (arms : List ElseArmSpec)
    (raised : Option Atom)
    (hSound : os.soundFor raised)
    (hPlan : canOmitDup os untouchedTags arms false = true) :
    (execOmitDup px idx v untouchedTags arms raised).obs =
      (execWithDup px idx v arms raised).obs ∧
    (execOmitDup px idx v untouchedTags arms raised).freshAllocs = 0 := by
  simp only [canOmitDup, Bool.not_false, Bool.true_and, List.all_eq_true] at hPlan
  unfold execOmitDup execWithDup
  have hNe0 : ¬ (px.rc = 0) := by omega
  have hNotGt1 : ¬ (px.rc > 1) := by omega
  simp only [hNe0, hNotGt1, ↓reduceIte]
  cases raised with
  | none => exact ⟨rfl, rfl⟩
  | some a =>
      cases hFind : findArm arms a with
      | none => simp [hFind]
      | some arm =>
          have ⟨hMem, hAtom⟩ := findArm_spec arms a arm hFind
          have hArm := hPlan arm hMem
          simp only [armSound, Bool.or_eq_true, Bool.not_eq_true'] at hArm
          cases hUse : arm.usesPx with
          | false => simp [hFind, hUse]
          | true =>
              rcases hArm with (hNotUse | hUntouched) | hDead
              · rw [hUse] at hNotUse; cases hNotUse
              · rw [hAtom] at hUntouched
                have hIn : a ∈ untouchedTags := List.contains_iff_mem.mp hUntouched
                simp [hFind, hUse, hIn]
              · rw [hAtom] at hDead
                exact False.elim (dead_else_arm_unreachable os a hSound hDead)

/--
info: 'ZedVerify.DeadElseCowBounds.dead_else_arm_restitute_obs_equiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DeadElseCowBounds.dead_else_arm_restitute_obs_equiv

/-- Theorem 9: Exact memory safety & `rc == 1` preservation:
    under the same preconditions, `execOmitDup` has zero UAF, zero double-free,
    zero alias corruption, and preserves `finalRc = 1` on normal return. -/
theorem dead_else_arm_restitute_mem_safe
    (px : ArrayCell) (hUnique : px.rc = 1) (idx : Nat) (v : Val)
    (os : OutcomeSummary) (untouchedTags : List Atom) (arms : List ElseArmSpec)
    (raised : Option Atom)
    (hSound : os.soundFor raised)
    (hPlan : canOmitDup os untouchedTags arms false = true) :
    let tr := execOmitDup px idx v untouchedTags arms raised
    tr.uaf = false ∧ tr.doubleFree = false ∧ tr.aliasCorrupt = false ∧
    (raised = none → tr.finalRc = 1) := by
  simp only [canOmitDup, Bool.not_false, Bool.true_and, List.all_eq_true] at hPlan
  dsimp only
  unfold execOmitDup
  have hNe0 : ¬ (px.rc = 0) := by omega
  have hNotGt1 : ¬ (px.rc > 1) := by omega
  simp only [hNe0, hNotGt1, ↓reduceIte]
  cases raised with
  | none => exact ⟨rfl, rfl, rfl, fun _ => rfl⟩
  | some a =>
      cases hFind : findArm arms a with
      | none => simp [hFind]
      | some arm =>
          have ⟨hMem, hAtom⟩ := findArm_spec arms a arm hFind
          have hArm := hPlan arm hMem
          simp only [armSound, Bool.or_eq_true, Bool.not_eq_true'] at hArm
          cases hUse : arm.usesPx with
          | false => simp [hFind, hUse]
          | true =>
              rcases hArm with (hNotUse | hUntouched) | hDead
              · rw [hUse] at hNotUse; cases hNotUse
              · rw [hAtom] at hUntouched
                have hIn : a ∈ untouchedTags := List.contains_iff_mem.mp hUntouched
                simp [hFind, hUse, hIn]
              · rw [hAtom] at hDead
                exact False.elim (dead_else_arm_unreachable os a hSound hDead)

/--
info: 'ZedVerify.DeadElseCowBounds.dead_else_arm_restitute_mem_safe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DeadElseCowBounds.dead_else_arm_restitute_mem_safe

/-- Theorem 10 (Negative Control — `unknown == true`):
    When `unknown == true`, an `ElseArm` for `atom ∉ all_atoms` is still reachable;
    omitting `Dup` causes use-after-mutate alias corruption (`[99] ≠ [10]`). -/
theorem neg_ctrl_unknown_true_causes_use_after_mutate :
    let os : OutcomeSummary := { allAtoms := [], unknown := true }
    let px : ArrayCell := { rc := 1, elems := [10] }
    let arms : List ElseArmSpec := [{ atom := 7, usesPx := true }]
    os.soundFor (some 7) ∧
    isDeadElseArm os 7 = false ∧
    canOmitDup os [] arms false = false ∧
    (execOmitDup px 0 99 [] arms (some 7)).obs ≠
      (execWithDup px 0 99 arms (some 7)).obs ∧
    (execOmitDup px 0 99 [] arms (some 7)).aliasCorrupt = true := by
  refine ⟨fun _ _ => Or.inl rfl, by decide, by decide, by decide, by decide⟩

/-- info: 'ZedVerify.DeadElseCowBounds.neg_ctrl_unknown_true_causes_use_after_mutate' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.DeadElseCowBounds.neg_ctrl_unknown_true_causes_use_after_mutate

/-- Theorem 11 (Negative Control — `atom ∈ all_atoms`):
    When `atom ∈ all_atoms` and `atom ∉ untouchedTags`, the `ElseArm` is live;
    omitting `Dup` causes use-after-mutate alias corruption (`[99] ≠ [10]`). -/
theorem neg_ctrl_atom_in_all_atoms_causes_use_after_mutate :
    let os : OutcomeSummary := { allAtoms := [7], unknown := false }
    let px : ArrayCell := { rc := 1, elems := [10] }
    let arms : List ElseArmSpec := [{ atom := 7, usesPx := true }]
    os.soundFor (some 7) ∧
    isDeadElseArm os 7 = false ∧
    canOmitDup os [] arms false = false ∧
    (execOmitDup px 0 99 [] arms (some 7)).obs ≠
      (execWithDup px 0 99 arms (some 7)).obs ∧
    (execOmitDup px 0 99 [] arms (some 7)).aliasCorrupt = true := by
  refine ⟨?_, by decide, by decide, by decide, by decide⟩
  intro a ha; cases ha; exact Or.inr List.mem_cons_self

/-- info: 'ZedVerify.DeadElseCowBounds.neg_ctrl_atom_in_all_atoms_causes_use_after_mutate' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.DeadElseCowBounds.neg_ctrl_atom_in_all_atoms_causes_use_after_mutate

/-- Theorem 12 (Negative Control — Dropped Uniqueness `rc == 1`):
    Mutating a shared buffer (`rc = 2`) in place without COW causes alias corruption. -/
theorem neg_ctrl_shared_rc_corrupts_alias :
    let px : ArrayCell := { rc := 2, elems := [10] }
    (execOmitDup px 0 99 [] [] none).aliasCorrupt = true := by
  decide

/-- info: 'ZedVerify.DeadElseCowBounds.neg_ctrl_shared_rc_corrupts_alias' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.DeadElseCowBounds.neg_ctrl_shared_rc_corrupts_alias

/-- Theorem 13 (Negative Control — Dropped `!liveAfter` Last-Use Guard):
    If `px` is still live after the `ElseHandle`, `canOmitDup` rejects omitting `Dup`. -/
theorem neg_ctrl_live_after_rejects_omit_dup :
    let os : OutcomeSummary := { allAtoms := [], unknown := false }
    let arms : List ElseArmSpec := [{ atom := 7, usesPx := true }]
    canOmitDup os [] arms true = false := by
  decide

/-- info: 'ZedVerify.DeadElseCowBounds.neg_ctrl_live_after_rejects_omit_dup' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.DeadElseCowBounds.neg_ctrl_live_after_rejects_omit_dup

end ZedVerify.DeadElseCowBounds
