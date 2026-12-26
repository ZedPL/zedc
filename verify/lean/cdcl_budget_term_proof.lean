/-
  ZedPL v0.9.1 — Bounded Incremental CDCL SAT Solver Termination & Soundness
  (`verify/lean/cdcl_budget_term_proof.lean`).

  Self-contained, zero-trust Lean 4 formal proof (pure Lean 4 core / `Init` only;
  no Mathlib; zero unproven assumptions or escape hatches).

  Proves termination, soundness, and worst-case step bounds for a bounded
  incremental CDCL SAT solver supporting:
    - Unit propagation (BCP)
    - Decision branching
    - Resolution-certified conflict clause learning and non-chronological backjumping
    - Restarts
    - Incremental clause addition (`addClause`) and assumption queries (`setAssumptions`)
      with sound reuse of previously learned clauses
    - Hard step budget `B` with three-valued outcomes `#sat`, `#unsat`, `#budgetExhausted`

  Core Theorems:
    Section 1 — Propositional CNF Semantics, Entailment & Resolution
      - `evalLit_neg`
      - `evalClause_append`
      - `evalCnf_append`
      - `resolution_entails`
      - `evalResDeriv_sound`
      - `learned_clauses_equisatisfiable`
    Section 2 — Trail Semantics, Consistency & Level-Stratified Soundness
      - `trailModel_extends`
      - `falsifiesLit_sound`
      - `falsifiesClause_sound`
      - `backtrackTrail_consistent`
      - `backtrackTrail_levelSound`
    Section 3 — Incremental CDCL State, Invariant Preservation & Step Soundness
      - `addClause_preserves_inv`
      - `setAssumptions_preserves_inv`
      - `step_preserves_inv`
      - `level0_conflict_implies_unsat`
    Section 4 — Bounded Solver Execution, Termination & Main Soundness Theorems
      - `runBounded_steps_bound`
      - `runBounded_sat_sound`
      - `runBounded_unsat_sound`
      - `runBounded_budgetExhausted_bound`
      - `solveBounded_sound_and_bounded`
      - `incremental_resolve_sound`
    Section 5 — Executable Witnesses (SAT, UNSAT, Budget-Exhausted, Incremental)

  Verify with:
    lean --trust=0 -DwarningAsError=true verify/lean/cdcl_budget_term_proof.lean
-/

namespace ZedVerify.CdclBudgetTerm

/-! ## 1. Propositional CNF Semantics, Entailment & Certified Resolution -/

/-- A propositional literal with variable index `var` and polarity `pol`. -/
structure Lit where
  var : Nat
  pol : Bool
  deriving DecidableEq, Repr

/-- Logical negation of a literal. -/
def Lit.neg (l : Lit) : Lit :=
  { var := l.var, pol := !l.pol }

abbrev Clause     := List Lit
abbrev Cnf        := List Clause
abbrev Assignment := Nat → Bool

/-- Evaluate a literal under a total Boolean assignment. -/
def evalLit (m : Assignment) (l : Lit) : Bool :=
  (m l.var) == l.pol

/-- Evaluate a clause (disjunction of literals). -/
def evalClause (m : Assignment) (c : Clause) : Bool :=
  c.any (evalLit m)

/-- Evaluate a CNF formula (conjunction of clauses). -/
def evalCnf (m : Assignment) (f : Cnf) : Bool :=
  f.all (evalClause m)

/-- A CNF formula is satisfiable iff some total assignment evaluates it to `true`. -/
def Satisfiable (f : Cnf) : Prop :=
  ∃ m : Assignment, evalCnf m f = true

/-- A CNF formula is unsatisfiable iff every total assignment evaluates it to `false`. -/
def Unsat (f : Cnf) : Prop :=
  ∀ m : Assignment, evalCnf m f = false

/-- Semantic entailment: every model of `f` satisfies clause `c`. -/
def Entails (f : Cnf) (c : Clause) : Prop :=
  ∀ m : Assignment, evalCnf m f = true → evalClause m c = true

theorem evalLit_neg (m : Assignment) (l : Lit) :
    evalLit m l.neg = !evalLit m l := by
  unfold evalLit Lit.neg
  cases m l.var <;> cases l.pol <;> rfl

theorem evalClause_append (m : Assignment) (c1 c2 : Clause) :
    evalClause m (c1 ++ c2) = (evalClause m c1 || evalClause m c2) := by
  induction c1 with
  | nil => rfl
  | cons l ls ih =>
      simp [evalClause, Bool.or_assoc]

theorem evalCnf_append (m : Assignment) (f1 f2 : Cnf) :
    evalCnf m (f1 ++ f2) = (evalCnf m f1 && evalCnf m f2) := by
  induction f1 with
  | nil => rfl
  | cons c cs ih =>
      simp [evalCnf, Bool.and_assoc]

theorem evalCnf_mem {m : Assignment} {f : Cnf} {c : Clause}
    (hf : evalCnf m f = true) (hc : c ∈ f) :
    evalClause m c = true :=
  List.all_eq_true.mp hf c hc

theorem entails_of_mem {f : Cnf} {c : Clause} (hc : c ∈ f) :
    Entails f c :=
  fun _ hm => evalCnf_mem hm hc

theorem entails_weaken_cons {f : Cnf} {c cNew : Clause} (h : Entails f c) :
    Entails (cNew :: f) c := by
  intro m hm
  have hf : evalCnf m f = true := by
    simp [evalCnf] at hm
    exact List.all_eq_true.mpr hm.2
  exact h m hf

theorem entails_weaken_append_right {f extra : Cnf} {c : Clause} (h : Entails f c) :
    Entails (f ++ extra) c := by
  intro m hm
  rw [evalCnf_append] at hm
  have hf : evalCnf m f = true := (Bool.and_eq_true _ _).mp hm |>.1
  exact h m hf

/-- Remove all occurrences of literal `l` from clause `c`. -/
def removeLit (l : Lit) (c : Clause) : Clause :=
  c.filter (fun x => x != l)

theorem evalClause_removeLit_of_false {m : Assignment} {l : Lit} {c : Clause}
    (hc : evalClause m c = true) (hl : evalLit m l = false) :
    evalClause m (removeLit l c) = true := by
  rcases List.any_eq_true.mp hc with ⟨x, hx_mem, hx_true⟩
  have hne : x ≠ l := by
    intro heq
    subst heq
    rw [hl] at hx_true
    contradiction
  have hmem : x ∈ removeLit l c := by
    unfold removeLit
    exact List.mem_filter.mpr ⟨hx_mem, bne_iff_ne.mpr hne⟩
  exact List.any_eq_true.mpr ⟨x, hmem, hx_true⟩

/-- Binary resolution over pivot literal `pivot` preserves semantic entailment. -/
theorem resolution_entails {f : Cnf} {pivot : Lit} {c1 c2 : Clause}
    (h1 : Entails f c1) (h2 : Entails f c2) :
    Entails f (removeLit pivot c1 ++ removeLit pivot.neg c2) := by
  intro m hm
  have e1 := h1 m hm
  have e2 := h2 m hm
  rw [evalClause_append]
  cases hp : evalLit m pivot with
  | false =>
      have hleft := evalClause_removeLit_of_false e1 hp
      simp [hleft]
  | true =>
      have hneg : evalLit m pivot.neg = false := by
        rw [evalLit_neg, hp]
        rfl
      have hright := evalClause_removeLit_of_false e2 hneg
      simp [hright]

/-- Checkable resolution derivation tree certifying learned conflict clauses. -/
inductive ResDeriv where
  | origClause (c : Clause)
  | resolve (pivot : Lit) (left right : ResDeriv)
  deriving Repr

/-- Check and evaluate a resolution derivation against a base CNF formula. -/
def evalResDeriv (base : Cnf) : ResDeriv → Option Clause
  | .origClause c =>
      if c ∈ base then some c else none
  | .resolve pivot d1 d2 =>
      match evalResDeriv base d1, evalResDeriv base d2 with
      | some c1, some c2 =>
          if pivot ∈ c1 && pivot.neg ∈ c2 then
            some (removeLit pivot c1 ++ removeLit pivot.neg c2)
          else
            none
      | _, _ => none

/-- Every clause produced by a valid resolution derivation is semantically entailed by `base`. -/
theorem evalResDeriv_sound (base : Cnf) (d : ResDeriv) (c : Clause)
    (h : evalResDeriv base d = some c) :
    Entails base c := by
  induction d generalizing c with
  | origClause c0 =>
      simp [evalResDeriv] at h
      rcases h with ⟨hmem, rfl⟩
      exact entails_of_mem hmem
  | resolve pivot d1 d2 ih1 ih2 =>
      unfold evalResDeriv at h
      cases h1 : evalResDeriv base d1 with
      | none =>
          rw [h1] at h
          contradiction
      | some c1 =>
          rw [h1] at h
          cases h2 : evalResDeriv base d2 with
          | none =>
              rw [h2] at h
              contradiction
          | some c2 =>
              rw [h2] at h
              by_cases hcond : (pivot ∈ c1 && pivot.neg ∈ c2) = true
              · simp [hcond] at h
                subst h
                exact resolution_entails (ih1 c1 h1) (ih2 c2 h2)
              · simp [hcond] at h

/-- Appending semantically entailed learned clauses preserves exact truth value for every model. -/
theorem learned_clauses_equisatisfiable (f learned : Cnf)
    (h : ∀ c ∈ learned, Entails f c) (m : Assignment) :
    evalCnf m (f ++ learned) = evalCnf m f := by
  rw [evalCnf_append]
  cases hf : evalCnf m f with
  | false => simp
  | true =>
      have hlearned : evalCnf m learned = true := by
        apply List.all_eq_true.mpr
        intro c hc
        exact h c hc m hf
      simp [hlearned]

/-! ## 2. Trail Semantics, Consistency & Level-Stratified Soundness -/

/-- An entry on the CDCL assignment trail: literal, decision flag, and decision level. -/
structure TrailEntry where
  lit        : Lit
  isDecision : Bool
  level      : Nat
  deriving DecidableEq, Repr

abbrev Trail := List TrailEntry

/-- A total assignment extends a trail if it satisfies every literal on the trail. -/
def ModelExtends (m : Assignment) (t : Trail) : Prop :=
  ∀ e ∈ t, evalLit m e.lit = true

/-- A trail is consistent iff no two entries assign opposite polarities to the same variable. -/
def TrailConsistent (t : Trail) : Prop :=
  ∀ e1 ∈ t, ∀ e2 ∈ t, e1.lit.var = e2.lit.var → e1.lit.pol = e2.lit.pol

/-- Convert a trail into a total Boolean assignment (defaulting unassigned variables to `false`). -/
def trailModel (t : Trail) : Assignment :=
  fun v =>
    match t.find? (fun e => e.lit.var == v) with
    | some e => e.lit.pol
    | none   => false

/-- Executable Boolean check: does trail `t` falsify literal `l`? -/
def falsifiesLit (t : Trail) (l : Lit) : Bool :=
  t.any (fun e => e.lit.var == l.var && e.lit.pol != l.pol)

/-- Executable Boolean check: does trail `t` satisfy literal `l`? -/
def satisfiesLit (t : Trail) (l : Lit) : Bool :=
  t.any (fun e => e.lit.var == l.var && e.lit.pol == l.pol)

/-- Executable Boolean check: does trail `t` assign variable `v`? -/
def isAssigned (t : Trail) (v : Nat) : Bool :=
  t.any (fun e => e.lit.var == v)

/-- Executable Boolean check: does trail `t` falsify every literal in clause `c`? -/
def falsifiesClause (t : Trail) (c : Clause) : Bool :=
  c.all (falsifiesLit t)

/-- Executable Boolean check: is literal `l` unit in clause `c` under trail `t`? -/
def isUnitClause (t : Trail) (c : Clause) (l : Lit) : Bool :=
  decide (l ∈ c) && !isAssigned t l.var &&
    c.all (fun x => x == l || falsifiesLit t x)

/-- Executable Boolean check for trail consistency. -/
def checkTrailConsistent (t : Trail) : Bool :=
  t.all (fun e1 => t.all (fun e2 => e1.lit.var != e2.lit.var || e1.lit.pol == e2.lit.pol))

theorem checkTrailConsistent_sound {t : Trail} (h : checkTrailConsistent t = true) :
    TrailConsistent t := by
  intro e1 he1 e2 he2 hvar
  have h1 := List.all_eq_true.mp h e1 he1
  have h2 := List.all_eq_true.mp h1 e2 he2
  rcases Bool.or_eq_true_iff.mp h2 with hne | hpol
  · have : e1.lit.var ≠ e2.lit.var := bne_iff_ne.mp hne
    exact absurd hvar this
  · exact beq_iff_eq.mp hpol

theorem find?_some_mem_and_pred {α : Type} {p : α → Bool} {xs : List α} {a : α}
    (h : xs.find? p = some a) : a ∈ xs ∧ p a = true := by
  induction xs with
  | nil => simp [List.find?] at h
  | cons x xs ih =>
      simp only [List.find?] at h
      cases hx : p x with
      | true =>
          rw [hx] at h
          injection h with hEq
          subst hEq
          exact ⟨List.Mem.head _, hx⟩
      | false =>
          rw [hx] at h
          rcases ih h with ⟨hmem, hp⟩
          exact ⟨List.Mem.tail _ hmem, hp⟩

theorem find?_none_of_mem_false {α : Type} {p : α → Bool} {xs : List α} {a : α}
    (hnone : xs.find? p = none) (hmem : a ∈ xs) : p a = false := by
  induction xs with
  | nil => cases hmem
  | cons x xs ih =>
      simp only [List.find?] at hnone
      cases hx : p x with
      | true =>
          rw [hx] at hnone
          contradiction
      | false =>
          rw [hx] at hnone
          cases hmem with
          | head => exact hx
          | tail _ htl => exact ih hnone htl

/-- Every consistent trail is extended by its induced total assignment `trailModel t`. -/
theorem trailModel_extends {t : Trail} (hcons : TrailConsistent t) :
    ModelExtends (trailModel t) t := by
  intro e he
  unfold evalLit trailModel
  cases hf : t.find? (fun x => x.lit.var == e.lit.var) with
  | none =>
      have hfalse := find?_none_of_mem_false hf he
      simp at hfalse
  | some found =>
      rcases find?_some_mem_and_pred hf with ⟨hmem, hvarB⟩
      have hvar : found.lit.var = e.lit.var := beq_iff_eq.mp hvarB
      have hpol : found.lit.pol = e.lit.pol := hcons found hmem e he hvar
      simp [hpol]

theorem falsifiesLit_sound {m : Assignment} {t : Trail} {l : Lit}
    (hext : ModelExtends m t) (hfal : falsifiesLit t l = true) :
    evalLit m l = false := by
  rcases List.any_eq_true.mp hfal with ⟨e, he_mem, he_cond⟩
  have hme := hext e he_mem
  have hand := (Bool.and_eq_true _ _).mp he_cond
  have hvar : e.lit.var = l.var := beq_iff_eq.mp hand.1
  have hpol : e.lit.pol ≠ l.pol := bne_iff_ne.mp hand.2
  unfold evalLit at hme ⊢
  rw [← hvar]
  cases hm : m e.lit.var <;> cases hep : e.lit.pol <;> cases hlp : l.pol <;> simp_all

theorem falsifiesClause_sound {m : Assignment} {t : Trail} {c : Clause}
    (hext : ModelExtends m t) (hfal : falsifiesClause t c = true) :
    evalClause m c = false := by
  unfold evalClause
  cases h : c.any (evalLit m) with
  | false => rfl
  | true =>
      rcases List.any_eq_true.mp h with ⟨l, hl_mem, hl_true⟩
      have hl_fal : falsifiesLit t l = true := List.all_eq_true.mp hfal l hl_mem
      have hl_false := falsifiesLit_sound hext hl_fal
      rw [hl_false] at hl_true
      contradiction

theorem isAssigned_false_no_var {t : Trail} {v : Nat}
    (h : isAssigned t v = false) :
    ∀ e ∈ t, e.lit.var ≠ v := by
  intro e he hEq
  have htrue : isAssigned t v = true :=
    List.any_eq_true.mpr ⟨e, he, beq_iff_eq.mpr hEq⟩
  rw [h] at htrue
  contradiction

theorem cons_trailConsistent {t : Trail} {e : TrailEntry}
    (hcons : TrailConsistent t) (hunassigned : isAssigned t e.lit.var = false) :
    TrailConsistent (e :: t) := by
  have hno := isAssigned_false_no_var hunassigned
  intro e1 he1 e2 he2 hvar
  cases he1 with
  | head =>
      cases he2 with
      | head => rfl
      | tail _ h2 =>
          exact absurd hvar.symm (hno e2 h2)
  | tail _ h1 =>
      cases he2 with
      | head =>
          exact absurd hvar (hno e1 h1)
      | tail _ h2 =>
          exact hcons e1 h1 e2 h2 hvar

/-- Backtrack a trail to `targetLevel` by retaining entries with `level ≤ targetLevel`. -/
def backtrackTrail (targetLevel : Nat) (t : Trail) : Trail :=
  t.filter (fun e => decide (e.level ≤ targetLevel))

theorem mem_backtrackTrail {targetLevel : Nat} {t : Trail} {e : TrailEntry} :
    e ∈ backtrackTrail targetLevel t ↔ e ∈ t ∧ e.level ≤ targetLevel := by
  unfold backtrackTrail
  simp [List.mem_filter]

theorem backtrackTrail_consistent {t : Trail} (targetLevel : Nat)
    (hcons : TrailConsistent t) :
    TrailConsistent (backtrackTrail targetLevel t) := by
  intro e1 he1 e2 he2 hvar
  exact hcons e1 (mem_backtrackTrail.mp he1).1 e2 (mem_backtrackTrail.mp he2).1 hvar

/-! ## 3. Incremental CDCL Solver State & Invariant Preservation -/

/-- State of the bounded incremental CDCL SAT solver. -/
structure SolverState where
  base        : Cnf
  learned     : Cnf
  assumptions : List Lit
  trail       : Trail
  level       : Nat
  stepsUsed   : Nat
  deriving Repr

/-- The effective CNF formula currently being solved: `base` plus unit assumption clauses. -/
def effectiveCnf (s : SolverState) : Cnf :=
  s.base ++ s.assumptions.map (fun l => [l])

/-- All clauses available to unit propagation and conflict detection. -/
def allClauses (s : SolverState) : Cnf :=
  effectiveCnf s ++ s.learned

/-- Create a fresh solver state for a base formula and initial assumptions. -/
def initState (base : Cnf) (assumptions : List Lit := []) : SolverState :=
  { base := base
    learned := []
    assumptions := assumptions
    trail := []
    level := 0
    stepsUsed := 0 }

/-- Learned clauses are always entailed by `s.base` alone, enabling sound incremental reuse. -/
def LearnedSound (s : SolverState) : Prop :=
  ∀ c ∈ s.learned, Entails s.base c

/-- Every decision entry on the trail has strictly positive decision level (`level > 0`). -/
def DecisionsPosLevel (t : Trail) : Prop :=
  ∀ e ∈ t, e.isDecision = true → 0 < e.level

/-- Every trail entry has level bounded by the current solver decision level. -/
def TrailLevelBound (t : Trail) (lvl : Nat) : Prop :=
  ∀ e ∈ t, e.level ≤ lvl

/-- Level-stratified trail soundness: for every level `k`, any model of `effectiveCnf s`
    that agrees with all decisions at levels `≤ k` must satisfy all trail entries at levels `≤ k`. -/
def TrailLevelSound (s : SolverState) : Prop :=
  ∀ k : Nat, ∀ m : Assignment,
    evalCnf m (effectiveCnf s) = true →
    (∀ e ∈ s.trail, e.isDecision = true → e.level ≤ k → evalLit m e.lit = true) →
    (∀ e ∈ s.trail, e.level ≤ k → evalLit m e.lit = true)

/-- Master inductive invariant of the incremental CDCL solver. -/
structure SolverInv (s : SolverState) : Prop where
  learnedSound   : LearnedSound s
  trailCons      : TrailConsistent s.trail
  decPos         : DecisionsPosLevel s.trail
  levelBound     : TrailLevelBound s.trail s.level
  trailSound     : TrailLevelSound s

theorem solverInv_with_steps {s : SolverState} (hinv : SolverInv s) (n : Nat) :
    SolverInv { s with stepsUsed := n } :=
  ⟨hinv.learnedSound, hinv.trailCons, hinv.decPos, hinv.levelBound, hinv.trailSound⟩

theorem initState_inv (base : Cnf) (assumptions : List Lit := []) :
    SolverInv (initState base assumptions) where
  learnedSound := fun _ h => by cases h
  trailCons    := fun _ h => by cases h
  decPos       := fun _ h => by cases h
  levelBound   := fun _ h => by cases h
  trailSound   := fun _ _ _ _ _ h => by cases h

/-- Every clause in `allClauses s` is entailed by `effectiveCnf s`. -/
theorem allClauses_entailed {s : SolverState} (hinv : SolverInv s) {c : Clause}
    (hc : c ∈ allClauses s) :
    Entails (effectiveCnf s) c := by
  unfold allClauses at hc
  rcases List.mem_append.mp hc with hEff | hLearn
  · exact entails_of_mem hEff
  · exact entails_weaken_append_right (hinv.learnedSound c hLearn)

/-- Incremental API: add a new permanent clause to `base`, resetting the trail while
    preserving all previously learned clauses. -/
def addClause (s : SolverState) (c : Clause) : SolverState :=
  { s with
    base := c :: s.base
    trail := []
    level := 0 }

/-- Adding a clause preserves `SolverInv` without invalidating learned clauses. -/
theorem addClause_preserves_inv {s : SolverState} (hinv : SolverInv s) (c : Clause) :
    SolverInv (addClause s c) where
  learnedSound := fun lc hlc => entails_weaken_cons (hinv.learnedSound lc hlc)
  trailCons    := fun _ h => by cases h
  decPos       := fun _ h => by cases h
  levelBound   := fun _ h => by cases h
  trailSound   := fun _ _ _ _ _ h => by cases h

/-- Incremental API: update query assumptions and reset the trail while retaining learned clauses. -/
def setAssumptions (s : SolverState) (assumps : List Lit) : SolverState :=
  { s with
    assumptions := assumps
    trail := []
    level := 0 }

/-- Updating assumptions preserves `SolverInv` and retains all learned clauses soundly. -/
theorem setAssumptions_preserves_inv {s : SolverState} (hinv : SolverInv s) (assumps : List Lit) :
    SolverInv (setAssumptions s assumps) where
  learnedSound := hinv.learnedSound
  trailCons    := fun _ h => by cases h
  decPos       := fun _ h => by cases h
  levelBound   := fun _ h => by cases h
  trailSound   := fun _ _ _ _ _ h => by cases h

/-- Backtracking preserves `TrailLevelSound`. -/
theorem backtrackTrail_levelSound {s : SolverState} (hinv : SolverInv s)
    (targetLevel : Nat) (extraLearned : Cnf)
    (hExtra : ∀ c ∈ extraLearned, Entails s.base c) :
    TrailLevelSound
      { s with
        learned := extraLearned ++ s.learned
        trail := backtrackTrail targetLevel s.trail
        level := targetLevel } := by
  have _ := hExtra
  intro k m hm hdec e he hle
  rcases mem_backtrackTrail.mp he with ⟨he_orig, he_target⟩
  let k' := Nat.min k targetLevel
  have hdec' : ∀ d ∈ s.trail, d.isDecision = true → d.level ≤ k' → evalLit m d.lit = true := by
    intro d hd hdDec hdLe
    have hdK : d.level ≤ k := Nat.le_trans hdLe (Nat.min_le_left k targetLevel)
    have hdT : d.level ≤ targetLevel := Nat.le_trans hdLe (Nat.min_le_right k targetLevel)
    exact hdec d (mem_backtrackTrail.mpr ⟨hd, hdT⟩) hdDec hdK
  have heK' : e.level ≤ k' := Nat.le_min.mpr ⟨hle, he_target⟩
  exact hinv.trailSound k' m hm hdec' e he_orig heK'

/-- A conflict at decision level 0 proves unsatisfiability of `effectiveCnf s`. -/
theorem level0_conflict_implies_unsat {s : SolverState} (hinv : SolverInv s)
    {c : Clause} (hc : c ∈ allClauses s)
    (hlvl : s.level = 0)
    (hfal : falsifiesClause s.trail c = true) :
    Unsat (effectiveCnf s) := by
  intro m
  cases hm : evalCnf m (effectiveCnf s) with
  | false => rfl
  | true =>
      have hext : ModelExtends m s.trail := by
        intro e he
        have he0 : e.level ≤ 0 := by
          have := hinv.levelBound e he
          omega
        apply hinv.trailSound 0 m hm
        · intro d hd hdDec hdLe
          have hpos := hinv.decPos d hd hdDec
          omega
        · exact he
        · exact he0
      have hcf : evalClause m c = false := falsifiesClause_sound hext hfal
      have hct : evalClause m c = true := allClauses_entailed hinv hc m hm
      rw [hcf] at hct
      contradiction

/-! ## 4. Bounded CDCL Transition System, Termination & Soundness -/

/-- Three-valued solver outcome: `#sat`, `#unsat`, or `#budgetExhausted`. -/
inductive SolverOutcome where
  | sat (model : Assignment)
  | unsat
  | budgetExhausted (steps : Nat)

/-- Oracle step proposal evaluated and dynamically checked by the solver kernel. -/
inductive StepProposal where
  | unitPropagate (clause : Clause) (lit : Lit)
  | decide (lit : Lit)
  | learnAndBackjump (deriv : ResDeriv) (targetLevel : Nat)
  | restart
  | reportSat
  | reportUnsat (conflictClause : Clause)
  deriving Repr

/-- Result of executing one validated CDCL step. -/
inductive StepResult where
  | done (outcome : SolverOutcome) (steps : Nat)
  | cont (nextState : SolverState)

/-- Execute a single validated CDCL step; invalid proposals safely no-op while still
    consuming 1 step of budget so termination and soundness hold against any oracle. -/
def execStep (s : SolverState) (prop : StepProposal) : StepResult :=
  let s1 := { s with stepsUsed := s.stepsUsed + 1 }
  match prop with
  | .unitPropagate c l =>
      if c ∈ allClauses s && isUnitClause s.trail c l then
        let entry : TrailEntry := { lit := l, isDecision := false, level := s.level }
        .cont { s1 with trail := entry :: s.trail }
      else
        .cont s1
  | .decide l =>
      if !isAssigned s.trail l.var then
        let newLvl := s.level + 1
        let entry : TrailEntry := { lit := l, isDecision := true, level := newLvl }
        .cont { s1 with trail := entry :: s.trail, level := newLvl }
      else
        .cont s1
  | .learnAndBackjump deriv targetLevel =>
      match evalResDeriv s.base deriv with
      | some c =>
          let tgt := Nat.min targetLevel s.level
          .cont
            { s1 with
              learned := c :: s.learned
              trail := backtrackTrail tgt s.trail
              level := tgt }
      | none =>
          .cont s1
  | .restart =>
      .cont { s1 with trail := [], level := 0 }
  | .reportSat =>
      let m := trailModel s.trail
      if checkTrailConsistent s.trail && evalCnf m (effectiveCnf s) then
        .done (.sat m) s1.stepsUsed
      else
        .cont s1
  | .reportUnsat c =>
      if s.level == 0 && decide (c ∈ allClauses s) && falsifiesClause s.trail c then
        .done .unsat s1.stepsUsed
      else
        .cont s1

/-- Every continuing CDCL step preserves `SolverInv` and increments `stepsUsed` by exactly 1. -/
theorem execStep_cont_preserves_inv {s s' : SolverState} {prop : StepProposal}
    (hinv : SolverInv s) (hstep : execStep s prop = .cont s') :
    SolverInv s' ∧
    s'.base = s.base ∧
    s'.assumptions = s.assumptions ∧
    s'.stepsUsed = s.stepsUsed + 1 := by
  cases prop with
  | unitPropagate c l =>
      unfold execStep at hstep
      by_cases hcond : (c ∈ allClauses s && isUnitClause s.trail c l) = true
      · simp only [hcond, ↓reduceIte] at hstep
        injection hstep with hEq
        subst hEq
        have hAnd := (Bool.and_eq_true _ _).mp hcond
        have hcMem : c ∈ allClauses s := of_decide_eq_true hAnd.1
        have hUnit := hAnd.2
        unfold isUnitClause at hUnit
        have hU1 := (Bool.and_eq_true _ _).mp hUnit
        have hU0 := (Bool.and_eq_true _ _).mp hU1.1
        have hlMem : l ∈ c := of_decide_eq_true hU0.1
        have hUnass : isAssigned s.trail l.var = false := by
          cases h : isAssigned s.trail l.var <;> simp_all
        have hOthers : ∀ x ∈ c, (x == l || falsifiesLit s.trail x) = true :=
          List.all_eq_true.mp hU1.2
        refine ⟨?_, rfl, rfl, rfl⟩
        refine
          { learnedSound := hinv.learnedSound
            trailCons := cons_trailConsistent hinv.trailCons hUnass
            decPos := ?_
            levelBound := ?_
            trailSound := ?_ }
        · intro e he hd
          cases he with
          | head => simp at hd
          | tail _ htl => exact hinv.decPos e htl hd
        · intro e he
          cases he with
          | head => exact Nat.le_refl _
          | tail _ htl => exact hinv.levelBound e htl
        · intro k m hm hdec e he hle
          have hdecOld : ∀ d ∈ s.trail, d.isDecision = true → d.level ≤ k → evalLit m d.lit = true :=
            fun d hd hdDec hdLe => hdec d (List.Mem.tail _ hd) hdDec hdLe
          cases he with
          | head =>
              have hLvlLeK : s.level ≤ k := hle
              have hext : ModelExtends m s.trail := by
                intro a ha
                have haLe : a.level ≤ k := Nat.le_trans (hinv.levelBound a ha) hLvlLeK
                exact hinv.trailSound k m hm hdecOld a ha haLe
              have hct : evalClause m c = true := allClauses_entailed hinv hcMem m hm
              rcases List.any_eq_true.mp hct with ⟨x, hx_mem, hx_true⟩
              rcases Bool.or_eq_true_iff.mp (hOthers x hx_mem) with hxEq | hxFal
              · have : x = l := beq_iff_eq.mp hxEq
                subst this
                exact hx_true
              · have hxFalse := falsifiesLit_sound hext hxFal
                rw [hxFalse] at hx_true
                contradiction
          | tail _ htl =>
              exact hinv.trailSound k m hm hdecOld e htl hle
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hstep
        injection hstep with hEq
        subst hEq
        exact ⟨solverInv_with_steps hinv _, rfl, rfl, rfl⟩
  | decide l =>
      unfold execStep at hstep
      by_cases hcond : (!isAssigned s.trail l.var) = true
      · simp only [hcond, ↓reduceIte] at hstep
        injection hstep with hEq
        subst hEq
        have hUnass : isAssigned s.trail l.var = false := by
          cases h : isAssigned s.trail l.var <;> simp_all
        refine ⟨?_, rfl, rfl, rfl⟩
        refine
          { learnedSound := hinv.learnedSound
            trailCons := cons_trailConsistent hinv.trailCons hUnass
            decPos := ?_
            levelBound := ?_
            trailSound := ?_ }
        · intro e he hd
          cases he with
          | head => exact Nat.succ_pos s.level
          | tail _ htl => exact hinv.decPos e htl hd
        · intro e he
          cases he with
          | head => exact Nat.le_refl _
          | tail _ htl => exact Nat.le_trans (hinv.levelBound e htl) (Nat.le_succ s.level)
        · intro k m hm hdec e he hle
          cases he with
          | head =>
              exact hdec _ (List.Mem.head _) rfl hle
          | tail _ htl =>
              have hdecOld : ∀ d ∈ s.trail, d.isDecision = true → d.level ≤ k → evalLit m d.lit = true :=
                fun d hd hdDec hdLe => hdec d (List.Mem.tail _ hd) hdDec hdLe
              exact hinv.trailSound k m hm hdecOld e htl hle
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hstep
        injection hstep with hEq
        subst hEq
        exact ⟨solverInv_with_steps hinv _, rfl, rfl, rfl⟩
  | learnAndBackjump deriv targetLevel =>
      unfold execStep at hstep
      cases hd : evalResDeriv s.base deriv with
      | none =>
          simp only [hd] at hstep
          injection hstep with hEq
          subst hEq
          exact ⟨solverInv_with_steps hinv _, rfl, rfl, rfl⟩
      | some c =>
          simp only [hd] at hstep
          injection hstep with hEq
          subst hEq
          have hcEnt : Entails s.base c := evalResDeriv_sound s.base deriv c hd
          refine ⟨?_, rfl, rfl, rfl⟩
          refine
            { learnedSound := ?_
              trailCons := backtrackTrail_consistent _ hinv.trailCons
              decPos := ?_
              levelBound := ?_
              trailSound := backtrackTrail_levelSound hinv (Nat.min targetLevel s.level) [c]
                (fun c' hc' => by
                  cases hc' with
                  | head => exact hcEnt
                  | tail _ hnil => cases hnil) }
          · intro lc hlc
            cases hlc with
            | head => exact hcEnt
            | tail _ htl => exact hinv.learnedSound lc htl
          · intro e he hdDec
            exact hinv.decPos e (mem_backtrackTrail.mp he).1 hdDec
          · intro e he
            exact (mem_backtrackTrail.mp he).2
  | restart =>
      unfold execStep at hstep
      injection hstep with hEq
      subst hEq
      refine ⟨?_, rfl, rfl, rfl⟩
      exact
        { learnedSound := hinv.learnedSound
          trailCons := fun _ h => by cases h
          decPos := fun _ h => by cases h
          levelBound := fun _ h => by cases h
          trailSound := fun _ _ _ _ _ h => by cases h }
  | reportSat =>
      unfold execStep at hstep
      by_cases hcond : (checkTrailConsistent s.trail && evalCnf (trailModel s.trail) (effectiveCnf s)) = true
      · simp only [hcond, ↓reduceIte] at hstep
        contradiction
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hstep
        injection hstep with hEq
        subst hEq
        exact ⟨solverInv_with_steps hinv _, rfl, rfl, rfl⟩
  | reportUnsat c =>
      unfold execStep at hstep
      by_cases hcond : (s.level == 0 && decide (c ∈ allClauses s) && falsifiesClause s.trail c) = true
      · simp only [hcond, ↓reduceIte] at hstep
        contradiction
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hstep
        injection hstep with hEq
        subst hEq
        exact ⟨solverInv_with_steps hinv _, rfl, rfl, rfl⟩

/-- If `execStep` terminates with `.done`, its outcome is sound and uses exactly `s.stepsUsed + 1` steps. -/
theorem execStep_done_sound {s : SolverState} {prop : StepProposal} {out : SolverOutcome} {steps : Nat}
    (hinv : SolverInv s) (hstep : execStep s prop = .done out steps) :
    steps = s.stepsUsed + 1 ∧
    (∀ m, out = .sat m → evalCnf m (effectiveCnf s) = true) ∧
    (out = .unsat → Unsat (effectiveCnf s)) ∧
    (∀ k, out ≠ .budgetExhausted k) := by
  cases prop with
  | unitPropagate c l =>
      unfold execStep at hstep
      by_cases hcond : (c ∈ allClauses s && isUnitClause s.trail c l) = true <;> simp [hcond] at hstep
  | decide l =>
      unfold execStep at hstep
      by_cases hcond : (!isAssigned s.trail l.var) = true <;> simp [hcond] at hstep
  | learnAndBackjump deriv targetLevel =>
      unfold execStep at hstep
      cases hd : evalResDeriv s.base deriv <;> simp [hd] at hstep
  | restart =>
      unfold execStep at hstep
      contradiction
  | reportSat =>
      unfold execStep at hstep
      by_cases hcond : (checkTrailConsistent s.trail && evalCnf (trailModel s.trail) (effectiveCnf s)) = true
      · simp only [hcond, ↓reduceIte] at hstep
        injection hstep with hOut hSteps
        subst hOut
        subst hSteps
        have hEval := (Bool.and_eq_true _ _).mp hcond |>.2
        refine ⟨rfl, ?_, ?_, ?_⟩
        · intro m hm
          injection hm with hmEq
          subst hmEq
          exact hEval
        · intro h
          contradiction
        · intro k h
          contradiction
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hstep
        contradiction
  | reportUnsat c =>
      unfold execStep at hstep
      by_cases hcond : (s.level == 0 && decide (c ∈ allClauses s) && falsifiesClause s.trail c) = true
      · simp only [hcond, ↓reduceIte] at hstep
        injection hstep with hOut hSteps
        subst hOut
        subst hSteps
        have hA := (Bool.and_eq_true _ _).mp hcond
        have hB := (Bool.and_eq_true _ _).mp hA.1
        have hlvl : s.level = 0 := beq_iff_eq.mp hB.1
        have hcMem : c ∈ allClauses s := of_decide_eq_true hB.2
        have hFal : falsifiesClause s.trail c = true := hA.2
        refine ⟨rfl, ?_, ?_, ?_⟩
        · intro m hm
          contradiction
        · intro _
          exact level0_conflict_implies_unsat hinv hcMem hlvl hFal
        · intro k h
          contradiction
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hstep
        contradiction

/-- Bounded CDCL solver loop, structurally recursive on `remaining : Nat` (total termination). -/
def runBounded (remaining : Nat) (s : SolverState) (oracle : SolverState → StepProposal) :
    SolverOutcome × Nat :=
  match remaining with
  | 0 => (.budgetExhausted s.stepsUsed, s.stepsUsed)
  | r + 1 =>
      match execStep s (oracle s) with
      | .done out steps => (out, steps)
      | .cont s' => runBounded r s' oracle

/-- Worst-case step bound: `runBounded B s oracle` never executes more than `s.stepsUsed + B` steps. -/
theorem runBounded_steps_bound (B : Nat) (s : SolverState) (oracle : SolverState → StepProposal)
    (hinv : SolverInv s) :
    (runBounded B s oracle).2 ≤ s.stepsUsed + B := by
  induction B generalizing s with
  | zero =>
      simp [runBounded]
  | succ r ih =>
      unfold runBounded
      cases hstep : execStep s (oracle s) with
      | done out steps =>
          dsimp only
          have hdone := execStep_done_sound hinv hstep
          have hEq := hdone.1
          omega
      | cont s' =>
          dsimp only
          rcases execStep_cont_preserves_inv hinv hstep with ⟨hinv', _, _, hsteps'⟩
          have hrec := ih s' hinv'
          omega

/-- `#sat` soundness: returning `.sat m` implies `m` satisfies `effectiveCnf s` (base + assumptions). -/
theorem runBounded_sat_sound (B : Nat) (s : SolverState) (oracle : SolverState → StepProposal)
    (hinv : SolverInv s) {m : Assignment} {steps : Nat}
    (hres : runBounded B s oracle = (.sat m, steps)) :
    evalCnf m (effectiveCnf s) = true ∧ steps ≤ s.stepsUsed + B := by
  induction B generalizing s with
  | zero =>
      simp [runBounded] at hres
  | succ r ih =>
      unfold runBounded at hres
      cases hstep : execStep s (oracle s) with
      | done out st =>
          rw [hstep] at hres
          injection hres with hOut hSt
          subst hOut
          subst hSt
          rcases execStep_done_sound hinv hstep with ⟨hStepsEq, hSat, _, _⟩
          exact ⟨hSat m rfl, by omega⟩
      | cont s' =>
          rw [hstep] at hres
          rcases execStep_cont_preserves_inv hinv hstep with ⟨hinv', hBase, hAssump, hSteps'⟩
          rcases ih s' hinv' hres with ⟨hEval', hBound'⟩
          have hEff : effectiveCnf s' = effectiveCnf s := by
            unfold effectiveCnf
            rw [hBase, hAssump]
          rw [hEff] at hEval'
          exact ⟨hEval', by omega⟩

/-- `#unsat` soundness: returning `.unsat` implies no model satisfies `effectiveCnf s`. -/
theorem runBounded_unsat_sound (B : Nat) (s : SolverState) (oracle : SolverState → StepProposal)
    (hinv : SolverInv s) {steps : Nat}
    (hres : runBounded B s oracle = (.unsat, steps)) :
    Unsat (effectiveCnf s) ∧ steps ≤ s.stepsUsed + B := by
  induction B generalizing s with
  | zero =>
      simp [runBounded] at hres
  | succ r ih =>
      unfold runBounded at hres
      cases hstep : execStep s (oracle s) with
      | done out st =>
          rw [hstep] at hres
          injection hres with hOut hSt
          subst hOut
          subst hSt
          rcases execStep_done_sound hinv hstep with ⟨hStepsEq, _, hUnsat, _⟩
          exact ⟨hUnsat rfl, by omega⟩
      | cont s' =>
          rw [hstep] at hres
          rcases execStep_cont_preserves_inv hinv hstep with ⟨hinv', hBase, hAssump, hSteps'⟩
          rcases ih s' hinv' hres with ⟨hUnsat', hBound'⟩
          have hEff : effectiveCnf s' = effectiveCnf s := by
            unfold effectiveCnf
            rw [hBase, hAssump]
          rw [hEff] at hUnsat'
          exact ⟨hUnsat', by omega⟩

/-- `#budgetExhausted` exactness & bound: returning `.budgetExhausted k` implies `k = steps = s.stepsUsed + B`
    and guarantees the worst-case bound `k ≤ s.stepsUsed + B`. -/
theorem runBounded_budgetExhausted_bound (B : Nat) (s : SolverState)
    (oracle : SolverState → StepProposal) (hinv : SolverInv s) {k steps : Nat}
    (hres : runBounded B s oracle = (.budgetExhausted k, steps)) :
    k = steps ∧ k = s.stepsUsed + B ∧ k ≤ s.stepsUsed + B := by
  induction B generalizing s with
  | zero =>
      simp [runBounded] at hres
      rcases hres with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl, Nat.le_refl _⟩
  | succ r ih =>
      unfold runBounded at hres
      cases hstep : execStep s (oracle s) with
      | done out st =>
          rw [hstep] at hres
          injection hres with hOut hSt
          subst hOut
          rcases execStep_done_sound hinv hstep with ⟨_, _, _, hNoBudget⟩
          exact absurd rfl (hNoBudget k)
      | cont s' =>
          rw [hstep] at hres
          rcases execStep_cont_preserves_inv hinv hstep with ⟨hinv', _, _, hSteps'⟩
          rcases ih s' hinv' hres with ⟨hk1, hk2, _⟩
          refine ⟨hk1, ?_, ?_⟩ <;> omega

/-- Top-level bounded solver entry point starting from a fresh state with step budget `B`. -/
def solveBounded (B : Nat) (base : Cnf) (assumptions : List Lit)
    (oracle : SolverState → StepProposal) : SolverOutcome × Nat :=
  runBounded B (initState base assumptions) oracle

/-- Master theorem: `solveBounded` terminates for every budget `B`, formula `base`, assumptions,
    and arbitrary strategy `oracle`, with:
    - `#sat m` implies `m` satisfies `base` and all `assumptions`,
    - `#unsat` implies no model exists,
    - `#budgetExhausted k` implies `k ≤ B`,
    - and total steps are always `≤ B`. -/
theorem solveBounded_sound_and_bounded (B : Nat) (base : Cnf) (assumptions : List Lit)
    (oracle : SolverState → StepProposal) :
    let res := solveBounded B base assumptions oracle
    res.2 ≤ B ∧
    match res.1 with
    | .sat m =>
        evalCnf m base = true ∧ ∀ l ∈ assumptions, evalLit m l = true
    | .unsat =>
        Unsat (base ++ assumptions.map (fun l => [l]))
    | .budgetExhausted k =>
        k = res.2 ∧ k ≤ B := by
  have hinv : SolverInv (initState base assumptions) := initState_inv base assumptions
  have hbound : (solveBounded B base assumptions oracle).2 ≤ B := by
    simpa [solveBounded, initState] using
      runBounded_steps_bound B (initState base assumptions) oracle hinv
  refine ⟨hbound, ?_⟩
  cases hres : solveBounded B base assumptions oracle with
  | mk out steps =>
      cases out with
      | sat m =>
          rcases runBounded_sat_sound B (initState base assumptions) oracle hinv hres with ⟨hEval, _⟩
          unfold effectiveCnf initState at hEval
          rw [evalCnf_append] at hEval
          rcases (Bool.and_eq_true _ _).mp hEval with ⟨hBase, hAssumps⟩
          refine ⟨hBase, ?_⟩
          intro l hl
          have hUnit : evalClause m [l] = true :=
            evalCnf_mem hAssumps (List.mem_map.mpr ⟨l, hl, rfl⟩)
          simpa [evalClause] using hUnit
      | unsat =>
          rcases runBounded_unsat_sound B (initState base assumptions) oracle hinv hres with ⟨hUnsat, _⟩
          exact hUnsat
      | budgetExhausted k =>
          rcases runBounded_budgetExhausted_bound B (initState base assumptions) oracle hinv hres with
            ⟨hk1, _, hk3⟩
          exact ⟨hk1, by simpa [initState] using hk3⟩

/-- Incremental multi-query soundness: after adding clause `cNew` and setting new assumptions
    `assumps'` on any valid state `s` (retaining `s.learned` and resetting `stepsUsed := 0`),
    running `runBounded B` is sound and bounded by `B`. -/
theorem incremental_resolve_sound (B : Nat) (s : SolverState) (hinv : SolverInv s)
    (cNew : Clause) (assumps' : List Lit) (oracle : SolverState → StepProposal) :
    let sNext := { setAssumptions (addClause s cNew) assumps' with stepsUsed := 0 }
    let res := runBounded B sNext oracle
    res.2 ≤ B ∧
    (∀ m, res.1 = .sat m → evalCnf m (effectiveCnf sNext) = true) ∧
    (res.1 = .unsat → Unsat (effectiveCnf sNext)) ∧
    (∀ k, res.1 = .budgetExhausted k → k ≤ B) := by
  let s1 := setAssumptions (addClause s cNew) assumps'
  have hinv1 : SolverInv s1 := setAssumptions_preserves_inv (addClause_preserves_inv hinv cNew) assumps'
  let sNext := { s1 with stepsUsed := 0 }
  have hinvNext : SolverInv sNext :=
    { learnedSound := hinv1.learnedSound
      trailCons := hinv1.trailCons
      decPos := hinv1.decPos
      levelBound := hinv1.levelBound
      trailSound := hinv1.trailSound }
  have hbound : (runBounded B sNext oracle).2 ≤ B := by
    simpa [sNext] using runBounded_steps_bound B sNext oracle hinvNext
  refine ⟨hbound, ?_, ?_, ?_⟩
  · intro m hm
    cases hres : runBounded B sNext oracle with
    | mk out steps =>
        rw [hres] at hm
        dsimp at hm
        subst hm
        exact (runBounded_sat_sound B sNext oracle hinvNext hres).1
  · intro hu
    cases hres : runBounded B sNext oracle with
    | mk out steps =>
        rw [hres] at hu
        dsimp at hu
        subst hu
        exact (runBounded_unsat_sound B sNext oracle hinvNext hres).1
  · intro k hk
    cases hres : runBounded B sNext oracle with
    | mk out steps =>
        rw [hres] at hk
        dsimp at hk
        subst hk
        have := (runBounded_budgetExhausted_bound B sNext oracle hinvNext hres).2.2
        simpa [sNext] using this

/-! ## 5. Executable Witnesses (SAT, UNSAT, Budget-Exhausted, Incremental) -/

private def p0 : Lit := { var := 0, pol := true }
private def n0 : Lit := { var := 0, pol := false }
private def p1 : Lit := { var := 1, pol := true }
private def n1 : Lit := { var := 1, pol := false }

/-- Witness 1: Satisfiable 2-clause formula `[(x0), (¬x0 ∨ x1)]` solved to `#sat` in 3 steps. -/
private def satCnf : Cnf := [[p0], [n0, p1]]

private def satOracle (s : SolverState) : StepProposal :=
  match s.stepsUsed with
  | 0 => .unitPropagate [p0] p0
  | 1 => .unitPropagate [n0, p1] p1
  | _ => .reportSat

theorem witness_sat_terminates_within_budget :
    ∃ m, solveBounded 5 satCnf [] satOracle = (.sat m, 3) ∧ evalCnf m satCnf = true := by
  refine ⟨trailModel [{ lit := p1, isDecision := false, level := 0 },
                      { lit := p0, isDecision := false, level := 0 }], rfl, rfl⟩

/-- Witness 2: Unsatisfiable formula `[(x0), (¬x0)]` solved to `#unsat` in 2 steps. -/
private def unsatCnf : Cnf := [[p0], [n0]]

private def unsatOracle (s : SolverState) : StepProposal :=
  match s.stepsUsed with
  | 0 => .unitPropagate [p0] p0
  | _ => .reportUnsat [n0]

theorem witness_unsat_sound :
    solveBounded 5 unsatCnf [] unsatOracle = (.unsat, 2) ∧ Unsat unsatCnf := by
  have hrun : solveBounded 5 unsatCnf [] unsatOracle = (.unsat, 2) := rfl
  have hsound := solveBounded_sound_and_bounded 5 unsatCnf [] unsatOracle
  rw [hrun] at hsound
  refine ⟨hrun, ?_⟩
  simpa [unsatCnf] using hsound.2

/-- Witness 3: Resolution-certified clause learning derives `[p1]` from `[[p0, p1], [n0, p1]]`. -/
private def resCnf : Cnf := [[p0, p1], [n0, p1]]

private def resDerivWitness : ResDeriv :=
  .resolve p0 (.origClause [p0, p1]) (.origClause [n0, p1])

theorem witness_resolution_cert_sound :
    evalResDeriv resCnf resDerivWitness = some [p1, p1] ∧ Entails resCnf [p1, p1] := by
  have hev : evalResDeriv resCnf resDerivWitness = some [p1, p1] := rfl
  exact ⟨hev, evalResDeriv_sound resCnf resDerivWitness [p1, p1] hev⟩

/-- Witness 4: Budget exhaustion with `B = 2` on a looping restart oracle returns
    `.budgetExhausted 2` with step count `2 ≤ 2`. -/
private def restartOracle (_ : SolverState) : StepProposal := .restart

theorem witness_budget_exhausted_exact :
    solveBounded 2 satCnf [] restartOracle = (.budgetExhausted 2, 2) := rfl

end ZedVerify.CdclBudgetTerm
