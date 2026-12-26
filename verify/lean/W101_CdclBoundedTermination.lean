/-
  Zero-Trust Lean 4 Formal Verification (`w101_34_lean_cdcl_budget`)
  Repository: ZedPL/zedc
  Module: verify/lean/W101_CdclBoundedTermination.lean

  Formalizes a bounded incremental CDCL SAT solver with conflict budget `B`:
    1. Propositional CNF semantics, entailment, and binary resolution soundness.
    2. Resolution derivability soundness (`Derivable F [] -> Unsatisfiable F`).
    3. Partial trail, unit propagation, and level-0 conflict soundness.
    4. Incremental operations (`pushClause`, `pruneLearned`, `restartToLevel0`,
       `resetBudget`) preserve all `SoundState` invariants.
    5. Strict termination in `<= B` conflicts + fine-grained lexicographic step bound
       `stepRank(B, numVars, conflicts, assigned) = (B - conflicts)*(numVars + 1) + (numVars - assigned)`.
    6. Soundness of `SAT`, `UNSAT`, and `UNKNOWN(budget)` (no false `UNSAT`, no false `SAT`).

  Pure Lean 4 core + `Init` (zero Mathlib, zero external imports).
  Verify: lean --trust=0 -DwarningAsError=true verify/lean/W101_CdclBoundedTermination.lean
-/

namespace ZedVerify.CdclBoundedTermination

/-! ## Part 1: Propositional CNF Syntax & Semantics -/

abbrev Var := Nat

structure Lit where
  var : Var
  pos : Bool
  deriving DecidableEq, Repr

def Lit.neg (l : Lit) : Lit := ⟨l.var, !l.pos⟩

theorem Lit.neg_neg (l : Lit) : l.neg.neg = l := by
  cases l with | mk v p => cases p <;> rfl

abbrev Clause := List Lit
abbrev CNF := List Clause
abbrev Valuation := Var → Bool

def evalLit (l : Lit) (σ : Valuation) : Bool :=
  if l.pos then σ l.var else !(σ l.var)

theorem evalLit_neg (l : Lit) (σ : Valuation) : evalLit l.neg σ = !(evalLit l σ) := by
  cases l with | mk v p => cases p <;> cases h : σ v <;> simp [Lit.neg, evalLit, h]

def evalClause (c : Clause) (σ : Valuation) : Bool := c.any (fun l => evalLit l σ)
def evalCNF (F : CNF) (σ : Valuation) : Bool := F.all (fun c => evalClause c σ)
def Satisfiable (F : CNF) : Prop := ∃ σ : Valuation, evalCNF F σ = true
def Unsatisfiable (F : CNF) : Prop := ∀ σ : Valuation, evalCNF F σ = false
def Entails (F : CNF) (c : Clause) : Prop :=
  ∀ σ : Valuation, evalCNF F σ = true → evalClause c σ = true

theorem evalClause_nil (σ : Valuation) : evalClause [] σ = false := rfl

theorem evalClause_iff_exists (c : Clause) (σ : Valuation) :
    evalClause c σ = true ↔ ∃ l ∈ c, evalLit l σ = true := by simp [evalClause]

theorem evalCNF_iff_forall (F : CNF) (σ : Valuation) :
    evalCNF F σ = true ↔ ∀ c ∈ F, evalClause c σ = true := by simp [evalCNF]

theorem evalClause_append (c1 c2 : Clause) (σ : Valuation) :
    evalClause (c1 ++ c2) σ = (evalClause c1 σ || evalClause c2 σ) := by
  simp [evalClause, List.any_append]

theorem evalCNF_cons (c : Clause) (F : CNF) (σ : Valuation) :
    evalCNF (c :: F) σ = (evalClause c σ && evalCNF F σ) := by simp [evalCNF]

theorem evalCNF_append (F1 F2 : CNF) (σ : Valuation) :
    evalCNF (F1 ++ F2) σ = (evalCNF F1 σ && evalCNF F2 σ) := by
  simp [evalCNF, List.all_append]

theorem entails_mem {F : CNF} {c : Clause} (hmem : c ∈ F) : Entails F c :=
  fun σ hF => (evalCNF_iff_forall F σ).mp hF c hmem

theorem entails_empty_unsat {F : CNF} (h : Entails F []) : Unsatisfiable F := by
  intro σ
  cases hF : evalCNF F σ with
  | false => rfl
  | true =>
    have hempty := h σ hF
    simp [evalClause] at hempty

theorem entails_cons {F : CNF} {c0 c : Clause} (h : Entails F c) : Entails (c0 :: F) c := by
  intro σ hCF
  rw [evalCNF_cons, Bool.and_eq_true] at hCF
  exact h σ hCF.2

theorem evalCNF_cons_entailed {F : CNF} {c : Clause} (h : Entails F c) (σ : Valuation) :
    evalCNF (c :: F) σ = evalCNF F σ := by
  rw [evalCNF_cons]
  cases hF : evalCNF F σ with
  | false => simp
  | true => simp [h σ hF]

theorem evalCNF_with_learned {orig learned : CNF}
    (hL : ∀ c ∈ learned, Entails orig c) (σ : Valuation) :
    evalCNF (orig ++ learned) σ = evalCNF orig σ := by
  rw [evalCNF_append]
  cases hO : evalCNF orig σ with
  | false => simp
  | true =>
    have hAll : evalCNF learned σ = true :=
      (evalCNF_iff_forall learned σ).mpr (fun c hc => hL c hc σ hO)
    simp [hAll]

/-! ## Part 2: Binary Resolution & Conflict-Clause Derivability Soundness -/

def resolve (c1 c2 : Clause) (pivot : Lit) : Clause :=
  c1.filter (fun l => l != pivot) ++ c2.filter (fun l => l != pivot.neg)

theorem resolve_sound (c1 c2 : Clause) (pivot : Lit) (σ : Valuation)
    (h1 : evalClause c1 σ = true) (h2 : evalClause c2 σ = true) :
    evalClause (resolve c1 c2 pivot) σ = true := by
  rw [resolve, evalClause_append, Bool.or_eq_true]
  cases hp : evalLit pivot σ with
  | false =>
    left
    obtain ⟨l, hlMem, hlTrue⟩ := (evalClause_iff_exists c1 σ).mp h1
    have hne : (l != pivot) = true := by
      simp only [bne_iff_ne]
      intro heq; subst heq; rw [hp] at hlTrue; contradiction
    exact (evalClause_iff_exists _ σ).mpr ⟨l, List.mem_filter.mpr ⟨hlMem, hne⟩, hlTrue⟩
  | true =>
    right
    obtain ⟨l, hlMem, hlTrue⟩ := (evalClause_iff_exists c2 σ).mp h2
    have hne : (l != pivot.neg) = true := by
      simp only [bne_iff_ne]
      intro heq; subst heq; rw [evalLit_neg, hp] at hlTrue; contradiction
    exact (evalClause_iff_exists _ σ).mpr ⟨l, List.mem_filter.mpr ⟨hlMem, hne⟩, hlTrue⟩

theorem entails_resolve {F : CNF} {c1 c2 : Clause} {pivot : Lit}
    (h1 : Entails F c1) (h2 : Entails F c2) : Entails F (resolve c1 c2 pivot) :=
  fun σ hF => resolve_sound c1 c2 pivot σ (h1 σ hF) (h2 σ hF)

inductive Derivable (F : CNF) : Clause → Prop where
  | base {c : Clause} : c ∈ F → Derivable F c
  | res {c1 c2 : Clause} (pivot : Lit) :
      Derivable F c1 → Derivable F c2 → Derivable F (resolve c1 c2 pivot)

theorem derivable_entails {F : CNF} {c : Clause} (hd : Derivable F c) : Entails F c := by
  induction hd with
  | base hmem => exact entails_mem hmem
  | res pivot _ _ ih1 ih2 => exact entails_resolve ih1 ih2

theorem derivable_empty_unsat {F : CNF} (hd : Derivable F []) : Unsatisfiable F :=
  entails_empty_unsat (derivable_entails hd)

theorem derivable_mono {F1 F2 : CNF} (hsub : ∀ c, c ∈ F1 → c ∈ F2) {c : Clause}
    (hd : Derivable F1 c) : Derivable F2 c := by
  induction hd with
  | base hmem => exact Derivable.base (hsub _ hmem)
  | res pivot _ _ ih1 ih2 => exact Derivable.res pivot ih1 ih2

/-! ## Part 3: Partial Trail, Unit Propagation & Level-0 Conflict Soundness -/

abbrev Trail := List Lit
def TrailSatisfied (t : Trail) (σ : Valuation) : Prop := ∀ l ∈ t, evalLit l σ = true
def LitFalsified (t : Trail) (l : Lit) : Prop := l.neg ∈ t
def ClauseFalsified (t : Trail) (c : Clause) : Prop := ∀ l ∈ c, LitFalsified t l
def IsUnitClause (t : Trail) (c : Clause) (u : Lit) : Prop :=
  u ∈ c ∧ ∀ l ∈ c, l ≠ u → LitFalsified t l

theorem trail_falsified_lit {t : Trail} {l : Lit} {σ : Valuation}
    (ht : TrailSatisfied t σ) (hf : LitFalsified t l) : evalLit l σ = false := by
  have hneg : evalLit l.neg σ = true := ht l.neg hf
  rw [evalLit_neg] at hneg
  cases hl : evalLit l σ with
  | false => rfl
  | true => simp [hl] at hneg

theorem clause_falsified_eval {t : Trail} {c : Clause} {σ : Valuation}
    (ht : TrailSatisfied t σ) (hf : ClauseFalsified t c) : evalClause c σ = false := by
  cases hc : evalClause c σ with
  | false => rfl
  | true =>
    obtain ⟨l, hlMem, hlTrue⟩ := (evalClause_iff_exists c σ).mp hc
    rw [trail_falsified_lit ht (hf l hlMem)] at hlTrue
    contradiction

theorem unit_prop_sound {F : CNF} {t : Trail} {c : Clause} {u : Lit} {σ : Valuation}
    (hF : evalCNF F σ = true) (hEnt : Entails F c)
    (ht : TrailSatisfied t σ) (hu : IsUnitClause t c u) :
    TrailSatisfied (u :: t) σ := by
  intro l hl
  cases hl with
  | head =>
    obtain ⟨l', hl'Mem, hl'True⟩ := (evalClause_iff_exists c σ).mp (hEnt σ hF)
    by_cases heq : l' = u
    · subst heq; exact hl'True
    · rw [trail_falsified_lit ht (hu.2 l' hl'Mem heq)] at hl'True; contradiction
  | tail _ hmem => exact ht l hmem

theorem level0_conflict_unsat {F : CNF} {t : Trail} {c : Clause}
    (hTrail0 : ∀ σ : Valuation, evalCNF F σ = true → TrailSatisfied t σ)
    (hEnt : Entails F c) (hFals : ClauseFalsified t c) : Unsatisfiable F := by
  intro σ
  cases hF : evalCNF F σ with
  | false => rfl
  | true =>
    have hcTrue := hEnt σ hF
    rw [clause_falsified_eval (hTrail0 σ hF) hFals] at hcTrue
    contradiction

/-! ## Part 4: Bounded Incremental CDCL State & Invariant Preservation -/

inductive SolveResult where
  | sat (model : Valuation)
  | unsat
  | unknown (conflictsUsed : Nat)

structure CdclState where
  orig : CNF
  learned : CNF
  conflicts : Nat
  budget : Nat
  level : Nat
  trail : Trail

def SoundState (s : CdclState) : Prop :=
  (∀ c ∈ s.learned, Entails s.orig c) ∧
  s.conflicts ≤ s.budget ∧
  (s.level = 0 → ∀ σ : Valuation, evalCNF s.orig σ = true → TrailSatisfied s.trail σ)

def initState (orig : CNF) (budget : Nat) : CdclState := ⟨orig, [], 0, budget, 0, []⟩

theorem initState_sound (orig : CNF) (budget : Nat) : SoundState (initState orig budget) := by
  refine ⟨?_, Nat.zero_le budget, ?_⟩
  · intro c hc; cases hc
  · intro _ σ _ l hl; cases hl

def pushClause (s : CdclState) (c : Clause) (newBudget : Nat) : CdclState :=
  ⟨c :: s.orig, s.learned, 0, newBudget, 0, []⟩

theorem pushClause_sound {s : CdclState} (hs : SoundState s) (c : Clause) (newBudget : Nat) :
    SoundState (pushClause s c newBudget) := by
  refine ⟨fun lc hlc => entails_cons (hs.1 lc hlc), Nat.zero_le newBudget, ?_⟩
  intro _ σ _ l hl; cases hl

def pruneLearned (s : CdclState) (keep : Clause → Bool) : CdclState :=
  { s with learned := s.learned.filter keep }

theorem pruneLearned_sound {s : CdclState} (hs : SoundState s) (keep : Clause → Bool) :
    SoundState (pruneLearned s keep) :=
  ⟨fun lc hlc => hs.1 lc (List.mem_filter.mp hlc).1, hs.2.1, hs.2.2⟩

def restartToLevel0 (s : CdclState) : CdclState := { s with level := 0, trail := [] }

theorem restartToLevel0_sound {s : CdclState} (hs : SoundState s) :
    SoundState (restartToLevel0 s) := by
  refine ⟨hs.1, hs.2.1, ?_⟩
  intro _ σ _ l hl; cases hl

def resetBudget (s : CdclState) (newBudget : Nat) : CdclState :=
  { s with conflicts := 0, budget := newBudget }

theorem resetBudget_sound {s : CdclState} (hs : SoundState s) (newBudget : Nat) :
    SoundState (resetBudget s newBudget) :=
  ⟨hs.1, Nat.zero_le newBudget, hs.2.2⟩

/-! ## Part 5: Bounded CDCL Execution, Strict Termination & Result Soundness -/

inductive CdclStep (s : CdclState) where
  | foundModel (σ : Valuation) (hSat : evalCNF s.orig σ = true)
  | derivedUnsat (hDer : Derivable (s.orig ++ s.learned) [])
  | level0Conflict (c : Clause) (hLvl : s.level = 0)
      (hDer : Derivable (s.orig ++ s.learned) c) (hFals : ClauseFalsified s.trail c)
  | conflictBackjump (learnedClause : Clause)
      (hDer : Derivable (s.orig ++ s.learned) learnedClause)
      (newLevel : Nat) (newTrail : Trail)
      (hTrail0 : newLevel = 0 → ∀ σ, evalCNF s.orig σ = true → TrailSatisfied newTrail σ)

abbrev CdclPolicy := (s : CdclState) → CdclStep s

theorem learned_entails_orig {s : CdclState} (hs : SoundState s) {c : Clause}
    (hDer : Derivable (s.orig ++ s.learned) c) : Entails s.orig c := by
  intro σ hOrig
  have hBoth : evalCNF (s.orig ++ s.learned) σ = true := by
    rw [evalCNF_with_learned hs.1 σ]; exact hOrig
  exact derivable_entails hDer σ hBoth

def solveLoop (policy : CdclPolicy) : (rem : Nat) → (s : CdclState) → SolveResult × CdclState
  | 0, s => (.unknown s.conflicts, s)
  | rem + 1, s =>
    match policy s with
    | .foundModel σ _ => (.sat σ, s)
    | .derivedUnsat _ => (.unsat, s)
    | .level0Conflict _ _ _ _ => (.unsat, s)
    | .conflictBackjump lc _ newLevel newTrail _ =>
      let s' : CdclState :=
        ⟨s.orig, lc :: s.learned, s.conflicts + 1, s.budget, newLevel, newTrail⟩
      solveLoop policy rem s'

def solveBounded (policy : CdclPolicy) (orig : CNF) (B : Nat) : SolveResult × CdclState :=
  solveLoop policy B (initState orig B)

def solveIncremental (policy : CdclPolicy) (s : CdclState) : SolveResult × CdclState :=
  solveLoop policy (s.budget - s.conflicts) s

theorem solveLoop_invariants (policy : CdclPolicy) :
    ∀ (rem : Nat) (s : CdclState),
      SoundState s → s.conflicts + rem = s.budget →
      let out := solveLoop policy rem s
      SoundState out.2 ∧ out.2.orig = s.orig ∧ out.2.budget = s.budget ∧
      out.2.conflicts ≤ s.budget ∧
      (match out.1 with
       | .sat σ => evalCNF s.orig σ = true
       | .unsat => Unsatisfiable s.orig
       | .unknown k => k = s.budget ∧ out.2.conflicts = s.budget)
  | 0, s, hs, hEq => by
    have hFull : s.conflicts = s.budget := by omega
    exact ⟨hs, rfl, rfl, hs.2.1, ⟨hFull, hFull⟩⟩
  | rem + 1, s, hs, hEq => by
    simp only [solveLoop]
    cases hStep : policy s with
    | foundModel σ hSat => exact ⟨hs, rfl, rfl, hs.2.1, hSat⟩
    | derivedUnsat hDer =>
      exact ⟨hs, rfl, rfl, hs.2.1, entails_empty_unsat (learned_entails_orig hs hDer)⟩
    | level0Conflict c hLvl hDer hFals =>
      exact ⟨hs, rfl, rfl, hs.2.1,
        level0_conflict_unsat (hs.2.2 hLvl) (learned_entails_orig hs hDer) hFals⟩
    | conflictBackjump lc hDer newLevel newTrail hTrail0 =>
      let s' : CdclState :=
        ⟨s.orig, lc :: s.learned, s.conflicts + 1, s.budget, newLevel, newTrail⟩
      have hConfLe : s'.conflicts ≤ s'.budget := by change s.conflicts + 1 ≤ s.budget; omega
      have hs' : SoundState s' := by
        refine ⟨?_, hConfLe, hTrail0⟩
        intro c hc
        cases hc with
        | head => exact learned_entails_orig hs hDer
        | tail _ hmem => exact hs.1 c hmem
      have hEq' : s'.conflicts + rem = s'.budget := by
        change (s.conflicts + 1) + rem = s.budget; omega
      exact solveLoop_invariants policy rem s' hs' hEq'

/-! ## Part 6: Master Theorems (Termination, Soundness & Incremental Safety) -/

theorem solveBounded_conflicts_le_budget (policy : CdclPolicy) (orig : CNF) (B : Nat) :
    (solveBounded policy orig B).2.conflicts ≤ B :=
  (solveLoop_invariants policy B (initState orig B)
    (initState_sound orig B) (by simp [initState])).2.2.2.1

theorem solveBounded_sat_sound (policy : CdclPolicy) (orig : CNF) (B : Nat)
    {σ : Valuation} (hRes : (solveBounded policy orig B).1 = .sat σ) :
    evalCNF orig σ = true ∧ Satisfiable orig := by
  have hPost := (solveLoop_invariants policy B (initState orig B)
    (initState_sound orig B) (by simp [initState])).2.2.2.2
  rw [show solveLoop policy B (initState orig B) = solveBounded policy orig B from rfl, hRes] at hPost
  exact ⟨hPost, ⟨σ, hPost⟩⟩

theorem solveBounded_unsat_sound (policy : CdclPolicy) (orig : CNF) (B : Nat)
    (hRes : (solveBounded policy orig B).1 = .unsat) : Unsatisfiable orig := by
  have hPost := (solveLoop_invariants policy B (initState orig B)
    (initState_sound orig B) (by simp [initState])).2.2.2.2
  rw [show solveLoop policy B (initState orig B) = solveBounded policy orig B from rfl, hRes] at hPost
  exact hPost

theorem solveBounded_no_false_unsat (policy : CdclPolicy) (orig : CNF) (B : Nat)
    (hSat : Satisfiable orig) : (solveBounded policy orig B).1 ≠ .unsat := by
  intro hUnsat
  obtain ⟨σ, hσ⟩ := hSat
  rw [solveBounded_unsat_sound policy orig B hUnsat σ] at hσ
  contradiction

theorem solveBounded_no_false_sat (policy : CdclPolicy) (orig : CNF) (B : Nat)
    (hUnsat : Unsatisfiable orig) (σ : Valuation) : (solveBounded policy orig B).1 ≠ .sat σ := by
  intro hSat
  have hTrue := (solveBounded_sat_sound policy orig B hSat).1
  rw [hUnsat σ] at hTrue
  contradiction

theorem solveBounded_unknown_budget (policy : CdclPolicy) (orig : CNF) (B : Nat)
    {k : Nat} (hRes : (solveBounded policy orig B).1 = .unknown k) :
    k = B ∧ (solveBounded policy orig B).2.conflicts = B ∧
    SoundState (solveBounded policy orig B).2 := by
  have h := solveLoop_invariants policy B (initState orig B)
    (initState_sound orig B) (by simp [initState])
  have hPost := h.2.2.2.2
  rw [show solveLoop policy B (initState orig B) = solveBounded policy orig B from rfl, hRes] at hPost
  exact ⟨hPost.1, hPost.2, h.1⟩

theorem incremental_push_and_solve_sound (policy : CdclPolicy)
    (orig : CNF) (B1 B2 : Nat) (c : Clause) :
    let s1 := (solveBounded policy orig B1).2
    let s2 := pushClause s1 c B2
    let out := solveIncremental policy s2
    SoundState out.2 ∧ out.2.conflicts ≤ B2 ∧
    (match out.1 with
     | .sat σ => evalCNF (c :: orig) σ = true
     | .unsat => Unsatisfiable (c :: orig)
     | .unknown k => k = B2 ∧ out.2.conflicts = B2) := by
  have h1 := solveLoop_invariants policy B1 (initState orig B1)
    (initState_sound orig B1) (by simp [initState])
  have hOrig1 : (solveBounded policy orig B1).2.orig = orig := h1.2.1
  have h2 := solveLoop_invariants policy (B2 - 0)
    (pushClause (solveBounded policy orig B1).2 c B2) (pushClause_sound h1.1 c B2)
    (by simp [pushClause])
  rcases h2 with ⟨h2Sound, _, _, h2Conf, h2Post⟩
  have hOrig2 : (pushClause (solveBounded policy orig B1).2 c B2).orig = c :: orig := by
    simp [pushClause, hOrig1]
  rw [hOrig2] at h2Post
  exact ⟨h2Sound, h2Conf, h2Post⟩

/-! ## Part 7: Fine-Grained Lexicographic Step Termination Bound -/

def stepRank (B numVars conflicts assigned : Nat) : Nat :=
  (B - conflicts) * (numVars + 1) + (numVars - assigned)

theorem stepRank_prop_or_decide_lt {B numVars conflicts assigned : Nat}
    (hAssign : assigned < numVars) :
    stepRank B numVars conflicts (assigned + 1) < stepRank B numVars conflicts assigned := by
  unfold stepRank; omega

theorem stepRank_conflict_backjump_lt {B numVars conflicts assigned assigned' : Nat}
    (hConf : conflicts < B) (hBound : assigned' ≤ numVars) :
    stepRank B numVars (conflicts + 1) assigned' < stepRank B numVars conflicts assigned := by
  unfold stepRank
  have hMul : (B - conflicts) * (numVars + 1) =
              (B - (conflicts + 1)) * (numVars + 1) + (numVars + 1) := by
    have hSub : B - conflicts = (B - (conflicts + 1)) + 1 := by omega
    rw [hSub, Nat.add_mul, Nat.one_mul]
  omega

theorem stepRank_initial_bound (B numVars : Nat) :
    stepRank B numVars 0 0 = B * (numVars + 1) + numVars := by simp [stepRank]

/-! ## Part 8: Concrete Zero-Trust Smoke Tests -/

private def p0 : Lit := ⟨0, true⟩
private def n0 : Lit := ⟨0, false⟩
private def cnfUnsat : CNF := [[p0], [n0]]
private def cnfSat : CNF := [[p0]]

theorem smoke_unsat_derivable : Derivable cnfUnsat [] := by
  have h1 : Derivable cnfUnsat [p0] := Derivable.base (by simp [cnfUnsat])
  have h2 : Derivable cnfUnsat [n0] := Derivable.base (by simp [cnfUnsat])
  have hRes : resolve [p0] [n0] p0 = [] := by decide
  rw [← hRes]
  exact Derivable.res p0 h1 h2

theorem smoke_unsat_sound : Unsatisfiable cnfUnsat := derivable_empty_unsat smoke_unsat_derivable
theorem smoke_sat_witness : evalCNF cnfSat (fun _ => true) = true := rfl
theorem smoke_zero_budget_unknown (policy : CdclPolicy) :
    (solveBounded policy cnfSat 0).1 = .unknown 0 := rfl

end ZedVerify.CdclBoundedTermination
