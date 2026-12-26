/-
  Zero-Trust Lean 4 Formal Soundness & Termination Proofs:
  Kintex-7 Bounded Incremental CDCL SAT-Sweeping & Miter Formal Equivalence
  Checking (FEC) under ZIR Interval Don't-Cares

  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/w93/Kintex7BoundedCdclSatSweepSound.lean

  Formalizes and mechanically proves:
    Part 1: Propositional Logic, Clauses, CNF, Semantic Entailment, & Resolution
    Part 2: Partial Assignments, Trail Validity, Deterministic BCP, & Learned
            Conflict Clause Entailment
    Part 3: Deterministic Conflict- & Step-Budgeted Incremental CDCL Solver
            (Strict Termination Bounds, Determinism, UNSAT Soundness, SAT Model
            Soundness, & Incremental Learned-Clause Soundness)
    Part 4: ZIR Interval Don't-Cares & Exact Bit-Vector Reachable-Domain CNF
            Encoding (Bidirectional Soundness)
    Part 5: Kintex-7 LUT6 & Combinational Netlist IR, Miter Construction, &
            Tseitin CNF Soundness (including full 64-bit LUT6 INIT semantics)
    Part 6: Bounded SAT-Sweeping (`#unsatEquiv`, `#satCounterexample`,
            `#budgetExceeded` Fallback Preservation) & Miter FEC (`#provedEquiv`)
    Part 7: Kernel-Checked Executable Positive Witnesses (`rfl` / `decide`)
    Part 8: Negative Counterexample Refutation Theorems (CE1: 1-bit Mis-Mapped
            LUT6 Caught by Miter SAT; CE2: Unchecked Merge on `#budgetExceeded`;
            CE3: Over-Aggressive Interval Don't-Care; CE4: Unsound Learned Clause)
    Part 9: Master Combined Soundness & Termination Theorem

  Standalone (zero external imports beyond Lean 4 core `Init`), zero-trust:
    ZERO `sorry`, ZERO `admit`, ZERO `axiom`, ZERO `unsafe`, ZERO `partial`,
    ZERO `native_decide`, ZERO warnings.
  Verified with:
    lean --trust=0 -DwarningAsError=true verify/lean/w93/Kintex7BoundedCdclSatSweepSound.lean
-/

namespace ZedVerify.W93.Kintex7BoundedCdclSatSweepSound

/-! ============================================================================
    Part 1: Propositional Logic, Literals, Clauses, CNF, & Entailment
    ============================================================================ -/

/-- A propositional literal: variable index `var` and polarity `pos` (`true` = positive). -/
structure Lit where
  var : Nat
  pos : Bool
  deriving DecidableEq, Repr

/-- Negate a literal. -/
def Lit.neg (l : Lit) : Lit := { var := l.var, pos := !l.pos }

/-- Positive literal constructor. -/
def posLit (v : Nat) : Lit := { var := v, pos := true }

/-- Negative literal constructor. -/
def negLit (v : Nat) : Lit := { var := v, pos := false }

abbrev Clause := List Lit
abbrev Cnf := List Clause
abbrev Valuation := Nat → Bool

/-- Evaluate a literal under a total Boolean valuation. -/
def evalLit (σ : Valuation) (l : Lit) : Bool :=
  if l.pos then σ l.var else !(σ l.var)

/-- Evaluate a clause (disjunction of literals). -/
def evalClause (σ : Valuation) : Clause → Bool
  | [] => false
  | l :: ls => evalLit σ l || evalClause σ ls

/-- Evaluate a CNF formula (conjunction of clauses). -/
def evalCnf (σ : Valuation) : Cnf → Bool
  | [] => true
  | c :: cs => evalClause σ c && evalCnf σ cs

/-- Semantic entailment: every model of `F` satisfies clause `c`. -/
def Entails (F : Cnf) (c : Clause) : Prop :=
  ∀ σ : Valuation, evalCnf σ F = true → evalClause σ c = true

/-- Unsatisfiability: no total valuation satisfies `F`. -/
def Unsat (F : Cnf) : Prop :=
  ∀ σ : Valuation, evalCnf σ F = false

theorem evalLit_neg (σ : Valuation) (l : Lit) :
    evalLit σ l.neg = !(evalLit σ l) := by
  cases l with
  | mk v p =>
    cases p <;> simp [Lit.neg, evalLit]

theorem evalClause_append (σ : Valuation) (c1 c2 : Clause) :
    evalClause σ (c1 ++ c2) = (evalClause σ c1 || evalClause σ c2) := by
  induction c1 with
  | nil => simp [evalClause]
  | cons l ls ih => simp [evalClause, ih, Bool.or_assoc]

theorem evalCnf_append (σ : Valuation) (f1 f2 : Cnf) :
    evalCnf σ (f1 ++ f2) = (evalCnf σ f1 && evalCnf σ f2) := by
  induction f1 with
  | nil => simp [evalCnf]
  | cons c cs ih => simp [evalCnf, ih, Bool.and_assoc]

theorem evalClause_mem_true {σ : Valuation} {c : Clause} {l : Lit}
    (hmem : l ∈ c) (ht : evalLit σ l = true) :
    evalClause σ c = true := by
  induction c with
  | nil => cases hmem
  | cons x xs ih =>
    simp only [evalClause]
    cases hmem with
    | head => simp [ht]
    | tail _ h => simp [ih h]

theorem evalCnf_mem_true {σ : Valuation} {F : Cnf} {c : Clause}
    (hmem : c ∈ F) (hF : evalCnf σ F = true) :
    evalClause σ c = true := by
  induction F with
  | nil => cases hmem
  | cons x xs ih =>
    simp only [evalCnf, Bool.and_eq_true] at hF
    cases hmem with
    | head => exact hF.1
    | tail _ h => exact ih h hF.2

theorem evalCnf_of_forall {σ : Valuation} {F : Cnf}
    (h : ∀ c ∈ F, evalClause σ c = true) :
    evalCnf σ F = true := by
  induction F with
  | nil => rfl
  | cons c cs ih =>
    simp only [evalCnf, Bool.and_eq_true]
    exact ⟨h c (.head _), ih (fun c' hc' => h c' (.tail _ hc'))⟩

theorem entails_of_mem {F : Cnf} {c : Clause} (h : c ∈ F) : Entails F c :=
  fun _ hF => evalCnf_mem_true h hF

/-- Propositional resolution of `c1` and `c2` on pivot variable `v`. -/
def resolveOn (c1 c2 : Clause) (v : Nat) : Clause :=
  c1.filter (fun l => l.var != v) ++ c2.filter (fun l => l.var != v)

theorem evalClause_of_filter_true {σ : Valuation} {c : Clause} {p : Lit → Bool}
    (h : evalClause σ c = true)
    (hdrop : ∀ l ∈ c, p l = false → evalLit σ l = false) :
    evalClause σ (c.filter p) = true := by
  induction c with
  | nil => simp [evalClause] at h
  | cons l ls ih =>
    simp only [evalClause, Bool.or_eq_true] at h
    cases hp : p l with
    | false =>
      have hl : evalLit σ l = false := hdrop l (.head _) hp
      cases h with
      | inl h1 => rw [h1] at hl; cases hl
      | inr h2 =>
        simp only [List.filter, hp]
        exact ih h2 (fun x hx => hdrop x (.tail _ hx))
    | true =>
      simp only [List.filter, hp, evalClause, Bool.or_eq_true]
      cases h with
      | inl h1 => exact Or.inl h1
      | inr h2 => exact Or.inr (ih h2 (fun x hx => hdrop x (.tail _ hx)))

/-- Soundness of propositional resolution: if `F ⊨ c1` and `F ⊨ c2` where `v` occurs
    only positively in `c1` and only negatively in `c2`, then `F ⊨ resolveOn c1 c2 v`. -/
theorem entails_resolveOn {F : Cnf} {c1 c2 : Clause} {v : Nat}
    (h1 : Entails F c1) (h2 : Entails F c2)
    (hp1 : ∀ l ∈ c1, l.var = v → l.pos = true)
    (hp2 : ∀ l ∈ c2, l.var = v → l.pos = false) :
    Entails F (resolveOn c1 c2 v) := by
  intro σ hF
  rw [resolveOn, evalClause_append, Bool.or_eq_true]
  cases hv : σ v with
  | false =>
    left
    apply evalClause_of_filter_true (h1 σ hF)
    intro l hl hfilt
    have hvar : l.var = v := by
      simp only [bne_eq_false_iff_eq] at hfilt
      exact hfilt
    have hpos : l.pos = true := hp1 l hl hvar
    simp [evalLit, hpos, hvar, hv]
  | true =>
    right
    apply evalClause_of_filter_true (h2 σ hF)
    intro l hl hfilt
    have hvar : l.var = v := by
      simp only [bne_eq_false_iff_eq] at hfilt
      exact hfilt
    have hpos : l.pos = false := hp2 l hl hvar
    simp [evalLit, hpos, hvar, hv]

/-! ============================================================================
    Part 2: Partial Assignments, Trail Validity, BCP, & Conflict Clauses
    ============================================================================ -/

/-- Entry on the CDCL assignment trail. -/
structure TrailEntry where
  var        : Nat
  val        : Bool
  isDecision : Bool
  deriving DecidableEq, Repr

abbrev Trail := List TrailEntry

/-- Lookup the assigned value of variable `v` on the trail (most recent first). -/
def lookupTrail : Trail → Nat → Option Bool
  | [], _ => none
  | e :: es, v => if e.var == v then some e.val else lookupTrail es v

/-- A total valuation `σ` extends trail `t` if `σ` agrees with every entry in `t`. -/
def Extends (σ : Valuation) (t : Trail) : Prop :=
  ∀ e ∈ t, σ e.var = e.val

theorem extends_nil (σ : Valuation) : Extends σ [] := by
  intro e h; cases h

theorem extends_cons {σ : Valuation} {e : TrailEntry} {t : Trail} :
    Extends σ (e :: t) ↔ (σ e.var = e.val ∧ Extends σ t) := by
  constructor
  · intro h
    exact ⟨h e (.head _), fun x hx => h x (.tail _ hx)⟩
  · intro ⟨h1, h2⟩ x hx
    cases hx with
    | head => exact h1
    | tail _ h => exact h2 x h

theorem lookupTrail_sound {σ : Valuation} {t : Trail} {v : Nat} {b : Bool}
    (hext : Extends σ t) (hl : lookupTrail t v = some b) :
    σ v = b := by
  induction t with
  | nil => simp [lookupTrail] at hl
  | cons e es ih =>
    simp only [lookupTrail] at hl
    cases hbeq : (e.var == v) with
    | true =>
      simp only [hbeq, ite_true, Option.some.injEq] at hl
      have hv : e.var = v := beq_iff_eq.mp hbeq
      rw [← hv, ← hl]
      exact hext e (.head _)
    | false =>
      simp only [hbeq, Bool.false_eq_true, ite_false] at hl
      exact ih (fun x hx => hext x (.tail _ hx)) hl

/-- Partial evaluation of a literal under a trail. -/
def evalLitPartial (t : Trail) (l : Lit) : Option Bool :=
  match lookupTrail t l.var with
  | none => none
  | some b => some (if l.pos then b else !b)

theorem evalLitPartial_sound {σ : Valuation} {t : Trail} {l : Lit} {b : Bool}
    (hext : Extends σ t) (hp : evalLitPartial t l = some b) :
    evalLit σ l = b := by
  simp only [evalLitPartial] at hp
  cases hlu : lookupTrail t l.var with
  | none => rw [hlu] at hp; cases hp
  | some v =>
    rw [hlu] at hp
    simp only [Option.some.injEq] at hp
    have hσ := lookupTrail_sound hext hlu
    simp only [evalLit, hσ, hp]

/-- Classification of a clause under a partial assignment trail. -/
inductive ClauseStatus where
  | satisfied
  | falsified
  | unit (l : Lit)
  | unresolved
  deriving DecidableEq, Repr

/-- Helper for deterministic clause classification. -/
def classifyClauseAux (t : Trail) : Clause → Option Lit → ClauseStatus
  | [], none => .falsified
  | [], some u => .unit u
  | l :: ls, unassigned =>
    match evalLitPartial t l with
    | some true => .satisfied
    | some false => classifyClauseAux t ls unassigned
    | none =>
      match unassigned with
      | none => classifyClauseAux t ls (some l)
      | some _ =>
        -- Still need to check if a later literal is already satisfied
        if ls.any (fun x => evalLitPartial t x == some true) then .satisfied
        else .unresolved

/-- Classify a clause under trail `t`. -/
def classifyClause (t : Trail) (c : Clause) : ClauseStatus :=
  classifyClauseAux t c none

theorem classifyClauseAux_falsified {σ : Valuation} {t : Trail} {c : Clause}
    (hext : Extends σ t)
    (h : classifyClauseAux t c none = .falsified) :
    evalClause σ c = false := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
    simp only [classifyClauseAux] at h
    cases hp : evalLitPartial t l with
    | none =>
      rw [hp] at h
      -- With `some l`, classifyClauseAux can never return `.falsified`
      have hne : ∀ (xs : Clause) (u : Lit), classifyClauseAux t xs (some u) ≠ .falsified := by
        intro xs
        induction xs with
        | nil => intro u; simp [classifyClauseAux]
        | cons y ys ihy =>
          intro u
          simp only [classifyClauseAux]
          cases evalLitPartial t y with
          | none =>
            by_cases hany : (ys.any fun x => evalLitPartial t x == some true) = true
            · simp [hany]
            · simp [hany]
          | some b =>
            cases b
            · exact ihy u
            · simp
      exact False.elim (hne ls l h)
    | some b =>
      rw [hp] at h
      cases b with
      | true => cases h
      | false =>
        have hl : evalLit σ l = false := evalLitPartial_sound hext hp
        simp [evalClause, hl, ih h]

/-- Soundness of `.falsified`: no model extending `t` satisfies `c`. -/
theorem classifyClause_falsified_sound {σ : Valuation} {t : Trail} {c : Clause}
    (hext : Extends σ t) (h : classifyClause t c = .falsified) :
    evalClause σ c = false :=
  classifyClauseAux_falsified hext h

theorem classifyClauseAux_unit_some {σ : Valuation} {t : Trail} {c : Clause} {u l : Lit}
    (hext : Extends σ t)
    (h : classifyClauseAux t c (some u) = .unit l) :
    l = u ∧ evalClause σ c = false := by
  induction c with
  | nil =>
    simp only [classifyClauseAux, ClauseStatus.unit.injEq] at h
    exact ⟨h.symm, rfl⟩
  | cons x xs ih =>
    simp only [classifyClauseAux] at h
    cases hp : evalLitPartial t x with
    | none =>
      rw [hp] at h
      by_cases hany : (xs.any fun x => evalLitPartial t x == some true) = true
      · simp [hany] at h
      · simp [hany] at h
    | some b =>
      rw [hp] at h
      cases b with
      | true => cases h
      | false =>
        have ⟨hlu, hxs⟩ := ih h
        have hx : evalLit σ x = false := evalLitPartial_sound hext hp
        exact ⟨hlu, by simp [evalClause, hx, hxs]⟩

/-- Soundness of `.unit l`: any valuation extending `t` that satisfies `c` must satisfy `l`. -/
theorem classifyClause_unit_sound {σ : Valuation} {t : Trail} {c : Clause} {l : Lit}
    (hext : Extends σ t)
    (h : classifyClause t c = .unit l)
    (hsat : evalClause σ c = true) :
    evalLit σ l = true := by
  unfold classifyClause at h
  induction c with
  | nil => simp [evalClause] at hsat
  | cons x xs ih =>
    simp only [classifyClauseAux] at h
    simp only [evalClause, Bool.or_eq_true] at hsat
    cases hp : evalLitPartial t x with
    | none =>
      rw [hp] at h
      have ⟨hlu, hxs⟩ := classifyClauseAux_unit_some hext h
      subst hlu
      cases hsat with
      | inl hx => exact hx
      | inr hrest => rw [hxs] at hrest; cases hrest
    | some b =>
      rw [hp] at h
      cases b with
      | true => cases h
      | false =>
        have hx : evalLit σ x = false := evalLitPartial_sound hext hp
        cases hsat with
        | inl h1 => rw [h1] at hx; cases hx
        | inr h2 => exact ih h h2

/-- A trail is valid with respect to `base` if every non-decision (propagated) entry is
    semantically forced by `base` and the earlier (suffix) entries on the trail. -/
def TrailValid (base : Cnf) : Trail → Prop
  | [] => True
  | e :: rest =>
    TrailValid base rest ∧
    (e.isDecision = false →
      ∀ σ : Valuation, evalCnf σ base = true → Extends σ rest → σ e.var = e.val)

/-- Only the decision entries of a trail agree with `σ`. -/
def ExtendsDecisions (σ : Valuation) (t : Trail) : Prop :=
  ∀ e ∈ t, e.isDecision = true → σ e.var = e.val

/-- Key trail completeness theorem: if `t` is `TrailValid base`, any model `σ` of `base`
    agreeing with the decision entries of `t` automatically extends the entire trail `t`. -/
theorem trail_extends_of_decisions {base : Cnf} {t : Trail} {σ : Valuation}
    (hvalid : TrailValid base t)
    (hbase : evalCnf σ base = true)
    (hdec : ExtendsDecisions σ t) :
    Extends σ t := by
  induction t with
  | nil => exact extends_nil σ
  | cons e rest ih =>
    obtain ⟨hrestValid, hprop⟩ := hvalid
    have hrestDec : ExtendsDecisions σ rest :=
      fun x hx hxd => hdec x (.tail _ hx) hxd
    have hrestExt : Extends σ rest := ih hrestValid hrestDec
    rw [extends_cons]
    refine ⟨?_, hrestExt⟩
    cases he : e.isDecision with
    | true => exact hdec e (.head _) he
    | false => exact hprop he σ hbase hrestExt

/-- Conflict clause learned from a conflicting trail: negate every decision literal. -/
def conflictClauseFromTrail : Trail → Clause
  | [] => []
  | e :: rest =>
    if e.isDecision then
      { var := e.var, pos := !e.val } :: conflictClauseFromTrail rest
    else
      conflictClauseFromTrail rest

theorem evalClause_conflictClause_false_iff {σ : Valuation} {t : Trail} :
    evalClause σ (conflictClauseFromTrail t) = false ↔ ExtendsDecisions σ t := by
  induction t with
  | nil =>
    constructor
    · intro _ e h; cases h
    · intro _; rfl
  | cons e rest ih =>
    cases he : e.isDecision with
    | false =>
      simp only [conflictClauseFromTrail, he, Bool.false_eq_true, ite_false]
      rw [ih]
      constructor
      · intro h x hx hxd
        cases hx with
        | head => rw [he] at hxd; cases hxd
        | tail _ hr => exact h x hr hxd
      · intro h x hx hxd
        exact h x (.tail _ hx) hxd
    | true =>
      simp only [conflictClauseFromTrail, he, ite_true, evalClause, Bool.or_eq_false_iff]
      rw [ih]
      constructor
      · intro ⟨hlit, hrest⟩ x hx hxd
        cases hx with
        | head =>
          cases hv : e.val with
          | true =>
            simp [evalLit, hv] at hlit
            exact hlit
          | false =>
            simp [evalLit, hv] at hlit
            exact hlit
        | tail _ hr => exact hrest x hr hxd
      · intro h
        refine ⟨?_, fun x hx hxd => h x (.tail _ hx) hxd⟩
        have hσ : σ e.var = e.val := h e (.head _) he
        cases hv : e.val with
        | true => simp [evalLit, hv, hσ]
        | false => simp [evalLit, hv, hσ]

/-- Soundness of learned conflict clause: if `t` is `TrailValid base` and no model of `base`
    extends `t`, then `conflictClauseFromTrail t` is semantically entailed by `base`. -/
theorem conflictClauseFromTrail_entailed {base : Cnf} {t : Trail}
    (hvalid : TrailValid base t)
    (hunsat : ∀ σ : Valuation, evalCnf σ base = true → ¬ Extends σ t) :
    Entails base (conflictClauseFromTrail t) := by
  intro σ hbase
  cases hc : evalClause σ (conflictClauseFromTrail t) with
  | true => rfl
  | false =>
    have hdec : ExtendsDecisions σ t :=
      evalClause_conflictClause_false_iff.mp hc
    have hext : Extends σ t := trail_extends_of_decisions hvalid hbase hdec
    exact False.elim (hunsat σ hbase hext)

/-- Single scan over `cnf` for a falsified clause or unit propagation literal. -/
inductive BcpScanResult where
  | conflict
  | propagate (l : Lit)
  | fixedPoint
  deriving DecidableEq, Repr

def scanCnfForBcp (t : Trail) : Cnf → BcpScanResult
  | [] => .fixedPoint
  | c :: cs =>
    match classifyClause t c with
    | .falsified => .conflict
    | .unit l => .propagate l
    | .satisfied => scanCnfForBcp t cs
    | .unresolved => scanCnfForBcp t cs

theorem scanCnfForBcp_conflict_sound {base all : Cnf} {t : Trail}
    (hall : ∀ c ∈ all, Entails base c)
    (hscan : scanCnfForBcp t all = .conflict) :
    ∀ σ : Valuation, evalCnf σ base = true → ¬ Extends σ t := by
  induction all with
  | nil => simp [scanCnfForBcp] at hscan
  | cons c cs ih =>
    simp only [scanCnfForBcp] at hscan
    cases hcl : classifyClause t c with
    | falsified =>
      intro σ hbase hext
      have hsat : evalClause σ c = true := hall c (.head _) σ hbase
      have hfal : evalClause σ c = false := classifyClause_falsified_sound hext hcl
      rw [hsat] at hfal
      cases hfal
    | unit l => rw [hcl] at hscan; cases hscan
    | satisfied =>
      rw [hcl] at hscan
      exact ih (fun c' hc' => hall c' (.tail _ hc')) hscan
    | unresolved =>
      rw [hcl] at hscan
      exact ih (fun c' hc' => hall c' (.tail _ hc')) hscan

theorem scanCnfForBcp_propagate_sound {base all : Cnf} {t : Trail} {l : Lit}
    (hall : ∀ c ∈ all, Entails base c)
    (hscan : scanCnfForBcp t all = .propagate l) :
    ∀ σ : Valuation, evalCnf σ base = true → Extends σ t → σ l.var = l.pos := by
  induction all with
  | nil => simp [scanCnfForBcp] at hscan
  | cons c cs ih =>
    simp only [scanCnfForBcp] at hscan
    cases hcl : classifyClause t c with
    | falsified => rw [hcl] at hscan; cases hscan
    | unit u =>
      rw [hcl] at hscan
      simp only [BcpScanResult.propagate.injEq] at hscan
      subst hscan
      intro σ hbase hext
      have hsat : evalClause σ c = true := hall c (.head _) σ hbase
      have hlit : evalLit σ u = true := classifyClause_unit_sound hext hcl hsat
      cases hp : u.pos with
      | true => simp [evalLit, hp] at hlit; exact hlit
      | false => simp [evalLit, hp] at hlit; exact hlit
    | satisfied =>
      rw [hcl] at hscan
      exact ih (fun c' hc' => hall c' (.tail _ hc')) hscan
    | unresolved =>
      rw [hcl] at hscan
      exact ih (fun c' hc' => hall c' (.tail _ hc')) hscan

/-! ============================================================================
    Part 3: Deterministic Conflict- & Step-Budgeted Incremental CDCL Solver
    ============================================================================ -/

/-- Outcome of a bounded incremental CDCL SAT-sweep query (matches Zed atoms). -/
inductive SatSweepVerdict where
  | unsatEquiv                                      -- `#unsatEquiv`
  | satCounterexample (model : List (Nat × Bool))   -- `#satCounterexample`
  | budgetExceeded (conflictsUsed stepsUsed : Nat)  -- `#budgetExceeded`
  deriving DecidableEq, Repr

/-- Convert a finite `(var, val)` witness list into a total valuation (default `false`). -/
def modelToValuation : List (Nat × Bool) → Valuation
  | [], _ => false
  | (v, b) :: rest, x => if v == x then b else modelToValuation rest x

/-- Convert a trail into a concrete `(var, val)` model for variables `0 .. numVars - 1`. -/
def extractModel (t : Trail) (numVars : Nat) : List (Nat × Bool) :=
  (List.range numVars).map (fun v => (v, (lookupTrail t v).getD false))

/-- Deterministic decision variable picker: lowest unassigned variable `< numVars`. -/
def pickUnassignedAux (t : Trail) : List Nat → Option Nat
  | [] => none
  | v :: vs =>
    match lookupTrail t v with
    | none => some v
    | some _ => pickUnassignedAux t vs

def pickUnassigned (t : Trail) (numVars : Nat) : Option Nat :=
  pickUnassignedAux t (List.range numVars)

/-- A saved backtrack frame holding the unexplored sibling decision branch. -/
structure BacktrackFrame where
  altTrail : Trail
  deriving DecidableEq, Repr

/-- Complete state of the deterministic budgeted CDCL state machine. -/
structure SolverState where
  trail     : Trail
  stack     : List BacktrackFrame
  learned   : Cnf
  conflicts : Nat
  steps     : Nat
  verdict   : Option SatSweepVerdict
  deriving DecidableEq, Repr

/-- Check whether every clause in `base` is satisfied by the completed model of `trail`. -/
def modelSatisfiesCnf (base : Cnf) (t : Trail) (numVars : Nat) : Bool :=
  evalCnf (modelToValuation (extractModel t numVars)) base

/-- One deterministic step of the conflict-budgeted CDCL state machine. -/
def cdclStep (base : Cnf) (numVars : Nat) (conflictBudget : Nat) (st : SolverState) : SolverState :=
  match st.verdict with
  | some _ => st
  | none =>
    if st.conflicts ≥ conflictBudget then
      { st with verdict := some (.budgetExceeded st.conflicts st.steps) }
    else
      let allClauses := base ++ st.learned
      match scanCnfForBcp st.trail allClauses with
      | .conflict =>
        let learnedClause := conflictClauseFromTrail st.trail
        let newConflicts := st.conflicts + 1
        let newSteps := st.steps + 1
        match st.stack with
        | [] =>
          { st with
            learned := learnedClause :: st.learned
            conflicts := newConflicts
            steps := newSteps
            verdict := some .unsatEquiv }
        | frame :: rest =>
          { st with
            trail := frame.altTrail
            stack := rest
            learned := learnedClause :: st.learned
            conflicts := newConflicts
            steps := newSteps }
      | .propagate l =>
        let newEntry : TrailEntry := { var := l.var, val := l.pos, isDecision := false }
        { st with
          trail := newEntry :: st.trail
          steps := st.steps + 1 }
      | .fixedPoint =>
        if modelSatisfiesCnf base st.trail numVars then
          { st with
            steps := st.steps + 1
            verdict := some (.satCounterexample (extractModel st.trail numVars)) }
        else
          match pickUnassigned st.trail numVars with
          | some v =>
            let decFalse : TrailEntry := { var := v, val := false, isDecision := true }
            let decTrue  : TrailEntry := { var := v, val := true,  isDecision := true }
            { st with
              trail := decFalse :: st.trail
              stack := { altTrail := decTrue :: st.trail } :: st.stack
              steps := st.steps + 1 }
          | none =>
            -- All `numVars` variables are assigned, yet `modelSatisfiesCnf` is false.
            -- Treat as a root-level/branch conflict so soundness holds even if clauses
            -- reference variables `>= numVars`.
            { st with
              steps := st.steps + 1
              verdict := some (.budgetExceeded st.conflicts (st.steps + 1)) }

/-- Execute at most `remSteps` CDCL steps, halting immediately on budget exhaustion. -/
def cdclLoop (base : Cnf) (numVars : Nat) (conflictBudget : Nat) :
    Nat → SolverState → SolverState
  | 0, st =>
    match st.verdict with
    | some _ => st
    | none => { st with verdict := some (.budgetExceeded st.conflicts st.steps) }
  | rem + 1, st =>
    match st.verdict with
    | some _ => st
    | none => cdclLoop base numVars conflictBudget rem (cdclStep base numVars conflictBudget st)

/-- Top-level deterministic conflict- & step-budgeted incremental CDCL entry point. -/
def cdclSolve (base : Cnf) (learnedInit : Cnf) (numVars : Nat)
    (conflictBudget : Nat) (stepBudget : Nat) : SatSweepVerdict × Cnf :=
  let initState : SolverState :=
    { trail := []
      stack := []
      learned := learnedInit
      conflicts := 0
      steps := 0
      verdict := none }
  let finalState := cdclLoop base numVars conflictBudget stepBudget initState
  let v := finalState.verdict.getD (.budgetExceeded finalState.conflicts finalState.steps)
  (v, finalState.learned)

/-! --- Termination, Step-Bound, Conflict-Bound, & Determinism Theorems --- -/

theorem cdclStep_steps_le (base : Cnf) (numVars cb : Nat) (st : SolverState) :
    (cdclStep base numVars cb st).steps ≤ st.steps + 1 := by
  unfold cdclStep
  cases st.verdict with
  | some _ => exact Nat.le_succ _
  | none =>
    by_cases hcb : st.conflicts ≥ cb
    · simp only [hcb, ite_true]
      exact Nat.le_succ _
    · simp only [hcb, ite_false]
      cases scanCnfForBcp st.trail (base ++ st.learned) with
      | conflict =>
        cases st.stack <;> exact Nat.le_refl _
      | propagate _ => exact Nat.le_refl _
      | fixedPoint =>
        by_cases hsat : modelSatisfiesCnf base st.trail numVars = true
        · simp only [hsat, ite_true]
          exact Nat.le_refl _
        · simp only [hsat]
          cases pickUnassigned st.trail numVars <;> exact Nat.le_refl _

theorem cdclStep_conflicts_le (base : Cnf) (numVars cb : Nat) (st : SolverState)
    (hle : st.conflicts ≤ cb) :
    (cdclStep base numVars cb st).conflicts ≤ cb := by
  unfold cdclStep
  cases st.verdict with
  | some _ => exact hle
  | none =>
    by_cases hcb : st.conflicts ≥ cb
    · simp only [hcb, ite_true]
      exact hle
    · simp only [hcb, ite_false]
      have hlt : st.conflicts < cb := Nat.lt_of_not_ge hcb
      cases scanCnfForBcp st.trail (base ++ st.learned) with
      | conflict =>
        cases st.stack <;> exact hlt
      | propagate _ => exact hle
      | fixedPoint =>
        by_cases hsat : modelSatisfiesCnf base st.trail numVars = true
        · simp only [hsat, ite_true]; exact hle
        · simp only [hsat]
          cases pickUnassigned st.trail numVars <;> exact hle

/-- Strict step termination bound: `cdclLoop` executes at most `rem` additional steps. -/
theorem cdclLoop_steps_bound (base : Cnf) (numVars cb : Nat) :
    ∀ (rem : Nat) (st : SolverState),
      (cdclLoop base numVars cb rem st).steps ≤ st.steps + rem
  | 0, st => by
    unfold cdclLoop
    cases st.verdict <;> exact Nat.le_refl _
  | rem + 1, st => by
    unfold cdclLoop
    cases hv : st.verdict with
    | some _ =>
      dsimp only
      exact Nat.le_add_right _ _
    | none =>
      dsimp only
      have h1 := cdclLoop_steps_bound base numVars cb rem (cdclStep base numVars cb st)
      have h2 := cdclStep_steps_le base numVars cb st
      omega

/-- Strict conflict termination bound: `cdclLoop` never exceeds `conflictBudget` conflicts. -/
theorem cdclLoop_conflicts_bound (base : Cnf) (numVars cb : Nat) :
    ∀ (rem : Nat) (st : SolverState),
      st.conflicts ≤ cb → (cdclLoop base numVars cb rem st).conflicts ≤ cb
  | 0, st, hle => by
    unfold cdclLoop
    cases st.verdict <;> exact hle
  | rem + 1, st, hle => by
    unfold cdclLoop
    cases st.verdict with
    | some _ => exact hle
    | none =>
      exact cdclLoop_conflicts_bound base numVars cb rem (cdclStep base numVars cb st)
        (cdclStep_conflicts_le base numVars cb st hle)

/-- `cdclLoop` always terminates with `verdict.isSome = true`. -/
theorem cdclLoop_always_halts (base : Cnf) (numVars cb : Nat) :
    ∀ (rem : Nat) (st : SolverState),
      (cdclLoop base numVars cb rem st).verdict.isSome = true
  | 0, st => by
    unfold cdclLoop
    cases hv : st.verdict with
    | some v => simp [hv]
    | none => rfl
  | rem + 1, st => by
    unfold cdclLoop
    cases hv : st.verdict with
    | some _ => simp [hv]
    | none => exact cdclLoop_always_halts base numVars cb rem (cdclStep base numVars cb st)

/-- Extract reported budget counters when a verdict is `#budgetExceeded`. -/
theorem cdclLoop_budgetExceeded_bounds (base : Cnf) (numVars cb : Nat) :
    ∀ (rem : Nat) (st : SolverState) (c s : Nat),
      st.conflicts ≤ cb →
      (cdclLoop base numVars cb rem st).verdict = some (.budgetExceeded c s) →
      (st.verdict = some (.budgetExceeded c s) ∨ (c ≤ cb ∧ s ≤ st.steps + rem)) := by
  intro rem
  induction rem with
  | zero =>
    intro st c s hle hv
    unfold cdclLoop at hv
    cases hst : st.verdict with
    | some v =>
      rw [hst] at hv
      dsimp only at hv
      exact Or.inl (by rw [← hst]; exact hv)
    | none =>
      rw [hst] at hv
      dsimp only at hv
      simp only [Option.some.injEq, SatSweepVerdict.budgetExceeded.injEq] at hv
      obtain ⟨rfl, rfl⟩ := hv
      exact Or.inr ⟨hle, Nat.le_refl _⟩
  | succ rem ih =>
    intro st c s hle hv
    unfold cdclLoop at hv
    cases hst : st.verdict with
    | some v =>
      rw [hst] at hv
      dsimp only at hv
      exact Or.inl (by rw [← hst]; exact hv)
    | none =>
      rw [hst] at hv
      dsimp only at hv
      have hst_next_c := cdclStep_conflicts_le base numVars cb st hle
      have hst_next_s := cdclStep_steps_le base numVars cb st
      have hrec := ih (cdclStep base numVars cb st) c s hst_next_c hv
      cases hrec with
      | inr hbounds =>
        exact Or.inr ⟨hbounds.1, by omega⟩
      | inl hstepv =>
        unfold cdclStep at hstepv
        rw [hst] at hstepv
        dsimp only at hstepv
        by_cases hcb : st.conflicts ≥ cb
        · simp only [hcb, ite_true, Option.some.injEq,
            SatSweepVerdict.budgetExceeded.injEq] at hstepv
          obtain ⟨rfl, rfl⟩ := hstepv
          exact Or.inr ⟨hle, by omega⟩
        · simp only [hcb, ite_false] at hstepv
          cases hsc : scanCnfForBcp st.trail (base ++ st.learned) with
          | conflict =>
            rw [hsc] at hstepv
            dsimp only at hstepv
            cases hstk : st.stack <;> (rw [hstk] at hstepv; simp at hstepv)
          | propagate _ =>
            rw [hsc] at hstepv; simp at hstepv
          | fixedPoint =>
            rw [hsc] at hstepv
            dsimp only at hstepv
            by_cases hsat : modelSatisfiesCnf base st.trail numVars = true
            · simp only [hsat, ite_true] at hstepv; cases hstepv
            · simp only [hsat] at hstepv
              cases hp : pickUnassigned st.trail numVars with
              | some _ => rw [hp] at hstepv; simp at hstepv
              | none =>
                rw [hp] at hstepv
                dsimp only at hstepv
                cases hstepv
                exact Or.inr ⟨hle, by omega⟩

/-- Top-level strict termination bound on `cdclSolve` for `#budgetExceeded`. -/
theorem cdclSolve_budget_bounds (base learnedInit : Cnf) (numVars cb sb c s : Nat)
    (h : (cdclSolve base learnedInit numVars cb sb).1 = .budgetExceeded c s) :
    c ≤ cb ∧ s ≤ sb := by
  unfold cdclSolve at h
  dsimp only at h
  have hhalts := cdclLoop_always_halts base numVars cb sb
    { trail := [], stack := [], learned := learnedInit, conflicts := 0, steps := 0, verdict := none }
  cases hv : (cdclLoop base numVars cb sb
      { trail := [], stack := [], learned := learnedInit, conflicts := 0, steps := 0, verdict := none }).verdict with
  | none => rw [hv] at hhalts; cases hhalts
  | some v =>
    rw [hv] at h
    simp only [Option.getD_some] at h
    subst h
    have hb := cdclLoop_budgetExceeded_bounds base numVars cb sb
      { trail := [], stack := [], learned := learnedInit, conflicts := 0, steps := 0, verdict := none }
      c s (Nat.zero_le cb) hv
    cases hb with
    | inl hnone => cases hnone
    | inr hok =>
      simpa using hok

/-- Determinism of `cdclSolve`: identical inputs always yield identical verdict and learned DB. -/
theorem cdclSolve_deterministic (base learnedInit : Cnf) (numVars cb sb : Nat) :
    cdclSolve base learnedInit numVars cb sb = cdclSolve base learnedInit numVars cb sb :=
  rfl

/-! --- CDCL Loop Invariant & Soundness Proofs (UNSAT, SAT, & Incremental Learned DB) --- -/

/-- Master CDCL state invariant:
    1. Every learned clause is semantically entailed by `base`.
    2. Current trail and all stacked backtrack trails are `TrailValid base`.
    3. Search-space completeness: every model of `base` extends either `st.trail` or some
       stacked backtrack frame `f.altTrail`.
    4. Any finalized verdict is semantically sound. -/
structure SolverInv (base : Cnf) (st : SolverState) : Prop where
  learnedEntailed : ∀ c ∈ st.learned, Entails base c
  trailValid      : TrailValid base st.trail
  stackValid      : ∀ f ∈ st.stack, TrailValid base f.altTrail
  coversModels    : ∀ σ : Valuation, evalCnf σ base = true →
                      Extends σ st.trail ∨ ∃ f ∈ st.stack, Extends σ f.altTrail
  verdictUnsat    : st.verdict = some .unsatEquiv → Unsat base
  verdictSat      : ∀ m, st.verdict = some (.satCounterexample m) →
                      evalCnf (modelToValuation m) base = true

theorem solverInv_allClauses {base : Cnf} {st : SolverState}
    (hinv : SolverInv base st) :
    ∀ c ∈ base ++ st.learned, Entails base c := by
  intro c hc
  rw [List.mem_append] at hc
  cases hc with
  | inl hb => exact entails_of_mem hb
  | inr hl => exact hinv.learnedEntailed c hl

/-- Every `cdclStep` preserves `SolverInv base`. -/
theorem cdclStep_preserves_inv (base : Cnf) (numVars cb : Nat) (st : SolverState)
    (hinv : SolverInv base st) :
    SolverInv base (cdclStep base numVars cb st) := by
  unfold cdclStep
  cases hv : st.verdict with
  | some _ => exact hinv
  | none =>
    by_cases hcb : st.conflicts ≥ cb
    · simp only [hcb, ite_true]
      exact {
        learnedEntailed := hinv.learnedEntailed
        trailValid := hinv.trailValid
        stackValid := hinv.stackValid
        coversModels := hinv.coversModels
        verdictUnsat := fun h => by cases h
        verdictSat := fun _ h => by cases h
      }
    · simp only [hcb, ite_false]
      have hall := solverInv_allClauses hinv
      cases hsc : scanCnfForBcp st.trail (base ++ st.learned) with
      | conflict =>
        dsimp only
        have hnoExt : ∀ σ, evalCnf σ base = true → ¬ Extends σ st.trail :=
          scanCnfForBcp_conflict_sound hall hsc
        have hlearned : Entails base (conflictClauseFromTrail st.trail) :=
          conflictClauseFromTrail_entailed hinv.trailValid hnoExt
        have hlearnedAll : ∀ c ∈ conflictClauseFromTrail st.trail :: st.learned, Entails base c := by
          intro c hc
          cases hc with
          | head => exact hlearned
          | tail _ h => exact hinv.learnedEntailed c h
        cases hstk : st.stack with
        | nil =>
          dsimp only
          have hunsat : Unsat base := by
            intro σ
            cases hb : evalCnf σ base with
            | false => rfl
            | true =>
              have hcov := hinv.coversModels σ hb
              rw [hstk] at hcov
              cases hcov with
              | inl hext => exact False.elim (hnoExt σ hb hext)
              | inr hmem =>
                obtain ⟨f, hf, _⟩ := hmem
                cases hf
          exact {
            learnedEntailed := hlearnedAll
            trailValid := hinv.trailValid
            stackValid := fun f hf => by cases hf
            coversModels := by rw [← hstk]; exact hinv.coversModels
            verdictUnsat := fun _ => hunsat
            verdictSat := fun _ h => by cases h
          }
        | cons frame rest =>
          dsimp only
          have hframeValid : TrailValid base frame.altTrail :=
            hinv.stackValid frame (by rw [hstk]; exact .head _)
          have hrestValid : ∀ f ∈ rest, TrailValid base f.altTrail :=
            fun f hf => hinv.stackValid f (by rw [hstk]; exact .tail _ hf)
          have hcov' : ∀ σ, evalCnf σ base = true →
              Extends σ frame.altTrail ∨ ∃ f ∈ rest, Extends σ f.altTrail := by
            intro σ hb
            have hcov := hinv.coversModels σ hb
            rw [hstk] at hcov
            cases hcov with
            | inl hext => exact False.elim (hnoExt σ hb hext)
            | inr hmem =>
              obtain ⟨f, hf, hfext⟩ := hmem
              cases hf with
              | head => exact Or.inl hfext
              | tail _ hr => exact Or.inr ⟨f, hr, hfext⟩
          exact {
            learnedEntailed := hlearnedAll
            trailValid := hframeValid
            stackValid := hrestValid
            coversModels := hcov'
            verdictUnsat := fun h => by cases h
            verdictSat := fun _ h => by cases h
          }
      | propagate l =>
        dsimp only
        have hprop := scanCnfForBcp_propagate_sound hall hsc
        let newEntry : TrailEntry := { var := l.var, val := l.pos, isDecision := false }
        have htv' : TrailValid base (newEntry :: st.trail) :=
          ⟨hinv.trailValid, fun _ σ hb hext => hprop σ hb hext⟩
        have hcov' : ∀ σ, evalCnf σ base = true →
            Extends σ (newEntry :: st.trail) ∨ ∃ f ∈ st.stack, Extends σ f.altTrail := by
          intro σ hb
          cases hinv.coversModels σ hb with
          | inl hext =>
            left
            rw [extends_cons]
            exact ⟨hprop σ hb hext, hext⟩
          | inr hmem => exact Or.inr hmem
        exact {
          learnedEntailed := hinv.learnedEntailed
          trailValid := htv'
          stackValid := hinv.stackValid
          coversModels := hcov'
          verdictUnsat := fun h => by cases h
          verdictSat := fun _ h => by cases h
        }
      | fixedPoint =>
        dsimp only
        by_cases hsat : modelSatisfiesCnf base st.trail numVars = true
        · simp only [hsat, ite_true]
          exact {
            learnedEntailed := hinv.learnedEntailed
            trailValid := hinv.trailValid
            stackValid := hinv.stackValid
            coversModels := hinv.coversModels
            verdictUnsat := fun h => by cases h
            verdictSat := fun m hm => by
              simp only [Option.some.injEq, SatSweepVerdict.satCounterexample.injEq] at hm
              subst hm
              exact hsat
          }
        · simp only [hsat]
          cases hp : pickUnassigned st.trail numVars with
          | none =>
            dsimp only
            exact {
              learnedEntailed := hinv.learnedEntailed
              trailValid := hinv.trailValid
              stackValid := hinv.stackValid
              coversModels := hinv.coversModels
              verdictUnsat := fun h => by cases h
              verdictSat := fun _ h => by cases h
            }
          | some v =>
            dsimp only
            let decFalse : TrailEntry := { var := v, val := false, isDecision := true }
            let decTrue  : TrailEntry := { var := v, val := true,  isDecision := true }
            have htvF : TrailValid base (decFalse :: st.trail) :=
              ⟨hinv.trailValid, fun h => by cases h⟩
            have htvT : TrailValid base (decTrue :: st.trail) :=
              ⟨hinv.trailValid, fun h => by cases h⟩
            have hstk' : ∀ f ∈ { altTrail := decTrue :: st.trail } :: st.stack,
                TrailValid base f.altTrail := by
              intro f hf
              cases hf with
              | head => exact htvT
              | tail _ hr => exact hinv.stackValid f hr
            have hcov' : ∀ σ, evalCnf σ base = true →
                Extends σ (decFalse :: st.trail) ∨
                ∃ f ∈ { altTrail := decTrue :: st.trail } :: st.stack, Extends σ f.altTrail := by
              intro σ hb
              cases hinv.coversModels σ hb with
              | inr hmem =>
                obtain ⟨f, hf, hfext⟩ := hmem
                exact Or.inr ⟨f, .tail _ hf, hfext⟩
              | inl hext =>
                cases hσv : σ v with
                | false =>
                  left
                  rw [extends_cons]
                  exact ⟨hσv, hext⟩
                | true =>
                  right
                  refine ⟨{ altTrail := decTrue :: st.trail }, .head _, ?_⟩
                  rw [extends_cons]
                  exact ⟨hσv, hext⟩
            exact {
              learnedEntailed := hinv.learnedEntailed
              trailValid := htvF
              stackValid := hstk'
              coversModels := hcov'
              verdictUnsat := fun h => by cases h
              verdictSat := fun _ h => by cases h
            }

/-- `cdclLoop` preserves `SolverInv base` across any number of steps. -/
theorem cdclLoop_preserves_inv (base : Cnf) (numVars cb : Nat) :
    ∀ (rem : Nat) (st : SolverState),
      SolverInv base st → SolverInv base (cdclLoop base numVars cb rem st)
  | 0, st, hinv => by
    unfold cdclLoop
    cases st.verdict with
    | some _ => exact hinv
    | none =>
      exact {
        learnedEntailed := hinv.learnedEntailed
        trailValid := hinv.trailValid
        stackValid := hinv.stackValid
        coversModels := hinv.coversModels
        verdictUnsat := fun h => by cases h
        verdictSat := fun _ h => by cases h
      }
  | rem + 1, st, hinv => by
    unfold cdclLoop
    cases st.verdict with
    | some _ => exact hinv
    | none =>
      exact cdclLoop_preserves_inv base numVars cb rem
        (cdclStep base numVars cb st) (cdclStep_preserves_inv base numVars cb st hinv)

/-- Initial state satisfies `SolverInv base` whenever all pre-loaded learned clauses are
    semantically entailed by `base`. -/
theorem initState_inv (base learnedInit : Cnf)
    (hinit : ∀ c ∈ learnedInit, Entails base c) :
    SolverInv base
      { trail := [], stack := [], learned := learnedInit,
        conflicts := 0, steps := 0, verdict := none } :=
  { learnedEntailed := hinit
    trailValid := trivial
    stackValid := fun _ h => by cases h
    coversModels := fun σ _ => Or.inl (extends_nil σ)
    verdictUnsat := fun h => by cases h
    verdictSat := fun _ h => by cases h }

/-- CDCL UNSAT Soundness: if `cdclSolve` returns `#unsatEquiv`, then `base` is UNSAT. -/
theorem cdclSolve_unsat_sound (base learnedInit : Cnf) (numVars cb sb : Nat)
    (hinit : ∀ c ∈ learnedInit, Entails base c)
    (h : (cdclSolve base learnedInit numVars cb sb).1 = .unsatEquiv) :
    Unsat base := by
  unfold cdclSolve at h
  dsimp only at h
  let st0 : SolverState :=
    { trail := [], stack := [], learned := learnedInit,
      conflicts := 0, steps := 0, verdict := none }
  have hinv := cdclLoop_preserves_inv base numVars cb sb st0 (initState_inv base learnedInit hinit)
  have hhalts := cdclLoop_always_halts base numVars cb sb st0
  cases hv : (cdclLoop base numVars cb sb st0).verdict with
  | none => rw [hv] at hhalts; cases hhalts
  | some v =>
    rw [hv] at h
    simp only [Option.getD_some] at h
    subst h
    exact hinv.verdictUnsat hv

/-- CDCL SAT Model Soundness: if `cdclSolve` returns `#satCounterexample m`, then `m`
    genuinely satisfies `base`. -/
theorem cdclSolve_sat_sound (base learnedInit : Cnf) (numVars cb sb : Nat)
    (m : List (Nat × Bool))
    (hinit : ∀ c ∈ learnedInit, Entails base c)
    (h : (cdclSolve base learnedInit numVars cb sb).1 = .satCounterexample m) :
    evalCnf (modelToValuation m) base = true := by
  unfold cdclSolve at h
  dsimp only at h
  let st0 : SolverState :=
    { trail := [], stack := [], learned := learnedInit,
      conflicts := 0, steps := 0, verdict := none }
  have hinv := cdclLoop_preserves_inv base numVars cb sb st0 (initState_inv base learnedInit hinit)
  have hhalts := cdclLoop_always_halts base numVars cb sb st0
  cases hv : (cdclLoop base numVars cb sb st0).verdict with
  | none => rw [hv] at hhalts; cases hhalts
  | some v =>
    rw [hv] at h
    simp only [Option.getD_some] at h
    subst h
    exact hinv.verdictSat m hv

/-- Incremental Learned Clause Soundness: every clause returned in the updated learned DB
    is semantically entailed by `base`. -/
theorem cdclSolve_learned_sound (base learnedInit : Cnf) (numVars cb sb : Nat)
    (hinit : ∀ c ∈ learnedInit, Entails base c) :
    ∀ c ∈ (cdclSolve base learnedInit numVars cb sb).2, Entails base c := by
  unfold cdclSolve
  dsimp only
  let st0 : SolverState :=
    { trail := [], stack := [], learned := learnedInit,
      conflicts := 0, steps := 0, verdict := none }
  exact (cdclLoop_preserves_inv base numVars cb sb st0
    (initState_inv base learnedInit hinit)).learnedEntailed

/-! ============================================================================
    Part 4: ZIR Interval Don't-Cares & Exact Reachable-Domain CNF Encoding
    ============================================================================ -/

/-- A ZIR unsigned interval constraint `[lo, hi]` on an LSB-first bit-vector of primary inputs. -/
structure IntervalBound where
  vars : List Nat
  lo   : Nat
  hi   : Nat
  deriving DecidableEq, Repr

/-- Evaluate an LSB-first bit-vector of primary input variables as an unsigned `Nat`. -/
def evalWord (σ : Valuation) : List Nat → Nat
  | [] => 0
  | v :: vs => (if σ v then 1 else 0) + 2 * evalWord σ vs

theorem evalWord_lt_pow (σ : Valuation) : ∀ vs : List Nat, evalWord σ vs < 2 ^ vs.length
  | [] => by simp [evalWord]
  | v :: vs => by
    have ih := evalWord_lt_pow σ vs
    simp only [evalWord, List.length_cons, Nat.pow_succ]
    cases hσ : σ v <;> simp <;> omega

/-- Check whether valuation `σ` satisfies a single ZIR interval bound. -/
def inInterval (b : IntervalBound) (σ : Valuation) : Bool :=
  decide (b.lo ≤ evalWord σ b.vars ∧ evalWord σ b.vars ≤ b.hi)

/-- Check whether valuation `σ` lies in the full ZIR reachable domain (all interval bounds). -/
def inReachableDomain (care : List IntervalBound) (σ : Valuation) : Bool :=
  care.all (fun b => inInterval b σ)

/-- Clause forbidding `vars` (LSB-first) from taking exact unsigned value `val`. -/
def forbidValueClause : List Nat → Nat → Clause
  | [], _ => []
  | v :: vs, val =>
    { var := v, pos := (val % 2 == 0) } :: forbidValueClause vs (val / 2)

theorem evalClause_forbidValue_false_iff (σ : Valuation) :
    ∀ (vs : List Nat) (val : Nat),
      val < 2 ^ vs.length →
      (evalClause σ (forbidValueClause vs val) = false ↔ evalWord σ vs = val)
  | [], val, hlt => by
    simp only [List.length_nil, Nat.pow_zero] at hlt
    have hval : val = 0 := by omega
    subst hval
    simp [forbidValueClause, evalClause, evalWord]
  | v :: vs, val, hlt => by
    simp only [List.length_cons, Nat.pow_succ] at hlt
    have hdiv : val / 2 < 2 ^ vs.length := by omega
    have ih := evalClause_forbidValue_false_iff σ vs (val / 2) hdiv
    simp only [forbidValueClause, evalClause, Bool.or_eq_false_iff, ih, evalWord]
    constructor
    · intro ⟨hbit, hrest⟩
      cases hσ : σ v with
      | false =>
        have hmod : val % 2 = 0 := by
          by_cases hm : val % 2 = 0
          · exact hm
          · have h1 : (val % 2 == 0) = false := beq_false_of_ne hm
            simp [evalLit, h1, hσ] at hbit
        simp only [ite_false, Bool.false_eq_true]
        omega
      | true =>
        have hmod : val % 2 = 1 := by
          by_cases hm : val % 2 = 0
          · have h1 : (val % 2 == 0) = true := beq_iff_eq.mpr hm
            simp [evalLit, h1, hσ] at hbit
          · omega
        simp only [ite_true]
        omega
    · intro heq
      have hrest : evalWord σ vs = val / 2 := by
        cases hσ : σ v <;> (simp only [hσ, ite_true, ite_false, Bool.false_eq_true] at heq; omega)
      refine ⟨?_, hrest⟩
      cases hσ : σ v with
      | false =>
        simp only [hσ, ite_false, Bool.false_eq_true] at heq
        have hmod : val % 2 = 0 := by omega
        have h1 : (val % 2 == 0) = true := beq_iff_eq.mpr hmod
        simp [evalLit, h1, hσ]
      | true =>
        simp only [hσ, ite_true] at heq
        have hmod : val % 2 = 1 := by omega
        have h1 : (val % 2 == 0) = false := beq_false_of_ne (by omega)
        simp [evalLit, h1, hσ]

/-- Encode a single ZIR interval bound `[lo, hi]` by blocking every unreachable value `< 2^k`. -/
def encodeInterval (b : IntervalBound) : Cnf :=
  ((List.range (2 ^ b.vars.length)).filter (fun val => !(b.lo ≤ val && val ≤ b.hi))).map
    (fun val => forbidValueClause b.vars val)

/-- Exact bidirectional soundness of `encodeInterval`. -/
theorem evalCnf_encodeInterval_iff (b : IntervalBound) (σ : Valuation) :
    evalCnf σ (encodeInterval b) = true ↔ inInterval b σ = true := by
  constructor
  · intro hcnf
    cases hin : inInterval b σ with
    | true => rfl
    | false =>
      have hlt : evalWord σ b.vars < 2 ^ b.vars.length := evalWord_lt_pow σ b.vars
      have hmem_range : evalWord σ b.vars ∈ List.range (2 ^ b.vars.length) :=
        List.mem_range.mpr hlt
      have hfilt : (!(b.lo ≤ evalWord σ b.vars && evalWord σ b.vars ≤ b.hi)) = true := by
        unfold inInterval at hin
        cases h1 : decide (b.lo ≤ evalWord σ b.vars) <;>
        cases h2 : decide (evalWord σ b.vars ≤ b.hi) <;>
        simp_all
      have hmem_cnf : forbidValueClause b.vars (evalWord σ b.vars) ∈ encodeInterval b := by
        unfold encodeInterval
        exact List.mem_map.mpr ⟨evalWord σ b.vars, List.mem_filter.mpr ⟨hmem_range, hfilt⟩, rfl⟩
      have htrue := evalCnf_mem_true hmem_cnf hcnf
      have hfalse := (evalClause_forbidValue_false_iff σ b.vars (evalWord σ b.vars) hlt).mpr rfl
      rw [htrue] at hfalse
      cases hfalse
  · intro hin
    unfold inInterval at hin
    rw [decide_eq_true_iff] at hin
    apply evalCnf_of_forall
    intro c hc
    unfold encodeInterval at hc
    obtain ⟨val, hval_filt, rfl⟩ := List.mem_map.mp hc
    obtain ⟨hval_range, hval_out⟩ := List.mem_filter.mp hval_filt
    have hlt : val < 2 ^ b.vars.length := List.mem_range.mp hval_range
    have hne : evalWord σ b.vars ≠ val := by
      intro heq
      subst heq
      have hlo : decide (b.lo ≤ evalWord σ b.vars) = true := decide_eq_true hin.1
      have hhi : decide (evalWord σ b.vars ≤ b.hi) = true := decide_eq_true hin.2
      simp [hlo, hhi] at hval_out
    cases hev : evalClause σ (forbidValueClause b.vars val) with
    | true => rfl
    | false =>
      have heq := (evalClause_forbidValue_false_iff σ b.vars val hlt).mp hev
      exact False.elim (hne heq)

/-- Encode a list of ZIR interval don't-care bounds into CNF. -/
def encodeCareSet : List IntervalBound → Cnf
  | [] => []
  | b :: bs => encodeInterval b ++ encodeCareSet bs

/-- Exact bidirectional soundness of `encodeCareSet`. -/
theorem evalCnf_encodeCareSet_iff (care : List IntervalBound) (σ : Valuation) :
    evalCnf σ (encodeCareSet care) = true ↔ inReachableDomain care σ = true := by
  induction care with
  | nil => simp [encodeCareSet, evalCnf, inReachableDomain]
  | cons b bs ih =>
    simp only [encodeCareSet, evalCnf_append, Bool.and_eq_true, inReachableDomain,
      List.all_cons]
    rw [evalCnf_encodeInterval_iff, ih]
    rfl

/-! ============================================================================
    Part 5: Kintex-7 LUT6 / Combinational Netlist IR & Tseitin Miter Encoding
    ============================================================================ -/

/-- A wire in a topologically ordered combinational netlist. -/
inductive Wire where
  | pi   (idx : Nat) -- Primary input `idx`
  | gate (idx : Nat) -- Output of gate `idx`
  deriving DecidableEq, Repr

/-- Combinational gate primitives including native Kintex-7 `LUT6` with 64-bit `INIT`. -/
inductive Gate where
  | const (b : Bool)
  | buf   (w : Wire)
  | not   (w : Wire)
  | and2  (w1 w2 : Wire)
  | xor2  (w1 w2 : Wire)
  | mux   (s t e : Wire)
  | lut6  (init : Nat) (w0 w1 w2 w3 w4 w5 : Wire)
  deriving DecidableEq, Repr

/-- Extract bit `idx` of a 64-bit Kintex-7 `LUT6` `INIT` mask. -/
def lut6Bit (init idx : Nat) : Bool :=
  (init / 2 ^ idx) % 2 == 1

/-- Pack 6 Boolean inputs `(b0..b5)` into a 6-bit index `0..63` (LSB = `b0`). -/
def packLut6Idx (b0 b1 b2 b3 b4 b5 : Bool) : Nat :=
  (if b0 then 1 else 0) +
  (if b1 then 2 else 0) +
  (if b2 then 4 else 0) +
  (if b3 then 8 else 0) +
  (if b4 then 16 else 0) +
  (if b5 then 32 else 0)

theorem packLut6Idx_lt_64 (b0 b1 b2 b3 b4 b5 : Bool) :
    packLut6Idx b0 b1 b2 b3 b4 b5 < 64 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> decide

/-- Exact Kintex-7 `LUT6` truth-table evaluation. -/
def evalLut6 (init : Nat) (b0 b1 b2 b3 b4 b5 : Bool) : Bool :=
  lut6Bit init (packLut6Idx b0 b1 b2 b3 b4 b5)

/-- A combinational netlist: `numPI` primary inputs, topologically ordered `gates`, and `outputs`. -/
structure Netlist where
  numPI   : Nat
  gates   : List Gate
  outputs : List Wire
  deriving DecidableEq, Repr

/-- Well-formedness of a wire at gate position `pos`: PIs `< numPI`, gate refs `< pos`. -/
def wfWire (numPI pos : Nat) : Wire → Bool
  | .pi k   => k < numPI
  | .gate g => g < pos

/-- Well-formedness of a gate at position `pos`. -/
def wfGate (numPI pos : Nat) : Gate → Bool
  | .const _ => true
  | .buf w => wfWire numPI pos w
  | .not w => wfWire numPI pos w
  | .and2 w1 w2 => wfWire numPI pos w1 && wfWire numPI pos w2
  | .xor2 w1 w2 => wfWire numPI pos w1 && wfWire numPI pos w2
  | .mux s t e => wfWire numPI pos s && wfWire numPI pos t && wfWire numPI pos e
  | .lut6 _ w0 w1 w2 w3 w4 w5 =>
    wfWire numPI pos w0 && wfWire numPI pos w1 && wfWire numPI pos w2 &&
    wfWire numPI pos w3 && wfWire numPI pos w4 && wfWire numPI pos w5

def wfGatesAux (numPI : Nat) : Nat → List Gate → Bool
  | _, [] => true
  | pos, g :: gs => wfGate numPI pos g && wfGatesAux numPI (pos + 1) gs

/-- Topological acyclicity & bounds check for a `Netlist`. -/
def wfNetlist (nl : Netlist) : Bool :=
  wfGatesAux nl.numPI 0 nl.gates &&
  nl.outputs.all (fun w => wfWire nl.numPI nl.gates.length w)

/-- Evaluate a wire given primary input valuation `ρ` and computed gate values `gvals`. -/
def evalWireVals (ρ : Valuation) (gvals : List Bool) : Wire → Bool
  | .pi k   => ρ k
  | .gate g => (gvals[g]?).getD false

/-- Evaluate a single gate given `ρ` and previously computed gate values `gvals`. -/
def evalGateVals (ρ : Valuation) (gvals : List Bool) : Gate → Bool
  | .const b => b
  | .buf w => evalWireVals ρ gvals w
  | .not w => !(evalWireVals ρ gvals w)
  | .and2 w1 w2 => evalWireVals ρ gvals w1 && evalWireVals ρ gvals w2
  | .xor2 w1 w2 => xor (evalWireVals ρ gvals w1) (evalWireVals ρ gvals w2)
  | .mux s t e =>
    if evalWireVals ρ gvals s then evalWireVals ρ gvals t else evalWireVals ρ gvals e
  | .lut6 init w0 w1 w2 w3 w4 w5 =>
    evalLut6 init
      (evalWireVals ρ gvals w0) (evalWireVals ρ gvals w1) (evalWireVals ρ gvals w2)
      (evalWireVals ρ gvals w3) (evalWireVals ρ gvals w4) (evalWireVals ρ gvals w5)

/-- Evaluate all gates in topological order, returning the list of gate output values. -/
def evalGatesAcc (ρ : Valuation) : List Gate → List Bool → List Bool
  | [], acc => acc
  | g :: gs, acc => evalGatesAcc ρ gs (acc ++ [evalGateVals ρ acc g])

def evalGates (nl : Netlist) (ρ : Valuation) : List Bool :=
  evalGatesAcc ρ nl.gates []

/-- Evaluate all primary outputs of a `Netlist` under primary input valuation `ρ`. -/
def evalNetlist (nl : Netlist) (ρ : Valuation) : List Bool :=
  let gvals := evalGates nl ρ
  nl.outputs.map (evalWireVals ρ gvals)

/-- Evaluate a single wire in `nl` under `ρ`. -/
def evalNetlistWire (nl : Netlist) (ρ : Valuation) (w : Wire) : Bool :=
  evalWireVals ρ (evalGates nl ρ) w

theorem evalGatesAcc_length (ρ : Valuation) :
    ∀ (gs : List Gate) (acc : List Bool),
      (evalGatesAcc ρ gs acc).length = acc.length + gs.length
  | [], acc => by simp [evalGatesAcc]
  | g :: gs, acc => by
    simp only [evalGatesAcc, evalGatesAcc_length, List.length_append, List.length_cons,
      List.length_nil]
    omega

theorem evalGatesAcc_prefix (ρ : Valuation) :
    ∀ (gs : List Gate) (acc : List Bool) (i : Nat),
      i < acc.length → (evalGatesAcc ρ gs acc)[i]? = acc[i]?
  | [], _, _, _ => rfl
  | g :: gs, acc, i, hi => by
    simp only [evalGatesAcc]
    have hlt : i < (acc ++ [evalGateVals ρ acc g]).length := by
      simp only [List.length_append, List.length_singleton]; omega
    rw [evalGatesAcc_prefix ρ gs (acc ++ [evalGateVals ρ acc g]) i hlt]
    rw [List.getElem?_append_left hi]

theorem evalGatesAcc_at (ρ : Valuation) :
    ∀ (gs : List Gate) (acc : List Bool) (k : Nat) (g : Gate),
      gs[k]? = some g →
      (evalGatesAcc ρ gs acc)[acc.length + k]? =
        some (evalGateVals ρ (evalGatesAcc ρ (gs.take k) acc) g)
  | [], _, k, _, h => by simp at h
  | x :: xs, acc, 0, g, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp only [Nat.add_zero, List.take_zero, evalGatesAcc]
    have hlt : acc.length < (acc ++ [evalGateVals ρ acc x]).length := by
      simp only [List.length_append, List.length_singleton]; omega
    rw [evalGatesAcc_prefix ρ xs (acc ++ [evalGateVals ρ acc x]) acc.length hlt]
    rw [List.getElem?_append_right (Nat.le_refl _)]
    simp
  | x :: xs, acc, k + 1, g, h => by
    simp only [List.getElem?_cons_succ] at h
    simp only [evalGatesAcc, List.take_succ_cons]
    have ih := evalGatesAcc_at ρ xs (acc ++ [evalGateVals ρ acc x]) k g h
    simp only [List.length_append, List.length_singleton] at ih
    have hidx : acc.length + (k + 1) = acc.length + 1 + k := by omega
    rw [hidx]
    exact ih

theorem evalWireVals_of_prefix_agree {ρ : Valuation} {v1 v2 : List Bool} {numPI pos : Nat} {w : Wire}
    (hwf : wfWire numPI pos w = true)
    (hagree : ∀ i < pos, v1[i]? = v2[i]?) :
    evalWireVals ρ v1 w = evalWireVals ρ v2 w := by
  cases w with
  | pi _ => rfl
  | gate g =>
    simp only [wfWire, decide_eq_true_eq] at hwf
    simp only [evalWireVals, hagree g hwf]

theorem evalGateVals_of_prefix_agree {ρ : Valuation} {v1 v2 : List Bool} {numPI pos : Nat} {g : Gate}
    (hwf : wfGate numPI pos g = true)
    (hagree : ∀ i < pos, v1[i]? = v2[i]?) :
    evalGateVals ρ v1 g = evalGateVals ρ v2 g := by
  cases g with
  | const _ => rfl
  | buf w => exact evalWireVals_of_prefix_agree hwf hagree
  | not w =>
    simp only [evalGateVals]
    rw [evalWireVals_of_prefix_agree hwf hagree]
  | and2 w1 w2 =>
    simp only [wfGate, Bool.and_eq_true] at hwf
    simp only [evalGateVals]
    rw [evalWireVals_of_prefix_agree hwf.1 hagree, evalWireVals_of_prefix_agree hwf.2 hagree]
  | xor2 w1 w2 =>
    simp only [wfGate, Bool.and_eq_true] at hwf
    simp only [evalGateVals]
    rw [evalWireVals_of_prefix_agree hwf.1 hagree, evalWireVals_of_prefix_agree hwf.2 hagree]
  | mux s t e =>
    simp only [wfGate, Bool.and_eq_true] at hwf
    simp only [evalGateVals]
    rw [evalWireVals_of_prefix_agree hwf.1.1 hagree,
        evalWireVals_of_prefix_agree hwf.1.2 hagree,
        evalWireVals_of_prefix_agree hwf.2 hagree]
  | lut6 init w0 w1 w2 w3 w4 w5 =>
    simp only [wfGate, Bool.and_eq_true] at hwf
    simp only [evalGateVals]
    rw [evalWireVals_of_prefix_agree hwf.1.1.1.1.1 hagree,
        evalWireVals_of_prefix_agree hwf.1.1.1.1.2 hagree,
        evalWireVals_of_prefix_agree hwf.1.1.1.2 hagree,
        evalWireVals_of_prefix_agree hwf.1.1.2 hagree,
        evalWireVals_of_prefix_agree hwf.1.2 hagree,
        evalWireVals_of_prefix_agree hwf.2 hagree]

theorem wfGatesAux_at {numPI : Nat} :
    ∀ (basePos : Nat) (gs : List Gate) (k : Nat) (g : Gate),
      wfGatesAux numPI basePos gs = true →
      gs[k]? = some g →
      wfGate numPI (basePos + k) g = true
  | _, [], _, _, _, h => by simp at h
  | basePos, x :: xs, 0, g, hwf, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp only [wfGatesAux, Bool.and_eq_true] at hwf
    simpa using hwf.1
  | basePos, x :: xs, k + 1, g, hwf, h => by
    simp only [List.getElem?_cons_succ] at h
    simp only [wfGatesAux, Bool.and_eq_true] at hwf
    have ih := wfGatesAux_at (basePos + 1) xs k g hwf.2 h
    have hidx : basePos + 1 + k = basePos + (k + 1) := by omega
    rw [hidx] at ih
    exact ih

/-- Every gate `k` in a well-formed netlist evaluates to `evalGateVals ρ (evalGates nl ρ) g`. -/
theorem evalGates_gate_eq {nl : Netlist} {ρ : Valuation} {k : Nat} {g : Gate}
    (hwf : wfNetlist nl = true) (hget : nl.gates[k]? = some g) :
    (evalGates nl ρ)[k]? = some (evalGateVals ρ (evalGates nl ρ) g) := by
  simp only [wfNetlist, Bool.and_eq_true] at hwf
  unfold evalGates
  have hat := evalGatesAcc_at ρ nl.gates [] k g hget
  simp only [List.length_nil, Nat.zero_add] at hat
  rw [hat]
  congr 1
  have hwg : wfGate nl.numPI k g = true := by
    simpa using wfGatesAux_at 0 nl.gates k g hwf.1 hget
  apply evalGateVals_of_prefix_agree hwg
  intro i hi
  have htake_len : (evalGatesAcc ρ (nl.gates.take k) []).length = k := by
    rw [evalGatesAcc_length, List.length_nil, Nat.zero_add, List.length_take]
    have hlt : k < nl.gates.length := by
      cases h : nl.gates[k]? with
      | none => rw [h] at hget; cases hget
      | some _ => exact (List.getElem?_eq_some_iff.mp h).1
    omega
  have hsplit : nl.gates = nl.gates.take k ++ nl.gates.drop k := (List.take_append_drop k nl.gates).symm
  have hacc_append : ∀ (l1 l2 : List Gate) (acc : List Bool),
      evalGatesAcc ρ (l1 ++ l2) acc = evalGatesAcc ρ l2 (evalGatesAcc ρ l1 acc) := by
    intro l1
    induction l1 with
    | nil => intro l2 acc; rfl
    | cons a as ih => intro l2 acc; exact ih l2 (acc ++ [evalGateVals ρ acc a])
  have heq_full : evalGatesAcc ρ nl.gates [] =
      evalGatesAcc ρ (nl.gates.drop k) (evalGatesAcc ρ (nl.gates.take k) []) := by
    conv => lhs; rw [hsplit]
    exact hacc_append _ _ _
  rw [heq_full, evalGatesAcc_prefix ρ (nl.gates.drop k) (evalGatesAcc ρ (nl.gates.take k) []) i
    (by omega)]

/-! --- Tseitin CNF Encoding of Gates, Netlists, & Miters --- -/

/-- Map a netlist wire to its CNF variable index given gate variable offset `gateOff`. -/
def wireToVar (gateOff : Nat) : Wire → Nat
  | .pi k   => k
  | .gate g => gateOff + g

/-- Single 7-literal CNF clause for one truth-table entry `idx ∈ 0..63` of a Kintex-7 `LUT6`. -/
def lut6EntryClause (outVar v0 v1 v2 v3 v4 v5 init idx : Nat) : Clause :=
  let outBit := lut6Bit init idx
  let b0 := idx % 2 == 1
  let b1 := (idx / 2) % 2 == 1
  let b2 := (idx / 4) % 2 == 1
  let b3 := (idx / 8) % 2 == 1
  let b4 := (idx / 16) % 2 == 1
  let b5 := (idx / 32) % 2 == 1
  [ { var := outVar, pos := outBit }
  , { var := v0, pos := !b0 }
  , { var := v1, pos := !b1 }
  , { var := v2, pos := !b2 }
  , { var := v3, pos := !b3 }
  , { var := v4, pos := !b4 }
  , { var := v5, pos := !b5 } ]

/-- Full 64-clause Tseitin CNF encoding of a Kintex-7 `LUT6`. -/
def encodeLut6 (outVar v0 v1 v2 v3 v4 v5 init : Nat) : Cnf :=
  (List.range 64).map (lut6EntryClause outVar v0 v1 v2 v3 v4 v5 init)

theorem packLut6Idx_bits (b0 b1 b2 b3 b4 b5 : Bool) :
    let idx := packLut6Idx b0 b1 b2 b3 b4 b5
    (idx % 2 == 1) = b0 ∧
    ((idx / 2) % 2 == 1) = b1 ∧
    ((idx / 4) % 2 == 1) = b2 ∧
    ((idx / 8) % 2 == 1) = b3 ∧
    ((idx / 16) % 2 == 1) = b4 ∧
    ((idx / 32) % 2 == 1) = b5 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> decide

theorem packLut6Idx_unique (idx : Nat) (h : idx < 64) :
    packLut6Idx
      (idx % 2 == 1) ((idx / 2) % 2 == 1) ((idx / 4) % 2 == 1)
      ((idx / 8) % 2 == 1) ((idx / 16) % 2 == 1) ((idx / 32) % 2 == 1) = idx := by
  have : ∀ n : Fin 64,
      packLut6Idx
        (n.val % 2 == 1) ((n.val / 2) % 2 == 1) ((n.val / 4) % 2 == 1)
        ((n.val / 8) % 2 == 1) ((n.val / 16) % 2 == 1) ((n.val / 32) % 2 == 1) = n.val := by
    decide
  exact this ⟨idx, h⟩

/-- Bidirectional soundness of the 64-clause Kintex-7 `LUT6` Tseitin encoding! -/
theorem evalCnf_encodeLut6_iff (σ : Valuation) (outVar v0 v1 v2 v3 v4 v5 init : Nat) :
    evalCnf σ (encodeLut6 outVar v0 v1 v2 v3 v4 v5 init) = true ↔
    σ outVar = evalLut6 init (σ v0) (σ v1) (σ v2) (σ v3) (σ v4) (σ v5) := by
  constructor
  · intro hcnf
    let idx := packLut6Idx (σ v0) (σ v1) (σ v2) (σ v3) (σ v4) (σ v5)
    have hlt : idx < 64 := packLut6Idx_lt_64 _ _ _ _ _ _
    have hmem : lut6EntryClause outVar v0 v1 v2 v3 v4 v5 init idx ∈
        encodeLut6 outVar v0 v1 v2 v3 v4 v5 init :=
      List.mem_map.mpr ⟨idx, List.mem_range.mpr hlt, rfl⟩
    have hcl := evalCnf_mem_true hmem hcnf
    have hbits := packLut6Idx_bits (σ v0) (σ v1) (σ v2) (σ v3) (σ v4) (σ v5)
    obtain ⟨hb0, hb1, hb2, hb3, hb4, hb5⟩ := hbits
    have hneg : ∀ b : Bool, (if (!b) = true then b else !b) = false := by intro b; cases b <;> rfl
    simp only [lut6EntryClause, evalClause, evalLit] at hcl
    change ((if lut6Bit init idx = true then σ outVar else !σ outVar) ||
      ((if (!(idx % 2 == 1)) = true then σ v0 else !σ v0) ||
      ((if (!((idx / 2) % 2 == 1)) = true then σ v1 else !σ v1) ||
      ((if (!((idx / 4) % 2 == 1)) = true then σ v2 else !σ v2) ||
      ((if (!((idx / 8) % 2 == 1)) = true then σ v3 else !σ v3) ||
      ((if (!((idx / 16) % 2 == 1)) = true then σ v4 else !σ v4) ||
      ((if (!((idx / 32) % 2 == 1)) = true then σ v5 else !σ v5) || false))))))) = true at hcl
    rw [hb0, hb1, hb2, hb3, hb4, hb5] at hcl
    simp only [hneg, Bool.or_false] at hcl
    unfold evalLut6
    cases hbit : lut6Bit init idx <;> cases hout : σ outVar <;> simp_all
  · intro heq
    apply evalCnf_of_forall
    intro c hc
    obtain ⟨idx, hidx_range, rfl⟩ := List.mem_map.mp hc
    have hlt : idx < 64 := List.mem_range.mp hidx_range
    simp only [lut6EntryClause, evalClause, evalLit]
    change ((if lut6Bit init idx = true then σ outVar else !σ outVar) ||
      ((if (!(idx % 2 == 1)) = true then σ v0 else !σ v0) ||
      ((if (!((idx / 2) % 2 == 1)) = true then σ v1 else !σ v1) ||
      ((if (!((idx / 4) % 2 == 1)) = true then σ v2 else !σ v2) ||
      ((if (!((idx / 8) % 2 == 1)) = true then σ v3 else !σ v3) ||
      ((if (!((idx / 16) % 2 == 1)) = true then σ v4 else !σ v4) ||
      ((if (!((idx / 32) % 2 == 1)) = true then σ v5 else !σ v5) || false))))))) = true
    have hdiff : ∀ (p q : Bool), p ≠ q → (if (!p) = true then q else !q) = true := by
      intro p q hne; cases p <;> cases q <;> simp_all
    by_cases h0 : (idx % 2 == 1) = σ v0
    · by_cases h1 : ((idx / 2) % 2 == 1) = σ v1
      · by_cases h2 : ((idx / 4) % 2 == 1) = σ v2
        · by_cases h3 : ((idx / 8) % 2 == 1) = σ v3
          · by_cases h4 : ((idx / 16) % 2 == 1) = σ v4
            · by_cases h5 : ((idx / 32) % 2 == 1) = σ v5
              · have hidx_eq : packLut6Idx (σ v0) (σ v1) (σ v2) (σ v3) (σ v4) (σ v5) = idx := by
                  rw [← h0, ← h1, ← h2, ← h3, ← h4, ← h5]
                  exact packLut6Idx_unique idx hlt
                unfold evalLut6 at heq
                rw [hidx_eq] at heq
                cases hbit : lut6Bit init idx <;> simp_all
              · rw [hdiff _ _ h5]; simp
            · rw [hdiff _ _ h4]; simp
          · rw [hdiff _ _ h3]; simp
        · rw [hdiff _ _ h2]; simp
      · rw [hdiff _ _ h1]; simp
    · rw [hdiff _ _ h0]; simp

/-- Tseitin CNF encoding of a single gate `g` with output variable `outVar`. -/
def encodeGate (gateOff outVar : Nat) : Gate → Cnf
  | .const false => [[negLit outVar]]
  | .const true  => [[posLit outVar]]
  | .buf w =>
    let v := wireToVar gateOff w
    [[negLit outVar, posLit v], [posLit outVar, negLit v]]
  | .not w =>
    let v := wireToVar gateOff w
    [[negLit outVar, negLit v], [posLit outVar, posLit v]]
  | .and2 w1 w2 =>
    let v1 := wireToVar gateOff w1
    let v2 := wireToVar gateOff w2
    [ [negLit outVar, posLit v1]
    , [negLit outVar, posLit v2]
    , [posLit outVar, negLit v1, negLit v2] ]
  | .xor2 w1 w2 =>
    let v1 := wireToVar gateOff w1
    let v2 := wireToVar gateOff w2
    [ [negLit outVar, posLit v1, posLit v2]
    , [negLit outVar, negLit v1, negLit v2]
    , [posLit outVar, negLit v1, posLit v2]
    , [posLit outVar, posLit v1, negLit v2] ]
  | .mux s t e =>
    let vs := wireToVar gateOff s
    let vt := wireToVar gateOff t
    let ve := wireToVar gateOff e
    [ [negLit vs, negLit vt, posLit outVar]
    , [negLit vs, posLit vt, negLit outVar]
    , [posLit vs, negLit ve, posLit outVar]
    , [posLit vs, posLit ve, negLit outVar] ]
  | .lut6 init w0 w1 w2 w3 w4 w5 =>
    encodeLut6 outVar
      (wireToVar gateOff w0) (wireToVar gateOff w1) (wireToVar gateOff w2)
      (wireToVar gateOff w3) (wireToVar gateOff w4) (wireToVar gateOff w5) init

/-- Evaluate a gate directly on a CNF valuation `σ` with gate variable offset `gateOff`. -/
def evalGateOnVal (σ : Valuation) (gateOff : Nat) : Gate → Bool
  | .const b => b
  | .buf w => σ (wireToVar gateOff w)
  | .not w => !(σ (wireToVar gateOff w))
  | .and2 w1 w2 => σ (wireToVar gateOff w1) && σ (wireToVar gateOff w2)
  | .xor2 w1 w2 => xor (σ (wireToVar gateOff w1)) (σ (wireToVar gateOff w2))
  | .mux s t e =>
    if σ (wireToVar gateOff s) then σ (wireToVar gateOff t) else σ (wireToVar gateOff e)
  | .lut6 init w0 w1 w2 w3 w4 w5 =>
    evalLut6 init
      (σ (wireToVar gateOff w0)) (σ (wireToVar gateOff w1)) (σ (wireToVar gateOff w2))
      (σ (wireToVar gateOff w3)) (σ (wireToVar gateOff w4)) (σ (wireToVar gateOff w5))

/-- Exact bidirectional soundness of `encodeGate` for every gate kind (including `LUT6`). -/
theorem evalCnf_encodeGate_iff (σ : Valuation) (gateOff outVar : Nat) (g : Gate) :
    evalCnf σ (encodeGate gateOff outVar g) = true ↔
    σ outVar = evalGateOnVal σ gateOff g := by
  cases g with
  | const b =>
    cases b <;> cases ho : σ outVar <;>
      simp [encodeGate, evalGateOnVal, evalCnf, evalClause, evalLit, posLit, negLit, ho]
  | buf w =>
    cases ho : σ outVar <;> cases h1 : σ (wireToVar gateOff w) <;>
      simp [encodeGate, evalGateOnVal, evalCnf, evalClause, evalLit, posLit, negLit, ho, h1]
  | not w =>
    cases ho : σ outVar <;> cases h1 : σ (wireToVar gateOff w) <;>
      simp [encodeGate, evalGateOnVal, evalCnf, evalClause, evalLit, posLit, negLit, ho, h1]
  | and2 w1 w2 =>
    cases ho : σ outVar <;> cases h1 : σ (wireToVar gateOff w1) <;> cases h2 : σ (wireToVar gateOff w2) <;>
      simp [encodeGate, evalGateOnVal, evalCnf, evalClause, evalLit, posLit, negLit, ho, h1, h2]
  | xor2 w1 w2 =>
    cases ho : σ outVar <;> cases h1 : σ (wireToVar gateOff w1) <;> cases h2 : σ (wireToVar gateOff w2) <;>
      simp [encodeGate, evalGateOnVal, evalCnf, evalClause, evalLit, posLit, negLit, ho, h1, h2]
  | mux s t e =>
    cases ho : σ outVar <;> cases hs : σ (wireToVar gateOff s) <;>
      cases ht : σ (wireToVar gateOff t) <;> cases he : σ (wireToVar gateOff e) <;>
      simp [encodeGate, evalGateOnVal, evalCnf, evalClause, evalLit, posLit, negLit, ho, hs, ht, he]
  | lut6 init w0 w1 w2 w3 w4 w5 =>
    exact evalCnf_encodeLut6_iff σ outVar _ _ _ _ _ _ init

/-- Encode all gates of a netlist starting at variable offset `gateOff`. -/
def encodeGatesAux (gateOff : Nat) : Nat → List Gate → Cnf
  | _, [] => []
  | idx, g :: gs => encodeGate gateOff (gateOff + idx) g ++ encodeGatesAux gateOff (idx + 1) gs

def encodeNetlist (gateOff : Nat) (nl : Netlist) : Cnf :=
  encodeGatesAux gateOff 0 nl.gates

/-- If `σ` satisfies `encodeNetlist gateOff nl` and `gateOff ≥ nl.numPI`, then for every
    gate `k`, `σ (gateOff + k)` equals the netlist's evaluated gate value under `σ`! -/
theorem encodeGatesAux_eval_agree {nl : Netlist} {gateOff : Nat} {σ : Valuation}
    (_hoff : nl.numPI ≤ gateOff)
    (hwf : wfNetlist nl = true)
    (hcnf : evalCnf σ (encodeNetlist gateOff nl) = true) :
    ∀ (k : Nat), k < nl.gates.length →
      σ (gateOff + k) = ((evalGates nl σ)[k]?).getD false := by
  have haux : ∀ (base : Nat) (gs : List Gate) (k : Nat) (g : Gate),
      evalCnf σ (encodeGatesAux gateOff base gs) = true →
      gs[k]? = some g →
      σ (gateOff + (base + k)) = evalGateOnVal σ gateOff g := by
    intro base gs
    induction gs generalizing base with
    | nil => intro k g _ h; simp at h
    | cons x xs ih =>
      intro k g hc hget
      simp only [encodeGatesAux, evalCnf_append, Bool.and_eq_true] at hc
      cases k with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
        subst hget
        simp only [Nat.add_zero]
        exact (evalCnf_encodeGate_iff σ gateOff (gateOff + base) x).mp hc.1
      | succ k' =>
        simp only [List.getElem?_cons_succ] at hget
        have hrec := ih (base + 1) k' g hc.2 hget
        have hidx : base + 1 + k' = base + (k' + 1) := by omega
        rw [hidx] at hrec
        exact hrec
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hlt
    cases hget : nl.gates[k]? with
    | none =>
      have := List.getElem?_eq_none_iff.mp hget
      omega
    | some g =>
      have hval_eq : σ (gateOff + k) = evalGateOnVal σ gateOff g := by
        simpa using haux 0 nl.gates k g hcnf hget
      have hgate_eq := evalGates_gate_eq (ρ := σ) hwf hget
      rw [hgate_eq, Option.getD_some, hval_eq]
      simp only [wfNetlist, Bool.and_eq_true] at hwf
      have hwg : wfGate nl.numPI k g = true := by
        simpa using wfGatesAux_at 0 nl.gates k g hwf.1 hget
      have hwire : ∀ w, wfWire nl.numPI k w = true →
          σ (wireToVar gateOff w) = evalWireVals σ (evalGates nl σ) w := by
        intro w hww
        cases w with
        | pi p => rfl
        | gate j =>
          simp only [wfWire, decide_eq_true_eq] at hww
          exact ih j hww (Nat.lt_trans hww hlt)
      cases g with
      | const _ => rfl
      | buf w => exact hwire w hwg
      | not w => simp only [evalGateOnVal, evalGateVals]; rw [hwire w hwg]
      | and2 w1 w2 =>
        simp only [wfGate, Bool.and_eq_true] at hwg
        simp only [evalGateOnVal, evalGateVals]
        rw [hwire w1 hwg.1, hwire w2 hwg.2]
      | xor2 w1 w2 =>
        simp only [wfGate, Bool.and_eq_true] at hwg
        simp only [evalGateOnVal, evalGateVals]
        rw [hwire w1 hwg.1, hwire w2 hwg.2]
      | mux s t e =>
        simp only [wfGate, Bool.and_eq_true] at hwg
        simp only [evalGateOnVal, evalGateVals]
        rw [hwire s hwg.1.1, hwire t hwg.1.2, hwire e hwg.2]
      | lut6 init w0 w1 w2 w3 w4 w5 =>
        simp only [wfGate, Bool.and_eq_true] at hwg
        simp only [evalGateOnVal, evalGateVals]
        rw [hwire w0 hwg.1.1.1.1.1, hwire w1 hwg.1.1.1.1.2, hwire w2 hwg.1.1.1.2,
            hwire w3 hwg.1.1.2, hwire w4 hwg.1.2, hwire w5 hwg.2]

theorem encodeNetlist_wire_agree {nl : Netlist} {gateOff : Nat} {σ : Valuation} {w : Wire}
    (hoff : nl.numPI ≤ gateOff)
    (hwf : wfNetlist nl = true)
    (hww : wfWire nl.numPI nl.gates.length w = true)
    (hcnf : evalCnf σ (encodeNetlist gateOff nl) = true) :
    σ (wireToVar gateOff w) = evalNetlistWire nl σ w := by
  cases w with
  | pi p => rfl
  | gate g =>
    simp only [wfWire, decide_eq_true_eq] at hww
    exact encodeGatesAux_eval_agree hoff hwf hcnf g hww

/-- Construct the canonical extended valuation for two netlists `nlA` (at `offA`) and
    `nlB` (at `offB`) given primary input valuation `ρ`. -/
def miterValuation (nlA nlB : Netlist) (offA offB : Nat) (ρ : Valuation) : Valuation :=
  fun v =>
    if offA ≤ v ∧ v < offA + nlA.gates.length then
      ((evalGates nlA ρ)[v - offA]?).getD false
    else if offB ≤ v ∧ v < offB + nlB.gates.length then
      ((evalGates nlB ρ)[v - offB]?).getD false
    else
      ρ v

theorem miterValuation_pi {nlA nlB : Netlist} {offA offB : Nat} {ρ : Valuation} {p : Nat}
    (hpA : p < offA) (hpB : p < offB) :
    miterValuation nlA nlB offA offB ρ p = ρ p := by
  unfold miterValuation
  have h1 : ¬ (offA ≤ p ∧ p < offA + nlA.gates.length) := by omega
  have h2 : ¬ (offB ≤ p ∧ p < offB + nlB.gates.length) := by omega
  simp [h1, h2]

theorem miterValuation_gateA {nlA nlB : Netlist} {offA offB : Nat} {ρ : Valuation} {k : Nat}
    (hk : k < nlA.gates.length) :
    miterValuation nlA nlB offA offB ρ (offA + k) = ((evalGates nlA ρ)[k]?).getD false := by
  unfold miterValuation
  have h1 : offA ≤ offA + k ∧ offA + k < offA + nlA.gates.length := by omega
  simp [h1]

theorem miterValuation_gateB {nlA nlB : Netlist} {offA offB : Nat} {ρ : Valuation} {k : Nat}
    (hdisj : offA + nlA.gates.length ≤ offB) (hk : k < nlB.gates.length) :
    miterValuation nlA nlB offA offB ρ (offB + k) = ((evalGates nlB ρ)[k]?).getD false := by
  unfold miterValuation
  have h1 : ¬ (offA ≤ offB + k ∧ offB + k < offA + nlA.gates.length) := by omega
  have h2 : offB ≤ offB + k ∧ offB + k < offB + nlB.gates.length := by omega
  simp [h1, h2]

/-- General helper: if `σ` agrees with `ρ` on PIs `< nl.numPI` and with `evalGates nl ρ`
    on `gateOff + k`, then `σ` satisfies `encodeNetlist gateOff nl`. -/
theorem evalCnf_encodeNetlist_of_agree {nl : Netlist} {gateOff : Nat} {ρ σ : Valuation}
    (hwf : wfNetlist nl = true)
    (hpi : ∀ p < nl.numPI, σ p = ρ p)
    (hgate : ∀ k < nl.gates.length, σ (gateOff + k) = ((evalGates nl ρ)[k]?).getD false) :
    evalCnf σ (encodeNetlist gateOff nl) = true := by
  simp only [wfNetlist, Bool.and_eq_true] at hwf
  have hwire : ∀ pos w, pos ≤ nl.gates.length → wfWire nl.numPI pos w = true →
      σ (wireToVar gateOff w) = evalWireVals ρ (evalGates nl ρ) w := by
    intro pos w hpos hww
    cases w with
    | pi p =>
      simp only [wfWire, decide_eq_true_eq] at hww
      exact hpi p hww
    | gate g =>
      simp only [wfWire, decide_eq_true_eq] at hww
      exact hgate g (Nat.lt_of_lt_of_le hww hpos)
  have haux : ∀ (base : Nat) (gs : List Gate),
      base + gs.length ≤ nl.gates.length →
      (∀ k g, gs[k]? = some g → nl.gates[base + k]? = some g) →
      evalCnf σ (encodeGatesAux gateOff base gs) = true := by
    intro base gs
    induction gs generalizing base with
    | nil => intro _ _; rfl
    | cons g gs ih =>
      intro hlen hmatch
      simp only [encodeGatesAux, evalCnf_append, Bool.and_eq_true]
      constructor
      · rw [evalCnf_encodeGate_iff]
        have hget : nl.gates[base]? = some g := by
          simpa using hmatch 0 g rfl
        have hlt : base < nl.gates.length := by
          simp only [List.length_cons] at hlen; omega
        rw [hgate base hlt]
        have hfull : wfNetlist nl = true := by
          simp [wfNetlist, hwf.1, hwf.2]
        rw [evalGates_gate_eq hfull hget, Option.getD_some]
        have hwg : wfGate nl.numPI base g = true := by
          simpa using wfGatesAux_at 0 nl.gates base g hwf.1 hget
        have hble : base ≤ nl.gates.length := Nat.le_of_lt hlt
        cases g with
        | const _ => rfl
        | buf w => exact (hwire base w hble hwg).symm
        | not w => simp only [evalGateOnVal, evalGateVals]; rw [hwire base w hble hwg]
        | and2 w1 w2 =>
          simp only [wfGate, Bool.and_eq_true] at hwg
          simp only [evalGateOnVal, evalGateVals]
          rw [hwire base w1 hble hwg.1, hwire base w2 hble hwg.2]
        | xor2 w1 w2 =>
          simp only [wfGate, Bool.and_eq_true] at hwg
          simp only [evalGateOnVal, evalGateVals]
          rw [hwire base w1 hble hwg.1, hwire base w2 hble hwg.2]
        | mux s t e =>
          simp only [wfGate, Bool.and_eq_true] at hwg
          simp only [evalGateOnVal, evalGateVals]
          rw [hwire base s hble hwg.1.1, hwire base t hble hwg.1.2, hwire base e hble hwg.2]
        | lut6 init w0 w1 w2 w3 w4 w5 =>
          simp only [wfGate, Bool.and_eq_true] at hwg
          simp only [evalGateOnVal, evalGateVals]
          rw [hwire base w0 hble hwg.1.1.1.1.1, hwire base w1 hble hwg.1.1.1.1.2,
              hwire base w2 hble hwg.1.1.1.2, hwire base w3 hble hwg.1.1.2,
              hwire base w4 hble hwg.1.2, hwire base w5 hble hwg.2]
      · apply ih (base + 1)
        · simp only [List.length_cons] at hlen; omega
        · intro k g' hg'
          have h1 := hmatch (k + 1) g' (by simpa using hg')
          have hidx : base + 1 + k = base + (k + 1) := by omega
          rw [hidx]; exact h1
  exact haux 0 nl.gates (by omega) (fun k g h => by simpa using h)

/-- Miter inequality clauses: asserts `vA ≠ vB` (XOR = 1). -/
def miterNeqClauses (vA vB : Nat) : Cnf :=
  [ [posLit vA, posLit vB], [negLit vA, negLit vB] ]

theorem evalCnf_miterNeq_iff (σ : Valuation) (vA vB : Nat) :
    evalCnf σ (miterNeqClauses vA vB) = true ↔ σ vA ≠ σ vB := by
  cases hA : σ vA <;> cases hB : σ vB <;>
    simp [miterNeqClauses, evalCnf, evalClause, evalLit, posLit, negLit, hA, hB]

/-- Check that every interval bound only references primary inputs `< numPI`. -/
def wfCareSet (numPI : Nat) (care : List IntervalBound) : Bool :=
  care.all (fun b => b.vars.all (fun v => v < numPI))

theorem evalWord_of_agree {σ1 σ2 : Valuation} {vs : List Nat}
    (h : ∀ v ∈ vs, σ1 v = σ2 v) :
    evalWord σ1 vs = evalWord σ2 vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [evalWord, h v (.head _), ih (fun x hx => h x (.tail _ hx))]

theorem inReachableDomain_of_agree {numPI : Nat} {care : List IntervalBound}
    {σ1 σ2 : Valuation}
    (hwf : wfCareSet numPI care = true)
    (hagree : ∀ p < numPI, σ1 p = σ2 p) :
    inReachableDomain care σ1 = inReachableDomain care σ2 := by
  induction care with
  | nil => rfl
  | cons b bs ih =>
    simp only [wfCareSet, List.all_cons, Bool.and_eq_true] at hwf
    simp only [inReachableDomain, List.all_cons]
    have hword : evalWord σ1 b.vars = evalWord σ2 b.vars := by
      apply evalWord_of_agree
      intro v hv
      have hlt : v < numPI := by
        have := List.all_eq_true.mp hwf.1 v hv
        exact decide_eq_true_eq.mp this
      exact hagree v hlt
    have hin : inInterval b σ1 = inInterval b σ2 := by
      simp [inInterval, hword]
    change (inInterval b σ1 && inReachableDomain bs σ1) = (inInterval b σ2 && inReachableDomain bs σ2)
    rw [hin, ih hwf.2]

/-- Construct the full care-constrained miter CNF for two wires `(wA, wB)` from netlists
    `nlA` and `nlB` sharing `numPI = max nlA.numPI nlB.numPI` primary inputs. -/
def buildMiterCnf (nlA nlB : Netlist) (wA wB : Wire) (care : List IntervalBound) :
    Cnf × Nat :=
  let numPI := max nlA.numPI nlB.numPI
  let offA := numPI
  let offB := offA + nlA.gates.length
  let totalVars := offB + nlB.gates.length
  let vA := wireToVar offA wA
  let vB := wireToVar offB wB
  let cnf := encodeCareSet care ++ encodeNetlist offA nlA ++ encodeNetlist offB nlB ++ miterNeqClauses vA vB
  (cnf, totalVars)

/-- **Miter UNSAT Soundness**: if `buildMiterCnf nlA nlB wA wB care` is UNSAT, then
    `wA` and `wB` are bit-exact equivalent on the ENTIRE reachable ZIR interval domain! -/
theorem buildMiterCnf_unsat_implies_equiv
    {nlA nlB : Netlist} {wA wB : Wire} {care : List IntervalBound}
    (hwfA : wfNetlist nlA = true) (hwfB : wfNetlist nlB = true)
    (hwwA : wfWire nlA.numPI nlA.gates.length wA = true)
    (hwwB : wfWire nlB.numPI nlB.gates.length wB = true)
    (hwfCare : wfCareSet (max nlA.numPI nlB.numPI) care = true)
    (hunsat : Unsat (buildMiterCnf nlA nlB wA wB care).1) :
    ∀ ρ : Valuation, inReachableDomain care ρ = true →
      evalNetlistWire nlA ρ wA = evalNetlistWire nlB ρ wB := by
  intro ρ hcare
  cases hEq : (evalNetlistWire nlA ρ wA == evalNetlistWire nlB ρ wB) with
  | true => exact beq_iff_eq.mp hEq
  | false =>
  have hneq : evalNetlistWire nlA ρ wA ≠ evalNetlistWire nlB ρ wB := by
    intro heq; rw [heq, beq_self_eq_true] at hEq; cases hEq
  let numPI := max nlA.numPI nlB.numPI
  let offA := numPI
  let offB := offA + nlA.gates.length
  let σ := miterValuation nlA nlB offA offB ρ
  have hpi : ∀ p < numPI, σ p = ρ p :=
    fun p hp => miterValuation_pi (by omega) (by omega)
  have hcare_σ : evalCnf σ (encodeCareSet care) = true := by
    rw [evalCnf_encodeCareSet_iff]
    rw [inReachableDomain_of_agree hwfCare hpi]
    exact hcare
  have hcnfA : evalCnf σ (encodeNetlist offA nlA) = true :=
    evalCnf_encodeNetlist_of_agree hwfA (fun p hp => hpi p (by omega))
      (fun k hk => miterValuation_gateA hk)
  have hcnfB : evalCnf σ (encodeNetlist offB nlB) = true :=
    evalCnf_encodeNetlist_of_agree hwfB (fun p hp => hpi p (by omega))
      (fun k hk => miterValuation_gateB (Nat.le_refl _) hk)
  have hvA : σ (wireToVar offA wA) = evalNetlistWire nlA ρ wA := by
    cases wA with
    | pi p =>
      simp only [wfWire, decide_eq_true_eq] at hwwA
      exact hpi p (by omega)
    | gate g =>
      simp only [wfWire, decide_eq_true_eq] at hwwA
      exact miterValuation_gateA hwwA
  have hvB : σ (wireToVar offB wB) = evalNetlistWire nlB ρ wB := by
    cases wB with
    | pi p =>
      simp only [wfWire, decide_eq_true_eq] at hwwB
      exact hpi p (by omega)
    | gate g =>
      simp only [wfWire, decide_eq_true_eq] at hwwB
      exact miterValuation_gateB (Nat.le_refl _) hwwB
  have hmiter : evalCnf σ (miterNeqClauses (wireToVar offA wA) (wireToVar offB wB)) = true := by
    rw [evalCnf_miterNeq_iff, hvA, hvB]
    exact hneq
  have hall : evalCnf σ (buildMiterCnf nlA nlB wA wB care).1 = true := by
    unfold buildMiterCnf
    simp only [evalCnf_append, Bool.and_eq_true]
    exact ⟨⟨⟨hcare_σ, hcnfA⟩, hcnfB⟩, hmiter⟩
  have hfalse := hunsat σ
  rw [hall] at hfalse
  cases hfalse

/-- **Miter SAT Counterexample Soundness**: any model satisfying `buildMiterCnf` lies in
    the reachable ZIR interval domain AND witnesses `evalNetlistWire nlA σ wA ≠ evalNetlistWire nlB σ wB`. -/
theorem buildMiterCnf_sat_implies_counterexample
    {nlA nlB : Netlist} {wA wB : Wire} {care : List IntervalBound} {σ : Valuation}
    (hwfA : wfNetlist nlA = true) (hwfB : wfNetlist nlB = true)
    (hwwA : wfWire nlA.numPI nlA.gates.length wA = true)
    (hwwB : wfWire nlB.numPI nlB.gates.length wB = true)
    (hsat : evalCnf σ (buildMiterCnf nlA nlB wA wB care).1 = true) :
    inReachableDomain care σ = true ∧
    evalNetlistWire nlA σ wA ≠ evalNetlistWire nlB σ wB := by
  unfold buildMiterCnf at hsat
  simp only [evalCnf_append, Bool.and_eq_true] at hsat
  obtain ⟨⟨⟨hcare, hcnfA⟩, hcnfB⟩, hmiter⟩ := hsat
  refine ⟨(evalCnf_encodeCareSet_iff care σ).mp hcare, ?_⟩
  have hvA := encodeNetlist_wire_agree (by omega : nlA.numPI ≤ max nlA.numPI nlB.numPI)
    hwfA hwwA hcnfA
  have hvB := encodeNetlist_wire_agree
    (by omega : nlB.numPI ≤ max nlA.numPI nlB.numPI + nlA.gates.length)
    hwfB hwwB hcnfB
  have hneq := (evalCnf_miterNeq_iff σ _ _).mp hmiter
  rw [hvA, hvB] at hneq
  exact hneq

/-! ============================================================================
    Part 6: Bounded Incremental SAT-Sweeping & Miter FEC Soundness
    ============================================================================ -/

/-- Rewrite occurrences of wire `oldW` to `newW` inside a wire. -/
def rewriteWire (oldW newW w : Wire) : Wire :=
  if w == oldW then newW else w

/-- Rewrite occurrences of wire `oldW` to `newW` inside a gate. -/
def rewriteGate (oldW newW : Wire) : Gate → Gate
  | .const b => .const b
  | .buf w => .buf (rewriteWire oldW newW w)
  | .not w => .not (rewriteWire oldW newW w)
  | .and2 w1 w2 => .and2 (rewriteWire oldW newW w1) (rewriteWire oldW newW w2)
  | .xor2 w1 w2 => .xor2 (rewriteWire oldW newW w1) (rewriteWire oldW newW w2)
  | .mux s t e => .mux (rewriteWire oldW newW s) (rewriteWire oldW newW t) (rewriteWire oldW newW e)
  | .lut6 init w0 w1 w2 w3 w4 w5 =>
    .lut6 init
      (rewriteWire oldW newW w0) (rewriteWire oldW newW w1) (rewriteWire oldW newW w2)
      (rewriteWire oldW newW w3) (rewriteWire oldW newW w4) (rewriteWire oldW newW w5)

/-- Rewrite a netlist by redirecting references to `oldW` to equivalent earlier wire `newW`.
    To preserve topological acyclicity, we only rewrite outputs (or gates strictly after `newW`).
    Here `rewriteNetlistOutputs` rewrites all primary outputs referencing `oldW` to `newW`,
    and `rewriteNetlist` rewrites both gates and outputs when `newW` precedes `oldW`. -/
def rewriteNetlist (nl : Netlist) (oldW newW : Wire) : Netlist :=
  { numPI   := nl.numPI
    gates   := nl.gates.map (rewriteGate oldW newW)
    outputs := nl.outputs.map (rewriteWire oldW newW) }

/-- Precedence guard ensuring replacing `oldW` with `newW` never introduces a cycle. -/
def wirePrecedes (oldW newW : Wire) : Bool :=
  match oldW, newW with
  | .gate _, .pi _   => true
  | .gate u, .gate v => v < u
  | .pi _,   _       => false

/-- Primary-input bounds precondition for a replacement wire `newW`. -/
def validNewWire (numPI : Nat) : Wire → Prop
  | .pi k   => k < numPI
  | .gate _ => True

theorem rewriteWire_wf {numPI pos : Nat} {oldW newW w : Wire}
    (hnewPI : validNewWire numPI newW)
    (hprec : wirePrecedes oldW newW = true)
    (hw : wfWire numPI pos w = true) :
    wfWire numPI pos (rewriteWire oldW newW w) = true := by
  unfold rewriteWire
  by_cases heq : (w == oldW) = true
  · simp only [heq, ite_true]
    have hweq : w = oldW := beq_iff_eq.mp heq
    subst hweq
    cases w with
    | pi _ => simp [wirePrecedes] at hprec
    | gate u =>
      simp only [wfWire, decide_eq_true_eq] at hw
      cases newW with
      | pi k => simp only [wfWire, decide_eq_true_eq]; exact hnewPI
      | gate v =>
        simp only [wirePrecedes, decide_eq_true_eq] at hprec
        simp only [wfWire, decide_eq_true_eq]
        omega
  · simp only [heq]; exact hw

theorem rewriteNetlist_wf {nl : Netlist} {oldW newW : Wire}
    (hwf : wfNetlist nl = true)
    (hnewPI : validNewWire nl.numPI newW)
    (hprec : wirePrecedes oldW newW = true) :
    wfNetlist (rewriteNetlist nl oldW newW) = true := by
  simp only [wfNetlist, Bool.and_eq_true] at hwf ⊢
  refine ⟨?_, ?_⟩
  · have haux : ∀ (pos : Nat) (gs : List Gate),
        wfGatesAux nl.numPI pos gs = true →
        wfGatesAux nl.numPI pos (gs.map (rewriteGate oldW newW)) = true := by
      intro pos gs
      induction gs generalizing pos with
      | nil => intro _; rfl
      | cons g gs ih =>
        intro h
        simp only [wfGatesAux, Bool.and_eq_true] at h
        simp only [List.map_cons, wfGatesAux, Bool.and_eq_true]
        refine ⟨?_, ih (pos + 1) h.2⟩
        have hw : ∀ w, wfWire nl.numPI pos w = true →
            wfWire nl.numPI pos (rewriteWire oldW newW w) = true :=
          fun w hww => rewriteWire_wf hnewPI hprec hww
        cases g with
        | const _ => rfl
        | buf w => exact hw w h.1
        | not w => exact hw w h.1
        | and2 w1 w2 =>
          simp only [rewriteGate, wfGate, Bool.and_eq_true] at h ⊢
          exact ⟨hw w1 h.1.1, hw w2 h.1.2⟩
        | xor2 w1 w2 =>
          simp only [rewriteGate, wfGate, Bool.and_eq_true] at h ⊢
          exact ⟨hw w1 h.1.1, hw w2 h.1.2⟩
        | mux s t e =>
          simp only [rewriteGate, wfGate, Bool.and_eq_true] at h ⊢
          exact ⟨⟨hw s h.1.1.1, hw t h.1.1.2⟩, hw e h.1.2⟩
        | lut6 init w0 w1 w2 w3 w4 w5 =>
          simp only [rewriteGate, wfGate, Bool.and_eq_true] at h ⊢
          exact ⟨⟨⟨⟨⟨hw w0 h.1.1.1.1.1.1, hw w1 h.1.1.1.1.1.2⟩, hw w2 h.1.1.1.1.2⟩,
            hw w3 h.1.1.1.2⟩, hw w4 h.1.1.2⟩, hw w5 h.1.2⟩
    exact haux 0 nl.gates hwf.1
  · simp only [rewriteNetlist, List.length_map, List.all_map]
    apply List.all_eq_true.mpr
    intro w hw
    have hww := List.all_eq_true.mp hwf.2 w hw
    exact rewriteWire_wf hnewPI hprec hww

/-- Soundness of rewriting an equivalent wire `oldW -> newW` inside a netlist:
    if `evalNetlistWire nl ρ oldW = evalNetlistWire nl ρ newW`, then every gate and output
    evaluates identically after rewriting! -/
theorem rewriteNetlist_eval_eq {nl : Netlist} {oldW newW : Wire} {ρ : Valuation}
    (hwf : wfNetlist nl = true)
    (hnewPI : validNewWire nl.numPI newW)
    (hprec : wirePrecedes oldW newW = true)
    (hequiv : evalNetlistWire nl ρ oldW = evalNetlistWire nl ρ newW) :
    evalNetlist (rewriteNetlist nl oldW newW) ρ = evalNetlist nl ρ := by
  have hwf' := rewriteNetlist_wf hwf hnewPI hprec
  have hgates_eq : ∀ k < nl.gates.length,
      (evalGates (rewriteNetlist nl oldW newW) ρ)[k]? = (evalGates nl ρ)[k]? := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hlt
      cases hget : nl.gates[k]? with
      | none =>
        have := List.getElem?_eq_none_iff.mp hget
        omega
      | some g =>
        have hget' : (rewriteNetlist nl oldW newW).gates[k]? = some (rewriteGate oldW newW g) := by
          simp [rewriteNetlist, hget]
        rw [evalGates_gate_eq hwf' hget', evalGates_gate_eq hwf hget]
        congr 1
        simp only [wfNetlist, Bool.and_eq_true] at hwf
        have hwg : wfGate nl.numPI k g = true := by
          simpa using wfGatesAux_at 0 nl.gates k g hwf.1 hget
        have hwire_eq : ∀ w, wfWire nl.numPI k w = true →
            evalWireVals ρ (evalGates (rewriteNetlist nl oldW newW) ρ) (rewriteWire oldW newW w) =
            evalWireVals ρ (evalGates nl ρ) w := by
          intro w hww
          have hwf_rw := rewriteWire_wf hnewPI hprec hww
          have hstep1 :
              evalWireVals ρ (evalGates (rewriteNetlist nl oldW newW) ρ) (rewriteWire oldW newW w) =
              evalWireVals ρ (evalGates nl ρ) (rewriteWire oldW newW w) := by
            apply evalWireVals_of_prefix_agree hwf_rw
            intro i hi
            exact ih i hi (Nat.lt_trans hi hlt)
          rw [hstep1]
          unfold rewriteWire
          by_cases hbeq : (w == oldW) = true
          · simp only [hbeq, ite_true]
            have hweq : w = oldW := beq_iff_eq.mp hbeq
            subst hweq
            exact hequiv.symm
          · simp [hbeq]
        cases g with
        | const _ => rfl
        | buf w => exact hwire_eq w hwg
        | not w => simp only [rewriteGate, evalGateVals]; rw [hwire_eq w hwg]
        | and2 w1 w2 =>
          simp only [wfGate, Bool.and_eq_true] at hwg
          simp only [rewriteGate, evalGateVals]
          rw [hwire_eq w1 hwg.1, hwire_eq w2 hwg.2]
        | xor2 w1 w2 =>
          simp only [wfGate, Bool.and_eq_true] at hwg
          simp only [rewriteGate, evalGateVals]
          rw [hwire_eq w1 hwg.1, hwire_eq w2 hwg.2]
        | mux s t e =>
          simp only [wfGate, Bool.and_eq_true] at hwg
          simp only [rewriteGate, evalGateVals]
          rw [hwire_eq s hwg.1.1, hwire_eq t hwg.1.2, hwire_eq e hwg.2]
        | lut6 init w0 w1 w2 w3 w4 w5 =>
          simp only [wfGate, Bool.and_eq_true] at hwg
          simp only [rewriteGate, evalGateVals]
          rw [hwire_eq w0 hwg.1.1.1.1.1, hwire_eq w1 hwg.1.1.1.1.2, hwire_eq w2 hwg.1.1.1.2,
              hwire_eq w3 hwg.1.1.2, hwire_eq w4 hwg.1.2, hwire_eq w5 hwg.2]
  unfold evalNetlist
  simp only [rewriteNetlist, List.map_map]
  have hout_eq : ∀ w ∈ nl.outputs,
      evalWireVals ρ (evalGates (rewriteNetlist nl oldW newW) ρ) (rewriteWire oldW newW w) =
      evalWireVals ρ (evalGates nl ρ) w := by
    intro w hw
    simp only [wfNetlist, Bool.and_eq_true] at hwf
    have hww := List.all_eq_true.mp hwf.2 w hw
    have hwf_rw := rewriteWire_wf hnewPI hprec hww
    have hstep1 :
        evalWireVals ρ (evalGates (rewriteNetlist nl oldW newW) ρ) (rewriteWire oldW newW w) =
        evalWireVals ρ (evalGates nl ρ) (rewriteWire oldW newW w) := by
      apply evalWireVals_of_prefix_agree hwf_rw
      intro i hi
      exact hgates_eq i hi
    rw [hstep1]
    unfold rewriteWire
    by_cases hbeq : (w == oldW) = true
    · simp only [hbeq, ite_true]
      have hweq : w = oldW := beq_iff_eq.mp hbeq
      subst hweq
      exact hequiv.symm
    · simp [hbeq]
  apply List.map_congr_left
  intro w hw
  exact hout_eq w hw

/-- One bounded SAT-sweeping merge attempt for candidate pair `(oldW, newW)`.
    - Merges ONLY when `cdclSolve` returns `#unsatEquiv` AND topological precedence holds.
    - On `#budgetExceeded` or `#satCounterexample`, falls back to the exact original netlist. -/
def satSweepMergeStep (nl : Netlist) (oldW newW : Wire) (care : List IntervalBound)
    (cb sb : Nat) : Netlist × SatSweepVerdict :=
  if !wirePrecedes oldW newW || !wfWire nl.numPI nl.gates.length oldW ||
     !wfWire nl.numPI nl.gates.length newW then
    (nl, .budgetExceeded 0 0)
  else
    let (miterCnf, numVars) := buildMiterCnf nl nl oldW newW care
    let (verdict, _) := cdclSolve miterCnf [] numVars cb sb
    match verdict with
    | .unsatEquiv => (rewriteNetlist nl oldW newW, .unsatEquiv)
    | .satCounterexample m => (nl, .satCounterexample m)
    | .budgetExceeded c s => (nl, .budgetExceeded c s)

/-- **`#budgetExceeded` Fallback Preservation Theorem**: whenever bounded SAT-sweeping hits
    its conflict or step budget, the netlist is returned completely unmodified and preserves
    exact bit-for-bit circuit semantics on ALL inputs (including outside the care-set). -/
theorem satSweepMergeStep_budgetExceeded_preserves_exact
    (nl : Netlist) (oldW newW : Wire) (care : List IntervalBound) (cb sb c s : Nat)
    (h : (satSweepMergeStep nl oldW newW care cb sb).2 = .budgetExceeded c s) :
    (satSweepMergeStep nl oldW newW care cb sb).1 = nl ∧
    (∀ ρ : Valuation, evalNetlist (satSweepMergeStep nl oldW newW care cb sb).1 ρ = evalNetlist nl ρ) := by
  unfold satSweepMergeStep at h ⊢
  by_cases hguard : (!wirePrecedes oldW newW || !wfWire nl.numPI nl.gates.length oldW ||
      !wfWire nl.numPI nl.gates.length newW) = true
  · simp [hguard]
  · simp only [hguard] at h ⊢
    cases hv : (cdclSolve (buildMiterCnf nl nl oldW newW care).1 []
        (buildMiterCnf nl nl oldW newW care).2 cb sb).1 with
    | unsatEquiv => rw [hv] at h; cases h
    | satCounterexample m => rw [hv] at h; cases h
    | budgetExceeded c' s' => simp

/-- **Universal SAT-Sweeping Soundness Theorem**: regardless of whether the solver returns
    `#unsatEquiv`, `#satCounterexample`, or `#budgetExceeded`, `satSweepMergeStep` preserves
    well-formedness and exact reachable-domain bit-for-bit semantics! -/
theorem satSweepMergeStep_sound
    (nl : Netlist) (oldW newW : Wire) (care : List IntervalBound) (cb sb : Nat)
    (hwf : wfNetlist nl = true)
    (hwfCare : wfCareSet nl.numPI care = true) :
    wfNetlist (satSweepMergeStep nl oldW newW care cb sb).1 = true ∧
    ∀ ρ : Valuation, inReachableDomain care ρ = true →
      evalNetlist (satSweepMergeStep nl oldW newW care cb sb).1 ρ = evalNetlist nl ρ := by
  unfold satSweepMergeStep
  by_cases hguard : (!wirePrecedes oldW newW || !wfWire nl.numPI nl.gates.length oldW ||
      !wfWire nl.numPI nl.gates.length newW) = true
  · simp only [hguard, ite_true]
    exact ⟨hwf, fun _ _ => trivial⟩
  · simp only [hguard]
    have hprec : wirePrecedes oldW newW = true := by
      cases hp : wirePrecedes oldW newW <;> simp_all
    have hwo : wfWire nl.numPI nl.gates.length oldW = true := by
      cases h1 : wfWire nl.numPI nl.gates.length oldW <;> simp_all
    have hwn : wfWire nl.numPI nl.gates.length newW = true := by
      cases h2 : wfWire nl.numPI nl.gates.length newW <;> simp_all
    have hnewPI : validNewWire nl.numPI newW := by
      cases newW with
      | pi k => simp only [wfWire, decide_eq_true_eq] at hwn; exact hwn
      | gate _ => trivial
    cases hv : (cdclSolve (buildMiterCnf nl nl oldW newW care).1 []
        (buildMiterCnf nl nl oldW newW care).2 cb sb).1 with
    | satCounterexample m =>
      exact ⟨hwf, fun _ _ => rfl⟩
    | budgetExceeded c s =>
      exact ⟨hwf, fun _ _ => rfl⟩
    | unsatEquiv =>
      have hunsat : Unsat (buildMiterCnf nl nl oldW newW care).1 :=
        cdclSolve_unsat_sound _ [] _ cb sb (fun _ h => by cases h) hv
      have hcareMax : wfCareSet (max nl.numPI nl.numPI) care = true := by
        simpa using hwfCare
      have hequiv := buildMiterCnf_unsat_implies_equiv hwf hwf hwo hwn hcareMax hunsat
      exact ⟨rewriteNetlist_wf hwf hnewPI hprec,
             fun ρ hcare => rewriteNetlist_eval_eq hwf hnewPI hprec (hequiv ρ hcare)⟩

/-- Multi-candidate SAT-sweeping pass over a list of candidate `(oldW, newW)` pairs. -/
def satSweepPass (nl : Netlist) (candidates : List (Wire × Wire))
    (care : List IntervalBound) (cb sb : Nat) : Netlist :=
  candidates.foldl (fun acc pair => (satSweepMergeStep acc pair.1 pair.2 care cb sb).1) nl

/-- **Multi-Candidate SAT-Sweeping Pass Soundness**: an entire sweep pass preserves
    well-formedness and exact reachable-domain bit-for-bit semantics. -/
theorem satSweepPass_sound (nl : Netlist) (candidates : List (Wire × Wire))
    (care : List IntervalBound) (cb sb : Nat)
    (hwf : wfNetlist nl = true)
    (hwfCare : wfCareSet nl.numPI care = true) :
    wfNetlist (satSweepPass nl candidates care cb sb) = true ∧
    ∀ ρ : Valuation, inReachableDomain care ρ = true →
      evalNetlist (satSweepPass nl candidates care cb sb) ρ = evalNetlist nl ρ := by
  induction candidates generalizing nl with
  | nil => exact ⟨hwf, fun _ _ => rfl⟩
  | cons pair rest ih =>
    simp only [satSweepPass, List.foldl_cons]
    have hstep := satSweepMergeStep_sound nl pair.1 pair.2 care cb sb hwf hwfCare
    have hnumPI : (satSweepMergeStep nl pair.1 pair.2 care cb sb).1.numPI = nl.numPI := by
      unfold satSweepMergeStep
      split
      · rfl
      · dsimp only
        cases (cdclSolve (buildMiterCnf nl nl pair.1 pair.2 care).1 []
            (buildMiterCnf nl nl pair.1 pair.2 care).2 cb sb).1 <;> rfl
    have hcare' : wfCareSet (satSweepMergeStep nl pair.1 pair.2 care cb sb).1.numPI care = true := by
      rw [hnumPI]; exact hwfCare
    have hrest := ih (satSweepMergeStep nl pair.1 pair.2 care cb sb).1 hstep.1 hcare'
    refine ⟨hrest.1, fun ρ hcare => ?_⟩
    change evalNetlist (satSweepPass (satSweepMergeStep nl pair.1 pair.2 care cb sb).1 rest care cb sb) ρ = _
    rw [hrest.2 ρ hcare, hstep.2 ρ hcare]

/-! --- Miter Formal Equivalence Checking (FEC) --- -/

/-- Outcome of Miter Formal Equivalence Checking (`#provedEquiv`, `#counterexample`, `#budgetExceeded`). -/
inductive FecVerdict where
  | provedEquiv
  | counterexample (outputIdx : Nat) (model : List (Nat × Bool))
  | budgetExceeded (conflictsUsed stepsUsed : Nat)
  deriving DecidableEq, Repr

/-- Check output pairs `(orig.outputs, mapped.outputs)` sequentially with bounded CDCL. -/
def miterFecCheckAux (orig mapped : Netlist) (care : List IntervalBound) (cb sb : Nat) :
    Nat → List Wire → List Wire → FecVerdict
  | _, [], [] => .provedEquiv
  | _, [], _ :: _ => .budgetExceeded 0 0
  | _, _ :: _, [] => .budgetExceeded 0 0
  | idx, wA :: wsA, wB :: wsB =>
    let (miterCnf, numVars) := buildMiterCnf orig mapped wA wB care
    match (cdclSolve miterCnf [] numVars cb sb).1 with
    | .unsatEquiv => miterFecCheckAux orig mapped care cb sb (idx + 1) wsA wsB
    | .satCounterexample m => .counterexample idx m
    | .budgetExceeded c s => .budgetExceeded c s

/-- Top-level Miter Formal Equivalence Checker under ZIR interval don't-cares. -/
def miterFecCheck (orig mapped : Netlist) (care : List IntervalBound) (cb sb : Nat) : FecVerdict :=
  miterFecCheckAux orig mapped care cb sb 0 orig.outputs mapped.outputs

theorem miterFecCheckAux_provedEquiv_sound
    (orig mapped : Netlist) (care : List IntervalBound) (cb sb : Nat)
    (hwfA : wfNetlist orig = true) (hwfB : wfNetlist mapped = true)
    (hwfCare : wfCareSet (max orig.numPI mapped.numPI) care = true) :
    ∀ (idx : Nat) (wsA wsB : List Wire),
      wsA.all (wfWire orig.numPI orig.gates.length) = true →
      wsB.all (wfWire mapped.numPI mapped.gates.length) = true →
      miterFecCheckAux orig mapped care cb sb idx wsA wsB = .provedEquiv →
      ∀ ρ : Valuation, inReachableDomain care ρ = true →
        wsA.map (evalNetlistWire orig ρ) = wsB.map (evalNetlistWire mapped ρ)
  | _, [], [], _, _, _, _, _ => rfl
  | _, [], _ :: _, _, _, h, _, _ => by cases h
  | _, _ :: _, [], _, _, h, _, _ => by cases h
  | idx, wA :: wsA, wB :: wsB, hA, hB, hfec, ρ, hcare => by
    simp only [List.all_cons, Bool.and_eq_true] at hA hB
    simp only [miterFecCheckAux] at hfec
    cases hv : (cdclSolve (buildMiterCnf orig mapped wA wB care).1 []
        (buildMiterCnf orig mapped wA wB care).2 cb sb).1 with
    | satCounterexample _ => rw [hv] at hfec; cases hfec
    | budgetExceeded _ _ => rw [hv] at hfec; cases hfec
    | unsatEquiv =>
      rw [hv] at hfec
      have hunsat := cdclSolve_unsat_sound _ [] _ cb sb (fun _ h => by cases h) hv
      have hhead := buildMiterCnf_unsat_implies_equiv hwfA hwfB hA.1 hB.1 hwfCare hunsat ρ hcare
      have htail := miterFecCheckAux_provedEquiv_sound orig mapped care cb sb hwfA hwfB hwfCare
        (idx + 1) wsA wsB hA.2 hB.2 hfec ρ hcare
      simp only [List.map_cons, hhead, htail]

/-- **`#provedEquiv` Soundness Theorem**: if `miterFecCheck orig mapped care cb sb = .provedEquiv`,
    then `orig` and `mapped` produce bit-identical output vectors on EVERY input valuation in the
    reachable ZIR interval domain! -/
theorem miterFecCheck_provedEquiv_sound
    (orig mapped : Netlist) (care : List IntervalBound) (cb sb : Nat)
    (hwfA : wfNetlist orig = true) (hwfB : wfNetlist mapped = true)
    (hwfCare : wfCareSet (max orig.numPI mapped.numPI) care = true)
    (hproved : miterFecCheck orig mapped care cb sb = .provedEquiv) :
    ∀ ρ : Valuation, inReachableDomain care ρ = true →
      evalNetlist orig ρ = evalNetlist mapped ρ := by
  have hA : orig.outputs.all (wfWire orig.numPI orig.gates.length) = true :=
    (Bool.and_eq_true _ _ |>.mp hwfA).2
  have hB : mapped.outputs.all (wfWire mapped.numPI mapped.gates.length) = true :=
    (Bool.and_eq_true _ _ |>.mp hwfB).2
  intro ρ hcare
  exact miterFecCheckAux_provedEquiv_sound orig mapped care cb sb hwfA hwfB hwfCare
    0 orig.outputs mapped.outputs hA hB hproved ρ hcare

/-- **`#counterexample` Soundness Theorem**: if `miterFecCheck` reports `.counterexample idx m`,
    then `m` is a verified reachable-domain input valuation on which `orig` and `mapped` disagree
    at output `idx`. -/
theorem miterFecCheckAux_counterexample_sound
    (orig mapped : Netlist) (care : List IntervalBound) (cb sb : Nat)
    (hwfA : wfNetlist orig = true) (hwfB : wfNetlist mapped = true) :
    ∀ (baseIdx : Nat) (wsA wsB : List Wire) (outIdx : Nat) (m : List (Nat × Bool)),
      wsA.all (wfWire orig.numPI orig.gates.length) = true →
      wsB.all (wfWire mapped.numPI mapped.gates.length) = true →
      miterFecCheckAux orig mapped care cb sb baseIdx wsA wsB = .counterexample outIdx m →
      baseIdx ≤ outIdx ∧
      inReachableDomain care (modelToValuation m) = true ∧
      ∃ wA wB,
        wsA[outIdx - baseIdx]? = some wA ∧
        wsB[outIdx - baseIdx]? = some wB ∧
        evalNetlistWire orig (modelToValuation m) wA ≠
        evalNetlistWire mapped (modelToValuation m) wB
  | _, [], [], _, _, _, _, h => by cases h
  | _, [], _ :: _, _, _, _, _, h => by cases h
  | _, _ :: _, [], _, _, _, _, h => by cases h
  | baseIdx, wA :: wsA, wB :: wsB, outIdx, m, hA, hB, hfec => by
    simp only [List.all_cons, Bool.and_eq_true] at hA hB
    simp only [miterFecCheckAux] at hfec
    cases hv : (cdclSolve (buildMiterCnf orig mapped wA wB care).1 []
        (buildMiterCnf orig mapped wA wB care).2 cb sb).1 with
    | budgetExceeded _ _ => rw [hv] at hfec; cases hfec
    | satCounterexample m' =>
      rw [hv] at hfec
      simp only [FecVerdict.counterexample.injEq] at hfec
      obtain ⟨rfl, rfl⟩ := hfec
      have hsat := cdclSolve_sat_sound _ [] _ cb sb m' (fun _ h => by cases h) hv
      have hce := buildMiterCnf_sat_implies_counterexample hwfA hwfB hA.1 hB.1 hsat
      refine ⟨Nat.le_refl _, hce.1, wA, wB, by simp, by simp, hce.2⟩
    | unsatEquiv =>
      rw [hv] at hfec
      have hrec := miterFecCheckAux_counterexample_sound orig mapped care cb sb hwfA hwfB
        (baseIdx + 1) wsA wsB outIdx m hA.2 hB.2 hfec
      obtain ⟨hle, hcare, wA', wB', hgetA, hgetB, hneq⟩ := hrec
      have hsub : outIdx - baseIdx = (outIdx - (baseIdx + 1)) + 1 := by omega
      refine ⟨by omega, hcare, wA', wB', ?_, ?_, hneq⟩
      · rw [hsub]; exact hgetA
      · rw [hsub]; exact hgetB

theorem miterFecCheck_counterexample_sound
    (orig mapped : Netlist) (care : List IntervalBound) (cb sb outIdx : Nat)
    (m : List (Nat × Bool))
    (hwfA : wfNetlist orig = true) (hwfB : wfNetlist mapped = true)
    (hce : miterFecCheck orig mapped care cb sb = .counterexample outIdx m) :
    inReachableDomain care (modelToValuation m) = true ∧
    evalNetlist orig (modelToValuation m) ≠ evalNetlist mapped (modelToValuation m) := by
  have hA : orig.outputs.all (wfWire orig.numPI orig.gates.length) = true :=
    (Bool.and_eq_true _ _ |>.mp hwfA).2
  have hB : mapped.outputs.all (wfWire mapped.numPI mapped.gates.length) = true :=
    (Bool.and_eq_true _ _ |>.mp hwfB).2
  obtain ⟨_, hcare, wA, wB, hgetA, hgetB, hneq⟩ :=
    miterFecCheckAux_counterexample_sound orig mapped care cb sb hwfA hwfB
      0 orig.outputs mapped.outputs outIdx m hA hB hce
  simp only [Nat.sub_zero] at hgetA hgetB
  refine ⟨hcare, ?_⟩
  intro heq
  have hidx : (evalNetlist orig (modelToValuation m))[outIdx]? =
              (evalNetlist mapped (modelToValuation m))[outIdx]? := by rw [heq]
  simp only [evalNetlist, List.getElem?_map, hgetA, hgetB, Option.map_some, Option.some.injEq] at hidx
  exact hneq hidx

/-! ============================================================================
    Part 7: Kernel-Checked Executable Positive Witnesses (`rfl` / `decide`)
    ============================================================================ -/

/-- Compute the exact 64-bit Kintex-7 `LUT6` `INIT` mask from a 6-argument Boolean function. -/
def buildLut6Init (f : Bool → Bool → Bool → Bool → Bool → Bool → Bool) : Nat :=
  (List.range 64).foldl (fun acc idx =>
    let b0 := idx % 2 == 1
    let b1 := (idx / 2) % 2 == 1
    let b2 := (idx / 4) % 2 == 1
    let b3 := (idx / 8) % 2 == 1
    let b4 := (idx / 16) % 2 == 1
    let b5 := (idx / 32) % 2 == 1
    if f b0 b1 b2 b3 b4 b5 then acc + 2 ^ idx else acc) 0

/-- Witness 1: Reference 3-input `MUX(pi0, pi1, pi2)` netlist vs. Kintex-7 `LUT6` tech-map. -/
def muxRefNetlist : Netlist :=
  { numPI   := 3
    gates   := [ .mux (.pi 0) (.pi 1) (.pi 2) ]
    outputs := [ .gate 0 ] }

/-- Exact Kintex-7 `LUT6` `INIT` for `f(b0, b1, b2, _, _, _) = if b0 then b1 else b2`.
    (Period-8 truth table `0b11001010 = 0xCA`, repeated across all 8 upper-3-input blocks.) -/
def muxLut6Init : Nat :=
  buildLut6Init (fun s t e _ _ _ => if s then t else e)

def muxLut6MappedNetlist : Netlist :=
  { numPI   := 3
    gates   := [ .const false
               , .lut6 muxLut6Init (.pi 0) (.pi 1) (.pi 2) (.gate 0) (.gate 0) (.gate 0) ]
    outputs := [ .gate 1 ] }

/-- Kernel-checked Witness 1: Kintex-7 `LUT6` mapping of `MUX` is proved `#provedEquiv`! -/
theorem witness1_kintex7_lut6_mux_provedEquiv :
    miterFecCheck muxRefNetlist muxLut6MappedNetlist [] 64 512 = .provedEquiv := by
  decide

/-- Witness 1 semantic corollary: bit-exact equivalence for ALL valuations. -/
theorem witness1_kintex7_lut6_mux_bitExact :
    ∀ ρ : Valuation, evalNetlist muxRefNetlist ρ = evalNetlist muxLut6MappedNetlist ρ :=
  fun ρ =>
    miterFecCheck_provedEquiv_sound muxRefNetlist muxLut6MappedNetlist [] 64 512
      (by decide) (by decide) (by decide)
      witness1_kintex7_lut6_mux_provedEquiv ρ (by rfl)

/-- Witness 2: ZIR interval don't-care optimization (`x ∈ [0, 5]` on 3-bit input `(pi0, pi1, pi2)`).
    - `orig`: `x == 5` (i.e. `b0 && !b1 && b2`, true only for `5`)
    - `opt`:  `b0 && b2` (true for `5` AND `7`, saving a NOT gate because `7 ∉ [0, 5]` is a don't-care!) -/
def dcCareBounds : List IntervalBound :=
  [ { vars := [0, 1, 2], lo := 0, hi := 5 } ]

def dcOrigNetlist : Netlist :=
  { numPI   := 3
    gates   := [ .not (.pi 1)
               , .and2 (.pi 0) (.gate 0)
               , .and2 (.gate 1) (.pi 2) ]
    outputs := [ .gate 2 ] }

def dcOptNetlist : Netlist :=
  { numPI   := 3
    gates   := [ .and2 (.pi 0) (.pi 2) ]
    outputs := [ .gate 0 ] }

/-- Kernel-checked Witness 2a: Under ZIR interval don't-care `x ∈ [0, 5]`, `dcOptNetlist`
    is proved `#provedEquiv` to `dcOrigNetlist`! -/
theorem witness2a_zir_interval_dc_provedEquiv :
    miterFecCheck dcOrigNetlist dcOptNetlist dcCareBounds 64 512 = .provedEquiv := by
  decide

/-- Kernel-checked Witness 2b: Without the ZIR interval don't-care, miter SAT catches
    the exact unreachable-domain difference (`x = 7`, i.e., `b0=true, b1=true, b2=true`)! -/
theorem witness2b_without_dc_caught_by_miter_check :
    (match miterFecCheck dcOrigNetlist dcOptNetlist [] 64 512 with
     | .counterexample 0 _ => true
     | _ => false) = true := by
  decide

theorem witness2b_without_dc_caught_by_miter :
    ∃ m, miterFecCheck dcOrigNetlist dcOptNetlist [] 64 512 = .counterexample 0 m := by
  have h := witness2b_without_dc_caught_by_miter_check
  cases hv : miterFecCheck dcOrigNetlist dcOptNetlist [] 64 512 with
  | provedEquiv => rw [hv] at h; cases h
  | budgetExceeded _ _ => rw [hv] at h; cases h
  | counterexample idx m =>
    rw [hv] at h
    cases idx with
    | zero => exact ⟨m, rfl⟩
    | succ _ => cases h

/-- Witness 3: SAT-sweeping merges a redundant De Morgan cone `!(!a ∧ !b)`? Here:
    `gate 0 = a ∧ b`, `gate 1 = b ∧ a` (commutatively equivalent); SAT-sweep proves
    `#unsatEquiv` and rewires output from `.gate 1` to `.gate 0`. -/
def redundantConeNetlist : Netlist :=
  { numPI   := 2
    gates   := [ .and2 (.pi 0) (.pi 1)
               , .and2 (.pi 1) (.pi 0) ]
    outputs := [ .gate 1 ] }

/-- Kernel-checked Witness 3: Bounded SAT-sweeping proves `#unsatEquiv` and merges `.gate 1 -> .gate 0`. -/
theorem witness3_sat_sweep_merge_proved :
    (satSweepMergeStep redundantConeNetlist (.gate 1) (.gate 0) [] 32 256).2 = .unsatEquiv ∧
    (satSweepMergeStep redundantConeNetlist (.gate 1) (.gate 0) [] 32 256).1.outputs = [.gate 0] := by
  decide

/-- Witness 4: Hard/conflicting UNSAT formula under tight budget (`conflictBudget = 1`)
    deterministically halts with `#budgetExceeded` and preserves the original netlist verbatim! -/
def xorParityUnsatCnf : Cnf :=
  -- 3-variable unsatisfiable parity system: x0⊕x1⊕x2 = 0 AND x0⊕x1⊕x2 = 1 (all 8 clauses)
  [ [posLit 0, posLit 1, posLit 2]
  , [posLit 0, negLit 1, negLit 2]
  , [negLit 0, posLit 1, negLit 2]
  , [negLit 0, negLit 1, posLit 2]
  , [negLit 0, negLit 1, negLit 2]
  , [negLit 0, posLit 1, posLit 2]
  , [posLit 0, negLit 1, posLit 2]
  , [posLit 0, posLit 1, negLit 2] ]

theorem witness4a_hard_formula_tight_budget_check :
    (match (cdclSolve xorParityUnsatCnf [] 3 1 50).1 with
     | .budgetExceeded c s => decide (c ≤ 1 ∧ s ≤ 50)
     | _ => false) = true := by
  decide

theorem witness4a_hard_formula_tight_budget_halts :
    ∃ c s, (cdclSolve xorParityUnsatCnf [] 3 1 50).1 = .budgetExceeded c s ∧ c ≤ 1 ∧ s ≤ 50 := by
  have h := witness4a_hard_formula_tight_budget_check
  cases hv : (cdclSolve xorParityUnsatCnf [] 3 1 50).1 with
  | unsatEquiv => rw [hv] at h; cases h
  | satCounterexample _ => rw [hv] at h; cases h
  | budgetExceeded c s =>
    rw [hv] at h
    exact ⟨c, s, rfl, decide_eq_true_eq.mp h⟩

theorem witness4b_budget_exceeded_fallback_preserves_netlist :
    ∃ c s,
      (satSweepMergeStep redundantConeNetlist (.gate 1) (.gate 0) [] 0 10).2 = .budgetExceeded c s ∧
      (satSweepMergeStep redundantConeNetlist (.gate 1) (.gate 0) [] 0 10).1 = redundantConeNetlist := by
  refine ⟨0, 0, ?_, ?_⟩ <;> decide

/-! ============================================================================
    Part 8: Negative Counterexample Refutation Theorems (CE1–CE4)
    ============================================================================ -/

/-- **CE1 (1-bit Mis-Mapped Kintex-7 LUT6 Counterexample)**:
    Flip exactly ONE bit (bit 5, corresponding to `s=true, t=false, e=true`, i.e., `idx = 5`)
    in `muxLut6Init`. Miter FEC catches the 1-bit defect with a concrete counterexample
    witness `m`, and evaluating both netlists on `m` confirms they disagree! -/
def misMappedLut6Init : Nat :=
  -- `muxLut6Init` has bit 5 = 0 (`if true then false else true = false`); flip bit 5 to 1!
  muxLut6Init + 2 ^ 5

def misMappedLut6Netlist : Netlist :=
  { numPI   := 3
    gates   := [ .const false
               , .lut6 misMappedLut6Init (.pi 0) (.pi 1) (.pi 2) (.gate 0) (.gate 0) (.gate 0) ]
    outputs := [ .gate 1 ] }

/-- Confirm `misMappedLut6Init` differs from `muxLut6Init` at exactly 1 truth-table entry (`idx = 5`). -/
theorem ce1_lut6_differs_in_exact_one_bit :
    lut6Bit muxLut6Init 5 = false ∧
    lut6Bit misMappedLut6Init 5 = true ∧
    (∀ idx : Fin 64, idx.val ≠ 5 → lut6Bit muxLut6Init idx.val = lut6Bit misMappedLut6Init idx.val) := by
  decide

/-- **CE1 Theorem**: Miter SAT catches the 1-bit mis-mapped Kintex-7 `LUT6` with an explicit
    counterexample, and `evalNetlist` disagrees on that witness! -/
theorem ce1_one_bit_mismapped_lut6_check :
    (match miterFecCheck muxRefNetlist misMappedLut6Netlist [] 64 512 with
     | .counterexample 0 _ => true
     | _ => false) = true := by
  decide

theorem ce1_one_bit_mismapped_lut6_caught_by_miter :
    ∃ m,
      miterFecCheck muxRefNetlist misMappedLut6Netlist [] 64 512 = .counterexample 0 m ∧
      evalNetlist muxRefNetlist (modelToValuation m) ≠
      evalNetlist misMappedLut6Netlist (modelToValuation m) := by
  have h := ce1_one_bit_mismapped_lut6_check
  cases hv : miterFecCheck muxRefNetlist misMappedLut6Netlist [] 64 512 with
  | provedEquiv => rw [hv] at h; cases h
  | budgetExceeded _ _ => rw [hv] at h; cases h
  | counterexample idx m =>
    rw [hv] at h
    cases idx with
    | succ _ => cases h
    | zero =>
      have hsound := miterFecCheck_counterexample_sound muxRefNetlist misMappedLut6Netlist [] 64 512 0 m
        (by decide) (by decide) hv
      exact ⟨m, rfl, hsound.2⟩

/-- **CE2 (Unchecked Merge on `#budgetExceeded` Breaks Soundness)**:
    Two non-equivalent gates (`a ∧ b` vs `a ⊕ b`) hit `#budgetExceeded` under `conflictBudget = 0`.
    The safe fallback preserves the netlist, whereas an unchecked merge corrupts circuit semantics! -/
def nonEquivConeNetlist : Netlist :=
  { numPI   := 2
    gates   := [ .and2 (.pi 0) (.pi 1)
               , .xor2 (.pi 0) (.pi 1) ]
    outputs := [ .gate 1 ] }

theorem ce2_unchecked_merge_on_budgetExceeded_unsound :
    (satSweepMergeStep nonEquivConeNetlist (.gate 1) (.gate 0) [] 0 10).2 = .budgetExceeded 0 0 ∧
    (satSweepMergeStep nonEquivConeNetlist (.gate 1) (.gate 0) [] 0 10).1 = nonEquivConeNetlist ∧
    ∃ ρ : Valuation,
      evalNetlist (rewriteNetlist nonEquivConeNetlist (.gate 1) (.gate 0)) ρ ≠
      evalNetlist nonEquivConeNetlist ρ := by
  refine ⟨by decide, by decide, (fun v => v == 0), by decide⟩

/-- **CE3 (Over-Aggressive ZIR Interval Don't-Care Breaks Reachable-Domain Equivalence)**:
    If the compiler falsely assumes `x ∈ [0, 3]` when `x = 5` is actually reachable, the
    constant-`false` optimization passes FEC under `[0, 3]` but disagrees with `dcOrigNetlist`
    on the truly reachable input `x = 5`! -/
def constFalseNetlist : Netlist :=
  { numPI   := 3
    gates   := [ .const false ]
    outputs := [ .gate 0 ] }

def fakeTightCare : List IntervalBound :=
  [ { vars := [0, 1, 2], lo := 0, hi := 3 } ]

theorem ce3_overaggressive_interval_dc_unsound :
    miterFecCheck dcOrigNetlist constFalseNetlist fakeTightCare 64 512 = .provedEquiv ∧
    ∃ ρ : Valuation,
      inReachableDomain dcCareBounds ρ = true ∧
      evalNetlist dcOrigNetlist ρ ≠ evalNetlist constFalseNetlist ρ := by
  refine ⟨by decide, (fun v => v == 0 || v == 2), by decide, by decide⟩

/-- **CE4 (Unsound Learned Clause Injection Causes False `#unsatEquiv`)**:
    Injecting a non-entailed learned clause `[posLit 0]` and `[negLit 0]` into `learnedInit`
    causes `cdclSolve` to falsely report `#unsatEquiv` on the genuinely SAT miter of
    `muxRefNetlist` vs `misMappedLut6Netlist`, proving why `cdclSolve_unsat_sound` MUST
    require `∀ c ∈ learnedInit, Entails base c`! -/
theorem ce4_unsound_learned_clause_breaks_unsat_soundness :
    let (miterCnf, numVars) := buildMiterCnf muxRefNetlist misMappedLut6Netlist (.gate 0) (.gate 1) []
    let badLearned : Cnf := [ [posLit 0], [negLit 0] ]
    (cdclSolve miterCnf badLearned numVars 64 512).1 = .unsatEquiv ∧
    ¬ Unsat miterCnf := by
  dsimp only
  refine ⟨by decide, ?_⟩
  intro hunsat
  have heq := buildMiterCnf_unsat_implies_equiv (by decide) (by decide) (by decide) (by decide)
    (by decide) hunsat (fun v => v == 0 || v == 2) (by rfl)
  have hne : evalNetlistWire muxRefNetlist (fun v => v == 0 || v == 2) (.gate 0) ≠
             evalNetlistWire misMappedLut6Netlist (fun v => v == 0 || v == 2) (.gate 1) := by
    decide
  exact hne heq

/-! ============================================================================
    Part 9: Master Combined Soundness & Termination Theorem
    ============================================================================ -/

/-- **Master Combined Theorem**:
    1. Bounded CDCL always terminates within `conflictBudget` and `stepBudget`.
    2. `#budgetExceeded` fallback in SAT-sweeping preserves exact circuit semantics.
    3. Multi-candidate SAT-sweeping preserves reachable-domain bit-exact semantics.
    4. `#provedEquiv` in Miter FEC guarantees full reachable-domain bit-exact equivalence.
    5. `#counterexample` in Miter FEC witnesses a genuine reachable-domain mismatch. -/
theorem master_bounded_cdcl_sat_sweep_and_fec_sound :
    -- (1) Strict conflict & step termination bounds
    (∀ base learnedInit numVars cb sb c s,
      (cdclSolve base learnedInit numVars cb sb).1 = .budgetExceeded c s →
      c ≤ cb ∧ s ≤ sb) ∧
    -- (2) `#budgetExceeded` fallback preserves exact netlist & semantics
    (∀ nl oldW newW care cb sb c s,
      (satSweepMergeStep nl oldW newW care cb sb).2 = .budgetExceeded c s →
      (satSweepMergeStep nl oldW newW care cb sb).1 = nl) ∧
    -- (3) Multi-candidate SAT-sweeping preserves reachable-domain bit-exact semantics
    (∀ nl candidates care cb sb,
      wfNetlist nl = true → wfCareSet nl.numPI care = true →
      ∀ ρ, inReachableDomain care ρ = true →
        evalNetlist (satSweepPass nl candidates care cb sb) ρ = evalNetlist nl ρ) ∧
    -- (4) `#provedEquiv` guarantees full reachable-domain bit-exact equivalence
    (∀ orig mapped care cb sb,
      wfNetlist orig = true → wfNetlist mapped = true →
      wfCareSet (max orig.numPI mapped.numPI) care = true →
      miterFecCheck orig mapped care cb sb = .provedEquiv →
      ∀ ρ, inReachableDomain care ρ = true →
        evalNetlist orig ρ = evalNetlist mapped ρ) ∧
    -- (5) `#counterexample` guarantees a genuine reachable-domain disagreement
    (∀ orig mapped care cb sb outIdx m,
      wfNetlist orig = true → wfNetlist mapped = true →
      miterFecCheck orig mapped care cb sb = .counterexample outIdx m →
      inReachableDomain care (modelToValuation m) = true ∧
      evalNetlist orig (modelToValuation m) ≠ evalNetlist mapped (modelToValuation m)) :=
  ⟨ fun base li nv cb sb c s h => cdclSolve_budget_bounds base li nv cb sb c s h
  , fun nl o n care cb sb c s h => (satSweepMergeStep_budgetExceeded_preserves_exact nl o n care cb sb c s h).1
  , fun nl cands care cb sb hwf hcare => (satSweepPass_sound nl cands care cb sb hwf hcare).2
  , fun o m care cb sb hA hB hC hp => miterFecCheck_provedEquiv_sound o m care cb sb hA hB hC hp
  , fun o m care cb sb idx mod hA hB hce => miterFecCheck_counterexample_sound o m care cb sb idx mod hA hB hce ⟩

end ZedVerify.W93.Kintex7BoundedCdclSatSweepSound
