/-!
# Bounded-Work Incremental CDCL SAT Solver Soundness for Kintex-7 LUT6 Miter Checking

Standalone zero-trust Lean 4 formalization (zero imports, zero axioms, zero sorry)
proving termination and end-to-end soundness of a bounded-work incremental CDCL SAT
solver used for Xilinx 7-Series Kintex-7 `LUT6` combinational equivalence / miter
checking:

1. **Exact Kintex-7 `LUT6` Tseitin Encoding & Miter Construction**:
   Every 6-input `LUT6` primitive (`64`-bit `INIT` truth table) is encoded into
   `64` exact `7`-literal CNF clauses. A miter combining two acyclic `LUT6`
   circuits over shared primary inputs and disjoint internal wires is proven
   equisatisfiable with non-equivalence.
2. **Resolution & Incremental Conflict-Driven Clause Learning (CDCL)**:
   Binary resolution and trail-based conflict-clause learning are proven
   semantically sound. Learned clauses derived under per-query assumptions
   remain entailed by the persistent base CNF and can be reused safely across
   incremental queries.
3. **Bounded-Work Termination & Fail-Safe `#unknown`**:
   The executable CDCL solver is structurally recursive on an explicit step
   budget and enforces a strict conflict budget (`conflictBudget`).
   - `.unsat` implies mathematical equivalence (`NetsEquiv n1 n2`),
   - `.sat ce` implies a valid counterexample (`evalNet n1 ce ≠ evalNet n2 ce`),
   - step-budget or conflict-budget exhaustion fails safe to `.unknown` (`#unknown`).
-/

namespace W105CdclConflictBudgetSound

/-! ## 1. Propositional Literals, Clauses, CNF, and Semantic Entailment -/

/-- A propositional literal over variable index `var` with Boolean polarity `pol`. -/
structure Lit where
  var : Nat
  pol : Bool
  deriving DecidableEq

/-- Logical negation of a literal. -/
def Lit.neg (l : Lit) : Lit :=
  { var := l.var, pol := !l.pol }

/-- Evaluate a literal under a total Boolean valuation `v`. -/
def evalLit (v : Nat → Bool) (l : Lit) : Bool :=
  v l.var == l.pol

theorem lit_neg_neg (l : Lit) : l.neg.neg = l := by
  cases l with
  | mk x p =>
    cases p <;> rfl

theorem evalLit_neg (v : Nat → Bool) (l : Lit) :
    evalLit v l.neg = !(evalLit v l) := by
  unfold evalLit Lit.neg
  cases h : v l.var <;> cases l.pol <;> rfl

theorem evalLit_eq_true_iff (v : Nat → Bool) (l : Lit) :
    evalLit v l = true ↔ v l.var = l.pol := by
  unfold evalLit
  exact beq_iff_eq

theorem evalLit_eq_false_iff (v : Nat → Bool) (l : Lit) :
    evalLit v l = false ↔ v l.var ≠ l.pol := by
  unfold evalLit
  exact beq_eq_false_iff_ne

/-- A disjunctive clause of literals. -/
abbrev Clause := List Lit

/-- A conjunctive normal form (CNF) formula. -/
abbrev CNF := List Clause

/-- Evaluate a clause (disjunction of literals) under `v`. -/
def evalClause (v : Nat → Bool) (c : Clause) : Bool :=
  c.any (evalLit v)

/-- Evaluate a CNF formula (conjunction of clauses) under `v`. -/
def evalCNF (v : Nat → Bool) (f : CNF) : Bool :=
  f.all (evalClause v)

/-- A CNF formula is satisfiable if some total valuation evaluates it to `true`. -/
def Satisfiable (f : CNF) : Prop :=
  ∃ v, evalCNF v f = true

/-- A CNF formula is unsatisfiable if every total valuation evaluates it to `false`. -/
def Unsatisfiable (f : CNF) : Prop :=
  ∀ v, evalCNF v f = false

/-- Semantic entailment: every model of `f` satisfies clause `c`. -/
def Entails (f : CNF) (c : Clause) : Prop :=
  ∀ v, evalCNF v f = true → evalClause v c = true

/-- Pointwise semantic entailment for a database of learned clauses. -/
def EntailsAll (f g : CNF) : Prop :=
  ∀ c, c ∈ g → Entails f c

theorem evalClause_eq_true_iff (v : Nat → Bool) (c : Clause) :
    evalClause v c = true ↔ ∃ l ∈ c, evalLit v l = true := by
  unfold evalClause
  exact List.any_eq_true

theorem evalClause_eq_false_iff (v : Nat → Bool) (c : Clause) :
    evalClause v c = false ↔ ∀ l ∈ c, evalLit v l = false := by
  unfold evalClause
  rw [List.any_eq_false]
  simp only [Bool.not_eq_true]

theorem evalCNF_eq_true_iff (v : Nat → Bool) (f : CNF) :
    evalCNF v f = true ↔ ∀ c ∈ f, evalClause v c = true := by
  unfold evalCNF
  exact List.all_eq_true

theorem evalCNF_append (v : Nat → Bool) (f g : CNF) :
    evalCNF v (f ++ g) = (evalCNF v f && evalCNF v g) := by
  unfold evalCNF
  exact List.all_append

theorem evalCNF_nil (v : Nat → Bool) : evalCNF v [] = true := rfl

theorem evalCNF_cons (v : Nat → Bool) (c : Clause) (f : CNF) :
    evalCNF v (c :: f) = (evalClause v c && evalCNF v f) := rfl

theorem entails_mem {f : CNF} {c : Clause} (hc : c ∈ f) : Entails f c := by
  intro v hv
  exact (evalCNF_eq_true_iff v f).mp hv c hc

theorem entailsAll_nil (f : CNF) : EntailsAll f [] := by
  intro c hc
  cases hc

theorem entailsAll_cons {f : CNF} {c : Clause} {g : CNF}
    (hc : Entails f c) (hg : EntailsAll f g) : EntailsAll f (c :: g) := by
  intro d hd
  cases hd with
  | head => exact hc
  | tail _ hmem => exact hg d hmem

/-- Appending semantically entailed learned clauses preserves exact CNF semantics. -/
theorem evalCNF_append_entailed (v : Nat → Bool) {f learned : CNF}
    (hl : EntailsAll f learned) :
    evalCNF v (f ++ learned) = evalCNF v f := by
  rw [evalCNF_append]
  cases hf : evalCNF v f with
  | false => rfl
  | true =>
    have hlearn : evalCNF v learned = true := by
      rw [evalCNF_eq_true_iff]
      intro c hc
      exact hl c hc v hf
    rw [hlearn]
    rfl

/-! ## 2. Binary Resolution & Conflict-Clause Derivation Soundness -/

/-- Binary resolution of clauses `c1` and `c2` on pivot literal `p`. -/
def resolveLit (c1 c2 : Clause) (p : Lit) : Clause :=
  (c1.filter (fun l => l != p)) ++ (c2.filter (fun l => l != p.neg))

/-- **Theorem 1 (Resolution Soundness)**:
    Binary resolution on any pivot literal `p` preserves semantic entailment. -/
theorem resolveLit_sound {f : CNF} {c1 c2 : Clause} {p : Lit}
    (h1 : Entails f c1) (h2 : Entails f c2) :
    Entails f (resolveLit c1 c2 p) := by
  intro v hv
  rw [evalClause_eq_true_iff]
  cases hp : evalLit v p with
  | true =>
    have h2v : evalClause v c2 = true := h2 v hv
    obtain ⟨l, hlmem, hleval⟩ := (evalClause_eq_true_iff v c2).mp h2v
    have hne : l ≠ p.neg := by
      intro heq
      rw [heq, evalLit_neg, hp] at hleval
      cases hleval
    refine ⟨l, ?_, hleval⟩
    unfold resolveLit
    apply List.mem_append_right
    rw [List.mem_filter]
    exact ⟨hlmem, bne_iff_ne.mpr hne⟩
  | false =>
    have h1v : evalClause v c1 = true := h1 v hv
    obtain ⟨l, hlmem, hleval⟩ := (evalClause_eq_true_iff v c1).mp h1v
    have hne : l ≠ p := by
      intro heq
      rw [heq, hp] at hleval
      cases hleval
    refine ⟨l, ?_, hleval⟩
    unfold resolveLit
    apply List.mem_append_left
    rw [List.mem_filter]
    exact ⟨hlmem, bne_iff_ne.mpr hne⟩

/-- Inductive resolution derivation tree from a base CNF formula `f`. -/
inductive ResDerived (f : CNF) : Clause → Prop where
  | mem {c : Clause} : c ∈ f → ResDerived f c
  | res {c1 c2 : Clause} (p : Lit) :
      ResDerived f c1 → ResDerived f c2 → ResDerived f (resolveLit c1 c2 p)

/-- **Theorem 2 (Resolution Derivation Soundness)**:
    Every clause derivable by repeated resolution is semantically entailed by `f`. -/
theorem resDerived_sound {f : CNF} {c : Clause} (h : ResDerived f c) :
    Entails f c := by
  induction h with
  | mem hc => exact entails_mem hc
  | res _ _ _ ih1 ih2 => exact resolveLit_sound ih1 ih2

/-- **Theorem 3 (Empty-Clause Refutation Soundness)**:
    Deriving the empty clause `[]` proves `Unsatisfiable f`. -/
theorem resDerived_empty_unsat {f : CNF} (h : ResDerived f []) :
    Unsatisfiable f := by
  intro v
  cases hf : evalCNF v f with
  | false => rfl
  | true =>
    have hempty : evalClause v [] = true := resDerived_sound h v hf
    cases hempty

/-! ## 3. Incremental CDCL Trail, Unit Propagation, Conflict Learning & Backtracking -/

/-- A trail entry is either a branching decision or a unit-propagated literal. -/
inductive TrailEntry where
  | decision (lit : Lit)
  | propagated (lit : Lit)
  deriving DecidableEq

/-- Extract the underlying literal of a trail entry. -/
def TrailEntry.lit : TrailEntry → Lit
  | .decision l => l
  | .propagated l => l

/-- Solver assignment trail stored newest-entry-first (stack discipline). -/
abbrev Trail := List TrailEntry

/-- Look up the assigned Boolean value of variable `x` on the trail. -/
def trailLookup : Trail → Nat → Option Bool
  | [], _ => none
  | e :: rest, x => if e.lit.var == x then some e.lit.pol else trailLookup rest x

/-- Evaluate a literal under a partial trail assignment. -/
def evalLitPartial (t : Trail) (l : Lit) : Option Bool :=
  match trailLookup t l.var with
  | none => none
  | some b => some (b == l.pol)

/-- Convert a trail into a total valuation (defaulting unassigned variables to `false`). -/
def trailToVal (t : Trail) (x : Nat) : Bool :=
  (trailLookup t x).getD false

/-- Extract all decision literals on the trail (newest first). -/
def decisionLits : Trail → List Lit
  | [] => []
  | .decision l :: rest => l :: decisionLits rest
  | .propagated _ :: rest => decisionLits rest

/-- Evaluate a conjunction of literals under total valuation `v`. -/
def evalAllLits (v : Nat → Bool) (ls : List Lit) : Bool :=
  ls.all (evalLit v)

/-- Encode incremental assumptions as unit clauses. -/
def assumpClauses (assumps : List Lit) : CNF :=
  assumps.map (fun l => [l])

theorem evalAllLits_eq_true_iff (v : Nat → Bool) (ls : List Lit) :
    evalAllLits v ls = true ↔ ∀ l ∈ ls, evalLit v l = true := by
  unfold evalAllLits
  exact List.all_eq_true

theorem evalCNF_assumpClauses (v : Nat → Bool) (assumps : List Lit) :
    evalCNF v (assumpClauses assumps) = evalAllLits v assumps := by
  induction assumps with
  | nil => rfl
  | cons l ls ih =>
    simp only [assumpClauses, List.map_cons, evalCNF_cons, evalClause, List.any_cons,
      List.any_nil, Bool.or_false, evalAllLits, List.all_cons]
    exact congrArg (evalLit v l && ·) ih

/-- Trail invariant 1: no variable is assigned more than once on the trail. -/
def TrailNoDup : Trail → Prop
  | [] => True
  | e :: rest => trailLookup rest e.lit.var = none ∧ TrailNoDup rest

/-- Trail invariant 2: every propagated literal is semantically implied by
    `base`, `assumps`, and the earlier decision literals on the trail. -/
def TrailValid (base : CNF) (assumps : List Lit) : Trail → Prop
  | [] => True
  | .decision _ :: rest => TrailValid base assumps rest
  | .propagated l :: rest =>
      TrailValid base assumps rest ∧
      ∀ v, evalCNF v base = true → evalAllLits v assumps = true →
        evalAllLits v (decisionLits rest) = true → evalLit v l = true

/-- **Theorem 4 (Trail Agreement with Total Models)**:
    Under `TrailValid`, any model of `base`, `assumps`, and `decisionLits t`
    agrees with every variable assigned on `t`. -/
theorem trailValid_agrees {base : CNF} {assumps : List Lit} {t : Trail}
    (ht : TrailValid base assumps t) {v : Nat → Bool}
    (hb : evalCNF v base = true)
    (ha : evalAllLits v assumps = true)
    (hd : evalAllLits v (decisionLits t) = true) :
    ∀ x b, trailLookup t x = some b → v x = b := by
  induction t with
  | nil =>
    intro x b h
    cases h
  | cons e rest ih =>
    cases e with
    | decision l =>
      have hd_head : evalLit v l = true := by
        have := (evalAllLits_eq_true_iff v (l :: decisionLits rest)).mp hd
        exact this l List.mem_cons_self
      have hd_rest : evalAllLits v (decisionLits rest) = true := by
        rw [evalAllLits_eq_true_iff]
        intro l' hl'
        exact (evalAllLits_eq_true_iff v (l :: decisionLits rest)).mp hd l' (List.mem_cons_of_mem l hl')
      intro x b hlk
      simp only [trailLookup, TrailEntry.lit] at hlk
      by_cases hx : (l.var == x) = true
      · simp only [hx, ite_true, Option.some.injEq] at hlk
        have hxeq : l.var = x := beq_iff_eq.mp hx
        rw [← hxeq, ← hlk]
        exact (evalLit_eq_true_iff v l).mp hd_head
      · simp only [hx] at hlk
        exact ih ht hd_rest x b hlk
    | propagated l =>
      obtain ⟨hrest, himp⟩ := ht
      have hl_true : evalLit v l = true := himp v hb ha hd
      intro x b hlk
      simp only [trailLookup, TrailEntry.lit] at hlk
      by_cases hx : (l.var == x) = true
      · simp only [hx, ite_true, Option.some.injEq] at hlk
        have hxeq : l.var = x := beq_iff_eq.mp hx
        rw [← hxeq, ← hlk]
        exact (evalLit_eq_true_iff v l).mp hl_true
      · simp only [hx] at hlk
        exact ih hrest hd x b hlk

theorem evalLitPartial_some_false_implies {t : Trail} {l : Lit} {v : Nat → Bool}
    (hag : ∀ x b, trailLookup t x = some b → v x = b)
    (hf : evalLitPartial t l = some false) :
    evalLit v l = false := by
  unfold evalLitPartial at hf
  cases hlk : trailLookup t l.var with
  | none =>
    rw [hlk] at hf
    cases hf
  | some b =>
    rw [hlk] at hf
    simp only [Option.some.injEq] at hf
    have hv : v l.var = b := hag l.var b hlk
    unfold evalLit
    rw [hv]
    exact hf

/-- Classification of a clause under a partial trail assignment. -/
inductive ClauseStatus where
  | satisfied
  | conflict
  | unit (l : Lit)
  | unresolved
  deriving DecidableEq

/-- Helper scanning a clause with an optional single unassigned literal candidate. -/
def analyzeClauseAux (t : Trail) : Clause → Option Lit → ClauseStatus
  | [], none => .conflict
  | [], some u => .unit u
  | l :: ls, cand =>
    match evalLitPartial t l with
    | some true => .satisfied
    | some false => analyzeClauseAux t ls cand
    | none =>
      match cand with
      | none => analyzeClauseAux t ls (some l)
      | some u =>
        if l == u then analyzeClauseAux t ls (some u)
        else .unresolved

/-- Classify a clause under partial trail `t` as satisfied, conflicting, unit, or unresolved. -/
def analyzeClause (t : Trail) (c : Clause) : ClauseStatus :=
  analyzeClauseAux t c none

theorem analyzeClauseAux_conflict {t : Trail} {cand : Option Lit} {c : Clause}
    (h : analyzeClauseAux t c cand = .conflict) :
    cand = none ∧ ∀ l ∈ c, evalLitPartial t l = some false := by
  induction c generalizing cand with
  | nil =>
    cases cand with
    | none => exact ⟨rfl, fun _ hm => by cases hm⟩
    | some u => simp [analyzeClauseAux] at h
  | cons l ls ih =>
    simp only [analyzeClauseAux] at h
    cases hl : evalLitPartial t l with
    | some b =>
      cases b with
      | true =>
        rw [hl] at h
        cases h
      | false =>
        rw [hl] at h
        obtain ⟨hcand, hrest⟩ := ih h
        refine ⟨hcand, ?_⟩
        intro l' hl'
        cases hl' with
        | head => exact hl
        | tail _ hm => exact hrest l' hm
    | none =>
      rw [hl] at h
      cases cand with
      | none =>
        obtain ⟨hcontra, _⟩ := ih h
        cases hcontra
      | some u =>
        by_cases heq : (l == u) = true
        · simp only [heq, ite_true] at h
          obtain ⟨hcontra, _⟩ := ih h
          cases hcontra
        · simp only [heq] at h
          cases h

theorem analyzeClause_conflict {t : Trail} {c : Clause}
    (h : analyzeClause t c = .conflict) :
    ∀ l ∈ c, evalLitPartial t l = some false :=
  (analyzeClauseAux_conflict h).2

theorem analyzeClauseAux_unit {t : Trail} {cand : Option Lit} {c : Clause} {u : Lit}
    (h : analyzeClauseAux t c cand = .unit u)
    (hcand : ∀ w, cand = some w → trailLookup t w.var = none) :
    trailLookup t u.var = none ∧
    (∀ w, cand = some w → w = u) ∧
    (∀ l ∈ c, l = u ∨ evalLitPartial t l = some false) := by
  induction c generalizing cand with
  | nil =>
    cases cand with
    | none => simp [analyzeClauseAux] at h
    | some w =>
      simp only [analyzeClauseAux, ClauseStatus.unit.injEq] at h
      subst h
      refine ⟨hcand w rfl, ?_, fun _ hm => by cases hm⟩
      intro w' hw'
      injection hw' with hww'
      exact hww'.symm
  | cons l ls ih =>
    simp only [analyzeClauseAux] at h
    cases hl : evalLitPartial t l with
    | some b =>
      cases b with
      | true =>
        rw [hl] at h
        cases h
      | false =>
        rw [hl] at h
        obtain ⟨hu, hw, hrest⟩ := ih h hcand
        refine ⟨hu, hw, ?_⟩
        intro l' hl'
        cases hl' with
        | head => exact Or.inr hl
        | tail _ hm => exact hrest l' hm
    | none =>
      rw [hl] at h
      have hlk_none : trailLookup t l.var = none := by
        unfold evalLitPartial at hl
        cases hlk : trailLookup t l.var with
        | none => rfl
        | some b =>
          rw [hlk] at hl
          cases hl
      cases cand with
      | none =>
        have hcand' : ∀ w, some l = some w → trailLookup t w.var = none := by
          intro w hw
          injection hw with hw
          rw [← hw]
          exact hlk_none
        obtain ⟨hu, hw, hrest⟩ := ih h hcand'
        have hlu : l = u := hw l rfl
        refine ⟨hu, (fun _ hnone => by cases hnone), ?_⟩
        intro l' hl'
        cases hl' with
        | head => exact Or.inl hlu
        | tail _ hm => exact hrest l' hm
      | some w =>
        by_cases heq : (l == w) = true
        · simp only [heq, ite_true] at h
          obtain ⟨hu, hw, hrest⟩ := ih h hcand
          have hwu : w = u := hw w rfl
          have hlw : l = w := beq_iff_eq.mp heq
          refine ⟨hu, hw, ?_⟩
          intro l' hl'
          cases hl' with
          | head => exact Or.inl (hlw.trans hwu)
          | tail _ hm => exact hrest l' hm
        · simp only [heq] at h
          cases h

theorem analyzeClause_unit {t : Trail} {c : Clause} {u : Lit}
    (h : analyzeClause t c = .unit u) :
    trailLookup t u.var = none ∧
    ∀ l ∈ c, l = u ∨ evalLitPartial t l = some false := by
  obtain ⟨hu, _, hall⟩ := analyzeClauseAux_unit h (fun _ hc => by cases hc)
  exact ⟨hu, hall⟩

/-- **Theorem 5 (Unit Propagation Soundness)**:
    If a clause `c` entailed by `base ++ assumpClauses assumps` is unit with
    unassigned literal `u` under `t`, propagating `u` preserves `TrailValid` and `TrailNoDup`. -/
theorem unit_prop_preserves_valid {base : CNF} {assumps : List Lit} {t : Trail}
    {c : Clause} {u : Lit}
    (hnd : TrailNoDup t)
    (ht : TrailValid base assumps t)
    (hc : Entails (base ++ assumpClauses assumps) c)
    (hunit : analyzeClause t c = .unit u) :
    TrailNoDup (.propagated u :: t) ∧ TrailValid base assumps (.propagated u :: t) := by
  obtain ⟨hunassigned, hall⟩ := analyzeClause_unit hunit
  refine ⟨⟨hunassigned, hnd⟩, ⟨ht, ?_⟩⟩
  intro v hb ha hd
  have hba : evalCNF v (base ++ assumpClauses assumps) = true := by
    rw [evalCNF_append, evalCNF_assumpClauses, hb, ha]
    rfl
  have hcv : evalClause v c = true := hc v hba
  obtain ⟨l, hlmem, hltrue⟩ := (evalClause_eq_true_iff v c).mp hcv
  cases hall l hlmem with
  | inl heq =>
    rw [← heq]
    exact hltrue
  | inr hfalse =>
    have hag := trailValid_agrees ht hb ha hd
    have hlf := evalLitPartial_some_false_implies hag hfalse
    rw [hlf] at hltrue
    cases hltrue

/-- Conflict-driven learned clause: negation of all active decision literals and assumptions.
    Including negated assumptions ensures the learned clause is entailed by `base` alone,
    making it reusable across incremental queries with different assumptions. -/
def learnedClause (assumps : List Lit) (t : Trail) : Clause :=
  (decisionLits t ++ assumps).map Lit.neg

/-- **Theorem 6 (Incremental Conflict-Clause Learning Soundness)**:
    Whenever a clause entailed by `base ++ assumpClauses assumps` conflicts with
    a valid trail `t`, `learnedClause assumps t` is semantically entailed by `base` alone. -/
theorem conflict_learned_clause_entails {base : CNF} {assumps : List Lit} {t : Trail}
    {c : Clause}
    (ht : TrailValid base assumps t)
    (hc : Entails (base ++ assumpClauses assumps) c)
    (hconf : analyzeClause t c = .conflict) :
    Entails base (learnedClause assumps t) := by
  intro v hb
  rw [evalClause_eq_true_iff]
  by_cases hda : evalAllLits v (decisionLits t ++ assumps) = true
  · have hda_all := (evalAllLits_eq_true_iff v (decisionLits t ++ assumps)).mp hda
    have hd : evalAllLits v (decisionLits t) = true := by
      rw [evalAllLits_eq_true_iff]
      intro l hl
      exact hda_all l (List.mem_append_left assumps hl)
    have ha : evalAllLits v assumps = true := by
      rw [evalAllLits_eq_true_iff]
      intro l hl
      exact hda_all l (List.mem_append_right (decisionLits t) hl)
    have hba : evalCNF v (base ++ assumpClauses assumps) = true := by
      rw [evalCNF_append, evalCNF_assumpClauses, hb, ha]
      rfl
    have hcv : evalClause v c = true := hc v hba
    obtain ⟨l, hlmem, hltrue⟩ := (evalClause_eq_true_iff v c).mp hcv
    have hag := trailValid_agrees ht hb ha hd
    have hlf := evalLitPartial_some_false_implies hag (analyzeClause_conflict hconf l hlmem)
    rw [hlf] at hltrue
    cases hltrue
  · have hfalse : evalAllLits v (decisionLits t ++ assumps) = false := by
      cases hval : evalAllLits v (decisionLits t ++ assumps) with
      | false => rfl
      | true => exact absurd hval hda
    unfold evalAllLits at hfalse
    obtain ⟨l, hlmem, hlf⟩ := List.all_eq_false.mp hfalse
    refine ⟨l.neg, ?_, ?_⟩
    · unfold learnedClause
      exact List.mem_map.mpr ⟨l, hlmem, rfl⟩
    · rw [evalLit_neg]
      cases hlv : evalLit v l with
      | false => rfl
      | true => exact absurd hlv hlf

/-- **Theorem 7 (Level-0 Conflict Implies Unsatisfiability)**:
    If a conflict occurs with no active decisions (`decisionLits t = []`),
    then `base ++ assumpClauses assumps` is unsatisfiable. -/
theorem level0_conflict_unsat {base : CNF} {assumps : List Lit} {t : Trail}
    {c : Clause}
    (ht : TrailValid base assumps t)
    (hc : Entails (base ++ assumpClauses assumps) c)
    (hconf : analyzeClause t c = .conflict)
    (hnoDec : decisionLits t = []) :
    Unsatisfiable (base ++ assumpClauses assumps) := by
  intro v
  cases hba : evalCNF v (base ++ assumpClauses assumps) with
  | false => rfl
  | true =>
    rw [evalCNF_append, evalCNF_assumpClauses] at hba
    have hb : evalCNF v base = true := (Bool.and_eq_true _ _).mp hba |>.1
    have ha : evalAllLits v assumps = true := (Bool.and_eq_true _ _).mp hba |>.2
    have hd : evalAllLits v (decisionLits t) = true := by
      rw [hnoDec]
      rfl
    have hcv : evalClause v c = true := by
      apply hc v
      rw [evalCNF_append, evalCNF_assumpClauses, hb, ha]
      rfl
    obtain ⟨l, hlmem, hltrue⟩ := (evalClause_eq_true_iff v c).mp hcv
    have hag := trailValid_agrees ht hb ha hd
    have hlf := evalLitPartial_some_false_implies hag (analyzeClause_conflict hconf l hlmem)
    rw [hlf] at hltrue
    cases hltrue

/-- Backtrack the trail to the most recent decision literal, returning `(d, rest)`. -/
def backtrackToLastDecision : Trail → Option (Lit × Trail)
  | [] => none
  | .decision l :: rest => some (l, rest)
  | .propagated _ :: rest => backtrackToLastDecision rest

theorem backtrack_none_implies_no_decisions {t : Trail}
    (h : backtrackToLastDecision t = none) :
    decisionLits t = [] := by
  induction t with
  | nil => rfl
  | cons e rest ih =>
    cases e with
    | decision l => simp [backtrackToLastDecision] at h
    | propagated l =>
      simp only [decisionLits]
      exact ih h

theorem backtrack_some_props {base : CNF} {assumps : List Lit} {t rest : Trail} {d : Lit}
    (hnd : TrailNoDup t)
    (ht : TrailValid base assumps t)
    (hbt : backtrackToLastDecision t = some (d, rest)) :
    TrailNoDup rest ∧
    TrailValid base assumps rest ∧
    trailLookup rest d.var = none ∧
    decisionLits t = d :: decisionLits rest := by
  induction t with
  | nil => cases hbt
  | cons e tl ih =>
    cases e with
    | decision l =>
      simp only [backtrackToLastDecision, Option.some.injEq, Prod.mk.injEq] at hbt
      obtain ⟨hld, htlr⟩ := hbt
      subst hld
      subst htlr
      exact ⟨hnd.2, ht, hnd.1, rfl⟩
    | propagated l =>
      simp only [backtrackToLastDecision] at hbt
      exact ih hnd.2 ht.1 hbt

/-- **Theorem 8 (Conflict-Driven Backtracking Preserves Trail Soundness)**:
    When a conflict triggers backtracking to `(d, rest)` and flipping `d` to
    `.propagated d.neg`, both `TrailNoDup` and `TrailValid` are preserved. -/
theorem backtrack_flip_preserves_valid {base : CNF} {assumps : List Lit}
    {t rest : Trail} {c : Clause} {d : Lit}
    (hnd : TrailNoDup t)
    (ht : TrailValid base assumps t)
    (hc : Entails (base ++ assumpClauses assumps) c)
    (hconf : analyzeClause t c = .conflict)
    (hbt : backtrackToLastDecision t = some (d, rest)) :
    TrailNoDup (.propagated d.neg :: rest) ∧
    TrailValid base assumps (.propagated d.neg :: rest) := by
  obtain ⟨hnd_r, ht_r, hlk_d, hdec_eq⟩ := backtrack_some_props hnd ht hbt
  have hlk_neg : trailLookup rest d.neg.var = none := hlk_d
  refine ⟨⟨hlk_neg, hnd_r⟩, ⟨ht_r, ?_⟩⟩
  intro v hb ha hd_r
  rw [evalLit_neg]
  cases hdval : evalLit v d with
  | false => rfl
  | true =>
    have hd_full : evalAllLits v (decisionLits t) = true := by
      rw [hdec_eq]
      simp only [evalAllLits, List.all_cons, hdval, Bool.true_and]
      exact hd_r
    have hba : evalCNF v (base ++ assumpClauses assumps) = true := by
      rw [evalCNF_append, evalCNF_assumpClauses, hb, ha]
      rfl
    have hcv : evalClause v c = true := hc v hba
    obtain ⟨l, hlmem, hltrue⟩ := (evalClause_eq_true_iff v c).mp hcv
    have hag := trailValid_agrees ht hb ha hd_full
    have hlf := evalLitPartial_some_false_implies hag (analyzeClause_conflict hconf l hlmem)
    rw [hlf] at hltrue
    cases hltrue

/-! ## 4. Bounded-Work Incremental CDCL Solver & Termination / Soundness -/

/-- Three-valued bounded-work CDCL solver outcome (`#unknown` on budget exhaustion). -/
inductive SolverResult where
  | sat (model : Nat → Bool)
  | unsat
  | unknown

/-- Explicit CDCL solver state with bounded conflict budget and incremental learned clauses. -/
structure CdclState where
  base           : CNF
  learned        : CNF
  assumps        : List Lit
  vars           : List Nat
  trail          : Trail
  conflictBudget : Nat
  conflictsUsed  : Nat

/-- Find the first conflicting clause in a CNF database under trail `t`. -/
def findConflict (t : Trail) : CNF → Option Clause
  | [] => none
  | c :: cs =>
    match analyzeClause t c with
    | .conflict => some c
    | _ => findConflict t cs

/-- Find the first unit clause and its unassigned literal under trail `t`. -/
def findUnit (t : Trail) : CNF → Option (Clause × Lit)
  | [] => none
  | c :: cs =>
    match analyzeClause t c with
    | .unit u => some (c, u)
    | _ => findUnit t cs

/-- Pick the first unassigned variable from `vars`. -/
def pickUnassigned (t : Trail) : List Nat → Option Nat
  | [] => none
  | x :: xs =>
    match trailLookup t x with
    | none => some x
    | some _ => pickUnassigned t xs

theorem findConflict_sound {t : Trail} {f : CNF} {c : Clause}
    (h : findConflict t f = some c) :
    c ∈ f ∧ analyzeClause t c = .conflict := by
  induction f with
  | nil => cases h
  | cons hd tl ih =>
    unfold findConflict at h
    cases ha : analyzeClause t hd with
    | conflict =>
      rw [ha] at h
      injection h with heq
      subst heq
      exact ⟨List.mem_cons_self, ha⟩
    | satisfied =>
      rw [ha] at h
      obtain ⟨hm, hc⟩ := ih h
      exact ⟨List.mem_cons_of_mem hd hm, hc⟩
    | unit u =>
      rw [ha] at h
      obtain ⟨hm, hc⟩ := ih h
      exact ⟨List.mem_cons_of_mem hd hm, hc⟩
    | unresolved =>
      rw [ha] at h
      obtain ⟨hm, hc⟩ := ih h
      exact ⟨List.mem_cons_of_mem hd hm, hc⟩

theorem findUnit_sound {t : Trail} {f : CNF} {c : Clause} {u : Lit}
    (h : findUnit t f = some (c, u)) :
    c ∈ f ∧ analyzeClause t c = .unit u := by
  induction f with
  | nil => cases h
  | cons hd tl ih =>
    unfold findUnit at h
    cases ha : analyzeClause t hd with
    | unit w =>
      rw [ha] at h
      injection h with hpair
      injection hpair with h1 h2
      subst h1
      subst h2
      exact ⟨List.mem_cons_self, ha⟩
    | satisfied =>
      rw [ha] at h
      obtain ⟨hm, hu⟩ := ih h
      exact ⟨List.mem_cons_of_mem hd hm, hu⟩
    | conflict =>
      rw [ha] at h
      obtain ⟨hm, hu⟩ := ih h
      exact ⟨List.mem_cons_of_mem hd hm, hu⟩
    | unresolved =>
      rw [ha] at h
      obtain ⟨hm, hu⟩ := ih h
      exact ⟨List.mem_cons_of_mem hd hm, hu⟩

theorem pickUnassigned_sound {t : Trail} {vars : List Nat} {x : Nat}
    (h : pickUnassigned t vars = some x) :
    trailLookup t x = none := by
  induction vars with
  | nil => cases h
  | cons hd tl ih =>
    unfold pickUnassigned at h
    cases hlk : trailLookup t hd with
    | none =>
      rw [hlk] at h
      injection h with heq
      subst heq
      exact hlk
    | some _ =>
      rw [hlk] at h
      exact ih h

/-- Helper: every clause in `base ++ learned ++ assumpClauses assumps` is entailed
    by `base ++ assumpClauses assumps` whenever `EntailsAll base learned`. -/
theorem db_clause_entailed {base learned : CNF} {assumps : List Lit} {c : Clause}
    (hl : EntailsAll base learned)
    (hmem : c ∈ base ++ learned ++ assumpClauses assumps) :
    Entails (base ++ assumpClauses assumps) c := by
  intro v hba
  rw [evalCNF_append] at hba
  have hb : evalCNF v base = true := (Bool.and_eq_true _ _).mp hba |>.1
  have ha : evalCNF v (assumpClauses assumps) = true := (Bool.and_eq_true _ _).mp hba |>.2
  cases List.mem_append.mp hmem with
  | inl hbl =>
    cases List.mem_append.mp hbl with
    | inl hbase => exact entails_mem hbase v hb
    | inr hlrn => exact hl c hlrn v hb
  | inr hass => exact entails_mem hass v ha

/-- Total, structurally terminating bounded-work incremental CDCL solver loop.
    Returns `(result, finalState)` in at most `stepBudget` steps and at most
    `st.conflictBudget` conflicts; exhaustions fail safe to `.unknown` (`#unknown`). -/
def cdclLoop : Nat → CdclState → SolverResult × CdclState
  | 0, st => (.unknown, st)
  | n + 1, st =>
    match findConflict st.trail (st.base ++ st.learned ++ assumpClauses st.assumps) with
    | some _ =>
      if st.conflictBudget == 0 then
        (.unknown, st)
      else
        match backtrackToLastDecision st.trail with
        | none =>
          (.unsat, { st with conflictsUsed := st.conflictsUsed + 1 })
        | some (d, rest) =>
          cdclLoop n {
            st with
            learned := learnedClause st.assumps st.trail :: st.learned,
            trail := .propagated d.neg :: rest,
            conflictBudget := st.conflictBudget - 1,
            conflictsUsed := st.conflictsUsed + 1
          }
    | none =>
      match findUnit st.trail (st.base ++ st.learned ++ assumpClauses st.assumps) with
      | some (_, u) =>
        cdclLoop n { st with trail := .propagated u :: st.trail }
      | none =>
        match pickUnassigned st.trail st.vars with
        | some x =>
          cdclLoop n { st with trail := .decision { var := x, pol := true } :: st.trail }
        | none =>
          if evalCNF (trailToVal st.trail) (st.base ++ assumpClauses st.assumps) then
            (.sat (trailToVal st.trail), st)
          else
            (.unknown, st)

/-- **Theorem 9 (Bounded Conflict Work Guarantee)**:
    `cdclLoop` never exceeds `st.conflictBudget` conflicts and preserves `base` and `assumps`. -/
theorem cdclLoop_conflict_budget_bound (budget : Nat) (st : CdclState) :
    (cdclLoop budget st).2.base = st.base ∧
    (cdclLoop budget st).2.assumps = st.assumps ∧
    (cdclLoop budget st).2.conflictsUsed ≤ st.conflictsUsed + st.conflictBudget := by
  induction budget generalizing st with
  | zero =>
    exact ⟨rfl, rfl, Nat.le_add_right _ _⟩
  | succ n ih =>
    unfold cdclLoop
    cases hconf : findConflict st.trail (st.base ++ st.learned ++ assumpClauses st.assumps) with
    | some c =>
      cases hcb : (st.conflictBudget == 0) with
      | true =>
        dsimp only [ite_true]
        exact ⟨rfl, rfl, Nat.le_add_right _ _⟩
      | false =>
        have hpos : 0 < st.conflictBudget := by
          cases hcbv : st.conflictBudget with
          | zero => simp [hcbv] at hcb
          | succ k => omega
        cases hbt : backtrackToLastDecision st.trail with
        | none =>
          simp only [Bool.false_eq_true, ite_false]
          exact ⟨trivial, trivial, by omega⟩
        | some p =>
          cases p with
          | mk d rest =>
            simp only [Bool.false_eq_true, ite_false]
            obtain ⟨hb, ha, hcu⟩ := ih {
              st with
              learned := learnedClause st.assumps st.trail :: st.learned,
              trail := .propagated d.neg :: rest,
              conflictBudget := st.conflictBudget - 1,
              conflictsUsed := st.conflictsUsed + 1
            }
            dsimp only [] at hcu
            exact ⟨hb, ha, by omega⟩
    | none =>
      cases hunit : findUnit st.trail (st.base ++ st.learned ++ assumpClauses st.assumps) with
      | some p =>
        cases p with
        | mk c u =>
          exact ih { st with trail := .propagated u :: st.trail }
      | none =>
        cases hpick : pickUnassigned st.trail st.vars with
        | some x =>
          exact ih { st with trail := .decision { var := x, pol := true } :: st.trail }
        | none =>
          cases hsat : evalCNF (trailToVal st.trail) (st.base ++ assumpClauses st.assumps) with
          | true =>
            simp only [ite_true]
            exact ⟨trivial, trivial, Nat.le_add_right _ _⟩
          | false =>
            simp only [Bool.false_eq_true, ite_false]
            exact ⟨trivial, trivial, Nat.le_add_right _ _⟩

/-- **Theorem 10 (SAT Soundness)**:
    If `cdclLoop` returns `.sat v`, then `v` genuinely satisfies both `st.base`
    and all active incremental assumptions `st.assumps`. -/
theorem cdclLoop_sat_sound (budget : Nat) (st : CdclState) (v : Nat → Bool)
    (hsat : (cdclLoop budget st).1 = .sat v) :
    evalCNF v st.base = true ∧ evalAllLits v st.assumps = true := by
  induction budget generalizing st with
  | zero =>
    simp [cdclLoop] at hsat
  | succ n ih =>
    unfold cdclLoop at hsat
    cases hconf : findConflict st.trail (st.base ++ st.learned ++ assumpClauses st.assumps) with
    | some c =>
      rw [hconf] at hsat
      cases hcb : (st.conflictBudget == 0) with
      | true =>
        simp [hcb] at hsat
      | false =>
        simp only [hcb, Bool.false_eq_true, ite_false] at hsat
        cases hbt : backtrackToLastDecision st.trail with
        | none =>
          rw [hbt] at hsat
          cases hsat
        | some p =>
          rw [hbt] at hsat
          cases p with
          | mk d rest =>
            dsimp only [] at hsat
            exact ih { st with learned := learnedClause st.assumps st.trail :: st.learned, trail := .propagated d.neg :: rest, conflictBudget := st.conflictBudget - 1, conflictsUsed := st.conflictsUsed + 1 } hsat
    | none =>
      rw [hconf] at hsat
      cases hunit : findUnit st.trail (st.base ++ st.learned ++ assumpClauses st.assumps) with
      | some p =>
        rw [hunit] at hsat
        cases p with
        | mk c u =>
          dsimp only [] at hsat
          exact ih { st with trail := .propagated u :: st.trail } hsat
      | none =>
        rw [hunit] at hsat
        cases hpick : pickUnassigned st.trail st.vars with
        | some x =>
          rw [hpick] at hsat
          dsimp only [] at hsat
          exact ih { st with trail := .decision { var := x, pol := true } :: st.trail } hsat
        | none =>
          rw [hpick] at hsat
          cases hev : evalCNF (trailToVal st.trail) (st.base ++ assumpClauses st.assumps) with
          | false =>
            simp [hev] at hsat
          | true =>
            simp only [hev, ite_true, SolverResult.sat.injEq] at hsat
            subst hsat
            rw [evalCNF_append, evalCNF_assumpClauses] at hev
            exact (Bool.and_eq_true _ _).mp hev

/-- **Theorem 11 (UNSAT Soundness & Incremental Learned-Clause Preservation)**:
    Under `TrailNoDup`, `TrailValid`, and `EntailsAll st.base st.learned`:
    (a) all learned clauses in the final state remain entailed by `st.base` alone, and
    (b) if `cdclLoop` returns `.unsat`, then `st.base ++ assumpClauses st.assumps` is unsatisfiable. -/
theorem cdclLoop_unsat_and_learned_sound (budget : Nat) (st : CdclState)
    (hnd : TrailNoDup st.trail)
    (ht : TrailValid st.base st.assumps st.trail)
    (hl : EntailsAll st.base st.learned) :
    EntailsAll st.base (cdclLoop budget st).2.learned ∧
    ((cdclLoop budget st).1 = .unsat → Unsatisfiable (st.base ++ assumpClauses st.assumps)) := by
  induction budget generalizing st with
  | zero =>
    exact ⟨hl, fun h => by simp [cdclLoop] at h⟩
  | succ n ih =>
    unfold cdclLoop
    cases hconf : findConflict st.trail (st.base ++ st.learned ++ assumpClauses st.assumps) with
    | some c =>
      obtain ⟨hcmem, hcan⟩ := findConflict_sound hconf
      have hcent : Entails (st.base ++ assumpClauses st.assumps) c :=
        db_clause_entailed hl hcmem
      by_cases hcb : (st.conflictBudget == 0) = true
      · simp only [hcb, ite_true]
        exact ⟨hl, fun h => by cases h⟩
      · simp only [hcb]
        cases hbt : backtrackToLastDecision st.trail with
        | none =>
          refine ⟨hl, fun _ => ?_⟩
          exact level0_conflict_unsat ht hcent hcan (backtrack_none_implies_no_decisions hbt)
        | some p =>
          cases p with
          | mk d rest =>
            have hcl_ent : Entails st.base (learnedClause st.assumps st.trail) :=
              conflict_learned_clause_entails ht hcent hcan
            have hlrn' : EntailsAll st.base (learnedClause st.assumps st.trail :: st.learned) :=
              entailsAll_cons hcl_ent hl
            obtain ⟨hnd', ht'⟩ := backtrack_flip_preserves_valid hnd ht hcent hcan hbt
            exact ih {
              st with
              learned := learnedClause st.assumps st.trail :: st.learned,
              trail := .propagated d.neg :: rest,
              conflictBudget := st.conflictBudget - 1,
              conflictsUsed := st.conflictsUsed + 1
            } hnd' ht' hlrn'
    | none =>
      cases hunit : findUnit st.trail (st.base ++ st.learned ++ assumpClauses st.assumps) with
      | some p =>
        cases p with
        | mk c u =>
          obtain ⟨hcmem, hcan⟩ := findUnit_sound hunit
          have hcent : Entails (st.base ++ assumpClauses st.assumps) c :=
            db_clause_entailed hl hcmem
          obtain ⟨hnd', ht'⟩ := unit_prop_preserves_valid hnd ht hcent hcan
          exact ih { st with trail := .propagated u :: st.trail } hnd' ht' hl
      | none =>
        cases hpick : pickUnassigned st.trail st.vars with
        | some x =>
          have hlk : trailLookup st.trail x = none := pickUnassigned_sound hpick
          have hnd' : TrailNoDup (.decision { var := x, pol := true } :: st.trail) :=
            ⟨hlk, hnd⟩
          have ht' : TrailValid st.base st.assumps (.decision { var := x, pol := true } :: st.trail) :=
            ht
          exact ih { st with trail := .decision { var := x, pol := true } :: st.trail } hnd' ht' hl
        | none =>
          by_cases hsat : evalCNF (trailToVal st.trail) (st.base ++ assumpClauses st.assumps) = true
          · simp only [hsat, ite_true]
            exact ⟨hl, fun h => by cases h⟩
          · simp only [hsat]
            exact ⟨hl, fun h => by cases h⟩

/-- **Theorem 12 (Step-Budget Exhaustion Fails Safe to `#unknown`)**: -/
theorem cdclLoop_zero_step_budget_unknown (st : CdclState) :
    (cdclLoop 0 st).1 = .unknown := rfl

/-- **Theorem 13 (Conflict-Budget Exhaustion Fails Safe to `#unknown`)**:
    When `conflictBudget = 0` and a conflict clause is active on `st.trail`,
    `cdclLoop` immediately fails safe to `.unknown` without claiming `.unsat` or `.sat`. -/
theorem cdclLoop_zero_conflict_budget_unknown (n : Nat) (st : CdclState) (c : Clause)
    (hcb : st.conflictBudget = 0)
    (hconf : findConflict st.trail (st.base ++ st.learned ++ assumpClauses st.assumps) = some c) :
    (cdclLoop (n + 1) st).1 = .unknown := by
  unfold cdclLoop
  rw [hconf, hcb]
  rfl

/-- Run an incremental CDCL query on `base` with `assumps`, reusing `learned` clauses. -/
def solveIncremental (base learned : CNF) (assumps : List Lit) (vars : List Nat)
    (conflictBudget stepBudget : Nat) : SolverResult × CNF :=
  let out := cdclLoop stepBudget {
    base := base,
    learned := learned,
    assumps := assumps,
    vars := vars,
    trail := [],
    conflictBudget := conflictBudget,
    conflictsUsed := 0
  }
  (out.1, out.2.learned)

/-- **Theorem 14 (Incremental Multi-Query Chaining Soundness)**:
    Learned clauses produced by query 1 (`assumps1`) can be passed directly into
    query 2 (`assumps2`) while preserving both SAT and UNSAT soundness. -/
theorem solveIncremental_chain_sound
    (base learned0 : CNF) (assumps1 assumps2 : List Lit) (vars : List Nat)
    (cb1 sb1 cb2 sb2 : Nat)
    (hl0 : EntailsAll base learned0) :
    let q1 := solveIncremental base learned0 assumps1 vars cb1 sb1
    let q2 := solveIncremental base q1.2 assumps2 vars cb2 sb2
    EntailsAll base q2.2 ∧
    (q2.1 = .unsat → Unsatisfiable (base ++ assumpClauses assumps2)) ∧
    (∀ v, q2.1 = .sat v → evalCNF v base = true ∧ evalAllLits v assumps2 = true) := by
  have hq1 := cdclLoop_unsat_and_learned_sound sb1 {
    base := base, learned := learned0, assumps := assumps1,
    vars := vars, trail := [], conflictBudget := cb1, conflictsUsed := 0
  } trivial trivial hl0
  have hq2 := cdclLoop_unsat_and_learned_sound sb2 {
    base := base, learned := (solveIncremental base learned0 assumps1 vars cb1 sb1).2,
    assumps := assumps2, vars := vars, trail := [], conflictBudget := cb2, conflictsUsed := 0
  } trivial trivial hq1.1
  refine ⟨hq2.1, hq2.2, ?_⟩
  intro v hsat
  exact cdclLoop_sat_sound sb2 _ v hsat

/-! ## 5. Kintex-7 `LUT6` Combinational Circuits, Exact Tseitin Encoding & Miter -/

/-- Extract bit `i` (0-indexed from LSB) of natural number `n`. -/
def bitAt (n i : Nat) : Bool :=
  (n / 2 ^ i) % 2 == 1

/-- Convert a Boolean logic level to `{0, 1}`. -/
def boolBit (b : Bool) : Nat :=
  if b then 1 else 0

theorem boolBit_bitAt (n i : Nat) :
    boolBit (bitAt n i) = (n / 2 ^ i) % 2 := by
  unfold boolBit bitAt
  have hlt : (n / 2 ^ i) % 2 < 2 := Nat.mod_lt _ (by decide)
  by_cases h : (n / 2 ^ i) % 2 = 1
  · simp [h]
  · have h0 : (n / 2 ^ i) % 2 = 0 := by omega
    simp [h0]

/-- 6-bit address index `0..63` into a Kintex-7 `LUT6` `INIT` truth table. -/
def lut6Index (b0 b1 b2 b3 b4 b5 : Bool) : Nat :=
  boolBit b0 + 2 * boolBit b1 + 4 * boolBit b2 +
  8 * boolBit b3 + 16 * boolBit b4 + 32 * boolBit b5

theorem lut6Index_lt_64 (b0 b1 b2 b3 b4 b5 : Bool) :
    lut6Index b0 b1 b2 b3 b4 b5 < 64 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> decide

theorem bitAt_lut6Index_0 (b0 b1 b2 b3 b4 b5 : Bool) :
    bitAt (lut6Index b0 b1 b2 b3 b4 b5) 0 = b0 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> decide

theorem bitAt_lut6Index_1 (b0 b1 b2 b3 b4 b5 : Bool) :
    bitAt (lut6Index b0 b1 b2 b3 b4 b5) 1 = b1 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> decide

theorem bitAt_lut6Index_2 (b0 b1 b2 b3 b4 b5 : Bool) :
    bitAt (lut6Index b0 b1 b2 b3 b4 b5) 2 = b2 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> decide

theorem bitAt_lut6Index_3 (b0 b1 b2 b3 b4 b5 : Bool) :
    bitAt (lut6Index b0 b1 b2 b3 b4 b5) 3 = b3 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> decide

theorem bitAt_lut6Index_4 (b0 b1 b2 b3 b4 b5 : Bool) :
    bitAt (lut6Index b0 b1 b2 b3 b4 b5) 4 = b4 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> decide

theorem bitAt_lut6Index_5 (b0 b1 b2 b3 b4 b5 : Bool) :
    bitAt (lut6Index b0 b1 b2 b3 b4 b5) 5 = b5 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> decide

/-- Reconstruct any `idx < 64` from its 6 bits. -/
theorem lut6Index_reconstruct {idx : Nat} (h : idx < 64) :
    lut6Index (bitAt idx 0) (bitAt idx 1) (bitAt idx 2)
              (bitAt idx 3) (bitAt idx 4) (bitAt idx 5) = idx := by
  unfold lut6Index
  rw [boolBit_bitAt, boolBit_bitAt, boolBit_bitAt,
      boolBit_bitAt, boolBit_bitAt, boolBit_bitAt]
  omega

/-- Exact semantics of a Xilinx 7-Series Kintex-7 `LUT6` primitive (`64`-bit `INIT`). -/
def evalLut6 (init : Nat) (b0 b1 b2 b3 b4 b5 : Bool) : Bool :=
  bitAt init (lut6Index b0 b1 b2 b3 b4 b5)

/-- A single Kintex-7 `LUT6` gate in a combinational netlist. -/
structure Lut6Gate where
  init : Nat
  in0  : Nat
  in1  : Nat
  in2  : Nat
  in3  : Nat
  in4  : Nat
  in5  : Nat
  out  : Nat

/-- Single truth-table row clause for `LUT6` gate `g` at input index `idx ∈ 0..63`. -/
def lut6ClauseForIdx (g : Lut6Gate) (idx : Nat) : Clause :=
  [ { var := g.in0, pol := !(bitAt idx 0) },
    { var := g.in1, pol := !(bitAt idx 1) },
    { var := g.in2, pol := !(bitAt idx 2) },
    { var := g.in3, pol := !(bitAt idx 3) },
    { var := g.in4, pol := !(bitAt idx 4) },
    { var := g.in5, pol := !(bitAt idx 5) },
    { var := g.out, pol := bitAt g.init idx } ]

/-- Exact `64`-clause Tseitin CNF encoding of a Kintex-7 `LUT6` primitive. -/
def encodeLut6 (g : Lut6Gate) : CNF :=
  (List.range 64).map (lut6ClauseForIdx g)

theorem beq_not_self_bool (b : Bool) : (b == !b) = false := by
  cases b <;> rfl

/-- **Theorem 15 (Exact Kintex-7 `LUT6` Tseitin Encoding Equivalence)**:
    A valuation `v` satisfies the 64-clause encoding of `LUT6` gate `g` if and
    only if `v g.out` equals `evalLut6 g.init (v g.in0) ... (v g.in5)`. -/
theorem encodeLut6_iff_eval (g : Lut6Gate) (v : Nat → Bool) :
    evalCNF v (encodeLut6 g) = true ↔
      v g.out = evalLut6 g.init (v g.in0) (v g.in1) (v g.in2) (v g.in3) (v g.in4) (v g.in5) := by
  constructor
  · intro hcnf
    let idx := lut6Index (v g.in0) (v g.in1) (v g.in2) (v g.in3) (v g.in4) (v g.in5)
    have hidx_lt : idx < 64 := lut6Index_lt_64 _ _ _ _ _ _
    have hmem : lut6ClauseForIdx g idx ∈ encodeLut6 g := by
      unfold encodeLut6
      exact List.mem_map.mpr ⟨idx, List.mem_range.mpr hidx_lt, rfl⟩
    have hcl : evalClause v (lut6ClauseForIdx g idx) = true :=
      (evalCNF_eq_true_iff v (encodeLut6 g)).mp hcnf _ hmem
    have hb0 : bitAt idx 0 = v g.in0 := bitAt_lut6Index_0 _ _ _ _ _ _
    have hb1 : bitAt idx 1 = v g.in1 := bitAt_lut6Index_1 _ _ _ _ _ _
    have hb2 : bitAt idx 2 = v g.in2 := bitAt_lut6Index_2 _ _ _ _ _ _
    have hb3 : bitAt idx 3 = v g.in3 := bitAt_lut6Index_3 _ _ _ _ _ _
    have hb4 : bitAt idx 4 = v g.in4 := bitAt_lut6Index_4 _ _ _ _ _ _
    have hb5 : bitAt idx 5 = v g.in5 := bitAt_lut6Index_5 _ _ _ _ _ _
    unfold lut6ClauseForIdx evalClause evalLit at hcl
    rw [hb0, hb1, hb2, hb3, hb4, hb5] at hcl
    simp only [List.any_cons, List.any_nil, Bool.or_false, beq_not_self_bool, Bool.false_or] at hcl
    exact beq_iff_eq.mp hcl
  · intro hout
    rw [evalCNF_eq_true_iff]
    intro c hc
    unfold encodeLut6 at hc
    obtain ⟨idx, hrange, rfl⟩ := List.mem_map.mp hc
    have hidx_lt : idx < 64 := List.mem_range.mp hrange
    unfold lut6ClauseForIdx evalClause evalLit
    simp only [List.any_cons, List.any_nil, Bool.or_false]
    by_cases h0 : v g.in0 = bitAt idx 0
    · by_cases h1 : v g.in1 = bitAt idx 1
      · by_cases h2 : v g.in2 = bitAt idx 2
        · by_cases h3 : v g.in3 = bitAt idx 3
          · by_cases h4 : v g.in4 = bitAt idx 4
            · by_cases h5 : v g.in5 = bitAt idx 5
              · have hidx_eq :
                    lut6Index (v g.in0) (v g.in1) (v g.in2) (v g.in3) (v g.in4) (v g.in5) = idx := by
                  rw [h0, h1, h2, h3, h4, h5]
                  exact lut6Index_reconstruct hidx_lt
                have hvout : (v g.out == bitAt g.init idx) = true := by
                  rw [hout]
                  unfold evalLut6
                  rw [hidx_eq]
                  exact beq_self_eq_true _
                rw [hvout]
                simp
              · have hne : (v g.in5 == !(bitAt idx 5)) = true := by
                  cases hb : v g.in5 <;> cases ha : bitAt idx 5 <;> simp_all
                rw [hne]; simp
            · have hne : (v g.in4 == !(bitAt idx 4)) = true := by
                cases hb : v g.in4 <;> cases ha : bitAt idx 4 <;> simp_all
              rw [hne]; simp
          · have hne : (v g.in3 == !(bitAt idx 3)) = true := by
              cases hb : v g.in3 <;> cases ha : bitAt idx 3 <;> simp_all
            rw [hne]; simp
        · have hne : (v g.in2 == !(bitAt idx 2)) = true := by
            cases hb : v g.in2 <;> cases ha : bitAt idx 2 <;> simp_all
          rw [hne]; simp
      · have hne : (v g.in1 == !(bitAt idx 1)) = true := by
          cases hb : v g.in1 <;> cases ha : bitAt idx 1 <;> simp_all
        rw [hne]; simp
    · have hne : (v g.in0 == !(bitAt idx 0)) = true := by
        cases hb : v g.in0 <;> cases ha : bitAt idx 0 <;> simp_all
      rw [hne]; simp

/-- A combinational Kintex-7 `LUT6` netlist with `numPI` primary inputs (`0 .. numPI - 1`),
    topologically ordered `LUT6` gates, and a designated output wire `outWire`. -/
structure Lut6Net where
  numPI   : Nat
  gates   : List Lut6Gate
  outWire : Nat

/-- Gate-level combinational simulation of a list of `LUT6` gates. -/
def evalGates : List Lut6Gate → (Nat → Bool) → (Nat → Bool)
  | [], v => v
  | g :: gs, v =>
    evalGates gs (fun x =>
      if x == g.out then
        evalLut6 g.init (v g.in0) (v g.in1) (v g.in2) (v g.in3) (v g.in4) (v g.in5)
      else
        v x)

/-- Evaluate a Kintex-7 `LUT6` netlist on primary input assignment `pi`. -/
def evalNet (net : Lut6Net) (pi : Nat → Bool) : Bool :=
  evalGates net.gates pi net.outWire

/-- Exact functional equivalence of two Kintex-7 `LUT6` netlists over all input assignments. -/
def NetsEquiv (n1 n2 : Lut6Net) : Prop :=
  ∀ pi : Nat → Bool, evalNet n1 pi = evalNet n2 pi

/-- CNF encoding of all `LUT6` gates in a gate list. -/
def encodeGates (gates : List Lut6Gate) : CNF :=
  gates.flatMap encodeLut6

theorem encodeGates_cons (g : Lut6Gate) (gs : List Lut6Gate) :
    encodeGates (g :: gs) = encodeLut6 g ++ encodeGates gs := rfl

/-- Every input wire of gate `g` is either a primary input `< numPI` or an earlier
    internal wire in `[baseLo, g.out)`. -/
def GateReadsRange (numPI baseLo : Nat) (g : Lut6Gate) : Prop :=
  (g.in0 < numPI ∨ (baseLo ≤ g.in0 ∧ g.in0 < g.out)) ∧
  (g.in1 < numPI ∨ (baseLo ≤ g.in1 ∧ g.in1 < g.out)) ∧
  (g.in2 < numPI ∨ (baseLo ≤ g.in2 ∧ g.in2 < g.out)) ∧
  (g.in3 < numPI ∨ (baseLo ≤ g.in3 ∧ g.in3 < g.out)) ∧
  (g.in4 < numPI ∨ (baseLo ≤ g.in4 ∧ g.in4 < g.out)) ∧
  (g.in5 < numPI ∨ (baseLo ≤ g.in5 ∧ g.in5 < g.out))

/-- Acyclic topological gate list writing strictly increasing output wires in `[cur, hi)`
    and reading only primary inputs `< numPI` or earlier wires in `[baseLo, g.out)`. -/
def GatesAcyclic (numPI baseLo cur hi : Nat) : List Lut6Gate → Prop
  | [] => cur ≤ hi
  | g :: gs =>
    GateReadsRange numPI baseLo g ∧
    cur ≤ g.out ∧ g.out < hi ∧
    GatesAcyclic numPI baseLo (g.out + 1) hi gs

/-- **Theorem 16 (SAT Model Fixpoint Agreement with Gate Simulation)**:
    Any valuation `v` satisfying `encodeGates gs` is a fixpoint of `evalGates gs`. -/
theorem evalGates_fixpoint_of_cnf (gs : List Lut6Gate) (v : Nat → Bool)
    (h : evalCNF v (encodeGates gs) = true) :
    ∀ x, evalGates gs v x = v x := by
  induction gs with
  | nil =>
    intro x
    rfl
  | cons g rest ih =>
    rw [encodeGates_cons, evalCNF_append] at h
    have hg : evalCNF v (encodeLut6 g) = true := (Bool.and_eq_true _ _).mp h |>.1
    have hrest : evalCNF v (encodeGates rest) = true := (Bool.and_eq_true _ _).mp h |>.2
    have hout : v g.out = evalLut6 g.init (v g.in0) (v g.in1) (v g.in2) (v g.in3) (v g.in4) (v g.in5) :=
      (encodeLut6_iff_eval g v).mp hg
    have hupd : (fun x => if x == g.out then evalLut6 g.init (v g.in0) (v g.in1) (v g.in2) (v g.in3) (v g.in4) (v g.in5) else v x) = v := by
      funext x
      cases hx : (x == g.out) with
      | false => rfl
      | true =>
        have hxeq : x = g.out := beq_iff_eq.mp hx
        rw [hxeq, ← hout]
        rfl
    intro x
    unfold evalGates
    rw [hupd]
    exact ih hrest x

theorem evalGates_preserves_outside {numPI baseLo cur hi : Nat} {gs : List Lut6Gate}
    (h : GatesAcyclic numPI baseLo cur hi gs) (v : Nat → Bool) (x : Nat)
    (hx : x < cur ∨ hi ≤ x) :
    evalGates gs v x = v x := by
  induction gs generalizing cur v with
  | nil => rfl
  | cons g rest ih =>
    obtain ⟨_, hcur, hlt, hrest⟩ := h
    have hne : (x == g.out) = false := by
      have hneq : x ≠ g.out := by omega
      exact beq_eq_false_iff_ne.mpr hneq
    have hx' : x < g.out + 1 ∨ hi ≤ x := by
      cases hx with
      | inl h1 => exact Or.inl (by omega)
      | inr h2 => exact Or.inr h2
    unfold evalGates
    rw [ih hrest _ hx']
    simp [hne]

theorem evalGates_congr_on_inputs {numPI baseLo cur hi : Nat} {gs : List Lut6Gate}
    (h : GatesAcyclic numPI baseLo cur hi gs)
    (v1 v2 : Nat → Bool)
    (heq : ∀ x, (x < numPI ∨ (baseLo ≤ x ∧ x < hi)) → v1 x = v2 x) :
    ∀ x, (x < numPI ∨ (baseLo ≤ x ∧ x < hi)) → evalGates gs v1 x = evalGates gs v2 x := by
  induction gs generalizing cur v1 v2 with
  | nil => exact heq
  | cons g rest ih =>
    obtain ⟨hreads, hcur, hlt, hrest⟩ := h
    obtain ⟨hr0, hr1, hr2, hr3, hr4, hr5⟩ := hreads
    have h0 : v1 g.in0 = v2 g.in0 := heq g.in0 (by cases hr0 <;> omega)
    have h1 : v1 g.in1 = v2 g.in1 := heq g.in1 (by cases hr1 <;> omega)
    have h2 : v1 g.in2 = v2 g.in2 := heq g.in2 (by cases hr2 <;> omega)
    have h3 : v1 g.in3 = v2 g.in3 := heq g.in3 (by cases hr3 <;> omega)
    have h4 : v1 g.in4 = v2 g.in4 := heq g.in4 (by cases hr4 <;> omega)
    have h5 : v1 g.in5 = v2 g.in5 := heq g.in5 (by cases hr5 <;> omega)
    unfold evalGates
    rw [h0, h1, h2, h3, h4, h5]
    apply ih hrest
    intro x hx
    cases hxg : (x == g.out) with
    | true => rfl
    | false => exact heq x hx

theorem encodeGates_congr_on_range {numPI baseLo cur hi : Nat} {gs : List Lut6Gate}
    (h : GatesAcyclic numPI baseLo cur hi gs)
    (v1 v2 : Nat → Bool)
    (hle : baseLo ≤ cur)
    (heq : ∀ x, (x < numPI ∨ (baseLo ≤ x ∧ x < hi)) → v1 x = v2 x) :
    evalCNF v1 (encodeGates gs) = evalCNF v2 (encodeGates gs) := by
  induction gs generalizing cur with
  | nil => rfl
  | cons g rest ih =>
    obtain ⟨hreads, hcur, hlt, hrest⟩ := h
    obtain ⟨hr0, hr1, hr2, hr3, hr4, hr5⟩ := hreads
    rw [encodeGates_cons, evalCNF_append, evalCNF_append]
    have h0 : v1 g.in0 = v2 g.in0 := heq g.in0 (by cases hr0 <;> omega)
    have h1 : v1 g.in1 = v2 g.in1 := heq g.in1 (by cases hr1 <;> omega)
    have h2 : v1 g.in2 = v2 g.in2 := heq g.in2 (by cases hr2 <;> omega)
    have h3 : v1 g.in3 = v2 g.in3 := heq g.in3 (by cases hr3 <;> omega)
    have h4 : v1 g.in4 = v2 g.in4 := heq g.in4 (by cases hr4 <;> omega)
    have h5 : v1 g.in5 = v2 g.in5 := heq g.in5 (by cases hr5 <;> omega)
    have ho : v1 g.out = v2 g.out := heq g.out (Or.inr ⟨by omega, hlt⟩)
    have hg_eq : evalCNF v1 (encodeLut6 g) = evalCNF v2 (encodeLut6 g) := by
      cases h1c : evalCNF v1 (encodeLut6 g) with
      | true =>
        have hv1 := (encodeLut6_iff_eval g v1).mp h1c
        rw [h0, h1, h2, h3, h4, h5, ho] at hv1
        symm
        exact (encodeLut6_iff_eval g v2).mpr hv1
      | false =>
        cases h2c : evalCNF v2 (encodeLut6 g) with
        | false => rfl
        | true =>
          have hv2 := (encodeLut6_iff_eval g v2).mp h2c
          rw [← h0, ← h1, ← h2, ← h3, ← h4, ← h5, ← ho] at hv2
          have hv1 := (encodeLut6_iff_eval g v1).mpr hv2
          rw [hv1] at h1c
          cases h1c
    rw [hg_eq, ih hrest (by omega)]

/-- **Theorem 17 (Acyclic Gate Simulation Satisfies Tseitin Encoding)**:
    For any acyclic `LUT6` gate list `gs` with `numPI ≤ baseLo ≤ cur`, simulating
    `gs` from any initial assignment `v` produces a valuation satisfying `encodeGates gs`. -/
theorem evalGates_satisfies_cnf {numPI baseLo cur hi : Nat} {gs : List Lut6Gate}
    (h : GatesAcyclic numPI baseLo cur hi gs)
    (hpi : numPI ≤ baseLo) (hle : baseLo ≤ cur) (v : Nat → Bool) :
    evalCNF (evalGates gs v) (encodeGates gs) = true := by
  induction gs generalizing cur v with
  | nil => rfl
  | cons g rest ih =>
    obtain ⟨hreads, hcur, hlt, hrest⟩ := h
    obtain ⟨hr0, hr1, hr2, hr3, hr4, hr5⟩ := hreads
    let y := evalLut6 g.init (v g.in0) (v g.in1) (v g.in2) (v g.in3) (v g.in4) (v g.in5)
    let v1 : Nat → Bool := fun x => if x == g.out then y else v x
    let v2 := evalGates rest v1
    have hrest_sat : evalCNF v2 (encodeGates rest) = true :=
      ih hrest (by omega) v1
    have hpres_lt : ∀ x, x < g.out → v2 x = v x := by
      intro x hx
      have h1 : v2 x = v1 x := evalGates_preserves_outside hrest v1 x (Or.inl (by omega))
      rw [h1]
      simp only [v1]
      have hne : (x == g.out) = false := beq_eq_false_iff_ne.mpr (by omega)
      rw [hne]
      rfl
    have hpres_out : v2 g.out = y := by
      have h1 : v2 g.out = v1 g.out := evalGates_preserves_outside hrest v1 g.out (Or.inl (by omega))
      rw [h1]
      simp [v1]
    have hi0 : v2 g.in0 = v g.in0 := hpres_lt g.in0 (by cases hr0 <;> omega)
    have hi1 : v2 g.in1 = v g.in1 := hpres_lt g.in1 (by cases hr1 <;> omega)
    have hi2 : v2 g.in2 = v g.in2 := hpres_lt g.in2 (by cases hr2 <;> omega)
    have hi3 : v2 g.in3 = v g.in3 := hpres_lt g.in3 (by cases hr3 <;> omega)
    have hi4 : v2 g.in4 = v g.in4 := hpres_lt g.in4 (by cases hr4 <;> omega)
    have hi5 : v2 g.in5 = v g.in5 := hpres_lt g.in5 (by cases hr5 <;> omega)
    have hg_sat : evalCNF v2 (encodeLut6 g) = true := by
      rw [encodeLut6_iff_eval]
      rw [hpres_out, hi0, hi1, hi2, hi3, hi4, hi5]
    rw [encodeGates_cons, evalCNF_append]
    change (evalCNF v2 (encodeLut6 g) && evalCNF v2 (encodeGates rest)) = true
    rw [hg_sat, hrest_sat]
    rfl

/-- Two-clause XOR miter asserting `out1 ≠ out2`. -/
def miterXorClauses (out1 out2 : Nat) : CNF :=
  [ [ { var := out1, pol := true },  { var := out2, pol := true } ],
    [ { var := out1, pol := false }, { var := out2, pol := false } ] ]

theorem miterXorClauses_iff_ne (v : Nat → Bool) (out1 out2 : Nat) :
    evalCNF v (miterXorClauses out1 out2) = true ↔ v out1 ≠ v out2 := by
  simp only [miterXorClauses, evalCNF, evalClause, evalLit, List.all_cons, List.all_nil,
    List.any_cons, List.any_nil, Bool.or_false, Bool.and_true]
  cases v out1 <;> cases v out2 <;> decide

/-- Complete CNF miter checking whether two Kintex-7 `LUT6` netlists `n1` and `n2` differ. -/
def buildMiterCNF (n1 n2 : Lut6Net) : CNF :=
  encodeGates n1.gates ++ encodeGates n2.gates ++ miterXorClauses n1.outWire n2.outWire

/-- Disjoint-wire miter well-formedness: `n1` and `n2` share primary inputs `< numPI`,
    `n1` allocates wires in `[numPI, mid)`, and `n2` allocates wires in `[mid, hi)`. -/
structure MiterWellFormed (n1 n2 : Lut6Net) (mid hi : Nat) : Prop where
  samePI   : n1.numPI = n2.numPI
  loLeMid  : n1.numPI ≤ mid
  midLeHi  : mid ≤ hi
  acyclic1 : GatesAcyclic n1.numPI n1.numPI n1.numPI mid n1.gates
  acyclic2 : GatesAcyclic n1.numPI mid mid hi n2.gates
  out1Lt   : n1.outWire < mid
  out2In   : n2.outWire < n1.numPI ∨ (mid ≤ n2.outWire ∧ n2.outWire < hi)

/-- **Theorem 18 (Miter SAT Implies Valid Counterexample)**:
    Any satisfying assignment `v` of `buildMiterCNF n1 n2` witnesses `evalNet n1 v ≠ evalNet n2 v`. -/
theorem miter_sat_implies_counterexample (n1 n2 : Lut6Net) (v : Nat → Bool)
    (hsat : evalCNF v (buildMiterCNF n1 n2) = true) :
    evalNet n1 v ≠ evalNet n2 v := by
  unfold buildMiterCNF at hsat
  rw [evalCNF_append, evalCNF_append] at hsat
  have h12 : evalCNF v (encodeGates n1.gates) = true ∧ evalCNF v (encodeGates n2.gates) = true :=
    (Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hsat).1
  have hxor : evalCNF v (miterXorClauses n1.outWire n2.outWire) = true :=
    ((Bool.and_eq_true _ _).mp hsat).2
  have hne : v n1.outWire ≠ v n2.outWire :=
    (miterXorClauses_iff_ne v n1.outWire n2.outWire).mp hxor
  unfold evalNet
  rw [evalGates_fixpoint_of_cnf n1.gates v h12.1 n1.outWire,
      evalGates_fixpoint_of_cnf n2.gates v h12.2 n2.outWire]
  exact hne

/-- **Theorem 19 (Miter UNSAT Implies Functional Equivalence)**:
    If `buildMiterCNF n1 n2` is unsatisfiable for well-formed disjoint-wire
    Kintex-7 `LUT6` netlists `n1` and `n2`, then `NetsEquiv n1 n2`. -/
theorem miter_unsat_implies_equiv {n1 n2 : Lut6Net} {mid hi : Nat}
    (hwf : MiterWellFormed n1 n2 mid hi)
    (hunsat : Unsatisfiable (buildMiterCNF n1 n2)) :
    NetsEquiv n1 n2 := by
  intro pi
  let v1 := evalGates n1.gates pi
  let v2 := evalGates n2.gates v1
  have hv1_pi : ∀ x, (x < n1.numPI ∨ (mid ≤ x ∧ x < hi)) → v1 x = pi x := by
    intro x hx
    apply evalGates_preserves_outside hwf.acyclic1 pi x
    cases hx with
    | inl h1 => exact Or.inl h1
    | inr h2 => exact Or.inr h2.1
  have hv2_v1_lt : ∀ x, x < mid → v2 x = v1 x := by
    intro x hx
    exact evalGates_preserves_outside hwf.acyclic2 v1 x (Or.inl hx)
  have hsat1_v1 : evalCNF v1 (encodeGates n1.gates) = true :=
    evalGates_satisfies_cnf hwf.acyclic1 (Nat.le_refl _) (Nat.le_refl _) pi
  have hsat1_v2 : evalCNF v2 (encodeGates n1.gates) = true := by
    have hcongr := encodeGates_congr_on_range hwf.acyclic1 v2 v1 (Nat.le_refl _) (fun x hx => by
      have hxmid : x < mid := by
        cases hx with
        | inl h1 => exact Nat.lt_of_lt_of_le h1 hwf.loLeMid
        | inr h2 => exact h2.2
      exact hv2_v1_lt x hxmid)
    rw [hcongr]
    exact hsat1_v1
  have hsat2_v2 : evalCNF v2 (encodeGates n2.gates) = true :=
    evalGates_satisfies_cnf hwf.acyclic2 hwf.loLeMid (Nat.le_refl _) v1
  have hout1_eq : v2 n1.outWire = evalNet n1 pi :=
    hv2_v1_lt n1.outWire hwf.out1Lt
  have hout2_eq : v2 n2.outWire = evalNet n2 pi := by
    unfold evalNet
    exact evalGates_congr_on_inputs hwf.acyclic2 v1 pi hv1_pi n2.outWire hwf.out2In
  cases hne : (evalNet n1 pi == evalNet n2 pi) with
  | true => exact beq_iff_eq.mp hne
  | false =>
    have hdiff : evalNet n1 pi ≠ evalNet n2 pi := beq_eq_false_iff_ne.mp hne
    have hxor : evalCNF v2 (miterXorClauses n1.outWire n2.outWire) = true := by
      rw [miterXorClauses_iff_ne, hout1_eq, hout2_eq]
      exact hdiff
    have hmiter_true : evalCNF v2 (buildMiterCNF n1 n2) = true := by
      unfold buildMiterCNF
      rw [evalCNF_append, evalCNF_append, hsat1_v2, hsat2_v2, hxor]
      rfl
    have hmiter_false : evalCNF v2 (buildMiterCNF n1 n2) = false := hunsat v2
    rw [hmiter_true] at hmiter_false
    cases hmiter_false

/-! ## 6. End-to-End Bounded-Work CDCL Kintex-7 `LUT6` Miter Checker -/

/-- Bounded-work CDCL equivalence checker for Kintex-7 `LUT6` miters. -/
def checkLut6MiterEquiv (n1 n2 : Lut6Net) (vars : List Nat)
    (conflictBudget stepBudget : Nat) : SolverResult :=
  (cdclLoop stepBudget {
    base := buildMiterCNF n1 n2,
    learned := [],
    assumps := [],
    vars := vars,
    trail := [],
    conflictBudget := conflictBudget,
    conflictsUsed := 0
  }).1

/-- **Theorem 20 (End-to-End UNSAT Implies Kintex-7 `LUT6` Equivalence)**:
    If `checkLut6MiterEquiv` returns `.unsat`, then `n1` and `n2` are functionally
    equivalent on every Boolean input assignment (`NetsEquiv n1 n2`). -/
theorem k7_miter_cdcl_unsat_implies_equiv {n1 n2 : Lut6Net} {mid hi : Nat}
    (hwf : MiterWellFormed n1 n2 mid hi)
    (vars : List Nat) (conflictBudget stepBudget : Nat)
    (hunsat : checkLut6MiterEquiv n1 n2 vars conflictBudget stepBudget = .unsat) :
    NetsEquiv n1 n2 := by
  have hloop := cdclLoop_unsat_and_learned_sound stepBudget {
    base := buildMiterCNF n1 n2,
    learned := [],
    assumps := [],
    vars := vars,
    trail := [],
    conflictBudget := conflictBudget,
    conflictsUsed := 0
  } trivial trivial (entailsAll_nil _)
  have hunsat_cnf : Unsatisfiable (buildMiterCNF n1 n2 ++ assumpClauses []) :=
    hloop.2 hunsat
  have hunsat_base : Unsatisfiable (buildMiterCNF n1 n2) := by
    intro v
    have hv := hunsat_cnf v
    simp [assumpClauses] at hv
    exact hv
  exact miter_unsat_implies_equiv hwf hunsat_base

/-- **Theorem 21 (End-to-End SAT Implies Valid Counterexample)**:
    If `checkLut6MiterEquiv` returns `.sat ce`, then `ce` is a genuine distinguishing
    counterexample satisfying `evalNet n1 ce ≠ evalNet n2 ce`. -/
theorem k7_miter_cdcl_sat_implies_counterexample (n1 n2 : Lut6Net)
    (vars : List Nat) (conflictBudget stepBudget : Nat) (ce : Nat → Bool)
    (hsat : checkLut6MiterEquiv n1 n2 vars conflictBudget stepBudget = .sat ce) :
    evalNet n1 ce ≠ evalNet n2 ce := by
  have hmodel := cdclLoop_sat_sound stepBudget {
    base := buildMiterCNF n1 n2,
    learned := [],
    assumps := [],
    vars := vars,
    trail := [],
    conflictBudget := conflictBudget,
    conflictsUsed := 0
  } ce hsat
  exact miter_sat_implies_counterexample n1 n2 ce hmodel.1

/-- **Theorem 22 (End-to-End Three-Valued Soundness & Fail-Safe `#unknown`)**:
    For every well-formed miter and any conflict/step budgets, `checkLut6MiterEquiv`
    always terminates and either proves `NetsEquiv n1 n2` (`.unsat`), returns a
    valid counterexample (`.sat ce`), or fails safe to `.unknown` (`#unknown`). -/
theorem k7_miter_cdcl_three_valued_sound {n1 n2 : Lut6Net} {mid hi : Nat}
    (hwf : MiterWellFormed n1 n2 mid hi)
    (vars : List Nat) (conflictBudget stepBudget : Nat) :
    match checkLut6MiterEquiv n1 n2 vars conflictBudget stepBudget with
    | .unsat  => NetsEquiv n1 n2
    | .sat ce => evalNet n1 ce ≠ evalNet n2 ce
    | .unknown => True := by
  cases hres : checkLut6MiterEquiv n1 n2 vars conflictBudget stepBudget with
  | unsat => exact k7_miter_cdcl_unsat_implies_equiv hwf vars conflictBudget stepBudget hres
  | sat ce => exact k7_miter_cdcl_sat_implies_counterexample n1 n2 vars conflictBudget stepBudget ce hres
  | unknown => trivial

/-! ## 7. Concrete Kernel-Checked Witnesses & Negative-Control Counterexamples -/

/-- Helper: 2-input AND `LUT6` `INIT` mask (bits where `b0 = 1 ∧ b1 = 1` across `0..63`). -/
def lut6InitAnd2 : Nat := 0x8888888888888888

/-- Helper: 2-input XOR `LUT6` `INIT` mask (bits where `b0 ≠ b1` across `0..63`). -/
def lut6InitXor2 : Nat := 0x6666666666666666

/-- Single-LUT6 netlist implementing `AND(x0, x1)` on wire 2. -/
def netAnd2 : Lut6Net :=
  { numPI := 2,
    gates := [{ init := lut6InitAnd2, in0 := 0, in1 := 1, in2 := 0, in3 := 0, in4 := 0, in5 := 0, out := 2 }],
    outWire := 2 }

/-- Single-LUT6 netlist implementing `XOR(x0, x1)` on wire 3. -/
def netXor2 : Lut6Net :=
  { numPI := 2,
    gates := [{ init := lut6InitXor2, in0 := 0, in1 := 1, in2 := 0, in3 := 0, in4 := 0, in5 := 0, out := 3 }],
    outWire := 3 }

/-- **Negative Control 1 (Non-Equivalent Kintex-7 `LUT6` Miter Produces Valid SAT Counterexample)**:
    The miter comparing `AND(x0, x1)` vs `XOR(x0, x1)` is NOT equivalent: the bounded-work
    CDCL solver returns `.sat ce` whose model genuinely distinguishes `netAnd2` and `netXor2`. -/
theorem neg_control_and_vs_xor_counterexample :
    ∃ ce, checkLut6MiterEquiv netAnd2 netXor2 [0, 1, 2, 3] 16 64 = .sat ce ∧
          evalNet netAnd2 ce ≠ evalNet netXor2 ce := by
  cases h : checkLut6MiterEquiv netAnd2 netXor2 [0, 1, 2, 3] 16 64 with
  | sat ce =>
    exact ⟨ce, rfl, k7_miter_cdcl_sat_implies_counterexample netAnd2 netXor2 [0, 1, 2, 3] 16 64 ce h⟩
  | unsat =>
    have hnot : (match checkLut6MiterEquiv netAnd2 netXor2 [0, 1, 2, 3] 16 64 with
      | .sat _ => true | _ => false) = true := rfl
    rw [h] at hnot
    cases hnot
  | unknown =>
    have hnot : (match checkLut6MiterEquiv netAnd2 netXor2 [0, 1, 2, 3] 16 64 with
      | .sat _ => true | _ => false) = true := rfl
    rw [h] at hnot
    cases hnot

/-- Standard 2-variable unsatisfiable 2-CNF pigeonhole instance. -/
def unsat2Cnf : CNF :=
  [ [ { var := 0, pol := true },  { var := 1, pol := true } ],
    [ { var := 0, pol := true },  { var := 1, pol := false } ],
    [ { var := 0, pol := false }, { var := 1, pol := true } ],
    [ { var := 0, pol := false }, { var := 1, pol := false } ] ]

/-- **Negative Control 2 (Conflict Budget Exhaustion Fails Safe to `#unknown`)**:
    On the unsatisfiable `unsat2Cnf`, `conflictBudget = 0` fails safe to `.unknown`
    (never falsely claiming `.sat` or `.unsat`), while `conflictBudget = 4` proves `.unsat`. -/
theorem neg_control_conflict_budget_exhaustion_unknown :
    (solveIncremental unsat2Cnf [] [] [0, 1] 0 32).1 = .unknown ∧
    (solveIncremental unsat2Cnf [] [] [0, 1] 4 32).1 = .unsat :=
  ⟨rfl, rfl⟩

/-- **Negative Control 3 (Step Budget Exhaustion Fails Safe to `#unknown`)**:
    With `stepBudget = 0`, `checkLut6MiterEquiv` always fails safe to `.unknown`. -/
theorem neg_control_step_budget_zero_unknown :
    checkLut6MiterEquiv netAnd2 netXor2 [0, 1, 2, 3] 16 0 = .unknown := rfl

/-- Duplicate-wire equivalent `AND(x0, x1)` netlist placed on disjoint wire `3`. -/
def netAnd2Copy : Lut6Net :=
  { numPI := 2,
    gates := [{ init := lut6InitAnd2, in0 := 0, in1 := 1, in2 := 0, in3 := 0, in4 := 0, in5 := 0, out := 3 }],
    outWire := 3 }

/-- **Positive Witness (Equivalent Kintex-7 `LUT6` Miter Proved UNSAT -> `NetsEquiv`)**:
    The bounded-work CDCL solver proves the miter between `netAnd2` and `netAnd2Copy`
    unsatisfiable within budget (`conflictBudget = 16`, `stepBudget = 64`), yielding
    a kernel-certified proof of `NetsEquiv netAnd2 netAnd2Copy`. -/
theorem pos_witness_equiv_and2_unsat_and_equiv :
    checkLut6MiterEquiv netAnd2 netAnd2Copy [0, 1, 2, 3] 16 64 = .unsat ∧
    NetsEquiv netAnd2 netAnd2Copy := by
  have hunsat : checkLut6MiterEquiv netAnd2 netAnd2Copy [0, 1, 2, 3] 16 64 = .unsat := rfl
  have hwf : MiterWellFormed netAnd2 netAnd2Copy 3 4 := by
    refine ⟨rfl, by decide, by decide, ?_, ?_, by decide, Or.inr ⟨by decide, by decide⟩⟩
    · refine ⟨⟨Or.inl (by decide), Or.inl (by decide), Or.inl (by decide),
               Or.inl (by decide), Or.inl (by decide), Or.inl (by decide)⟩,
              by decide, by decide, Nat.le_refl 3⟩
    · refine ⟨⟨Or.inl (by decide), Or.inl (by decide), Or.inl (by decide),
               Or.inl (by decide), Or.inl (by decide), Or.inl (by decide)⟩,
              by decide, by decide, Nat.le_refl 4⟩
  exact ⟨hunsat, k7_miter_cdcl_unsat_implies_equiv hwf [0, 1, 2, 3] 16 64 hunsat⟩

end W105CdclConflictBudgetSound
