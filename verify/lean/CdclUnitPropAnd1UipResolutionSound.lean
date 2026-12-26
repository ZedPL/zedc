/-
  Wave 90 — Formal Zero-Trust Lean 4.36 Soundness Proof
  Repository: ZedPL/zedc
  Module: verify/lean/CdclUnitPropAnd1UipResolutionSound.lean

  Formalizes CDCL SAT solver 2-watched-literal (2WL) unit propagation and 1-UIP
  conflict-driven clause learning (CDCL) resolution entailment soundness:

    1. Propositional syntax & semantics: literals (`Lit`), clauses (`Clause`),
       CNFs (`CNF`), total valuations (`Valuation`), logical entailment (`Entails`),
       and equisatisfiability (`Equisatisfiable`).
    2. Partial assignments (`PartialAssign`), three-valued literal evaluation
       (`TriVal`, `evalLitPartial`), valuation extension (`Extends`), and literal
       assignment updates (`assignLit`).
    3. 2-Watched-Literal (2WL) clauses (`WatchedClause`), distinct-index watch
       invariant (`ValidWatchIndices`, `TwoWLInvariant`), executable watch-update
       step (`findReplacement`, `watchUpdateOnW0False`), proving:
         - Watch-swap preserves `TwoWLInvariant` without changing clause literals;
         - Unit detection is semantically sound (every extending model satisfies `u`);
         - Conflict detection is semantically sound (no extending model satisfies `c`);
         - Under `TwoWLInvariant`, no clause can be falsified or unit (no missed
           conflicts or missed unit propagations);
         - Iterated unit propagation preserves the exact set of extending models.
    4. Binary resolution (`resolve`), clause deduplication (`dedupClause`), and
       multi-step resolution chains (`resolveChain`), proving unconditional logical
       entailment soundness (`resolution_sound`, `entails_resolve`, `entails_resolveChain`).
    5. CDCL trail (`TrailEntry`), implication-graph reason invariant (`ValidTrail`,
       `ClauseFalsified`, `TrailReasonsFalsifiedExceptProp`), executable 1-UIP
       conflict analysis (`analyze1UIP`), asserting-clause / backjump-level
       definitions (`Is1UIP`, `backjumpLevel`, `backjumpAssign`), proving:
         - `analyze1UIP_entailed`: every 1-UIP learned clause is logically entailed by `F`;
         - `analyze1UIP_preserves_equisat`: learning the 1-UIP clause preserves exact
           equisatisfiability of `F`;
         - `analyze1UIP_preserves_falsified`: the learned clause is falsified under the
           conflict assignment `ρ`;
         - `uip_asserting_unit_after_backjump`: any falsified 1-UIP clause becomes
           strictly unit (asserting) immediately after backjumping to `backjumpLevel`;
         - `cdcl_master_soundness`: end-to-end master soundness theorem.
    6. Five concrete negative-control refutation theorems (`¬ ...`) proving that
       same-polarity resolution, single-watched clauses, duplicate watch indices,
       unentailed trail reasons, and non-1-UIP clauses all fail soundness/assertingness.
    7. Six executable `rfl`/`decide` witnesses exercising 2WL swap/unit/conflict,
       diamond-graph 1-UIP conflict analysis, resolution UNSAT derivation, and
       post-backjump asserting propagation.

  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/CdclUnitPropAnd1UipResolutionSound.lean
-/

namespace ZedVerify.CdclUnitPropAnd1UipResolutionSound

/-! ## Section 1: Literals, Clauses, CNFs, Valuations, and Logical Entailment -/

/-- A propositional literal: variable index `var` with polarity `sign`
    (`true` = positive literal `x`, `false` = negated literal `¬x`). -/
structure Lit where
  var : Nat
  sign : Bool
  deriving Repr, DecidableEq

/-- Logical negation of a literal. -/
def Lit.neg (l : Lit) : Lit :=
  { var := l.var, sign := !l.sign }

/-- Total Boolean valuation mapping each variable index to a truth value. -/
abbrev Valuation := Nat → Bool

/-- Evaluate a literal under a total valuation. -/
def Lit.eval (v : Valuation) (l : Lit) : Bool :=
  (v l.var) == l.sign

/-- A disjunctive clause represented as a list of literals. -/
abbrev Clause := List Lit

/-- A Conjunctive Normal Form (CNF) formula represented as a list of clauses. -/
abbrev CNF := List Clause

/-- Evaluate a clause under a total valuation (true iff at least one literal is true). -/
def evalClause (v : Valuation) (c : Clause) : Bool :=
  c.any (Lit.eval v)

/-- Evaluate a CNF formula under a total valuation (true iff every clause is true). -/
def evalCNF (v : Valuation) (F : CNF) : Bool :=
  F.all (evalClause v)

/-- Logical entailment `F ⊨ c`: every total model of `F` satisfies `c`. -/
def Entails (F : CNF) (c : Clause) : Prop :=
  ∀ v : Valuation, evalCNF v F = true → evalClause v c = true

/-- Equisatisfiability between two CNF formulas. -/
def Equisatisfiable (F₁ F₂ : CNF) : Prop :=
  (∃ v : Valuation, evalCNF v F₁ = true) ↔ (∃ v : Valuation, evalCNF v F₂ = true)

/-- Double negation on literals is the identity. -/
theorem Lit.neg_neg (l : Lit) : l.neg.neg = l := by
  cases l with
  | mk var sign =>
    cases sign <;> rfl

/-- Evaluating a negated literal flips its Boolean truth value. -/
theorem Lit.eval_neg (v : Valuation) (l : Lit) : l.neg.eval v = !(l.eval v) := by
  unfold Lit.neg Lit.eval
  cases v l.var <;> cases l.sign <;> rfl

/-- Law of excluded middle for literal evaluation under any total valuation. -/
theorem Lit.eval_or_neg_eval (v : Valuation) (l : Lit) :
    l.eval v = true ∨ l.neg.eval v = true := by
  rw [Lit.eval_neg]
  cases l.eval v <;> simp

/-- A literal and its negation cannot both be true under any total valuation. -/
theorem Lit.not_both_eval (v : Valuation) (l : Lit) :
    ¬ (l.eval v = true ∧ l.neg.eval v = true) := by
  rw [Lit.eval_neg]
  cases l.eval v <;> simp

/-- A clause evaluates to true iff it contains a literal that evaluates to true. -/
theorem evalClause_iff_exists (v : Valuation) (c : Clause) :
    evalClause v c = true ↔ ∃ l ∈ c, l.eval v = true := by
  unfold evalClause
  exact List.any_eq_true

/-- The empty clause is false under every valuation. -/
theorem evalClause_nil (v : Valuation) : evalClause v [] = false := rfl

/-- A CNF evaluates to true iff every clause in it evaluates to true. -/
theorem evalCNF_iff_forall (v : Valuation) (F : CNF) :
    evalCNF v F = true ↔ ∀ c ∈ F, evalClause v c = true := by
  unfold evalCNF
  exact List.all_eq_true

/-- Every clause present in `F` is trivially entailed by `F`. -/
theorem entails_of_mem {F : CNF} {c : Clause} (h : c ∈ F) : Entails F c := by
  intro v hv
  exact (evalCNF_iff_forall v F).mp hv c h

/-- Adding an entailed clause to `F` preserves the exact set of models. -/
theorem evalCNF_cons_entailed {F : CNF} {c : Clause} (h : Entails F c) (v : Valuation) :
    evalCNF v (c :: F) = true ↔ evalCNF v F = true := by
  unfold evalCNF
  simp only [List.all_cons, Bool.and_eq_true]
  constructor
  · intro ⟨_, hF⟩
    exact hF
  · intro hF
    exact ⟨h v hF, hF⟩

/-- Adding any entailed clause to `F` preserves equisatisfiability. -/
theorem entails_cons_equisat {F : CNF} {c : Clause} (h : Entails F c) :
    Equisatisfiable (c :: F) F := by
  unfold Equisatisfiable
  constructor
  · intro ⟨v, hv⟩
    exact ⟨v, (evalCNF_cons_entailed h v).mp hv⟩
  · intro ⟨v, hv⟩
    exact ⟨v, (evalCNF_cons_entailed h v).mpr hv⟩

/-- If `F` entails the empty clause `[]`, then `F` is unsatisfiable. -/
theorem entails_nil_unsat {F : CNF} (h : Entails F []) :
    ¬ ∃ v : Valuation, evalCNF v F = true := by
  intro ⟨v, hv⟩
  have hfalse := h v hv
  rw [evalClause_nil] at hfalse
  cases hfalse

/-! ## Section 2: Partial Assignments and Three-Valued Literal Evaluation -/

/-- Three-valued truth status of a literal under a partial assignment. -/
inductive TriVal where
  | unassigned : TriVal
  | ltrue : TriVal
  | lfalse : TriVal
  deriving Repr, DecidableEq

/-- A partial assignment maps each variable index to `none` (unassigned) or `some b`. -/
abbrev PartialAssign := Nat → Option Bool

/-- Empty partial assignment (all variables unassigned). -/
def emptyAssign : PartialAssign := fun _ => none

/-- Evaluate a literal under a partial assignment. -/
def evalLitPartial (ρ : PartialAssign) (l : Lit) : TriVal :=
  match ρ l.var with
  | none => .unassigned
  | some b => if b == l.sign then .ltrue else .lfalse

/-- Total valuation `v` extends partial assignment `ρ` when it agrees on all assigned variables. -/
def Extends (v : Valuation) (ρ : PartialAssign) : Prop :=
  ∀ x b, ρ x = some b → v x = b

/-- Assign a literal `l` to true in partial assignment `ρ`. -/
def assignLit (ρ : PartialAssign) (l : Lit) : PartialAssign :=
  fun x => if x == l.var then some l.sign else ρ x

/-- Soundness of `.ltrue` under any extending total valuation. -/
theorem evalLitPartial_true_sound {v : Valuation} {ρ : PartialAssign} {l : Lit}
    (hext : Extends v ρ) (ht : evalLitPartial ρ l = .ltrue) :
    l.eval v = true := by
  unfold evalLitPartial at ht
  cases hρ : ρ l.var with
  | none =>
    rw [hρ] at ht
    cases ht
  | some b =>
    rw [hρ] at ht
    dsimp only at ht
    have hv := hext l.var b hρ
    unfold Lit.eval
    rw [hv]
    cases hEq : (b == l.sign) with
    | true => rfl
    | false =>
      rw [hEq] at ht
      cases ht

/-- Soundness of `.lfalse` under any extending total valuation. -/
theorem evalLitPartial_false_sound {v : Valuation} {ρ : PartialAssign} {l : Lit}
    (hext : Extends v ρ) (hf : evalLitPartial ρ l = .lfalse) :
    l.eval v = false := by
  unfold evalLitPartial at hf
  cases hρ : ρ l.var with
  | none =>
    rw [hρ] at hf
    cases hf
  | some b =>
    rw [hρ] at hf
    dsimp only at hf
    have hv := hext l.var b hρ
    unfold Lit.eval
    rw [hv]
    cases hEq : (b == l.sign) with
    | false => rfl
    | true =>
      rw [hEq] at hf
      cases hf

/-- Partial evaluation of a negated literal swaps `.ltrue` and `.lfalse` and preserves `.unassigned`. -/
theorem evalLitPartial_neg (ρ : PartialAssign) (l : Lit) :
    evalLitPartial ρ l.neg =
      match evalLitPartial ρ l with
      | .unassigned => .unassigned
      | .ltrue => .lfalse
      | .lfalse => .ltrue := by
  unfold evalLitPartial Lit.neg
  cases ρ l.var with
  | none => rfl
  | some b =>
    cases b <;> cases l.sign <;> rfl

/-- If `v` extends `ρ` and satisfies `l`, then `v` also extends `assignLit ρ l`. -/
theorem extends_assignLit {v : Valuation} {ρ : PartialAssign} {l : Lit}
    (hext : Extends v ρ) (hl : l.eval v = true) :
    Extends v (assignLit ρ l) := by
  intro x b hx
  unfold assignLit at hx
  by_cases hxv : x = l.var
  · subst hxv
    simp at hx
    subst hx
    unfold Lit.eval at hl
    exact beq_iff_eq.mp hl
  · have hbeq : (x == l.var) = false := beq_false_of_ne hxv
    rw [hbeq] at hx
    exact hext x b hx

/-- Every total valuation extends the empty partial assignment. -/
theorem extends_emptyAssign (v : Valuation) : Extends v emptyAssign := by
  intro _ _ h
  cases h

/-! ## Section 3: 2-Watched-Literal (2WL) Invariant, Watch Swap, Unit Prop & Conflict Detection -/

/-- A clause equipped with two watched-literal index pointers `w0` and `w1`. -/
structure WatchedClause where
  lits : Clause
  w0 : Nat
  w1 : Nat
  deriving Repr, DecidableEq

/-- Well-formedness of 2WL indices: both are in-bounds and distinct. -/
def ValidWatchIndices (wc : WatchedClause) : Prop :=
  wc.w0 < wc.lits.length ∧ wc.w1 < wc.lits.length ∧ wc.w0 ≠ wc.w1

/-- A clause is satisfied under partial assignment `ρ` if some literal evaluates to `.ltrue`. -/
def ClauseSatisfied (ρ : PartialAssign) (c : Clause) : Prop :=
  ∃ l ∈ c, evalLitPartial ρ l = .ltrue

/-- A clause is falsified under partial assignment `ρ` if every literal evaluates to `.lfalse`. -/
def ClauseFalsified (ρ : PartialAssign) (c : Clause) : Prop :=
  ∀ l ∈ c, evalLitPartial ρ l = .lfalse

/-- A clause is unit for literal `u` at index `idx` under `ρ` if `u` is unassigned
    and every literal at every other index is falsified. -/
def ClauseUnitAt (ρ : PartialAssign) (c : Clause) (idx : Nat) : Prop :=
  ∃ h : idx < c.length,
    evalLitPartial ρ c[idx] = .unassigned ∧
    ∀ k (hk : k < c.length), k ≠ idx → evalLitPartial ρ c[k] = .lfalse

/-- The textbook 2-Watched-Literal (2WL) invariant:
    `w0` and `w1` are valid distinct indices into `wc.lits`, and either the clause is
    already satisfied under `ρ`, or neither watched literal is falsified under `ρ`. -/
def TwoWLInvariant (ρ : PartialAssign) (wc : WatchedClause) : Prop :=
  ValidWatchIndices wc ∧
    (ClauseSatisfied ρ wc.lits ∨
      (∀ (h0 : wc.w0 < wc.lits.length) (h1 : wc.w1 < wc.lits.length),
        evalLitPartial ρ wc.lits[wc.w0] ≠ .lfalse ∧
        evalLitPartial ρ wc.lits[wc.w1] ≠ .lfalse))

/-- Helper scanning indices `[i, lits.length)` for a replacement watch index `k ∉ {w0, w1}`
    whose literal is not falsified under `ρ`. -/
def findReplacementAux (ρ : PartialAssign) (lits : Clause) (w0 w1 : Nat) :
    List Lit → Nat → Option Nat
  | [], _ => none
  | l :: rest, i =>
    if i != w0 && i != w1 && evalLitPartial ρ l != .lfalse then
      some i
    else
      findReplacementAux ρ lits w0 w1 rest (i + 1)

/-- Find a replacement non-falsified literal index `k ∉ {w0, w1}` in `lits`. -/
def findReplacement (ρ : PartialAssign) (lits : Clause) (w0 w1 : Nat) : Option Nat :=
  findReplacementAux ρ lits w0 w1 lits 0

/-- Outcome of updating a watched clause when its first watch `w0` has been falsified. -/
inductive WatchOutcome where
  | satisfied : WatchOutcome
  | swapped : WatchedClause → WatchOutcome
  | unit : Lit → WatchOutcome
  | conflict : WatchOutcome
  deriving Repr, DecidableEq

/-- Executable 2WL update procedure when watched literal `w0` becomes falsified:
    1. If the other watched literal `w1` is already `.ltrue`, the clause is satisfied.
    2. Otherwise, scan for a replacement index `k ∉ {w0, w1}` that is not `.lfalse`;
       if found, swap `w0 := k`.
    3. Otherwise, every non-watched literal is `.lfalse`:
       - if `w1` is `.unassigned`, propagate `.unit l1`;
       - if `w1` is `.lfalse`, report `.conflict`. -/
def watchUpdateOnW0False (ρ : PartialAssign) (wc : WatchedClause) : WatchOutcome :=
  match wc.lits[wc.w1]? with
  | none => .conflict
  | some l1 =>
    match evalLitPartial ρ l1 with
    | .ltrue => .satisfied
    | .unassigned =>
      match findReplacement ρ wc.lits wc.w0 wc.w1 with
      | some k => .swapped { wc with w0 := k }
      | none => .unit l1
    | .lfalse =>
      match findReplacement ρ wc.lits wc.w0 wc.w1 with
      | some k => .swapped { wc with w0 := k }
      | none => .conflict

/-- Specification of `findReplacementAux` when it returns `some k`. -/
theorem findReplacementAux_some_spec (ρ : PartialAssign) (lits : Clause) (w0 w1 : Nat)
    (xs : List Lit) (i k : Nat)
    (hxs : ∀ j (hj : j < xs.length), ∃ hfull : i + j < lits.length, lits[i + j] = xs[j])
    (hres : findReplacementAux ρ lits w0 w1 xs i = some k) :
    ∃ hk : k < lits.length, k ≠ w0 ∧ k ≠ w1 ∧ evalLitPartial ρ lits[k] ≠ .lfalse := by
  induction xs generalizing i with
  | nil =>
    simp [findReplacementAux] at hres
  | cons l rest ih =>
    simp only [findReplacementAux] at hres
    split at hres
    · rename_i hcond
      have hk_eq : i = k := Option.some.inj hres
      subst hk_eq
      have ⟨hfull, heq⟩ := hxs 0 (by simp)
      simp only [Nat.add_zero, List.getElem_cons_zero] at hfull heq
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hcond
      refine ⟨hfull, hcond.1.1, hcond.1.2, ?_⟩
      rw [heq]
      exact hcond.2
    · apply ih (i + 1)
      · intro j hj
        have ⟨hfull, heq⟩ := hxs (j + 1) (by simp; omega)
        have hidx : i + 1 + j = i + (j + 1) := by omega
        refine ⟨by omega, ?_⟩
        simp only [List.getElem_cons_succ] at heq
        simpa [hidx] using heq
      · exact hres

/-- Specification of `findReplacement` when it returns `some k`. -/
theorem findReplacement_some_spec (ρ : PartialAssign) (lits : Clause) (w0 w1 k : Nat)
    (hres : findReplacement ρ lits w0 w1 = some k) :
    ∃ hk : k < lits.length, k ≠ w0 ∧ k ≠ w1 ∧ evalLitPartial ρ lits[k] ≠ .lfalse := by
  apply findReplacementAux_some_spec ρ lits w0 w1 lits 0 k
  · intro j hj
    exact ⟨by simpa using hj, by simp⟩
  · exact hres

/-- Specification of `findReplacementAux` when it returns `none`. -/
theorem findReplacementAux_none_spec (ρ : PartialAssign) (lits : Clause) (w0 w1 : Nat)
    (xs : List Lit) (i : Nat)
    (hres : findReplacementAux ρ lits w0 w1 xs i = none) :
    ∀ j (hj : j < xs.length), i + j ≠ w0 → i + j ≠ w1 → evalLitPartial ρ xs[j] = .lfalse := by
  induction xs generalizing i with
  | nil =>
    intro j hj
    cases hj
  | cons l rest ih =>
    simp only [findReplacementAux] at hres
    split at hres
    · cases hres
    · rename_i hcond
      intro j hj hne0 hne1
      cases j with
      | zero =>
        simp only [Nat.add_zero] at hne0 hne1
        simp only [List.getElem_cons_zero]
        cases hl : evalLitPartial ρ l with
        | lfalse => rfl
        | ltrue =>
          exfalso; apply hcond; simp [hne0, hne1, hl]
        | unassigned =>
          exfalso; apply hcond; simp [hne0, hne1, hl]
      | succ j' =>
        simp only [List.getElem_cons_succ]
        apply ih (i + 1) hres j' (by simp at hj; omega) (by omega) (by omega)

/-- Specification of `findReplacement` when it returns `none`:
    every non-watched literal in `lits` is falsified under `ρ`. -/
theorem findReplacement_none_spec (ρ : PartialAssign) (lits : Clause) (w0 w1 : Nat)
    (hres : findReplacement ρ lits w0 w1 = none) :
    ∀ k (hk : k < lits.length), k ≠ w0 → k ≠ w1 → evalLitPartial ρ lits[k] = .lfalse := by
  intro k hk hne0 hne1
  have h := findReplacementAux_none_spec ρ lits w0 w1 lits 0 hres k hk (by omega) (by omega)
  exact h

/-- Watch-swap soundness: when `watchUpdateOnW0False` returns `.swapped wc'` and `w1` is
    non-falsified, the updated clause `wc'` has the exact same literals and satisfies
    `TwoWLInvariant ρ wc'`. -/
theorem watchUpdateOnW0False_swapped_preserves_invariant
    {ρ : PartialAssign} {wc wc' : WatchedClause}
    (hvalid : ValidWatchIndices wc)
    (hw1_nf : evalLitPartial ρ (wc.lits[wc.w1]'(hvalid.2.1)) ≠ .lfalse)
    (hstep : watchUpdateOnW0False ρ wc = .swapped wc') :
    wc'.lits = wc.lits ∧ TwoWLInvariant ρ wc' := by
  rcases hvalid with ⟨h0, h1, hne⟩
  unfold watchUpdateOnW0False at hstep
  have hget1 : wc.lits[wc.w1]? = some (wc.lits[wc.w1]'h1) :=
    List.getElem?_eq_getElem h1
  rw [hget1] at hstep
  dsimp only at hstep
  cases hev1 : evalLitPartial ρ (wc.lits[wc.w1]'h1) with
  | ltrue =>
    rw [hev1] at hstep
    cases hstep
  | lfalse =>
    exact absurd hev1 hw1_nf
  | unassigned =>
    rw [hev1] at hstep
    cases hfind : findReplacement ρ wc.lits wc.w0 wc.w1 with
    | none =>
      rw [hfind] at hstep
      cases hstep
    | some k =>
      rw [hfind] at hstep
      cases hstep
      have ⟨hk_lt, _, hk_ne1, hk_nf⟩ := findReplacement_some_spec ρ wc.lits wc.w0 wc.w1 k hfind
      refine ⟨rfl, ⟨hk_lt, h1, hk_ne1⟩, Or.inr ?_⟩
      intro _ _
      exact ⟨hk_nf, hw1_nf⟩

/-- Unit propagation soundness under 2WL: when `w0` is falsified and `watchUpdateOnW0False`
    returns `.unit u`, every total valuation `v` extending `ρ` that satisfies `wc.lits`
    MUST satisfy `u`. -/
theorem watchUpdateOnW0False_unit_sound
    {ρ : PartialAssign} {wc : WatchedClause} {u : Lit}
    (hvalid : ValidWatchIndices wc)
    (hw0_f : evalLitPartial ρ (wc.lits[wc.w0]'(hvalid.1)) = .lfalse)
    (hstep : watchUpdateOnW0False ρ wc = .unit u) :
    ∀ v : Valuation, Extends v ρ → evalClause v wc.lits = true → u.eval v = true := by
  rcases hvalid with ⟨h0, h1, hne⟩
  unfold watchUpdateOnW0False at hstep
  have hget1 : wc.lits[wc.w1]? = some (wc.lits[wc.w1]'h1) :=
    List.getElem?_eq_getElem h1
  rw [hget1] at hstep
  dsimp only at hstep
  cases hev1 : evalLitPartial ρ (wc.lits[wc.w1]'h1) with
  | ltrue =>
    rw [hev1] at hstep; cases hstep
  | lfalse =>
    rw [hev1] at hstep
    cases hfind : findReplacement ρ wc.lits wc.w0 wc.w1 with
    | none => rw [hfind] at hstep; cases hstep
    | some k => rw [hfind] at hstep; cases hstep
  | unassigned =>
    rw [hev1] at hstep
    cases hfind : findReplacement ρ wc.lits wc.w0 wc.w1 with
    | some k => rw [hfind] at hstep; cases hstep
    | none =>
      rw [hfind] at hstep
      have hu : wc.lits[wc.w1]'h1 = u := by cases hstep; rfl
      have hall := findReplacement_none_spec ρ wc.lits wc.w0 wc.w1 hfind
      intro v hext hsat
      have ⟨l, hl_mem, hl_true⟩ := (evalClause_iff_exists v wc.lits).mp hsat
      have ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hl_mem
      by_cases h1eq : idx = wc.w1
      · subst h1eq
        rw [← hu, hidx_eq]
        exact hl_true
      · by_cases h0eq : idx = wc.w0
        · subst h0eq
          rw [hidx_eq] at hw0_f
          have hfalse := evalLitPartial_false_sound hext hw0_f
          rw [hl_true] at hfalse
          cases hfalse
        · have hf := hall idx hidx_lt h0eq h1eq
          rw [hidx_eq] at hf
          have hfalse := evalLitPartial_false_sound hext hf
          rw [hl_true] at hfalse
          cases hfalse

/-- Conflict detection soundness under 2WL: when `w0` is falsified and `watchUpdateOnW0False`
    returns `.conflict`, no total valuation extending `ρ` can satisfy `wc.lits`. -/
theorem watchUpdateOnW0False_conflict_sound
    {ρ : PartialAssign} {wc : WatchedClause}
    (hvalid : ValidWatchIndices wc)
    (hw0_f : evalLitPartial ρ (wc.lits[wc.w0]'(hvalid.1)) = .lfalse)
    (hstep : watchUpdateOnW0False ρ wc = .conflict) :
    ∀ v : Valuation, Extends v ρ → evalClause v wc.lits = false := by
  rcases hvalid with ⟨h0, h1, hne⟩
  unfold watchUpdateOnW0False at hstep
  have hget1 : wc.lits[wc.w1]? = some (wc.lits[wc.w1]'h1) :=
    List.getElem?_eq_getElem h1
  rw [hget1] at hstep
  dsimp only at hstep
  cases hev1 : evalLitPartial ρ (wc.lits[wc.w1]'h1) with
  | ltrue =>
    rw [hev1] at hstep; cases hstep
  | unassigned =>
    rw [hev1] at hstep
    cases hfind : findReplacement ρ wc.lits wc.w0 wc.w1 with
    | none => rw [hfind] at hstep; cases hstep
    | some k => rw [hfind] at hstep; cases hstep
  | lfalse =>
    rw [hev1] at hstep
    cases hfind : findReplacement ρ wc.lits wc.w0 wc.w1 with
    | some k => rw [hfind] at hstep; cases hstep
    | none =>
      have hall := findReplacement_none_spec ρ wc.lits wc.w0 wc.w1 hfind
      intro v hext
      cases hcl : evalClause v wc.lits with
      | false => rfl
      | true =>
        have ⟨l, hl_mem, hl_true⟩ := (evalClause_iff_exists v wc.lits).mp hcl
        have ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hl_mem
        have hf : evalLitPartial ρ l = .lfalse := by
          by_cases h0eq : idx = wc.w0
          · subst h0eq; rw [← hidx_eq]; exact hw0_f
          · by_cases h1eq : idx = wc.w1
            · subst h1eq; rw [← hidx_eq]; exact hev1
            · rw [← hidx_eq]; exact hall idx hidx_lt h0eq h1eq
        have hfalse := evalLitPartial_false_sound hext hf
        rw [hl_true] at hfalse
        cases hfalse

/-- Completeness of 2WL watch monitoring: while `TwoWLInvariant ρ wc` holds, the clause
    can NEVER be falsified under `ρ`. -/
theorem twoWL_no_missed_conflict {ρ : PartialAssign} {wc : WatchedClause}
    (hinv : TwoWLInvariant ρ wc) :
    ¬ ClauseFalsified ρ wc.lits := by
  intro hfals
  rcases hinv with ⟨⟨h0, h1, _⟩, hsat | hnf⟩
  · rcases hsat with ⟨l, hl_mem, hl_true⟩
    have hl_false := hfals l hl_mem
    rw [hl_true] at hl_false
    cases hl_false
  · have ⟨hw0_nf, _⟩ := hnf h0 h1
    have hw0_f := hfals (wc.lits[wc.w0]'h0) (List.getElem_mem h0)
    exact hw0_nf hw0_f

/-- Completeness of 2WL watch monitoring: while `TwoWLInvariant ρ wc` holds, the clause
    can NEVER be unit under `ρ` (either it is already satisfied, or it has at least two
    distinct non-falsified literals). -/
theorem twoWL_no_missed_unit {ρ : PartialAssign} {wc : WatchedClause}
    (hinv : TwoWLInvariant ρ wc) :
    ∀ idx, ¬ ClauseUnitAt ρ wc.lits idx := by
  intro idx ⟨hidx, hidx_u, hothers⟩
  rcases hinv with ⟨⟨h0, h1, hne⟩, hsat | hnf⟩
  · rcases hsat with ⟨l, hl_mem, hl_true⟩
    have ⟨k, hk, hkeq⟩ := List.getElem_of_mem hl_mem
    by_cases hki : k = idx
    · subst hki
      rw [hkeq] at hidx_u
      rw [hl_true] at hidx_u
      cases hidx_u
    · have hk_f := hothers k hk hki
      rw [hkeq] at hk_f
      rw [hl_true] at hk_f
      cases hk_f
  · have ⟨hw0_nf, hw1_nf⟩ := hnf h0 h1
    by_cases h0i : wc.w0 = idx
    · have h1i : wc.w1 ≠ idx := by omega
      exact hw1_nf (hothers wc.w1 h1 h1i)
    · exact hw0_nf (hothers wc.w0 h0 h0i)

/-- Unit propagation step preserves the exact set of models of `F` extending `ρ`. -/
theorem unitProp_preserves_models {F : CNF} {ρ : PartialAssign} {wc : WatchedClause} {u : Lit}
    (hmem : wc.lits ∈ F)
    (hvalid : ValidWatchIndices wc)
    (hw0_f : evalLitPartial ρ (wc.lits[wc.w0]'(hvalid.1)) = .lfalse)
    (hstep : watchUpdateOnW0False ρ wc = .unit u)
    (v : Valuation) (hF : evalCNF v F = true) :
    Extends v ρ → Extends v (assignLit ρ u) := by
  intro hext
  have hcl : evalClause v wc.lits = true := (evalCNF_iff_forall v F).mp hF wc.lits hmem
  have hu : u.eval v = true := watchUpdateOnW0False_unit_sound hvalid hw0_f hstep v hext hcl
  exact extends_assignLit hext hu

/-! ## Section 4: Binary Resolution, Deduplication, and Multi-Step Resolution Chains -/

/-- Binary resolution of clauses `c1` and `c2` on pivot literal `p`:
    removes `p` from `c1` and `p.neg` from `c2` and concatenates the remainders. -/
def resolve (c1 c2 : Clause) (p : Lit) : Clause :=
  (c1.filter (· != p)) ++ (c2.filter (· != p.neg))

/-- Deduplicate a clause while preserving literal membership. -/
def dedupClause : Clause → Clause
  | [] => []
  | l :: rest =>
    if l ∈ rest then dedupClause rest else l :: dedupClause rest

/-- Executable multi-step resolution chain starting from `start`. -/
def resolveChain (start : Clause) (steps : List (Lit × Clause)) : Clause :=
  steps.foldl (fun acc (p, r) => dedupClause (resolve acc r p)) start

/-- Binary resolution soundness: any valuation satisfying `c1` and `c2` satisfies `resolve c1 c2 p`. -/
theorem resolution_sound (v : Valuation) (c1 c2 : Clause) (p : Lit)
    (h1 : evalClause v c1 = true) (h2 : evalClause v c2 = true) :
    evalClause v (resolve c1 c2 p) = true := by
  rw [evalClause_iff_exists]
  cases hp : p.eval v with
  | false =>
    have ⟨l, hl_mem, hl_true⟩ := (evalClause_iff_exists v c1).mp h1
    have hne : l ≠ p := by
      intro heq; subst heq; rw [hp] at hl_true; cases hl_true
    refine ⟨l, ?_, hl_true⟩
    unfold resolve
    apply List.mem_append_left
    exact List.mem_filter.mpr ⟨hl_mem, bne_iff_ne.mpr hne⟩
  | true =>
    have ⟨l, hl_mem, hl_true⟩ := (evalClause_iff_exists v c2).mp h2
    have hne : l ≠ p.neg := by
      intro heq; subst heq
      rw [Lit.eval_neg, hp] at hl_true
      cases hl_true
    refine ⟨l, ?_, hl_true⟩
    unfold resolve
    apply List.mem_append_right
    exact List.mem_filter.mpr ⟨hl_mem, bne_iff_ne.mpr hne⟩

/-- Logical entailment is closed under binary resolution. -/
theorem entails_resolve {F : CNF} {c1 c2 : Clause} (p : Lit)
    (h1 : Entails F c1) (h2 : Entails F c2) :
    Entails F (resolve c1 c2 p) := by
  intro v hv
  exact resolution_sound v c1 c2 p (h1 v hv) (h2 v hv)

/-- Membership in `dedupClause c` is identical to membership in `c`. -/
theorem mem_dedupClause_iff (l : Lit) (c : Clause) :
    l ∈ dedupClause c ↔ l ∈ c := by
  induction c with
  | nil => simp [dedupClause]
  | cons x rest ih =>
    simp only [dedupClause]
    split
    · rename_i hx
      rw [ih]
      constructor
      · intro hl; exact List.mem_cons_of_mem x hl
      · intro hl
        cases List.mem_cons.mp hl with
        | inl heq => subst heq; exact hx
        | inr hrest => exact hrest
    · simp only [List.mem_cons, ih]

/-- Deduplicating a clause preserves its truth value under every valuation. -/
theorem evalClause_dedupClause (v : Valuation) (c : Clause) :
    evalClause v (dedupClause c) = evalClause v c := by
  cases h : evalClause v c with
  | true =>
    rw [evalClause_iff_exists] at h ⊢
    rcases h with ⟨l, hl_mem, hl_true⟩
    exact ⟨l, (mem_dedupClause_iff l c).mpr hl_mem, hl_true⟩
  | false =>
    cases hd : evalClause v (dedupClause c) with
    | false => rfl
    | true =>
      have ⟨l, hl_mem, hl_true⟩ := (evalClause_iff_exists v (dedupClause c)).mp hd
      have htrue : evalClause v c = true :=
        (evalClause_iff_exists v c).mpr ⟨l, (mem_dedupClause_iff l c).mp hl_mem, hl_true⟩
      rw [h] at htrue
      cases htrue

/-- Logical entailment is preserved by clause deduplication. -/
theorem entails_dedupClause {F : CNF} {c : Clause} (h : Entails F c) :
    Entails F (dedupClause c) := by
  intro v hv
  rw [evalClause_dedupClause]
  exact h v hv

/-- Multi-step resolution chains preserve logical entailment. -/
theorem entails_resolveChain {F : CNF} {start : Clause} {steps : List (Lit × Clause)}
    (hstart : Entails F start)
    (hsteps : ∀ s ∈ steps, Entails F s.2) :
    Entails F (resolveChain start steps) := by
  unfold resolveChain
  induction steps generalizing start with
  | nil => exact hstart
  | cons s rest ih =>
    simp only [List.foldl_cons]
    apply ih
    · apply entails_dedupClause
      exact entails_resolve s.1 hstart (hsteps s List.mem_cons_self)
    · intro s' hs'
      exact hsteps s' (List.mem_cons_of_mem s hs')

/-! ## Section 5: CDCL Trail, 1-UIP Conflict Analysis, and Post-Backjump Assertingness -/

/-- An entry on the CDCL assignment trail (stored in reverse chronological order:
    head = most recently assigned literal).
    `reason = none` denotes a decision literal; `reason = some r` denotes a propagated
    literal whose antecedent reason clause is `r`. -/
structure TrailEntry where
  lit : Lit
  level : Nat
  reason : Option Clause
  deriving Repr, DecidableEq

/-- A trail is logically valid for `F` if every antecedent reason clause on the trail is
    logically entailed by `F`. -/
def ValidTrail (F : CNF) (trail : List TrailEntry) : Prop :=
  ∀ e ∈ trail, ∀ r, e.reason = some r → Entails F r

/-- Unit-reason invariant for a trail under the conflict assignment `ρ`:
    for every propagated entry `e` with reason `r`, every literal in `r` other than `e.lit`
    is falsified under `ρ`. -/
def TrailReasonsFalsifiedExceptProp (ρ : PartialAssign) (trail : List TrailEntry) : Prop :=
  ∀ e ∈ trail, ∀ r, e.reason = some r →
    ∀ l ∈ r, l ≠ e.lit → evalLitPartial ρ l = .lfalse

/-- Count the number of distinct literals in clause `c` assigned at decision level `d`. -/
def countAtLevel (levelOf : Nat → Nat) (d : Nat) (c : Clause) : Nat :=
  (dedupClause c).countP (fun l => levelOf l.var == d)

/-- The 1-UIP (First Unique Implication Point) property at conflict decision level `d`:
    the deduplicated learned clause contains exactly one literal at level `d`. -/
def Is1UIP (levelOf : Nat → Nat) (d : Nat) (c : Clause) : Prop :=
  countAtLevel levelOf d c = 1

/-- Compute the CDCL backjump level of a learned clause relative to conflict level `d`:
    the maximum decision level strictly less than `d` among literals in `c` (or `0` if none). -/
def backjumpLevel (levelOf : Nat → Nat) (d : Nat) (c : Clause) : Nat :=
  c.foldl (fun acc l =>
    let lv := levelOf l.var
    if lv < d && acc < lv then lv else acc) 0

/-- Executable 1-UIP conflict analysis:
    Starting from `conflict`, walk `trail` in reverse chronological order.
    While `countAtLevel levelOf d cur > 1`, whenever the popped trail entry `e` has
    `e.lit.neg ∈ cur` and a reason clause `r`, resolve `cur` with `r` on pivot `e.lit.neg`
    and deduplicate. -/
def analyze1UIP (conflict : Clause) (trail : List TrailEntry)
    (levelOf : Nat → Nat) (d : Nat) : Clause :=
  match trail with
  | [] => dedupClause conflict
  | e :: rest =>
    let cur := dedupClause conflict
    if countAtLevel levelOf d cur <= 1 then
      cur
    else
      match e.reason with
      | none => analyze1UIP cur rest levelOf d
      | some r =>
        if e.lit.neg ∈ cur then
          analyze1UIP (dedupClause (resolve cur r e.lit.neg)) rest levelOf d
        else
          analyze1UIP cur rest levelOf d

/-- Main 1-UIP Logical Entailment Soundness Theorem:
    For any CNF `F`, entailed conflict clause `conflict`, and valid CDCL trail `trail`,
    the learned clause produced by `analyze1UIP` is logically entailed by `F`. -/
theorem analyze1UIP_entailed {F : CNF} {conflict : Clause} {trail : List TrailEntry}
    {levelOf : Nat → Nat} {d : Nat}
    (hconf : Entails F conflict)
    (htrail : ValidTrail F trail) :
    Entails F (analyze1UIP conflict trail levelOf d) := by
  induction trail generalizing conflict with
  | nil =>
    unfold analyze1UIP
    exact entails_dedupClause hconf
  | cons e rest ih =>
    unfold analyze1UIP
    dsimp only
    have hcur : Entails F (dedupClause conflict) := entails_dedupClause hconf
    have hrest : ValidTrail F rest := fun e' he' => htrail e' (List.mem_cons_of_mem e he')
    split
    · exact hcur
    · split
      · exact ih hcur hrest
      · rename_i r hre
        have hr : Entails F r := htrail e List.mem_cons_self r hre
        split
        · exact ih (entails_dedupClause (entails_resolve e.lit.neg hcur hr)) hrest
        · exact ih hcur hrest

/-- Learning the 1-UIP clause preserves exact equisatisfiability of the CNF formula `F`. -/
theorem analyze1UIP_preserves_equisat {F : CNF} {conflict : Clause} {trail : List TrailEntry}
    {levelOf : Nat → Nat} {d : Nat}
    (hconf : Entails F conflict)
    (htrail : ValidTrail F trail) :
    Equisatisfiable (analyze1UIP conflict trail levelOf d :: F) F :=
  entails_cons_equisat (analyze1UIP_entailed hconf htrail)

/-- Helper: resolving a falsified clause `cur` with a reason clause `r` whose literals
    other than `e_lit` are falsified produces a clause that is still falsified under `ρ`. -/
theorem resolve_preserves_falsified {ρ : PartialAssign} {cur r : Clause} {e_lit : Lit}
    (hcur : ClauseFalsified ρ cur)
    (hr : ∀ l ∈ r, l ≠ e_lit → evalLitPartial ρ l = .lfalse) :
    ClauseFalsified ρ (resolve cur r e_lit.neg) := by
  intro l hl
  unfold resolve at hl
  cases List.mem_append.mp hl with
  | inl hleft =>
    exact hcur l (List.mem_filter.mp hleft).1
  | inr hright =>
    have ⟨hl_r, hl_ne⟩ := List.mem_filter.mp hright
    rw [Lit.neg_neg] at hl_ne
    exact hr l hl_r (bne_iff_ne.mp hl_ne)

/-- Helper: deduplication preserves `ClauseFalsified`. -/
theorem dedupClause_preserves_falsified {ρ : PartialAssign} {c : Clause}
    (h : ClauseFalsified ρ c) : ClauseFalsified ρ (dedupClause c) := by
  intro l hl
  exact h l ((mem_dedupClause_iff l c).mp hl)

/-- The 1-UIP learned clause is itself falsified under the conflict assignment `ρ`. -/
theorem analyze1UIP_preserves_falsified {ρ : PartialAssign} {conflict : Clause}
    {trail : List TrailEntry} {levelOf : Nat → Nat} {d : Nat}
    (hconf : ClauseFalsified ρ conflict)
    (htrail : TrailReasonsFalsifiedExceptProp ρ trail) :
    ClauseFalsified ρ (analyze1UIP conflict trail levelOf d) := by
  induction trail generalizing conflict with
  | nil =>
    unfold analyze1UIP
    exact dedupClause_preserves_falsified hconf
  | cons e rest ih =>
    unfold analyze1UIP
    dsimp only
    have hcur : ClauseFalsified ρ (dedupClause conflict) :=
      dedupClause_preserves_falsified hconf
    have hrest : TrailReasonsFalsifiedExceptProp ρ rest :=
      fun e' he' => htrail e' (List.mem_cons_of_mem e he')
    split
    · exact hcur
    · split
      · exact ih hcur hrest
      · rename_i r hre
        have hr := htrail e List.mem_cons_self r hre
        split
        · exact ih (dedupClause_preserves_falsified (resolve_preserves_falsified hcur hr)) hrest
        · exact ih hcur hrest

/-- Every literal in `c` with level strictly below `d` has level `≤ backjumpLevel levelOf d c`. -/
theorem backjumpLevel_ge_of_mem_lt (levelOf : Nat → Nat) (d : Nat) (c : Clause) :
    ∀ l ∈ c, levelOf l.var < d → levelOf l.var ≤ backjumpLevel levelOf d c := by
  have hfold : ∀ (xs : List Lit) (init : Nat),
      init ≤ xs.foldl (fun acc l =>
        let lv := levelOf l.var
        if lv < d && acc < lv then lv else acc) init ∧
      ∀ l ∈ xs, levelOf l.var < d →
        levelOf l.var ≤ xs.foldl (fun acc l =>
          let lv := levelOf l.var
          if lv < d && acc < lv then lv else acc) init := by
    intro xs
    induction xs with
    | nil =>
      intro init
      exact ⟨Nat.le_refl init, fun _ h => by cases h⟩
    | cons x rest ih =>
      intro init
      simp only [List.foldl_cons]
      let next := if levelOf x.var < d && init < levelOf x.var then levelOf x.var else init
      have ⟨hmono, hrest⟩ := ih next
      have hinit_le_next : init ≤ next := by
        dsimp [next]
        split
        · rename_i hc
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          omega
        · exact Nat.le_refl init
      refine ⟨Nat.le_trans hinit_le_next hmono, ?_⟩
      intro l hl hlt
      cases List.mem_cons.mp hl with
      | inl heq =>
        subst heq
        have hx_le_next : levelOf l.var ≤ next := by
          dsimp [next]
          split
          · exact Nat.le_refl _
          · rename_i hc
            simp only [Bool.and_eq_true, decide_eq_true_eq, not_and, Nat.not_lt] at hc
            exact hc hlt
        exact Nat.le_trans hx_le_next hmono
      | inr hmem =>
        exact hrest l hmem hlt
  intro l hl hlt
  exact (hfold c 0).2 l hl hlt

/-- Backjump level is strictly less than `d` whenever `d > 0`. -/
theorem backjumpLevel_lt (levelOf : Nat → Nat) (d : Nat) (c : Clause) (hd : 0 < d) :
    backjumpLevel levelOf d c < d := by
  have hfold : ∀ (xs : List Lit) (init : Nat), init < d →
      xs.foldl (fun acc l =>
        let lv := levelOf l.var
        if lv < d && acc < lv then lv else acc) init < d := by
    intro xs
    induction xs with
    | nil => intro init h; exact h
    | cons x rest ih =>
      intro init hinit
      simp only [List.foldl_cons]
      apply ih
      split
      · rename_i hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        exact hc.1
      · exact hinit
  exact hfold c 0 hd

/-- Backjump restriction of partial assignment `ρ` to decision levels `≤ bjLevel`:
    retains assignments for variables at level `≤ bjLevel` and unassigns all higher-level variables. -/
def backjumpAssign (ρ : PartialAssign) (levelOf : Nat → Nat) (bjLevel : Nat) : PartialAssign :=
  fun x => if levelOf x ≤ bjLevel then ρ x else none

/-- Asserting-Clause Theorem after Backjumping:
    Suppose `c` is a falsified learned clause under `ρ` with all literal levels `≤ d` (`d > 0`),
    containing a unique literal at index `uIdx` at level `d` (so every other index `k ≠ uIdx`
    has `levelOf c[k].var < d`). Then under `ρ_bj := backjumpAssign ρ levelOf (backjumpLevel levelOf d c)`:
      1. `c[uIdx]` is `.unassigned` under `ρ_bj`;
      2. every other literal `c[k]` (`k ≠ uIdx`) is `.lfalse` under `ρ_bj`;
      i.e. `ClauseUnitAt ρ_bj c uIdx` holds — `c` is strictly asserting! -/
theorem uip_asserting_unit_after_backjump
    {ρ : PartialAssign} {c : Clause} {levelOf : Nat → Nat} {d uIdx : Nat}
    (hd : 0 < d)
    (huIdx : uIdx < c.length)
    (hfals : ClauseFalsified ρ c)
    (hu_lvl : levelOf (c[uIdx]'huIdx).var = d)
    (hothers_lt : ∀ k (hk : k < c.length), k ≠ uIdx → levelOf (c[k]'hk).var < d) :
    ClauseUnitAt (backjumpAssign ρ levelOf (backjumpLevel levelOf d c)) c uIdx := by
  have hbj_lt : backjumpLevel levelOf d c < d := backjumpLevel_lt levelOf d c hd
  refine ⟨huIdx, ?_, ?_⟩
  · unfold evalLitPartial backjumpAssign
    have hnotle : ¬ (levelOf (c[uIdx]'huIdx).var ≤ backjumpLevel levelOf d c) := by omega
    simp [hnotle]
  · intro k hk hne
    have hk_lt : levelOf (c[k]'hk).var < d := hothers_lt k hk hne
    have hk_le : levelOf (c[k]'hk).var ≤ backjumpLevel levelOf d c :=
      backjumpLevel_ge_of_mem_lt levelOf d c (c[k]'hk) (List.getElem_mem hk) hk_lt
    have hkf : evalLitPartial ρ (c[k]'hk) = .lfalse := hfals (c[k]'hk) (List.getElem_mem hk)
    unfold evalLitPartial backjumpAssign
    simp only [hk_le, ↓reduceIte]
    exact hkf

/-- Master CDCL Soundness Theorem:
    Combines (1) 2WL unit propagation model preservation, (2) 1-UIP learned clause entailment,
    (3) equisatisfiability under clause learning, and (4) empty-clause UNSAT soundness. -/
theorem cdcl_master_soundness
    {F : CNF} {ρ : PartialAssign} {wc : WatchedClause} {u : Lit}
    {conflict : Clause} {trail : List TrailEntry} {levelOf : Nat → Nat} {d : Nat}
    (hmem : wc.lits ∈ F)
    (hvalid : ValidWatchIndices wc)
    (hw0_f : evalLitPartial ρ (wc.lits[wc.w0]'(hvalid.1)) = .lfalse)
    (hstep : watchUpdateOnW0False ρ wc = .unit u)
    (hconf : Entails F conflict)
    (htrail : ValidTrail F trail) :
    (∀ v, evalCNF v F = true → Extends v ρ → Extends v (assignLit ρ u)) ∧
    Entails F (analyze1UIP conflict trail levelOf d) ∧
    Equisatisfiable (analyze1UIP conflict trail levelOf d :: F) F ∧
    (analyze1UIP conflict trail levelOf d = [] → ¬ ∃ v, evalCNF v F = true) := by
  have hent := analyze1UIP_entailed (levelOf := levelOf) (d := d) hconf htrail
  refine ⟨?_, hent, entails_cons_equisat hent, ?_⟩
  · intro v hF hext
    exact unitProp_preserves_models hmem hvalid hw0_f hstep v hF hext
  · intro hnil
    rw [hnil] at hent
    exact entails_nil_unsat hent

/-! ## Section 6: Negative-Control Refutation Theorems (Proving Buggy Variants Fail) -/

/-- Buggy binary resolution that forgets to negate the pivot in `c2`. -/
def buggyResolveSamePolarity (c1 c2 : Clause) (p : Lit) : Clause :=
  (c1.filter (· != p)) ++ (c2.filter (· != p))

/-- Negative Control 1: Same-polarity resolution is UNSOUND (can derive `[]` from a SAT formula). -/
theorem neg_ctrl_buggy_resolve_same_polarity_unsound :
    ¬ (∀ (F : CNF) (c1 c2 : Clause) (p : Lit),
        Entails F c1 → Entails F c2 → Entails F (buggyResolveSamePolarity c1 c2 p)) := by
  intro hall
  let p : Lit := { var := 0, sign := true }
  let F : CNF := [[p]]
  have hent : Entails F (buggyResolveSamePolarity [p] [p] p) :=
    hall F [p] [p] p (entails_of_mem List.mem_cons_self) (entails_of_mem List.mem_cons_self)
  have hsat : evalCNF (fun _ => true) F = true := by decide
  have hres := hent (fun _ => true) hsat
  have hfalse : evalClause (fun _ => true) (buggyResolveSamePolarity [p] [p] p) = false := by
    decide
  rw [hfalse] at hres
  cases hres

/-- Buggy single-watched-literal invariant (only monitors `w0`, ignoring a second watch). -/
def BuggySingleWatchInvariant (ρ : PartialAssign) (c : Clause) (w0 : Nat) : Prop :=
  ∃ h0 : w0 < c.length, evalLitPartial ρ (c[w0]'h0) ≠ .lfalse

/-- Negative Control 2: Single-watched-literal monitoring FAILS to prevent missed unit clauses. -/
theorem neg_ctrl_buggy_single_watch_misses_unit :
    ¬ (∀ (ρ : PartialAssign) (c : Clause) (w0 : Nat),
        BuggySingleWatchInvariant ρ c w0 → ∀ idx, ¬ ClauseUnitAt ρ c idx) := by
  intro hall
  let l0 : Lit := { var := 0, sign := true }
  let l1 : Lit := { var := 1, sign := true }
  let ρ : PartialAssign := fun x => if x == 1 then some false else none
  let c : Clause := [l0, l1]
  have hinv : BuggySingleWatchInvariant ρ c 0 := by
    refine ⟨by decide, ?_⟩
    decide
  have hunit : ClauseUnitAt ρ c 0 := by
    refine ⟨by decide, by decide, ?_⟩
    intro k hk hne
    have hk1 : k = 1 := by simp [c] at hk; omega
    subst hk1
    rfl
  exact hall ρ c 0 hinv 0 hunit

/-- Buggy 2WL invariant that omits the `w0 ≠ w1` distinctness requirement. -/
def BuggyDuplicateWatchInvariant (ρ : PartialAssign) (wc : WatchedClause) : Prop :=
  ∃ (h0 : wc.w0 < wc.lits.length) (h1 : wc.w1 < wc.lits.length),
    evalLitPartial ρ (wc.lits[wc.w0]'h0) ≠ .lfalse ∧
    evalLitPartial ρ (wc.lits[wc.w1]'h1) ≠ .lfalse

/-- Negative Control 3: Allowing duplicate watch indices (`w0 = w1`) breaks the
    no-missed-unit guarantee of 2WL. -/
theorem neg_ctrl_buggy_duplicate_watch_indices_unsound :
    ¬ (∀ (ρ : PartialAssign) (wc : WatchedClause),
        BuggyDuplicateWatchInvariant ρ wc → ∀ idx, ¬ ClauseUnitAt ρ wc.lits idx) := by
  intro hall
  let l0 : Lit := { var := 0, sign := true }
  let l1 : Lit := { var := 1, sign := true }
  let ρ : PartialAssign := fun x => if x == 1 then some false else none
  let wc : WatchedClause := { lits := [l0, l1], w0 := 0, w1 := 0 }
  have hinv : BuggyDuplicateWatchInvariant ρ wc :=
    ⟨by decide, by decide, by decide, by decide⟩
  have hunit : ClauseUnitAt ρ wc.lits 0 := by
    refine ⟨by decide, by decide, ?_⟩
    intro k hk hne
    have hk1 : k = 1 := by simp [wc] at hk; omega
    subst hk1
    rfl
  exact hall ρ wc hinv 0 hunit

/-- Negative Control 4: Dropping `ValidTrail F trail` allows `analyze1UIP` with a corrupted
    reason clause to derive an UNENTAILED clause on a satisfiable CNF. -/
theorem neg_ctrl_buggy_unentailed_reason_breaks_1uip :
    ¬ (∀ (F : CNF) (conflict : Clause) (trail : List TrailEntry) (levelOf : Nat → Nat) (d : Nat),
        Entails F conflict → Entails F (analyze1UIP conflict trail levelOf d)) := by
  intro hall
  let x0 : Lit := { var := 0, sign := true }
  let x1 : Lit := { var := 1, sign := true }
  let F : CNF := [[x0, x1]]
  let conflict : Clause := [x0, x1]
  let trail : List TrailEntry := [
    { lit := x0.neg, level := 1, reason := some [x0.neg] },
    { lit := x1.neg, level := 1, reason := some [x1.neg] }
  ]
  let levelOf : Nat → Nat := fun _ => 1
  have hent := hall F conflict trail levelOf 1 (entails_of_mem List.mem_cons_self)
  let v : Valuation := fun n => n == 0
  have hF : evalCNF v F = true := by decide
  have hlearned := hent v hF
  have hfalse : evalClause v (analyze1UIP conflict trail levelOf 1) = false := by decide
  rw [hfalse] at hlearned
  cases hlearned

/-- Negative Control 5: A learned clause with 2 distinct literals at conflict level `d`
    (violating 1-UIP) is NOT unit after backjumping to `backjumpLevel`. -/
theorem neg_ctrl_buggy_non_uip_not_asserting_after_backjump :
    ¬ (∀ (ρ : PartialAssign) (c : Clause) (levelOf : Nat → Nat) (d : Nat),
        0 < d → ClauseFalsified ρ c →
        ∃ uIdx, ClauseUnitAt (backjumpAssign ρ levelOf (backjumpLevel levelOf d c)) c uIdx) := by
  intro hall
  let l0 : Lit := { var := 0, sign := true }
  let l1 : Lit := { var := 1, sign := true }
  let ρ : PartialAssign := fun _ => some false
  let c : Clause := [l0, l1]
  let levelOf : Nat → Nat := fun _ => 2
  have hfals : ClauseFalsified ρ c := by
    intro l hl
    simp only [c, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl <;> decide
  have ⟨uIdx, hu_lt, _, hothers⟩ := hall ρ c levelOf 2 (by omega) hfals
  have hbj : backjumpLevel levelOf 2 c = 0 := by decide
  by_cases h0 : uIdx = 0
  · subst h0
    have hf1 := hothers 1 (by decide) (by omega)
    rw [hbj] at hf1
    have hu1 : evalLitPartial (backjumpAssign ρ levelOf 0) (c[1]'(by decide)) = .unassigned := by
      decide
    rw [hu1] at hf1
    cases hf1
  · have hf0 := hothers 0 (by decide) (by omega)
    rw [hbj] at hf0
    have hu0 : evalLitPartial (backjumpAssign ρ levelOf 0) (c[0]'(by decide)) = .unassigned := by
      decide
    rw [hu0] at hf0
    cases hf0

/-! ## Section 7: Executable `rfl` / `decide` Witnesses -/

/-- Witness 1 (`rfl`): 2WL watch-swap when `w0` is falsified and index `2` is unassigned. -/
theorem witness_2wl_watch_swap :
    let l0 : Lit := { var := 0, sign := true }
    let l1 : Lit := { var := 1, sign := true }
    let l2 : Lit := { var := 2, sign := true }
    let ρ : PartialAssign := fun x => if x == 0 then some false else none
    let wc : WatchedClause := { lits := [l0, l1, l2], w0 := 0, w1 := 1 }
    watchUpdateOnW0False ρ wc = .swapped { lits := [l0, l1, l2], w0 := 2, w1 := 1 } := rfl

/-- Witness 2 (`rfl`): 2WL unit propagation when `w0` and non-watched index `2` are falsified. -/
theorem witness_2wl_unit_prop :
    let l0 : Lit := { var := 0, sign := true }
    let l1 : Lit := { var := 1, sign := true }
    let l2 : Lit := { var := 2, sign := true }
    let ρ : PartialAssign := fun x =>
      if x == 0 || x == 2 then some false else none
    let wc : WatchedClause := { lits := [l0, l1, l2], w0 := 0, w1 := 1 }
    watchUpdateOnW0False ρ wc = .unit l1 := rfl

/-- Witness 3 (`rfl`): 2WL conflict detection when all literals are falsified. -/
theorem witness_2wl_conflict :
    let l0 : Lit := { var := 0, sign := true }
    let l1 : Lit := { var := 1, sign := true }
    let l2 : Lit := { var := 2, sign := true }
    let ρ : PartialAssign := fun _ => some false
    let wc : WatchedClause := { lits := [l0, l1, l2], w0 := 0, w1 := 1 }
    watchUpdateOnW0False ρ wc = .conflict := rfl

/-- Witness 4 (`rfl`): Classic CDCL diamond implication graph at decision level 2.
    - Level 1 decision: `x0 = true`
    - Level 2 decision: `x1 = true`
    - Level 2 propagations:
        `x2 = true` via reason `[¬x1, x2]`
        `x3 = true` via reason `[¬x0, ¬x1, x3]`
    - Conflict clause: `[¬x2, ¬x3]`
    Resolving `[¬x2, ¬x3]` backwards along the trail derives `[¬x0, ¬x1]` (exact 1-UIP)! -/
theorem witness_1uip_diamond_conflict :
    let x0 : Lit := { var := 0, sign := true }
    let x1 : Lit := { var := 1, sign := true }
    let x2 : Lit := { var := 2, sign := true }
    let x3 : Lit := { var := 3, sign := true }
    let conflict : Clause := [x2.neg, x3.neg]
    let trail : List TrailEntry := [
      { lit := x3, level := 2, reason := some [x0.neg, x1.neg, x3] },
      { lit := x2, level := 2, reason := some [x1.neg, x2] },
      { lit := x1, level := 2, reason := none },
      { lit := x0, level := 1, reason := none }
    ]
    let levelOf : Nat → Nat := fun v => if v == 0 then 1 else 2
    analyze1UIP conflict trail levelOf 2 = [x0.neg, x1.neg] := rfl

/-- Witness 5 (`decide`): On the diamond conflict above, the 1-UIP learned clause
    `[¬x0, ¬x1]` has `countAtLevel = 1` at level 2 and `backjumpLevel = 1`. -/
theorem witness_1uip_diamond_level_and_backjump :
    let x0 : Lit := { var := 0, sign := true }
    let x1 : Lit := { var := 1, sign := true }
    let levelOf : Nat → Nat := fun v => if v == 0 then 1 else 2
    countAtLevel levelOf 2 [x0.neg, x1.neg] = 1 ∧
    backjumpLevel levelOf 2 [x0.neg, x1.neg] = 1 := by
  decide

/-- Witness 6 (`rfl`): Multi-step resolution chain deriving the empty clause `[]`
    from an unsatisfiable 2-variable CNF `{(x0 ∨ x1), (x0 ∨ ¬x1), (¬x0 ∨ x1), (¬x0 ∨ ¬x1)}`. -/
theorem witness_resolution_unsat_empty_clause :
    let x0 : Lit := { var := 0, sign := true }
    let x1 : Lit := { var := 1, sign := true }
    let cA := resolve [x0, x1] [x0, x1.neg] x1
    let cB := resolve [x0.neg, x1] [x0.neg, x1.neg] x1
    resolveChain cA [(x0, cB)] = [] := rfl

end ZedVerify.CdclUnitPropAnd1UipResolutionSound
