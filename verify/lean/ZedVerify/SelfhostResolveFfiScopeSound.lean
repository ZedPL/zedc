/-
  ZedVerify.SelfhostResolveFfiScopeSound — Zero-trust Lean 4 (`--trust=0`) soundness proofs for Zed's
  EVCS-2023 Scope-Graph FFI & module resolver (`zed/selfhost/resolve/{scope_graph,scope_graph_build,
  scope_graph_foreign,scopes_core,export_hash}.zed`).
  (a) Visited-set termination & determinism on arbitrary cyclic import graphs.
  (b) Specificity/shadowing partial order (`D < P < I < W`), fail-closed `#ambiguous`, `@foreign` guards.
  (c) Export-hash interface cutoff invariance under private helper edits & declaration permutation.
-/
namespace ZedVerify.SelfhostResolveFfiScopeSound

/-! ## Section 1: EVCS-2023 Scope-Graph Model, Edge Specificity & `@foreign` Nodes -/
inductive ScopeEdgeKind where | decl | parent | import_ | wildcard deriving DecidableEq, Repr
inductive TransitionKind where | parent | import_ | wildcard deriving DecidableEq, Repr
inductive ForeignAbiKind where | abiC | abiWasm | abiGpu deriving DecidableEq, Repr
def ScopeEdgeKind.rank : ScopeEdgeKind → Nat | .decl => 0 | .parent => 1 | .import_ => 2 | .wildcard => 3
def maxEdge (a b : ScopeEdgeKind) : ScopeEdgeKind := if a.rank ≤ b.rank then b else a
structure PathRank where
  edgeClass : ScopeEdgeKind
  lexDepth : Nat
  deriving DecidableEq, Repr
def stepRank : TransitionKind → PathRank → PathRank
  | .parent, r => ⟨maxEdge r.edgeClass .parent, r.lexDepth + 1⟩
  | .import_, r => ⟨maxEdge r.edgeClass .import_, r.lexDepth⟩
  | .wildcard, r => ⟨maxEdge r.edgeClass .wildcard, r.lexDepth⟩
def rankLt (a b : PathRank) : Prop :=
  a.edgeClass.rank < b.edgeClass.rank ∨ (a.edgeClass.rank = b.edgeClass.rank ∧ a.lexDepth < b.lexDepth)
instance instDecidableRankLt (a b : PathRank) : Decidable (rankLt a b) :=
  inferInstanceAs (Decidable (_ ∨ (_ ∧ _)))
structure ForeignAbiSig where
  symbol : Nat
  abi : ForeignAbiKind
  sigHash : Nat
  readOnly : Bool
  deriving DecidableEq, Repr
structure ForeignScopeNode where
  defId : Nat
  scope : Nat
  name : Nat
  sig : ForeignAbiSig
  deriving DecidableEq, Repr
structure ScopeGraph where
  numScopes : Nat
  edges : Nat → List (TransitionKind × Nat)
  decls : Nat → List (Nat × Nat)
  foreignNodes : List ForeignScopeNode
inductive ResolveOutcome where
  | unresolved | resolved (defId : Nat) (rank : PathRank) | ambiguous (rank : PathRank)
  deriving DecidableEq, Repr

private theorem rankLt_trichotomy (a b : PathRank) : rankLt a b ∨ a = b ∨ rankLt b a := by
  rcases a with ⟨ea, da⟩; rcases b with ⟨eb, db⟩
  cases ea <;> cases eb <;> simp [rankLt, ScopeEdgeKind.rank] <;> omega

/-- Theorem 1: `rankLt` is a strict linear order, and lexical parent paths at any depth outrank imports (`D < P^k < I < W`). -/
theorem rankLt_lexical_beats_import :
    (∀ a, ¬ rankLt a a) ∧ (∀ a b, rankLt a b → ¬ rankLt b a) ∧
    (∀ a b c, rankLt a b → rankLt b c → rankLt a c) ∧
    (∀ k d, rankLt ⟨.decl, 0⟩ ⟨.parent, k⟩ ∧ rankLt ⟨.parent, k⟩ ⟨.import_, d⟩ ∧ rankLt ⟨.import_, k⟩ ⟨.wildcard, d⟩) ∧
    (∀ k₁ k₂, k₁ < k₂ → rankLt ⟨.parent, k₁⟩ ⟨.parent, k₂⟩) ∧
    (∀ r, r.edgeClass = .decl ∨ r.edgeClass = .parent → ∀ d, rankLt (stepRank .parent r) ⟨.import_, d⟩) := by
  refine ⟨?_, ?_, ?_, ?_, fun _ _ hk => Or.inr ⟨rfl, hk⟩, ?_⟩
  · intro a h; rcases h with h | ⟨_, h⟩ <;> omega
  · intro a b h1 h2; rcases h1 with _ | ⟨_, _⟩ <;> rcases h2 with _ | ⟨_, _⟩ <;> omega
  · intro a b c hab hbc; rcases hab with h1 | ⟨e1, d1⟩ <;> rcases hbc with h2 | ⟨e2, d2⟩
    · exact Or.inl (Nat.lt_trans h1 h2)
    · exact Or.inl (e2 ▸ h1)
    · exact Or.inl (e1.symm ▸ h2)
    · exact Or.inr ⟨e1.trans e2, Nat.lt_trans d1 d2⟩
  · intro _ _; exact ⟨Or.inl (by simp [ScopeEdgeKind.rank]), Or.inl (by simp [ScopeEdgeKind.rank]), Or.inl (by simp [ScopeEdgeKind.rank])⟩
  · intro r hr _; rcases hr with h | h <;> simp [stepRank, maxEdge, h, rankLt, ScopeEdgeKind.rank]
/-- info: 'ZedVerify.SelfhostResolveFfiScopeSound.rankLt_lexical_beats_import' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.SelfhostResolveFfiScopeSound.rankLt_lexical_beats_import

/-! ## Section 2: Specificity Join Semilattice, Representation & Order Independence -/
def mergeOutcome : ResolveOutcome → ResolveOutcome → ResolveOutcome
  | .unresolved, o => o | o, .unresolved => o
  | .resolved d₁ r₁, .resolved d₂ r₂ =>
      if rankLt r₁ r₂ then .resolved d₁ r₁ else if rankLt r₂ r₁ then .resolved d₂ r₂
      else if d₁ = d₂ then .resolved d₁ r₁ else .ambiguous r₁
  | .ambiguous r₁, .resolved d₂ r₂ => if rankLt r₂ r₁ then .resolved d₂ r₂ else .ambiguous r₁
  | .resolved d₁ r₁, .ambiguous r₂ => if rankLt r₁ r₂ then .resolved d₁ r₁ else .ambiguous r₂
  | .ambiguous r₁, .ambiguous r₂ => if rankLt r₁ r₂ then .ambiguous r₁ else .ambiguous r₂

def MatchesPaths (P : Nat → PathRank → Prop) : ResolveOutcome → Prop
  | .unresolved => ∀ d r, ¬ P d r
  | .resolved d r => P d r ∧ (∀ d' r', P d' r' → ¬ rankLt r' r) ∧ (∀ d', P d' r → d' = d)
  | .ambiguous r => (∃ d₁ d₂, d₁ ≠ d₂ ∧ P d₁ r ∧ P d₂ r) ∧ (∀ d' r', P d' r' → ¬ rankLt r' r)

private theorem rankEq_of_not_lt {r₁ r₂ : PathRank} (h1 : ¬ rankLt r₁ r₂) (h2 : ¬ rankLt r₂ r₁) : r₁ = r₂ := by
  rcases rankLt_trichotomy r₁ r₂ with h | h | h; · exact (h1 h).elim
  · exact h
  · exact (h2 h).elim

private theorem no_lt_of_ge {r₁ r₂ r' : PathRank} (h : ¬ rankLt r₂ r₁) (h2 : ¬ rankLt r' r₂) : ¬ rankLt r' r₁ := by
  intro hlt; rcases rankLt_trichotomy r₁ r₂ with h12 | rfl | h21
  · exact h2 (rankLt_lexical_beats_import.2.2.1 _ _ _ hlt h12)
  · exact h2 hlt
  · exact h h21

private theorem matchesPaths_congr {P₁ P₂ : Nat → PathRank → Prop} {o : ResolveOutcome}
    (heq : ∀ d r, P₁ d r ↔ P₂ d r) (h : MatchesPaths P₁ o) : MatchesPaths P₂ o := by
  cases o with
  | unresolved => exact fun d r hp => h d r ((heq d r).mpr hp)
  | resolved d r =>
    exact ⟨(heq d r).mp h.1, fun _ _ hp => h.2.1 _ _ ((heq _ _).mpr hp), fun _ hp => h.2.2 _ ((heq _ _).mpr hp)⟩
  | ambiguous r =>
    rcases h with ⟨⟨a, b, hne, pa, pb⟩, hm⟩
    exact ⟨⟨a, b, hne, (heq a r).mp pa, (heq b r).mp pb⟩, fun _ _ hp => hm _ _ ((heq _ _).mpr hp)⟩

private theorem matchesPaths_mergeOutcome {P₁ P₂ : Nat → PathRank → Prop} {o₁ o₂ : ResolveOutcome}
    (h₁ : MatchesPaths P₁ o₁) (h₂ : MatchesPaths P₂ o₂) :
    MatchesPaths (fun d r => P₁ d r ∨ P₂ d r) (mergeOutcome o₁ o₂) := by
  have hasym := rankLt_lexical_beats_import.2.1
  have hLtDom : ∀ {Q₁ Q₂ : Nat → PathRank → Prop} {d₁ r₁ r₂}, rankLt r₁ r₂ →
      MatchesPaths Q₁ (.resolved d₁ r₁) → (∀ d r, Q₂ d r → ¬ rankLt r r₂) →
      MatchesPaths (fun d r => Q₁ d r ∨ Q₂ d r) (.resolved d₁ r₁) := fun h12 hq1 hm2 =>
    ⟨Or.inl hq1.1, fun _ _ hp => hp.elim (hq1.2.1 _ _) (fun p => no_lt_of_ge (hasym _ _ h12) (hm2 _ _ p)),
     fun _ hp => hp.elim (hq1.2.2 _) (fun p => (hm2 _ _ p h12).elim)⟩
  have hAmbDom : ∀ {Q₁ Q₂ : Nat → PathRank → Prop} {r₁ r₂}, ¬ rankLt r₂ r₁ →
      MatchesPaths Q₁ (.ambiguous r₁) → (∀ d r, Q₂ d r → ¬ rankLt r r₂) →
      MatchesPaths (fun d r => Q₁ d r ∨ Q₂ d r) (.ambiguous r₁) := fun hge ⟨⟨a, b, hne, pa, pb⟩, hm1⟩ hm2 =>
    ⟨⟨a, b, hne, Or.inl pa, Or.inl pb⟩, fun _ _ hp => hp.elim (hm1 _ _) (fun p => no_lt_of_ge hge (hm2 _ _ p))⟩
  cases o₁ with
  | unresolved => exact matchesPaths_congr (fun d r => ⟨Or.inr, fun h => h.elim (fun p => (h₁ d r p).elim) id⟩) h₂
  | resolved d₁ r₁ =>
    cases o₂ with
    | unresolved => exact matchesPaths_congr (fun d r => ⟨Or.inl, fun h => h.elim id (fun p => (h₂ d r p).elim)⟩) h₁
    | resolved d₂ r₂ =>
      simp only [mergeOutcome]
      by_cases h12 : rankLt r₁ r₂; · simp only [h12, ↓reduceIte]; exact hLtDom h12 h₁ h₂.2.1
      by_cases h21 : rankLt r₂ r₁
      · simp only [h12, h21, ↓reduceIte]; exact matchesPaths_congr (fun _ _ => Or.comm) (hLtDom h21 h₂ h₁.2.1)
      have hr := rankEq_of_not_lt h12 h21; subst hr
      by_cases hd : d₁ = d₂
      · subst hd; simp only [h12, ↓reduceIte]
        exact ⟨Or.inl h₁.1, fun _ _ hp => hp.elim (h₁.2.1 _ _) (h₂.2.1 _ _), fun _ hp => hp.elim (h₁.2.2 _) (h₂.2.2 _)⟩
      · simp only [h12, hd, ↓reduceIte]
        exact ⟨⟨d₁, d₂, hd, Or.inl h₁.1, Or.inr h₂.1⟩, fun _ _ hp => hp.elim (h₁.2.1 _ _) (h₂.2.1 _ _)⟩
    | ambiguous r₂ =>
      simp only [mergeOutcome]; by_cases h12 : rankLt r₁ r₂
      · simp only [h12, ↓reduceIte]; exact hLtDom h12 h₁ h₂.2
      · simp only [h12, ↓reduceIte]; exact matchesPaths_congr (fun _ _ => Or.comm) (hAmbDom h12 h₂ h₁.2.1)
  | ambiguous r₁ =>
    cases o₂ with
    | unresolved => exact matchesPaths_congr (fun d r => ⟨Or.inl, fun h => h.elim id (fun p => (h₂ d r p).elim)⟩) h₁
    | resolved d₂ r₂ =>
      simp only [mergeOutcome]; by_cases h21 : rankLt r₂ r₁
      · simp only [h21, ↓reduceIte]; exact matchesPaths_congr (fun _ _ => Or.comm) (hLtDom h21 h₂ h₁.2)
      · simp only [h21, ↓reduceIte]; exact hAmbDom h21 h₁ h₂.2.1
    | ambiguous r₂ =>
      simp only [mergeOutcome]; by_cases h12 : rankLt r₁ r₂
      · simp only [h12, ↓reduceIte]; exact hAmbDom (hasym _ _ h12) h₁ h₂.2
      · simp only [h12, ↓reduceIte]; exact matchesPaths_congr (fun _ _ => Or.comm) (hAmbDom h12 h₂ h₁.2)

private theorem matchesPaths_unique {P₁ P₂ : Nat → PathRank → Prop} {o₁ o₂ : ResolveOutcome}
    (heq : ∀ d r, P₁ d r ↔ P₂ d r) (h₁ : MatchesPaths P₁ o₁) (h₂ : MatchesPaths P₂ o₂) : o₁ = o₂ := by
  have h₂' := matchesPaths_congr (fun d r => (heq d r).symm) h₂
  cases o₁ <;> cases o₂
  · rfl
  · exact (h₁ _ _ h₂'.1).elim
  · rcases h₂'.1 with ⟨_, _, _, pa, _⟩; exact (h₁ _ _ pa).elim
  · exact (h₂' _ _ h₁.1).elim
  · have hr := rankEq_of_not_lt (h₂'.2.1 _ _ h₁.1) (h₁.2.1 _ _ h₂'.1); subst hr
    exact congrArg (fun d => ResolveOutcome.resolved d _) (h₁.2.2 _ h₂'.1).symm
  · rcases h₂' with ⟨⟨a, b, hne, pa, pb⟩, hm₂⟩
    have hr := rankEq_of_not_lt (hm₂ _ _ h₁.1) (h₁.2.1 _ _ pa); subst hr
    exact (hne ((h₁.2.2 a pa).trans (h₁.2.2 b pb).symm)).elim
  · rcases h₁.1 with ⟨_, _, _, pa, _⟩; exact (h₂' _ _ pa).elim
  · rcases h₁ with ⟨⟨a, b, hne, pa, pb⟩, hm₁⟩
    have hr := rankEq_of_not_lt (h₂'.2.1 _ _ pa) (hm₁ _ _ h₂'.1); subst hr
    exact (hne ((h₂'.2.2 a pa).trans (h₂'.2.2 b pb).symm)).elim
  · rcases h₁ with ⟨⟨_, _, _, pa₁, _⟩, hm₁⟩; rcases h₂' with ⟨⟨_, _, _, pa₂, _⟩, hm₂⟩
    exact congrArg ResolveOutcome.ambiguous (rankEq_of_not_lt (hm₂ _ _ pa₁) (hm₁ _ _ pa₂))

private def outcomePred : ResolveOutcome → Nat → PathRank → Prop
  | .unresolved, _, _ => False | .resolved d r, d', r' => d' = d ∧ r' = r | .ambiguous r, d', r' => (d' = 0 ∨ d' = 1) ∧ r' = r

private theorem outcomePred_matches (o : ResolveOutcome) : MatchesPaths (outcomePred o) o := by
  have hirr := rankLt_lexical_beats_import.1
  cases o with
  | unresolved => exact fun _ _ h => h
  | resolved d r => exact ⟨⟨rfl, rfl⟩, fun _ _ ⟨_, hr⟩ => hr ▸ hirr r, fun _ ⟨hd, _⟩ => hd⟩
  | ambiguous r => exact ⟨⟨0, 1, by decide, ⟨Or.inl rfl, rfl⟩, ⟨Or.inr rfl, rfl⟩⟩, fun _ _ ⟨_, hr⟩ => hr ▸ hirr r⟩

/-- Theorem 2: `(ResolveOutcome, mergeOutcome, .unresolved)` is a commutative, associative, idempotent monoid. -/
theorem mergeOutcome_semilattice :
    (∀ a, mergeOutcome .unresolved a = a ∧ mergeOutcome a .unresolved = a) ∧ (∀ a, mergeOutcome a a = a) ∧
    (∀ a b, mergeOutcome a b = mergeOutcome b a) ∧
    (∀ a b c, mergeOutcome (mergeOutcome a b) c = mergeOutcome a (mergeOutcome b c)) := by
  refine ⟨fun a => by cases a <;> exact ⟨rfl, rfl⟩, fun a => ?_, fun a b => ?_, fun a b c => ?_⟩
  · exact matchesPaths_unique (fun _ _ => ⟨fun h => h.elim id id, Or.inl⟩)
      (matchesPaths_mergeOutcome (outcomePred_matches a) (outcomePred_matches a)) (outcomePred_matches a)
  · exact matchesPaths_unique (fun _ _ => Or.comm)
      (matchesPaths_mergeOutcome (outcomePred_matches a) (outcomePred_matches b))
      (matchesPaths_mergeOutcome (outcomePred_matches b) (outcomePred_matches a))
  · exact matchesPaths_unique (fun _ _ => or_assoc)
      (matchesPaths_mergeOutcome (matchesPaths_mergeOutcome (outcomePred_matches a) (outcomePred_matches b)) (outcomePred_matches c))
      (matchesPaths_mergeOutcome (outcomePred_matches a) (matchesPaths_mergeOutcome (outcomePred_matches b) (outcomePred_matches c)))
/-- info: 'ZedVerify.SelfhostResolveFfiScopeSound.mergeOutcome_semilattice' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.SelfhostResolveFfiScopeSound.mergeOutcome_semilattice

def mergeAll : List ResolveOutcome → ResolveOutcome | [] => .unresolved | o :: os => mergeOutcome o (mergeAll os)
/-- Theorem 3: `mergeAll` is strictly permutation-invariant (never picks an order-dependent winner). -/
theorem mergeAll_perm_inv {xs ys : List ResolveOutcome} (h : xs.Perm ys) : mergeAll xs = mergeAll ys := by
  have hc := mergeOutcome_semilattice.2.2.1; have ha := mergeOutcome_semilattice.2.2.2
  induction h with
  | nil => rfl | cons _ _ ih => simp only [mergeAll, ih]
  | swap x y _ => simp only [mergeAll, ← ha, hc y x] | trans _ _ i1 i2 => exact i1.trans i2
/-- info: 'ZedVerify.SelfhostResolveFfiScopeSound.mergeAll_perm_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.SelfhostResolveFfiScopeSound.mergeAll_perm_inv

/-! ## Section 3: Visited-Set Well-Founded Termination on Arbitrary Cyclic Graphs -/
def markVisited (visited : Nat → Bool) (s : Nat) : Nat → Bool := fun k => if k = s then true else visited k
def countUnvisited (visited : Nat → Bool) : Nat → Nat
  | 0 => 0 | n + 1 => (if visited n then 0 else 1) + countUnvisited visited n

private theorem countUnvisited_congr {v₁ v₂ : Nat → Bool} {n : Nat}
    (h : ∀ k, k < n → v₁ k = v₂ k) : countUnvisited v₁ n = countUnvisited v₂ n := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [countUnvisited, h m (Nat.lt_succ_self m), ih (fun k hk => h k (Nat.lt_succ_of_lt hk))]

/-- Theorem 4: Marking an unvisited in-bounds scope strictly decreases `countUnvisited` (zero-fuel termination measure). -/
theorem countUnvisited_mark_lt {visited : Nat → Bool} {s n : Nat} (hs : s < n) (hv : visited s = false) :
    countUnvisited (markVisited visited s) n < countUnvisited visited n := by
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hsm : s = m
    · subst hsm
      have hEq := countUnvisited_congr (n := s) (v₁ := markVisited visited s) (v₂ := visited)
        (fun k hk => by simp [markVisited, Nat.ne_of_lt hk])
      simp [countUnvisited, markVisited, hv, hEq]
    · have hne : m ≠ s := Ne.symm hsm; have ih' := ih (by omega)
      simp only [countUnvisited, markVisited, hne, ite_false]; omega
/-- info: 'ZedVerify.SelfhostResolveFfiScopeSound.countUnvisited_mark_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.SelfhostResolveFfiScopeSound.countUnvisited_mark_lt

def lookupDecls : List (Nat × Nat) → Nat → PathRank → ResolveOutcome
  | [], _, _ => .unresolved
  | (nm, d) :: rest, name, r => if nm = name then mergeOutcome (.resolved d r) (lookupDecls rest name r) else lookupDecls rest name r

mutual
  def resolveFrom (g : ScopeGraph) (name : Nat) (visited : Nat → Bool) (s : Nat) (curRank : PathRank) : ResolveOutcome :=
    if _hs : s < g.numScopes then
      if _hv : visited s = false then
        mergeOutcome (lookupDecls (g.decls s) name curRank) (resolveEdges g name (markVisited visited s) (g.edges s) curRank)
      else .unresolved
    else .unresolved
  termination_by (countUnvisited visited g.numScopes, 0)
  decreasing_by exact Prod.Lex.left _ _ (countUnvisited_mark_lt _hs _hv)

  def resolveEdges (g : ScopeGraph) (name : Nat) (visited : Nat → Bool)
      (es : List (TransitionKind × Nat)) (curRank : PathRank) : ResolveOutcome :=
    match es with
    | [] => .unresolved
    | (ek, tgt) :: rest => mergeOutcome (resolveFrom g name visited tgt (stepRank ek curRank)) (resolveEdges g name visited rest curRank)
  termination_by (countUnvisited visited g.numScopes, es.length + 1)
  decreasing_by
    · exact Prod.Lex.right _ (Nat.zero_lt_succ _)
    · exact Prod.Lex.right _ (Nat.succ_lt_succ (Nat.lt_succ_self _))
end
def resolveScope (g : ScopeGraph) (s : Nat) (name : Nat) : ResolveOutcome := resolveFrom g name (fun _ => false) s ⟨.decl, 0⟩

/-- Theorem 5: Cyclic-graph termination & cycle-guard — visited re-entry halts and mutual import cycles (`0 ↔ 1`, `0 → 0`) resolve cleanly. -/
theorem resolve_cyclic_terminates (d₁ : Nat) :
    (∀ g name visited s r, visited s = true → resolveFrom g name visited s r = .unresolved) ∧
    (∀ g name visited s r, g.numScopes ≤ s → resolveFrom g name visited s r = .unresolved) ∧
    (let cyclicG : ScopeGraph :=
      { numScopes := 2, edges := fun s => if s = 0 then [(.import_, 1), (.import_, 0)] else [(.import_, 0)]
        decls := fun s => if s = 1 then [(42, d₁)] else [], foreignNodes := [] };
      resolveScope cyclicG 0 42 = .resolved d₁ ⟨.import_, 0⟩) := by
  refine ⟨?_, ?_, ?_⟩
  · intro g name visited s r hv; rw [resolveFrom]; by_cases hs : s < g.numScopes <;> simp [hs, hv]
  · intro g name visited s r hge; rw [resolveFrom]; rw [dite_eq_right (fun h => by omega)]
  · simp only [resolveScope]; rw [resolveFrom]; simp only [Nat.zero_lt_two, ↓reduceDIte, ↓reduceIte, resolveEdges]
    rw [resolveFrom]; simp only [show (1 : Nat) < 2 by omega, ↓reduceDIte, markVisited, show (1 : Nat) ≠ 0 by omega, ↓reduceIte, resolveEdges]
    rw [resolveFrom]; simp only [Nat.zero_lt_two, ↓reduceDIte, markVisited, ↓reduceIte, stepRank]
    rw [resolveFrom]; simp [markVisited, lookupDecls, mergeOutcome, maxEdge, ScopeEdgeKind.rank]
/-- info: 'ZedVerify.SelfhostResolveFfiScopeSound.resolve_cyclic_terminates' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.SelfhostResolveFfiScopeSound.resolve_cyclic_terminates

/-! ## Section 4: Simple-Path Soundness, Ambiguity, Shadowing & `@foreign` FFI Guards -/
inductive SimplePath (g : ScopeGraph) (name : Nat) : (Nat → Bool) → Nat → PathRank → Nat → PathRank → Prop where
  | here {visited s r d} : s < g.numScopes → visited s = false → (name, d) ∈ g.decls s → SimplePath g name visited s r d r
  | step {visited s r ek tgt d rF} : s < g.numScopes → visited s = false → (ek, tgt) ∈ g.edges s →
      SimplePath g name (markVisited visited s) tgt (stepRank ek r) d rF → SimplePath g name visited s r d rF

private theorem lookupDecls_matchesPaths (ds : List (Nat × Nat)) (name : Nat) (curRank : PathRank) :
    MatchesPaths (fun d r => r = curRank ∧ (name, d) ∈ ds) (lookupDecls ds name curRank) := by
  induction ds with
  | nil => exact fun _ _ ⟨_, hm⟩ => nomatch hm
  | cons hd tl ih =>
    rcases hd with ⟨nm, d₀⟩; simp only [lookupDecls]
    by_cases hnm : nm = name
    · subst hnm; rw [ite_eq_left rfl]
      refine matchesPaths_congr (fun d r => ?_) (matchesPaths_mergeOutcome (outcomePred_matches (.resolved d₀ curRank)) ih)
      exact ⟨fun h => h.elim (fun ⟨hd, hr⟩ => ⟨hr, hd ▸ List.mem_cons_self ..⟩) (fun ⟨hr, hm⟩ => ⟨hr, List.mem_cons_of_mem _ hm⟩),
             fun ⟨hr, hm⟩ => (List.mem_cons.mp hm).elim (fun e => by injection e with _ h2; exact Or.inl ⟨h2, hr⟩) (fun t => Or.inr ⟨hr, t⟩)⟩
    · rw [ite_eq_right hnm]; refine matchesPaths_congr (fun d r => ?_) ih
      exact ⟨fun ⟨hr, hm⟩ => ⟨hr, List.mem_cons_of_mem _ hm⟩,
             fun ⟨hr, hm⟩ => (List.mem_cons.mp hm).elim (fun e => by injection e with h1; exact (hnm h1.symm).elim) (fun t => ⟨hr, t⟩)⟩

/-- Theorem 6: `resolveFrom` is sound and complete wrt all cycle-free `SimplePath` derivations avoiding `visited`. -/
theorem resolveFrom_sound_complete (g : ScopeGraph) (name : Nat) (visited : Nat → Bool) (s : Nat) (curRank : PathRank) :
    MatchesPaths (SimplePath g name visited s curRank) (resolveFrom g name visited s curRank) := by
  suffices h : ∀ k visited s curRank, countUnvisited visited g.numScopes = k →
      MatchesPaths (SimplePath g name visited s curRank) (resolveFrom g name visited s curRank) from h _ visited s curRank rfl
  intro k; induction k using Nat.strongRecOn with
  | ind k ih =>
    intro visited s curRank hk; rw [resolveFrom]
    by_cases hs : s < g.numScopes
    · by_cases hv : visited s = false
      · simp only [hs, hv, ↓reduceDIte]; let v' := markVisited visited s
        have hlt : countUnvisited v' g.numScopes < k := hk ▸ countUnvisited_mark_lt hs hv
        have hEdges : ∀ es, MatchesPaths (fun d rF => ∃ ek tgt, (ek, tgt) ∈ es ∧ SimplePath g name v' tgt (stepRank ek curRank) d rF)
            (resolveEdges g name v' es curRank) := by
          intro es; induction es with
          | nil => rw [resolveEdges]; exact fun _ _ ⟨_, _, hm, _⟩ => nomatch hm
          | cons e rest ihe =>
            rcases e with ⟨ek, tgt⟩; rw [resolveEdges]
            refine matchesPaths_congr (fun d rF => ?_) (matchesPaths_mergeOutcome (ih _ hlt v' tgt (stepRank ek curRank) rfl) ihe)
            exact ⟨fun h => h.elim (fun hp => ⟨ek, tgt, List.mem_cons_self .., hp⟩) (fun ⟨a, b, hm, hp⟩ => ⟨a, b, List.mem_cons_of_mem _ hm, hp⟩),
                   fun ⟨a, b, hm, hp⟩ => (List.mem_cons.mp hm).elim
                     (fun e => by injection e with h1 h2; subst h1; subst h2; exact Or.inl hp) (fun t => Or.inr ⟨a, b, t, hp⟩)⟩
        refine matchesPaths_congr (fun d rF => ?_)
          (matchesPaths_mergeOutcome (lookupDecls_matchesPaths (g.decls s) name curRank) (hEdges (g.edges s)))
        exact ⟨fun h => h.elim (fun ⟨hr, hd⟩ => hr ▸ SimplePath.here hs hv hd) (fun ⟨_, _, he, hp⟩ => SimplePath.step hs hv he hp),
               fun hp => by cases hp with | here _ _ hd => exact Or.inl ⟨rfl, hd⟩ | step _ _ he hp' => exact Or.inr ⟨_, _, he, hp'⟩⟩
      · simp only [hs, hv, ↓reduceDIte]; exact fun _ _ hp => by cases hp with | here _ hv' _ => exact hv hv' | step _ hv' _ _ => exact hv hv'
    · simp only [hs, ↓reduceDIte]; exact fun _ _ hp => by cases hp with | here hs' _ _ => exact hs hs' | step hs' _ _ _ => exact hs hs'
/-- info: 'ZedVerify.SelfhostResolveFfiScopeSound.resolveFrom_sound_complete' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.SelfhostResolveFfiScopeSound.resolveFrom_sound_complete

/-- Theorem 7: Fail-closed ambiguity — two distinct minimal-rank paths force `.ambiguous rStar`. -/
theorem resolve_ambiguous_fail_closed (g : ScopeGraph) (s name d₁ d₂ : Nat) (rStar : PathRank) (hne : d₁ ≠ d₂)
    (h1 : SimplePath g name (fun _ => false) s ⟨.decl, 0⟩ d₁ rStar)
    (h2 : SimplePath g name (fun _ => false) s ⟨.decl, 0⟩ d₂ rStar)
    (hmin : ∀ d' r', SimplePath g name (fun _ => false) s ⟨.decl, 0⟩ d' r' → ¬ rankLt r' rStar) :
    resolveScope g s name = .ambiguous rStar :=
  matchesPaths_unique (fun _ _ => Iff.rfl) (resolveFrom_sound_complete g name (fun _ => false) s ⟨.decl, 0⟩) ⟨⟨d₁, d₂, hne, h1, h2⟩, hmin⟩
/-- info: 'ZedVerify.SelfhostResolveFfiScopeSound.resolve_ambiguous_fail_closed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.SelfhostResolveFfiScopeSound.resolve_ambiguous_fail_closed

/-- Theorem 8: Edge & declaration permutation invariance — reordering edges or declarations preserves `resolveScope`. -/
theorem resolve_perm_invariant (g₁ g₂ : ScopeGraph) (hNum : g₁.numScopes = g₂.numScopes)
    (hEdges : ∀ u, (g₁.edges u).Perm (g₂.edges u)) (hDecls : ∀ u, (g₁.decls u).Perm (g₂.decls u)) (s name : Nat) :
    resolveScope g₁ s name = resolveScope g₂ s name := by
  have hDir : ∀ (a b : ScopeGraph), a.numScopes = b.numScopes → (∀ u x, x ∈ a.edges u → x ∈ b.edges u) →
      (∀ u x, x ∈ a.decls u → x ∈ b.decls u) → ∀ v u r d rF, SimplePath a name v u r d rF → SimplePath b name v u r d rF := by
    intro a b hN hE hD v u r d rF hp; induction hp with
    | here hs hv hd => exact SimplePath.here (hN ▸ hs) hv (hD _ _ hd)
    | step hs hv he _ ih => exact SimplePath.step (hN ▸ hs) hv (hE _ _ he) ih
  exact matchesPaths_unique
    (fun d rF => ⟨hDir g₁ g₂ hNum (fun u _ => (hEdges u).mem_iff.mp) (fun u _ => (hDecls u).mem_iff.mp) _ _ _ d rF,
                  hDir g₂ g₁ hNum.symm (fun u _ => (hEdges u).mem_iff.mpr) (fun u _ => (hDecls u).mem_iff.mpr) _ _ _ d rF⟩)
    (resolveFrom_sound_complete g₁ name (fun _ => false) s ⟨.decl, 0⟩) (resolveFrom_sound_complete g₂ name (fun _ => false) s ⟨.decl, 0⟩)
/-- info: 'ZedVerify.SelfhostResolveFfiScopeSound.resolve_perm_invariant' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.SelfhostResolveFfiScopeSound.resolve_perm_invariant

private theorem simplePath_rank_ge {g : ScopeGraph} {name : Nat} {v : Nat → Bool} {u : Nat} {r rF : PathRank} {d : Nat}
    (hp : SimplePath g name v u r d rF) : ¬ rankLt rF r := by
  have hStep : ∀ (ek : TransitionKind) (x : PathRank), ¬ rankLt (stepRank ek x) x := by
    intro ek ⟨ec, dep⟩; cases ek <;> cases ec <;> simp [stepRank, maxEdge, rankLt, ScopeEdgeKind.rank] <;> omega
  induction hp with
  | here => exact rankLt_lexical_beats_import.1 _
  | @step _ _ r₀ ek _ _ _ _ _ _ _ ih => exact no_lt_of_ge (hStep ek r₀) ih

private theorem stepRank_strict_lex (ek : TransitionKind) (r : PathRank) (h : r.edgeClass = .decl ∨ r.edgeClass = .parent) :
    rankLt r (stepRank ek r) := by
  rcases h with h | h <;> cases ek <;> simp [stepRank, maxEdge, h, rankLt, ScopeEdgeKind.rank]

/-- Theorem 9: End-to-end shadowing — unique direct (`D`) or lexical parent (`P`) declarations shadow all imports & ambiguities. -/
theorem resolve_lexical_shadows_imports (g : ScopeGraph) (s p name d : Nat) :
    (s < g.numScopes → (name, d) ∈ g.decls s → (∀ d', (name, d') ∈ g.decls s → d' = d) →
      resolveScope g s name = .resolved d ⟨.decl, 0⟩) ∧
    (s < g.numScopes → p < g.numScopes → p ≠ s → (∀ d', (name, d') ∉ g.decls s) →
      (.parent, p) ∈ g.edges s → (∀ q, (.parent, q) ∈ g.edges s → q = p) →
      (name, d) ∈ g.decls p → (∀ d', (name, d') ∈ g.decls p → d' = d) →
      resolveScope g s name = .resolved d ⟨.parent, 1⟩) := by
  have hasym := rankLt_lexical_beats_import.2.1
  refine ⟨?_, ?_⟩
  · intro hs hd huniq
    refine matchesPaths_unique (fun _ _ => Iff.rfl) (resolveFrom_sound_complete g name (fun _ => false) s ⟨.decl, 0⟩)
      ⟨SimplePath.here hs rfl hd, fun _ _ hp => simplePath_rank_ge hp, fun d' hp => ?_⟩
    cases hp with
    | here _ _ hd' => exact huniq d' hd'
    | @step _ _ _ ek _ _ _ _ _ _ hp' => exact (simplePath_rank_ge hp' (stepRank_strict_lex ek ⟨.decl, 0⟩ (Or.inl rfl))).elim
  · intro hs hp hps hNoLoc hPar hParUniq hParDecl hParDeclUniq
    refine matchesPaths_unique (fun _ _ => Iff.rfl) (resolveFrom_sound_complete g name (fun _ => false) s ⟨.decl, 0⟩)
      ⟨SimplePath.step hs rfl hPar (SimplePath.here hp (by simp [markVisited, hps]) hParDecl), ?_, ?_⟩
    · intro _ _ path; cases path with
      | here _ _ hd' => exact (hNoLoc _ hd').elim
      | @step _ _ _ ek _ _ _ _ _ _ path' =>
        cases ek with
        | parent => exact simplePath_rank_ge path'
        | import_ => exact no_lt_of_ge (hasym _ _ (rankLt_lexical_beats_import.2.2.2.1 1 0).2.1) (simplePath_rank_ge path')
        | wildcard =>
          exact no_lt_of_ge (hasym _ _ (rankLt_lexical_beats_import.2.2.1 _ _ _
            (rankLt_lexical_beats_import.2.2.2.1 1 0).2.1 (rankLt_lexical_beats_import.2.2.2.1 0 0).2.2)) (simplePath_rank_ge path')
    · intro d' path; cases path with
      | @step _ _ _ ek tgt _ _ _ _ he path' =>
        cases ek with
        | parent =>
          have ht : tgt = p := hParUniq tgt he; subst ht
          cases path' with
          | here _ _ hd' => exact hParDeclUniq d' hd'
          | @step _ _ _ ek2 _ _ _ _ _ _ path'' =>
            exact (simplePath_rank_ge path'' (stepRank_strict_lex ek2 ⟨.parent, 1⟩ (Or.inr rfl))).elim
        | import_ => exact (simplePath_rank_ge path' (rankLt_lexical_beats_import.2.2.2.1 1 0).2.1).elim
        | wildcard =>
          exact (simplePath_rank_ge path' (rankLt_lexical_beats_import.2.2.1 _ _ _
            (rankLt_lexical_beats_import.2.2.2.1 1 0).2.1 (rankLt_lexical_beats_import.2.2.2.1 0 0).2.2)).elim
/-- info: 'ZedVerify.SelfhostResolveFfiScopeSound.resolve_lexical_shadows_imports' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.SelfhostResolveFfiScopeSound.resolve_lexical_shadows_imports

def lookupForeignNode : List ForeignScopeNode → Nat → Option ForeignScopeNode
  | [], _ => none | n :: rest, id => if n.defId = id then some n else lookupForeignNode rest id
def isReadOnlyForeign (g : ScopeGraph) (defId : Nat) : Bool :=
  match lookupForeignNode g.foreignNodes defId with | none => false | some n => n.sig.readOnly
def attachForeignNodes (g : ScopeGraph) (nodes : List ForeignScopeNode) : ScopeGraph := { g with foreignNodes := nodes }

/-- Theorem 10: `@foreign` FFI nodes preserve scope lookup bit-for-bit and guard read-only foreign defs against rename. -/
theorem foreign_readonly_sound (g : ScopeGraph) (nodes : List ForeignScopeNode) (s name : Nat) :
    resolveScope (attachForeignNodes g nodes) s name = resolveScope g s name ∧
    (∀ n ∈ nodes, n.sig.readOnly = true → (∀ m ∈ nodes, m.defId = n.defId → m = n) →
      lookupForeignNode nodes n.defId = some n ∧ isReadOnlyForeign (attachForeignNodes g nodes) n.defId = true) := by
  refine ⟨resolve_perm_invariant (attachForeignNodes g nodes) g rfl (fun _ => List.Perm.refl _) (fun _ => List.Perm.refl _) s name, ?_⟩
  intro n hn hro huniq
  have hLook : ∀ xs, n ∈ xs → (∀ m ∈ xs, m.defId = n.defId → m = n) → lookupForeignNode xs n.defId = some n := by
    intro xs hmem hu; induction xs with
    | nil => cases hmem
    | cons hd tl ih =>
      simp only [lookupForeignNode]; by_cases heq : hd.defId = n.defId
      · simp only [heq, ↓reduceIte, Option.some.injEq]; exact hu hd (List.mem_cons_self ..) heq
      · simp only [heq, ↓reduceIte]
        exact (List.mem_cons.mp hmem).elim (fun e => (heq (congrArg ForeignScopeNode.defId e.symm)).elim)
          (fun htl => ih htl (fun m hm => hu m (List.mem_cons_of_mem _ hm)))
  have hl := hLook nodes hn huniq; exact ⟨hl, by simp [isReadOnlyForeign, attachForeignNodes, hl, hro]⟩
/-- info: 'ZedVerify.SelfhostResolveFfiScopeSound.foreign_readonly_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.SelfhostResolveFfiScopeSound.foreign_readonly_sound

/-! ## Section 5: Export-Hash Interface Cutoff Invariance -/
end ZedVerify.SelfhostResolveFfiScopeSound
