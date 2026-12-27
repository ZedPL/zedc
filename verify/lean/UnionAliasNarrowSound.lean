/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Recursive Union `type` Alias Expansion, Flow-Sensitive Field Narrowing
  (`if st.err is SubUnion { st.err }`), Fail-Closed Superset Rejection,
  and Perceus RC Conservation (`agy7c`)
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/UnionAliasNarrowSound.lean
  Mirrors:
    - zed/selfhost/check/narrow_union.zed
        (models versioned flow-sensitive CheckEnv, VarEntry, and field/alias narrowing;
         the original CheckEnv binding helpers modeled here were removed/refactored in later passes)
    - zed/selfhost/check/erased/arrow.zed (`resolve_fn_type_aliases`)
    - zed/selfhost/check/erased/check.zed (`resolve_type_kind`)

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (zero `sorry`, zero `admit`, zero custom `axiom`,
  zero `unsafe`, zero `implemented_by`, zero `extern`, zero `partial`,
  zero `native_decide`, zero `Lean.ofReduceBool`) covering:

    Part 1 — Union Tag-Set Lattice & Recursive `type` Alias Expansion Semantics
      - `TagId`, `AliasId`, `VarId`, `FieldId`, `Addr`, `TyExpr`, `TagSet`
      - `memTag`, `subsetSet`, `subsetBool`, `unionSet`, `interSet`, `diffSet`, `refineTagSet`
      - Full lattice & partition laws (`interSet_diffSet_disjoint`, `mem_split_by_mask`,
        `subsetBool_eq_true_iff`, `subsetSet_trans`, `refineTagSet_subset`)
      - Inductive big-step alias expansion `ExpandRel` and structurally-recursive
        cycle-detecting fuel-bounded executable expander `expandTyExpr` / `expandAlias`
      - `expandAlias_sound`, `expandRel_unique_mem`, `expandAlias_monotone_fuel`,
        `expandAlias_self_cycle_none`, `expandAlias_self_union_cycle_none`,
        `expandAlias_mutual_cycle_none`

    Part 2 — Runtime Tagged Union Values, Records & Perceus RC Heap Conservation
      - `TaggedVal`, `Val` (`vTagged`, `vRecord`), `HeapObj`, `Heap`, `Store`
      - `HeapObj.wf` (`rc + drops = 1 + dups ∧ (live = true ↔ rc > 0)`), `Heap.wf`
      - `rcDup`, `rcDrop`, `dupTaggedVal`, `dropTaggedVal` and well-formedness preservation
      - `fieldsPtrCount_of_fieldsUpdate`, `storePtrCount_of_storeUpdate`
      - `RcBalanced`, `RcBalancedWithResult`, `NoDanglingWithResult`,
        `rcBalancedWithResult_implies_noDangling`, `scope_exit_drop_preserves_rc_balance`

    Part 3 — Versioned Flow-Sensitive Typing Environment & Field/Preimage Narrowing
      - `VarTy`, `VarEntry`, `FieldEntry`, `CheckEnv`
      - Version-checked `envLookupField` (auto-invalidates stale field narrowings
        on record mutation or rebinding)
      - `envBindUnionVar`, `envBindRecordVar`, `envBindAlias`, `envBindField`,
        `envWithFieldUpdate`
      - `refineVarInMap`, `narrowVarAndPreimage` (version-guarded alias preimage narrowing),
        and `narrowField`
      - `EnvAgrees` invariant and preservation across binding, narrowing, and `with` updates

    Part 4 — Expression AST, Flow-Sensitive Bidirectional Checker & Fail-Closed Ascription
      - `Target`, `Cond` (`isType`, `cNot`, `cAnd`, `cOr`), `Expr`
        (`eTag`, `eVar`, `eField`, `eIf`, `eLetAlias`, `eWithField`, `eAscribe`)
      - `narrowTarget`, `narrowCond`, `checkExpr`
      - `ascribe_valid_subset_passes`, `ascribe_unnarrowed_superset_rejected_fail_closed`,
        `ascribe_cyclic_alias_rejected_fail_closed`

    Part 5 — Inductive Operational Semantics, Type Soundness & Perceus RC Conservation
      - `evalTarget`, `evalCond`, and inductive big-step `EvalStep` with Perceus RC ops
      - `narrowCond_sound`, `type_soundness_preservation`
      - `field_narrow_if_sound` (`if st.err is SubUnion { st.err : SubUnion }` passes;
        un-narrowed `st.err : SubUnion` rejected fail-closed)
      - `evalStep_preserves_rc_and_safety` (exact global Perceus RC conservation
        and no-dangling-pointers across all expression forms)
      - Master theorem `union_alias_narrow_and_rc_sound`

    Part 6 — Executable Decidable Negative-Control Counterexample Theorems (`¬ ...`)
      - 7 concrete counterexamples proving that un-narrowed supersets, cyclic
        aliases, wrong branch polarity, stale post-mutation field narrowings,
        unversioned alias shadowing, missing RC `dup`, and missing RC `drop`
        each violate soundness or Perceus RC conservation

    Part 7 — Kernel-Checked Positive Witnesses (`decide`) & Zero-Trust Axiom Audit (`#guard_msgs`)

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/UnionAliasNarrowSound.lean
-/

namespace ZedVerify.UnionAliasNarrowSound

/-! ============================================================================
    Part 1: Union Tag-Set Lattice & Recursive `type` Alias Expansion Semantics
    ============================================================================ -/

/-- Discriminant tag identifier for union variants (atoms, error tags, scalars). -/
abbrev TagId := Nat

/-- Named `type` alias declaration identifier. -/
abbrev AliasId := Nat

/-- Lexical variable identifier. -/
abbrev VarId := Nat

/-- Record field identifier (e.g., `err` in `st.err`). -/
abbrev FieldId := Nat

/-- Perceus heap object address (0-indexed into the heap store). -/
abbrev Addr := Nat

/-- Surface type expression supporting union composition and named `type` aliases. -/
inductive TyExpr where
  | empty : TyExpr
  | atom  (t : TagId) : TyExpr
  | union (l r : TyExpr) : TyExpr
  | alias (a : AliasId) : TyExpr
  deriving DecidableEq, Repr

/-- Semantic union type represented as a finite list of permitted discriminant tags. -/
abbrev TagSet := List TagId

/-- Decidable tag membership test in a `TagSet`. -/
def memTag (t : TagId) (s : TagSet) : Bool :=
  s.any (fun x => x == t)

theorem memTag_eq_true_iff (t : TagId) (s : TagSet) :
    memTag t s = true ↔ t ∈ s := by
  induction s with
  | nil => simp [memTag]
  | cons x xs ih =>
    simp only [memTag, List.any_cons, Bool.or_eq_true, beq_iff_eq, List.mem_cons]
    constructor
    · intro h
      cases h with
      | inl h => exact Or.inl h.symm
      | inr h => exact Or.inr (ih.mp h)
    · intro h
      cases h with
      | inl h => exact Or.inl h.symm
      | inr h => exact Or.inr (ih.mpr h)

theorem memTag_eq_false_iff (t : TagId) (s : TagSet) :
    memTag t s = false ↔ t ∉ s := by
  constructor
  · intro h hm
    have ht := (memTag_eq_true_iff t s).mpr hm
    rw [h] at ht
    cases ht
  · intro hnm
    cases hb : memTag t s with
    | false => rfl
    | true =>
      exfalso
      exact hnm ((memTag_eq_true_iff t s).mp hb)

/-- Propositional subtype relation on union tag sets: `s₁ ⊆ s₂`. -/
def subsetSet (s₁ s₂ : TagSet) : Prop :=
  ∀ t, t ∈ s₁ → t ∈ s₂

/-- Decidable boolean subtype check `s₁ ⊆ s₂`. -/
def subsetBool (s₁ s₂ : TagSet) : Bool :=
  s₁.all (fun t => memTag t s₂)

theorem subsetBool_eq_true_iff (s₁ s₂ : TagSet) :
    subsetBool s₁ s₂ = true ↔ subsetSet s₁ s₂ := by
  induction s₁ with
  | nil =>
    simp [subsetBool, subsetSet]
  | cons x xs ih =>
    simp only [subsetBool, List.all_cons, Bool.and_eq_true, memTag_eq_true_iff]
    constructor
    · intro ⟨hx, hxs⟩ t ht
      cases List.mem_cons.mp ht with
      | inl heq => rw [heq]; exact hx
      | inr hmem => exact (ih.mp hxs) t hmem
    · intro hsub
      exact ⟨hsub x List.mem_cons_self, ih.mpr (fun t ht => hsub t (List.mem_cons_of_mem x ht))⟩

theorem subsetBool_eq_false_iff (s₁ s₂ : TagSet) :
    subsetBool s₁ s₂ = false ↔ ¬ subsetSet s₁ s₂ := by
  constructor
  · intro hf hs
    have ht := (subsetBool_eq_true_iff s₁ s₂).mpr hs
    rw [hf] at ht
    cases ht
  · intro hns
    cases hb : subsetBool s₁ s₂ with
    | false => rfl
    | true =>
      exfalso
      exact hns ((subsetBool_eq_true_iff s₁ s₂).mp hb)

theorem subsetSet_refl (s : TagSet) : subsetSet s s :=
  fun _ h => h

theorem subsetSet_trans {s₁ s₂ s₃ : TagSet}
    (h₁ : subsetSet s₁ s₂) (h₂ : subsetSet s₂ s₃) : subsetSet s₁ s₃ :=
  fun t ht => h₂ t (h₁ t ht)

theorem subsetSet_empty (s : TagSet) : subsetSet [] s :=
  fun _ h => by cases h

/-- Extensional equality of tag sets (`s₁` and `s₂` contain the exact same tags). -/
def sameTagSet (s₁ s₂ : TagSet) : Prop :=
  ∀ t, t ∈ s₁ ↔ t ∈ s₂

theorem sameTagSet_refl (s : TagSet) : sameTagSet s s :=
  fun _ => Iff.rfl

theorem sameTagSet_symm {s₁ s₂ : TagSet} (h : sameTagSet s₁ s₂) : sameTagSet s₂ s₁ :=
  fun t => (h t).symm

theorem sameTagSet_trans {s₁ s₂ s₃ : TagSet}
    (h₁ : sameTagSet s₁ s₂) (h₂ : sameTagSet s₂ s₃) : sameTagSet s₁ s₃ :=
  fun t => (h₁ t).trans (h₂ t)

/-- Union of two tag sets. -/
def unionSet (s₁ s₂ : TagSet) : TagSet :=
  s₁ ++ s₂

/-- Intersection of two tag sets (used for positive narrowing `x is Mask`). -/
def interSet (s m : TagSet) : TagSet :=
  s.filter (fun t => memTag t m)

/-- Difference of two tag sets (used for negative narrowing `¬(x is Mask)`). -/
def diffSet (s m : TagSet) : TagSet :=
  s.filter (fun t => !(memTag t m))

theorem mem_unionSet_iff (t : TagId) (s₁ s₂ : TagSet) :
    t ∈ unionSet s₁ s₂ ↔ t ∈ s₁ ∨ t ∈ s₂ := by
  simp [unionSet]

theorem mem_interSet_iff (t : TagId) (s m : TagSet) :
    t ∈ interSet s m ↔ t ∈ s ∧ t ∈ m := by
  simp [interSet, memTag_eq_true_iff]

theorem mem_diffSet_iff (t : TagId) (s m : TagSet) :
    t ∈ diffSet s m ↔ t ∈ s ∧ t ∉ m := by
  simp [diffSet, memTag_eq_false_iff]

theorem unionSet_comm (s₁ s₂ : TagSet) :
    sameTagSet (unionSet s₁ s₂) (unionSet s₂ s₁) := by
  intro t
  simp [mem_unionSet_iff, Or.comm]

theorem unionSet_assoc (s₁ s₂ s₃ : TagSet) :
    sameTagSet (unionSet (unionSet s₁ s₂) s₃) (unionSet s₁ (unionSet s₂ s₃)) := by
  intro t
  simp only [mem_unionSet_iff]
  constructor
  · intro h
    cases h with
    | inl h12 =>
      cases h12 with
      | inl h1 => exact Or.inl h1
      | inr h2 => exact Or.inr (Or.inl h2)
    | inr h3 => exact Or.inr (Or.inr h3)
  · intro h
    cases h with
    | inl h1 => exact Or.inl (Or.inl h1)
    | inr h23 =>
      cases h23 with
      | inl h2 => exact Or.inl (Or.inr h2)
      | inr h3 => exact Or.inr h3

theorem unionSet_idem (s : TagSet) :
    sameTagSet (unionSet s s) s := by
  intro t
  simp [mem_unionSet_iff]

theorem subsetSet_union_left (s₁ s₂ : TagSet) : subsetSet s₁ (unionSet s₁ s₂) :=
  fun t ht => (mem_unionSet_iff t s₁ s₂).mpr (Or.inl ht)

theorem subsetSet_union_right (s₁ s₂ : TagSet) : subsetSet s₂ (unionSet s₁ s₂) :=
  fun t ht => (mem_unionSet_iff t s₁ s₂).mpr (Or.inr ht)

theorem subsetSet_union_lub {s₁ s₂ u : TagSet}
    (h₁ : subsetSet s₁ u) (h₂ : subsetSet s₂ u) : subsetSet (unionSet s₁ s₂) u := by
  intro t ht
  cases (mem_unionSet_iff t s₁ s₂).mp ht with
  | inl hm => exact h₁ t hm
  | inr hm => exact h₂ t hm

theorem interSet_subset_left (s m : TagSet) : subsetSet (interSet s m) s :=
  fun t ht => ((mem_interSet_iff t s m).mp ht).1

theorem interSet_subset_right (s m : TagSet) : subsetSet (interSet s m) m :=
  fun t ht => ((mem_interSet_iff t s m).mp ht).2

theorem diffSet_subset_left (s m : TagSet) : subsetSet (diffSet s m) s :=
  fun t ht => ((mem_diffSet_iff t s m).mp ht).1

theorem subsetSet_inter_iff {a s m : TagSet} :
    subsetSet a (interSet s m) ↔ subsetSet a s ∧ subsetSet a m := by
  constructor
  · intro h
    exact ⟨fun t ht => ((mem_interSet_iff t s m).mp (h t ht)).1,
           fun t ht => ((mem_interSet_iff t s m).mp (h t ht)).2⟩
  · intro ⟨hs, hm⟩ t ht
    exact (mem_interSet_iff t s m).mpr ⟨hs t ht, hm t ht⟩

theorem interSet_diffSet_disjoint (s m : TagSet) (t : TagId) :
    t ∈ interSet s m → t ∉ diffSet s m := by
  intro hi hd
  have hm := ((mem_interSet_iff t s m).mp hi).2
  have hnm := ((mem_diffSet_iff t s m).mp hd).2
  exact hnm hm

theorem mem_split_by_mask (s m : TagSet) (t : TagId) (ht : t ∈ s) :
    t ∈ interSet s m ∨ t ∈ diffSet s m := by
  cases hb : memTag t m with
  | true =>
    exact Or.inl ((mem_interSet_iff t s m).mpr ⟨ht, (memTag_eq_true_iff t m).mp hb⟩)
  | false =>
    exact Or.inr ((mem_diffSet_iff t s m).mpr ⟨ht, (memTag_eq_false_iff t m).mp hb⟩)

theorem interSet_of_subset {s m : TagSet} (hsub : subsetSet m s) :
    sameTagSet (interSet s m) m := by
  intro t
  rw [mem_interSet_iff]
  constructor
  · exact fun h => h.2
  · exact fun hm => ⟨hsub t hm, hm⟩

/-- Refinement operator: intersects when `pos = true`, subtracts when `pos = false`. -/
def refineTagSet (cur mask : TagSet) (pos : Bool) : TagSet :=
  if pos then interSet cur mask else diffSet cur mask

theorem refineTagSet_subset (cur mask : TagSet) (pos : Bool) :
    subsetSet (refineTagSet cur mask pos) cur := by
  cases pos with
  | true => exact interSet_subset_left cur mask
  | false => exact diffSet_subset_left cur mask

theorem mem_refineTagSet_true {cur mask : TagSet} {t : TagId}
    (hc : t ∈ cur) (hm : t ∈ mask) : t ∈ refineTagSet cur mask true :=
  (mem_interSet_iff t cur mask).mpr ⟨hc, hm⟩

theorem mem_refineTagSet_false {cur mask : TagSet} {t : TagId}
    (hc : t ∈ cur) (hnm : t ∉ mask) : t ∈ refineTagSet cur mask false :=
  (mem_diffSet_iff t cur mask).mpr ⟨hc, hnm⟩

/-- Environment mapping `type` alias names to their right-hand-side type expressions. -/
abbrev AliasEnv := AliasId → Option TyExpr

/-- Inductive big-step specification of recursive union `type` alias expansion.
    A derivation exists iff every reachable alias is defined and acyclic. -/
inductive ExpandRel (aenv : AliasEnv) : TyExpr → TagSet → Prop where
  | empty :
      ExpandRel aenv .empty []
  | atom (t : TagId) :
      ExpandRel aenv (.atom t) [t]
  | union {l r : TyExpr} {s₁ s₂ : TagSet} :
      ExpandRel aenv l s₁ →
      ExpandRel aenv r s₂ →
      ExpandRel aenv (.union l r) (unionSet s₁ s₂)
  | alias {a : AliasId} {rhs : TyExpr} {s : TagSet} :
      aenv a = some rhs →
      ExpandRel aenv rhs s →
      ExpandRel aenv (.alias a) s

/-- Extensional determinism of `ExpandRel`: any two derivations for the same `TyExpr`
    produce extensionally identical tag sets. -/
theorem expandRel_unique_mem {aenv : AliasEnv} {e : TyExpr} {s₁ s₂ : TagSet}
    (h₁ : ExpandRel aenv e s₁) (h₂ : ExpandRel aenv e s₂) :
    sameTagSet s₁ s₂ := by
  induction h₁ generalizing s₂ with
  | empty =>
    cases h₂
    exact sameTagSet_refl []
  | atom t =>
    cases h₂
    exact sameTagSet_refl [t]
  | union hl hr ihl ihr =>
    cases h₂ with
    | union hl' hr' =>
      intro t
      rw [mem_unionSet_iff, mem_unionSet_iff]
      exact ⟨fun h => h.elim (fun h => Or.inl ((ihl hl' t).mp h))
                             (fun h => Or.inr ((ihr hr' t).mp h)),
             fun h => h.elim (fun h => Or.inl ((ihl hl' t).mpr h))
                             (fun h => Or.inr ((ihr hr' t).mpr h))⟩
  | alias ha hsub ih =>
    cases h₂ with
    | alias ha' hsub' =>
      rw [ha] at ha'
      cases ha'
      exact ih hsub'

/-- Structurally-recursive `TyExpr` evaluator parameterized by an alias-resolution callback.
    Separating structural recursion on `TyExpr` from structural recursion on `fuel` ensures
    direct kernel reduction under `decide` without well-founded recursion wrappers. -/
def expandTyExpr (onAlias : AliasId → Option TagSet) : TyExpr → Option TagSet
  | .empty => some []
  | .atom t => some [t]
  | .union l r =>
    match expandTyExpr onAlias l, expandTyExpr onAlias r with
    | some s₁, some s₂ => some (unionSet s₁ s₂)
    | _, _ => none
  | .alias a => onAlias a

/-- Executable, fail-closed, cycle-detecting recursive union `type` alias expander.
    Structurally recursive on `fuel`; returns `none` on undefined aliases, cyclic alias
    chains (`a ∈ visited`), or fuel exhaustion. -/
def expandAlias (aenv : AliasEnv) (visited : List AliasId) : Nat → TyExpr → Option TagSet
  | 0, e => expandTyExpr (fun _ => none) e
  | fuel + 1, e =>
    expandTyExpr (fun a =>
      if visited.any (fun v => v == a) then
        none
      else
        match aenv a with
        | none => none
        | some rhs => expandAlias aenv (a :: visited) fuel rhs) e

/-- Helper soundness lemma for `expandTyExpr`. -/
theorem expandTyExpr_sound {aenv : AliasEnv} {onAlias : AliasId → Option TagSet}
    (hal : ∀ a s, onAlias a = some s → ExpandRel aenv (.alias a) s)
    {e : TyExpr} {s : TagSet}
    (h : expandTyExpr onAlias e = some s) :
    ExpandRel aenv e s := by
  induction e generalizing s with
  | empty =>
    simp [expandTyExpr] at h
    rw [h]
    exact ExpandRel.empty
  | atom t =>
    simp [expandTyExpr] at h
    rw [← h]
    exact ExpandRel.atom t
  | union l r ihl ihr =>
    simp only [expandTyExpr] at h
    cases hl : expandTyExpr onAlias l with
    | none => rw [hl] at h; cases h
    | some s₁ =>
      cases hr : expandTyExpr onAlias r with
      | none => rw [hl, hr] at h; cases h
      | some s₂ =>
        rw [hl, hr] at h
        cases h
        exact ExpandRel.union (ihl hl) (ihr hr)
  | alias a =>
    exact hal a s h

/-- Soundness of `expandAlias`: whenever the executable expander succeeds with `some s`,
    `ExpandRel aenv e s` holds (a finite acyclic derivation exists). -/
theorem expandAlias_sound {aenv : AliasEnv} {fuel : Nat} {visited : List AliasId}
    {e : TyExpr} {s : TagSet}
    (h : expandAlias aenv visited fuel e = some s) :
    ExpandRel aenv e s := by
  induction fuel generalizing visited e s with
  | zero =>
    exact expandTyExpr_sound (fun _ _ hnone => by cases hnone) h
  | succ f ih =>
    apply expandTyExpr_sound _ h
    intro a sa ha
    cases hv : visited.any (fun v => v == a) with
    | true => rw [hv] at ha; simp at ha
    | false =>
      rw [hv] at ha
      simp only [Bool.false_eq_true, ↓reduceIte] at ha
      cases hdef : aenv a with
      | none => rw [hdef] at ha; cases ha
      | some rhs =>
        rw [hdef] at ha
        exact ExpandRel.alias hdef (ih ha)

/-- Helper monotonicity lemma for `expandTyExpr`. -/
theorem expandTyExpr_mono {f₁ f₂ : AliasId → Option TagSet}
    (himp : ∀ a s, f₁ a = some s → f₂ a = some s)
    {e : TyExpr} {s : TagSet}
    (h : expandTyExpr f₁ e = some s) :
    expandTyExpr f₂ e = some s := by
  induction e generalizing s with
  | empty => exact h
  | atom t => exact h
  | union l r ihl ihr =>
    simp only [expandTyExpr] at h ⊢
    cases hl : expandTyExpr f₁ l with
    | none => rw [hl] at h; cases h
    | some s₁ =>
      cases hr : expandTyExpr f₁ r with
      | none => rw [hl, hr] at h; cases h
      | some s₂ =>
        rw [hl, hr] at h
        cases h
        rw [ihl hl, ihr hr]
  | alias a => exact himp a s h

/-- Helper: if `visited` contains `a`, `visited.any (· == a) = true`. -/
theorem any_beq_true_of_mem {a : AliasId} {xs : List AliasId} (hm : a ∈ xs) :
    xs.any (fun v => v == a) = true := by
  induction xs with
  | nil => cases hm
  | cons y ys ih =>
    simp only [List.any_cons, Bool.or_eq_true, beq_iff_eq]
    cases List.mem_cons.mp hm with
    | inl h => exact Or.inl h.symm
    | inr h => exact Or.inr (ih h)

/-- Cycle-detection fail-closed theorem: expanding an alias already in `visited`
    always returns `none` regardless of fuel. -/
theorem expandAlias_visited_none {aenv : AliasEnv} {visited : List AliasId}
    {fuel : Nat} {a : AliasId} (hm : a ∈ visited) :
    expandAlias aenv visited fuel (.alias a) = none := by
  cases fuel with
  | zero => rfl
  | succ f =>
    simp [expandAlias, expandTyExpr, any_beq_true_of_mem hm]

/-- Direct self-referential alias (`type A = A`) fails closed for ALL fuel bounds. -/
theorem expandAlias_self_cycle_none {aenv : AliasEnv} {a : AliasId}
    (hcyc : aenv a = some (.alias a)) (visited : List AliasId) (fuel : Nat) :
    expandAlias aenv visited fuel (.alias a) = none := by
  cases fuel with
  | zero => rfl
  | succ f =>
    simp only [expandAlias, expandTyExpr]
    split
    · rfl
    · rw [hcyc]
      exact expandAlias_visited_none List.mem_cons_self

/-- Direct self-cycle inside a union (`type A = A | #t`) fails closed for ALL fuel bounds. -/
theorem expandAlias_self_union_cycle_none {aenv : AliasEnv} {a : AliasId} {t : TagId}
    (hcyc : aenv a = some (.union (.alias a) (.atom t))) (visited : List AliasId) (fuel : Nat) :
    expandAlias aenv visited fuel (.alias a) = none := by
  cases fuel with
  | zero => rfl
  | succ f =>
    simp only [expandAlias, expandTyExpr]
    split
    · rfl
    · rw [hcyc]
      dsimp only
      cases f with
      | zero => rfl
      | succ f' =>
        simp [expandAlias, expandTyExpr]

/-- Mutual 2-cycle (`type A = B; type B = A`) fails closed for ALL fuel bounds. -/
theorem expandAlias_mutual_cycle_none {aenv : AliasEnv} {a b : AliasId}
    (ha : aenv a = some (.alias b)) (hb : aenv b = some (.alias a))
    (visited : List AliasId) (fuel : Nat) :
    expandAlias aenv visited fuel (.alias a) = none := by
  cases fuel with
  | zero => rfl
  | succ f =>
    simp only [expandAlias, expandTyExpr]
    split
    · rfl
    · rw [ha]
      dsimp only
      cases f with
      | zero => rfl
      | succ f' =>
        simp only [expandAlias, expandTyExpr]
        split
        · rfl
        · rw [hb]
          dsimp only
          exact expandAlias_visited_none (List.mem_cons_of_mem b List.mem_cons_self)

/-- Fuel monotonicity: once `expandAlias` succeeds at fuel `f`, it produces the exact
    same `TagSet` at any higher fuel `f' ≥ f`. -/
theorem expandAlias_monotone_fuel {aenv : AliasEnv} {visited : List AliasId}
    {f f' : Nat} {e : TyExpr} {s : TagSet}
    (hle : f ≤ f') (h : expandAlias aenv visited f e = some s) :
    expandAlias aenv visited f' e = some s := by
  induction f generalizing f' visited e s with
  | zero =>
    cases f' with
    | zero => exact h
    | succ k' =>
      exact expandTyExpr_mono (fun _ _ hnone => by cases hnone) h
  | succ k ih =>
    cases f' with
    | zero => omega
    | succ k' =>
      have hkk : k ≤ k' := by omega
      apply expandTyExpr_mono _ h
      intro a sa ha
      cases hv : visited.any (fun v => v == a) with
      | true => rw [hv] at ha; simp at ha
      | false =>
        rw [hv] at ha
        simp only [Bool.false_eq_true, ↓reduceIte] at ha ⊢
        cases hdef : aenv a with
        | none => rw [hdef] at ha; cases ha
        | some rhs =>
          rw [hdef] at ha
          exact ih hkk ha

/-- Determinism of `expandAlias` across any two fuel levels that both succeed. -/
theorem expandAlias_fuel_agree {aenv : AliasEnv} {v₁ v₂ : List AliasId}
    {f₁ f₂ : Nat} {e : TyExpr} {s₁ s₂ : TagSet}
    (h₁ : expandAlias aenv v₁ f₁ e = some s₁)
    (h₂ : expandAlias aenv v₂ f₂ e = some s₂) :
    sameTagSet s₁ s₂ :=
  expandRel_unique_mem (expandAlias_sound h₁) (expandAlias_sound h₂)

/-! ============================================================================
    Part 2: Runtime Tagged Union Values, Records & Perceus RC Heap Conservation
    ============================================================================ -/

/-- A tagged union runtime value carrying a discriminant tag and an optional
    Perceus reference-counted heap payload address. -/
structure TaggedVal where
  tag     : TagId
  payload : Option Addr
  deriving DecidableEq, Repr

/-- Runtime binding value stored in the lexical store: either a tagged union value
    or a flat record mapping field identifiers to tagged union values. -/
inductive Val where
  | vTagged (tv : TaggedVal) : Val
  | vRecord (fields : List (FieldId × TaggedVal)) : Val
  deriving DecidableEq, Repr

/-- Look up a field `f` in a list of record fields. -/
def fieldsGet (fs : List (FieldId × TaggedVal)) (f : FieldId) : Option TaggedVal :=
  match fs with
  | [] => none
  | (k, v) :: rest => if k == f then some v else fieldsGet rest f

/-- Functional update of field `f` in a list of record fields, returning the updated
    field list together with the overwritten old `TaggedVal`. -/
def fieldsUpdate (fs : List (FieldId × TaggedVal)) (f : FieldId) (nv : TaggedVal) :
    Option (List (FieldId × TaggedVal) × TaggedVal) :=
  match fs with
  | [] => none
  | (k, v) :: rest =>
    if k == f then
      some ((k, nv) :: rest, v)
    else
      match fieldsUpdate rest f nv with
      | none => none
      | some (rest', oldV) => some ((k, v) :: rest', oldV)

/-- Look up field `f` on a `Val`. -/
def Val.lookupField (v : Val) (f : FieldId) : Option TaggedVal :=
  match v with
  | .vRecord fs => fieldsGet fs f
  | .vTagged _ => none

/-- Functional field update `v with { f = nv }`, returning `(updatedRecord, oldFieldVal)`. -/
def Val.updateField (v : Val) (f : FieldId) (nv : TaggedVal) : Option (Val × TaggedVal) :=
  match v with
  | .vRecord fs =>
    match fieldsUpdate fs f nv with
    | none => none
    | some (fs', oldV) => some (.vRecord fs', oldV)
  | .vTagged _ => none

theorem fieldsGet_of_fieldsUpdate_same {fs fs' : List (FieldId × TaggedVal)}
    {f : FieldId} {nv oldV : TaggedVal}
    (h : fieldsUpdate fs f nv = some (fs', oldV)) :
    fieldsGet fs' f = some nv := by
  induction fs generalizing fs' oldV with
  | nil => cases h
  | cons kv rest ih =>
    rcases kv with ⟨k, v⟩
    simp only [fieldsUpdate] at h
    by_cases hkf : (k == f) = true
    · simp only [hkf, ↓reduceIte] at h
      cases h
      simp [fieldsGet, hkf]
    · simp only [hkf, Bool.false_eq_true, ↓reduceIte] at h
      cases hu : fieldsUpdate rest f nv with
      | none => rw [hu] at h; cases h
      | some p =>
        rcases p with ⟨rest', ov⟩
        rw [hu] at h
        cases h
        simp [fieldsGet, hkf, ih hu]

theorem fieldsGet_of_fieldsUpdate_other {fs fs' : List (FieldId × TaggedVal)}
    {f f' : FieldId} {nv oldV : TaggedVal}
    (hne : f' ≠ f) (h : fieldsUpdate fs f nv = some (fs', oldV)) :
    fieldsGet fs' f' = fieldsGet fs f' := by
  induction fs generalizing fs' oldV with
  | nil => cases h
  | cons kv rest ih =>
    rcases kv with ⟨k, v⟩
    simp only [fieldsUpdate] at h
    by_cases hkf : (k == f) = true
    · simp only [hkf, ↓reduceIte] at h
      cases h
      have hkf_eq : k = f := beq_iff_eq.mp hkf
      have hkf' : (k == f') = false := by
        simp only [beq_eq_false_iff_ne]
        intro heq
        exact hne (heq.symm.trans hkf_eq)
      simp [fieldsGet, hkf']
    · simp only [hkf, Bool.false_eq_true, ↓reduceIte] at h
      cases hu : fieldsUpdate rest f nv with
      | none => rw [hu] at h; cases h
      | some p =>
        rcases p with ⟨rest', ov⟩
        rw [hu] at h
        cases h
        simp only [fieldsGet]
        split
        · rfl
        · exact ih hu

theorem fieldsGet_eq_oldV_of_fieldsUpdate {fs fs' : List (FieldId × TaggedVal)}
    {f : FieldId} {nv oldV : TaggedVal}
    (h : fieldsUpdate fs f nv = some (fs', oldV)) :
    fieldsGet fs f = some oldV := by
  induction fs generalizing fs' oldV with
  | nil => cases h
  | cons kv rest ih =>
    rcases kv with ⟨k, v⟩
    simp only [fieldsUpdate] at h
    by_cases hkf : (k == f) = true
    · simp only [hkf, ↓reduceIte] at h
      cases h
      simp [fieldsGet, hkf]
    · simp only [hkf, Bool.false_eq_true, ↓reduceIte] at h
      cases hu : fieldsUpdate rest f nv with
      | none => rw [hu] at h; cases h
      | some p =>
        rcases p with ⟨rest', ov⟩
        rw [hu] at h
        cases h
        simp [fieldsGet, hkf, ih hu]

/-- Perceus reference-counted heap object for boxed union payloads. -/
structure HeapObj where
  rc    : Nat
  tag   : TagId
  live  : Bool
  dups  : Nat
  drops : Nat
  deriving DecidableEq, Repr

/-- Exact Perceus accounting invariant for a single heap object:
    `rc + drops = 1 + dups` and `live = true ↔ rc > 0`. -/
def HeapObj.wf (o : HeapObj) : Prop :=
  o.rc + o.drops = 1 + o.dups ∧ (o.live = true ↔ o.rc > 0)

/-- Freshly allocated Perceus heap object (`rc = 1`, `dups = 0`, `drops = 0`). -/
def HeapObj.fresh (tag : TagId) : HeapObj :=
  { rc := 1, tag := tag, live := true, dups := 0, drops := 0 }

theorem HeapObj.fresh_wf (tag : TagId) : (HeapObj.fresh tag).wf := by
  simp [HeapObj.wf, HeapObj.fresh]

/-- Append-only Perceus heap store indexed by `Addr`. -/
structure Heap where
  objs : List HeapObj
  deriving DecidableEq, Repr

def Heap.empty : Heap := { objs := [] }

def Heap.get? (h : Heap) (a : Addr) : Option HeapObj :=
  h.objs[a]?

def Heap.set (h : Heap) (a : Addr) (o : HeapObj) : Heap :=
  { objs := h.objs.set a o }

/-- Effective reference count at address `a` (`0` if unallocated). -/
def Heap.rcAt (h : Heap) (a : Addr) : Nat :=
  match h.get? a with
  | some o => o.rc
  | none => 0

/-- Heap well-formedness: every allocated slot satisfies `HeapObj.wf`. -/
def Heap.wf (h : Heap) : Prop :=
  ∀ a o, h.get? a = some o → o.wf

theorem Heap.empty_wf : Heap.empty.wf := by
  intro a o h
  simp [Heap.empty, Heap.get?] at h

theorem Heap.get?_set_same {h : Heap} {a : Addr} {o o' : HeapObj}
    (hget : h.get? a = some o) :
    (h.set a o').get? a = some o' := by
  simp only [Heap.get?, Heap.set] at hget ⊢
  have hlt : a < h.objs.length := by
    cases Nat.lt_or_ge a h.objs.length with
    | inl hlt => exact hlt
    | inr hge =>
      have hnone : h.objs[a]? = none := List.getElem?_eq_none hge
      rw [hnone] at hget
      cases hget
  rw [List.getElem?_set_self hlt]

theorem Heap.get?_set_other {h : Heap} {a b : Addr} {o' : HeapObj}
    (hne : b ≠ a) :
    (h.set a o').get? b = h.get? b := by
  simp only [Heap.get?, Heap.set]
  rw [List.getElem?_set_ne (Ne.symm hne)]

/-- Perceus `rc_dup` on address `a`: increments `rc` and `dups` iff `a` is live. -/
def Heap.rcDup (h : Heap) (a : Addr) : Option Heap :=
  match h.get? a with
  | some o =>
    if o.live then
      some (h.set a { o with rc := o.rc + 1, dups := o.dups + 1 })
    else
      none
  | none => none

/-- Perceus `rc_drop` on address `a`: decrements `rc`, increments `drops`,
    and sets `live := false` when `rc` reaches `0`. -/
def Heap.rcDrop (h : Heap) (a : Addr) : Option Heap :=
  match h.get? a with
  | some o =>
    if o.live && decide (o.rc > 0) then
      let rc' := o.rc - 1
      some (h.set a { o with rc := rc', live := decide (rc' > 0), drops := o.drops + 1 })
    else
      none
  | none => none

theorem Heap.rcDup_preserves_wf {h h' : Heap} {a : Addr}
    (hwf : h.wf) (hdup : h.rcDup a = some h') : h'.wf := by
  simp only [Heap.rcDup] at hdup
  cases hget : h.get? a with
  | none => rw [hget] at hdup; cases hdup
  | some o =>
    rw [hget] at hdup
    dsimp only at hdup
    cases hlive : o.live with
    | false => rw [hlive] at hdup; cases hdup
    | true =>
      rw [hlive] at hdup
      simp only [↓reduceIte, Option.some.injEq] at hdup
      subst hdup
      intro b ob hb
      by_cases hba : b = a
      · subst hba
        rw [Heap.get?_set_same hget] at hb
        cases hb
        have ho := hwf b o hget
        rcases ho with ⟨hbal, _⟩
        constructor
        · dsimp; omega
        · simp
      · rw [Heap.get?_set_other hba] at hb
        exact hwf b ob hb

theorem Heap.rcDrop_preserves_wf {h h' : Heap} {a : Addr}
    (hwf : h.wf) (hdrop : h.rcDrop a = some h') : h'.wf := by
  simp only [Heap.rcDrop] at hdrop
  cases hget : h.get? a with
  | none => rw [hget] at hdrop; cases hdrop
  | some o =>
    rw [hget] at hdrop
    dsimp only at hdrop
    cases hcond : (o.live && decide (o.rc > 0)) with
    | false => rw [hcond] at hdrop; cases hdrop
    | true =>
      rw [hcond] at hdrop
      simp only [↓reduceIte, Option.some.injEq] at hdrop
      subst hdrop
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      intro b ob hb
      by_cases hba : b = a
      · subst hba
        rw [Heap.get?_set_same hget] at hb
        cases hb
        have ho := hwf b o hget
        rcases ho with ⟨hbal, _⟩
        constructor
        · dsimp; omega
        · simp
      · rw [Heap.get?_set_other hba] at hb
        exact hwf b ob hb

theorem Heap.rcAt_rcDup_same {h h' : Heap} {a : Addr}
    (hdup : h.rcDup a = some h') : h'.rcAt a = h.rcAt a + 1 := by
  simp only [Heap.rcDup] at hdup
  cases hget : h.get? a with
  | none => rw [hget] at hdup; cases hdup
  | some o =>
    rw [hget] at hdup
    dsimp only at hdup
    cases hlive : o.live with
    | false => rw [hlive] at hdup; cases hdup
    | true =>
      rw [hlive] at hdup
      simp only [↓reduceIte, Option.some.injEq] at hdup
      subst hdup
      simp [Heap.rcAt, Heap.get?_set_same hget, hget]

theorem Heap.rcAt_rcDup_other {h h' : Heap} {a b : Addr}
    (hne : b ≠ a) (hdup : h.rcDup a = some h') : h'.rcAt b = h.rcAt b := by
  simp only [Heap.rcDup] at hdup
  cases hget : h.get? a with
  | none => rw [hget] at hdup; cases hdup
  | some o =>
    rw [hget] at hdup
    dsimp only at hdup
    cases hlive : o.live with
    | false => rw [hlive] at hdup; cases hdup
    | true =>
      rw [hlive] at hdup
      simp only [↓reduceIte, Option.some.injEq] at hdup
      subst hdup
      simp [Heap.rcAt, Heap.get?_set_other hne]

theorem Heap.rcAt_rcDrop_same {h h' : Heap} {a : Addr}
    (hdrop : h.rcDrop a = some h') : h'.rcAt a + 1 = h.rcAt a := by
  simp only [Heap.rcDrop] at hdrop
  cases hget : h.get? a with
  | none => rw [hget] at hdrop; cases hdrop
  | some o =>
    rw [hget] at hdrop
    dsimp only at hdrop
    cases hcond : (o.live && decide (o.rc > 0)) with
    | false => rw [hcond] at hdrop; cases hdrop
    | true =>
      rw [hcond] at hdrop
      simp only [↓reduceIte, Option.some.injEq] at hdrop
      subst hdrop
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      simp only [Heap.rcAt, Heap.get?_set_same hget, hget]
      omega

theorem Heap.rcAt_rcDrop_other {h h' : Heap} {a b : Addr}
    (hne : b ≠ a) (hdrop : h.rcDrop a = some h') : h'.rcAt b = h.rcAt b := by
  simp only [Heap.rcDrop] at hdrop
  cases hget : h.get? a with
  | none => rw [hget] at hdrop; cases hdrop
  | some o =>
    rw [hget] at hdrop
    dsimp only at hdrop
    cases hcond : (o.live && decide (o.rc > 0)) with
    | false => rw [hcond] at hdrop; cases hdrop
    | true =>
      rw [hcond] at hdrop
      simp only [↓reduceIte, Option.some.injEq] at hdrop
      subst hdrop
      simp [Heap.rcAt, Heap.get?_set_other hne]

/-- Count references to heap address `a` in a single `TaggedVal`. -/
def TaggedVal.ptrCount (a : Addr) (tv : TaggedVal) : Nat :=
  match tv.payload with
  | none => 0
  | some b => if b == a then 1 else 0

/-- Count references to heap address `a` across a record's fields. -/
def fieldsPtrCount (a : Addr) : List (FieldId × TaggedVal) → Nat
  | [] => 0
  | (_, tv) :: rest => tv.ptrCount a + fieldsPtrCount a rest

/-- Count references to heap address `a` inside a `Val`. -/
def Val.ptrCount (a : Addr) : Val → Nat
  | .vTagged tv => tv.ptrCount a
  | .vRecord fs => fieldsPtrCount a fs

/-- Perceus `rc_dup` on a `TaggedVal` (`none` payload is a zero-cost unboxed no-op). -/
def dupTaggedVal (h : Heap) (tv : TaggedVal) : Option Heap :=
  match tv.payload with
  | none => some h
  | some a => h.rcDup a

/-- Perceus `rc_drop` on a `TaggedVal`. -/
def dropTaggedVal (h : Heap) (tv : TaggedVal) : Option Heap :=
  match tv.payload with
  | none => some h
  | some a => h.rcDrop a

theorem dupTaggedVal_wf_and_rcAt {h h' : Heap} {tv : TaggedVal}
    (hwf : h.wf) (hdup : dupTaggedVal h tv = some h') :
    h'.wf ∧ ∀ a, h'.rcAt a = h.rcAt a + tv.ptrCount a := by
  rcases tv with ⟨tag, optA⟩
  cases optA with
  | none =>
    simp [dupTaggedVal] at hdup
    subst hdup
    exact ⟨hwf, fun a => by simp [TaggedVal.ptrCount]⟩
  | some b =>
    simp [dupTaggedVal] at hdup
    refine ⟨Heap.rcDup_preserves_wf hwf hdup, fun a => ?_⟩
    simp only [TaggedVal.ptrCount]
    by_cases hba : b = a
    · subst hba
      simp [Heap.rcAt_rcDup_same hdup]
    · have hne : (b == a) = false := by simp [hba]
      have hne' : a ≠ b := Ne.symm hba
      simp [hne, Heap.rcAt_rcDup_other hne' hdup]

theorem dropTaggedVal_wf_and_rcAt {h h' : Heap} {tv : TaggedVal}
    (hwf : h.wf) (hdrop : dropTaggedVal h tv = some h') :
    h'.wf ∧ ∀ a, h'.rcAt a + tv.ptrCount a = h.rcAt a := by
  rcases tv with ⟨tag, optA⟩
  cases optA with
  | none =>
    simp [dropTaggedVal] at hdrop
    subst hdrop
    exact ⟨hwf, fun a => by simp [TaggedVal.ptrCount]⟩
  | some b =>
    simp [dropTaggedVal] at hdrop
    refine ⟨Heap.rcDrop_preserves_wf hwf hdrop, fun a => ?_⟩
    simp only [TaggedVal.ptrCount]
    by_cases hba : b = a
    · subst hba
      simp [Heap.rcAt_rcDrop_same hdrop]
    · have hne : (b == a) = false := by simp [hba]
      have hne' : a ≠ b := Ne.symm hba
      simp [hne, Heap.rcAt_rcDrop_other hne' hdrop]

/-- Exact reference-count conservation across `fieldsUpdate`: updating field `f` from
    `oldV` to `nv` changes `fieldsPtrCount a` by `+ nv.ptrCount a - oldV.ptrCount a`. -/
theorem fieldsPtrCount_of_fieldsUpdate {fs fs' : List (FieldId × TaggedVal)}
    {f : FieldId} {nv oldV : TaggedVal}
    (hu : fieldsUpdate fs f nv = some (fs', oldV)) (a : Addr) :
    fieldsPtrCount a fs' + oldV.ptrCount a = fieldsPtrCount a fs + nv.ptrCount a := by
  induction fs generalizing fs' oldV with
  | nil => cases hu
  | cons kv rest ih =>
    rcases kv with ⟨k, v⟩
    simp only [fieldsUpdate] at hu
    by_cases hkf : (k == f) = true
    · simp only [hkf, ↓reduceIte] at hu
      cases hu
      simp only [fieldsPtrCount]
      omega
    · simp only [hkf, Bool.false_eq_true, ↓reduceIte] at hu
      cases hrec : fieldsUpdate rest f nv with
      | none => rw [hrec] at hu; cases hu
      | some p =>
        rcases p with ⟨rest', ov⟩
        rw [hrec] at hu
        cases hu
        have hih := ih hrec
        simp only [fieldsPtrCount]
        omega

/-- Finite lexical runtime store mapping variable identifiers to runtime values. -/
abbrev Store := List (VarId × Val)

/-- Look up the most recent binding of `x` in `st`. -/
def storeGet (st : Store) (x : VarId) : Option Val :=
  match st with
  | [] => none
  | (k, v) :: rest => if k == x then some v else storeGet rest x

/-- Update the most recent binding of `x` in `st`, returning `(updatedStore, oldVal)`. -/
def storeUpdate (st : Store) (x : VarId) (nv : Val) : Option (Store × Val) :=
  match st with
  | [] => none
  | (k, v) :: rest =>
    if k == x then
      some ((k, nv) :: rest, v)
    else
      match storeUpdate rest x nv with
      | none => none
      | some (rest', oldV) => some ((k, v) :: rest', oldV)

theorem storeGet_of_storeUpdate_same {st st' : Store} {x : VarId} {nv oldV : Val}
    (hu : storeUpdate st x nv = some (st', oldV)) :
    storeGet st' x = some nv := by
  induction st generalizing st' oldV with
  | nil => cases hu
  | cons kv rest ih =>
    rcases kv with ⟨k, v⟩
    simp only [storeUpdate] at hu
    by_cases hkx : (k == x) = true
    · simp only [hkx, ↓reduceIte] at hu
      cases hu
      simp [storeGet, hkx]
    · simp only [hkx, Bool.false_eq_true, ↓reduceIte] at hu
      cases hrec : storeUpdate rest x nv with
      | none => rw [hrec] at hu; cases hu
      | some p =>
        rcases p with ⟨rest', ov⟩
        rw [hrec] at hu
        cases hu
        simp [storeGet, hkx, ih hrec]

theorem storeGet_of_storeUpdate_other {st st' : Store} {x y : VarId} {nv oldV : Val}
    (hne : y ≠ x) (hu : storeUpdate st x nv = some (st', oldV)) :
    storeGet st' y = storeGet st y := by
  induction st generalizing st' oldV with
  | nil => cases hu
  | cons kv rest ih =>
    rcases kv with ⟨k, v⟩
    simp only [storeUpdate] at hu
    by_cases hkx : (k == x) = true
    · simp only [hkx, ↓reduceIte] at hu
      cases hu
      have hkx_eq : k = x := beq_iff_eq.mp hkx
      have hky : (k == y) = false := by
        simp only [beq_eq_false_iff_ne]
        intro heq
        exact hne (heq.symm.trans hkx_eq)
      simp [storeGet, hky]
    · simp only [hkx, Bool.false_eq_true, ↓reduceIte] at hu
      cases hrec : storeUpdate rest x nv with
      | none => rw [hrec] at hu; cases hu
      | some p =>
        rcases p with ⟨rest', ov⟩
        rw [hrec] at hu
        cases hu
        simp only [storeGet]
        split
        · rfl
        · exact ih hrec

theorem storeGet_eq_oldV_of_storeUpdate {st st' : Store} {x : VarId} {nv oldV : Val}
    (hu : storeUpdate st x nv = some (st', oldV)) :
    storeGet st x = some oldV := by
  induction st generalizing st' oldV with
  | nil => cases hu
  | cons kv rest ih =>
    rcases kv with ⟨k, v⟩
    simp only [storeUpdate] at hu
    by_cases hkx : (k == x) = true
    · simp only [hkx, ↓reduceIte] at hu
      cases hu
      simp [storeGet, hkx]
    · simp only [hkx, Bool.false_eq_true, ↓reduceIte] at hu
      cases hrec : storeUpdate rest x nv with
      | none => rw [hrec] at hu; cases hu
      | some p =>
        rcases p with ⟨rest', ov⟩
        rw [hrec] at hu
        cases hu
        simp [storeGet, hkx, ih hrec]

/-- Total Perceus heap references to address `a` held across all bindings in `st`. -/
def Store.ptrCount (a : Addr) : Store → Nat
  | [] => 0
  | (_, v) :: rest => v.ptrCount a + Store.ptrCount a rest

theorem storePtrCount_of_storeUpdate {st st' : Store} {x : VarId} {nv oldV : Val}
    (hu : storeUpdate st x nv = some (st', oldV)) (a : Addr) :
    Store.ptrCount a st' + oldV.ptrCount a = Store.ptrCount a st + nv.ptrCount a := by
  induction st generalizing st' oldV with
  | nil => cases hu
  | cons kv rest ih =>
    rcases kv with ⟨k, v⟩
    simp only [storeUpdate] at hu
    by_cases hkx : (k == x) = true
    · simp only [hkx, ↓reduceIte] at hu
      cases hu
      simp only [Store.ptrCount]
      omega
    · simp only [hkx, Bool.false_eq_true, ↓reduceIte] at hu
      cases hrec : storeUpdate rest x nv with
      | none => rw [hrec] at hu; cases hu
      | some p =>
        rcases p with ⟨rest', ov⟩
        rw [hrec] at hu
        cases hu
        have hih := ih hrec
        simp only [Store.ptrCount]
        omega

/-- Global Perceus RC conservation for a store-heap pair: for every address `a`,
    the exact number of live references in `st` equals `h.rcAt a`. -/
def RcBalanced (st : Store) (h : Heap) : Prop :=
  ∀ a, Store.ptrCount a st = h.rcAt a

/-- Global Perceus RC conservation for a store plus an owned expression result `tv`. -/
def RcBalancedWithResult (st : Store) (tv : TaggedVal) (h : Heap) : Prop :=
  ∀ a, Store.ptrCount a st + tv.ptrCount a = h.rcAt a

/-- No-dangling-pointer safety for a store plus an owned result `tv`: every referenced
    heap address is allocated and marked `live = true`. -/
def NoDanglingWithResult (st : Store) (tv : TaggedVal) (h : Heap) : Prop :=
  ∀ a, Store.ptrCount a st + tv.ptrCount a > 0 →
    ∃ o, h.get? a = some o ∧ o.live = true

/-- Perceus RC conservation + heap well-formedness directly implies no dangling pointers. -/
theorem rcBalancedWithResult_implies_noDangling {st : Store} {tv : TaggedVal} {h : Heap}
    (hwf : h.wf) (hbal : RcBalancedWithResult st tv h) :
    NoDanglingWithResult st tv h := by
  intro a hpos
  have heq := hbal a
  simp only [Heap.rcAt] at heq
  cases hget : h.get? a with
  | none =>
    rw [hget] at heq
    dsimp only at heq
    omega
  | some o =>
    rw [hget] at heq
    dsimp only at heq
    have ho := hwf a o hget
    exact ⟨o, rfl, ho.2.mpr (by omega)⟩

/-- Dropping a scope-bound tagged union variable on scope exit preserves `Heap.wf`
    and exact `RcBalanced`. -/
theorem scope_exit_drop_preserves_rc_balance
    {x : VarId} {tv : TaggedVal} {st : Store} {h h' : Heap}
    (hwf : h.wf) (hbal : RcBalanced ((x, .vTagged tv) :: st) h)
    (hdrop : dropTaggedVal h tv = some h') :
    h'.wf ∧ RcBalanced st h' := by
  have ⟨hwf', hrc⟩ := dropTaggedVal_wf_and_rcAt hwf hdrop
  refine ⟨hwf', fun a => ?_⟩
  have hb := hbal a
  have hr := hrc a
  simp only [Store.ptrCount, Val.ptrCount] at hb
  omega

/-! ============================================================================
    Part 3: Versioned Flow-Sensitive Typing Environment & Field/Preimage Narrowing
    ============================================================================ -/

/-- Variable type kind in `CheckEnv`: either a union tag set or a record container. -/
inductive VarTy where
  | union  (tags : TagSet) : VarTy
  | record : VarTy
  deriving DecidableEq, Repr

/-- Versioned variable entry modeling former `zed/selfhost/check/narrow_union.zed` CheckEnv entry fields (ty, ver, origSym, origVer; refactored in later passes). -/
structure VarEntry where
  ty      : VarTy
  ver     : Nat
  origVar : Option (VarId × Nat)
  deriving DecidableEq, Repr

/-- Version-pinned record field entry: valid only while the owning record variable
    remains at `baseVer`. Rebinding or updating the record bumps its version and
    automatically invalidates stale field narrowings. -/
structure FieldEntry where
  ty      : TagSet
  baseVer : Nat
  deriving DecidableEq, Repr

/-- Flow-sensitive checking environment with versioned variables, alias preimages,
    and version-pinned record fields. -/
structure CheckEnv where
  vars    : VarId → Option VarEntry
  fields  : VarId → FieldId → Option FieldEntry
  nextVer : Nat

/-- Empty checking environment. -/
def CheckEnv.empty : CheckEnv :=
  { vars := fun _ => none
    fields := fun _ _ => none
    nextVer := 1 }

/-- Look up the union tag set of variable `x` (`none` if unbound or a record container). -/
def envLookupVarUnion (env : CheckEnv) (x : VarId) : Option TagSet :=
  match env.vars x with
  | some ve =>
    match ve.ty with
    | .union s => some s
    | .record => none
  | none => none

/-- Look up the narrowed union tag set of record field `(r, f)`.
    Fail-closed: returns `none` if `r` is not a record or if `fe.baseVer ≠ ve.ver`
    (stale narrowing invalidated by rebinding or `with` update). -/
def envLookupField (env : CheckEnv) (r : VarId) (f : FieldId) : Option TagSet :=
  match env.vars r, env.fields r f with
  | some ve, some fe =>
    if ve.ty == .record && fe.baseVer == ve.ver then some fe.ty else none
  | _, _ => none

/-- Bind a union-typed variable `x` at fresh version `env.nextVer`. -/
def envBindUnionVar (env : CheckEnv) (x : VarId) (s : TagSet) : CheckEnv :=
  { vars := fun y => if y == x then some { ty := .union s, ver := env.nextVer, origVar := none } else env.vars y
    fields := env.fields
    nextVer := env.nextVer + 1 }

/-- Bind a record-typed variable `r` at fresh version `env.nextVer`. -/
def envBindRecordVar (env : CheckEnv) (r : VarId) : CheckEnv :=
  { vars := fun y => if y == r then some { ty := .record, ver := env.nextVer, origVar := none } else env.vars y
    fields := env.fields
    nextVer := env.nextVer + 1 }

/-- Bind an alias variable `x` tracking `orig`'s current version for sound preimage narrowing. -/
def envBindAlias (env : CheckEnv) (x orig : VarId) (s : TagSet) : CheckEnv :=
  let origRef := match env.vars orig with
    | some ove => some (orig, ove.ver)
    | none => none
  { vars := fun y => if y == x then some { ty := .union s, ver := env.nextVer, origVar := origRef } else env.vars y
    fields := env.fields
    nextVer := env.nextVer + 1 }

/-- Bind record field `(r, f)` to union tag set `s`, pinned to `r`'s current version. -/
def envBindField (env : CheckEnv) (r : VarId) (f : FieldId) (s : TagSet) : CheckEnv :=
  match env.vars r with
  | some ve =>
    if ve.ty == .record then
      { vars := env.vars
        fields := fun r' f' => if r' == r && f' == f then some { ty := s, baseVer := ve.ver } else env.fields r' f'
        nextVer := env.nextVer }
    else env
  | none => env

/-- Update record variable `r` after `r with { f = rhs : newTy }`:
    bumps `r`'s version to `env.nextVer`, replaces `(r, f)` with `newTy` at the new
    version, and re-pins unchanged valid fields of `r` to the new version. -/
def envWithFieldUpdate (env : CheckEnv) (r : VarId) (f : FieldId) (newTy : TagSet) : CheckEnv :=
  match env.vars r with
  | some ve =>
    if ve.ty == .record then
      let v' := env.nextVer
      { vars := fun y => if y == r then some { ty := .record, ver := v', origVar := none } else env.vars y
        fields := fun r' f' =>
          if r' == r then
            if f' == f then
              some { ty := newTy, baseVer := v' }
            else
              match env.fields r f' with
              | some fe => if fe.baseVer == ve.ver then some { ty := fe.ty, baseVer := v' } else none
              | none => none
          else
            env.fields r' f'
        nextVer := v' + 1 }
    else env
  | none => env

/-- Refine a single union-typed variable `x` in `env` by `mask` under polarity `pos`,
    leaving record variables, versions, `origVar`, and fields untouched. -/
def refineSingleVar (env : CheckEnv) (x : VarId) (mask : TagSet) (pos : Bool) : CheckEnv :=
  match env.vars x with
  | some ve =>
    match ve.ty with
    | .union cur =>
      { vars := fun y => if y == x then some { ve with ty := .union (refineTagSet cur mask pos) } else env.vars y
        fields := env.fields
        nextVer := env.nextVer }
    | .record => env
  | none => env

/-- Narrow variable `x` and (if unshadowed at matching version) its alias preimage `orig`
    by `mask` with branch polarity `pos` (`true` = intersection, `false` = difference). -/
def narrowVarAndPreimage (env : CheckEnv) (x : VarId) (mask : TagSet) (pos : Bool) : CheckEnv :=
  match env.vars x with
  | some ve =>
    match ve.ty with
    | .union _ =>
      let env1 := refineSingleVar env x mask pos
      match ve.origVar with
      | some (orig, ov) =>
        match env1.vars orig with
        | some ove => if ove.ver == ov then refineSingleVar env1 orig mask pos else env1
        | none => env1
      | none => env1
    | .record => env
  | none => env

/-- Narrow record field `(r, f)` by `mask` with branch polarity `pos`, preserving `baseVer`. -/
def narrowField (env : CheckEnv) (r : VarId) (f : FieldId) (mask : TagSet) (pos : Bool) : CheckEnv :=
  match env.vars r, env.fields r f with
  | some ve, some fe =>
    if ve.ty == .record && fe.baseVer == ve.ver then
      let nt := refineTagSet fe.ty mask pos
      { vars := env.vars
        fields := fun r' f' => if r' == r && f' == f then some { ty := nt, baseVer := ve.ver } else env.fields r' f'
        nextVer := env.nextVer }
    else env
  | _, _ => env

/-- Semantic agreement invariant between a flow-sensitive `CheckEnv` and a runtime `Store`:
    1. Every union-typed variable holds a `vTagged tv` with `tv.tag ∈ s`.
    2. Every record-typed variable holds a `vRecord fs`.
    3. Every unshadowed alias (`ove.ver = ov`) holds the exact same runtime value as `orig`.
    4. Every version-valid field entry `(r, f) : s` holds a `TaggedVal` with `tv.tag ∈ s`.
    5. Every variable's version and recorded `origVar` version are strictly below `env.nextVer`. -/
structure EnvAgrees (env : CheckEnv) (st : Store) : Prop where
  var_union_ok :
    ∀ x ve s, env.vars x = some ve → ve.ty = .union s →
      ∃ tv, storeGet st x = some (.vTagged tv) ∧ tv.tag ∈ s
  var_record_ok :
    ∀ x ve, env.vars x = some ve → ve.ty = .record →
      ∃ fs, storeGet st x = some (.vRecord fs)
  alias_preimage_ok :
    ∀ x ve orig ov ove,
      env.vars x = some ve →
      ve.origVar = some (orig, ov) →
      env.vars orig = some ove →
      ove.ver = ov →
      storeGet st orig = storeGet st x
  field_ok :
    ∀ r f s, envLookupField env r f = some s →
      ∃ fs tv, storeGet st r = some (.vRecord fs) ∧ fieldsGet fs f = some tv ∧ tv.tag ∈ s
  ver_lt :
    ∀ x ve, env.vars x = some ve → ve.ver < env.nextVer
  orig_ver_lt :
    ∀ x ve orig ov, env.vars x = some ve → ve.origVar = some (orig, ov) → ov < env.nextVer

/-- Single-variable refinement preserves `EnvAgrees` when `st[x] = vTagged tv`
    satisfies `memTag tv.tag mask = pos`. -/
theorem refineSingleVar_preserves_envAgrees
    {env : CheckEnv} {st : Store} {x : VarId} {tv : TaggedVal} {mask : TagSet} {pos : Bool}
    (hag : EnvAgrees env st)
    (hget : storeGet st x = some (.vTagged tv))
    (hmatch : memTag tv.tag mask = pos) :
    EnvAgrees (refineSingleVar env x mask pos) st := by
  unfold refineSingleVar
  cases hx : env.vars x with
  | none => exact hag
  | some vx =>
    dsimp only
    cases hvx : vx.ty with
    | record => exact hag
    | union cur =>
      dsimp only
      have ⟨tvx, hgetx, htagx⟩ := hag.var_union_ok x vx cur hx hvx
      rw [hget] at hgetx; cases hgetx
      have hmem_ref : tv.tag ∈ refineTagSet cur mask pos := by
        cases pos with
        | true => exact mem_refineTagSet_true htagx ((memTag_eq_true_iff tv.tag mask).mp hmatch)
        | false => exact mem_refineTagSet_false htagx ((memTag_eq_false_iff tv.tag mask).mp hmatch)
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro y ve s hy hty
        dsimp only at hy
        by_cases hyx : y = x
        · subst hyx
          simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hy
          subst hy; cases hty
          exact ⟨tv, hget, hmem_ref⟩
        · have hne : (y == x) = false := by simp [hyx]
          simp only [hne, Bool.false_eq_true, ↓reduceIte] at hy
          exact hag.var_union_ok y ve s hy hty
      · intro y ve hy hrec
        dsimp only at hy
        by_cases hyx : y = x
        · subst hyx
          simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hy
          subst hy; cases hrec
        · have hne : (y == x) = false := by simp [hyx]
          simp only [hne, Bool.false_eq_true, ↓reduceIte] at hy
          exact hag.var_record_ok y ve hy hrec
      · intro y ve orig ov ove hy horig hove hveq
        dsimp only at hy hove
        have hy_orig : ∃ vy, env.vars y = some vy ∧ vy.origVar = ve.origVar := by
          by_cases hyx : y = x
          · subst hyx
            simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hy
            subst hy; exact ⟨vx, hx, rfl⟩
          · have hne : (y == x) = false := by simp [hyx]
            simp only [hne, Bool.false_eq_true, ↓reduceIte] at hy
            exact ⟨ve, hy, rfl⟩
        have ho_orig : ∃ vo, env.vars orig = some vo ∧ vo.ver = ove.ver := by
          by_cases hox : orig = x
          · subst hox
            simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hove
            subst hove; exact ⟨vx, hx, rfl⟩
          · have hne : (orig == x) = false := by simp [hox]
            simp only [hne, Bool.false_eq_true, ↓reduceIte] at hove
            exact ⟨ove, hove, rfl⟩
        rcases hy_orig with ⟨vy, hvy, hvyo⟩
        rcases ho_orig with ⟨vo, hvo, hvov⟩
        exact hag.alias_preimage_ok y vy orig ov vo hvy (hvyo.trans horig) hvo (hvov.trans hveq)
      · intro r f s hf
        unfold envLookupField at hf
        dsimp only at hf
        by_cases hrx : r = x
        · subst hrx
          simp only [beq_self_eq_true, ↓reduceIte] at hf
          cases hfr : env.fields r f with
          | none => rw [hfr] at hf; cases hf
          | some fe => rw [hfr] at hf; simp at hf
        · have hne : (r == x) = false := by simp [hrx]
          simp only [hne, Bool.false_eq_true, ↓reduceIte] at hf
          exact hag.field_ok r f s hf
      · intro y ve hy
        dsimp only at hy ⊢
        by_cases hyx : y = x
        · subst hyx
          simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hy
          subst hy; exact hag.ver_lt y vx hx
        · have hne : (y == x) = false := by simp [hyx]
          simp only [hne, Bool.false_eq_true, ↓reduceIte] at hy
          exact hag.ver_lt y ve hy
      · intro y ve orig ov hy horig
        dsimp only at hy ⊢
        by_cases hyx : y = x
        · subst hyx
          simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hy
          subst hy; exact hag.orig_ver_lt y vx orig ov hx horig
        · have hne : (y == x) = false := by simp [hyx]
          simp only [hne, Bool.false_eq_true, ↓reduceIte] at hy
          exact hag.orig_ver_lt y ve orig ov hy horig

/-- Soundness of `narrowVarAndPreimage`: if `st[x] = vTagged tv` satisfies `memTag tv.tag mask = pos`,
    then narrowing `x` and its unshadowed alias preimage preserves `EnvAgrees`. -/
theorem narrowVarAndPreimage_preserves_envAgrees
    {env : CheckEnv} {st : Store} {x : VarId} {tv : TaggedVal} {mask : TagSet} {pos : Bool}
    (hag : EnvAgrees env st)
    (hget : storeGet st x = some (.vTagged tv))
    (hmatch : memTag tv.tag mask = pos) :
    EnvAgrees (narrowVarAndPreimage env x mask pos) st := by
  unfold narrowVarAndPreimage
  cases hx : env.vars x with
  | none => exact hag
  | some vx =>
    dsimp only
    cases hvx : vx.ty with
    | record => exact hag
    | union cur =>
      dsimp only
      have hag1 : EnvAgrees (refineSingleVar env x mask pos) st :=
        refineSingleVar_preserves_envAgrees hag hget hmatch
      cases horig : vx.origVar with
      | none => exact hag1
      | some p =>
        rcases p with ⟨orig, ov⟩
        dsimp only
        cases hvo : (refineSingleVar env x mask pos).vars orig with
        | none => exact hag1
        | some ove =>
          dsimp only
          by_cases hov : (ove.ver == ov) = true
          · simp only [hov, ↓reduceIte]
            have hx1 : (refineSingleVar env x mask pos).vars x =
                some { vx with ty := .union (refineTagSet cur mask pos) } := by
              simp [refineSingleVar, hx, hvx]
            have hpre := hag1.alias_preimage_ok x { vx with ty := .union (refineTagSet cur mask pos) }
              orig ov ove hx1 horig hvo (beq_iff_eq.mp hov)
            exact refineSingleVar_preserves_envAgrees hag1 (hpre.trans hget) hmatch
          · simp only [hov, Bool.false_eq_true, ↓reduceIte]
            exact hag1

/-- Soundness of `narrowField`: if `st[r]` is a record whose field `f` holds `tv`
    satisfying `memTag tv.tag mask = pos`, then `narrowField env r f mask pos`
    preserves `EnvAgrees`. -/
theorem narrowField_preserves_envAgrees
    {env : CheckEnv} {st : Store} {r : VarId} {f : FieldId}
    {fs : List (FieldId × TaggedVal)} {tv : TaggedVal} {mask : TagSet} {pos : Bool}
    (hag : EnvAgrees env st)
    (hgetr : storeGet st r = some (.vRecord fs))
    (hgetf : fieldsGet fs f = some tv)
    (hmatch : memTag tv.tag mask = pos) :
    EnvAgrees (narrowField env r f mask pos) st := by
  unfold narrowField
  cases hr : env.vars r with
  | none => exact hag
  | some ve =>
    cases hf : env.fields r f with
    | none => exact hag
    | some fe =>
      dsimp only
      cases hcond : (ve.ty == .record && fe.baseVer == ve.ver) with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact hag
      | true =>
        simp only [↓reduceIte]
        have hflookup : envLookupField env r f = some fe.ty := by
          simp [envLookupField, hr, hf, hcond]
        have ⟨fs₀, tv₀, hgetr₀, hgetf₀, htag₀⟩ := hag.field_ok r f fe.ty hflookup
        rw [hgetr] at hgetr₀; cases hgetr₀
        rw [hgetf] at hgetf₀; cases hgetf₀
        refine ⟨hag.var_union_ok, hag.var_record_ok, hag.alias_preimage_ok, ?_, hag.ver_lt, hag.orig_ver_lt⟩
        intro r' f' s' hlook'
        unfold envLookupField at hlook'
        dsimp only at hlook'
        by_cases hrf : (r' == r && f' == f) = true
        · simp only [hrf, ↓reduceIte] at hlook'
          simp only [Bool.and_eq_true, beq_iff_eq] at hrf
          rcases hrf with ⟨hr_eq, hf_eq⟩
          subst hr_eq; subst hf_eq
          rw [hr] at hlook'
          dsimp only at hlook'
          simp only [Bool.and_eq_true, beq_iff_eq] at hcond
          rcases hcond with ⟨hrec, _⟩
          simp only [hrec, beq_self_eq_true, Bool.and_self, ↓reduceIte, Option.some.injEq] at hlook'
          subst hlook'
          refine ⟨fs, tv, hgetr, hgetf, ?_⟩
          cases pos with
          | true => exact mem_refineTagSet_true htag₀ ((memTag_eq_true_iff tv.tag mask).mp hmatch)
          | false => exact mem_refineTagSet_false htag₀ ((memTag_eq_false_iff tv.tag mask).mp hmatch)
        · simp only [hrf, Bool.false_eq_true, ↓reduceIte] at hlook'
          exact hag.field_ok r' f' s' hlook'

/-- `envBindAlias` preserves `EnvAgrees` when pushing `(x, .vTagged tv)` onto `st`
    where `st[orig] = some (.vTagged tv)` and `tv.tag ∈ s`. -/
theorem envBindAlias_preserves_envAgrees
    {env : CheckEnv} {st : Store} {x orig : VarId} {tv : TaggedVal} {s : TagSet}
    (hag : EnvAgrees env st)
    (hgeto : storeGet st orig = some (.vTagged tv))
    (htag : tv.tag ∈ s) :
    EnvAgrees (envBindAlias env x orig s) ((x, .vTagged tv) :: st) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- var_union_ok
    intro y ve sy hy hty
    simp only [envBindAlias] at hy
    by_cases hyx : y = x
    · subst hyx
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hy
      subst hy; cases hty
      exact ⟨tv, by simp [storeGet], htag⟩
    · have hne : (y == x) = false := by simp [hyx]
      simp only [hne, Bool.false_eq_true, ↓reduceIte] at hy
      have ⟨tvy, hgy, htyy⟩ := hag.var_union_ok y ve sy hy hty
      have hnex : (x == y) = false := by simp [Ne.symm hyx]
      exact ⟨tvy, by simp [storeGet, hnex, hgy], htyy⟩
  · -- var_record_ok
    intro y ve hy hty
    simp only [envBindAlias] at hy
    by_cases hyx : y = x
    · subst hyx
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hy
      subst hy; cases hty
    · have hne : (y == x) = false := by simp [hyx]
      simp only [hne, Bool.false_eq_true, ↓reduceIte] at hy
      have ⟨fs, hgy⟩ := hag.var_record_ok y ve hy hty
      have hnex : (x == y) = false := by simp [Ne.symm hyx]
      exact ⟨fs, by simp [storeGet, hnex, hgy]⟩
  · -- alias_preimage_ok
    intro y ve o ov ove hy horig hove hveq
    simp only [envBindAlias] at hy hove
    by_cases hyx : y = x
    · subst hyx
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hy
      subst hy
      dsimp only at horig
      cases ho_env : env.vars orig with
      | none => rw [ho_env] at horig; cases horig
      | some oorig =>
        rw [ho_env] at horig
        cases horig
        have hlt := hag.ver_lt orig oorig ho_env
        by_cases hox : orig = y
        · subst hox
          simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hove
          subst hove
          dsimp only at hveq
          omega
        · have hnex : (y == orig) = false := by simp [Ne.symm hox]
          simp [storeGet, hnex, hgeto]
    · have hne : (y == x) = false := by simp [hyx]
      simp only [hne, Bool.false_eq_true, ↓reduceIte] at hy
      by_cases hox : o = x
      · subst hox
        simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hove
        subst hove
        dsimp only at hveq
        have hlt := hag.orig_ver_lt y ve o ov hy horig
        omega
      · have hneo : (o == x) = false := by simp [hox]
        simp only [hneo, Bool.false_eq_true, ↓reduceIte] at hove
        have hpre := hag.alias_preimage_ok y ve o ov ove hy horig hove hveq
        have hnex_o : (x == o) = false := by simp [Ne.symm hox]
        have hnex_y : (x == y) = false := by simp [Ne.symm hyx]
        simp [storeGet, hnex_o, hnex_y, hpre]
  · -- field_ok
    intro r f sf hf
    unfold envLookupField at hf
    simp only [envBindAlias] at hf
    by_cases hrx : r = x
    · subst hrx
      simp only [beq_self_eq_true, ↓reduceIte] at hf
      cases hfr : env.fields r f with
      | none => rw [hfr] at hf; cases hf
      | some fe => rw [hfr] at hf; simp at hf
    · have hne : (r == x) = false := by simp [hrx]
      simp only [hne, Bool.false_eq_true, ↓reduceIte] at hf
      have ⟨fs, tvf, hgr, hgf, htf⟩ := hag.field_ok r f sf hf
      have hnex : (x == r) = false := by simp [Ne.symm hrx]
      exact ⟨fs, tvf, by simp [storeGet, hnex, hgr], hgf, htf⟩
  · -- ver_lt
    intro y ve hy
    simp only [envBindAlias] at hy ⊢
    by_cases hyx : y = x
    · subst hyx
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hy
      subst hy; dsimp; omega
    · have hne : (y == x) = false := by simp [hyx]
      simp only [hne, Bool.false_eq_true, ↓reduceIte] at hy
      have hlt := hag.ver_lt y ve hy
      omega
  · -- orig_ver_lt
    intro y ve o ov hy horig
    simp only [envBindAlias] at hy ⊢
    by_cases hyx : y = x
    · subst hyx
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hy
      subst hy; dsimp only at horig
      cases ho_env : env.vars orig with
      | none => rw [ho_env] at horig; cases horig
      | some oorig =>
        rw [ho_env] at horig; cases horig
        have hlt := hag.ver_lt orig oorig ho_env
        omega
    · have hne : (y == x) = false := by simp [hyx]
      simp only [hne, Bool.false_eq_true, ↓reduceIte] at hy
      have hlt := hag.orig_ver_lt y ve o ov hy horig
      omega

/-- `envWithFieldUpdate` preserves `EnvAgrees` across `r with { f = nv }` when
    `nv.tag ∈ newTy`, `r` is a record in `env`, and `st'` is the updated store. -/
theorem envWithFieldUpdate_preserves_envAgrees
    {env : CheckEnv} {st st' : Store} {r : VarId} {f : FieldId}
    {fs fs' : List (FieldId × TaggedVal)} {nv oldV : TaggedVal} {newTy : TagSet}
    (hag : EnvAgrees env st)
    (hr_rec : ∃ ve, env.vars r = some ve ∧ ve.ty = .record)
    (hfu : fieldsUpdate fs f nv = some (fs', oldV))
    (hsu : storeUpdate st r (.vRecord fs') = some (st', .vRecord fs))
    (htag : nv.tag ∈ newTy) :
    EnvAgrees (envWithFieldUpdate env r f newTy) st' := by
  rcases hr_rec with ⟨ve, hvr, hrec⟩
  have hdef : envWithFieldUpdate env r f newTy =
      { vars := fun y => if y == r then some { ty := .record, ver := env.nextVer, origVar := none } else env.vars y
        fields := fun r' f' =>
          if r' == r then
            if f' == f then
              some { ty := newTy, baseVer := env.nextVer }
            else
              match env.fields r f' with
              | some fe => if fe.baseVer == ve.ver then some { ty := fe.ty, baseVer := env.nextVer } else none
              | none => none
          else
            env.fields r' f'
        nextVer := env.nextVer + 1 } := by
    simp [envWithFieldUpdate, hvr, hrec]
  rw [hdef]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- var_union_ok
    intro y vey sy hy hty
    dsimp only at hy
    by_cases hyr : y = r
    · subst hyr
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hy
      subst hy; cases hty
    · have hne : (y == r) = false := by simp [hyr]
      simp only [hne, Bool.false_eq_true, ↓reduceIte] at hy
      have ⟨tvy, hgy, htyy⟩ := hag.var_union_ok y vey sy hy hty
      exact ⟨tvy, (storeGet_of_storeUpdate_other hyr hsu).trans hgy, htyy⟩
  · -- var_record_ok
    intro y vey hy hty
    dsimp only at hy
    by_cases hyr : y = r
    · subst hyr
      exact ⟨fs', storeGet_of_storeUpdate_same hsu⟩
    · have hne : (y == r) = false := by simp [hyr]
      simp only [hne, Bool.false_eq_true, ↓reduceIte] at hy
      have ⟨fsy, hgy⟩ := hag.var_record_ok y vey hy hty
      exact ⟨fsy, (storeGet_of_storeUpdate_other hyr hsu).trans hgy⟩
  · -- alias_preimage_ok
    intro y vey o ov ove hy horig hove hveq
    dsimp only at hy hove
    by_cases hyr : y = r
    · subst hyr
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hy
      subst hy; cases horig
    · have hne : (y == r) = false := by simp [hyr]
      simp only [hne, Bool.false_eq_true, ↓reduceIte] at hy
      by_cases hor : o = r
      · subst hor
        simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hove
        subst hove; dsimp only at hveq
        have hlt := hag.orig_ver_lt y vey o ov hy horig
        omega
      · have hneo : (o == r) = false := by simp [hor]
        simp only [hneo, Bool.false_eq_true, ↓reduceIte] at hove
        rw [storeGet_of_storeUpdate_other hor hsu, storeGet_of_storeUpdate_other hyr hsu]
        exact hag.alias_preimage_ok y vey o ov ove hy horig hove hveq
  · -- field_ok
    intro r' f' sf hf
    unfold envLookupField at hf
    dsimp only at hf
    by_cases hrr : r' = r
    · subst hrr
      simp only [beq_self_eq_true, ↓reduceIte] at hf
      by_cases hff : f' = f
      · subst hff
        simp only [beq_self_eq_true, ↓reduceIte, Bool.and_self, Option.some.injEq] at hf
        subst hf
        exact ⟨fs', nv, storeGet_of_storeUpdate_same hsu, fieldsGet_of_fieldsUpdate_same hfu, htag⟩
      · have hne : (f' == f) = false := by simp [hff]
        simp only [hne, Bool.false_eq_true, ↓reduceIte] at hf
        cases hfe : env.fields r' f' with
        | none => rw [hfe] at hf; cases hf
        | some fe =>
          rw [hfe] at hf; dsimp only at hf
          cases hbv : (fe.baseVer == ve.ver) with
          | false => rw [hbv] at hf; simp at hf
          | true =>
            rw [hbv] at hf
            simp only [↓reduceIte, beq_self_eq_true, Bool.and_self, Option.some.injEq] at hf
            subst hf
            have hflook : envLookupField env r' f' = some fe.ty := by
              simp [envLookupField, hvr, hrec, hfe, hbv]
            have ⟨fs₀, tv₀, hgr₀, hgf₀, htag₀⟩ := hag.field_ok r' f' fe.ty hflook
            have hst_r := storeGet_eq_oldV_of_storeUpdate hsu
            rw [hst_r] at hgr₀; cases hgr₀
            exact ⟨fs', tv₀, storeGet_of_storeUpdate_same hsu,
                   (fieldsGet_of_fieldsUpdate_other hff hfu).trans hgf₀, htag₀⟩
    · have hne : (r' == r) = false := by simp [hrr]
      simp only [hne, Bool.false_eq_true, ↓reduceIte] at hf
      have ⟨fs₀, tv₀, hgr₀, hgf₀, htag₀⟩ := hag.field_ok r' f' sf hf
      exact ⟨fs₀, tv₀, (storeGet_of_storeUpdate_other hrr hsu).trans hgr₀, hgf₀, htag₀⟩
  · -- ver_lt
    intro y vey hy
    dsimp only at hy ⊢
    by_cases hyr : y = r
    · subst hyr
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hy
      subst hy; dsimp; omega
    · have hne : (y == r) = false := by simp [hyr]
      simp only [hne, Bool.false_eq_true, ↓reduceIte] at hy
      have hlt := hag.ver_lt y vey hy
      omega
  · -- orig_ver_lt
    intro y vey o ov hy horig
    dsimp only at hy ⊢
    by_cases hyr : y = r
    · subst hyr
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hy
      subst hy; cases horig
    · have hne : (y == r) = false := by simp [hyr]
      simp only [hne, Bool.false_eq_true, ↓reduceIte] at hy
      have hlt := hag.orig_ver_lt y vey o ov hy horig
      omega

/-! ============================================================================
    Part 4: Expression AST, Flow-Sensitive Bidirectional Checker & Fail-Closed Ascription
    ============================================================================ -/

/-- Narrowing target: either a lexical variable `x` or a record field path `st.err`. -/
inductive Target where
  | var   (x : VarId) : Target
  | field (r : VarId) (f : FieldId) : Target
  deriving DecidableEq, Repr

/-- Flow-sensitive boolean guard condition supporting `is`, `!`, `&&`, and `||`. -/
inductive Cond where
  | isType (tgt : Target) (ty : TyExpr) : Cond
  | cNot   (c : Cond) : Cond
  | cAnd   (c₁ c₂ : Cond) : Cond
  | cOr    (c₁ c₂ : Cond) : Cond
  deriving DecidableEq, Repr

/-- Core expression language modeling tagged union values, field projection (`st.err`),
    flow-sensitive narrowing (`if st.err is SubUnion { ... } else { ... }`),
    alias bindings, record `with` field updates, and fail-closed type ascriptions. -/
inductive Expr where
  | eTag       (t : TagId) : Expr
  | eVar       (x : VarId) : Expr
  | eField     (r : VarId) (f : FieldId) : Expr
  | eIf        (cond : Cond) (thenE elseE : Expr) : Expr
  | eLetAlias  (x orig : VarId) (body : Expr) : Expr
  | eWithField (r : VarId) (f : FieldId) (rhs body : Expr) : Expr
  | eAscribe   (e : Expr) (expected : TyExpr) : Expr
  deriving DecidableEq, Repr

/-- Narrow a `Target` (`var` or `field`) by `mask` under branch polarity `pos`. -/
def narrowTarget (env : CheckEnv) (tgt : Target) (mask : TagSet) (pos : Bool) : CheckEnv :=
  match tgt with
  | .var x => narrowVarAndPreimage env x mask pos
  | .field r f => narrowField env r f mask pos

/-- Flow-sensitive condition narrowing with fail-closed recursive `type` alias expansion.
    Returns `none` if any `is TyExpr` test references a cyclic or undefined alias. -/
def narrowCond (aenv : AliasEnv) (fuel : Nat) (env : CheckEnv) : Cond → Bool → Option CheckEnv
  | .isType tgt ty, pos =>
    match expandAlias aenv [] fuel ty with
    | none => none
    | some mask => some (narrowTarget env tgt mask pos)
  | .cNot c, pos =>
    narrowCond aenv fuel env c (!pos)
  | .cAnd c₁ c₂, true =>
    match narrowCond aenv fuel env c₁ true with
    | none => none
    | some env₁ => narrowCond aenv fuel env₁ c₂ true
  | .cAnd c₁ c₂, false =>
    match narrowCond aenv fuel env c₁ false, narrowCond aenv fuel env c₂ false with
    | some _, some _ => some env
    | _, _ => none
  | .cOr c₁ c₂, false =>
    match narrowCond aenv fuel env c₁ false with
    | none => none
    | some env₁ => narrowCond aenv fuel env₁ c₂ false
  | .cOr c₁ c₂, true =>
    match narrowCond aenv fuel env c₁ true, narrowCond aenv fuel env c₂ true with
    | some _, some _ => some env
    | _, _ => none

/-- Fail-closed bidirectional expression type checker with recursive union alias
    expansion and flow-sensitive field/preimage narrowing. -/
def checkExpr (aenv : AliasEnv) (fuel : Nat) (env : CheckEnv) : Expr → Option TagSet
  | .eTag t => some [t]
  | .eVar x => envLookupVarUnion env x
  | .eField r f => envLookupField env r f
  | .eIf cond thenE elseE =>
    match narrowCond aenv fuel env cond true, narrowCond aenv fuel env cond false with
    | some envT, some envF =>
      match checkExpr aenv fuel envT thenE, checkExpr aenv fuel envF elseE with
      | some tyT, some tyF => some (unionSet tyT tyF)
      | _, _ => none
    | _, _ => none
  | .eLetAlias x orig body =>
    match envLookupVarUnion env orig with
    | none => none
    | some origTy => checkExpr aenv fuel (envBindAlias env x orig origTy) body
  | .eWithField r f rhs body =>
    match env.vars r with
    | some ve =>
      if ve.ty == .record then
        match checkExpr aenv fuel env rhs with
        | none => none
        | some rhsTy => checkExpr aenv fuel (envWithFieldUpdate env r f rhsTy) body
      else none
    | none => none
  | .eAscribe e expected =>
    match expandAlias aenv [] fuel expected, checkExpr aenv fuel env e with
    | some expSet, some actual =>
      if subsetBool actual expSet then some expSet else none
    | _, _ => none

/-- Valid subset ascription always passes when `expected` expands cleanly and
    `actual ⊆ expSet`. -/
theorem ascribe_valid_subset_passes
    {aenv : AliasEnv} {fuel : Nat} {env : CheckEnv} {e : Expr} {expected : TyExpr}
    {actual expSet : TagSet}
    (hexp : expandAlias aenv [] fuel expected = some expSet)
    (hchk : checkExpr aenv fuel env e = some actual)
    (hsub : subsetSet actual expSet) :
    checkExpr aenv fuel env (.eAscribe e expected) = some expSet := by
  simp only [checkExpr, hexp, hchk]
  have hb : subsetBool actual expSet = true := (subsetBool_eq_true_iff actual expSet).mpr hsub
  simp [hb]

/-- Fail-closed superset rejection: if `actual` contains even a single tag `t ∉ expSet`,
    then `e : expected` is unconditionally rejected (`none`). -/
theorem ascribe_unnarrowed_superset_rejected_fail_closed
    {aenv : AliasEnv} {fuel : Nat} {env : CheckEnv} {e : Expr} {expected : TyExpr}
    {actual expSet : TagSet} {extraTag : TagId}
    (hexp : expandAlias aenv [] fuel expected = some expSet)
    (hchk : checkExpr aenv fuel env e = some actual)
    (hin : extraTag ∈ actual)
    (hout : extraTag ∉ expSet) :
    checkExpr aenv fuel env (.eAscribe e expected) = none := by
  simp only [checkExpr, hexp, hchk]
  have hnsub : ¬ subsetSet actual expSet := fun h => hout (h extraTag hin)
  have hb : subsetBool actual expSet = false := (subsetBool_eq_false_iff actual expSet).mpr hnsub
  simp [hb]

/-- Fail-closed cyclic/undefined alias rejection in ascriptions. -/
theorem ascribe_cyclic_alias_rejected_fail_closed
    {aenv : AliasEnv} {fuel : Nat} {env : CheckEnv} {e : Expr} {expected : TyExpr}
    (hfail : expandAlias aenv [] fuel expected = none) :
    checkExpr aenv fuel env (.eAscribe e expected) = none := by
  simp [checkExpr, hfail]

/-! ============================================================================
    Part 5: Inductive Operational Semantics, Type Soundness & Perceus RC Conservation
    ============================================================================ -/

/-- Runtime evaluation of a narrowing target (`var` or `field`) in store `st`. -/
def evalTarget (st : Store) : Target → Option TaggedVal
  | .var x =>
    match storeGet st x with
    | some (.vTagged tv) => some tv
    | _ => none
  | .field r f =>
    match storeGet st r with
    | some (.vRecord fs) => fieldsGet fs f
    | _ => none

/-- Runtime evaluation of a boolean guard condition `Cond` in store `st`. -/
def evalCond (aenv : AliasEnv) (fuel : Nat) (st : Store) : Cond → Option Bool
  | .isType tgt ty =>
    match expandAlias aenv [] fuel ty, evalTarget st tgt with
    | some mask, some tv => some (memTag tv.tag mask)
    | _, _ => none
  | .cNot c =>
    match evalCond aenv fuel st c with
    | some b => some (!b)
    | none => none
  | .cAnd c₁ c₂ =>
    match evalCond aenv fuel st c₁, evalCond aenv fuel st c₂ with
    | some b₁, some b₂ => some (b₁ && b₂)
    | _, _ => none
  | .cOr c₁ c₂ =>
    match evalCond aenv fuel st c₁, evalCond aenv fuel st c₂ with
    | some b₁, some b₂ => some (b₁ || b₂)
    | _, _ => none

/-- Soundness of `narrowCond`: whenever `EnvAgrees env st`, `narrowCond` succeeds with
    `env'`, and `evalCond` evaluates to the branch polarity `pos`, `EnvAgrees env' st` holds. -/
theorem narrowCond_sound
    {aenv : AliasEnv} {fuel : Nat} {env env' : CheckEnv} {st : Store}
    {c : Cond} {pos : Bool}
    (hag : EnvAgrees env st)
    (hnar : narrowCond aenv fuel env c pos = some env')
    (heval : evalCond aenv fuel st c = some pos) :
    EnvAgrees env' st := by
  induction c generalizing env env' pos with
  | isType tgt ty =>
    simp only [narrowCond] at hnar
    simp only [evalCond] at heval
    cases hexp : expandAlias aenv [] fuel ty with
    | none => rw [hexp] at hnar; cases hnar
    | some mask =>
      rw [hexp] at hnar heval
      cases hnar
      cases htgt : evalTarget st tgt with
      | none => rw [htgt] at heval; cases heval
      | some tv =>
        rw [htgt] at heval
        simp only [Option.some.injEq] at heval
        cases tgt with
        | var x =>
          simp only [evalTarget] at htgt
          cases hst : storeGet st x with
          | none => rw [hst] at htgt; cases htgt
          | some v =>
            rw [hst] at htgt
            cases v with
            | vRecord _ => cases htgt
            | vTagged tvx =>
              cases htgt
              exact narrowVarAndPreimage_preserves_envAgrees hag hst heval
        | field r f =>
          simp only [evalTarget] at htgt
          cases hst : storeGet st r with
          | none => rw [hst] at htgt; cases htgt
          | some v =>
            rw [hst] at htgt
            cases v with
            | vTagged _ => cases htgt
            | vRecord fs =>
              exact narrowField_preserves_envAgrees hag hst htgt heval
  | cNot c ih =>
    simp only [narrowCond] at hnar
    simp only [evalCond] at heval
    cases hc : evalCond aenv fuel st c with
    | none => rw [hc] at heval; cases heval
    | some b =>
      rw [hc] at heval
      simp only [Option.some.injEq] at heval
      have hb : b = !pos := by
        cases b <;> cases pos <;> simp_all
      rw [hb] at hc
      exact ih hag hnar hc
  | cAnd c₁ c₂ ih₁ ih₂ =>
    cases pos with
    | true =>
      simp only [narrowCond] at hnar
      simp only [evalCond] at heval
      cases hn₁ : narrowCond aenv fuel env c₁ true with
      | none => rw [hn₁] at hnar; cases hnar
      | some env₁ =>
        rw [hn₁] at hnar
        cases he₁ : evalCond aenv fuel st c₁ with
        | none => rw [he₁] at heval; cases heval
        | some b₁ =>
          cases he₂ : evalCond aenv fuel st c₂ with
          | none => rw [he₁, he₂] at heval; cases heval
          | some b₂ =>
            rw [he₁, he₂] at heval
            simp only [Option.some.injEq, Bool.and_eq_true] at heval
            rcases heval with ⟨hb₁, hb₂⟩
            rw [hb₁] at he₁
            rw [hb₂] at he₂
            have hag₁ := ih₁ hag hn₁ he₁
            exact ih₂ hag₁ hnar he₂
    | false =>
      simp only [narrowCond] at hnar
      cases hn₁ : narrowCond aenv fuel env c₁ false with
      | none => rw [hn₁] at hnar; cases hnar
      | some _ =>
        cases hn₂ : narrowCond aenv fuel env c₂ false with
        | none => rw [hn₁, hn₂] at hnar; cases hnar
        | some _ =>
          rw [hn₁, hn₂] at hnar
          cases hnar
          exact hag
  | cOr c₁ c₂ ih₁ ih₂ =>
    cases pos with
    | false =>
      simp only [narrowCond] at hnar
      simp only [evalCond] at heval
      cases hn₁ : narrowCond aenv fuel env c₁ false with
      | none => rw [hn₁] at hnar; cases hnar
      | some env₁ =>
        rw [hn₁] at hnar
        cases he₁ : evalCond aenv fuel st c₁ with
        | none => rw [he₁] at heval; cases heval
        | some b₁ =>
          cases he₂ : evalCond aenv fuel st c₂ with
          | none => rw [he₁, he₂] at heval; cases heval
          | some b₂ =>
            rw [he₁, he₂] at heval
            simp only [Option.some.injEq, Bool.or_eq_false_iff] at heval
            rcases heval with ⟨hb₁, hb₂⟩
            rw [hb₁] at he₁
            rw [hb₂] at he₂
            have hag₁ := ih₁ hag hn₁ he₁
            exact ih₂ hag₁ hnar he₂
    | true =>
      simp only [narrowCond] at hnar
      cases hn₁ : narrowCond aenv fuel env c₁ true with
      | none => rw [hn₁] at hnar; cases hnar
      | some _ =>
        cases hn₂ : narrowCond aenv fuel env c₂ true with
        | none => rw [hn₁, hn₂] at hnar; cases hnar
        | some _ =>
          rw [hn₁, hn₂] at hnar
          cases hnar
          exact hag

/-- Inductive big-step operational semantics with exact Perceus RC `dup`/`drop`
    bookkeeping on every variable read, field projection, alias binding, and
    record `with` field update. -/
inductive EvalStep (aenv : AliasEnv) (fuel : Nat) :
    Store → Heap → Expr → TaggedVal → Store → Heap → Prop where
  | eval_tag (st : Store) (h : Heap) (t : TagId) :
      EvalStep aenv fuel st h (.eTag t) { tag := t, payload := none } st h
  | eval_var {st : Store} {h h' : Heap} {x : VarId} {tv : TaggedVal} :
      storeGet st x = some (.vTagged tv) →
      dupTaggedVal h tv = some h' →
      EvalStep aenv fuel st h (.eVar x) tv st h'
  | eval_field {st : Store} {h h' : Heap} {r : VarId} {f : FieldId}
      {fs : List (FieldId × TaggedVal)} {tv : TaggedVal} :
      storeGet st r = some (.vRecord fs) →
      fieldsGet fs f = some tv →
      dupTaggedVal h tv = some h' →
      EvalStep aenv fuel st h (.eField r f) tv st h'
  | eval_if_true {st st' : Store} {h h' : Heap} {cond : Cond}
      {thenE elseE : Expr} {tv : TaggedVal} :
      evalCond aenv fuel st cond = some true →
      EvalStep aenv fuel st h thenE tv st' h' →
      EvalStep aenv fuel st h (.eIf cond thenE elseE) tv st' h'
  | eval_if_false {st st' : Store} {h h' : Heap} {cond : Cond}
      {thenE elseE : Expr} {tv : TaggedVal} :
      evalCond aenv fuel st cond = some false →
      EvalStep aenv fuel st h elseE tv st' h' →
      EvalStep aenv fuel st h (.eIf cond thenE elseE) tv st' h'
  | eval_let_alias {st st' : Store} {h h₁ h₂ : Heap} {x orig : VarId}
      {body : Expr} {tv₀ res : TaggedVal} :
      storeGet st orig = some (.vTagged tv₀) →
      dupTaggedVal h tv₀ = some h₁ →
      EvalStep aenv fuel ((x, .vTagged tv₀) :: st) h₁ body res st' h₂ →
      EvalStep aenv fuel st h (.eLetAlias x orig body) res st' h₂
  | eval_with_field {st st₂ st₃ : Store} {h h₁ h₂ h₃ : Heap}
      {r : VarId} {f : FieldId} {rhs body : Expr}
      {fs fs' : List (FieldId × TaggedVal)} {nv oldV res : TaggedVal} :
      EvalStep aenv fuel st h rhs nv st h₁ →
      storeGet st r = some (.vRecord fs) →
      fieldsUpdate fs f nv = some (fs', oldV) →
      storeUpdate st r (.vRecord fs') = some (st₂, .vRecord fs) →
      dropTaggedVal h₁ oldV = some h₂ →
      EvalStep aenv fuel st₂ h₂ body res st₃ h₃ →
      EvalStep aenv fuel st h (.eWithField r f rhs body) res st₃ h₃
  | eval_ascribe {st st' : Store} {h h' : Heap} {e : Expr}
      {expected : TyExpr} {tv : TaggedVal} :
      EvalStep aenv fuel st h e tv st' h' →
      EvalStep aenv fuel st h (.eAscribe e expected) tv st' h'

/-- Perceus RC Conservation & Memory Safety Theorem:
    Every big-step evaluation `EvalStep` preserves `Heap.wf`, exact global Perceus
    reference conservation (`RcBalancedWithResult`), and `NoDanglingWithResult`. -/
theorem evalStep_preserves_rc_and_safety
    {aenv : AliasEnv} {fuel : Nat} {st st' : Store} {h h' : Heap}
    {e : Expr} {tv : TaggedVal}
    (hwf : h.wf)
    (hbal : RcBalanced st h)
    (hstep : EvalStep aenv fuel st h e tv st' h') :
    h'.wf ∧ RcBalancedWithResult st' tv h' ∧ NoDanglingWithResult st' tv h' := by
  have hmain : h'.wf ∧ RcBalancedWithResult st' tv h' := by
    induction hstep with
    | eval_tag st h t =>
      refine ⟨hwf, fun a => ?_⟩
      simp [TaggedVal.ptrCount, hbal a]
    | eval_var _ hdup =>
      have ⟨hwf', hrc⟩ := dupTaggedVal_wf_and_rcAt hwf hdup
      refine ⟨hwf', fun a => ?_⟩
      rw [hrc a, hbal a]
    | eval_field _ _ hdup =>
      have ⟨hwf', hrc⟩ := dupTaggedVal_wf_and_rcAt hwf hdup
      refine ⟨hwf', fun a => ?_⟩
      rw [hrc a, hbal a]
    | eval_if_true _ _ ih =>
      exact ih hwf hbal
    | eval_if_false _ _ ih =>
      exact ih hwf hbal
    | @eval_let_alias st_l _ h_l h₁ _ x_l _ _ tv₀ _ _ hdup _ ih =>
      have ⟨hwf₁, hrc₁⟩ := dupTaggedVal_wf_and_rcAt hwf hdup
      have hbal₁ : RcBalanced ((x_l, .vTagged tv₀) :: st_l) h₁ := by
        intro a
        simp only [Store.ptrCount, Val.ptrCount]
        have hb := hbal a
        have hr := hrc₁ a
        omega
      exact ih hwf₁ hbal₁
    | eval_with_field _ _ hfu hsu hdrop _ ih_rhs ih_body =>
      have ⟨hwf₁, hbal₁⟩ := ih_rhs hwf hbal
      have ⟨hwf₂, hrc₂⟩ := dropTaggedVal_wf_and_rcAt hwf₁ hdrop
      apply ih_body hwf₂
      intro a
      have hb₁ := hbal₁ a
      have hr₂ := hrc₂ a
      have hfp := fieldsPtrCount_of_fieldsUpdate hfu a
      have hsp := storePtrCount_of_storeUpdate hsu a
      simp only [Val.ptrCount] at hsp
      omega
    | eval_ascribe _ ih =>
      exact ih hwf hbal
  exact ⟨hmain.1, hmain.2, rcBalancedWithResult_implies_noDangling hmain.1 hmain.2⟩

/-- Main Type Soundness (Preservation) Theorem:
    Under any `CheckEnv` agreeing with runtime store `st`, if `checkExpr` succeeds
    with union tag set `ty` and `EvalStep` evaluates `e` to `tv`, then `tv.tag ∈ ty`. -/
theorem type_soundness_preservation
    {aenv : AliasEnv} {fuel : Nat} {env : CheckEnv} {st st' : Store}
    {h h' : Heap} {e : Expr} {ty : TagSet} {tv : TaggedVal}
    (hag : EnvAgrees env st)
    (hchk : checkExpr aenv fuel env e = some ty)
    (hstep : EvalStep aenv fuel st h e tv st' h') :
    tv.tag ∈ ty := by
  induction hstep generalizing env ty with
  | eval_tag st h t =>
    simp [checkExpr] at hchk
    rw [← hchk]
    exact List.mem_cons_self
  | @eval_var st_v _ _ x_v tv_v hget _ =>
    simp only [checkExpr, envLookupVarUnion] at hchk
    cases hx : env.vars x_v with
    | none => rw [hx] at hchk; cases hchk
    | some ve =>
      rw [hx] at hchk; dsimp only at hchk
      cases hty : ve.ty with
      | record => rw [hty] at hchk; cases hchk
      | union s =>
        rw [hty] at hchk; cases hchk
        have ⟨tv', hget', htag'⟩ := hag.var_union_ok x_v ve ty hx hty
        rw [hget] at hget'; cases hget'
        exact htag'
  | @eval_field st_f _ _ r_f f_f fs_f tv_f hgetr hgetf _ =>
    simp only [checkExpr] at hchk
    have ⟨fs', tv', hgr', hgf', htag'⟩ := hag.field_ok r_f f_f ty hchk
    rw [hgetr] at hgr'; cases hgr'
    rw [hgetf] at hgf'; cases hgf'
    exact htag'
  | @eval_if_true st_i _ _ _ cond_i thenE_i elseE_i tv_i heval _ ih =>
    simp only [checkExpr] at hchk
    cases hnT : narrowCond aenv fuel env cond_i true with
    | none => rw [hnT] at hchk; cases hchk
    | some envT =>
      cases hnF : narrowCond aenv fuel env cond_i false with
      | none => rw [hnT, hnF] at hchk; cases hchk
      | some envF =>
        rw [hnT, hnF] at hchk; dsimp only at hchk
        cases hcT : checkExpr aenv fuel envT thenE_i with
        | none => rw [hcT] at hchk; cases hchk
        | some tyT =>
          cases hcF : checkExpr aenv fuel envF elseE_i with
          | none => rw [hcT, hcF] at hchk; cases hchk
          | some tyF =>
            rw [hcT, hcF] at hchk; cases hchk
            have hagT := narrowCond_sound hag hnT heval
            have hmemT := ih hagT hcT
            exact (mem_unionSet_iff tv_i.tag tyT tyF).mpr (Or.inl hmemT)
  | @eval_if_false st_i _ _ _ cond_i thenE_i elseE_i tv_i heval _ ih =>
    simp only [checkExpr] at hchk
    cases hnT : narrowCond aenv fuel env cond_i true with
    | none => rw [hnT] at hchk; cases hchk
    | some envT =>
      cases hnF : narrowCond aenv fuel env cond_i false with
      | none => rw [hnT, hnF] at hchk; cases hchk
      | some envF =>
        rw [hnT, hnF] at hchk; dsimp only at hchk
        cases hcT : checkExpr aenv fuel envT thenE_i with
        | none => rw [hcT] at hchk; cases hchk
        | some tyT =>
          cases hcF : checkExpr aenv fuel envF elseE_i with
          | none => rw [hcT, hcF] at hchk; cases hchk
          | some tyF =>
            rw [hcT, hcF] at hchk; cases hchk
            have hagF := narrowCond_sound hag hnF heval
            have hmemF := ih hagF hcF
            exact (mem_unionSet_iff tv_i.tag tyT tyF).mpr (Or.inr hmemF)
  | @eval_let_alias st_l _ _ _ _ x_l orig_l body_l tv₀ _ hgeto _ _ ih =>
    simp only [checkExpr] at hchk
    cases ho : envLookupVarUnion env orig_l with
    | none => rw [ho] at hchk; cases hchk
    | some origTy =>
      rw [ho] at hchk; dsimp only at hchk
      unfold envLookupVarUnion at ho
      cases hvo : env.vars orig_l with
      | none => rw [hvo] at ho; cases ho
      | some ve =>
        rw [hvo] at ho; dsimp only at ho
        cases hty : ve.ty with
        | record => rw [hty] at ho; cases ho
        | union s =>
          rw [hty] at ho; cases ho
          have ⟨tv', hgo', htag'⟩ := hag.var_union_ok orig_l ve origTy hvo hty
          rw [hgeto] at hgo'; cases hgo'
          have hag' := envBindAlias_preserves_envAgrees (x := x_l) hag hgeto htag'
          exact ih hag' hchk
  | @eval_with_field st_w st₂ _ _ _ _ _ r_w f_w rhs_w body_w fs_w fs'_w nv_w oldV_w _ _ _ hfu hsu _ _ ih_rhs ih_body =>
    simp only [checkExpr] at hchk
    cases hvr : env.vars r_w with
    | none => rw [hvr] at hchk; cases hchk
    | some ve =>
      rw [hvr] at hchk; dsimp only at hchk
      cases hrec : (ve.ty == .record) with
      | false => rw [hrec] at hchk; simp at hchk
      | true =>
        rw [hrec] at hchk; simp only [↓reduceIte] at hchk
        cases hc_rhs : checkExpr aenv fuel env rhs_w with
        | none => rw [hc_rhs] at hchk; cases hchk
        | some rhsTy =>
          rw [hc_rhs] at hchk; dsimp only at hchk
          have htag_nv := ih_rhs hag hc_rhs
          have hve_rec : ve.ty = .record := beq_iff_eq.mp hrec
          have hag' := envWithFieldUpdate_preserves_envAgrees hag ⟨ve, hvr, hve_rec⟩ hfu hsu htag_nv
          exact ih_body hag' hchk
  | @eval_ascribe st_a _ _ _ e_a exp_a tv_a _ ih =>
    simp only [checkExpr] at hchk
    cases hexp : expandAlias aenv [] fuel exp_a with
    | none => rw [hexp] at hchk; cases hchk
    | some expSet =>
      cases hc : checkExpr aenv fuel env e_a with
      | none => rw [hexp, hc] at hchk; cases hchk
      | some actual =>
        rw [hexp, hc] at hchk; dsimp only at hchk
        cases hsub_b : subsetBool actual expSet with
        | false => rw [hsub_b] at hchk; simp at hchk
        | true =>
          rw [hsub_b] at hchk
          simp only [↓reduceIte, Option.some.injEq] at hchk
          subst hchk
          have hmem := ih hag hc
          have hsub_p := (subsetBool_eq_true_iff actual expSet).mp hsub_b
          exact hsub_p tv_a.tag hmem

/-- Flagship Theorem (`agy7c`): Flow-Sensitive Field Narrowing vs. Fail-Closed Superset Rejection.
    Given a record field `st.err` whose static type is `superSet`, and a recursive union `type`
    alias `subAlias` expanding to `subSet`:
    1. Inside the `then`-branch of `if st.err is SubUnion { st.err : SubUnion } else { fallback }`,
       the narrowed field `st.err : SubUnion` PASSES type checking cleanly.
    2. Outside the narrowing guard, `st.err : SubUnion` is REJECTED fail-closed (`none`)
       whenever `superSet` contains any tag outside `subSet`. -/
theorem field_narrow_if_sound
    {aenv : AliasEnv} {fuel : Nat} {env : CheckEnv}
    {r : VarId} {f : FieldId} {subAlias : AliasId}
    {superSet subSet : TagSet} {fallbackTag : TagId}
    (hfield : envLookupField env r f = some superSet)
    (hexp : expandAlias aenv [] fuel (.alias subAlias) = some subSet)
    (hfb : fallbackTag ∈ subSet)
    (hextra : ∃ t, t ∈ superSet ∧ t ∉ subSet) :
    (∃ outTy,
      checkExpr aenv fuel env
        (.eIf (.isType (.field r f) (.alias subAlias))
              (.eAscribe (.eField r f) (.alias subAlias))
              (.eAscribe (.eTag fallbackTag) (.alias subAlias))) = some outTy ∧
      sameTagSet outTy subSet) ∧
    checkExpr aenv fuel env (.eAscribe (.eField r f) (.alias subAlias)) = none := by
  constructor
  · unfold envLookupField at hfield
    cases hr : env.vars r with
    | none => rw [hr] at hfield; cases hfield
    | some ve =>
      cases hf : env.fields r f with
      | none => rw [hr, hf] at hfield; cases hfield
      | some fe =>
        rw [hr, hf] at hfield; dsimp only at hfield
        cases hcond : (ve.ty == .record && fe.baseVer == ve.ver) with
        | false => rw [hcond] at hfield; simp at hfield
        | true =>
          rw [hcond] at hfield
          simp only [↓reduceIte, Option.some.injEq] at hfield
          subst hfield
          have hnarrowT : envLookupField (narrowField env r f subSet true) r f =
              some (interSet fe.ty subSet) := by
            simp only [narrowField, hr, hf, hcond, ↓reduceIte, envLookupField,
              beq_self_eq_true, Bool.and_self]
            simp only [Bool.and_eq_true, beq_iff_eq] at hcond
            simp [hcond.1, refineTagSet]
          have hsub_inter : subsetBool (interSet fe.ty subSet) subSet = true :=
            (subsetBool_eq_true_iff _ _).mpr (interSet_subset_right fe.ty subSet)
          have hsub_fb : subsetBool [fallbackTag] subSet = true := by
            apply (subsetBool_eq_true_iff _ _).mpr
            intro t ht
            simp only [List.mem_singleton] at ht
            rw [ht]; exact hfb
          refine ⟨unionSet subSet subSet, ?_, unionSet_idem subSet⟩
          simp only [checkExpr, narrowCond, narrowTarget, hexp, hnarrowT, hsub_inter, hsub_fb, ↓reduceIte]
  · rcases hextra with ⟨extraTag, hin, hout⟩
    exact ascribe_unnarrowed_superset_rejected_fail_closed hexp hfield hin hout

/-- Master Unified Soundness Theorem (`agy7c`):
    Combines all four pillars into a single kernel-checked theorem:
    1. Executable recursive union alias expansion `expandAlias` is sound w.r.t. `ExpandRel`.
    2. Well-typed expressions under `EnvAgrees` evaluate exclusively to tags in their
       inferred/narrowed `TagSet`.
    3. Evaluation preserves `Heap.wf`, exact global Perceus RC conservation
       (`RcBalancedWithResult`), and no-dangling-pointers (`NoDanglingWithResult`).
    4. Any valid subset ascription passes while any un-narrowed superset fails closed (`= none`). -/
theorem union_alias_narrow_and_rc_sound
    {aenv : AliasEnv} {fuel : Nat} {env : CheckEnv} {st st' : Store}
    {h h' : Heap} {e : Expr} {expected : TyExpr} {expSet ty : TagSet} {tv : TaggedVal}
    (hag : EnvAgrees env st)
    (hwf : h.wf)
    (hbal : RcBalanced st h)
    (hexp : expandAlias aenv [] fuel expected = some expSet)
    (hchk : checkExpr aenv fuel env e = some ty)
    (hstep : EvalStep aenv fuel st h e tv st' h') :
    ExpandRel aenv expected expSet ∧
    tv.tag ∈ ty ∧
    h'.wf ∧
    RcBalancedWithResult st' tv h' ∧
    NoDanglingWithResult st' tv h' ∧
    (subsetSet ty expSet → checkExpr aenv fuel env (.eAscribe e expected) = some expSet) ∧
    ((∃ t, t ∈ ty ∧ t ∉ expSet) → checkExpr aenv fuel env (.eAscribe e expected) = none) := by
  have hexp_rel := expandAlias_sound hexp
  have htag := type_soundness_preservation hag hchk hstep
  have ⟨hwf', hbal', hnodang⟩ := evalStep_preserves_rc_and_safety hwf hbal hstep
  refine ⟨hexp_rel, htag, hwf', hbal', hnodang, ?_, ?_⟩
  · intro hsub
    exact ascribe_valid_subset_passes hexp hchk hsub
  · intro ⟨t, hin, hout⟩
    exact ascribe_unnarrowed_superset_rejected_fail_closed hexp hchk hin hout

/-! ============================================================================
    Part 6: Executable Decidable Negative-Control Counterexample Theorems (`¬ ...`)
    ============================================================================ -/

/-- Shared tag constants for concrete counterexamples and positive witnesses. -/
def TAG_TIMEOUT  : TagId := 1
def TAG_RESET    : TagId := 2
def TAG_BUSY     : TagId := 3
def TAG_FATAL    : TagId := 4
def TAG_OOM      : TagId := 5

/-- Shared alias IDs:
    - `ALIAS_NET_ERR = 10` (`#timeout | #reset`)
    - `ALIAS_RETRYABLE = 11` (`NetErr | #busy`)
    - `ALIAS_ALL_ERR = 12` (`Retryable | #fatal`)
    - `ALIAS_SELF_CYCLE = 20` (`SelfCycle | #timeout`)
    - `ALIAS_MUT_A = 21` (`MutB`)
    - `ALIAS_MUT_B = 22` (`MutA`) -/
def ALIAS_NET_ERR    : AliasId := 10
def ALIAS_RETRYABLE  : AliasId := 11
def ALIAS_ALL_ERR    : AliasId := 12
def ALIAS_SELF_CYCLE : AliasId := 20
def ALIAS_MUT_A      : AliasId := 21
def ALIAS_MUT_B      : AliasId := 22

def demoAliasEnv : AliasEnv
  | 10 => some (.union (.atom TAG_TIMEOUT) (.atom TAG_RESET))
  | 11 => some (.union (.alias ALIAS_NET_ERR) (.atom TAG_BUSY))
  | 12 => some (.union (.alias ALIAS_RETRYABLE) (.atom TAG_FATAL))
  | 20 => some (.union (.alias ALIAS_SELF_CYCLE) (.atom TAG_TIMEOUT))
  | 21 => some (.alias ALIAS_MUT_B)
  | 22 => some (.alias ALIAS_MUT_A)
  | _  => none

def VAR_ST   : VarId := 1
def VAR_ORIG : VarId := 2
def VAR_X    : VarId := 3
def FLD_ERR  : FieldId := 100

/-- Demo environment with record `st` whose field `st.err` has superset type `AllErr`
    (`[#timeout, #reset, #busy, #fatal]`). -/
def demoEnvSuperset : CheckEnv :=
  let e1 := envBindRecordVar CheckEnv.empty VAR_ST
  envBindField e1 VAR_ST FLD_ERR [TAG_TIMEOUT, TAG_RESET, TAG_BUSY, TAG_FATAL]

/-- Negative Control 1: Un-narrowed superset `st.err : Retryable` MUST fail closed (`= none`),
    and `AllErr` is strictly NOT a subset of `Retryable`. -/
theorem neg_unnarrowed_superset_rejected :
    checkExpr demoAliasEnv 8 demoEnvSuperset
      (.eAscribe (.eField VAR_ST FLD_ERR) (.alias ALIAS_RETRYABLE)) = none ∧
    ¬ subsetSet [TAG_TIMEOUT, TAG_RESET, TAG_BUSY, TAG_FATAL] [TAG_TIMEOUT, TAG_RESET, TAG_BUSY] := by
  constructor
  · decide
  · intro hsub
    have hmem : TAG_FATAL ∈ [TAG_TIMEOUT, TAG_RESET, TAG_BUSY] :=
      hsub TAG_FATAL (by decide)
    exact absurd hmem (by decide)

/-- Negative Control 2: Direct self-cyclic and mutual-cyclic union `type` aliases MUST
    fail closed (`= none`) for ALL fuel values (no fuel value can unsoundly accept a cycle). -/
theorem neg_cyclic_aliases_fail_closed (fuel : Nat) :
    expandAlias demoAliasEnv [] fuel (.alias ALIAS_SELF_CYCLE) = none ∧
    expandAlias demoAliasEnv [] fuel (.alias ALIAS_MUT_A) = none := by
  exact ⟨expandAlias_self_union_cycle_none (a := ALIAS_SELF_CYCLE) (t := TAG_TIMEOUT) rfl [] fuel,
         expandAlias_mutual_cycle_none (a := ALIAS_MUT_A) (b := ALIAS_MUT_B) rfl rfl [] fuel⟩

/-- Negative Control 3: Wrong branch polarity (using positive narrowing `pos = true` in the
    `else` branch when `st.err = #fatal` fails `is Retryable`) violates `EnvAgrees`. -/
theorem neg_wrong_branch_polarity_unsound :
    let st : Store := [(VAR_ST, .vRecord [(FLD_ERR, { tag := TAG_FATAL, payload := none })])]
    let envWrong := narrowField demoEnvSuperset VAR_ST FLD_ERR [TAG_TIMEOUT, TAG_RESET, TAG_BUSY] true
    evalCond demoAliasEnv 8 st (.isType (.field VAR_ST FLD_ERR) (.alias ALIAS_RETRYABLE)) = some false ∧
    ¬ EnvAgrees envWrong st := by
  refine ⟨by decide, ?_⟩
  intro hag
  have hlook : envLookupField (narrowField demoEnvSuperset VAR_ST FLD_ERR [TAG_TIMEOUT, TAG_RESET, TAG_BUSY] true)
      VAR_ST FLD_ERR = some [TAG_TIMEOUT, TAG_RESET, TAG_BUSY] := by decide
  have ⟨fs, tv, hgr, hgf, htag⟩ := hag.field_ok VAR_ST FLD_ERR [TAG_TIMEOUT, TAG_RESET, TAG_BUSY] hlook
  have hgr_eq : storeGet [(VAR_ST, .vRecord [(FLD_ERR, { tag := TAG_FATAL, payload := none })])] VAR_ST =
      some (.vRecord [(FLD_ERR, { tag := TAG_FATAL, payload := none })]) := rfl
  rw [hgr_eq] at hgr; cases hgr
  have hgf_eq : fieldsGet [(FLD_ERR, { tag := TAG_FATAL, payload := none })] FLD_ERR =
      some { tag := TAG_FATAL, payload := none } := rfl
  rw [hgf_eq] at hgf; cases hgf
  exact absurd htag (by decide)

/-- Negative Control 4: Stale field narrowing after `st with { err = #fatal }` is unsound;
    meanwhile our version-tagged `envWithFieldUpdate` rejects `st.err : Retryable` fail-closed. -/
theorem neg_stale_field_narrowing_after_with_mutation :
    let envNarrowed := narrowField demoEnvSuperset VAR_ST FLD_ERR [TAG_TIMEOUT, TAG_RESET, TAG_BUSY] true
    let stMutated : Store := [(VAR_ST, .vRecord [(FLD_ERR, { tag := TAG_FATAL, payload := none })])]
    ¬ EnvAgrees envNarrowed stMutated ∧
    checkExpr demoAliasEnv 8 envNarrowed
      (.eWithField VAR_ST FLD_ERR (.eTag TAG_FATAL)
        (.eAscribe (.eField VAR_ST FLD_ERR) (.alias ALIAS_RETRYABLE))) = none := by
  refine ⟨?_, by decide⟩
  intro hag
  have hlook : envLookupField (narrowField demoEnvSuperset VAR_ST FLD_ERR [TAG_TIMEOUT, TAG_RESET, TAG_BUSY] true)
      VAR_ST FLD_ERR = some [TAG_TIMEOUT, TAG_RESET, TAG_BUSY] := by decide
  have ⟨fs, tv, hgr, hgf, htag⟩ := hag.field_ok VAR_ST FLD_ERR [TAG_TIMEOUT, TAG_RESET, TAG_BUSY] hlook
  have hgr_eq : storeGet [(VAR_ST, .vRecord [(FLD_ERR, { tag := TAG_FATAL, payload := none })])] VAR_ST =
      some (.vRecord [(FLD_ERR, { tag := TAG_FATAL, payload := none })]) := rfl
  rw [hgr_eq] at hgr; cases hgr
  have hgf_eq : fieldsGet [(FLD_ERR, { tag := TAG_FATAL, payload := none })] FLD_ERR =
      some { tag := TAG_FATAL, payload := none } := rfl
  rw [hgf_eq] at hgf; cases hgf
  exact absurd htag (by decide)

/-- Negative Control 5: Shadowing an alias's original variable (`orig`) MUST prevent
    preimage narrowing from modifying the shadowed binding. Here `x` aliases `orig` (ver 1),
    then `orig` is shadowed to ver 3 with `#fatal`; narrowing `x` to `Retryable` leaves
    shadowed `orig` untouched as `[#fatal]` rather than unsoundly narrowing it to `[]`. -/
theorem neg_shadowed_alias_preimage_not_unsoundly_narrowed :
    let e1 := envBindUnionVar CheckEnv.empty VAR_ORIG [TAG_TIMEOUT, TAG_FATAL]
    let e2 := envBindAlias e1 VAR_X VAR_ORIG [TAG_TIMEOUT, TAG_FATAL]
    let e3 := envBindUnionVar e2 VAR_ORIG [TAG_FATAL]
    let e4 := narrowVarAndPreimage e3 VAR_X [TAG_TIMEOUT] true
    envLookupVarUnion e4 VAR_X = some [TAG_TIMEOUT] ∧
    envLookupVarUnion e4 VAR_ORIG = some [TAG_FATAL] ∧
    envLookupVarUnion e4 VAR_ORIG ≠ some [] := by
  decide

/-- Negative Control 6: Returning a boxed union field `st.err` (`payload = some 0`)
    WITHOUT calling Perceus `rc_dup` violates `RcBalancedWithResult`. -/
theorem neg_missing_rc_dup_breaks_rc_balance :
    let tv : TaggedVal := { tag := TAG_TIMEOUT, payload := some 0 }
    let st : Store := [(VAR_ST, .vRecord [(FLD_ERR, tv)])]
    let h  : Heap := { objs := [HeapObj.fresh TAG_TIMEOUT] }
    RcBalanced st h ∧ ¬ RcBalancedWithResult st tv h := by
  refine ⟨?_, ?_⟩
  · intro a
    cases a with
    | zero => rfl
    | succ k =>
      simp [Store.ptrCount, Val.ptrCount, fieldsPtrCount, TaggedVal.ptrCount, Heap.rcAt, Heap.get?]
  · intro hbal
    have h0 := hbal 0
    simp [Store.ptrCount, Val.ptrCount, fieldsPtrCount, TaggedVal.ptrCount, Heap.rcAt, Heap.get?, HeapObj.fresh] at h0

/-- Negative Control 7: Overwriting a boxed field `st.err` in `st with { err = #fatal }`
    WITHOUT calling Perceus `rc_drop` on the overwritten payload leaks RC and violates `RcBalanced`. -/
theorem neg_missing_rc_drop_on_with_update_leaks :
    let oldTv : TaggedVal := { tag := TAG_TIMEOUT, payload := some 0 }
    let newTv : TaggedVal := { tag := TAG_FATAL, payload := none }
    let stOld : Store := [(VAR_ST, .vRecord [(FLD_ERR, oldTv)])]
    let stNew : Store := [(VAR_ST, .vRecord [(FLD_ERR, newTv)])]
    let hLeak : Heap := { objs := [HeapObj.fresh TAG_TIMEOUT] }
    RcBalanced stOld hLeak ∧ ¬ RcBalanced stNew hLeak := by
  refine ⟨?_, ?_⟩
  · intro a
    cases a with
    | zero => rfl
    | succ k =>
      simp [Store.ptrCount, Val.ptrCount, fieldsPtrCount, TaggedVal.ptrCount, Heap.rcAt, Heap.get?]
  · intro hbal
    have h0 := hbal 0
    simp [Store.ptrCount, Val.ptrCount, fieldsPtrCount, TaggedVal.ptrCount, Heap.rcAt, Heap.get?, HeapObj.fresh] at h0

/-! ============================================================================
    Part 7: Kernel-Checked Positive Witnesses (`decide`) & Zero-Trust Axiom Audit
    ============================================================================ -/

/-- Positive Witness 1: Multi-level recursive `type` alias expansion (`AllErr -> Retryable -> NetErr`)
    resolves cleanly to the exact 4-tag union `[#timeout, #reset, #busy, #fatal]`. -/
theorem witness_recursive_union_alias_expansion :
    expandAlias demoAliasEnv [] 8 (.alias ALIAS_ALL_ERR) =
      some [TAG_TIMEOUT, TAG_RESET, TAG_BUSY, TAG_FATAL] ∧
    expandAlias demoAliasEnv [] 8 (.alias ALIAS_RETRYABLE) =
      some [TAG_TIMEOUT, TAG_RESET, TAG_BUSY] := by
  decide

/-- Positive Witness 2: Flow-sensitive field narrowing `if st.err is Retryable { st.err : Retryable } else { #timeout : Retryable }`
    passes with `Retryable` tags, while un-narrowed `st.err : Retryable` fails closed. -/
theorem witness_field_narrow_if_passes_and_unnarrowed_rejected :
    checkExpr demoAliasEnv 8 demoEnvSuperset
      (.eIf (.isType (.field VAR_ST FLD_ERR) (.alias ALIAS_RETRYABLE))
            (.eAscribe (.eField VAR_ST FLD_ERR) (.alias ALIAS_RETRYABLE))
            (.eAscribe (.eTag TAG_TIMEOUT) (.alias ALIAS_RETRYABLE))) =
      some [TAG_TIMEOUT, TAG_RESET, TAG_BUSY, TAG_TIMEOUT, TAG_RESET, TAG_BUSY] ∧
    checkExpr demoAliasEnv 8 demoEnvSuperset
      (.eAscribe (.eField VAR_ST FLD_ERR) (.alias ALIAS_RETRYABLE)) = none := by
  decide

/-- Positive Witness 3: Negated guard
    `if !(st.err is #fatal) { st.err : Retryable } else { #busy : Retryable }`
    strips `#fatal` from `AllErr` in the `then` branch, proving `st.err ⊆ Retryable`. -/
theorem witness_negated_field_narrow_passes :
    checkExpr demoAliasEnv 8 demoEnvSuperset
      (.eIf (.cNot (.isType (.field VAR_ST FLD_ERR) (.atom TAG_FATAL)))
            (.eAscribe (.eField VAR_ST FLD_ERR) (.alias ALIAS_RETRYABLE))
            (.eAscribe (.eTag TAG_BUSY) (.alias ALIAS_RETRYABLE))) =
      some [TAG_TIMEOUT, TAG_RESET, TAG_BUSY, TAG_TIMEOUT, TAG_RESET, TAG_BUSY] := by
  decide

/-- Positive Witness 4: De Morgan negated disjunction
    `if (st.err is #fatal) || (st.err is #busy) { #timeout : NetErr } else { st.err : NetErr }`
    narrows `st.err` to `NetErr` (`#timeout | #reset`) in the `else` branch. -/
theorem witness_demorgan_or_else_field_narrow_passes :
    checkExpr demoAliasEnv 8 demoEnvSuperset
      (.eIf (.cOr (.isType (.field VAR_ST FLD_ERR) (.atom TAG_FATAL))
                  (.isType (.field VAR_ST FLD_ERR) (.atom TAG_BUSY)))
            (.eAscribe (.eTag TAG_TIMEOUT) (.alias ALIAS_NET_ERR))
            (.eAscribe (.eField VAR_ST FLD_ERR) (.alias ALIAS_NET_ERR))) =
      some [TAG_TIMEOUT, TAG_RESET, TAG_TIMEOUT, TAG_RESET] := by
  decide

/-- Positive Witness 5: Valid `st with { err = #timeout }` narrows `st.err` to `[#timeout]`,
    which satisfies `st.err : NetErr` cleanly. -/
theorem witness_with_field_update_valid_subset_passes :
    checkExpr demoAliasEnv 8 demoEnvSuperset
      (.eWithField VAR_ST FLD_ERR (.eTag TAG_TIMEOUT)
        (.eAscribe (.eField VAR_ST FLD_ERR) (.alias ALIAS_NET_ERR))) =
      some [TAG_TIMEOUT, TAG_RESET] := by
  decide

end ZedVerify.UnionAliasNarrowSound

-- Zero-Trust Axiom Audit (`#guard_msgs` verifies only standard Lean core axioms, zero `sorryAx`)

/--
info: 'ZedVerify.UnionAliasNarrowSound.expandAlias_sound' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.UnionAliasNarrowSound.expandAlias_sound

/--
info: 'ZedVerify.UnionAliasNarrowSound.expandAlias_self_cycle_none' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.UnionAliasNarrowSound.expandAlias_self_cycle_none

/--
info: 'ZedVerify.UnionAliasNarrowSound.expandAlias_mutual_cycle_none' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.UnionAliasNarrowSound.expandAlias_mutual_cycle_none

/--
info: 'ZedVerify.UnionAliasNarrowSound.narrowCond_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.UnionAliasNarrowSound.narrowCond_sound

/--
info: 'ZedVerify.UnionAliasNarrowSound.type_soundness_preservation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.UnionAliasNarrowSound.type_soundness_preservation

/--
info: 'ZedVerify.UnionAliasNarrowSound.field_narrow_if_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.UnionAliasNarrowSound.field_narrow_if_sound

/--
info: 'ZedVerify.UnionAliasNarrowSound.evalStep_preserves_rc_and_safety' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.UnionAliasNarrowSound.evalStep_preserves_rc_and_safety

/--
info: 'ZedVerify.UnionAliasNarrowSound.union_alias_narrow_and_rc_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.UnionAliasNarrowSound.union_alias_narrow_and_rc_sound
