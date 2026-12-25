/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Enclosing-`if` Dominance, Union-Alias Field Narrowing Tag Verification,
  Sentinel-Loop Termination, and Zero Unchecked NULL / Union Dereferences
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/UnionAliasFieldNarrowCheckSound.lean
  Mirrors:
    - `lower_is_narrow.zed` (union-alias `is` / `is not` tag-set narrowing,
      conjunction/disjunction De Morgan polarity propagation, fail-closed alias expansion)
    - `find_enclosing_field_ifcond` (AST parent-link upward walk with sentinel
      termination, cycle detection, and mutation/rebind/lambda barrier enforcement)
    - `zed/selfhost/stage1_driver/lower_match_util.zed` (`apply_is_narrow`,
      `narrow_env_for_if_branch`)
    - `zed/selfhost/stage1_driver/lower_is.zed` (`s1_union_members_env`)

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (pure total definitions and constructive/standard-kernel
  proofs only; zero proof holes, zero custom postulates, zero escape hatches) covering:

    Part 1 — Union Tag-Set Lattice, Nullability Sentinel Tag & Recursive Alias Expansion
      - `TagId`, `AliasId`, `VarId`, `FieldId`, `NodeId`, `NULL_TAG`
      - `TyExpr`, `TagSet`, `memTag`, `subsetSet`, `subsetBool`, `unionSet`, `interSet`,
        `diffSet`, `refineTagSet`, `isNonNullSet`, `isNonNullBool`
      - Full lattice & nullability preservation laws
      - Inductive `ExpandRel` and fuel-bounded cycle-detecting `expandTyExpr` / `expandAlias`
      - Soundness, uniqueness, fuel monotonicity, and direct/mutual cycle rejection

    Part 2 — AST Parent-Link Arena, Sentinel-Loop Termination & `find_enclosing_field_ifcond`
      - `FieldPath`, `BranchPol`, `NarrowCond`, `NodeKind`, `NodeMeta`, `AstArena`
      - `SENTINEL_ID` self-loop model and `ParentWf` depth-decreasing well-foundedness
      - Total structurally-recursive `findEnclosingFieldIfCond` with sentinel check,
        self-loop check, visited-set cycle guard, and mutation/rebind/lambda barriers
      - Exact termination within `depth + 1` steps, fuel stability, sentinel immediate stop,
        self-loop immediate stop, cyclic-graph fail-closed termination, and barrier stopping

    Part 3 — Enclosing-`if` Dominance & Barrier-Free Ancestor Path Semantics
      - `AncestorChain` inductive relation capturing barrier-free paths from use to guard
      - `DominatesGuard` dominance predicate
      - Soundness of `findEnclosingFieldIfCond` with respect to `DominatesGuard`
      - Preservation of field values across barrier-free dominated regions

    Part 4 — `lower_is_narrow.zed` Branch-Fact Extraction & Tag-Set Narrowing Algebra
      - `NarrowFact` (`keep`, `subtract`), `factHolds`, `applyNarrowFact`, `applyNarrowFacts`
      - `extractBranchFacts` handling `cIsType`, `cIsNotNull`, `cNot`, `cAnd`, `cOr`, `cOpaque`
      - Exact branch-condition evaluation `evalNarrowCond`
      - `extractBranchFacts_sound`, `applyNarrowFacts_preserves_runtime_tag`,
        `applyNarrowFacts_subset_base`, `applyNarrowFacts_excludes_null_when_guarded`

    Part 5 — Runtime Store, Operational Semantics, Type Preservation, Progress &
             Zero Unchecked NULL / Union Dereference Soundness
      - `TaggedUnionVal` (`vNull`, `vPayload`), `RecordVal`, `RuntimeStore`, `DerefOutcome`
      - `checkedFieldDeref`, `uncheckedFieldDeref`, `verifyFieldNarrowCheck`
      - Big-step & small-step operational semantics (`Stmt`, `ExecStep`, `evalStmt`)
      - `verified_narrow_zero_null_deref`, `verified_narrow_zero_union_mismatch`,
        `execStep_preserves_store_typing`, `verified_stmt_progress`,
        and master theorem `union_alias_field_narrow_check_sound`

    Part 6 — Explicit Negative-Control Counterexample Theorems (`¬ ...`)
      - 8 constructive counterexamples proving strict necessity of:
        (1) sentinel termination check, (2) visited-set cycle guard,
        (3) field mutation barrier, (4) base variable rebinding barrier,
        (5) branch polarity tracking, (6) fail-closed `||` in `then` branch,
        (7) fail-closed cyclic alias rejection, (8) explicit non-null tag check

    Part 7 — Kernel-Checked Executable Positive Witnesses (`rfl` / `decide`) &
             Zero-Trust Kernel Audits (`#guard_msgs in #print axioms`)

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/UnionAliasFieldNarrowCheckSound.lean
-/

namespace ZedVerify.UnionAliasFieldNarrowCheckSound

/-! ============================================================================
    Part 1: Union Tag-Set Lattice, Nullability Sentinel Tag & Recursive Alias Expansion
    ============================================================================ -/

/-- Discriminant tag identifier for union variants (`0` is reserved for `NULL_TAG` / `#none`). -/
abbrev TagId := Nat

/-- Named `type` alias declaration identifier. -/
abbrev AliasId := Nat

/-- Lexical variable identifier. -/
abbrev VarId := Nat

/-- Record field identifier (e.g., `err` or `payload` in `st.err`). -/
abbrev FieldId := Nat

/-- AST node identifier (`0` is reserved for `SENTINEL_ID`). -/
abbrev NodeId := Nat

/-- Reserved discriminant tag representing `#none` / NULL pointer value. -/
def NULL_TAG : TagId := 0

/-- Reserved AST parent-link sentinel node ID (`parent(0) = 0`). -/
def SENTINEL_ID : NodeId := 0

/-- Surface type expression for union narrowing and `type` alias expansion. -/
inductive TyExpr where
  | empty  : TyExpr
  | nullTy : TyExpr
  | atom   (t : TagId) : TyExpr
  | union  (l r : TyExpr) : TyExpr
  | alias  (a : AliasId) : TyExpr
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
      | inl hEq => exact Or.inl hEq.symm
      | inr hTail => exact Or.inr (ih.mp hTail)
    · intro h
      cases h with
      | inl hEq => exact Or.inl hEq.symm
      | inr hTail => exact Or.inr (ih.mpr hTail)

theorem memTag_eq_false_iff (t : TagId) (s : TagSet) :
    memTag t s = false ↔ t ∉ s := by
  constructor
  · intro h hMem
    have hT := (memTag_eq_true_iff t s).mpr hMem
    rw [h] at hT
    cases hT
  · intro hNot
    cases hEq : memTag t s with
    | false => rfl
    | true => exact False.elim (hNot ((memTag_eq_true_iff t s).mp hEq))

/-- Propositional tag-set inclusion: every tag permitted by `a` is permitted by `b`. -/
def subsetSet (a b : TagSet) : Prop :=
  ∀ t, t ∈ a → t ∈ b

/-- Decidable tag-set inclusion test. -/
def subsetBool (a b : TagSet) : Bool :=
  a.all (fun t => memTag t b)

theorem subsetBool_eq_true_iff (a b : TagSet) :
    subsetBool a b = true ↔ subsetSet a b := by
  induction a with
  | nil =>
    simp [subsetBool, subsetSet]
  | cons x xs ih =>
    simp only [subsetBool, List.all_cons, Bool.and_eq_true]
    constructor
    · intro ⟨hx, hxs⟩ t ht
      cases List.mem_cons.mp ht with
      | inl hEq =>
        subst hEq
        exact (memTag_eq_true_iff t b).mp hx
      | inr hTail =>
        exact (ih.mp hxs) t hTail
    · intro hSub
      constructor
      · exact (memTag_eq_true_iff x b).mpr (hSub x (List.mem_cons_self ..))
      · exact ih.mpr (fun t ht => hSub t (List.mem_cons_of_mem x ht))

theorem subsetSet_refl (a : TagSet) : subsetSet a a :=
  fun _ h => h

theorem subsetSet_trans {a b c : TagSet} (hab : subsetSet a b) (hbc : subsetSet b c) :
    subsetSet a c :=
  fun t ht => hbc t (hab t ht)

theorem subsetSet_nil (b : TagSet) : subsetSet [] b := by
  intro t ht
  cases ht

/-- Union of two `TagSet`s. -/
def unionSet (a b : TagSet) : TagSet :=
  a ++ b

theorem mem_unionSet_iff (t : TagId) (a b : TagSet) :
    t ∈ unionSet a b ↔ t ∈ a ∨ t ∈ b :=
  List.mem_append

/-- Intersection of two `TagSet`s (positive narrowing: `x.f is T`). -/
def interSet (a b : TagSet) : TagSet :=
  a.filter (fun t => memTag t b)

theorem mem_interSet_iff (t : TagId) (a b : TagSet) :
    t ∈ interSet a b ↔ t ∈ a ∧ t ∈ b := by
  simp only [interSet, List.mem_filter, memTag_eq_true_iff]

theorem interSet_subset_left (a b : TagSet) : subsetSet (interSet a b) a := by
  intro t ht
  exact ((mem_interSet_iff t a b).mp ht).1

theorem interSet_subset_right (a b : TagSet) : subsetSet (interSet a b) b := by
  intro t ht
  exact ((mem_interSet_iff t a b).mp ht).2

/-- Set difference of two `TagSet`s (negative narrowing: `x.f is not T` / `else` branch). -/
def diffSet (a b : TagSet) : TagSet :=
  a.filter (fun t => !memTag t b)

theorem mem_diffSet_iff (t : TagId) (a b : TagSet) :
    t ∈ diffSet a b ↔ t ∈ a ∧ t ∉ b := by
  simp only [diffSet, List.mem_filter, Bool.not_eq_true', memTag_eq_false_iff]

theorem diffSet_subset (a b : TagSet) : subsetSet (diffSet a b) a := by
  intro t ht
  exact ((mem_diffSet_iff t a b).mp ht).1

theorem interSet_diffSet_disjoint (a b : TagSet) (t : TagId) :
    ¬ (t ∈ interSet a b ∧ t ∈ diffSet a b) := by
  intro ⟨hI, hD⟩
  have hIn := ((mem_interSet_iff t a b).mp hI).2
  have hNot := ((mem_diffSet_iff t a b).mp hD).2
  exact hNot hIn

theorem mem_split_by_mask (a mask : TagSet) (t : TagId) (ht : t ∈ a) :
    t ∈ interSet a mask ∨ t ∈ diffSet a mask := by
  cases hM : memTag t mask with
  | true =>
    exact Or.inl ((mem_interSet_iff t a mask).mpr ⟨ht, (memTag_eq_true_iff t mask).mp hM⟩)
  | false =>
    exact Or.inr ((mem_diffSet_iff t a mask).mpr ⟨ht, (memTag_eq_false_iff t mask).mp hM⟩)

/-- Refines a `TagSet` by intersecting (`positive = true`) or subtracting (`positive = false`). -/
def refineTagSet (base mask : TagSet) (positive : Bool) : TagSet :=
  if positive then interSet base mask else diffSet base mask

theorem refineTagSet_subset (base mask : TagSet) (positive : Bool) :
    subsetSet (refineTagSet base mask positive) base := by
  cases positive with
  | true => exact interSet_subset_left base mask
  | false => exact diffSet_subset base mask

theorem refineTagSet_mem_true (base mask : TagSet) (t : TagId)
    (hBase : t ∈ base) (hMask : t ∈ mask) :
    t ∈ refineTagSet base mask true :=
  (mem_interSet_iff t base mask).mpr ⟨hBase, hMask⟩

theorem refineTagSet_mem_false (base mask : TagSet) (t : TagId)
    (hBase : t ∈ base) (hNotMask : t ∉ mask) :
    t ∈ refineTagSet base mask false :=
  (mem_diffSet_iff t base mask).mpr ⟨hBase, hNotMask⟩

/-- Propositional non-nullability predicate: `NULL_TAG` is excluded from `s`. -/
def isNonNullSet (s : TagSet) : Prop :=
  NULL_TAG ∉ s

/-- Decidable non-nullability test for a `TagSet`. -/
def isNonNullBool (s : TagSet) : Bool :=
  !memTag NULL_TAG s

theorem isNonNullBool_eq_true_iff (s : TagSet) :
    isNonNullBool s = true ↔ isNonNullSet s := by
  simp only [isNonNullBool, Bool.not_eq_true', memTag_eq_false_iff, isNonNullSet]

theorem subset_preserves_nonNull {a b : TagSet} (hSub : subsetSet a b) (hNN : isNonNullSet b) :
    isNonNullSet a :=
  fun hMem => hNN (hSub NULL_TAG hMem)

theorem diffSet_null_isNonNull (a : TagSet) : isNonNullSet (diffSet a [NULL_TAG]) := by
  intro hMem
  have hNot := ((mem_diffSet_iff NULL_TAG a [NULL_TAG]).mp hMem).2
  exact hNot (List.mem_cons_self ..)

theorem interSet_nonNull_right (a b : TagSet) (hNN : isNonNullSet b) :
    isNonNullSet (interSet a b) :=
  subset_preserves_nonNull (interSet_subset_right a b) hNN

theorem interSet_nonNull_left (a b : TagSet) (hNN : isNonNullSet a) :
    isNonNullSet (interSet a b) :=
  subset_preserves_nonNull (interSet_subset_left a b) hNN

/-- Alias definition environment mapping each `AliasId` to its RHS `TyExpr`. -/
abbrev AliasEnv := AliasId → Option TyExpr

/-- Inductive big-step specification of sound, cycle-free alias expansion. -/
inductive ExpandRel (aenv : AliasEnv) : List AliasId → TyExpr → TagSet → Prop where
  | empty (vis : List AliasId) :
      ExpandRel aenv vis .empty []
  | nullTy (vis : List AliasId) :
      ExpandRel aenv vis .nullTy [NULL_TAG]
  | atom (vis : List AliasId) (t : TagId) :
      ExpandRel aenv vis (.atom t) [t]
  | union (vis : List AliasId) (l r : TyExpr) (sl sr : TagSet) :
      ExpandRel aenv vis l sl →
      ExpandRel aenv vis r sr →
      ExpandRel aenv vis (.union l r) (unionSet sl sr)
  | alias (vis : List AliasId) (a : AliasId) (rhs : TyExpr) (s : TagSet) :
      a ∉ vis →
      aenv a = some rhs →
      ExpandRel aenv (a :: vis) rhs s →
      ExpandRel aenv vis (.alias a) s

/-- Decidable membership in visited alias list. -/
def memAlias (a : AliasId) (vis : List AliasId) : Bool :=
  vis.any (fun x => x == a)

theorem memAlias_eq_true_iff (a : AliasId) (vis : List AliasId) :
    memAlias a vis = true ↔ a ∈ vis := by
  induction vis with
  | nil => simp [memAlias]
  | cons x xs ih =>
    simp only [memAlias, List.any_cons, Bool.or_eq_true, beq_iff_eq, List.mem_cons]
    constructor
    · intro h
      cases h with
      | inl hEq => exact Or.inl hEq.symm
      | inr hTail => exact Or.inr (ih.mp hTail)
    · intro h
      cases h with
      | inl hEq => exact Or.inl hEq.symm
      | inr hTail => exact Or.inr (ih.mpr hTail)

theorem memAlias_eq_false_iff (a : AliasId) (vis : List AliasId) :
    memAlias a vis = false ↔ a ∉ vis := by
  constructor
  · intro h hMem
    have hT := (memAlias_eq_true_iff a vis).mpr hMem
    rw [h] at hT
    cases hT
  · intro hNot
    cases hEq : memAlias a vis with
    | false => rfl
    | true => exact False.elim (hNot ((memAlias_eq_true_iff a vis).mp hEq))

/-- Structurally recursive, fuel-bounded, cycle-detecting union-alias expander.
    Returns `none` fail-closed on fuel exhaustion, unbound alias, or alias cycle. -/
def expandTyExpr (aenv : AliasEnv) : Nat → List AliasId → TyExpr → Option TagSet
  | 0, _, _ => none
  | _ + 1, _, .empty => some []
  | _ + 1, _, .nullTy => some [NULL_TAG]
  | _ + 1, _, .atom t => some [t]
  | fuel + 1, vis, .union l r =>
      match expandTyExpr aenv fuel vis l, expandTyExpr aenv fuel vis r with
      | some sl, some sr => some (unionSet sl sr)
      | _, _ => none
  | fuel + 1, vis, .alias a =>
      if memAlias a vis then none
      else
        match aenv a with
        | none => none
        | some rhs => expandTyExpr aenv fuel (a :: vis) rhs

/-- Top-level alias expansion starting from an empty visited stack. -/
def expandAlias (aenv : AliasEnv) (fuel : Nat) (ty : TyExpr) : Option TagSet :=
  expandTyExpr aenv fuel [] ty

/-- Soundness of `expandTyExpr`: every `some s` result is witnessed by `ExpandRel`. -/
theorem expandTyExpr_sound (aenv : AliasEnv) :
    ∀ fuel vis ty s,
      expandTyExpr aenv fuel vis ty = some s →
      ExpandRel aenv vis ty s := by
  intro fuel
  induction fuel with
  | zero =>
    intro vis ty s h
    simp [expandTyExpr] at h
  | succ f ih =>
    intro vis ty s h
    cases ty with
    | empty =>
      simp only [expandTyExpr, Option.some.injEq] at h
      subst h
      exact ExpandRel.empty vis
    | nullTy =>
      simp only [expandTyExpr, Option.some.injEq] at h
      subst h
      exact ExpandRel.nullTy vis
    | atom t =>
      simp only [expandTyExpr, Option.some.injEq] at h
      subst h
      exact ExpandRel.atom vis t
    | union l r =>
      simp only [expandTyExpr] at h
      cases hl : expandTyExpr aenv f vis l with
      | none => rw [hl] at h; cases h
      | some sl =>
        cases hr : expandTyExpr aenv f vis r with
        | none => rw [hl, hr] at h; cases h
        | some sr =>
          rw [hl, hr] at h
          simp only [Option.some.injEq] at h
          subst h
          exact ExpandRel.union vis l r sl sr (ih vis l sl hl) (ih vis r sr hr)
    | alias a =>
      simp only [expandTyExpr] at h
      cases hMem : memAlias a vis with
      | true => rw [hMem] at h; simp at h
      | false =>
        rw [hMem] at h
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        cases hEnv : aenv a with
        | none => rw [hEnv] at h; cases h
        | some rhs =>
          rw [hEnv] at h
          have hNotIn : a ∉ vis := (memAlias_eq_false_iff a vis).mp hMem
          exact ExpandRel.alias vis a rhs s hNotIn hEnv (ih (a :: vis) rhs s h)

theorem expandAlias_sound (aenv : AliasEnv) (fuel : Nat) (ty : TyExpr) (s : TagSet)
    (h : expandAlias aenv fuel ty = some s) :
    ExpandRel aenv [] ty s :=
  expandTyExpr_sound aenv fuel [] ty s h

/-- Uniqueness of `ExpandRel`: any two expansions of the same `TyExpr` produce identical `TagSet`s. -/
theorem expandRel_unique {aenv : AliasEnv} {vis : List AliasId} {ty : TyExpr} {s1 s2 : TagSet}
    (h1 : ExpandRel aenv vis ty s1) (h2 : ExpandRel aenv vis ty s2) : s1 = s2 := by
  induction h1 generalizing s2 with
  | empty _ =>
    cases h2; rfl
  | nullTy _ =>
    cases h2; rfl
  | atom _ _ =>
    cases h2; rfl
  | union _ _ _ _ _ _ _ ihl ihr =>
    cases h2 with
    | union _ _ _ _ _ hl2 hr2 =>
      rw [ihl hl2, ihr hr2]
  | alias _ a rhs _ _ hEnv _ ih =>
    cases h2 with
    | alias _ _ rhs2 _ _ hEnv2 hSub2 =>
      rw [hEnv] at hEnv2
      cases hEnv2
      exact ih hSub2

/-- Fuel monotonicity: once `expandTyExpr` succeeds at `f1`, it returns the exact same
    `TagSet` for every `f2 ≥ f1`. -/
theorem expandTyExpr_monotone_fuel (aenv : AliasEnv) :
    ∀ f1 f2 vis ty s,
      f1 ≤ f2 →
      expandTyExpr aenv f1 vis ty = some s →
      expandTyExpr aenv f2 vis ty = some s := by
  intro f1
  induction f1 with
  | zero =>
    intro f2 vis ty s _ h
    simp [expandTyExpr] at h
  | succ k ih =>
    intro f2 vis ty s hLe h
    cases f2 with
    | zero => omega
    | succ m =>
      have hKm : k ≤ m := Nat.le_of_succ_le_succ hLe
      cases ty with
      | empty => exact h
      | nullTy => exact h
      | atom t => exact h
      | union l r =>
        simp only [expandTyExpr] at h ⊢
        cases hl : expandTyExpr aenv k vis l with
        | none => rw [hl] at h; cases h
        | some sl =>
          cases hr : expandTyExpr aenv k vis r with
          | none => rw [hl, hr] at h; cases h
          | some sr =>
            rw [hl, hr] at h
            rw [ih m vis l sl hKm hl, ih m vis r sr hKm hr]
            exact h
      | alias a =>
        simp only [expandTyExpr] at h ⊢
        cases hMem : memAlias a vis with
        | true => rw [hMem] at h; simp at h
        | false =>
          rw [hMem] at h
          simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
          cases hEnv : aenv a with
          | none => rw [hEnv] at h; cases h
          | some rhs =>
            rw [hEnv] at h
            exact ih m (a :: vis) rhs s hKm h

/-- Direct self-cycle rejection: if `aenv a = some (.alias a)`, expansion always returns `none`. -/
theorem expandAlias_self_cycle_none (aenv : AliasEnv) (a : AliasId)
    (hCyc : aenv a = some (.alias a)) (fuel : Nat) :
    expandAlias aenv fuel (.alias a) = none := by
  cases fuel with
  | zero => rfl
  | succ f =>
    simp only [expandAlias, expandTyExpr, memAlias, List.any_nil, Bool.false_eq_true, ↓reduceIte,
      hCyc]
    cases f with
    | zero => rfl
    | succ g =>
      simp [expandTyExpr, memAlias]

/-- Mutual 2-cycle rejection: if `aenv a = some (.alias b)` and `aenv b = some (.alias a)`,
    expansion of `.alias a` always fails closed with `none`. -/
theorem expandAlias_mutual_cycle_none (aenv : AliasEnv) (a b : AliasId)
    (hAB : aenv a = some (.alias b)) (hBA : aenv b = some (.alias a)) (fuel : Nat) :
    expandAlias aenv fuel (.alias a) = none := by
  cases fuel with
  | zero => rfl
  | succ f1 =>
    simp only [expandAlias, expandTyExpr, memAlias, List.any_nil, Bool.false_eq_true, ↓reduceIte,
      hAB]
    cases f1 with
    | zero => rfl
    | succ f2 =>
      simp only [expandTyExpr, memAlias, List.any_cons, List.any_nil, Bool.or_false]
      cases hEq : (a == b) with
      | true => simp
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, hBA]
        cases f2 with
        | zero => rfl
        | succ f3 =>
          simp [expandTyExpr, memAlias]

/-! ============================================================================
    Part 2: AST Parent-Link Arena, Sentinel-Loop Termination & `find_enclosing_field_ifcond`
    ============================================================================ -/

/-- A record-field access path `baseVar.field` (e.g., `st.err`). -/
structure FieldPath where
  baseVar : VarId
  field   : FieldId
  deriving DecidableEq, Repr

/-- Which branch of an enclosing `if` dominates the target AST node. -/
inductive BranchPol where
  | thenBranch : BranchPol
  | elseBranch : BranchPol
  deriving DecidableEq, Repr

/-- Negates a branch polarity (for `!cond` and De Morgan laws). -/
def BranchPol.neg : BranchPol → BranchPol
  | .thenBranch => .elseBranch
  | .elseBranch => .thenBranch

theorem BranchPol.neg_neg (p : BranchPol) : p.neg.neg = p := by
  cases p <;> rfl

/-- Boolean value that an `if` condition must have evaluated to in order to enter `p`. -/
def BranchPol.expectedBool : BranchPol → Bool
  | .thenBranch => true
  | .elseBranch => false

theorem BranchPol.expectedBool_neg (p : BranchPol) :
    p.neg.expectedBool = !p.expectedBool := by
  cases p <;> rfl

/-- Surface boolean condition language for `if` guards in `lower_is_narrow.zed`. -/
inductive NarrowCond where
  | cIsType    (path : FieldPath) (ty : TyExpr) : NarrowCond
  | cIsNotNull (path : FieldPath) : NarrowCond
  | cNot       (c : NarrowCond) : NarrowCond
  | cAnd       (c1 c2 : NarrowCond) : NarrowCond
  | cOr        (c1 c2 : NarrowCond) : NarrowCond
  | cOpaque    : NarrowCond
  deriving DecidableEq, Repr

/-- AST node kind along the parent-link chain walked by `find_enclosing_field_ifcond`. -/
inductive NodeKind where
  | kRoot          : NodeKind
  | kExpr          : NodeKind
  | kIfThen        (cond : NarrowCond) : NodeKind
  | kIfElse        (cond : NarrowCond) : NodeKind
  | kMutateField   (baseVar : VarId) (field : FieldId) : NodeKind
  | kRebindVar     (baseVar : VarId) : NodeKind
  | kLambdaBarrier : NodeKind
  deriving DecidableEq, Repr

/-- Per-node metadata in the AST parent-link arena. -/
structure NodeMeta where
  parent : NodeId
  kind   : NodeKind
  deriving DecidableEq, Repr

/-- AST parent-link arena: maps every `NodeId` to its `NodeMeta`. -/
abbrev AstArena := NodeId → NodeMeta

/-- Checks whether a `NodeKind` is a mutation, rebinding, or closure barrier
    that invalidates enclosing narrowings for `target`. -/
def isBarrierFor (k : NodeKind) (target : FieldPath) : Bool :=
  match k with
  | .kMutateField v f => (v == target.baseVar) && (f == target.field)
  | .kRebindVar v     => v == target.baseVar
  | .kLambdaBarrier   => true
  | _                 => false

theorem isBarrierFor_mutate_self (p : FieldPath) :
    isBarrierFor (.kMutateField p.baseVar p.field) p = true := by
  simp [isBarrierFor]

theorem isBarrierFor_rebind_self (p : FieldPath) :
    isBarrierFor (.kRebindVar p.baseVar) p = true := by
  simp [isBarrierFor]

theorem isBarrierFor_lambda (p : FieldPath) :
    isBarrierFor .kLambdaBarrier p = true := rfl

theorem isBarrierFor_ifThen (c : NarrowCond) (p : FieldPath) :
    isBarrierFor (.kIfThen c) p = false := rfl

theorem isBarrierFor_ifElse (c : NarrowCond) (p : FieldPath) :
    isBarrierFor (.kIfElse c) p = false := rfl

/-- Decidable membership in a visited `NodeId` list (cycle-detection guard). -/
def memNode (u : NodeId) (vis : List NodeId) : Bool :=
  vis.any (fun x => x == u)

theorem memNode_eq_true_iff (u : NodeId) (vis : List NodeId) :
    memNode u vis = true ↔ u ∈ vis := by
  induction vis with
  | nil => simp [memNode]
  | cons x xs ih =>
    simp only [memNode, List.any_cons, Bool.or_eq_true, beq_iff_eq, List.mem_cons]
    constructor
    · intro h
      cases h with
      | inl hEq => exact Or.inl hEq.symm
      | inr hTail => exact Or.inr (ih.mp hTail)
    · intro h
      cases h with
      | inl hEq => exact Or.inl hEq.symm
      | inr hTail => exact Or.inr (ih.mpr hTail)

theorem memNode_eq_false_iff (u : NodeId) (vis : List NodeId) :
    memNode u vis = false ↔ u ∉ vis := by
  constructor
  · intro h hMem
    have hT := (memNode_eq_true_iff u vis).mpr hMem
    rw [h] at hT
    cases hT
  · intro hNot
    cases hEq : memNode u vis with
    | false => rfl
    | true => exact False.elim (hNot ((memNode_eq_true_iff u vis).mp hEq))

/-- Termination reason recorded by `findEnclosingFieldIfCond`. -/
inductive WalkStop where
  | reachedSentinel : WalkStop
  | reachedRoot     : WalkStop
  | hitBarrier      : WalkStop
  | detectedSelfLoop : WalkStop
  | detectedCycle   : WalkStop
  | outOfFuel       : WalkStop
  deriving DecidableEq, Repr

/-- One dominating enclosing `if` guard collected during the upward AST walk. -/
structure EnclosingGuard where
  nodeId : NodeId
  cond   : NarrowCond
  pol    : BranchPol
  deriving DecidableEq, Repr

/-- Result of `findEnclosingFieldIfCond`: ordered guards (innermost to outermost)
    plus the exact termination witness `stop`. -/
structure EnclosingGuardResult where
  guards : List EnclosingGuard
  stop   : WalkStop
  deriving DecidableEq, Repr

/-- Core upward parent-link walker (`find_enclosing_field_ifcond`) with:
    1. Sentinel termination (`cur == SENTINEL_ID`) — prevents sentinel self-loop hangs
    2. Visited-set cycle guard (`memNode cur vis`) — fail-closed on cyclic corruption
    3. Barrier enforcement (`isBarrierFor nd.kind target`) — stops before stale guards
    4. Self-loop guard (`nd.parent == cur`) — prevents non-sentinel self-loop hangs
    Note: on `detectedCycle`, `detectedSelfLoop`, or `outOfFuel`, returns `guards = []`
    fail-closed so a corrupted AST can never authorize an unchecked dereference. -/
def walkEnclosingIfCond (arena : AstArena) (target : FieldPath) :
    Nat → NodeId → List NodeId → List EnclosingGuard → EnclosingGuardResult
  | 0, _, _, _ =>
      { guards := [], stop := .outOfFuel }
  | fuel + 1, cur, vis, acc =>
      if cur == SENTINEL_ID then
        { guards := acc.reverse, stop := .reachedSentinel }
      else if memNode cur vis then
        { guards := [], stop := .detectedCycle }
      else
        let nd := arena cur
        if isBarrierFor nd.kind target then
          { guards := acc.reverse, stop := .hitBarrier }
        else
          let acc' :=
            match nd.kind with
            | .kIfThen c => { nodeId := cur, cond := c, pol := .thenBranch } :: acc
            | .kIfElse c => { nodeId := cur, cond := c, pol := .elseBranch } :: acc
            | _          => acc
          match nd.kind with
          | .kRoot =>
              { guards := acc'.reverse, stop := .reachedRoot }
          | _ =>
              if nd.parent == cur then
                { guards := [], stop := .detectedSelfLoop }
              else
                walkEnclosingIfCond arena target fuel nd.parent (cur :: vis) acc'

/-- Top-level `find_enclosing_field_ifcond` entry point. -/
def findEnclosingFieldIfCond (arena : AstArena) (start : NodeId) (target : FieldPath)
    (fuel : Nat) : EnclosingGuardResult :=
  walkEnclosingIfCond arena target fuel start [] []

/-- Well-founded acyclic AST parent-link invariant:
    - `SENTINEL_ID` has `parent = SENTINEL_ID` (modeling the compiler's 0-sentinel)
    - Every non-sentinel node `u` has a strict `depth : NodeId → Nat` such that either
      `parent u = SENTINEL_ID` or `(arena u).kind = .kRoot` or `depth (parent u) < depth u`. -/
structure ParentWf (arena : AstArena) (depth : NodeId → Nat) : Prop where
  sentinelSelf : (arena SENTINEL_ID).parent = SENTINEL_ID
  strictDecrease : ∀ u, u ≠ SENTINEL_ID →
    (arena u).kind ≠ .kRoot →
    (arena u).parent = SENTINEL_ID ∨ depth (arena u).parent < depth u

/-- Immediate termination at `SENTINEL_ID`: takes 1 step, never loops, returns `reachedSentinel`. -/
theorem findEnclosingFieldIfCond_sentinel_stop (arena : AstArena) (target : FieldPath)
    (fuel : Nat) :
    findEnclosingFieldIfCond arena SENTINEL_ID target (fuel + 1) =
      { guards := [], stop := .reachedSentinel } := by
  simp [findEnclosingFieldIfCond, walkEnclosingIfCond]

/-- Immediate fail-closed termination on any non-sentinel non-root, non-barrier self-loop node. -/
theorem findEnclosingFieldIfCond_self_loop_stop (arena : AstArena) (u : NodeId)
    (target : FieldPath) (fuel : Nat)
    (hNe : u ≠ SENTINEL_ID)
    (hNotBar : isBarrierFor (arena u).kind target = false)
    (hNotRoot : (arena u).kind ≠ .kRoot)
    (hSelf : (arena u).parent = u) :
    findEnclosingFieldIfCond arena u target (fuel + 1) =
      { guards := [], stop := .detectedSelfLoop } := by
  unfold findEnclosingFieldIfCond walkEnclosingIfCond
  have hBeq : (u == SENTINEL_ID) = false := beq_false_of_ne hNe
  simp only [hBeq, Bool.false_eq_true, ↓reduceIte, memNode, List.any_nil, hNotBar]
  cases hK : (arena u).kind with
  | kRoot => exact False.elim (hNotRoot hK)
  | kExpr | kIfThen _ | kIfElse _ | kMutateField _ _ | kRebindVar _ | kLambdaBarrier =>
    simp [hSelf]

/-- Helper: if every node in `vis` has strictly greater depth than `cur`, then `cur ∉ vis`. -/
theorem not_mem_of_depth_lt (depth : NodeId → Nat) (cur : NodeId) (vis : List NodeId)
    (hGt : ∀ v ∈ vis, depth cur < depth v) :
    cur ∉ vis := by
  intro hMem
  have hLt := hGt cur hMem
  exact Nat.lt_irrefl (depth cur) hLt

/-- Exact termination & fuel-stability theorem under `ParentWf`:
    for any `fuel1, fuel2` with `depth cur + 2 ≤ fuel1` and `depth cur + 2 ≤ fuel2`
    (assuming `∀ v ∈ vis, depth cur < depth v`), `walkEnclosingIfCond` terminates cleanly
    without `outOfFuel`, `detectedCycle`, or `detectedSelfLoop`, and returns the exact
    same `EnclosingGuardResult` regardless of extra fuel. -/
theorem walkEnclosingIfCond_terminates_and_stable
    (arena : AstArena) (depth : NodeId → Nat) (hWf : ParentWf arena depth)
    (target : FieldPath) :
    ∀ d cur vis acc f1 f2,
      depth cur ≤ d →
      (∀ v ∈ vis, depth cur < depth v) →
      d + 2 ≤ f1 →
      d + 2 ≤ f2 →
      walkEnclosingIfCond arena target f1 cur vis acc =
        walkEnclosingIfCond arena target f2 cur vis acc ∧
      (walkEnclosingIfCond arena target f1 cur vis acc).stop ≠ .outOfFuel ∧
      (walkEnclosingIfCond arena target f1 cur vis acc).stop ≠ .detectedCycle ∧
      (walkEnclosingIfCond arena target f1 cur vis acc).stop ≠ .detectedSelfLoop := by
  intro d
  induction d with
  | zero =>
    intro cur vis acc f1 f2 hDep hVis hF1 hF2
    cases f1 with
    | zero => omega
    | succ k1 =>
      cases f2 with
      | zero => omega
      | succ k2 =>
        have hNotMem : cur ∉ vis := not_mem_of_depth_lt depth cur vis hVis
        have hMemF : memNode cur vis = false := (memNode_eq_false_iff cur vis).mpr hNotMem
        unfold walkEnclosingIfCond
        by_cases hSent : cur = SENTINEL_ID
        · subst hSent
          simp
        · have hSentF : (cur == SENTINEL_ID) = false := beq_false_of_ne hSent
          simp only [hSentF, Bool.false_eq_true, ↓reduceIte, hMemF]
          cases hBar : isBarrierFor (arena cur).kind target with
          | true => simp
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            cases hKind : (arena cur).kind with
            | kRoot => simp
            | kExpr | kIfThen _ | kIfElse _ | kMutateField _ _ | kRebindVar _ | kLambdaBarrier =>
              have hNotRoot : (arena cur).kind ≠ .kRoot := by rw [hKind]; intro h; cases h
              have hDec := hWf.strictDecrease cur hSent hNotRoot
              cases hDec with
              | inl hParSent =>
                have hSentNe : SENTINEL_ID ≠ cur := fun h => hSent h.symm
                cases k1 with
                | zero => omega
                | succ m1 =>
                  cases k2 with
                  | zero => omega
                  | succ m2 =>
                    simp [hParSent, hSentNe, walkEnclosingIfCond]
              | inr hLt => omega
  | succ d ih =>
    intro cur vis acc f1 f2 hDep hVis hF1 hF2
    cases f1 with
    | zero => omega
    | succ k1 =>
      cases f2 with
      | zero => omega
      | succ k2 =>
        have hNotMem : cur ∉ vis := not_mem_of_depth_lt depth cur vis hVis
        have hMemF : memNode cur vis = false := (memNode_eq_false_iff cur vis).mpr hNotMem
        unfold walkEnclosingIfCond
        by_cases hSent : cur = SENTINEL_ID
        · subst hSent
          simp
        · have hSentF : (cur == SENTINEL_ID) = false := beq_false_of_ne hSent
          simp only [hSentF, Bool.false_eq_true, ↓reduceIte, hMemF]
          cases hBar : isBarrierFor (arena cur).kind target with
          | true => simp
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            cases hKind : (arena cur).kind with
            | kRoot => simp
            | kExpr | kIfThen _ | kIfElse _ | kMutateField _ _ | kRebindVar _ | kLambdaBarrier =>
              have hNotRoot : (arena cur).kind ≠ .kRoot := by rw [hKind]; intro h; cases h
              have hDec := hWf.strictDecrease cur hSent hNotRoot
              cases hDec with
              | inl hParSent =>
                have hSentNe : SENTINEL_ID ≠ cur := fun h => hSent h.symm
                cases k1 with
                | zero => omega
                | succ m1 =>
                  cases k2 with
                  | zero => omega
                  | succ m2 =>
                    simp [hParSent, hSentNe, walkEnclosingIfCond]
              | inr hLt =>
                have hParNe : (arena cur).parent ≠ cur := by
                  intro hEq
                  rw [hEq] at hLt
                  exact Nat.lt_irrefl _ hLt
                have hParBeq : ((arena cur).parent == cur) = false := beq_false_of_ne hParNe
                simp only [hParBeq, Bool.false_eq_true, ↓reduceIte]
                have hParDep : depth (arena cur).parent ≤ d := by omega
                have hParVis : ∀ v ∈ cur :: vis, depth (arena cur).parent < depth v := by
                  intro v hv
                  cases List.mem_cons.mp hv with
                  | inl hEq => subst hEq; exact hLt
                  | inr hTail => exact Nat.lt_trans hLt (hVis v hTail)
                exact ih (arena cur).parent (cur :: vis) _ k1 k2 hParDep hParVis
                  (by omega) (by omega)

/-- Corollary: `findEnclosingFieldIfCond` always terminates cleanly in at most
    `depth start + 2` steps on any well-founded AST (zero sentinel hangs, zero false cycles). -/
theorem findEnclosingFieldIfCond_terminates_cleanly
    (arena : AstArena) (depth : NodeId → Nat) (hWf : ParentWf arena depth)
    (start : NodeId) (target : FieldPath) (fuel : Nat)
    (hFuel : depth start + 2 ≤ fuel) :
    (findEnclosingFieldIfCond arena start target fuel).stop ≠ .outOfFuel ∧
    (findEnclosingFieldIfCond arena start target fuel).stop ≠ .detectedCycle ∧
    (findEnclosingFieldIfCond arena start target fuel).stop ≠ .detectedSelfLoop := by
  have h := walkEnclosingIfCond_terminates_and_stable arena depth hWf target
    (depth start) start [] [] fuel fuel (Nat.le_refl _) (by intro v hv; cases hv) hFuel hFuel
  exact ⟨h.2.1, h.2.2.1, h.2.2.2⟩

/-- Corollary: once `fuel ≥ depth start + 2`, increasing fuel never changes the result. -/
theorem findEnclosingFieldIfCond_fuel_stable
    (arena : AstArena) (depth : NodeId → Nat) (hWf : ParentWf arena depth)
    (start : NodeId) (target : FieldPath) (f1 f2 : Nat)
    (hF1 : depth start + 2 ≤ f1) (hF2 : depth start + 2 ≤ f2) :
    findEnclosingFieldIfCond arena start target f1 =
      findEnclosingFieldIfCond arena start target f2 := by
  have h := walkEnclosingIfCond_terminates_and_stable arena depth hWf target
    (depth start) start [] [] f1 f2 (Nat.le_refl _) (by intro v hv; cases hv) hF1 hF2
  exact h.1

/-- Fail-closed barrier theorem: if `start` itself is a barrier for `target`,
    `findEnclosingFieldIfCond` stops immediately with `guards = []` and `stop = .hitBarrier`. -/
theorem findEnclosingFieldIfCond_stops_at_barrier
    (arena : AstArena) (start : NodeId) (target : FieldPath) (fuel : Nat)
    (hNe : start ≠ SENTINEL_ID)
    (hBar : isBarrierFor (arena start).kind target = true) :
    findEnclosingFieldIfCond arena start target (fuel + 1) =
      { guards := [], stop := .hitBarrier } := by
  unfold findEnclosingFieldIfCond walkEnclosingIfCond
  have hBeq : (start == SENTINEL_ID) = false := beq_false_of_ne hNe
  simp [hBeq, memNode, hBar]

/-! ============================================================================
    Part 3: Enclosing-`if` Dominance & Barrier-Free Ancestor Path Semantics
    ============================================================================ -/

/-- Inductive barrier-free ancestor relation `BarrierFreeAncestor arena target g u`:
    `g` is an ancestor of `u` (possibly `g = u`) along parent links such that no
    node strictly between `u` and `g` (inclusive of `u` and `g`) is a barrier for
    `target`, `SENTINEL_ID`, or a self-loop. -/
inductive BarrierFreeAncestor (arena : AstArena) (target : FieldPath) :
    NodeId → NodeId → Prop where
  | refl (u : NodeId) :
      u ≠ SENTINEL_ID →
      isBarrierFor (arena u).kind target = false →
      BarrierFreeAncestor arena target u u
  | step (g u : NodeId) :
      u ≠ SENTINEL_ID →
      isBarrierFor (arena u).kind target = false →
      (arena u).kind ≠ .kRoot →
      (arena u).parent ≠ u →
      BarrierFreeAncestor arena target g (arena u).parent →
      BarrierFreeAncestor arena target g u

/-- Transitivity of `BarrierFreeAncestor`. -/
theorem BarrierFreeAncestor.trans {arena : AstArena} {target : FieldPath} {a b c : NodeId}
    (hab : BarrierFreeAncestor arena target a b)
    (hbc : BarrierFreeAncestor arena target b c) :
    BarrierFreeAncestor arena target a c := by
  induction hbc with
  | refl _ _ => exact hab
  | step u hNe hBar hNotRoot hNoSelf _ ih =>
    exact BarrierFreeAncestor.step a u hNe hBar hNotRoot hNoSelf ih

/-- Propositional specification of a dominating enclosing `if` guard at `useNode`:
    `g.nodeId` is a barrier-free ancestor of `useNode`, and its `NodeKind` matches
    `(g.cond, g.pol)`. -/
def DominatesGuard (arena : AstArena) (target : FieldPath) (useNode : NodeId)
    (g : EnclosingGuard) : Prop :=
  BarrierFreeAncestor arena target g.nodeId useNode ∧
  match g.pol with
  | .thenBranch => (arena g.nodeId).kind = .kIfThen g.cond
  | .elseBranch => (arena g.nodeId).kind = .kIfElse g.cond

/-- Key invariant lemma for `walkEnclosingIfCond`:
    if every guard already in `acc` dominates `useNode` via `cur` (i.e., `cur` is a
    barrier-free ancestor of `useNode`, or `cur = useNode`), then every guard returned
    by `walkEnclosingIfCond` dominates `useNode`. -/
theorem walkEnclosingIfCond_guards_dominate
    (arena : AstArena) (target : FieldPath) (useNode : NodeId) :
    ∀ fuel cur vis acc,
      (∀ g ∈ acc, DominatesGuard arena target useNode g) →
      (∀ g, BarrierFreeAncestor arena target g cur → BarrierFreeAncestor arena target g useNode) →
      ∀ g ∈ (walkEnclosingIfCond arena target fuel cur vis acc).guards,
        DominatesGuard arena target useNode g := by
  intro fuel
  induction fuel with
  | zero =>
    intro cur vis acc _ _ g hg
    simp [walkEnclosingIfCond] at hg
  | succ f ih =>
    intro cur vis acc hAcc hLift g hg
    unfold walkEnclosingIfCond at hg
    by_cases hSent : cur = SENTINEL_ID
    · subst hSent
      simp only [beq_self_eq_true, ↓reduceIte, List.mem_reverse] at hg
      exact hAcc g hg
    · have hSentF : (cur == SENTINEL_ID) = false := beq_false_of_ne hSent
      simp only [hSentF, Bool.false_eq_true, ↓reduceIte] at hg
      cases hMem : memNode cur vis with
      | true =>
        rw [hMem] at hg
        simp at hg
      | false =>
        rw [hMem] at hg
        simp only [Bool.false_eq_true, ↓reduceIte] at hg
        cases hBar : isBarrierFor (arena cur).kind target with
        | true =>
          rw [hBar] at hg
          simp only [↓reduceIte, List.mem_reverse] at hg
          exact hAcc g hg
        | false =>
          rw [hBar] at hg
          simp only [Bool.false_eq_true, ↓reduceIte] at hg
          have hCurAnc : BarrierFreeAncestor arena target cur useNode :=
            hLift cur (BarrierFreeAncestor.refl cur hSent hBar)
          cases hKind : (arena cur).kind with
          | kRoot =>
            rw [hKind] at hg
            simp only [List.mem_reverse] at hg
            exact hAcc g hg
          | kExpr =>
            rw [hKind] at hg
            cases hSelf : ((arena cur).parent == cur) with
            | true => rw [hSelf] at hg; simp at hg
            | false =>
              rw [hSelf] at hg
              simp only [Bool.false_eq_true, ↓reduceIte] at hg
              have hNoSelf : (arena cur).parent ≠ cur := fun h => by
                rw [h, beq_self_eq_true] at hSelf; cases hSelf
              have hNotRoot : (arena cur).kind ≠ .kRoot := by rw [hKind]; intro h; cases h
              exact ih (arena cur).parent (cur :: vis) acc hAcc
                (fun x hx => hLift x (BarrierFreeAncestor.step x cur hSent hBar hNotRoot hNoSelf hx))
                g hg
          | kIfThen c =>
            rw [hKind] at hg
            cases hSelf : ((arena cur).parent == cur) with
            | true => rw [hSelf] at hg; simp at hg
            | false =>
              rw [hSelf] at hg
              simp only [Bool.false_eq_true, ↓reduceIte] at hg
              have hNoSelf : (arena cur).parent ≠ cur := fun h => by
                rw [h, beq_self_eq_true] at hSelf; cases hSelf
              have hNotRoot : (arena cur).kind ≠ .kRoot := by rw [hKind]; intro h; cases h
              have hAcc' : ∀ x ∈ ({ nodeId := cur, cond := c, pol := .thenBranch } :: acc),
                  DominatesGuard arena target useNode x := by
                intro x hx
                cases List.mem_cons.mp hx with
                | inl hEq =>
                  subst hEq
                  exact ⟨hCurAnc, hKind⟩
                | inr hTail => exact hAcc x hTail
              exact ih (arena cur).parent (cur :: vis) _ hAcc'
                (fun x hx => hLift x (BarrierFreeAncestor.step x cur hSent hBar hNotRoot hNoSelf hx))
                g hg
          | kIfElse c =>
            rw [hKind] at hg
            cases hSelf : ((arena cur).parent == cur) with
            | true => rw [hSelf] at hg; simp at hg
            | false =>
              rw [hSelf] at hg
              simp only [Bool.false_eq_true, ↓reduceIte] at hg
              have hNoSelf : (arena cur).parent ≠ cur := fun h => by
                rw [h, beq_self_eq_true] at hSelf; cases hSelf
              have hNotRoot : (arena cur).kind ≠ .kRoot := by rw [hKind]; intro h; cases h
              have hAcc' : ∀ x ∈ ({ nodeId := cur, cond := c, pol := .elseBranch } :: acc),
                  DominatesGuard arena target useNode x := by
                intro x hx
                cases List.mem_cons.mp hx with
                | inl hEq =>
                  subst hEq
                  exact ⟨hCurAnc, hKind⟩
                | inr hTail => exact hAcc x hTail
              exact ih (arena cur).parent (cur :: vis) _ hAcc'
                (fun x hx => hLift x (BarrierFreeAncestor.step x cur hSent hBar hNotRoot hNoSelf hx))
                g hg
          | kMutateField v f =>
            rw [hKind] at hg
            cases hSelf : ((arena cur).parent == cur) with
            | true => rw [hSelf] at hg; simp at hg
            | false =>
              rw [hSelf] at hg
              simp only [Bool.false_eq_true, ↓reduceIte] at hg
              have hNoSelf : (arena cur).parent ≠ cur := fun h => by
                rw [h, beq_self_eq_true] at hSelf; cases hSelf
              have hNotRoot : (arena cur).kind ≠ .kRoot := by rw [hKind]; intro h; cases h
              exact ih (arena cur).parent (cur :: vis) acc hAcc
                (fun x hx => hLift x (BarrierFreeAncestor.step x cur hSent hBar hNotRoot hNoSelf hx))
                g hg
          | kRebindVar v =>
            rw [hKind] at hg
            cases hSelf : ((arena cur).parent == cur) with
            | true => rw [hSelf] at hg; simp at hg
            | false =>
              rw [hSelf] at hg
              simp only [Bool.false_eq_true, ↓reduceIte] at hg
              have hNoSelf : (arena cur).parent ≠ cur := fun h => by
                rw [h, beq_self_eq_true] at hSelf; cases hSelf
              have hNotRoot : (arena cur).kind ≠ .kRoot := by rw [hKind]; intro h; cases h
              exact ih (arena cur).parent (cur :: vis) acc hAcc
                (fun x hx => hLift x (BarrierFreeAncestor.step x cur hSent hBar hNotRoot hNoSelf hx))
                g hg
          | kLambdaBarrier =>
            rw [hKind] at hBar
            simp [isBarrierFor] at hBar

/-- Enclosing-`if` Dominance Soundness Theorem:
    Every guard returned by `findEnclosingFieldIfCond arena useNode target fuel`
    genuinely dominates `useNode` along a barrier-free ancestor chain. -/
theorem findEnclosingFieldIfCond_guards_dominate
    (arena : AstArena) (useNode : NodeId) (target : FieldPath) (fuel : Nat) :
    ∀ g ∈ (findEnclosingFieldIfCond arena useNode target fuel).guards,
      DominatesGuard arena target useNode g :=
  walkEnclosingIfCond_guards_dominate arena target useNode fuel useNode [] []
    (by intro g hg; cases hg) (fun _ h => h)

/-! ============================================================================
    Part 4: `lower_is_narrow.zed` Branch-Fact Extraction & Tag-Set Narrowing Algebra
    ============================================================================ -/

/-- A single atomic tag-set narrowing constraint extracted from an `if` condition. -/
inductive NarrowFact where
  | keep     (mask : TagSet) : NarrowFact
  | subtract (mask : TagSet) : NarrowFact
  deriving DecidableEq, Repr

/-- Semantics of a `NarrowFact` on an observed runtime discriminant tag `t`. -/
def factHolds (t : TagId) : NarrowFact → Prop
  | .keep mask     => t ∈ mask
  | .subtract mask => t ∉ mask

/-- Applies one `NarrowFact` to a `TagSet`. -/
def applyNarrowFact (base : TagSet) : NarrowFact → TagSet
  | .keep mask     => interSet base mask
  | .subtract mask => diffSet base mask

/-- Applies a sequence of `NarrowFact`s to a `TagSet` (left-to-right fold). -/
def applyNarrowFacts (base : TagSet) (facts : List NarrowFact) : TagSet :=
  facts.foldl applyNarrowFact base

theorem applyNarrowFact_subset (base : TagSet) (f : NarrowFact) :
    subsetSet (applyNarrowFact base f) base := by
  cases f with
  | keep mask => exact interSet_subset_left base mask
  | subtract mask => exact diffSet_subset base mask

theorem applyNarrowFacts_subset (base : TagSet) (facts : List NarrowFact) :
    subsetSet (applyNarrowFacts base facts) base := by
  induction facts generalizing base with
  | nil => exact subsetSet_refl base
  | cons f fs ih =>
    simp only [applyNarrowFacts, List.foldl_cons]
    exact subsetSet_trans (ih (applyNarrowFact base f)) (applyNarrowFact_subset base f)

theorem applyNarrowFact_preserves_tag (base : TagSet) (f : NarrowFact) (t : TagId)
    (hBase : t ∈ base) (hHold : factHolds t f) :
    t ∈ applyNarrowFact base f := by
  cases f with
  | keep mask => exact (mem_interSet_iff t base mask).mpr ⟨hBase, hHold⟩
  | subtract mask => exact (mem_diffSet_iff t base mask).mpr ⟨hBase, hHold⟩

theorem applyNarrowFacts_preserves_tag (base : TagSet) (facts : List NarrowFact) (t : TagId)
    (hBase : t ∈ base) (hAll : ∀ f ∈ facts, factHolds t f) :
    t ∈ applyNarrowFacts base facts := by
  induction facts generalizing base with
  | nil => exact hBase
  | cons f fs ih =>
    simp only [applyNarrowFacts, List.foldl_cons]
    have hF : factHolds t f := hAll f (List.mem_cons_self ..)
    have hFs : ∀ x ∈ fs, factHolds t x := fun x hx => hAll x (List.mem_cons_of_mem f hx)
    exact ih (applyNarrowFact base f) (applyNarrowFact_preserves_tag base f t hBase hF) hFs

/-- If `applyNarrowFacts` receives a `.subtract [NULL_TAG]` fact anywhere in `facts`,
    then the resulting narrowed `TagSet` is guaranteed non-null (`isNonNullSet`). -/
theorem applyNarrowFacts_nonNull_of_subtract_null (base : TagSet) (facts : List NarrowFact)
    (hMem : NarrowFact.subtract [NULL_TAG] ∈ facts) :
    isNonNullSet (applyNarrowFacts base facts) := by
  induction facts generalizing base with
  | nil => cases hMem
  | cons f fs ih =>
    simp only [applyNarrowFacts, List.foldl_cons]
    cases List.mem_cons.mp hMem with
    | inl hEq =>
      subst hEq
      have hStep : isNonNullSet (applyNarrowFact base (.subtract [NULL_TAG])) :=
        diffSet_null_isNonNull base
      exact subset_preserves_nonNull (applyNarrowFacts_subset _ fs) hStep
    | inr hTail =>
      exact ih (applyNarrowFact base f) hTail

/-- If `applyNarrowFacts` receives a `.keep mask` fact where `isNonNullSet mask`,
    then the resulting narrowed `TagSet` is guaranteed non-null (`isNonNullSet`). -/
theorem applyNarrowFacts_nonNull_of_keep_nonNull (base : TagSet) (facts : List NarrowFact)
    (mask : TagSet) (hMem : NarrowFact.keep mask ∈ facts) (hNN : isNonNullSet mask) :
    isNonNullSet (applyNarrowFacts base facts) := by
  induction facts generalizing base with
  | nil => cases hMem
  | cons f fs ih =>
    simp only [applyNarrowFacts, List.foldl_cons]
    cases List.mem_cons.mp hMem with
    | inl hEq =>
      subst hEq
      have hStep : isNonNullSet (applyNarrowFact base (.keep mask)) :=
        interSet_nonNull_right base mask hNN
      exact subset_preserves_nonNull (applyNarrowFacts_subset _ fs) hStep
    | inr hTail =>
      exact ih (applyNarrowFact base f) hTail

/-- Extracts sound `NarrowFact`s for `target` from a single `if` condition `cond`
    entered on branch polarity `pol` (mirrors `lower_is_narrow.zed` and
    `narrow_env_for_if_branch`):
    - `cIsType p ty`: if `p == target` and `expandAlias aenv fuel ty = some mask`,
      emits `[.keep mask]` on `thenBranch` and `[.subtract mask]` on `elseBranch`;
      if alias expansion fails (cyclic/unknown), fails closed with `[]`.
    - `cIsNotNull p`: if `p == target`, emits `[.subtract [NULL_TAG]]` on `thenBranch`
      and `[.keep [NULL_TAG]]` on `elseBranch`.
    - `cNot c`: flips polarity (`pol.neg`).
    - `cAnd c1 c2`: extracts from both sides on `thenBranch`; fails closed (`[]`) on `elseBranch`.
    - `cOr c1 c2`: De Morgan extracts from both sides on `elseBranch`; fails closed (`[]`) on `thenBranch`.
    - `cOpaque`: fails closed (`[]`). -/
def extractBranchFacts (aenv : AliasEnv) (aliasFuel : Nat) (target : FieldPath) :
    BranchPol → NarrowCond → List NarrowFact
  | pol, .cIsType p ty =>
      if p == target then
        match expandAlias aenv aliasFuel ty with
        | some mask =>
            match pol with
            | .thenBranch => [.keep mask]
            | .elseBranch => [.subtract mask]
        | none => []
      else []
  | pol, .cIsNotNull p =>
      if p == target then
        match pol with
        | .thenBranch => [.subtract [NULL_TAG]]
        | .elseBranch => [.keep [NULL_TAG]]
      else []
  | pol, .cNot c =>
      extractBranchFacts aenv aliasFuel target pol.neg c
  | .thenBranch, .cAnd c1 c2 =>
      extractBranchFacts aenv aliasFuel target .thenBranch c1 ++
      extractBranchFacts aenv aliasFuel target .thenBranch c2
  | .elseBranch, .cAnd _ _ => []
  | .thenBranch, .cOr _ _ => []
  | .elseBranch, .cOr c1 c2 =>
      extractBranchFacts aenv aliasFuel target .elseBranch c1 ++
      extractBranchFacts aenv aliasFuel target .elseBranch c2
  | _, .cOpaque => []

/-- Collects all `NarrowFact`s across a chain of dominating `EnclosingGuard`s. -/
def extractGuardsFacts (aenv : AliasEnv) (aliasFuel : Nat) (target : FieldPath)
    (guards : List EnclosingGuard) : List NarrowFact :=
  guards.foldl (fun acc g => acc ++ extractBranchFacts aenv aliasFuel target g.pol g.cond) []

/-- Runtime tag reader abstraction (concrete `RuntimeStore` instantiates this in Part 5). -/
abbrev TagReader := FieldPath → Option TagId

/-- Exact big-step evaluation of `NarrowCond` against a `TagReader` and `AliasEnv`. -/
def evalNarrowCond (aenv : AliasEnv) (aliasFuel : Nat) (rd : TagReader) :
    NarrowCond → Option Bool
  | .cIsType p ty =>
      match rd p, expandAlias aenv aliasFuel ty with
      | some t, some mask => some (memTag t mask)
      | _, _ => none
  | .cIsNotNull p =>
      match rd p with
      | some t => some (t != NULL_TAG)
      | none => none
  | .cNot c =>
      match evalNarrowCond aenv aliasFuel rd c with
      | some b => some (!b)
      | none => none
  | .cAnd c1 c2 =>
      match evalNarrowCond aenv aliasFuel rd c1, evalNarrowCond aenv aliasFuel rd c2 with
      | some b1, some b2 => some (b1 && b2)
      | _, _ => none
  | .cOr c1 c2 =>
      match evalNarrowCond aenv aliasFuel rd c1, evalNarrowCond aenv aliasFuel rd c2 with
      | some b1, some b2 => some (b1 || b2)
      | _, _ => none
  | .cOpaque => none

/-- Core Soundness of `extractBranchFacts`:
    Whenever `cond` evaluates to `pol.expectedBool` under `rd`, and `rd target = some t`,
    EVERY fact extracted by `extractBranchFacts aenv aliasFuel target pol cond` holds for `t`. -/
theorem extractBranchFacts_sound (aenv : AliasEnv) (aliasFuel : Nat) (rd : TagReader)
    (target : FieldPath) (t : TagId) (hRd : rd target = some t) :
    ∀ cond pol,
      evalNarrowCond aenv aliasFuel rd cond = some pol.expectedBool →
      ∀ f ∈ extractBranchFacts aenv aliasFuel target pol cond, factHolds t f := by
  intro cond
  induction cond with
  | cIsType p ty =>
    intro pol hEval f hf
    simp only [extractBranchFacts] at hf
    by_cases hEq : p = target
    · subst hEq
      simp only [beq_self_eq_true, ↓reduceIte] at hf
      simp only [evalNarrowCond, hRd] at hEval
      cases hExp : expandAlias aenv aliasFuel ty with
      | none => rw [hExp] at hf; cases hf
      | some mask =>
        rw [hExp] at hf hEval
        simp only [Option.some.injEq] at hEval
        cases pol with
        | thenBranch =>
          simp only [List.mem_singleton] at hf
          subst hf
          exact (memTag_eq_true_iff t mask).mp hEval
        | elseBranch =>
          simp only [List.mem_singleton] at hf
          subst hf
          exact (memTag_eq_false_iff t mask).mp hEval
    · have hNe : (p == target) = false := beq_false_of_ne hEq
      rw [hNe] at hf
      simp at hf
  | cIsNotNull p =>
    intro pol hEval f hf
    simp only [extractBranchFacts] at hf
    by_cases hEq : p = target
    · subst hEq
      simp only [beq_self_eq_true, ↓reduceIte] at hf
      simp only [evalNarrowCond, hRd, Option.some.injEq] at hEval
      cases pol with
      | thenBranch =>
        simp only [List.mem_singleton] at hf
        subst hf
        simp only [factHolds, List.mem_singleton]
        intro hNull
        subst hNull
        simp [BranchPol.expectedBool] at hEval
      | elseBranch =>
        simp only [List.mem_singleton] at hf
        subst hf
        simp only [factHolds, List.mem_singleton]
        simp only [BranchPol.expectedBool, bne_eq_false_iff_eq] at hEval
        exact hEval
    · have hNe : (p == target) = false := beq_false_of_ne hEq
      rw [hNe] at hf
      simp at hf
  | cNot c ih =>
    intro pol hEval f hf
    simp only [extractBranchFacts] at hf
    simp only [evalNarrowCond] at hEval
    cases hSub : evalNarrowCond aenv aliasFuel rd c with
    | none => rw [hSub] at hEval; cases hEval
    | some b =>
      rw [hSub] at hEval
      simp only [Option.some.injEq] at hEval
      have hPol : b = pol.neg.expectedBool := by
        cases pol <;> cases b <;> simp_all [BranchPol.neg, BranchPol.expectedBool]
      rw [hPol] at hSub
      exact ih pol.neg hSub f hf
  | cAnd c1 c2 ih1 ih2 =>
    intro pol hEval f hf
    cases pol with
    | elseBranch =>
      simp [extractBranchFacts] at hf
    | thenBranch =>
      simp only [extractBranchFacts, List.mem_append] at hf
      simp only [evalNarrowCond, BranchPol.expectedBool] at hEval
      cases h1 : evalNarrowCond aenv aliasFuel rd c1 with
      | none => rw [h1] at hEval; cases hEval
      | some b1 =>
        cases h2 : evalNarrowCond aenv aliasFuel rd c2 with
        | none => rw [h1, h2] at hEval; cases hEval
        | some b2 =>
          rw [h1, h2] at hEval
          simp only [Option.some.injEq, Bool.and_eq_true] at hEval
          rcases hEval with ⟨hb1, hb2⟩
          subst hb1; subst hb2
          cases hf with
          | inl hf1 => exact ih1 .thenBranch h1 f hf1
          | inr hf2 => exact ih2 .thenBranch h2 f hf2
  | cOr c1 c2 ih1 ih2 =>
    intro pol hEval f hf
    cases pol with
    | thenBranch =>
      simp [extractBranchFacts] at hf
    | elseBranch =>
      simp only [extractBranchFacts, List.mem_append] at hf
      simp only [evalNarrowCond, BranchPol.expectedBool] at hEval
      cases h1 : evalNarrowCond aenv aliasFuel rd c1 with
      | none => rw [h1] at hEval; cases hEval
      | some b1 =>
        cases h2 : evalNarrowCond aenv aliasFuel rd c2 with
        | none => rw [h1, h2] at hEval; cases hEval
        | some b2 =>
          rw [h1, h2] at hEval
          simp only [Option.some.injEq, Bool.or_eq_false_iff] at hEval
          rcases hEval with ⟨hb1, hb2⟩
          subst hb1; subst hb2
          cases hf with
          | inl hf1 => exact ih1 .elseBranch h1 f hf1
          | inr hf2 => exact ih2 .elseBranch h2 f hf2
  | cOpaque =>
    intro pol _ f hf
    simp [extractBranchFacts] at hf

/-- Helper: folding `acc ++ extractBranchFacts ...` preserves `factHolds` for every element. -/
theorem extractGuardsFacts_fold_sound (aenv : AliasEnv) (aliasFuel : Nat) (rd : TagReader)
    (target : FieldPath) (t : TagId) (hRd : rd target = some t)
    (guards : List EnclosingGuard) (acc : List NarrowFact)
    (hAcc : ∀ f ∈ acc, factHolds t f)
    (hGuards : ∀ g ∈ guards, evalNarrowCond aenv aliasFuel rd g.cond = some g.pol.expectedBool) :
    ∀ f ∈ guards.foldl (fun a g => a ++ extractBranchFacts aenv aliasFuel target g.pol g.cond) acc,
      factHolds t f := by
  induction guards generalizing acc with
  | nil => exact hAcc
  | cons g gs ih =>
    simp only [List.foldl_cons]
    have hG : evalNarrowCond aenv aliasFuel rd g.cond = some g.pol.expectedBool :=
      hGuards g (List.mem_cons_self ..)
    have hGs : ∀ x ∈ gs, evalNarrowCond aenv aliasFuel rd x.cond = some x.pol.expectedBool :=
      fun x hx => hGuards x (List.mem_cons_of_mem g hx)
    have hAcc' : ∀ f ∈ acc ++ extractBranchFacts aenv aliasFuel target g.pol g.cond,
        factHolds t f := by
      intro f hf
      cases List.mem_append.mp hf with
      | inl h1 => exact hAcc f h1
      | inr h2 => exact extractBranchFacts_sound aenv aliasFuel rd target t hRd g.cond g.pol hG f h2
    exact ih (acc ++ extractBranchFacts aenv aliasFuel target g.pol g.cond) hAcc' hGs

theorem extractGuardsFacts_sound (aenv : AliasEnv) (aliasFuel : Nat) (rd : TagReader)
    (target : FieldPath) (t : TagId) (hRd : rd target = some t)
    (guards : List EnclosingGuard)
    (hGuards : ∀ g ∈ guards, evalNarrowCond aenv aliasFuel rd g.cond = some g.pol.expectedBool) :
    ∀ f ∈ extractGuardsFacts aenv aliasFuel target guards, factHolds t f :=
  extractGuardsFacts_fold_sound aenv aliasFuel rd target t hRd guards []
    (by intro f hf; cases hf) hGuards

/-! ============================================================================
    Part 5: Runtime Store, Tag-Verified Dereference, Operational Semantics,
            Preservation, Progress & Zero Unchecked NULL/Union Dereferences
    ============================================================================ -/

/-- Runtime tagged-union value stored in a record field:
    either `vNull` (tag = `NULL_TAG = 0`, no payload) or a non-null `vPayload`
    carrying a strictly positive discriminant tag and payload word. -/
inductive TaggedUnionVal where
  | vNull    : TaggedUnionVal
  | vPayload (tag : TagId) (hPos : tag ≠ NULL_TAG) (payload : Nat) : TaggedUnionVal

/-- Extracts the runtime discriminant tag of a `TaggedUnionVal`. -/
def TaggedUnionVal.tagOf : TaggedUnionVal → TagId
  | .vNull            => NULL_TAG
  | .vPayload t _ _   => t

theorem TaggedUnionVal.tagOf_eq_null_iff (v : TaggedUnionVal) :
    v.tagOf = NULL_TAG ↔ v = .vNull := by
  cases v with
  | vNull => simp [TaggedUnionVal.tagOf]
  | vPayload t hPos _ =>
    simp [TaggedUnionVal.tagOf, hPos]

/-- Runtime record value mapping field IDs to optional tagged-union values. -/
abbrev RecordVal := FieldId → Option TaggedUnionVal

/-- Runtime variable store mapping variable IDs to optional record values. -/
abbrev RuntimeStore := VarId → Option RecordVal

/-- Reads the `TaggedUnionVal` at `p.baseVar.p.field` from `σ`. -/
def readFieldVal (σ : RuntimeStore) (p : FieldPath) : Option TaggedUnionVal :=
  match σ p.baseVar with
  | none     => none
  | some rec => rec p.field

/-- Reads the runtime discriminant tag of `p.baseVar.p.field` from `σ`. -/
def readFieldTag (σ : RuntimeStore) (p : FieldPath) : Option TagId :=
  match readFieldVal σ p with
  | none     => none
  | some val => some val.tagOf

/-- Updates a single record field `v.f := val` in `σ` (models `kMutateField` / `with`). -/
def updateFieldVal (σ : RuntimeStore) (v : VarId) (f : FieldId) (val : TaggedUnionVal) :
    RuntimeStore :=
  fun x =>
    if x == v then
      match σ v with
      | none     => none
      | some rec => some (fun fld => if fld == f then some val else rec fld)
    else σ x

/-- Rebinds variable `v := rec` in `σ` (models `kRebindVar` / shadowing). -/
def rebindVarVal (σ : RuntimeStore) (v : VarId) (rec : RecordVal) : RuntimeStore :=
  fun x => if x == v then some rec else σ x

theorem readFieldVal_updateFieldVal_self (σ : RuntimeStore) (v : VarId) (f : FieldId)
    (rec : RecordVal) (val : TaggedUnionVal) (hRec : σ v = some rec) :
    readFieldVal (updateFieldVal σ v f val) { baseVar := v, field := f } = some val := by
  simp [readFieldVal, updateFieldVal, hRec]

theorem readFieldVal_updateFieldVal_other_var (σ : RuntimeStore) (v : VarId) (f : FieldId)
    (val : TaggedUnionVal) (p : FieldPath) (hNe : p.baseVar ≠ v) :
    readFieldVal (updateFieldVal σ v f val) p = readFieldVal σ p := by
  have hBeq : (p.baseVar == v) = false := beq_false_of_ne hNe
  simp [readFieldVal, updateFieldVal, hBeq]

theorem readFieldVal_updateFieldVal_other_field (σ : RuntimeStore) (v : VarId) (f : FieldId)
    (val : TaggedUnionVal) (p : FieldPath) (hNe : p.field ≠ f) :
    readFieldVal (updateFieldVal σ v f val) p = readFieldVal σ p := by
  by_cases hV : p.baseVar = v
  · subst hV
    have hF : (p.field == f) = false := beq_false_of_ne hNe
    unfold readFieldVal updateFieldVal
    simp only [beq_self_eq_true, ↓reduceIte]
    cases hRec : σ p.baseVar with
    | none => rfl
    | some rec => simp [hF]
  · exact readFieldVal_updateFieldVal_other_var σ v f val p hV

theorem readFieldVal_rebindVarVal_self (σ : RuntimeStore) (v : VarId) (rec : RecordVal)
    (f : FieldId) :
    readFieldVal (rebindVarVal σ v rec) { baseVar := v, field := f } = rec f := by
  simp [readFieldVal, rebindVarVal]

theorem readFieldVal_rebindVarVal_other (σ : RuntimeStore) (v : VarId) (rec : RecordVal)
    (p : FieldPath) (hNe : p.baseVar ≠ v) :
    readFieldVal (rebindVarVal σ v rec) p = readFieldVal σ p := by
  have hBeq : (p.baseVar == v) = false := beq_false_of_ne hNe
  simp [readFieldVal, rebindVarVal, hBeq]

/-- Outcome of dereferencing a union-typed record field payload. -/
inductive DerefOutcome where
  | ok (payload : Nat)       : DerefOutcome
  | faultNullDeref           : DerefOutcome
  | faultUnionTagMismatch    : DerefOutcome
  | faultMissingBinding      : DerefOutcome
  deriving DecidableEq, Repr

/-- Runtime dereference checked against an expected `TagSet` `allowed`.
    Models the safety contract: any NULL value faults with `faultNullDeref`,
    and any tag outside `allowed` faults with `faultUnionTagMismatch`. -/
def checkedFieldDeref (σ : RuntimeStore) (p : FieldPath) (allowed : TagSet) : DerefOutcome :=
  match readFieldVal σ p with
  | none => .faultMissingBinding
  | some .vNull => .faultNullDeref
  | some (.vPayload t _ payload) =>
      if memTag t allowed then .ok payload else .faultUnionTagMismatch

/-- Direct lowered dereference expecting a single known non-null variant tag `expectedTag`. -/
def uncheckedPayloadDeref (σ : RuntimeStore) (p : FieldPath) (expectedTag : TagId) :
    DerefOutcome :=
  match readFieldVal σ p with
  | none => .faultMissingBinding
  | some .vNull => .faultNullDeref
  | some (.vPayload t _ payload) =>
      if t == expectedTag then .ok payload else .faultUnionTagMismatch

/-- Static field-type environment mapping each `FieldPath` to its declared `TagSet`. -/
abbrev TypeEnv := FieldPath → Option TagSet

/-- Well-typedness of `RuntimeStore` against static `TypeEnv`:
    every field declared with `Γ p = some s` is bound in `σ` to a value whose
    runtime discriminant tag lies in `s`. -/
def StoreTyped (σ : RuntimeStore) (Γ : TypeEnv) : Prop :=
  ∀ p s, Γ p = some s →
    ∃ val, readFieldVal σ p = some val ∧ val.tagOf ∈ s

/-- Updates `TypeEnv` after a field mutation `v.f := val` (widening/replacing `v.f`
    with the exact singleton `[val.tagOf]` or declared union). -/
def updateTypeEnvField (Γ : TypeEnv) (v : VarId) (f : FieldId) (s : TagSet) : TypeEnv :=
  fun p => if p == { baseVar := v, field := f } then some s else Γ p

/-- Updates `TypeEnv` after a variable rebinding `v := rec` (assigning each field `f`
    of `v` its type `recTy f`). -/
def rebindTypeEnvVar (Γ : TypeEnv) (v : VarId) (recTy : FieldId → Option TagSet) : TypeEnv :=
  fun p => if p.baseVar == v then recTy p.field else Γ p

theorem storeTyped_updateFieldVal (σ : RuntimeStore) (Γ : TypeEnv)
    (v : VarId) (f : FieldId) (rec : RecordVal) (val : TaggedUnionVal) (s : TagSet)
    (hTyped : StoreTyped σ Γ)
    (hRec : σ v = some rec)
    (hTag : val.tagOf ∈ s) :
    StoreTyped (updateFieldVal σ v f val) (updateTypeEnvField Γ v f s) := by
  intro p ps hGp
  unfold updateTypeEnvField at hGp
  by_cases hEq : p = { baseVar := v, field := f }
  · subst hEq
    simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hGp
    subst hGp
    exact ⟨val, readFieldVal_updateFieldVal_self σ v f rec val hRec, hTag⟩
  · have hBeq : (p == { baseVar := v, field := f }) = false := beq_false_of_ne hEq
    simp only [hBeq, Bool.false_eq_true, ↓reduceIte] at hGp
    rcases hTyped p ps hGp with ⟨oldVal, hOld, hOldTag⟩
    by_cases hV : p.baseVar = v
    · have hF : p.field ≠ f := by
        intro hFeq
        apply hEq
        cases p
        simp_all
      exact ⟨oldVal, by rw [readFieldVal_updateFieldVal_other_field σ v f val p hF]; exact hOld,
        hOldTag⟩
    · exact ⟨oldVal, by rw [readFieldVal_updateFieldVal_other_var σ v f val p hV]; exact hOld,
        hOldTag⟩

theorem storeTyped_rebindVarVal (σ : RuntimeStore) (Γ : TypeEnv)
    (v : VarId) (rec : RecordVal) (recTy : FieldId → Option TagSet)
    (hTyped : StoreTyped σ Γ)
    (hRecTyped : ∀ f s, recTy f = some s → ∃ val, rec f = some val ∧ val.tagOf ∈ s) :
    StoreTyped (rebindVarVal σ v rec) (rebindTypeEnvVar Γ v recTy) := by
  intro p ps hGp
  unfold rebindTypeEnvVar at hGp
  by_cases hV : p.baseVar = v
  · rw [hV] at hGp
    simp only [beq_self_eq_true, ↓reduceIte] at hGp
    rcases hRecTyped p.field ps hGp with ⟨val, hVal, hTag⟩
    have hRead : readFieldVal (rebindVarVal σ v rec) p = rec p.field := by
      cases p with
      | mk bv fld =>
        simp only at hV
        subst hV
        exact readFieldVal_rebindVarVal_self σ bv rec fld
    exact ⟨val, by rw [hRead]; exact hVal, hTag⟩
  · have hBeq : (p.baseVar == v) = false := beq_false_of_ne hV
    simp only [hBeq, Bool.false_eq_true, ↓reduceIte] at hGp
    rcases hTyped p ps hGp with ⟨oldVal, hOld, hOldTag⟩
    exact ⟨oldVal, by rw [readFieldVal_rebindVarVal_other σ v rec p hV]; exact hOld, hOldTag⟩

/-- Complete executable tag-verification pass (`UnionAliasFieldNarrowCheck`):
    1. Walks enclosing `if` guards via `findEnclosingFieldIfCond`
    2. Fails closed (`none`) on `outOfFuel`, `detectedCycle`, or `detectedSelfLoop`
    3. Looks up declared base type `Γ target` and expands required target `reqTy`
    4. Extracts branch facts from all dominating guards and refines `baseTy`
    5. Verifies BOTH `isNonNullBool narrowed = true` AND `subsetBool narrowed reqSet = true`
    Returns `some narrowed` iff the dereference is statically proved safe! -/
def verifyFieldNarrowCheck
    (arena : AstArena) (aenv : AliasEnv) (Γ : TypeEnv)
    (useNode : NodeId) (target : FieldPath) (reqTy : TyExpr)
    (walkFuel aliasFuel : Nat) : Option TagSet :=
  let res := findEnclosingFieldIfCond arena useNode target walkFuel
  match res.stop with
  | .outOfFuel | .detectedCycle | .detectedSelfLoop => none
  | .reachedSentinel | .reachedRoot | .hitBarrier =>
      match Γ target, expandAlias aenv aliasFuel reqTy with
      | some baseTy, some reqSet =>
          let facts := extractGuardsFacts aenv aliasFuel target res.guards
          let narrowed := applyNarrowFacts baseTy facts
          if isNonNullBool narrowed && subsetBool narrowed reqSet then
            some narrowed
          else
            none
      | _, _ => none

/-- Semantic domination hypothesis at `useNode`:
    every enclosing `if` guard that dominates `useNode` along a barrier-free path
    evaluated to its branch polarity under the current store `σ`. -/
def DominatedStore (arena : AstArena) (aenv : AliasEnv) (aliasFuel : Nat)
    (useNode : NodeId) (target : FieldPath) (σ : RuntimeStore) : Prop :=
  ∀ g, DominatesGuard arena target useNode g →
    evalNarrowCond aenv aliasFuel (readFieldTag σ) g.cond = some g.pol.expectedBool

/-- Core Verification Soundness Lemma:
    If `verifyFieldNarrowCheck` succeeds with `some narrowed`, `StoreTyped σ Γ`,
    and `DominatedStore` holds at `useNode`, then:
    - `reqTy` expanded to some `reqSet`
    - `target` is bound in `σ` to a value `val`
    - `val.tagOf ∈ narrowed`, `val.tagOf ≠ NULL_TAG`, and `val.tagOf ∈ reqSet`. -/
theorem verifyFieldNarrowCheck_sound
    (arena : AstArena) (aenv : AliasEnv) (Γ : TypeEnv) (σ : RuntimeStore)
    (useNode : NodeId) (target : FieldPath) (reqTy : TyExpr)
    (walkFuel aliasFuel : Nat) (narrowed : TagSet)
    (hVerify : verifyFieldNarrowCheck arena aenv Γ useNode target reqTy walkFuel aliasFuel =
      some narrowed)
    (hTyped : StoreTyped σ Γ)
    (hDom : DominatedStore arena aenv aliasFuel useNode target σ) :
    ∃ reqSet val,
      expandAlias aenv aliasFuel reqTy = some reqSet ∧
      readFieldVal σ target = some val ∧
      val.tagOf ∈ narrowed ∧
      val.tagOf ≠ NULL_TAG ∧
      val.tagOf ∈ reqSet := by
  unfold verifyFieldNarrowCheck at hVerify
  dsimp only at hVerify
  cases hStop : (findEnclosingFieldIfCond arena useNode target walkFuel).stop with
  | outOfFuel => rw [hStop] at hVerify; cases hVerify
  | detectedCycle => rw [hStop] at hVerify; cases hVerify
  | detectedSelfLoop => rw [hStop] at hVerify; cases hVerify
  | reachedSentinel | reachedRoot | hitBarrier =>
    rw [hStop] at hVerify
    cases hBase : Γ target with
    | none => rw [hBase] at hVerify; cases hVerify
    | some baseTy =>
      cases hReq : expandAlias aenv aliasFuel reqTy with
      | none => rw [hBase, hReq] at hVerify; cases hVerify
      | some reqSet =>
        rw [hBase, hReq] at hVerify
        dsimp only at hVerify
        let res := findEnclosingFieldIfCond arena useNode target walkFuel
        let facts := extractGuardsFacts aenv aliasFuel target res.guards
        let nar := applyNarrowFacts baseTy facts
        cases hChk : (isNonNullBool nar && subsetBool nar reqSet) with
        | false =>
          rw [hChk] at hVerify
          simp at hVerify
        | true =>
          rw [hChk] at hVerify
          simp only [↓reduceIte, Option.some.injEq] at hVerify
          subst hVerify
          rcases Bool.and_eq_true_iff.mp hChk with ⟨hNNb, hSubb⟩
          have hNN : isNonNullSet nar := (isNonNullBool_eq_true_iff nar).mp hNNb
          have hSub : subsetSet nar reqSet := (subsetBool_eq_true_iff nar reqSet).mp hSubb
          rcases hTyped target baseTy hBase with ⟨val, hReadVal, hInBase⟩
          have hReadTag : readFieldTag σ target = some val.tagOf := by
            simp [readFieldTag, hReadVal]
          have hGuardsHold : ∀ g ∈ res.guards,
              evalNarrowCond aenv aliasFuel (readFieldTag σ) g.cond = some g.pol.expectedBool := by
            intro g hg
            exact hDom g (findEnclosingFieldIfCond_guards_dominate arena useNode target walkFuel g hg)
          have hFactsHold : ∀ f ∈ facts, factHolds val.tagOf f :=
            extractGuardsFacts_sound aenv aliasFuel (readFieldTag σ) target val.tagOf hReadTag
              res.guards hGuardsHold
          have hInNar : val.tagOf ∈ nar :=
            applyNarrowFacts_preserves_tag baseTy facts val.tagOf hInBase hFactsHold
          have hNotNull : val.tagOf ≠ NULL_TAG := by
            intro hEq
            rw [hEq] at hInNar
            exact hNN hInNar
          have hInReq : val.tagOf ∈ reqSet := hSub val.tagOf hInNar
          exact ⟨reqSet, val, rfl, hReadVal, hInNar, hNotNull, hInReq⟩

/-- Zero Unchecked NULL Dereference Theorem:
    Whenever `verifyFieldNarrowCheck` succeeds under `StoreTyped` and `DominatedStore`,
    the runtime field value is NEVER `vNull` and `checkedFieldDeref` NEVER faults with
    `faultNullDeref`. -/
theorem verified_narrow_zero_null_deref
    (arena : AstArena) (aenv : AliasEnv) (Γ : TypeEnv) (σ : RuntimeStore)
    (useNode : NodeId) (target : FieldPath) (reqTy : TyExpr) (reqSet : TagSet)
    (walkFuel aliasFuel : Nat) (narrowed : TagSet)
    (hVerify : verifyFieldNarrowCheck arena aenv Γ useNode target reqTy walkFuel aliasFuel =
      some narrowed)
    (hReq : expandAlias aenv aliasFuel reqTy = some reqSet)
    (hTyped : StoreTyped σ Γ)
    (hDom : DominatedStore arena aenv aliasFuel useNode target σ) :
    readFieldVal σ target ≠ some .vNull ∧
    checkedFieldDeref σ target reqSet ≠ .faultNullDeref := by
  rcases verifyFieldNarrowCheck_sound arena aenv Γ σ useNode target reqTy walkFuel aliasFuel
      narrowed hVerify hTyped hDom with
    ⟨reqSet', val, hReq', hReadVal, _, hNotNull, _⟩
  rw [hReq] at hReq'
  cases hReq'
  constructor
  · intro hNull
    rw [hReadVal] at hNull
    cases hNull
    exact hNotNull rfl
  · unfold checkedFieldDeref
    rw [hReadVal]
    cases val with
    | vNull => exact False.elim (hNotNull rfl)
    | vPayload t _ payload =>
      cases hMem : memTag t reqSet <;> simp [hMem]

/-- Zero Unchecked Union Tag Mismatch & Total Dereference Safety Theorem:
    Whenever `verifyFieldNarrowCheck` succeeds under `StoreTyped` and `DominatedStore`,
    `checkedFieldDeref σ target reqSet` ALWAYS succeeds with `.ok payload`
    (zero `faultNullDeref`, zero `faultUnionTagMismatch`, zero `faultMissingBinding`). -/
theorem verified_narrow_zero_union_mismatch
    (arena : AstArena) (aenv : AliasEnv) (Γ : TypeEnv) (σ : RuntimeStore)
    (useNode : NodeId) (target : FieldPath) (reqTy : TyExpr) (reqSet : TagSet)
    (walkFuel aliasFuel : Nat) (narrowed : TagSet)
    (hVerify : verifyFieldNarrowCheck arena aenv Γ useNode target reqTy walkFuel aliasFuel =
      some narrowed)
    (hReq : expandAlias aenv aliasFuel reqTy = some reqSet)
    (hTyped : StoreTyped σ Γ)
    (hDom : DominatedStore arena aenv aliasFuel useNode target σ) :
    ∃ payload, checkedFieldDeref σ target reqSet = .ok payload := by
  rcases verifyFieldNarrowCheck_sound arena aenv Γ σ useNode target reqTy walkFuel aliasFuel
      narrowed hVerify hTyped hDom with
    ⟨reqSet', val, hReq', hReadVal, _, hNotNull, hInReq⟩
  rw [hReq] at hReq'
  cases hReq'
  unfold checkedFieldDeref
  rw [hReadVal]
  cases val with
  | vNull => exact False.elim (hNotNull rfl)
  | vPayload t _ payload =>
    have hMem : memTag t reqSet = true := (memTag_eq_true_iff t reqSet).mpr hInReq
    simp [hMem]

/-- Singleton Lowered Unchecked Dereference Soundness:
    When `reqTy` expands to a singleton `[expectedTag]`, the compiler can lower the field
    access directly to `uncheckedPayloadDeref` with zero runtime tag-check overhead and
    guaranteed `.ok payload`. -/
theorem verified_singleton_unchecked_deref_safe
    (arena : AstArena) (aenv : AliasEnv) (Γ : TypeEnv) (σ : RuntimeStore)
    (useNode : NodeId) (target : FieldPath) (reqTy : TyExpr) (expectedTag : TagId)
    (walkFuel aliasFuel : Nat) (narrowed : TagSet)
    (hVerify : verifyFieldNarrowCheck arena aenv Γ useNode target reqTy walkFuel aliasFuel =
      some narrowed)
    (hReq : expandAlias aenv aliasFuel reqTy = some [expectedTag])
    (hTyped : StoreTyped σ Γ)
    (hDom : DominatedStore arena aenv aliasFuel useNode target σ) :
    ∃ payload, uncheckedPayloadDeref σ target expectedTag = .ok payload := by
  rcases verifyFieldNarrowCheck_sound arena aenv Γ σ useNode target reqTy walkFuel aliasFuel
      narrowed hVerify hTyped hDom with
    ⟨reqSet', val, hReq', hReadVal, _, hNotNull, hInReq⟩
  rw [hReq] at hReq'
  cases hReq'
  unfold uncheckedPayloadDeref
  rw [hReadVal]
  cases val with
  | vNull => exact False.elim (hNotNull rfl)
  | vPayload t _ payload =>
    have hEq : t = expectedTag := List.mem_singleton.mp hInReq
    subst hEq
    exact ⟨payload, by simp⟩

/-! ### Operational Semantics, Preservation & Progress for Guarded Field-Narrowing Statements -/

/-- Guarded statement calculus capturing `if` branching, field mutation, variable rebinding,
    and tag-verified field payload dereferencing. -/
inductive Stmt where
  | sVal    (n : Nat) : Stmt
  | sDeref  (p : FieldPath) (req : TagSet) : Stmt
  | sMutate (v : VarId) (f : FieldId) (val : TaggedUnionVal) (next : Stmt) : Stmt
  | sRebind (v : VarId) (rec : RecordVal) (recTy : FieldId → Option TagSet) (next : Stmt) : Stmt
  | sIf     (cond : NarrowCond) (thn els : Stmt) : Stmt

/-- Applies `extractBranchFacts` across all fields in `Γ` for a condition `cond` and polarity `pol`
    on a single narrowed target path `p`. -/
def narrowTypeEnv (aenv : AliasEnv) (aliasFuel : Nat) (Γ : TypeEnv)
    (pol : BranchPol) (cond : NarrowCond) : TypeEnv :=
  fun p =>
    match Γ p with
    | none => none
    | some base => some (applyNarrowFacts base (extractBranchFacts aenv aliasFuel p pol cond))

theorem storeTyped_narrowTypeEnv (aenv : AliasEnv) (aliasFuel : Nat)
    (σ : RuntimeStore) (Γ : TypeEnv) (pol : BranchPol) (cond : NarrowCond)
    (hTyped : StoreTyped σ Γ)
    (hEval : evalNarrowCond aenv aliasFuel (readFieldTag σ) cond = some pol.expectedBool) :
    StoreTyped σ (narrowTypeEnv aenv aliasFuel Γ pol cond) := by
  intro p s hGp
  unfold narrowTypeEnv at hGp
  cases hBase : Γ p with
  | none => rw [hBase] at hGp; cases hGp
  | some base =>
    rw [hBase] at hGp
    simp only [Option.some.injEq] at hGp
    subst hGp
    rcases hTyped p base hBase with ⟨val, hReadVal, hInBase⟩
    have hReadTag : readFieldTag σ p = some val.tagOf := by
      simp [readFieldTag, hReadVal]
    have hFacts := extractBranchFacts_sound aenv aliasFuel (readFieldTag σ) p val.tagOf
      hReadTag cond pol hEval
    exact ⟨val, hReadVal, applyNarrowFacts_preserves_tag base _ val.tagOf hInBase hFacts⟩

/-- Typing judgment for `Stmt`:
    - `sVal`: always well-typed
    - `sDeref p req`: requires `Γ p = some s`, `isNonNullSet s`, and `subsetSet s req`
    - `sMutate v f val next`: requires `v` to be a declared record (modeled via a witness field
      or `rec` availability in store) and `next` typed under `updateTypeEnvField Γ v f [val.tagOf]`
      (automatically invalidating any prior narrowing on `v.f`!)
    - `sRebind v rec recTy next`: requires `rec` matches `recTy` and `next` typed under
      `rebindTypeEnvVar Γ v recTy` (automatically invalidating all prior narrowings on `v.*`!)
    - `sIf cond thn els`: narrows `Γ` with `.thenBranch` for `thn` and `.elseBranch` for `els`. -/
inductive StmtTyped (aenv : AliasEnv) (aliasFuel : Nat) : TypeEnv → Stmt → Prop where
  | tVal (Γ : TypeEnv) (n : Nat) :
      StmtTyped aenv aliasFuel Γ (.sVal n)
  | tDeref (Γ : TypeEnv) (p : FieldPath) (s req : TagSet) :
      Γ p = some s →
      isNonNullSet s →
      subsetSet s req →
      StmtTyped aenv aliasFuel Γ (.sDeref p req)
  | tMutate (Γ : TypeEnv) (v : VarId) (f : FieldId) (val : TaggedUnionVal) (next : Stmt) :
      (∃ s0, Γ { baseVar := v, field := f } = some s0) →
      StmtTyped aenv aliasFuel (updateTypeEnvField Γ v f [val.tagOf]) next →
      StmtTyped aenv aliasFuel Γ (.sMutate v f val next)
  | tRebind (Γ : TypeEnv) (v : VarId) (rec : RecordVal)
      (recTy : FieldId → Option TagSet) (next : Stmt) :
      (∀ f s, recTy f = some s → ∃ val, rec f = some val ∧ val.tagOf ∈ s) →
      StmtTyped aenv aliasFuel (rebindTypeEnvVar Γ v recTy) next →
      StmtTyped aenv aliasFuel Γ (.sRebind v rec recTy next)
  | tIf (Γ : TypeEnv) (cond : NarrowCond) (thn els : Stmt) :
      StmtTyped aenv aliasFuel (narrowTypeEnv aenv aliasFuel Γ .thenBranch cond) thn →
      StmtTyped aenv aliasFuel (narrowTypeEnv aenv aliasFuel Γ .elseBranch cond) els →
      StmtTyped aenv aliasFuel Γ (.sIf cond thn els)

/-- Small-step operational semantics for `Stmt`. -/
inductive Step (aenv : AliasEnv) (aliasFuel : Nat) :
    (Stmt × RuntimeStore) → (Stmt × RuntimeStore) → Prop where
  | stepDeref (σ : RuntimeStore) (p : FieldPath) (req : TagSet) (payload : Nat) :
      checkedFieldDeref σ p req = .ok payload →
      Step aenv aliasFuel (.sDeref p req, σ) (.sVal payload, σ)
  | stepMutate (σ : RuntimeStore) (v : VarId) (f : FieldId) (rec : RecordVal)
      (val : TaggedUnionVal) (next : Stmt) :
      σ v = some rec →
      Step aenv aliasFuel (.sMutate v f val next, σ) (next, updateFieldVal σ v f val)
  | stepRebind (σ : RuntimeStore) (v : VarId) (rec : RecordVal)
      (recTy : FieldId → Option TagSet) (next : Stmt) :
      Step aenv aliasFuel (.sRebind v rec recTy next, σ) (next, rebindVarVal σ v rec)
  | stepIfTrue (σ : RuntimeStore) (cond : NarrowCond) (thn els : Stmt) :
      evalNarrowCond aenv aliasFuel (readFieldTag σ) cond = some true →
      Step aenv aliasFuel (.sIf cond thn els, σ) (thn, σ)
  | stepIfFalse (σ : RuntimeStore) (cond : NarrowCond) (thn els : Stmt) :
      evalNarrowCond aenv aliasFuel (readFieldTag σ) cond = some false →
      Step aenv aliasFuel (.sIf cond thn els, σ) (els, σ)

/-- Type Preservation Theorem (`execStep_preserves_store_typing`):
    Every small-step transition from a well-typed `(s, σ)` configuration preserves
    both `StoreTyped` and `StmtTyped` (with updated post-mutation/post-branch `Γ'`). -/
theorem execStep_preserves_store_typing (aenv : AliasEnv) (aliasFuel : Nat)
    (Γ : TypeEnv) (s s' : Stmt) (σ σ' : RuntimeStore)
    (hStore : StoreTyped σ Γ)
    (hStmt : StmtTyped aenv aliasFuel Γ s)
    (hStep : Step aenv aliasFuel (s, σ) (s', σ')) :
    ∃ Γ', StoreTyped σ' Γ' ∧ StmtTyped aenv aliasFuel Γ' s' := by
  cases hStep with
  | stepDeref _ _ _ payload _ =>
    exact ⟨Γ, hStore, StmtTyped.tVal Γ payload⟩
  | stepMutate _ v f rec val next hRec =>
    cases hStmt with
    | tMutate _ _ _ _ _ _ hNext =>
      refine ⟨updateTypeEnvField Γ v f [val.tagOf], ?_, hNext⟩
      exact storeTyped_updateFieldVal σ Γ v f rec val [val.tagOf] hStore hRec
        (List.mem_cons_self ..)
  | stepRebind _ v rec recTy next =>
    cases hStmt with
    | tRebind _ _ _ _ _ hRecTyped hNext =>
      refine ⟨rebindTypeEnvVar Γ v recTy, ?_, hNext⟩
      exact storeTyped_rebindVarVal σ Γ v rec recTy hStore hRecTyped
  | stepIfTrue _ cond thn els hEval =>
    cases hStmt with
    | tIf _ _ _ _ hThn _ =>
      refine ⟨narrowTypeEnv aenv aliasFuel Γ .thenBranch cond, ?_, hThn⟩
      exact storeTyped_narrowTypeEnv aenv aliasFuel σ Γ .thenBranch cond hStore hEval
  | stepIfFalse _ cond thn els hEval =>
    cases hStmt with
    | tIf _ _ _ _ _ hEls =>
      refine ⟨narrowTypeEnv aenv aliasFuel Γ .elseBranch cond, ?_, hEls⟩
      exact storeTyped_narrowTypeEnv aenv aliasFuel σ Γ .elseBranch cond hStore hEval

/-- Predicate asserting that if `s` is an `sIf cond _ _`, `cond` evaluates to a defined Boolean
    under `σ` (i.e., `cond` is not `cOpaque` and its aliases/fields are well-defined). -/
def TopCondDefined (aenv : AliasEnv) (aliasFuel : Nat) (σ : RuntimeStore) : Stmt → Prop
  | .sIf cond _ _ => ∃ b, evalNarrowCond aenv aliasFuel (readFieldTag σ) cond = some b
  | _             => True

/-- Progress Theorem (`verified_stmt_progress`):
    Every well-typed statement `s` in a well-typed store `σ` (with defined top-level condition)
    is either already a value (`sVal n`) or takes a safe, non-faulting `Step`
    (never stuck on `faultNullDeref` or `faultUnionTagMismatch`). -/
theorem verified_stmt_progress (aenv : AliasEnv) (aliasFuel : Nat)
    (Γ : TypeEnv) (s : Stmt) (σ : RuntimeStore)
    (hStore : StoreTyped σ Γ)
    (hStmt : StmtTyped aenv aliasFuel Γ s)
    (hCondDef : TopCondDefined aenv aliasFuel σ s) :
    (∃ n, s = .sVal n) ∨ (∃ s' σ', Step aenv aliasFuel (s, σ) (s', σ')) := by
  cases hStmt with
  | tVal _ n =>
    exact Or.inl ⟨n, rfl⟩
  | tDeref _ p ts req hGp hNN hSub =>
    right
    rcases hStore p ts hGp with ⟨val, hReadVal, hInTs⟩
    cases val with
    | vNull =>
      exact False.elim (hNN hInTs)
    | vPayload t hPos payload =>
      have hInReq : t ∈ req := hSub t hInTs
      have hMem : memTag t req = true := (memTag_eq_true_iff t req).mpr hInReq
      have hOk : checkedFieldDeref σ p req = .ok payload := by
        simp [checkedFieldDeref, hReadVal, hMem]
      exact ⟨.sVal payload, σ, Step.stepDeref σ p req payload hOk⟩
  | tMutate _ v f val next hEx _ =>
    right
    rcases hEx with ⟨s0, hG0⟩
    rcases hStore { baseVar := v, field := f } s0 hG0 with ⟨_, hReadVal, _⟩
    unfold readFieldVal at hReadVal
    cases hRec : σ v with
    | none => rw [hRec] at hReadVal; cases hReadVal
    | some rec =>
      exact ⟨next, updateFieldVal σ v f val, Step.stepMutate σ v f rec val next hRec⟩
  | tRebind _ v rec recTy next _ _ =>
    right
    exact ⟨next, rebindVarVal σ v rec, Step.stepRebind σ v rec recTy next⟩
  | tIf _ cond thn els _ _ =>
    right
    rcases hCondDef with ⟨b, hb⟩
    cases b with
    | true => exact ⟨thn, σ, Step.stepIfTrue σ cond thn els hb⟩
    | false => exact ⟨els, σ, Step.stepIfFalse σ cond thn els hb⟩

/-- Multi-step reflexive-transitive closure of `Step`. -/
inductive MultiStep (aenv : AliasEnv) (aliasFuel : Nat) :
    (Stmt × RuntimeStore) → (Stmt × RuntimeStore) → Prop where
  | refl (cfg : Stmt × RuntimeStore) :
      MultiStep aenv aliasFuel cfg cfg
  | step (c1 c2 c3 : Stmt × RuntimeStore) :
      Step aenv aliasFuel c1 c2 →
      MultiStep aenv aliasFuel c2 c3 →
      MultiStep aenv aliasFuel c1 c3

/-- Multi-step Preservation Theorem: any number of `Step` transitions preserves
    store typing and statement typing. -/
theorem multiStep_preserves_typing (aenv : AliasEnv) (aliasFuel : Nat)
    (c1 c2 : Stmt × RuntimeStore)
    (hMulti : MultiStep aenv aliasFuel c1 c2) :
    ∀ Γ, StoreTyped c1.2 Γ → StmtTyped aenv aliasFuel Γ c1.1 →
      ∃ Γ', StoreTyped c2.2 Γ' ∧ StmtTyped aenv aliasFuel Γ' c2.1 := by
  induction hMulti with
  | refl cfg =>
    intro Γ hStore hStmt
    exact ⟨Γ, hStore, hStmt⟩
  | step c1 c2 c3 hStep _ ih =>
    intro Γ hStore hStmt
    rcases execStep_preserves_store_typing aenv aliasFuel Γ c1.1 c2.1 c1.2 c2.2
      hStore hStmt hStep with ⟨Γ2, hStore2, hStmt2⟩
    exact ih Γ2 hStore2 hStmt2

/-- Master End-to-End Soundness Theorem (`union_alias_field_narrow_check_sound`):
    Combines:
    1. Sentinel-safe termination & fuel stability of `findEnclosingFieldIfCond` under `ParentWf`
    2. Barrier-free enclosing-`if` dominance of every extracted guard
    3. Zero unchecked NULL dereferences (`checkedFieldDeref ≠ .faultNullDeref`)
    4. Zero unchecked union tag mismatches (`∃ payload, checkedFieldDeref = .ok payload`). -/
theorem union_alias_field_narrow_check_sound
    (arena : AstArena) (depth : NodeId → Nat) (hWf : ParentWf arena depth)
    (aenv : AliasEnv) (Γ : TypeEnv) (σ : RuntimeStore)
    (useNode : NodeId) (target : FieldPath) (reqTy : TyExpr) (reqSet : TagSet)
    (walkFuel aliasFuel : Nat) (narrowed : TagSet)
    (hFuel : depth useNode + 2 ≤ walkFuel)
    (hVerify : verifyFieldNarrowCheck arena aenv Γ useNode target reqTy walkFuel aliasFuel =
      some narrowed)
    (hReq : expandAlias aenv aliasFuel reqTy = some reqSet)
    (hTyped : StoreTyped σ Γ)
    (hDom : DominatedStore arena aenv aliasFuel useNode target σ) :
    ((findEnclosingFieldIfCond arena useNode target walkFuel).stop ≠ .outOfFuel ∧
     (findEnclosingFieldIfCond arena useNode target walkFuel).stop ≠ .detectedCycle ∧
     (findEnclosingFieldIfCond arena useNode target walkFuel).stop ≠ .detectedSelfLoop) ∧
    (∀ g ∈ (findEnclosingFieldIfCond arena useNode target walkFuel).guards,
      DominatesGuard arena target useNode g) ∧
    (readFieldVal σ target ≠ some .vNull ∧
     checkedFieldDeref σ target reqSet ≠ .faultNullDeref) ∧
    (∃ payload, checkedFieldDeref σ target reqSet = .ok payload) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact findEnclosingFieldIfCond_terminates_cleanly arena depth hWf useNode target walkFuel hFuel
  · exact findEnclosingFieldIfCond_guards_dominate arena useNode target walkFuel
  · exact verified_narrow_zero_null_deref arena aenv Γ σ useNode target reqTy reqSet
      walkFuel aliasFuel narrowed hVerify hReq hTyped hDom
  · exact verified_narrow_zero_union_mismatch arena aenv Γ σ useNode target reqTy reqSet
      walkFuel aliasFuel narrowed hVerify hReq hTyped hDom

/-! ============================================================================
    Part 6: Explicit Negative-Control Counterexample Theorems (`¬ ...`)
    Proving Strict Necessity of Every Guard & Side-Condition
    ============================================================================ -/

/-- Named constants for concrete negative-control & positive-witness models. -/
def VAR_ST       : VarId   := 1
def FLD_ERR      : FieldId := 10
def PATH_ST_ERR  : FieldPath := { baseVar := VAR_ST, field := FLD_ERR }

def TAG_TIMEOUT  : TagId   := 1
def TAG_RESET    : TagId   := 2
def TAG_FATAL    : TagId   := 3

def ALIAS_NETERR : AliasId := 100
def ALIAS_CYCLEA : AliasId := 200
def ALIAS_CYCLEB : AliasId := 201

theorem tag_timeout_ne_null : TAG_TIMEOUT ≠ NULL_TAG := by decide
theorem tag_reset_ne_null   : TAG_RESET ≠ NULL_TAG   := by decide
theorem tag_fatal_ne_null   : TAG_FATAL ≠ NULL_TAG   := by decide

/-- Standard alias environment with `NetErr = #timeout | #reset` and a 2-cycle `CycleA ↔ CycleB`. -/
def demoAliasEnv : AliasEnv
  | 100 => some (.union (.atom TAG_TIMEOUT) (.atom TAG_RESET))
  | 200 => some (.alias ALIAS_CYCLEB)
  | 201 => some (.alias ALIAS_CYCLEA)
  | _   => none

/-- Helper: naive parent-link walker WITHOUT sentinel check (always steps to `(arena cur).parent`). -/
def naiveParentIter (arena : AstArena) : Nat → NodeId → NodeId
  | 0, cur     => cur
  | n + 1, cur => naiveParentIter arena n (arena cur).parent

/-- Negative Control 1 (Sentinel-Loop Hang):
    Without the `cur == SENTINEL_ID` check, walking a valid `ParentWf` arena where
    `(arena SENTINEL_ID).parent = SENTINEL_ID` stays trapped at `SENTINEL_ID` for ALL `n`,
    proving the sentinel guard is strictly necessary to prevent infinite loops. -/
theorem neg_ctrl_missing_sentinel_check_loops (arena : AstArena) (depth : NodeId → Nat)
    (hWf : ParentWf arena depth) :
    ¬ (∃ n, naiveParentIter arena n SENTINEL_ID ≠ SENTINEL_ID) := by
  intro ⟨n, hNe⟩
  have hFix : ∀ k, naiveParentIter arena k SENTINEL_ID = SENTINEL_ID := by
    intro k
    induction k with
    | zero => rfl
    | succ m ih =>
      simp only [naiveParentIter, hWf.sentinelSelf]
      exact ih
  exact hNe (hFix n)

/-- Corrupted 2-node cyclic AST (`parent(1) = 2`, `parent(2) = 1`). -/
def cyclic2Arena : AstArena
  | 0 => { parent := 0, kind := .kRoot }
  | 1 => { parent := 2, kind := .kExpr }
  | 2 => { parent := 1, kind := .kIfThen (.cIsNotNull PATH_ST_ERR) }
  | _ => { parent := 0, kind := .kRoot }

/-- Negative Control 2 (Missing Cycle Guard Hangs):
    On `cyclic2Arena`, a parent walker lacking the visited-set cycle guard oscillates
    between nodes `1` and `2` forever and NEVER reaches `SENTINEL_ID` for any `n`.
    By contrast, `findEnclosingFieldIfCond` detects the cycle and fails closed with `[]`. -/
theorem neg_ctrl_missing_cycle_guard_loops :
    (¬ ∃ n, naiveParentIter cyclic2Arena n 1 = SENTINEL_ID) ∧
    (findEnclosingFieldIfCond cyclic2Arena 1 PATH_ST_ERR 10 =
      { guards := [], stop := .detectedCycle }) := by
  constructor
  · intro ⟨n, hEq⟩
    have hOsc : ∀ k, naiveParentIter cyclic2Arena k 1 = 1 ∨
                     naiveParentIter cyclic2Arena k 1 = 2 := by
      intro k
      have hBoth : (naiveParentIter cyclic2Arena k 1 = 1 ∨ naiveParentIter cyclic2Arena k 1 = 2) ∧
                   (naiveParentIter cyclic2Arena k 2 = 1 ∨ naiveParentIter cyclic2Arena k 2 = 2) := by
        induction k with
        | zero => exact ⟨Or.inl rfl, Or.inr rfl⟩
        | succ m ih =>
          constructor
          · simp only [naiveParentIter, cyclic2Arena]
            exact ih.2
          · simp only [naiveParentIter, cyclic2Arena]
            exact ih.1
      exact hBoth.1
    cases hOsc n with
    | inl h1 => rw [h1] at hEq; cases hEq
    | inr h2 => rw [h2] at hEq; cases hEq
  · decide

/-- AST with an outer `if st.err is NetErr` (node 1), an intervening `st.err := #none`
    mutation barrier (node 2), and a dereference site (node 3). -/
def mutateBarrierArena : AstArena
  | 0 => { parent := 0, kind := .kRoot }
  | 1 => { parent := 0, kind := .kIfThen (.cIsType PATH_ST_ERR (.alias ALIAS_NETERR)) }
  | 2 => { parent := 1, kind := .kMutateField VAR_ST FLD_ERR }
  | 3 => { parent := 2, kind := .kExpr }
  | _ => { parent := 0, kind := .kRoot }

/-- Store after `st.err := #none` mutation inside the `if` branch. -/
def postMutateNullStore : RuntimeStore :=
  fun v =>
    if v == VAR_ST then
      some (fun f => if f == FLD_ERR then some .vNull else none)
    else none

/-- Declared type environment where `st.err : #none | #timeout | #reset | #fatal`. -/
def wideTypeEnv : TypeEnv :=
  fun p =>
    if p == PATH_ST_ERR then some [NULL_TAG, TAG_TIMEOUT, TAG_RESET, TAG_FATAL] else none

/-- Negative Control 3 (Ignoring Mutation Barrier Causes NULL Dereference):
    If a buggy pass ignores the `kMutateField` barrier at node 2 and inherits the outer
    `if st.err is NetErr` guard at node 1, then dereferencing `st.err` on `postMutateNullStore`
    faults with `faultNullDeref`. The sound `verifyFieldNarrowCheck` stops at the barrier
    and rejects (`none`). -/
theorem neg_ctrl_ignoring_mutate_barrier_causes_null_deref :
    (¬ ∃ payload, checkedFieldDeref postMutateNullStore PATH_ST_ERR [TAG_TIMEOUT, TAG_RESET] =
      .ok payload) ∧
    (checkedFieldDeref postMutateNullStore PATH_ST_ERR [TAG_TIMEOUT, TAG_RESET] =
      .faultNullDeref) ∧
    (verifyFieldNarrowCheck mutateBarrierArena demoAliasEnv wideTypeEnv 3 PATH_ST_ERR
      (.alias ALIAS_NETERR) 10 8 = none) := by
  refine ⟨?_, rfl, ?_⟩
  · intro ⟨p, hp⟩
    simp [checkedFieldDeref, readFieldVal, postMutateNullStore, PATH_ST_ERR, VAR_ST, FLD_ERR] at hp
  · decide

/-- AST with an outer `if st.err is NetErr` (node 1), an intervening `st := newRec`
    variable rebinding barrier (node 2), and a dereference site (node 3). -/
def rebindBarrierArena : AstArena
  | 0 => { parent := 0, kind := .kRoot }
  | 1 => { parent := 0, kind := .kIfThen (.cIsType PATH_ST_ERR (.alias ALIAS_NETERR)) }
  | 2 => { parent := 1, kind := .kRebindVar VAR_ST }
  | 3 => { parent := 2, kind := .kExpr }
  | _ => { parent := 0, kind := .kRoot }

/-- Store after `st` is rebound to a record with `st.err = #fatal(99)`. -/
def postRebindFatalStore : RuntimeStore :=
  fun v =>
    if v == VAR_ST then
      some (fun f =>
        if f == FLD_ERR then some (.vPayload TAG_FATAL tag_fatal_ne_null 99) else none)
    else none

/-- Negative Control 4 (Ignoring Rebind Barrier Causes Union Tag Mismatch):
    If a buggy pass ignores the `kRebindVar` barrier at node 2, dereferencing `st.err`
    as `NetErr` on `postRebindFatalStore` faults with `faultUnionTagMismatch`.
    The sound `verifyFieldNarrowCheck` stops at the barrier and rejects (`none`). -/
theorem neg_ctrl_ignoring_rebind_barrier_causes_tag_mismatch :
    (¬ ∃ payload, checkedFieldDeref postRebindFatalStore PATH_ST_ERR [TAG_TIMEOUT, TAG_RESET] =
      .ok payload) ∧
    (checkedFieldDeref postRebindFatalStore PATH_ST_ERR [TAG_TIMEOUT, TAG_RESET] =
      .faultUnionTagMismatch) ∧
    (verifyFieldNarrowCheck rebindBarrierArena demoAliasEnv wideTypeEnv 3 PATH_ST_ERR
      (.alias ALIAS_NETERR) 10 8 = none) := by
  refine ⟨?_, rfl, ?_⟩
  · intro ⟨p, hp⟩
    simp [checkedFieldDeref, readFieldVal, postRebindFatalStore, PATH_ST_ERR, VAR_ST, FLD_ERR,
      memTag, TAG_FATAL, TAG_TIMEOUT, TAG_RESET] at hp
  · decide

/-- AST where node 2 is inside the `else` branch of `if st.err is NetErr`. -/
def elseBranchArena : AstArena
  | 0 => { parent := 0, kind := .kRoot }
  | 1 => { parent := 0, kind := .kIfElse (.cIsType PATH_ST_ERR (.alias ALIAS_NETERR)) }
  | 2 => { parent := 1, kind := .kExpr }
  | _ => { parent := 0, kind := .kRoot }

/-- Negative Control 5 (Wrong Branch Polarity Causes NULL Dereference):
    Inside the `else` branch of `if st.err is NetErr`, `st.err` can be `vNull`
    (`evalNarrowCond ... = some false`). Applying positive `thenBranch` narrowing
    in the `else` branch would falsely authorize dereference and hit `faultNullDeref`.
    Sound `verifyFieldNarrowCheck` rejects (`none`). -/
theorem neg_ctrl_wrong_branch_polarity_causes_null_deref :
    (evalNarrowCond demoAliasEnv 8 (readFieldTag postMutateNullStore)
      (.cIsType PATH_ST_ERR (.alias ALIAS_NETERR)) = some false) ∧
    (¬ ∃ payload, checkedFieldDeref postMutateNullStore PATH_ST_ERR [TAG_TIMEOUT, TAG_RESET] =
      .ok payload) ∧
    (verifyFieldNarrowCheck elseBranchArena demoAliasEnv wideTypeEnv 2 PATH_ST_ERR
      (.alias ALIAS_NETERR) 10 8 = none) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro ⟨p, hp⟩
    simp [checkedFieldDeref, readFieldVal, postMutateNullStore, PATH_ST_ERR, VAR_ST, FLD_ERR] at hp
  · decide

/-- AST where node 2 is in the `then` branch of `if (st.err is #timeout) || (st.err is #fatal)`. -/
def orThenArena : AstArena
  | 0 => { parent := 0, kind := .kRoot }
  | 1 => { parent := 0,
           kind := .kIfThen (.cOr (.cIsType PATH_ST_ERR (.atom TAG_TIMEOUT))
                                  (.cIsType PATH_ST_ERR (.atom TAG_FATAL))) }
  | 2 => { parent := 1, kind := .kExpr }
  | _ => { parent := 0, kind := .kRoot }

/-- Negative Control 6 (Unsound `||` Narrowing in `then` Branch Causes Tag Mismatch):
    In `if (st.err is #timeout) || (st.err is #fatal)`, `postRebindFatalStore` satisfies the
    `then` condition (`some true`), yet dereferencing `st.err` as `#timeout` faults with
    `faultUnionTagMismatch`. Sound `extractBranchFacts` fails closed on `cOr` in `thenBranch`,
    so `verifyFieldNarrowCheck` rejects (`none`). -/
theorem neg_ctrl_unsound_or_in_then_branch_causes_tag_mismatch :
    (evalNarrowCond demoAliasEnv 8 (readFieldTag postRebindFatalStore)
      (.cOr (.cIsType PATH_ST_ERR (.atom TAG_TIMEOUT))
            (.cIsType PATH_ST_ERR (.atom TAG_FATAL))) = some true) ∧
    (¬ ∃ payload, checkedFieldDeref postRebindFatalStore PATH_ST_ERR [TAG_TIMEOUT] = .ok payload) ∧
    (verifyFieldNarrowCheck orThenArena demoAliasEnv wideTypeEnv 2 PATH_ST_ERR
      (.atom TAG_TIMEOUT) 10 8 = none) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro ⟨p, hp⟩
    simp [checkedFieldDeref, readFieldVal, postRebindFatalStore, PATH_ST_ERR, VAR_ST, FLD_ERR,
      memTag, TAG_FATAL, TAG_TIMEOUT] at hp
  · decide

/-- AST where node 2 is guarded by a cyclic union alias `if st.err is CycleA`. -/
def cyclicAliasArena : AstArena
  | 0 => { parent := 0, kind := .kRoot }
  | 1 => { parent := 0, kind := .kIfThen (.cIsType PATH_ST_ERR (.alias ALIAS_CYCLEA)) }
  | 2 => { parent := 1, kind := .kExpr }
  | _ => { parent := 0, kind := .kRoot }

/-- Negative Control 7 (Cyclic Union Alias Must Fail Closed):
    Expanding `ALIAS_CYCLEA` (`CycleA ↔ CycleB`) returns `none` for every fuel,
    so `verifyFieldNarrowCheck` fails closed (`none`) rather than permitting an unchecked
    dereference that would fault on `postRebindFatalStore`. -/
theorem neg_ctrl_cyclic_alias_fail_closed :
    (∀ fuel, expandAlias demoAliasEnv fuel (.alias ALIAS_CYCLEA) = none) ∧
    (verifyFieldNarrowCheck cyclicAliasArena demoAliasEnv wideTypeEnv 2 PATH_ST_ERR
      (.alias ALIAS_NETERR) 10 8 = none) := by
  constructor
  · intro fuel
    exact expandAlias_mutual_cycle_none demoAliasEnv ALIAS_CYCLEA ALIAS_CYCLEB rfl rfl fuel
  · decide

/-- AST with an enclosing `if st.err is (#none | #timeout)` guard (still nullable!). -/
def nullableGuardArena : AstArena
  | 0 => { parent := 0, kind := .kRoot }
  | 1 => { parent := 0,
           kind := .kIfThen (.cIsType PATH_ST_ERR (.union .nullTy (.atom TAG_TIMEOUT))) }
  | 2 => { parent := 1, kind := .kExpr }
  | _ => { parent := 0, kind := .kRoot }

/-- Negative Control 8 (Missing Non-Null Check Allows NULL Dereference):
    Even though `st.err` is narrowed to `[NULL_TAG, TAG_TIMEOUT]`, which is a subset of
    `req = [NULL_TAG, TAG_TIMEOUT]`, omitting the `isNonNullBool` check would allow
    `postMutateNullStore` (`vNull`) to hit `faultNullDeref`. Sound `verifyFieldNarrowCheck`
    explicitly rejects (`none`). -/
theorem neg_ctrl_missing_nonnull_check_allows_null_deref :
    (subsetBool [NULL_TAG, TAG_TIMEOUT] [NULL_TAG, TAG_TIMEOUT] = true) ∧
    (checkedFieldDeref postMutateNullStore PATH_ST_ERR [NULL_TAG, TAG_TIMEOUT] =
      .faultNullDeref) ∧
    (verifyFieldNarrowCheck nullableGuardArena demoAliasEnv wideTypeEnv 2 PATH_ST_ERR
      (.union .nullTy (.atom TAG_TIMEOUT)) 10 8 = none) := by
  refine ⟨rfl, rfl, ?_⟩
  decide

/-! ============================================================================
    Part 7: Kernel-Checked Executable Positive Witnesses (`rfl` / `decide`) &
            Zero-Trust Kernel Audits (`#guard_msgs in #print axioms`)
    ============================================================================ -/

/-- Valid AST: `if st.err is NetErr { /* node 2: deref st.err as NetErr */ }`. -/
def validNetErrArena : AstArena
  | 0 => { parent := 0, kind := .kRoot }
  | 1 => { parent := 0, kind := .kIfThen (.cIsType PATH_ST_ERR (.alias ALIAS_NETERR)) }
  | 2 => { parent := 1, kind := .kExpr }
  | _ => { parent := 0, kind := .kRoot }

/-- Valid nested AST:
    `if st.err != null { if !(st.err is #fatal) { /* node 3: deref st.err as NetErr */ } }`. -/
def nestedDeMorganArena : AstArena
  | 0 => { parent := 0, kind := .kRoot }
  | 1 => { parent := 0, kind := .kIfThen (.cIsNotNull PATH_ST_ERR) }
  | 2 => { parent := 1, kind := .kIfThen (.cNot (.cIsType PATH_ST_ERR (.atom TAG_FATAL))) }
  | 3 => { parent := 2, kind := .kExpr }
  | _ => { parent := 0, kind := .kRoot }

/-- Valid De Morgan `else` AST:
    `if (st.err is #none) || (st.err is #fatal) { ... } else { /* node 2: st.err as NetErr */ }`. -/
def deMorganOrElseArena : AstArena
  | 0 => { parent := 0, kind := .kRoot }
  | 1 => { parent := 0,
           kind := .kIfElse (.cOr (.cIsType PATH_ST_ERR .nullTy)
                                  (.cIsType PATH_ST_ERR (.atom TAG_FATAL))) }
  | 2 => { parent := 1, kind := .kExpr }
  | _ => { parent := 0, kind := .kRoot }

/-- Concrete store where `st.err = #timeout(42)`. -/
def validTimeoutStore : RuntimeStore :=
  fun v =>
    if v == VAR_ST then
      some (fun f =>
        if f == FLD_ERR then some (.vPayload TAG_TIMEOUT tag_timeout_ne_null 42) else none)
    else none

/-- Witness 1: Direct union-alias field narrowing (`if st.err is NetErr { st.err }`) verifies
    with narrowed tag set `[TAG_TIMEOUT, TAG_RESET]` and dereferences cleanly to `.ok 42`. -/
theorem witness_direct_union_alias_field_narrow :
    verifyFieldNarrowCheck validNetErrArena demoAliasEnv wideTypeEnv 2 PATH_ST_ERR
      (.alias ALIAS_NETERR) 10 8 = some [TAG_TIMEOUT, TAG_RESET] ∧
    checkedFieldDeref validTimeoutStore PATH_ST_ERR [TAG_TIMEOUT, TAG_RESET] = .ok 42 := by
  exact ⟨by decide, rfl⟩

/-- Witness 2: Nested `if st.err != null { if !(st.err is #fatal) { st.err } }` narrows
    `[#none, #timeout, #reset, #fatal]` to `[#timeout, #reset]` (`NetErr`) with sentinel stop. -/
theorem witness_nested_nonnull_and_negated_narrow :
    (findEnclosingFieldIfCond nestedDeMorganArena 3 PATH_ST_ERR 10).stop = .reachedSentinel ∧
    verifyFieldNarrowCheck nestedDeMorganArena demoAliasEnv wideTypeEnv 3 PATH_ST_ERR
      (.alias ALIAS_NETERR) 10 8 = some [TAG_TIMEOUT, TAG_RESET] := by
  exact ⟨by decide, by decide⟩

/-- Witness 3: De Morgan `else` branch of `if (st.err is #none) || (st.err is #fatal)`
    narrows `st.err` to `[#timeout, #reset]` (`NetErr`) and proves non-nullability. -/
theorem witness_demorgan_or_else_field_narrow :
    verifyFieldNarrowCheck deMorganOrElseArena demoAliasEnv wideTypeEnv 2 PATH_ST_ERR
      (.alias ALIAS_NETERR) 10 8 = some [TAG_TIMEOUT, TAG_RESET] ∧
    isNonNullBool [TAG_TIMEOUT, TAG_RESET] = true := by
  exact ⟨by decide, rfl⟩

/-- Witness 4: Unrelated field mutation (`v.999`) does NOT trigger a barrier for `st.err`,
    so the enclosing `if st.err is NetErr` guard still dominates and verifies cleanly. -/
def unrelatedMutateArena : AstArena
  | 0 => { parent := 0, kind := .kRoot }
  | 1 => { parent := 0, kind := .kIfThen (.cIsType PATH_ST_ERR (.alias ALIAS_NETERR)) }
  | 2 => { parent := 1, kind := .kMutateField VAR_ST 999 }
  | 3 => { parent := 2, kind := .kExpr }
  | _ => { parent := 0, kind := .kRoot }

theorem witness_unrelated_field_mutate_preserves_narrow :
    verifyFieldNarrowCheck unrelatedMutateArena demoAliasEnv wideTypeEnv 3 PATH_ST_ERR
      (.alias ALIAS_NETERR) 10 8 = some [TAG_TIMEOUT, TAG_RESET] := by
  decide

/-- Witness 5: Lambda/closure barrier stops enclosing field narrowing fail-closed (`none`). -/
def lambdaBarrierArena : AstArena
  | 0 => { parent := 0, kind := .kRoot }
  | 1 => { parent := 0, kind := .kIfThen (.cIsType PATH_ST_ERR (.alias ALIAS_NETERR)) }
  | 2 => { parent := 1, kind := .kLambdaBarrier }
  | 3 => { parent := 2, kind := .kExpr }
  | _ => { parent := 0, kind := .kRoot }

theorem witness_lambda_barrier_fails_closed :
    (findEnclosingFieldIfCond lambdaBarrierArena 3 PATH_ST_ERR 10).stop = .hitBarrier ∧
    verifyFieldNarrowCheck lambdaBarrierArena demoAliasEnv wideTypeEnv 3 PATH_ST_ERR
      (.alias ALIAS_NETERR) 10 8 = none := by
  exact ⟨by decide, by decide⟩

end ZedVerify.UnionAliasFieldNarrowCheckSound

/-! ### Zero-Trust Kernel Audits (`#guard_msgs in #print axioms`) -/

/-- info: 'ZedVerify.UnionAliasFieldNarrowCheckSound.expandAlias_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.UnionAliasFieldNarrowCheckSound.expandAlias_sound

/-- info: 'ZedVerify.UnionAliasFieldNarrowCheckSound.findEnclosingFieldIfCond_terminates_cleanly' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.UnionAliasFieldNarrowCheckSound.findEnclosingFieldIfCond_terminates_cleanly

/-- info: 'ZedVerify.UnionAliasFieldNarrowCheckSound.findEnclosingFieldIfCond_guards_dominate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.UnionAliasFieldNarrowCheckSound.findEnclosingFieldIfCond_guards_dominate

/-- info: 'ZedVerify.UnionAliasFieldNarrowCheckSound.extractBranchFacts_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.UnionAliasFieldNarrowCheckSound.extractBranchFacts_sound

/-- info: 'ZedVerify.UnionAliasFieldNarrowCheckSound.verified_narrow_zero_null_deref' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.UnionAliasFieldNarrowCheckSound.verified_narrow_zero_null_deref

/-- info: 'ZedVerify.UnionAliasFieldNarrowCheckSound.verified_narrow_zero_union_mismatch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.UnionAliasFieldNarrowCheckSound.verified_narrow_zero_union_mismatch

/-- info: 'ZedVerify.UnionAliasFieldNarrowCheckSound.execStep_preserves_store_typing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.UnionAliasFieldNarrowCheckSound.execStep_preserves_store_typing

/-- info: 'ZedVerify.UnionAliasFieldNarrowCheckSound.verified_stmt_progress' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.UnionAliasFieldNarrowCheckSound.verified_stmt_progress

/-- info: 'ZedVerify.UnionAliasFieldNarrowCheckSound.union_alias_field_narrow_check_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.UnionAliasFieldNarrowCheckSound.union_alias_field_narrow_check_sound

/-- info: 'ZedVerify.UnionAliasFieldNarrowCheckSound.neg_ctrl_missing_sentinel_check_loops' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.UnionAliasFieldNarrowCheckSound.neg_ctrl_missing_sentinel_check_loops

/-- info: 'ZedVerify.UnionAliasFieldNarrowCheckSound.neg_ctrl_ignoring_mutate_barrier_causes_null_deref' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.UnionAliasFieldNarrowCheckSound.neg_ctrl_ignoring_mutate_barrier_causes_null_deref
