/-
  Wave w86 — Zero-Trust Lean 4.36.0 Formal Soundness Proof (`w86_lean_14_parametric_nat`)
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/ParametricNaturalitySingleCaseSound.lean

  Reynolds Parametricity & Free-Theorem Naturality Discharging Polymorphic Fixed-Shape
  Laws from One Canonical Witness:
    1. Fixed-Shape Polynomial Container / Type-Expression IR (`GroundTy`, `TyExpr`):
       functorial interpretation (`TyExpr.eval`, `TyExpr.fmap`), functor identity and
       composition laws, Reynolds binary logical relation (`TyExpr.rel`), identity
       extension lemma (`TyExpr.rel_eq`), and graph-relation/map bridge
       (`TyExpr.rel_graphRel`).
    2. Reynolds Relational Parametricity & Free-Theorem Naturality Extraction:
       universal proof that relational parametricity implies naturality
       (`reynolds_parametricity_implies_naturality`), plus identity, composition, and
       extensionality closure.
    3. Syntax-Directed Polymorphic Compiler IR (`PolyTerm`) & Abstraction Theorem:
       well-typed pure polymorphic combinator IR (products, sums, fixed-length vector
       maps, lane permutations, broadcast, reverse, rotate, swap, concat, split) with
       denotational semantics (`PolyTerm.eval`), Reynolds Fundamental Theorem of
       Logical Relations (`polyTerm_fundamental_parametricity`), and automatic
       free-theorem naturality (`polyTerm_free_theorem_naturality`).
    4. Single-Witness Canonical Discharge Theorems (Fixed-Shape Yoneda Principle):
       - Unary fixed-shape discharge (`single_witness_discharge_finSeq`): ONE check at
         `A := Fin n` on `id` discharges `∀ A x, φ A x = ψ A x`.
       - Parametric unary discharge (`parametric_single_witness_discharge`).
       - Algebraic law discharge (involution, idempotence, commutation, inverse) from
         ONE witness at `Fin n`.
       - Binary product fixed-shape discharge (`single_witness_discharge_prod_finSeq`):
         ONE check at `A := Fin (m + n)` discharges `∀ A x y, φ A (x, y) = ψ A (x, y)`.
       - Constant-output collapse (`parametric_const_shape_invariant`): any parametric
         fixed-shape predicate/tag depends only on the shape `n`, discharged at `PUnit`.
    5. Length-Indexed `List` Bridge & Single-Witness List Discharge:
       canonical `List.finRange n` witness discharges fixed-length polymorphic `List`
       laws (`single_witness_discharge_list_fixed_len`) for all element types `A`.
    6. Concrete Polymorphic 4-Lane & 2x2 Shuffle Rewrite Suite Discharged from One Witness:
       `rev4` involution, `rotL4` 4-periodicity, `transpose2x2` involution,
       `rev4`/`swapPairs4` commutation, and `split2_2`/`concat2_2` round-trip.
    7. Master Soundness Theorem (`parametric_naturality_single_case_sound`).
    8. Four Concrete Negative-Control Counterexample / Refutation Theorems:
       (1) Ad-hoc type-inspecting non-parametric function passes `Fin 2` witness yet
           fails on `Nat`.
       (2) Non-injective duplicate witness (`fun _ => 0`) fails to separate distinct
           parametric `PolyTerm` functions (`id` vs `rev2`).
       (3) Variable-length natural `List` transformations agree on all length-2 lists
           yet disagree at length 3 (fixed-shape requirement is necessary).
       (4) Value-comparing `sort2Nat` breaks unrestricted naturality under order-reversing
           maps (unconstrained parametricity fails for `Ord`-dependent passes).
    9. Kernel `#print axioms` audit.

  Zero external dependencies (pure Lean 4 `Init` only).
  Zero trust assumptions: zero `sorry`, `admit`, `axiom`, `unsafe`,
  `implemented_by`, `extern`, `partial`, `native_decide`.
  Verified under `lean --trust=0 -DwarningAsError=true`.
-/

namespace ZedVerify.ParametricNaturalitySingleCaseSound

/-! ============================================================================
    SECTION 1: FIXED-SHAPE POLYNOMIAL TYPE IR, FUNCTOR LAWS & LOGICAL RELATIONS
    ============================================================================ -/

/-- Binary heterogeneous relation between semantic types `A` and `B`. -/
abbrev Rel (A B : Type) : Type := A → B → Prop

/-- Functional graph relation induced by a function `f : A → B`. -/
def graphRel {A B : Type} (f : A → B) : Rel A B :=
  fun a b => f a = b

/-- Fixed-shape length-`n` sequence (total map from `Fin n` to `A`). -/
abbrev FinSeq (n : Nat) (A : Type) : Type := Fin n → A

/-- Functorial `map` on fixed-shape sequences. -/
def FinSeq.map {n : Nat} {A B : Type} (f : A → B) (x : FinSeq n A) : FinSeq n B :=
  fun i => f (x i)

/-- Canonical single witness for shape `FinSeq n`: the identity indexing `i ↦ i`. -/
def canonicalFinSeq (n : Nat) : FinSeq n (Fin n) :=
  fun i => i

theorem FinSeq.map_id {n : Nat} {A : Type} (x : FinSeq n A) :
    FinSeq.map id x = x := rfl

theorem FinSeq.map_comp {n : Nat} {A B C : Type} (g : B → C) (f : A → B) (x : FinSeq n A) :
    FinSeq.map (g ∘ f) x = FinSeq.map g (FinSeq.map f x) := rfl

/-- Canonical representation lemma (Yoneda for `Fin n → _`):
    every fixed-shape sequence `x : FinSeq n A` is the functorial image of the
    single canonical witness `canonicalFinSeq n` under `x` itself. -/
theorem FinSeq.map_canonical {n : Nat} {A : Type} (x : FinSeq n A) :
    FinSeq.map x (canonicalFinSeq n) = x := rfl

/-- Ground monomorphic scalar types in ZedPL polymorphic IR (keeps `TyExpr : Type 0`). -/
inductive GroundTy where
  | gBool : GroundTy
  | gNat  : GroundTy
  | gInt  : GroundTy
  | gFin  : Nat → GroundTy

/-- Semantic interpretation of a `GroundTy`. -/
def GroundTy.eval : GroundTy → Type
  | .gBool  => Bool
  | .gNat   => Nat
  | .gInt   => Int
  | .gFin k => Fin k

/-- First-order strictly positive polynomial type-expression IR for ZedPL
    polymorphic generic containers with one type parameter `α`. -/
inductive TyExpr where
  | tvar   : TyExpr
  | tunit  : TyExpr
  | tconst : GroundTy → TyExpr
  | tprod  : TyExpr → TyExpr → TyExpr
  | tsum   : TyExpr → TyExpr → TyExpr
  | tvec   : Nat → TyExpr → TyExpr

/-- Semantic interpretation of a `TyExpr` at element type `A : Type`. -/
def TyExpr.eval : TyExpr → Type → Type
  | .tvar,       A => A
  | .tunit,      _ => PUnit
  | .tconst g,   _ => g.eval
  | .tprod T U,  A => T.eval A × U.eval A
  | .tsum T U,   A => T.eval A ⊕ U.eval A
  | .tvec n T,   A => FinSeq n (T.eval A)

/-- Functorial action `fmap` of a `TyExpr` on functions `f : A → B`. -/
def TyExpr.fmap {A B : Type} (f : A → B) : (T : TyExpr) → T.eval A → T.eval B
  | .tvar,       a          => f a
  | .tunit,      u          => u
  | .tconst _,   k          => k
  | .tprod T U,  (x, y)     => (T.fmap f x, U.fmap f y)
  | .tsum T _,   Sum.inl x  => Sum.inl (T.fmap f x)
  | .tsum _ U,   Sum.inr y  => Sum.inr (U.fmap f y)
  | .tvec _ T,   xs         => fun i => T.fmap f (xs i)

/-- Functor identity law for every `TyExpr`. -/
theorem TyExpr.fmap_id (T : TyExpr) {A : Type} (x : T.eval A) :
    T.fmap id x = x := by
  induction T with
  | tvar => rfl
  | tunit => rfl
  | tconst _ => rfl
  | tprod T U ihT ihU =>
      cases x with
      | mk a b =>
          exact Prod.ext (ihT a) (ihU b)
  | tsum T U ihT ihU =>
      cases x with
      | inl a => exact congrArg Sum.inl (ihT a)
      | inr b => exact congrArg Sum.inr (ihU b)
  | tvec n T ihT =>
      funext i
      exact ihT (x i)

/-- Functor composition law for every `TyExpr`. -/
theorem TyExpr.fmap_comp (T : TyExpr) {A B C : Type} (g : B → C) (f : A → B) (x : T.eval A) :
    T.fmap (g ∘ f) x = T.fmap g (T.fmap f x) := by
  induction T with
  | tvar => rfl
  | tunit => rfl
  | tconst _ => rfl
  | tprod T U ihT ihU =>
      cases x with
      | mk a b =>
          exact Prod.ext (ihT a) (ihU b)
  | tsum T U ihT ihU =>
      cases x with
      | inl a => exact congrArg Sum.inl (ihT a)
      | inr b => exact congrArg Sum.inr (ihU b)
  | tvec n T ihT =>
      funext i
      exact ihT (x i)

/-- Reynolds binary logical relation lifting `R : Rel A B` along a `TyExpr`. -/
def TyExpr.rel {A B : Type} (R : Rel A B) : (T : TyExpr) → Rel (T.eval A) (T.eval B)
  | .tvar,       a,         b         => R a b
  | .tunit,      _,         _         => True
  | .tconst _,   k1,        k2        => k1 = k2
  | .tprod T U,  (x1, y1),  (x2, y2)  => T.rel R x1 x2 ∧ U.rel R y1 y2
  | .tsum T _,   Sum.inl x, Sum.inl y => T.rel R x y
  | .tsum _ U,   Sum.inr x, Sum.inr y => U.rel R x y
  | .tsum _ _,   Sum.inl _, Sum.inr _ => False
  | .tsum _ _,   Sum.inr _, Sum.inl _ => False
  | .tvec _ T,   xs,        ys        => ∀ i, T.rel R (xs i) (ys i)

/-- **Reynolds Identity Extension Lemma**:
    lifting equality `Eq` through any `TyExpr` yields equality on `T.eval A`. -/
theorem TyExpr.rel_eq (T : TyExpr) {A : Type} (x y : T.eval A) :
    T.rel Eq x y ↔ x = y := by
  induction T with
  | tvar => exact Iff.rfl
  | tunit =>
      cases x; cases y
      exact ⟨fun _ => rfl, fun _ => trivial⟩
  | tconst _ => exact Iff.rfl
  | tprod T U ihT ihU =>
      cases x with
      | mk x1 x2 =>
          cases y with
          | mk y1 y2 =>
              constructor
              · intro ⟨h1, h2⟩
                exact Prod.ext ((ihT x1 y1).mp h1) ((ihU x2 y2).mp h2)
              · intro h
                cases h
                exact ⟨(ihT x1 x1).mpr rfl, (ihU x2 x2).mpr rfl⟩
  | tsum T U ihT ihU =>
      cases x <;> cases y
      · constructor
        · intro h; exact congrArg Sum.inl ((ihT _ _).mp h)
        · intro h; injection h with h'; exact (ihT _ _).mpr h'
      · exact ⟨False.elim, fun h => nomatch h⟩
      · exact ⟨False.elim, fun h => nomatch h⟩
      · constructor
        · intro h; exact congrArg Sum.inr ((ihU _ _).mp h)
        · intro h; injection h with h'; exact (ihU _ _).mpr h'
  | tvec n T ihT =>
      constructor
      · intro h
        funext i
        exact (ihT (x i) (y i)).mp (h i)
      · intro h i
        subst h
        exact (ihT (x i) (x i)).mpr rfl

/-- **Graph-Relation / Functorial-Map Bridge Lemma**:
    two values are related by `T.rel (graphRel f)` if and only if the second is the
    `T.fmap f`-image of the first. -/
theorem TyExpr.rel_graphRel (T : TyExpr) {A B : Type} (f : A → B)
    (x : T.eval A) (y : T.eval B) :
    T.rel (graphRel f) x y ↔ T.fmap f x = y := by
  induction T with
  | tvar => exact Iff.rfl
  | tunit =>
      cases x; cases y
      exact ⟨fun _ => rfl, fun _ => trivial⟩
  | tconst _ => exact Iff.rfl
  | tprod T U ihT ihU =>
      cases x with
      | mk x1 x2 =>
          cases y with
          | mk y1 y2 =>
              constructor
              · intro ⟨h1, h2⟩
                exact Prod.ext ((ihT x1 y1).mp h1) ((ihU x2 y2).mp h2)
              · intro h
                simp only [TyExpr.fmap] at h
                injection h with h1 h2
                exact ⟨(ihT x1 y1).mpr h1, (ihU x2 y2).mpr h2⟩
  | tsum T U ihT ihU =>
      cases x <;> cases y
      · constructor
        · intro h; exact congrArg Sum.inl ((ihT _ _).mp h)
        · intro h; simp only [TyExpr.fmap] at h; injection h with h'; exact (ihT _ _).mpr h'
      · exact ⟨False.elim, fun h => by simp only [TyExpr.fmap] at h; exact nomatch h⟩
      · exact ⟨False.elim, fun h => by simp only [TyExpr.fmap] at h; exact nomatch h⟩
      · constructor
        · intro h; exact congrArg Sum.inr ((ihU _ _).mp h)
        · intro h; simp only [TyExpr.fmap] at h; injection h with h'; exact (ihU _ _).mpr h'
  | tvec n T ihT =>
      constructor
      · intro h
        funext i
        exact (ihT (x i) (y i)).mp (h i)
      · intro h i
        have hi : T.fmap f (x i) = y i := congrFun h i
        exact (ihT (x i) (y i)).mpr hi

/-! ============================================================================
    SECTION 2: REYNOLDS PARAMETRICITY & FREE-THEOREM NATURALITY EXTRACTION
    ============================================================================ -/

/-- A polymorphic family `φ : ∀ A, T.eval A → U.eval A` is **Reynolds relationally
    parametric** if it preserves every binary logical relation `R : Rel A B`. -/
def RelParametric (T U : TyExpr) (φ : ∀ A : Type, T.eval A → U.eval A) : Prop :=
  ∀ (A B : Type) (R : Rel A B) (x : T.eval A) (y : T.eval B),
    T.rel R x y → U.rel R (φ A x) (φ B y)

/-- A polymorphic family `φ : ∀ A, T.eval A → U.eval A` is a **natural transformation**
    if it commutes with `fmap f` for every function `f : A → B`. -/
def NaturalTrans (T U : TyExpr) (φ : ∀ A : Type, T.eval A → U.eval A) : Prop :=
  ∀ (A B : Type) (f : A → B) (x : T.eval A),
    U.fmap f (φ A x) = φ B (T.fmap f x)

/-- **Wadler-Reynolds Free Theorem (Relational Parametricity → Naturality)**:
    every relationally parametric polymorphic function `φ` automatically satisfies
    the free-theorem naturality square `U.fmap f (φ A x) = φ B (T.fmap f x)`. -/
theorem reynolds_parametricity_implies_naturality {T U : TyExpr}
    {φ : ∀ A : Type, T.eval A → U.eval A}
    (hparam : RelParametric T U φ) :
    NaturalTrans T U φ := by
  intro A B f x
  have hx : T.rel (graphRel f) x (T.fmap f x) :=
    (T.rel_graphRel f x (T.fmap f x)).mpr rfl
  have hy : U.rel (graphRel f) (φ A x) (φ B (T.fmap f x)) :=
    hparam A B (graphRel f) x (T.fmap f x) hx
  exact (U.rel_graphRel f (φ A x) (φ B (T.fmap f x))).mp hy

/-- Identity polymorphic family is relationally parametric. -/
theorem relParametric_id (T : TyExpr) :
    RelParametric T T (fun _ x => x) := by
  intro _ _ _ _ _ h
  exact h

/-- Composition preserves relational parametricity. -/
theorem relParametric_comp {T U V : TyExpr}
    {ψ : ∀ A : Type, U.eval A → V.eval A}
    {φ : ∀ A : Type, T.eval A → U.eval A}
    (hψ : RelParametric U V ψ) (hφ : RelParametric T U φ) :
    RelParametric T V (fun A x => ψ A (φ A x)) := by
  intro A B R x y hxy
  exact hψ A B R (φ A x) (φ B y) (hφ A B R x y hxy)

/-- Composition preserves naturality. -/
theorem naturalTrans_comp {T U V : TyExpr}
    {ψ : ∀ A : Type, U.eval A → V.eval A}
    {φ : ∀ A : Type, T.eval A → U.eval A}
    (hψ : NaturalTrans U V ψ) (hφ : NaturalTrans T U φ) :
    NaturalTrans T V (fun A x => ψ A (φ A x)) := by
  intro A B f x
  rw [hψ A B f (φ A x), hφ A B f x]

/-- Extensional equivalence preserves naturality. -/
theorem naturalTrans_ext {T U : TyExpr}
    {φ ψ : ∀ A : Type, T.eval A → U.eval A}
    (hφ : NaturalTrans T U φ)
    (heq : ∀ (A : Type) (x : T.eval A), φ A x = ψ A x) :
    NaturalTrans T U ψ := by
  intro A B f x
  rw [← heq A x, ← heq B (T.fmap f x)]
  exact hφ A B f x

/-! ============================================================================
    SECTION 3: POLYMORPHIC COMPILER IR (`PolyTerm`) & ABSTRACTION THEOREM
    ============================================================================ -/

/-- Well-typed pure polymorphic combinator IR (`PolyTerm T U`), representing
    parametric ZedPL generic data-movement, container, and lane-shuffle kernels. -/
inductive PolyTerm : TyExpr → TyExpr → Type where
  | id       : {T : TyExpr} → PolyTerm T T
  | comp     : {T U V : TyExpr} → PolyTerm U V → PolyTerm T U → PolyTerm T V
  | unit     : {T : TyExpr} → PolyTerm T .tunit
  | const    : {T : TyExpr} → {g : GroundTy} → g.eval → PolyTerm T (.tconst g)
  | pair     : {T U V : TyExpr} → PolyTerm T U → PolyTerm T V → PolyTerm T (.tprod U V)
  | fst      : {T U : TyExpr} → PolyTerm (.tprod T U) T
  | snd      : {T U : TyExpr} → PolyTerm (.tprod T U) U
  | inl      : {T U : TyExpr} → PolyTerm T (.tsum T U)
  | inr      : {T U : TyExpr} → PolyTerm U (.tsum T U)
  | caseSum  : {T U V : TyExpr} → PolyTerm T V → PolyTerm U V → PolyTerm (.tsum T U) V
  | vmap     : {n : Nat} → {T U : TyExpr} → PolyTerm T U → PolyTerm (.tvec n T) (.tvec n U)
  | vreindex : {m n : Nat} → {T : TyExpr} → (Fin m → Fin n) → PolyTerm (.tvec n T) (.tvec m T)
  | vget     : {n : Nat} → {T : TyExpr} → Fin n → PolyTerm (.tvec n T) T
  | vconst   : {n : Nat} → {T : TyExpr} → PolyTerm T (.tvec n T)
  | vconcat  : {m n : Nat} → {T : TyExpr} →
      PolyTerm (.tprod (.tvec m T) (.tvec n T)) (.tvec (m + n) T)
  | vsplit   : {m n : Nat} → {T : TyExpr} →
      PolyTerm (.tvec (m + n) T) (.tprod (.tvec m T) (.tvec n T))

/-- Helper: concatenate two fixed-shape sequences of lengths `m` and `n`. -/
def finSeqConcat {m n : Nat} {A : Type} (xs : FinSeq m A) (ys : FinSeq n A) :
    FinSeq (m + n) A :=
  fun i =>
    if h : i.val < m then
      xs ⟨i.val, h⟩
    else
      ys ⟨i.val - m, by omega⟩

/-- Helper: split a fixed-shape sequence of length `m + n` into prefix `m` and suffix `n`. -/
def finSeqSplit {m n : Nat} {A : Type} (zs : FinSeq (m + n) A) :
    FinSeq m A × FinSeq n A :=
  (fun i => zs ⟨i.val, by omega⟩, fun j => zs ⟨m + j.val, by omega⟩)

/-- Denotational semantics of `PolyTerm` at any semantic type `A : Type`. -/
def PolyTerm.eval : {T U : TyExpr} → PolyTerm T U → (A : Type) → T.eval A → U.eval A
  | _, _, .id,            _, x          => x
  | _, _, .comp g f,      A, x          => g.eval A (f.eval A x)
  | _, _, .unit,          _, _          => PUnit.unit
  | _, _, .const k,       _, _          => k
  | _, _, .pair f g,      A, x          => (f.eval A x, g.eval A x)
  | _, _, .fst,           _, (x, _)     => x
  | _, _, .snd,           _, (_, y)     => y
  | _, _, .inl,           _, x          => Sum.inl x
  | _, _, .inr,           _, y          => Sum.inr y
  | _, _, .caseSum f _,   A, Sum.inl x  => f.eval A x
  | _, _, .caseSum _ g,   A, Sum.inr y  => g.eval A y
  | _, _, .vmap f,        A, xs         => fun i => f.eval A (xs i)
  | _, _, .vreindex σ,    _, xs         => fun i => xs (σ i)
  | _, _, .vget idx,      _, xs         => xs idx
  | _, _, .vconst,        _, x          => fun _ => x
  | _, _, .vconcat,       _, (xs, ys)   => finSeqConcat xs ys
  | _, _, .vsplit,        _, zs         => finSeqSplit zs

/-- **Reynolds Abstraction Theorem (Fundamental Theorem of Logical Relations)** for
    the polymorphic compiler IR `PolyTerm`: every well-typed `PolyTerm` is
    automatically Reynolds relationally parametric. -/
theorem polyTerm_fundamental_parametricity {T U : TyExpr} (t : PolyTerm T U) :
    RelParametric T U t.eval := by
  induction t with
  | id =>
      intro _ _ _ _ _ h; exact h
  | comp g f ihg ihf =>
      intro A B R x y hxy
      exact ihg A B R (f.eval A x) (f.eval B y) (ihf A B R x y hxy)
  | unit =>
      intro _ _ _ _ _ _; exact trivial
  | const k =>
      intro _ _ _ _ _ _; rfl
  | pair f g ihf ihg =>
      intro A B R x y hxy
      exact ⟨ihf A B R x y hxy, ihg A B R x y hxy⟩
  | fst =>
      intro _ _ _ x y hxy
      cases x; cases y; exact hxy.1
  | snd =>
      intro _ _ _ x y hxy
      cases x; cases y; exact hxy.2
  | inl =>
      intro _ _ _ _ _ hxy; exact hxy
  | inr =>
      intro _ _ _ _ _ hxy; exact hxy
  | caseSum f g ihf ihg =>
      intro A B R x y hxy
      cases x <;> cases y
      · exact ihf A B R _ _ hxy
      · exact False.elim hxy
      · exact False.elim hxy
      · exact ihg A B R _ _ hxy
  | vmap f ihf =>
      intro A B R xs ys hxy i
      exact ihf A B R (xs i) (ys i) (hxy i)
  | vreindex σ =>
      intro _ _ _ _ _ hxy i
      exact hxy (σ i)
  | vget idx =>
      intro _ _ _ _ _ hxy
      exact hxy idx
  | vconst =>
      intro _ _ _ _ _ hxy _
      exact hxy
  | vconcat =>
      intro _ _ _ p q hpq i
      cases p with
      | mk xs1 ys1 =>
          cases q with
          | mk xs2 ys2 =>
              simp only [PolyTerm.eval, finSeqConcat]
              split
              · exact hpq.1 ⟨i.val, by assumption⟩
              · exact hpq.2 ⟨i.val - _, by omega⟩
  | vsplit =>
      intro _ _ _ xs ys hxy
      constructor
      · intro i; exact hxy ⟨i.val, by omega⟩
      · intro j; exact hxy ⟨_ + j.val, by omega⟩

/-- **Automatic Free-Theorem Naturality for `PolyTerm`**:
    every well-typed `PolyTerm` commutes with `TyExpr.fmap f`. -/
theorem polyTerm_free_theorem_naturality {T U : TyExpr} (t : PolyTerm T U) :
    NaturalTrans T U t.eval :=
  reynolds_parametricity_implies_naturality (polyTerm_fundamental_parametricity t)

/-! ============================================================================
    SECTION 4: SINGLE-WITNESS CANONICAL DISCHARGE THEOREMS (FIXED-SHAPE YONEDA)
    ============================================================================ -/

/-- Convenience abbreviation: the `n`-element polymorphic vector type expression. -/
abbrev VecTy (n : Nat) : TyExpr := .tvec n .tvar

/-- `VecTy n` evaluates to `FinSeq n A`. -/
theorem VecTy_eval (n : Nat) (A : Type) : (VecTy n).eval A = FinSeq n A := rfl

/-- `VecTy n`'s `fmap` is `FinSeq.map`. -/
theorem VecTy_fmap {n : Nat} {A B : Type} (f : A → B) (x : FinSeq n A) :
    (VecTy n).fmap f x = FinSeq.map f x := rfl

/-- **Canonical Evaluation Identity (Yoneda Factorization for Fixed-Shape Natural Maps)**:
    for any natural transformation `φ : ∀ A, FinSeq n A → U.eval A`, its value on
    ANY type `A` and ANY input `x : FinSeq n A` is uniquely determined by mapping `x`
    over its SINGLE canonical evaluation `φ (Fin n) (canonicalFinSeq n)`. -/
theorem natural_factor_through_canonical {n : Nat} {U : TyExpr}
    {φ : ∀ A : Type, (VecTy n).eval A → U.eval A}
    (hnat : NaturalTrans (VecTy n) U φ)
    (A : Type) (x : FinSeq n A) :
    φ A x = U.fmap x (φ (Fin n) (canonicalFinSeq n)) := by
  have h := hnat (Fin n) A x (canonicalFinSeq n)
  have hcan : (VecTy n).fmap x (canonicalFinSeq n) = x := rfl
  rw [hcan] at h
  exact h.symm

/-- **Master Unary Single-Witness Discharge Theorem**:
    if `φ` and `ψ` are natural transformations out of `VecTy n`, then checking their
    equality on the SINGLE canonical witness `canonicalFinSeq n : FinSeq n (Fin n)`
    discharges `∀ A x, φ A x = ψ A x` for ALL types `A : Type` and ALL `x : FinSeq n A`. -/
theorem single_witness_discharge_finSeq {n : Nat} {U : TyExpr}
    {φ ψ : ∀ A : Type, (VecTy n).eval A → U.eval A}
    (hφ : NaturalTrans (VecTy n) U φ)
    (hψ : NaturalTrans (VecTy n) U ψ)
    (hwitness : φ (Fin n) (canonicalFinSeq n) = ψ (Fin n) (canonicalFinSeq n)) :
    ∀ (A : Type) (x : FinSeq n A), φ A x = ψ A x := by
  intro A x
  rw [natural_factor_through_canonical hφ A x,
      natural_factor_through_canonical hψ A x,
      hwitness]

/-- **Reynolds-Parametric Single-Witness Discharge Theorem**:
    discharges `∀ A x, φ A x = ψ A x` directly from relational parametricity and ONE
    witness at `Fin n`. -/
theorem parametric_single_witness_discharge {n : Nat} {U : TyExpr}
    {φ ψ : ∀ A : Type, (VecTy n).eval A → U.eval A}
    (hφ : RelParametric (VecTy n) U φ)
    (hψ : RelParametric (VecTy n) U ψ)
    (hwitness : φ (Fin n) (canonicalFinSeq n) = ψ (Fin n) (canonicalFinSeq n)) :
    ∀ (A : Type) (x : FinSeq n A), φ A x = ψ A x :=
  single_witness_discharge_finSeq
    (reynolds_parametricity_implies_naturality hφ)
    (reynolds_parametricity_implies_naturality hψ)
    hwitness

/-- **`PolyTerm` Single-Witness Equivalence Discharge**:
    two `PolyTerm (VecTy n) U` programs are semantically equivalent at ALL types `A`
    and ALL inputs `x` if they agree on the single canonical witness at `Fin n`. -/
theorem polyTerm_single_witness_equiv {n : Nat} {U : TyExpr}
    (t1 t2 : PolyTerm (VecTy n) U)
    (hwitness : t1.eval (Fin n) (canonicalFinSeq n) = t2.eval (Fin n) (canonicalFinSeq n)) :
    ∀ (A : Type) (x : FinSeq n A), t1.eval A x = t2.eval A x :=
  single_witness_discharge_finSeq
    (polyTerm_free_theorem_naturality t1)
    (polyTerm_free_theorem_naturality t2)
    hwitness

/-- **Single-Witness Discharge for Involution Laws (`φ (φ x) = x`)**. -/
theorem single_witness_involution {n : Nat}
    {φ : ∀ A : Type, (VecTy n).eval A → (VecTy n).eval A}
    (hφ : NaturalTrans (VecTy n) (VecTy n) φ)
    (hwitness : φ (Fin n) (φ (Fin n) (canonicalFinSeq n)) = canonicalFinSeq n) :
    ∀ (A : Type) (x : FinSeq n A), φ A (φ A x) = x :=
  single_witness_discharge_finSeq
    (naturalTrans_comp hφ hφ)
    (reynolds_parametricity_implies_naturality (relParametric_id (VecTy n)))
    hwitness

/-- **Single-Witness Discharge for Idempotence Laws (`φ (φ x) = φ x`)**. -/
theorem single_witness_idempotent {n : Nat}
    {φ : ∀ A : Type, (VecTy n).eval A → (VecTy n).eval A}
    (hφ : NaturalTrans (VecTy n) (VecTy n) φ)
    (hwitness : φ (Fin n) (φ (Fin n) (canonicalFinSeq n)) = φ (Fin n) (canonicalFinSeq n)) :
    ∀ (A : Type) (x : FinSeq n A), φ A (φ A x) = φ A x :=
  single_witness_discharge_finSeq (naturalTrans_comp hφ hφ) hφ hwitness

/-- **Single-Witness Discharge for Commutation Laws (`φ (ψ x) = ψ (φ x)`)**. -/
theorem single_witness_commute {n : Nat}
    {φ ψ : ∀ A : Type, (VecTy n).eval A → (VecTy n).eval A}
    (hφ : NaturalTrans (VecTy n) (VecTy n) φ)
    (hψ : NaturalTrans (VecTy n) (VecTy n) ψ)
    (hwitness : φ (Fin n) (ψ (Fin n) (canonicalFinSeq n)) =
                ψ (Fin n) (φ (Fin n) (canonicalFinSeq n))) :
    ∀ (A : Type) (x : FinSeq n A), φ A (ψ A x) = ψ A (φ A x) :=
  single_witness_discharge_finSeq
    (naturalTrans_comp hφ hψ)
    (naturalTrans_comp hψ hφ)
    hwitness

/-- **Single-Witness Discharge for Left-Inverse Laws (`ψ (φ x) = x`)**. -/
theorem single_witness_left_inverse {n m : Nat}
    {φ : ∀ A : Type, (VecTy n).eval A → (VecTy m).eval A}
    {ψ : ∀ A : Type, (VecTy m).eval A → (VecTy n).eval A}
    (hφ : NaturalTrans (VecTy n) (VecTy m) φ)
    (hψ : NaturalTrans (VecTy m) (VecTy n) ψ)
    (hwitness : ψ (Fin n) (φ (Fin n) (canonicalFinSeq n)) = canonicalFinSeq n) :
    ∀ (A : Type) (x : FinSeq n A), ψ A (φ A x) = x :=
  single_witness_discharge_finSeq
    (naturalTrans_comp hψ hφ)
    (reynolds_parametricity_implies_naturality (relParametric_id (VecTy n)))
    hwitness

/-- **Constant-Output Collapse Theorem**:
    any natural polymorphic function from fixed shape `VecTy n` into a constant
    ground type `g` (e.g. `Bool`, `Nat`, `Int`, `Fin k`) is completely independent of
    both the element type `A` and the element values `x`, equal to its single `PUnit`
    witness. -/
theorem parametric_const_shape_invariant {n : Nat} {g : GroundTy}
    {φ : ∀ A : Type, (VecTy n).eval A → (TyExpr.tconst g).eval A}
    (hφ : RelParametric (VecTy n) (.tconst g) φ) :
    ∀ (A : Type) (x : FinSeq n A), φ A x = φ PUnit (fun _ => PUnit.unit) := by
  have hnat := reynolds_parametricity_implies_naturality hφ
  intro A x
  exact hnat A PUnit (fun _ => PUnit.unit) x

/-- Canonical binary-product witness for `VecTy m × VecTy n` at `A := Fin (m + n)`:
    left vector occupies indices `0 .. m - 1`, right vector occupies `m .. m + n - 1`. -/
def canonicalProdFinSeq (m n : Nat) :
    FinSeq m (Fin (m + n)) × FinSeq n (Fin (m + n)) :=
  (fun i => ⟨i.val, by omega⟩, fun j => ⟨m + j.val, by omega⟩)

/-- Eliminator mapping `Fin (m + n)` into `A` given `(x : FinSeq m A, y : FinSeq n A)`. -/
def prodWitnessMap {m n : Nat} {A : Type} (x : FinSeq m A) (y : FinSeq n A) :
    Fin (m + n) → A :=
  finSeqConcat x y

theorem prodWitnessMap_canonical {m n : Nat} {A : Type}
    (x : FinSeq m A) (y : FinSeq n A) :
    (TyExpr.tprod (VecTy m) (VecTy n)).fmap (prodWitnessMap x y) (canonicalProdFinSeq m n) =
      (x, y) := by
  apply Prod.ext
  · funext i
    dsimp [TyExpr.fmap, canonicalProdFinSeq, prodWitnessMap, finSeqConcat]
    split
    · rfl
    · omega
  · funext j
    dsimp [TyExpr.fmap, canonicalProdFinSeq, prodWitnessMap, finSeqConcat]
    split
    · omega
    · have heq : (⟨m + j.val - m, by omega⟩ : Fin n) = j := by
        apply Fin.ext
        dsimp
        omega
      rw [heq]

/-- **Binary Product Fixed-Shape Single-Witness Discharge Theorem**:
    if `φ` and `ψ` are natural transformations out of `VecTy m × VecTy n`, then
    ONE single check at `A := Fin (m + n)` on `canonicalProdFinSeq m n` discharges
    `∀ A x y, φ A (x, y) = ψ A (x, y)` for ALL types `A` and ALL pairs `(x, y)`. -/
theorem single_witness_discharge_prod_finSeq {m n : Nat} {U : TyExpr}
    {φ ψ : ∀ A : Type, (TyExpr.tprod (VecTy m) (VecTy n)).eval A → U.eval A}
    (hφ : NaturalTrans (.tprod (VecTy m) (VecTy n)) U φ)
    (hψ : NaturalTrans (.tprod (VecTy m) (VecTy n)) U ψ)
    (hwitness : φ (Fin (m + n)) (canonicalProdFinSeq m n) =
                ψ (Fin (m + n)) (canonicalProdFinSeq m n)) :
    ∀ (A : Type) (x : FinSeq m A) (y : FinSeq n A), φ A (x, y) = ψ A (x, y) := by
  intro A x y
  have h1 := hφ (Fin (m + n)) A (prodWitnessMap x y) (canonicalProdFinSeq m n)
  have h2 := hψ (Fin (m + n)) A (prodWitnessMap x y) (canonicalProdFinSeq m n)
  rw [prodWitnessMap_canonical x y] at h1 h2
  exact h1.symm.trans ((congrArg (U.fmap (prodWitnessMap x y)) hwitness).trans h2)

/-! ============================================================================
    SECTION 5: LENGTH-INDEXED `List` BRIDGE & SINGLE-WITNESS LIST DISCHARGE
    ============================================================================ -/

/-- Polymorphic naturality for `List` transformations. -/
def ListNatural (φ : ∀ A : Type, List A → List A) : Prop :=
  ∀ (A B : Type) (f : A → B) (xs : List A), (φ A xs).map f = φ B (xs.map f)

/-- Canonical `List` witness of length `n`: `[0, 1, ..., n - 1]` of type `List (Fin n)`. -/
def canonicalList (n : Nat) : List (Fin n) :=
  List.finRange n

/-- Helper: mapping `fun i => xs.get i` over `List.finRange xs.length` recovers `xs`. -/
theorem list_map_get_finRange {A : Type} (xs : List A) :
    (List.finRange xs.length).map (fun i => xs.get i) = xs := by
  apply List.ext_getElem
  · simp [List.length_finRange]
  · intro i h1 h2
    simp [List.getElem_finRange]

/-- **Length-Indexed `List` Single-Witness Discharge Theorem**:
    for any two natural polymorphic `List` transformations `φ, ψ`, checking ONE
    single canonical input `List.finRange n : List (Fin n)` discharges
    `∀ (A : Type) (xs : List A), xs.length = n → φ A xs = ψ A xs` for ALL types `A`
    and ALL lists of length `n`. -/
theorem single_witness_discharge_list_fixed_len {n : Nat}
    {φ ψ : ∀ A : Type, List A → List A}
    (hφ : ListNatural φ)
    (hψ : ListNatural ψ)
    (hwitness : φ (Fin n) (canonicalList n) = ψ (Fin n) (canonicalList n)) :
    ∀ (A : Type) (xs : List A), xs.length = n → φ A xs = ψ A xs := by
  intro A xs hlen
  subst hlen
  let idxMap : Fin xs.length → A := fun i => xs.get i
  have hcan : (canonicalList xs.length).map idxMap = xs :=
    list_map_get_finRange xs
  have h1 := hφ (Fin xs.length) A idxMap (canonicalList xs.length)
  have h2 := hψ (Fin xs.length) A idxMap (canonicalList xs.length)
  rw [hcan] at h1 h2
  rw [← h1, ← h2, hwitness]

/-! ============================================================================
    SECTION 6: CONCRETE 4-LANE & 2x2 POLYMORPHIC SHUFFLE SUITE (ONE-WITNESS PROOFS)
    ============================================================================ -/

/-- 4-lane reversal index permutation: `(0,1,2,3) ↦ (3,2,1,0)`. -/
def rev4Perm : Fin 4 → Fin 4
  | ⟨0, _⟩ => ⟨3, by omega⟩
  | ⟨1, _⟩ => ⟨2, by omega⟩
  | ⟨2, _⟩ => ⟨1, by omega⟩
  | ⟨3, _⟩ => ⟨0, by omega⟩

/-- 4-lane rotate-left-by-1 index permutation: `(0,1,2,3) ↦ (1,2,3,0)`. -/
def rotL4Perm : Fin 4 → Fin 4
  | ⟨0, _⟩ => ⟨1, by omega⟩
  | ⟨1, _⟩ => ⟨2, by omega⟩
  | ⟨2, _⟩ => ⟨3, by omega⟩
  | ⟨3, _⟩ => ⟨0, by omega⟩

/-- 2x2 matrix transpose index permutation: `(0,1,2,3) ↦ (0,2,1,3)`. -/
def transpose2x2Perm : Fin 4 → Fin 4
  | ⟨0, _⟩ => ⟨0, by omega⟩
  | ⟨1, _⟩ => ⟨2, by omega⟩
  | ⟨2, _⟩ => ⟨1, by omega⟩
  | ⟨3, _⟩ => ⟨3, by omega⟩

/-- 4-lane adjacent-pair swap index permutation: `(0,1,2,3) ↦ (1,0,3,2)`. -/
def swapPairs4Perm : Fin 4 → Fin 4
  | ⟨0, _⟩ => ⟨1, by omega⟩
  | ⟨1, _⟩ => ⟨0, by omega⟩
  | ⟨2, _⟩ => ⟨3, by omega⟩
  | ⟨3, _⟩ => ⟨2, by omega⟩

def rev4Term : PolyTerm (VecTy 4) (VecTy 4) := .vreindex rev4Perm
def rotL4Term : PolyTerm (VecTy 4) (VecTy 4) := .vreindex rotL4Perm
def transpose2x2Term : PolyTerm (VecTy 4) (VecTy 4) := .vreindex transpose2x2Perm
def swapPairs4Term : PolyTerm (VecTy 4) (VecTy 4) := .vreindex swapPairs4Perm

/-- `rev4` is an involution for ALL types `A` and ALL 4-vectors, discharged from ONE
    canonical `Fin 4` witness. -/
theorem rev4_involution_all_types :
    ∀ (A : Type) (x : FinSeq 4 A),
      rev4Term.eval A (rev4Term.eval A x) = x := by
  apply single_witness_involution (polyTerm_free_theorem_naturality rev4Term)
  funext i
  match i with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl

/-- `rotL4` has period 4 for ALL types `A` and ALL 4-vectors, discharged from ONE
    canonical `Fin 4` witness. -/
theorem rotL4_period4_all_types :
    ∀ (A : Type) (x : FinSeq 4 A),
      rotL4Term.eval A (rotL4Term.eval A (rotL4Term.eval A (rotL4Term.eval A x))) = x := by
  have hnat := polyTerm_free_theorem_naturality rotL4Term
  have h4 : NaturalTrans (VecTy 4) (VecTy 4)
      (fun A x => rotL4Term.eval A (rotL4Term.eval A (rotL4Term.eval A (rotL4Term.eval A x)))) :=
    naturalTrans_comp hnat (naturalTrans_comp hnat (naturalTrans_comp hnat hnat))
  apply single_witness_discharge_finSeq h4
    (reynolds_parametricity_implies_naturality (relParametric_id (VecTy 4)))
  funext i
  match i with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl

/-- `transpose2x2` is an involution for ALL types `A` and ALL 2x2 flat matrices,
    discharged from ONE canonical `Fin 4` witness. -/
theorem transpose2x2_involution_all_types :
    ∀ (A : Type) (x : FinSeq 4 A),
      transpose2x2Term.eval A (transpose2x2Term.eval A x) = x := by
  apply single_witness_involution (polyTerm_free_theorem_naturality transpose2x2Term)
  funext i
  match i with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl

/-- `rev4` and `swapPairs4` commute for ALL types `A` and ALL 4-vectors, discharged
    from ONE canonical `Fin 4` witness. -/
theorem rev4_swapPairs4_commute_all_types :
    ∀ (A : Type) (x : FinSeq 4 A),
      rev4Term.eval A (swapPairs4Term.eval A x) =
      swapPairs4Term.eval A (rev4Term.eval A x) := by
  apply single_witness_commute
    (polyTerm_free_theorem_naturality rev4Term)
    (polyTerm_free_theorem_naturality swapPairs4Term)
  funext i
  match i with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl

/-- `vsplit ∘ vconcat = id` on `VecTy 2 × VecTy 2` for ALL types `A` and ALL pairs,
    discharged from ONE canonical `Fin 4` witness. -/
theorem split2_2_concat2_2_roundtrip_all_types :
    ∀ (A : Type) (x : FinSeq 2 A) (y : FinSeq 2 A),
      (PolyTerm.comp (PolyTerm.vsplit (m := 2) (n := 2) (T := .tvar))
                     (PolyTerm.vconcat (m := 2) (n := 2) (T := .tvar))).eval A (x, y) = (x, y) := by
  let roundtrip : PolyTerm (.tprod (VecTy 2) (VecTy 2)) (.tprod (VecTy 2) (VecTy 2)) :=
    .comp (.vsplit (m := 2) (n := 2) (T := .tvar))
          (.vconcat (m := 2) (n := 2) (T := .tvar))
  apply single_witness_discharge_prod_finSeq
    (polyTerm_free_theorem_naturality roundtrip)
    (reynolds_parametricity_implies_naturality (relParametric_id (.tprod (VecTy 2) (VecTy 2))))
  apply Prod.ext
  · funext i
    match i with
    | ⟨0, _⟩ | ⟨1, _⟩ => rfl
  · funext j
    match j with
    | ⟨0, _⟩ | ⟨1, _⟩ => rfl

/-! ============================================================================
    SECTION 7: MASTER SOUNDNESS THEOREM
    ============================================================================ -/

/-- **Master Soundness Theorem (`parametric_naturality_single_case_sound`)**:
    unifies Reynolds parametricity for `PolyTerm`, free-theorem naturality extraction,
    unary and binary fixed-shape single-witness discharge, fixed-length `List`
    single-witness discharge, and the verified 4-lane polymorphic shuffle suite. -/
theorem parametric_naturality_single_case_sound :
    -- (1) Reynolds Abstraction Theorem for PolyTerm IR
    (∀ (T U : TyExpr) (t : PolyTerm T U), RelParametric T U t.eval) ∧
    -- (2) Free-Theorem Naturality Extraction
    (∀ (T U : TyExpr) (φ : ∀ A : Type, T.eval A → U.eval A),
      RelParametric T U φ → NaturalTrans T U φ) ∧
    -- (3) Unary Fixed-Shape Single-Witness Discharge
    (∀ (n : Nat) (U : TyExpr)
      (φ ψ : ∀ A : Type, (VecTy n).eval A → U.eval A),
      RelParametric (VecTy n) U φ →
      RelParametric (VecTy n) U ψ →
      φ (Fin n) (canonicalFinSeq n) = ψ (Fin n) (canonicalFinSeq n) →
      ∀ (A : Type) (x : FinSeq n A), φ A x = ψ A x) ∧
    -- (4) Binary Product Fixed-Shape Single-Witness Discharge
    (∀ (m n : Nat) (U : TyExpr)
      (φ ψ : ∀ A : Type, (TyExpr.tprod (VecTy m) (VecTy n)).eval A → U.eval A),
      NaturalTrans (.tprod (VecTy m) (VecTy n)) U φ →
      NaturalTrans (.tprod (VecTy m) (VecTy n)) U ψ →
      φ (Fin (m + n)) (canonicalProdFinSeq m n) =
        ψ (Fin (m + n)) (canonicalProdFinSeq m n) →
      ∀ (A : Type) (x : FinSeq m A) (y : FinSeq n A), φ A (x, y) = ψ A (x, y)) ∧
    -- (5) Length-Indexed List Single-Witness Discharge
    (∀ (n : Nat) (φ ψ : ∀ A : Type, List A → List A),
      ListNatural φ → ListNatural ψ →
      φ (Fin n) (canonicalList n) = ψ (Fin n) (canonicalList n) →
      ∀ (A : Type) (xs : List A), xs.length = n → φ A xs = ψ A xs) ∧
    -- (6) Concrete 4-Lane & 2x2 Polymorphic Laws Discharged from One Witness
    ((∀ (A : Type) (x : FinSeq 4 A), rev4Term.eval A (rev4Term.eval A x) = x) ∧
     (∀ (A : Type) (x : FinSeq 4 A),
       rotL4Term.eval A (rotL4Term.eval A (rotL4Term.eval A (rotL4Term.eval A x))) = x) ∧
     (∀ (A : Type) (x : FinSeq 4 A),
       transpose2x2Term.eval A (transpose2x2Term.eval A x) = x) ∧
     (∀ (A : Type) (x : FinSeq 4 A),
       rev4Term.eval A (swapPairs4Term.eval A x) =
       swapPairs4Term.eval A (rev4Term.eval A x)) ∧
     (∀ (A : Type) (x : FinSeq 2 A) (y : FinSeq 2 A),
       (PolyTerm.comp (PolyTerm.vsplit (m := 2) (n := 2) (T := .tvar))
                      (PolyTerm.vconcat (m := 2) (n := 2) (T := .tvar))).eval A (x, y) = (x, y))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro T U t; exact polyTerm_fundamental_parametricity t
  · intro T U φ h; exact reynolds_parametricity_implies_naturality h
  · intro n U φ ψ hφ hψ hw; exact parametric_single_witness_discharge hφ hψ hw
  · intro m n U φ ψ hφ hψ hw; exact single_witness_discharge_prod_finSeq hφ hψ hw
  · intro n φ ψ hφ hψ hw; exact single_witness_discharge_list_fixed_len hφ hψ hw
  · exact ⟨rev4_involution_all_types,
           rotL4_period4_all_types,
           transpose2x2_involution_all_types,
           rev4_swapPairs4_commute_all_types,
           split2_2_concat2_2_roundtrip_all_types⟩

/-! ============================================================================
    SECTION 8: NEGATIVE-CONTROL COUNTEREXAMPLE / REFUTATION THEOREMS
    ============================================================================ -/

/-- Helper: 2-lane swap permutation `(0,1) ↦ (1,0)`. -/
def rev2Perm : Fin 2 → Fin 2
  | ⟨0, _⟩ => ⟨1, by omega⟩
  | ⟨1, _⟩ => ⟨0, by omega⟩

def rev2Term : PolyTerm (VecTy 2) (VecTy 2) := .vreindex rev2Perm

/-- Helper lemma: `Fin 2 ≠ Nat` because `Fin 2` has at most 2 distinct elements while
    `Nat` has at least 3 (`0`, `1`, `2`). -/
theorem fin2_ne_nat : Fin 2 ≠ Nat := by
  intro h
  have hcard : ∀ (a b c : Fin 2), a = b ∨ a = c ∨ b = c := by
    intro a b c
    match a, b, c with
    | ⟨0, _⟩, ⟨0, _⟩, _      => exact Or.inl rfl
    | ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩ => exact Or.inr (Or.inl rfl)
    | ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩ => exact Or.inr (Or.inr rfl)
    | ⟨1, _⟩, ⟨0, _⟩, ⟨0, _⟩ => exact Or.inr (Or.inr rfl)
    | ⟨1, _⟩, ⟨0, _⟩, ⟨1, _⟩ => exact Or.inr (Or.inl rfl)
    | ⟨1, _⟩, ⟨1, _⟩, _      => exact Or.inl rfl
  have hnat : ∀ (a b c : Nat), a = b ∨ a = c ∨ b = c := by
    rw [← h]
    exact hcard
  rcases hnat 0 1 2 with h01 | h02 | h12 <;> omega

/-- Non-parametric ad-hoc type-inspecting function: acts as identity on `Fin 2`,
    but reverses every other type `A ≠ Fin 2`. -/
noncomputable def adHocTypeInspectSwap (A : Type) (x : FinSeq 2 A) : FinSeq 2 A :=
  by
    classical
    exact if A = Fin 2 then x else rev2Term.eval A x

/-- **Negative Control 1 (Ad-Hoc Non-Parametric Function Breaks Single-Witness Discharge)**:
    `adHocTypeInspectSwap` agrees with `id` on the canonical `Fin 2` witness, yet
    disagrees with `id` on `Nat` (`fun i => i.val`), and is provably neither natural nor
    Reynolds-parametric. Proves parametricity/naturality is strictly necessary. -/
theorem neg_ctrl_1_adhoc_nonparametric_breaks_single_witness :
    adHocTypeInspectSwap (Fin 2) (canonicalFinSeq 2) = canonicalFinSeq 2 ∧
    (∃ x : FinSeq 2 Nat, adHocTypeInspectSwap Nat x ≠ x) ∧
    ¬ NaturalTrans (VecTy 2) (VecTy 2) adHocTypeInspectSwap ∧
    ¬ RelParametric (VecTy 2) (VecTy 2) adHocTypeInspectSwap := by
  have hfin2 : adHocTypeInspectSwap (Fin 2) (canonicalFinSeq 2) = canonicalFinSeq 2 := by
    unfold adHocTypeInspectSwap
    simp
  let sampleNat : FinSeq 2 Nat := fun i => i.val
  have hnat_ne : adHocTypeInspectSwap Nat sampleNat ≠ sampleNat := by
    have hne : Nat ≠ Fin 2 := fun h => fin2_ne_nat h.symm
    intro heq
    have hite : adHocTypeInspectSwap Nat sampleNat = rev2Term.eval Nat sampleNat := by
      unfold adHocTypeInspectSwap
      classical
      exact ite_eq_right_iff.mpr (fun h => False.elim (hne h))
    have hrev : rev2Term.eval Nat sampleNat = sampleNat := hite.symm.trans heq
    have h0 := congrFun hrev ⟨0, by omega⟩
    simp [rev2Term, PolyTerm.eval, rev2Perm, sampleNat] at h0
  have hnot_nat : ¬ NaturalTrans (VecTy 2) (VecTy 2) adHocTypeInspectSwap := by
    intro hnat
    have hdis := single_witness_discharge_finSeq hnat
      (reynolds_parametricity_implies_naturality (relParametric_id (VecTy 2)))
      hfin2
    exact hnat_ne (hdis Nat sampleNat)
  have hnot_param : ¬ RelParametric (VecTy 2) (VecTy 2) adHocTypeInspectSwap := by
    intro hparam
    exact hnot_nat (reynolds_parametricity_implies_naturality hparam)
  exact ⟨hfin2, ⟨sampleNat, hnat_ne⟩, hnot_nat, hnot_param⟩

/-- **Negative Control 2 (Non-Injective Duplicate Witness Is Insufficient)**:
    two genuinely parametric `PolyTerm` functions (`id` and `rev2Term`) agree on the
    non-canonical constant witness `fun _ => 0 : FinSeq 2 (Fin 2)`, yet disagree on
    `Nat` (`fun i => i.val`). Proves the single witness MUST be canonical (injective). -/
theorem neg_ctrl_2_noninjective_witness_insufficient :
    let dupWitness : FinSeq 2 (Fin 2) := fun _ => ⟨0, by omega⟩
    RelParametric (VecTy 2) (VecTy 2) (PolyTerm.id (T := VecTy 2)).eval ∧
    RelParametric (VecTy 2) (VecTy 2) rev2Term.eval ∧
    (PolyTerm.id (T := VecTy 2)).eval (Fin 2) dupWitness =
      rev2Term.eval (Fin 2) dupWitness ∧
    (∃ x : FinSeq 2 Nat,
      (PolyTerm.id (T := VecTy 2)).eval Nat x ≠ rev2Term.eval Nat x) := by
  refine ⟨polyTerm_fundamental_parametricity .id,
          polyTerm_fundamental_parametricity rev2Term,
          ?_, ?_⟩
  · funext i
    match i with
    | ⟨0, _⟩ | ⟨1, _⟩ => rfl
  · refine ⟨fun i => i.val, ?_⟩
    intro heq
    have h0 := congrFun heq ⟨0, by omega⟩
    simp [PolyTerm.eval, rev2Term, rev2Perm] at h0

/-- A genuinely natural polymorphic `List` transformation that behaves as identity on
    all lists except length-3 lists, which it reverses. -/
def revOnlyLen3 (A : Type) (xs : List A) : List A :=
  if xs.length = 3 then xs.reverse else xs

theorem revOnlyLen3_natural : ListNatural revOnlyLen3 := by
  intro A B f xs
  unfold revOnlyLen3
  simp only [List.length_map]
  split
  · exact List.map_reverse
  · rfl

/-- **Negative Control 3 (Variable-Length Lists Cannot Be Discharged from One Length)**:
    `id` and `revOnlyLen3` are BOTH natural polymorphic `List` transformations that
    agree on the length-2 canonical witness `List.finRange 2`, yet disagree on
    `List.finRange 3`. Proves fixed-shape indexing (`xs.length = n`) is strictly necessary. -/
theorem neg_ctrl_3_variable_length_not_discharged_by_single_length :
    ListNatural (fun _ xs => xs) ∧
    ListNatural revOnlyLen3 ∧
    canonicalList 2 = revOnlyLen3 (Fin 2) (canonicalList 2) ∧
    canonicalList 3 ≠ revOnlyLen3 (Fin 3) (canonicalList 3) := by
  refine ⟨?_, revOnlyLen3_natural, ?_, ?_⟩
  · intro _ _ _ _; rfl
  · decide
  · decide

/-- Concrete `Nat` 2-element comparator sort (depends on `≤`, not pure parametricity). -/
def sort2Nat (x : FinSeq 2 Nat) : FinSeq 2 Nat :=
  if x ⟨0, by omega⟩ ≤ x ⟨1, by omega⟩ then x else rev2Term.eval Nat x

/-- **Negative Control 4 (`Ord`-Dependent Sort Breaks Unrestricted Naturality)**:
    `sort2Nat` fails to commute with the order-reversing map `f(k) = 1 - k` on
    `fun i => i.val`, demonstrating that value-comparing passes are NOT unconstrained
    natural transformations (they require monotone-relation parametricity instead). -/
theorem neg_ctrl_4_ord_sort2_breaks_unrestricted_naturality :
    let x : FinSeq 2 Nat := fun i => i.val
    let f : Nat → Nat := fun k => 1 - k
    FinSeq.map f (sort2Nat x) ≠ sort2Nat (FinSeq.map f x) := by
  intro x f heq
  have h0 := congrFun heq ⟨0, by omega⟩
  simp [x, f, FinSeq.map, sort2Nat, rev2Term, PolyTerm.eval, rev2Perm] at h0

/-! ============================================================================
    SECTION 9: ZERO-TRUST KERNEL AXIOM AUDIT
    ============================================================================ -/

#print axioms ZedVerify.ParametricNaturalitySingleCaseSound.parametric_naturality_single_case_sound
#print axioms ZedVerify.ParametricNaturalitySingleCaseSound.neg_ctrl_1_adhoc_nonparametric_breaks_single_witness
#print axioms ZedVerify.ParametricNaturalitySingleCaseSound.neg_ctrl_2_noninjective_witness_insufficient
#print axioms ZedVerify.ParametricNaturalitySingleCaseSound.neg_ctrl_3_variable_length_not_discharged_by_single_length
#print axioms ZedVerify.ParametricNaturalitySingleCaseSound.neg_ctrl_4_ord_sort2_breaks_unrestricted_naturality

end ZedVerify.ParametricNaturalitySingleCaseSound
