/-
  Wave w86 — Zero-Trust Lean 4.36.0 Formal Soundness Proof (`w86_lean_12_third_homo_fold`)
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/ThirdHomomorphismParallelFoldSound.lean

  Third Homomorphism Theorem Parallel Tree-Fold Synthesis from Matching Associative
  Left/Right List Folds:
    1. Core Algebraic Definitions:
       - Leftwards (`IsLeftwards`), Rightwards (`IsRightwards`), List Homomorphism
         (`IsListHom`), Image Associativity & Identity (`ImageAssoc`, `ImageId`),
         and Weak Right-Inverse (`IsWeakInverse`).
       - Exact characterizations `isLeftwards_iff_foldl` and `isRightwards_iff_foldr`.
       - Congruence lemmas (`leftwards_append_congr`, `rightwards_append_congr`).
    2. Constructive Third Homomorphism Theorem (Morita et al. 2007 — ZERO `Classical.choice`):
       - Synthesized parallel join operators `synthJoinL` and `synthJoinR`.
       - Exact homomorphism proofs (`third_hom_constructive_L`, `third_hom_constructive_R`),
         mutual agreement on `Im(h)`, associativity on `Im(h)`, two-sided identity on `Im(h)`,
         and uniqueness on `Im(h)` (`listHom_unique_on_image`).
    3. Classical Gibbons Third Homomorphism Theorem (Gibbons 1996):
       - Existence and image-uniqueness of a parallel join operator for any function
         that is simultaneously leftwards and rightwards (`third_hom_classical`,
         `matching_folds_third_hom`).
    4. Direct Associative Matching-Fold Monoid Synthesis (Compiler IR Fast Path):
       - `MonoidFoldIR`, `ValidMonoidFold`, matching `foldl`/`foldr` theorem
         (`monoid_foldl_eq_foldr`), and direct homomorphism lifting.
    5. Parallel Reduction Tree IR (`ParTree`), Balanced Divide-and-Conquer Builder,
       Tree Rebalancing, and Arbitrary Chunk-Partition Work-Stealing Invariance:
       - `ParTree`, `flatten`, `leafCount`, `parFold`, `buildBalancedTree`, `rebalance`,
         `rotLeft`, `rotRight`.
       - Universal tree-fold soundness (`parFold_eq_hom`), arbitrary tree-shape invariance
         (`parFold_shape_invariant`), constructive Third-Homomorphism tree-fold synthesis
         (`parFold_synthJoinL_eq_folds`), balanced tree soundness
         (`parFold_buildBalancedTree_eq_folds`), rotation/rebalancing invariance, and
         arbitrary contiguous chunk-partition soundness (`chunked_parallel_fold_sound`).
    6. Concrete Compiler Synthesis Witnesses:
       - Witness 1: Maximum Segment Sum (Kadane / MSS) 4-tuple parallel tree-fold synthesis
         with `MssInv` invariant, image-restricted identity, full associativity, and concrete
         numerical check on `[-2, 1, -3, 4, -1, 2, 1, -5, 4]` yielding `mss = 6`.
       - Witness 2: Affine / Horner linear recurrence `(a, b)` monoid parallel synthesis.
       - Witness 3: Constructive weak-inverse `(sum, len)` synthesis via `synthJoinL`.
    7. Five Concrete Negative-Control Counterexample / Refutation Theorems:
       - `neg_ctrl_1_leftwards_only_not_homomorphism` (base-2 Horner `foldl`)
       - `neg_ctrl_2_rightwards_only_not_homomorphism` (little-endian base-2 `foldr`)
       - `neg_ctrl_3_non_associative_join_breaks_tree_invariance` (subtraction tree shape)
       - `neg_ctrl_4_bad_weak_inverse_breaks_synthJoinL` (invalid weak inverse)
       - `neg_ctrl_5_mismatched_left_right_folds_break_parallel_synthesis` (`foldl (-)` vs `foldr (-)`)
    8. Master Soundness Theorem & Kernel `#print axioms` Verification.

  Zero external dependencies (pure Lean 4 `Init` only).
  Zero trust assumptions: zero `sorry`, `admit`, `axiom`, `unsafe`,
  `implemented_by`, `extern`, `partial`, `native_decide`.
  Verified under `lean --trust=0 -DwarningAsError=true`.
-/

namespace ZedVerify.ThirdHomomorphismParallelFoldSound

universe u v

/-! ============================================================================
    SECTION 1: CORE ALGEBRAIC DEFINITIONS & FOLD CHARACTERIZATIONS
    ============================================================================ -/

/-- Membership in the image of a list function `h : List α → β`. -/
def InImage {α : Type u} {β : Type v} (h : List α → β) (y : β) : Prop :=
  ∃ xs : List α, h xs = y

/-- A list function `h` is **leftwards** (`IsLeftwards h g e`) if it starts at `e`
    on the empty list and consumes each appended element on the right via `g`. -/
def IsLeftwards {α : Type u} {β : Type v}
    (h : List α → β) (g : β → α → β) (e : β) : Prop :=
  h [] = e ∧ ∀ (xs : List α) (a : α), h (xs ++ [a]) = g (h xs) a

/-- A list function `h` is **rightwards** (`IsRightwards h f e`) if it starts at `e`
    on the empty list and consumes each prepended element on the left via `f`. -/
def IsRightwards {α : Type u} {β : Type v}
    (h : List α → β) (f : α → β → β) (e : β) : Prop :=
  h [] = e ∧ ∀ (a : α) (xs : List α), h (a :: xs) = f a (h xs)

/-- A list function `h` is a **list homomorphism** with respect to `join : β → β → β`
    if it distributes over list concatenation `++`. -/
def IsListHom {α : Type u} {β : Type v}
    (h : List α → β) (join : β → β → β) : Prop :=
  ∀ xs ys : List α, h (xs ++ ys) = join (h xs) (h ys)

/-- Associativity of `join` restricted to the image of `h`. -/
def ImageAssoc {α : Type u} {β : Type v}
    (h : List α → β) (join : β → β → β) : Prop :=
  ∀ x y z : β, InImage h x → InImage h y → InImage h z →
    join (join x y) z = join x (join y z)

/-- Two-sided identity `e` of `join` restricted to the image of `h`. -/
def ImageId {α : Type u} {β : Type v}
    (h : List α → β) (join : β → β → β) (e : β) : Prop :=
  ∀ x : β, InImage h x → join e x = x ∧ join x e = x

/-- A function `inv : β → List α` is a **weak right inverse** of `h` on `Im(h)`
    if `h (inv (h xs)) = h xs` for every input list `xs`. -/
def IsWeakInverse {α : Type u} {β : Type v}
    (h : List α → β) (inv : β → List α) : Prop :=
  ∀ xs : List α, h (inv (h xs)) = h xs

/-- `List.foldl` splits cleanly over list concatenation. -/
theorem foldl_append_eq {α : Type u} {β : Type v}
    (g : β → α → β) (e : β) (xs ys : List α) :
    List.foldl g e (xs ++ ys) = List.foldl g (List.foldl g e xs) ys := by
  induction xs generalizing e with
  | nil => rfl
  | cons a xs' ih =>
    simp only [List.cons_append, List.foldl_cons]
    exact ih (g e a)

/-- `List.foldr` splits cleanly over list concatenation. -/
theorem foldr_append_eq {α : Type u} {β : Type v}
    (f : α → β → β) (e : β) (xs ys : List α) :
    List.foldr f e (xs ++ ys) = List.foldr f (List.foldr f e ys) xs := by
  induction xs with
  | nil => rfl
  | cons a xs' ih =>
    simp only [List.cons_append, List.foldr_cons, ih]

/-- Reverse-list (snoc) induction principle, proved purely from `Init`. -/
private theorem list_snoc_ind {α : Type u} {P : List α → Prop}
    (hNil : P [])
    (hSnoc : ∀ (xs : List α) (a : α), P xs → P (xs ++ [a]))
    (xs : List α) : P xs := by
  have hRev : ∀ ys : List α, P ys.reverse := by
    intro ys
    induction ys with
    | nil => exact hNil
    | cons a ys' ih =>
      rw [List.reverse_cons]
      exact hSnoc ys'.reverse a ih
  have h := hRev xs.reverse
  rwa [List.reverse_reverse] at h

/-- Leftwards characterization: `IsLeftwards h g e` iff `h = List.foldl g e`. -/
theorem isLeftwards_iff_foldl {α : Type u} {β : Type v}
    (h : List α → β) (g : β → α → β) (e : β) :
    IsLeftwards h g e ↔ ∀ xs : List α, h xs = List.foldl g e xs := by
  constructor
  · rintro ⟨h0, hstep⟩ xs
    refine list_snoc_ind (P := fun l => h l = List.foldl g e l) h0 ?_ xs
    intro xs' a ih
    rw [hstep xs' a, ih, foldl_append_eq]
    rfl
  · intro heq
    refine ⟨heq [], ?_⟩
    intro xs a
    rw [heq (xs ++ [a]), heq xs, foldl_append_eq]
    rfl

/-- Rightwards characterization: `IsRightwards h f e` iff `h = List.foldr f e`. -/
theorem isRightwards_iff_foldr {α : Type u} {β : Type v}
    (h : List α → β) (f : α → β → β) (e : β) :
    IsRightwards h f e ↔ ∀ xs : List α, h xs = List.foldr f e xs := by
  constructor
  · rintro ⟨h0, hstep⟩ xs
    induction xs with
    | nil => exact h0
    | cons a xs' ih =>
      rw [hstep a xs', ih]
      rfl
  · intro heq
    refine ⟨heq [], ?_⟩
    intro a xs
    rw [heq (a :: xs), heq xs]
    rfl

/-- Any rightwards function respects right-congruence under `++`:
    if `h ys = h zs`, then `h (xs ++ ys) = h (xs ++ zs)`. -/
theorem rightwards_append_congr {α : Type u} {β : Type v}
    {h : List α → β} {f : α → β → β} {e : β}
    (hR : IsRightwards h f e) (xs ys zs : List α) (heq : h ys = h zs) :
    h (xs ++ ys) = h (xs ++ zs) := by
  induction xs with
  | nil => exact heq
  | cons a xs' ih =>
    simp only [List.cons_append]
    rw [hR.2 a (xs' ++ ys), hR.2 a (xs' ++ zs), ih]

/-- Any leftwards function respects left-congruence under `++`:
    if `h xs = h ws`, then `h (xs ++ ys) = h (ws ++ ys)`. -/
theorem leftwards_append_congr {α : Type u} {β : Type v}
    {h : List α → β} {g : β → α → β} {e : β}
    (hL : IsLeftwards h g e) (xs ws ys : List α) (heq : h xs = h ws) :
    h (xs ++ ys) = h (ws ++ ys) := by
  have hfold : ∀ l, h l = List.foldl g e l := (isLeftwards_iff_foldl h g e).mp hL
  rw [hfold (xs ++ ys), hfold (ws ++ ys), foldl_append_eq, foldl_append_eq,
      ← hfold xs, ← hfold ws, heq]

/-- Any list homomorphism automatically induces associativity on `Im(h)`. -/
theorem listHom_imageAssoc {α : Type u} {β : Type v}
    {h : List α → β} {join : β → β → β}
    (hHom : IsListHom h join) :
    ImageAssoc h join := by
  intro x y z ⟨xs, hx⟩ ⟨ys, hy⟩ ⟨zs, hz⟩
  subst hx; subst hy; subst hz
  rw [← hHom xs ys, ← hHom (xs ++ ys) zs, List.append_assoc, hHom xs (ys ++ zs), hHom ys zs]

/-- Any list homomorphism automatically has `h []` as a two-sided identity on `Im(h)`. -/
theorem listHom_imageId {α : Type u} {β : Type v}
    {h : List α → β} {join : β → β → β}
    (hHom : IsListHom h join) :
    ImageId h join (h []) := by
  intro x ⟨xs, hx⟩
  subst hx
  constructor
  · rw [← hHom [] xs, List.nil_append]
  · rw [← hHom xs [], List.append_nil]

/-- Uniqueness of the homomorphism join operator on `Im(h) × Im(h)`. -/
theorem listHom_unique_on_image {α : Type u} {β : Type v}
    {h : List α → β} {join1 join2 : β → β → β}
    (h1 : IsListHom h join1) (h2 : IsListHom h join2) :
    ∀ x y : β, InImage h x → InImage h y → join1 x y = join2 x y := by
  intro x y ⟨xs, hx⟩ ⟨ys, hy⟩
  subst hx; subst hy
  rw [← h1 xs ys, h2 xs ys]

/-! ============================================================================
    SECTION 2: CONSTRUCTIVE THIRD HOMOMORPHISM THEOREM (ZERO Classical.choice)
    ============================================================================ -/

/-- Left-synthesized parallel join operator from leftwards step `g` and weak inverse `inv`. -/
def synthJoinL {α : Type u} {β : Type v}
    (g : β → α → β) (inv : β → List α) (u v : β) : β :=
  List.foldl g u (inv v)

/-- Right-synthesized parallel join operator from rightwards step `f` and weak inverse `inv`. -/
def synthJoinR {α : Type u} {β : Type v}
    (f : α → β → β) (inv : β → List α) (u v : β) : β :=
  List.foldr f v (inv u)

/-- **Constructive Third Homomorphism Theorem (Left-Synthesized Join)**:
    If `h` is both leftwards (`g, e`) and rightwards (`f, e`), and `inv` is a weak
    right inverse of `h`, then `synthJoinL g inv` makes `h` an exact list homomorphism. -/
theorem third_hom_constructive_L {α : Type u} {β : Type v}
    {h : List α → β} {g : β → α → β} {f : α → β → β} {e : β} {inv : β → List α}
    (hL : IsLeftwards h g e) (hR : IsRightwards h f e) (hInv : IsWeakInverse h inv) :
    IsListHom h (synthJoinL g inv) := by
  intro xs ys
  have hfold : ∀ l, h l = List.foldl g e l := (isLeftwards_iff_foldl h g e).mp hL
  have hcongr : h (xs ++ ys) = h (xs ++ inv (h ys)) :=
    rightwards_append_congr hR xs ys (inv (h ys)) (hInv ys).symm
  rw [hcongr, hfold (xs ++ inv (h ys)), foldl_append_eq, ← hfold xs]
  rfl

/-- **Constructive Third Homomorphism Theorem (Right-Synthesized Join)**:
    Dually, `synthJoinR f inv` makes `h` an exact list homomorphism. -/
theorem third_hom_constructive_R {α : Type u} {β : Type v}
    {h : List α → β} {g : β → α → β} {f : α → β → β} {e : β} {inv : β → List α}
    (hL : IsLeftwards h g e) (hR : IsRightwards h f e) (hInv : IsWeakInverse h inv) :
    IsListHom h (synthJoinR f inv) := by
  intro xs ys
  have hfold : ∀ l, h l = List.foldr f e l := (isRightwards_iff_foldr h f e).mp hR
  have hcongr : h (xs ++ ys) = h (inv (h xs) ++ ys) :=
    leftwards_append_congr hL xs (inv (h xs)) ys (hInv xs).symm
  rw [hcongr, hfold (inv (h xs) ++ ys), foldr_append_eq, ← hfold ys]
  rfl

/-- Both constructive synthesized joins agree everywhere on `Im(h) × Im(h)`,
    are associative on `Im(h)`, and have `e = h []` as two-sided identity on `Im(h)`. -/
theorem constructive_third_homomorphism_sound {α : Type u} {β : Type v}
    {h : List α → β} {g : β → α → β} {f : α → β → β} {e : β} {inv : β → List α}
    (hL : IsLeftwards h g e) (hR : IsRightwards h f e) (hInv : IsWeakInverse h inv) :
    IsListHom h (synthJoinL g inv) ∧
    IsListHom h (synthJoinR f inv) ∧
    ImageAssoc h (synthJoinL g inv) ∧
    ImageId h (synthJoinL g inv) e ∧
    (∀ x y : β, InImage h x → InImage h y →
      synthJoinL g inv x y = synthJoinR f inv x y) := by
  have hHomL := third_hom_constructive_L hL hR hInv
  have hHomR := third_hom_constructive_R hL hR hInv
  have hId : ImageId h (synthJoinL g inv) e := by
    rw [← hL.1]
    exact listHom_imageId hHomL
  exact ⟨hHomL, hHomR, listHom_imageAssoc hHomL, hId, listHom_unique_on_image hHomL hHomR⟩

/-! ============================================================================
    SECTION 3: CLASSICAL GIBBONS THIRD HOMOMORPHISM THEOREM
    ============================================================================ -/

/-- Classical weak right inverse for any function `h : List α → β`, returning a
    preimage when `y ∈ Im(h)` and `[]` otherwise. -/
noncomputable def classicalWeakInv {α : Type u} {β : Type v}
    (h : List α → β) (y : β) : List α :=
  @dite (List α) (∃ xs : List α, h xs = y) (Classical.propDecidable _)
    (fun hEx => Classical.choose hEx)
    (fun _ => [])

theorem classicalWeakInv_isWeakInverse {α : Type u} {β : Type v} (h : List α → β) :
    IsWeakInverse h (classicalWeakInv h) := by
  intro xs
  unfold classicalWeakInv
  have hEx : ∃ zs : List α, h zs = h xs := ⟨xs, rfl⟩
  rw [dite_eq_left hEx]
  exact Classical.choose_spec hEx

/-- **Classical Gibbons Third Homomorphism Theorem (1996)**:
    Every function `h : List α → β` that is simultaneously leftwards (`IsLeftwards h g e`)
    and rightwards (`IsRightwards h f e`) is a list homomorphism for some binary operator
    `join`, which is associative on `Im(h)`, has two-sided identity `e` on `Im(h)`,
    and is unique on `Im(h) × Im(h)`. -/
theorem third_hom_classical {α : Type u} {β : Type v}
    {h : List α → β} {g : β → α → β} {f : α → β → β} {e : β}
    (hL : IsLeftwards h g e) (hR : IsRightwards h f e) :
    ∃ join : β → β → β,
      IsListHom h join ∧
      ImageAssoc h join ∧
      ImageId h join e ∧
      (∀ join' : β → β → β, IsListHom h join' →
        ∀ x y : β, InImage h x → InImage h y → join x y = join' x y) := by
  let inv := classicalWeakInv h
  have hInv := classicalWeakInv_isWeakInverse h
  have ⟨hHom, _, hAssoc, hId, _⟩ := constructive_third_homomorphism_sound hL hR hInv
  refine ⟨synthJoinL g inv, hHom, hAssoc, hId, ?_⟩
  intro join' hHom'
  exact listHom_unique_on_image hHom hHom'

/-- Matching-fold corollary: whenever `List.foldl g e = List.foldr f e` pointwise,
    there exists a unique-on-image associative parallel join operator `join` making
    both folds a list homomorphism. -/
theorem matching_folds_third_hom {α : Type u} {β : Type v}
    (g : β → α → β) (f : α → β → β) (e : β)
    (hMatch : ∀ xs : List α, List.foldl g e xs = List.foldr f e xs) :
    ∃ join : β → β → β,
      IsListHom (List.foldl g e) join ∧
      ImageAssoc (List.foldl g e) join ∧
      ImageId (List.foldl g e) join e := by
  have hL : IsLeftwards (List.foldl g e) g e :=
    (isLeftwards_iff_foldl (List.foldl g e) g e).mpr (fun _ => rfl)
  have hR : IsRightwards (List.foldl g e) f e :=
    (isRightwards_iff_foldr (List.foldl g e) f e).mpr hMatch
  obtain ⟨join, hHom, hAssoc, hId, _⟩ := third_hom_classical hL hR
  exact ⟨join, hHom, hAssoc, hId⟩

/-! ============================================================================
    SECTION 4: COMPILER IR — MONOID FOLD SPECIFICATION & MATCHING-FOLD LIFTING
    ============================================================================ -/

/-- Compiler IR node representing a parallelizable monoid fold specification:
    single-element lift `single : α → β`, binary combiner `join : β → β → β`,
    and identity element `emptyVal : β`. -/
structure MonoidFoldIR (α : Type u) (β : Type v) where
  emptyVal : β
  single   : α → β
  join     : β → β → β

/-- Algebraic monoid laws checked by the compiler parallelization gate. -/
structure ValidMonoidFold {α : Type u} {β : Type v} (ir : MonoidFoldIR α β) : Prop where
  assoc    : ∀ x y z : β, ir.join (ir.join x y) z = ir.join x (ir.join y z)
  idLeft   : ∀ x : β, ir.join ir.emptyVal x = x
  idRight  : ∀ x : β, ir.join x ir.emptyVal = x

/-- Induced left-fold step `g(acc, a) = acc ⊙ single(a)`. -/
def MonoidFoldIR.stepL {α : Type u} {β : Type v} (ir : MonoidFoldIR α β) (acc : β) (a : α) : β :=
  ir.join acc (ir.single a)

/-- Induced right-fold step `f(a, acc) = single(a) ⊙ acc`. -/
def MonoidFoldIR.stepR {α : Type u} {β : Type v} (ir : MonoidFoldIR α β) (a : α) (acc : β) : β :=
  ir.join (ir.single a) acc

/-- Shifting an arbitrary initial accumulator out of `List.foldl ir.stepL`. -/
theorem monoid_foldl_shift {α : Type u} {β : Type v}
    (ir : MonoidFoldIR α β) (hM : ValidMonoidFold ir) (init : β) (xs : List α) :
    List.foldl ir.stepL init xs = ir.join init (List.foldl ir.stepL ir.emptyVal xs) := by
  induction xs generalizing init with
  | nil =>
    simp only [List.foldl_nil]
    exact (hM.idRight init).symm
  | cons a xs' ih =>
    simp only [List.foldl_cons, MonoidFoldIR.stepL]
    rw [ih (ir.join init (ir.single a)), ih (ir.join ir.emptyVal (ir.single a)),
        hM.idLeft (ir.single a), hM.assoc]

/-- Any valid `MonoidFoldIR` induces matching left and right list folds. -/
theorem monoid_foldl_eq_foldr {α : Type u} {β : Type v}
    (ir : MonoidFoldIR α β) (hM : ValidMonoidFold ir) (xs : List α) :
    List.foldl ir.stepL ir.emptyVal xs = List.foldr ir.stepR ir.emptyVal xs := by
  induction xs with
  | nil => rfl
  | cons a xs' ih =>
    simp only [List.foldl_cons, List.foldr_cons, MonoidFoldIR.stepL, MonoidFoldIR.stepR]
    rw [hM.idLeft (ir.single a), monoid_foldl_shift ir hM (ir.single a) xs', ih]

/-- Any valid `MonoidFoldIR` makes `List.foldl ir.stepL ir.emptyVal` an exact list homomorphism
    with respect to `ir.join`. -/
theorem monoid_foldl_isListHom {α : Type u} {β : Type v}
    (ir : MonoidFoldIR α β) (hM : ValidMonoidFold ir) :
    IsListHom (List.foldl ir.stepL ir.emptyVal) ir.join := by
  intro xs ys
  rw [foldl_append_eq, monoid_foldl_shift ir hM]

/-- Singleton evaluation of a valid `MonoidFoldIR`. -/
theorem monoid_foldl_singleton {α : Type u} {β : Type v}
    (ir : MonoidFoldIR α β) (hM : ValidMonoidFold ir) (a : α) :
    List.foldl ir.stepL ir.emptyVal [a] = ir.single a := by
  simp only [List.foldl_cons, List.foldl_nil, MonoidFoldIR.stepL]
  exact hM.idLeft (ir.single a)

/-! ============================================================================
    SECTION 5: PARALLEL REDUCTION TREE IR, BALANCED BUILDER & CHUNK INVARIANCE
    ============================================================================ -/

/-- Explicit parallel reduction tree IR representing arbitrary divide-and-conquer
    or work-stealing evaluation schedules over a sequence of elements of type `α`. -/
inductive ParTree (α : Type u) where
  | empty : ParTree α
  | leaf  : α → ParTree α
  | node  : ParTree α → ParTree α → ParTree α
  deriving Repr, DecidableEq

/-- Canonical in-order sequence flattened from a parallel reduction tree. -/
def ParTree.flatten {α : Type u} : ParTree α → List α
  | .empty    => []
  | .leaf a   => [a]
  | .node l r => l.flatten ++ r.flatten

/-- Number of leaves in a parallel reduction tree. -/
def ParTree.leafCount {α : Type u} : ParTree α → Nat
  | .empty    => 0
  | .leaf _   => 1
  | .node l r => l.leafCount + r.leafCount

/-- Parallel tree-fold evaluation: each `node` evaluates its left and right subtrees
    independently and combines them via `join`. -/
def parFold {α : Type u} {β : Type v}
    (e : β) (single : α → β) (join : β → β → β) : ParTree α → β
  | .empty    => e
  | .leaf a   => single a
  | .node l r => join (parFold e single join l) (parFold e single join r)

theorem ParTree.leafCount_eq_flatten_length {α : Type u} (t : ParTree α) :
    t.leafCount = t.flatten.length := by
  induction t with
  | empty => rfl
  | leaf _ => rfl
  | node l r ihl ihr =>
    simp only [ParTree.leafCount, ParTree.flatten, List.length_append, ihl, ihr]

/-- **Universal Parallel Tree-Fold Soundness**:
    Whenever `h` is a list homomorphism with respect to `join`, with `h [] = e`
    and `h [a] = single a`, evaluating `parFold e single join` on ANY tree `t`
    equals `h (t.flatten)`. -/
theorem parFold_eq_hom {α : Type u} {β : Type v}
    {h : List α → β} {e : β} {single : α → β} {join : β → β → β}
    (hEmpty : h [] = e)
    (hSingle : ∀ a : α, h [a] = single a)
    (hHom : IsListHom h join)
    (t : ParTree α) :
    parFold e single join t = h t.flatten := by
  induction t with
  | empty => exact hEmpty.symm
  | leaf a => exact (hSingle a).symm
  | node l r ihl ihr =>
    simp only [parFold, ParTree.flatten]
    rw [ihl, ihr, ← hHom l.flatten r.flatten]

/-- **Arbitrary Tree-Shape Invariance**:
    Any two parallel reduction trees with the same flattened sequence produce
    the exact same result under `parFold`. -/
theorem parFold_shape_invariant {α : Type u} {β : Type v}
    {h : List α → β} {e : β} {single : α → β} {join : β → β → β}
    (hEmpty : h [] = e)
    (hSingle : ∀ a : α, h [a] = single a)
    (hHom : IsListHom h join)
    (t1 t2 : ParTree α) (hFlat : t1.flatten = t2.flatten) :
    parFold e single join t1 = parFold e single join t2 := by
  rw [parFold_eq_hom hEmpty hSingle hHom t1, parFold_eq_hom hEmpty hSingle hHom t2, hFlat]

/-- **Third Homomorphism Parallel Tree-Fold Synthesis (Constructive)**:
    Given matching leftwards (`g, e`) and rightwards (`f, e`) implementations of `h`
    and a weak inverse `inv`, the synthesized parallel tree-fold matches BOTH
    `List.foldl g e` and `List.foldr f e` on every parallel tree `t`. -/
theorem parFold_synthJoinL_eq_folds {α : Type u} {β : Type v}
    {h : List α → β} {g : β → α → β} {f : α → β → β} {e : β} {inv : β → List α}
    (hL : IsLeftwards h g e) (hR : IsRightwards h f e) (hInv : IsWeakInverse h inv)
    (t : ParTree α) :
    parFold e (fun a => g e a) (synthJoinL g inv) t = List.foldl g e t.flatten ∧
    parFold e (fun a => g e a) (synthJoinL g inv) t = List.foldr f e t.flatten := by
  have hHom := third_hom_constructive_L hL hR hInv
  have hSingle : ∀ a : α, h [a] = g e a := by
    intro a
    have := hL.2 [] a
    simpa [hL.1] using this
  have hPar : parFold e (fun a => g e a) (synthJoinL g inv) t = h t.flatten :=
    parFold_eq_hom hL.1 hSingle hHom t
  have hFoldL : h t.flatten = List.foldl g e t.flatten :=
    (isLeftwards_iff_foldl h g e).mp hL t.flatten
  have hFoldR : h t.flatten = List.foldr f e t.flatten :=
    (isRightwards_iff_foldr h f e).mp hR t.flatten
  exact ⟨hPar.trans hFoldL, hPar.trans hFoldR⟩

/-- Total balanced divide-and-conquer tree builder splitting lists at midpoint `len / 2`. -/
def buildBalancedTree {α : Type u} (xs : List α) : ParTree α :=
  match xs with
  | []  => .empty
  | [a] => .leaf a
  | a :: b :: rest =>
    let full := a :: b :: rest
    let mid := full.length / 2
    .node (buildBalancedTree (full.take mid)) (buildBalancedTree (full.drop mid))
termination_by xs.length
decreasing_by
  all_goals
    simp only [List.length_take, List.length_drop, List.length_cons]
    omega

/-- `buildBalancedTree` is an exact right-inverse of `ParTree.flatten`. -/
theorem flatten_buildBalancedTree {α : Type u} (xs : List α) :
    (buildBalancedTree xs).flatten = xs := by
  match xs with
  | []  => unfold buildBalancedTree; rfl
  | [a] => unfold buildBalancedTree; rfl
  | a :: b :: rest =>
    unfold buildBalancedTree
    simp only [ParTree.flatten]
    have hTake : ((a :: b :: rest).take ((a :: b :: rest).length / 2)).length <
                 (a :: b :: rest).length := by
      simp only [List.length_take, List.length_cons]; omega
    have hDrop : ((a :: b :: rest).drop ((a :: b :: rest).length / 2)).length <
                 (a :: b :: rest).length := by
      simp only [List.length_drop, List.length_cons]; omega
    rw [flatten_buildBalancedTree ((a :: b :: rest).take ((a :: b :: rest).length / 2)),
        flatten_buildBalancedTree ((a :: b :: rest).drop ((a :: b :: rest).length / 2)),
        List.take_append_drop]
termination_by xs.length

/-- Balanced divide-and-conquer parallel evaluation matches both `foldl` and `foldr`. -/
theorem parFold_buildBalancedTree_eq_folds {α : Type u} {β : Type v}
    (ir : MonoidFoldIR α β) (hM : ValidMonoidFold ir) (xs : List α) :
    parFold ir.emptyVal ir.single ir.join (buildBalancedTree xs) =
      List.foldl ir.stepL ir.emptyVal xs ∧
    parFold ir.emptyVal ir.single ir.join (buildBalancedTree xs) =
      List.foldr ir.stepR ir.emptyVal xs := by
  have hPar : parFold ir.emptyVal ir.single ir.join (buildBalancedTree xs) =
      List.foldl ir.stepL ir.emptyVal (buildBalancedTree xs).flatten :=
    parFold_eq_hom rfl (monoid_foldl_singleton ir hM) (monoid_foldl_isListHom ir hM)
      (buildBalancedTree xs)
  rw [flatten_buildBalancedTree] at hPar
  exact ⟨hPar, hPar.trans (monoid_foldl_eq_foldr ir hM xs)⟩

/-- Tree rebalancing transform: flattens and rebuilds a balanced divide-and-conquer tree. -/
def ParTree.rebalance {α : Type u} (t : ParTree α) : ParTree α :=
  buildBalancedTree t.flatten

/-- Left tree rotation (when right child is a `node`). -/
def ParTree.rotLeft {α : Type u} : ParTree α → ParTree α
  | .node a (.node b c) => .node (.node a b) c
  | t                   => t

/-- Right tree rotation (when left child is a `node`). -/
def ParTree.rotRight {α : Type u} : ParTree α → ParTree α
  | .node (.node a b) c => .node a (.node b c)
  | t                   => t

theorem ParTree.flatten_rebalance {α : Type u} (t : ParTree α) :
    t.rebalance.flatten = t.flatten :=
  flatten_buildBalancedTree t.flatten

theorem ParTree.flatten_rotLeft {α : Type u} (t : ParTree α) :
    t.rotLeft.flatten = t.flatten := by
  cases t with
  | empty => rfl
  | leaf _ => rfl
  | node a r =>
    cases r with
    | empty => rfl
    | leaf _ => rfl
    | node b c =>
      simp only [ParTree.rotLeft, ParTree.flatten, List.append_assoc]

theorem ParTree.flatten_rotRight {α : Type u} (t : ParTree α) :
    t.rotRight.flatten = t.flatten := by
  cases t with
  | empty => rfl
  | leaf _ => rfl
  | node l c =>
    cases l with
    | empty => rfl
    | leaf _ => rfl
    | node a b =>
      simp only [ParTree.rotRight, ParTree.flatten, List.append_assoc]

/-- Rebalancing and rotations preserve `parFold` for every list homomorphism. -/
theorem parFold_rebalance_and_rotations_invariant {α : Type u} {β : Type v}
    {h : List α → β} {e : β} {single : α → β} {join : β → β → β}
    (hEmpty : h [] = e) (hSingle : ∀ a : α, h [a] = single a) (hHom : IsListHom h join)
    (t : ParTree α) :
    parFold e single join t.rebalance = parFold e single join t ∧
    parFold e single join t.rotLeft = parFold e single join t ∧
    parFold e single join t.rotRight = parFold e single join t := by
  refine ⟨?_, ?_, ?_⟩
  · exact parFold_shape_invariant hEmpty hSingle hHom t.rebalance t (ParTree.flatten_rebalance t)
  · exact parFold_shape_invariant hEmpty hSingle hHom t.rotLeft t (ParTree.flatten_rotLeft t)
  · exact parFold_shape_invariant hEmpty hSingle hHom t.rotRight t (ParTree.flatten_rotRight t)

/-- **Chunk-Boundary & Work-Stealing Schedule Invariance**:
    Partition `xs` arbitrarily into contiguous chunks `chunks : List (List α)` with
    `chunks.flatten = xs`. Each worker folds its own chunk sequentially via `h`,
    and the chunk summaries are reduced in parallel over ANY tree `t : ParTree (List α)`
    with `t.flatten = chunks`. The result is bit-identical to `h xs`. -/
theorem chunked_parallel_fold_sound {α : Type u} {β : Type v}
    {h : List α → β} {e : β} {join : β → β → β}
    (hEmpty : h [] = e) (hHom : IsListHom h join)
    (t : ParTree (List α)) :
    parFold e h join t = h t.flatten.flatten := by
  induction t with
  | empty =>
    simp only [parFold, ParTree.flatten, List.flatten_nil]
    exact hEmpty.symm
  | leaf chunk =>
    simp only [parFold, ParTree.flatten, List.flatten_cons, List.flatten_nil, List.append_nil]
  | node l r ihl ihr =>
    simp only [parFold, ParTree.flatten, List.flatten_append]
    rw [ihl, ihr, ← hHom l.flatten.flatten r.flatten.flatten]

/-! ============================================================================
    SECTION 6: CONCRETE COMPILER SYNTHESIS WITNESSES
    ============================================================================ -/

/-! ### Witness 1: Maximum Segment Sum (MSS / Kadane's Algorithm) -/

/-- 4-tuple summary state for Maximum Segment Sum (Gibbons 1996 / Morita et al. 2007):
    - `mss`: maximum contiguous segment sum (≥ 0, allowing empty segment)
    - `mps`: maximum prefix sum (≥ 0)
    - `mts`: maximum suffix/tail sum (≥ 0)
    - `tot`: total sum of the segment -/
structure MssState where
  mss : Int
  mps : Int
  mts : Int
  tot : Int
  deriving Repr, DecidableEq

/-- Structural invariant characterizing reachable `MssState` values. -/
def MssInv (s : MssState) : Prop :=
  0 ≤ s.mss ∧ 0 ≤ s.mps ∧ 0 ≤ s.mts ∧
  s.mps ≤ s.mss ∧ s.mts ≤ s.mss ∧
  s.tot ≤ s.mps ∧ s.tot ≤ s.mts

def mssEmpty : MssState := ⟨0, 0, 0, 0⟩

def mssSingle (a : Int) : MssState :=
  let p := max 0 a
  ⟨p, p, p, a⟩

def mssJoin (u v : MssState) : MssState :=
  { mss := max (max u.mss v.mss) (u.mts + v.mps)
  , mps := max u.mps (u.tot + v.mps)
  , mts := max v.mts (u.mts + v.tot)
  , tot := u.tot + v.tot }

def mssStepL (acc : MssState) (a : Int) : MssState := mssJoin acc (mssSingle a)
def mssStepR (a : Int) (acc : MssState) : MssState := mssJoin (mssSingle a) acc

theorem mssEmpty_inv : MssInv mssEmpty := by
  simp only [MssInv, mssEmpty]
  omega

theorem mssSingle_inv (a : Int) : MssInv (mssSingle a) := by
  simp only [MssInv, mssSingle]
  omega

theorem mssJoin_inv {u v : MssState} (hu : MssInv u) (hv : MssInv v) :
    MssInv (mssJoin u v) := by
  rcases hu with ⟨hu1, hu2, hu3, hu4, hu5, hu6, hu7⟩
  rcases hv with ⟨hv1, hv2, hv3, hv4, hv5, hv6, hv7⟩
  simp only [MssInv, mssJoin]
  omega

/-- `mssJoin` is globally associative on all `MssState` values. -/
theorem mssJoin_assoc (u v w : MssState) :
    mssJoin (mssJoin u v) w = mssJoin u (mssJoin v w) := by
  cases u with | mk um up ut us =>
  cases v with | mk vm vp vt vs =>
  cases w with | mk wm wp wt ws =>
  simp only [mssJoin, MssState.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-- `mssEmpty` is a left identity on every reachable (`MssInv`) state. -/
theorem mssJoin_idLeft {s : MssState} (hs : MssInv s) :
    mssJoin mssEmpty s = s := by
  cases s with | mk sm sp st ss =>
  rcases hs with ⟨h1, h2, h3, h4, h5, h6, h7⟩
  simp only [mssJoin, mssEmpty, MssState.mk.injEq] at h1 h2 h3 h4 h5 h6 h7 ⊢
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-- `mssEmpty` is a right identity on every reachable (`MssInv`) state. -/
theorem mssJoin_idRight {s : MssState} (hs : MssInv s) :
    mssJoin s mssEmpty = s := by
  cases s with | mk sm sp st ss =>
  rcases hs with ⟨h1, h2, h3, h4, h5, h6, h7⟩
  simp only [mssJoin, mssEmpty, MssState.mk.injEq] at h1 h2 h3 h4 h5 h6 h7 ⊢
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem mssFoldL_inv (init : MssState) (hinit : MssInv init) (xs : List Int) :
    MssInv (List.foldl mssStepL init xs) := by
  induction xs generalizing init with
  | nil => exact hinit
  | cons a xs' ih =>
    simp only [List.foldl_cons, mssStepL]
    exact ih (mssJoin init (mssSingle a)) (mssJoin_inv hinit (mssSingle_inv a))

theorem mssFoldL_shift (init : MssState) (hinit : MssInv init) (xs : List Int) :
    List.foldl mssStepL init xs = mssJoin init (List.foldl mssStepL mssEmpty xs) := by
  induction xs generalizing init with
  | nil =>
    simp only [List.foldl_nil]
    exact (mssJoin_idRight hinit).symm
  | cons a xs' ih =>
    simp only [List.foldl_cons, mssStepL]
    rw [ih (mssJoin init (mssSingle a)) (mssJoin_inv hinit (mssSingle_inv a)),
        ih (mssJoin mssEmpty (mssSingle a)) (mssJoin_inv mssEmpty_inv (mssSingle_inv a)),
        mssJoin_idLeft (mssSingle_inv a), mssJoin_assoc]

theorem mssFoldL_eq_foldr (xs : List Int) :
    List.foldl mssStepL mssEmpty xs = List.foldr mssStepR mssEmpty xs := by
  induction xs with
  | nil => rfl
  | cons a xs' ih =>
    simp only [List.foldl_cons, List.foldr_cons, mssStepL, mssStepR]
    rw [mssJoin_idLeft (mssSingle_inv a), mssFoldL_shift (mssSingle a) (mssSingle_inv a) xs', ih]

theorem mssFoldL_isListHom : IsListHom (List.foldl mssStepL mssEmpty) mssJoin := by
  intro xs ys
  rw [foldl_append_eq, mssFoldL_shift _ (mssFoldL_inv mssEmpty mssEmpty_inv xs)]

theorem mssFoldL_singleton (a : Int) :
    List.foldl mssStepL mssEmpty [a] = mssSingle a := by
  simp only [List.foldl_cons, List.foldl_nil, mssStepL]
  exact mssJoin_idLeft (mssSingle_inv a)

/-- Witness 1 (Universal): Parallel tree-fold for Maximum Segment Sum equals both
    left and right Kadane folds for EVERY tree `t : ParTree Int`. -/
theorem witness_1_mss_parallel_tree_fold_sound (t : ParTree Int) :
    parFold mssEmpty mssSingle mssJoin t = List.foldl mssStepL mssEmpty t.flatten ∧
    parFold mssEmpty mssSingle mssJoin t = List.foldr mssStepR mssEmpty t.flatten := by
  have hPar : parFold mssEmpty mssSingle mssJoin t = List.foldl mssStepL mssEmpty t.flatten :=
    parFold_eq_hom rfl mssFoldL_singleton mssFoldL_isListHom t
  exact ⟨hPar, hPar.trans (mssFoldL_eq_foldr t.flatten)⟩

/-- Witness 1 (Concrete Numeric Evaluation): Kadane's classic array `[-2, 1, -3, 4, -1, 2, 1, -5, 4]`
    evaluates to `mss = 6` identically under `buildBalancedTree`, `foldl`, and `foldr`. -/
def kadaneSample : List Int := [-2, 1, -3, 4, -1, 2, 1, -5, 4]

theorem witness_1_kadane_concrete_eval :
    (parFold mssEmpty mssSingle mssJoin (buildBalancedTree kadaneSample)).mss = 6 ∧
    (List.foldl mssStepL mssEmpty kadaneSample).mss = 6 ∧
    (List.foldr mssStepR mssEmpty kadaneSample).mss = 6 := by
  have hTree : parFold mssEmpty mssSingle mssJoin (buildBalancedTree kadaneSample) =
      List.foldl mssStepL mssEmpty kadaneSample := by
    have h := (witness_1_mss_parallel_tree_fold_sound (buildBalancedTree kadaneSample)).1
    rwa [flatten_buildBalancedTree] at h
  rw [hTree]
  decide

/-! ### Witness 2: Affine / Linear Recurrence Composition Monoid -/

/-- Affine map `x ↦ a * x + b` represented as `(a, b) : Int × Int`. -/
def affineIR : MonoidFoldIR (Int × Int) (Int × Int) :=
  { emptyVal := (1, 0)
  , single   := id
  , join     := fun u v => (v.1 * u.1, v.1 * u.2 + v.2) }

theorem affineIR_valid : ValidMonoidFold affineIR where
  assoc := by
    intro ⟨a1, b1⟩ ⟨a2, b2⟩ ⟨a3, b3⟩
    simp only [affineIR, Prod.mk.injEq]
    constructor
    · rw [Int.mul_assoc]
    · rw [Int.mul_add, Int.mul_assoc, Int.add_assoc]
  idLeft := by
    intro ⟨a, b⟩
    simp only [affineIR, Int.mul_one, Int.mul_zero, Int.zero_add]
  idRight := by
    intro ⟨a, b⟩
    simp only [affineIR, Int.one_mul, Int.add_zero]

/-- Witness 2: Parallel balanced tree-fold for affine linear recurrences matches
    both `foldl` and `foldr` for every input sequence. -/
theorem witness_2_affine_recurrence_parallel_sound (xs : List (Int × Int)) :
    parFold affineIR.emptyVal affineIR.single affineIR.join (buildBalancedTree xs) =
      List.foldl affineIR.stepL affineIR.emptyVal xs ∧
    parFold affineIR.emptyVal affineIR.single affineIR.join (buildBalancedTree xs) =
      List.foldr affineIR.stepR affineIR.emptyVal xs :=
  parFold_buildBalancedTree_eq_folds affineIR affineIR_valid xs

/-! ### Witness 3: Constructive Weak-Inverse Synthesis (`synthJoinL`) on `(sum, len)` -/

/-- `(sum, len)` pre-aggregator state. -/
def sumLenStepL (acc : Int × Nat) (a : Int) : Int × Nat := (acc.1 + a, acc.2 + 1)
def sumLenStepR (a : Int) (acc : Int × Nat) : Int × Nat := (a + acc.1, acc.2 + 1)
def sumLenH (xs : List Int) : Int × Nat := List.foldl sumLenStepL (0, 0) xs

/-- Explicit constructive weak inverse for `sumLenH`: maps `(s, 0) ↦ []` and
    `(s, n + 1) ↦ s :: replicate n 0`. -/
def sumLenInv : Int × Nat → List Int
  | (_, 0)     => []
  | (s, n + 1) => s :: List.replicate n 0

private theorem sumLen_foldl_shift (s : Int) (n : Nat) (xs : List Int) :
    List.foldl sumLenStepL (s, n) xs =
      (s + (sumLenH xs).1, n + (sumLenH xs).2) := by
  induction xs generalizing s n with
  | nil =>
    simp only [List.foldl_nil, sumLenH, Int.add_zero, Nat.add_zero]
  | cons a xs' ih =>
    simp only [sumLenH, List.foldl_cons, sumLenStepL]
    rw [ih (s + a) (n + 1), ih (0 + a) (0 + 1)]
    simp only [Prod.mk.injEq]
    omega

private theorem sumLenH_replicate_zero (n : Nat) :
    sumLenH (List.replicate n 0) = (0, n) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, sumLenH, List.foldl_cons, sumLenStepL]
    rw [sumLen_foldl_shift, ih]
    simp only [Prod.mk.injEq]
    omega

theorem sumLenH_isLeftwards : IsLeftwards sumLenH sumLenStepL (0, 0) :=
  (isLeftwards_iff_foldl sumLenH sumLenStepL (0, 0)).mpr (fun _ => rfl)

theorem sumLenH_isRightwards : IsRightwards sumLenH sumLenStepR (0, 0) := by
  refine ⟨rfl, ?_⟩
  intro a xs
  change List.foldl sumLenStepL (0, 0) (a :: xs) = sumLenStepR a (sumLenH xs)
  simp only [List.foldl_cons, sumLenStepL, sumLenStepR]
  rw [sumLen_foldl_shift]
  simp only [Prod.mk.injEq]
  omega

theorem sumLenInv_isWeakInverse : IsWeakInverse sumLenH sumLenInv := by
  intro xs
  cases xs with
  | nil => rfl
  | cons a xs' =>
    have hPos : (sumLenH (a :: xs')).2 = (sumLenH xs').2 + 1 := by
      change (List.foldl sumLenStepL (0, 0) (a :: xs')).2 = (sumLenH xs').2 + 1
      simp only [List.foldl_cons, sumLenStepL]
      rw [sumLen_foldl_shift]
      omega
    have hInvEq : sumLenInv (sumLenH (a :: xs')) =
        (sumLenH (a :: xs')).1 :: List.replicate (sumLenH xs').2 0 := by
      rcases hEq : sumLenH (a :: xs') with ⟨s, n⟩
      rw [hEq] at hPos
      simp only at hPos
      subst hPos
      rfl
    rw [hInvEq]
    change List.foldl sumLenStepL (0, 0)
        ((sumLenH (a :: xs')).1 :: List.replicate (sumLenH xs').2 0) = sumLenH (a :: xs')
    simp only [List.foldl_cons, sumLenStepL]
    rw [sumLen_foldl_shift, sumLenH_replicate_zero]
    rcases hEq : sumLenH (a :: xs') with ⟨s, n⟩
    rw [hEq] at hPos
    simp only [Prod.mk.injEq]
    simp only at hPos
    omega

/-- Witness 3: Constructive Third Homomorphism Theorem synthesizes `synthJoinL` for
    `(sum, len)` and proves exact parallel tree-fold equivalence with ZERO `Classical.choice`. -/
theorem witness_3_sumLen_constructive_synth_sound (t : ParTree Int) :
    parFold (0, 0) (fun a => sumLenStepL (0, 0) a) (synthJoinL sumLenStepL sumLenInv) t =
      List.foldl sumLenStepL (0, 0) t.flatten ∧
    parFold (0, 0) (fun a => sumLenStepL (0, 0) a) (synthJoinL sumLenStepL sumLenInv) t =
      List.foldr sumLenStepR (0, 0) t.flatten :=
  parFold_synthJoinL_eq_folds sumLenH_isLeftwards sumLenH_isRightwards sumLenInv_isWeakInverse t

/-! ============================================================================
    SECTION 7: NEGATIVE-CONTROL COUNTEREXAMPLE / REFUTATION THEOREMS
    ============================================================================ -/

/-- Base-2 big-endian Horner evaluation `foldl (fun acc a => 2 * acc + a) 0`.
    This function is leftwards, but NOT rightwards and NOT a list homomorphism. -/
def hornerStepL (acc a : Int) : Int := 2 * acc + a
def hornerH (xs : List Int) : Int := List.foldl hornerStepL 0 xs

/-- **Negative Control 1**: Being leftwards alone is strictly INSUFFICIENT for
    homomorphism synthesis. `hornerH` is leftwards, yet NO binary operator `join`
    makes `hornerH` a list homomorphism, and NO `(f, e')` makes `hornerH` rightwards. -/
theorem neg_ctrl_1_leftwards_only_not_homomorphism :
    IsLeftwards hornerH hornerStepL 0 ∧
    (¬ ∃ join : Int → Int → Int, IsListHom hornerH join) ∧
    (¬ ∃ (f : Int → Int → Int) (e' : Int), IsRightwards hornerH f e') := by
  refine ⟨(isLeftwards_iff_foldl hornerH hornerStepL 0).mpr (fun _ => rfl), ?_, ?_⟩
  · rintro ⟨join, hHom⟩
    have h1 : hornerH ([1] ++ []) = join (hornerH [1]) (hornerH []) := hHom [1] []
    have h2 : hornerH ([1] ++ [0]) = join (hornerH [1]) (hornerH [0]) := hHom [1] [0]
    have h0 : hornerH [] = hornerH [0] := rfl
    rw [h0, ← h2] at h1
    have hne : hornerH ([1] ++ []) ≠ hornerH ([1] ++ [0]) := by decide
    exact hne h1
  · rintro ⟨f, e', hR⟩
    have hcongr := rightwards_append_congr hR [1] [] [0] rfl
    have hne : hornerH ([1] ++ []) ≠ hornerH ([1] ++ [0]) := by decide
    exact hne hcongr

/-- Little-endian base-2 evaluation `foldr (fun a acc => a + 2 * acc) 0`.
    This function is rightwards, but NOT leftwards and NOT a list homomorphism. -/
def revHornerStepR (a acc : Int) : Int := a + 2 * acc
def revHornerH (xs : List Int) : Int := List.foldr revHornerStepR 0 xs

/-- **Negative Control 2**: Being rightwards alone is strictly INSUFFICIENT for
    homomorphism synthesis. `revHornerH` is rightwards, yet NO binary operator `join`
    makes `revHornerH` a list homomorphism, and NO `(g, e')` makes `revHornerH` leftwards. -/
theorem neg_ctrl_2_rightwards_only_not_homomorphism :
    IsRightwards revHornerH revHornerStepR 0 ∧
    (¬ ∃ join : Int → Int → Int, IsListHom revHornerH join) ∧
    (¬ ∃ (g : Int → Int → Int) (e' : Int), IsLeftwards revHornerH g e') := by
  refine ⟨(isRightwards_iff_foldr revHornerH revHornerStepR 0).mpr (fun _ => rfl), ?_, ?_⟩
  · rintro ⟨join, hHom⟩
    have h1 : revHornerH ([] ++ [1]) = join (revHornerH []) (revHornerH [1]) := hHom [] [1]
    have h2 : revHornerH ([0] ++ [1]) = join (revHornerH [0]) (revHornerH [1]) := hHom [0] [1]
    have h0 : revHornerH [] = revHornerH [0] := rfl
    rw [h0, ← h2] at h1
    have hne : revHornerH ([] ++ [1]) ≠ revHornerH ([0] ++ [1]) := by decide
    exact hne h1
  · rintro ⟨g, e', hL⟩
    have hcongr := leftwards_append_congr hL [] [0] [1] rfl
    have hne : revHornerH ([] ++ [1]) ≠ revHornerH ([0] ++ [1]) := by decide
    exact hne hcongr

/-- **Negative Control 3**: Non-associative join breaks parallel tree-shape invariance.
    With integer subtraction `(· - ·)`, two trees flattening to the exact same list
    `[1, 2, 3]` evaluate to `-4` vs `2`. -/
def subTreeLeft : ParTree Int := .node (.node (.leaf 1) (.leaf 2)) (.leaf 3)
def subTreeRight : ParTree Int := .node (.leaf 1) (.node (.leaf 2) (.leaf 3))

theorem neg_ctrl_3_non_associative_join_breaks_tree_invariance :
    subTreeLeft.flatten = subTreeRight.flatten ∧
    parFold (0 : Int) id (· - ·) subTreeLeft = -4 ∧
    parFold (0 : Int) id (· - ·) subTreeRight = 2 ∧
    parFold (0 : Int) id (· - ·) subTreeLeft ≠ parFold (0 : Int) id (· - ·) subTreeRight := by
  decide

/-- **Negative Control 4**: Violating the weak-inverse invariant (`IsWeakInverse`)
    breaks `synthJoinL` even when `h` IS a genuine list homomorphism (`sum`). -/
def sumH (xs : List Int) : Int := List.foldl (· + ·) 0 xs
def badSumInv (v : Int) : List Int := [v + 1]

theorem neg_ctrl_4_bad_weak_inverse_breaks_synthJoinL :
    IsListHom sumH (· + ·) ∧
    ¬ IsWeakInverse sumH badSumInv ∧
    ¬ IsListHom sumH (synthJoinL (· + ·) badSumInv) := by
  refine ⟨?_, ?_, ?_⟩
  · intro xs ys
    have hValid : ValidMonoidFold ({ emptyVal := (0 : Int), single := id, join := (· + ·) }) :=
      { assoc := Int.add_assoc, idLeft := Int.zero_add, idRight := Int.add_zero }
    exact monoid_foldl_isListHom { emptyVal := (0 : Int), single := id, join := (· + ·) } hValid xs ys
  · intro hInv
    have h0 := hInv []
    have hne : sumH (badSumInv (sumH [])) ≠ sumH [] := by decide
    exact hne h0
  · intro hHom
    have h12 := hHom [1] [2]
    have hne : sumH ([1] ++ [2]) ≠ synthJoinL (· + ·) badSumInv (sumH [1]) (sumH [2]) := by decide
    exact hne h12

/-- **Negative Control 5**: Mismatched left and right folds (`foldl (-)` vs `foldr (-)`)
    disagree on `[1, 2]`, so NO single parallel tree-fold can match both. -/
theorem neg_ctrl_5_mismatched_left_right_folds_break_parallel_synthesis :
    List.foldl (· - ·) (0 : Int) [1, 2] = -3 ∧
    List.foldr (· - ·) (0 : Int) [1, 2] = -1 ∧
    ¬ ∃ (e : Int) (single : Int → Int) (join : Int → Int → Int),
      ∀ t : ParTree Int,
        parFold e single join t = List.foldl (· - ·) 0 t.flatten ∧
        parFold e single join t = List.foldr (· - ·) 0 t.flatten := by
  refine ⟨rfl, rfl, ?_⟩
  rintro ⟨e, single, join, hAll⟩
  have ⟨hL, hR⟩ := hAll (buildBalancedTree [1, 2])
  have hEq : List.foldl (· - ·) (0 : Int) (buildBalancedTree [1, 2]).flatten =
             List.foldr (· - ·) (0 : Int) (buildBalancedTree [1, 2]).flatten :=
    hL.symm.trans hR
  rw [flatten_buildBalancedTree] at hEq
  have hne : List.foldl (· - ·) (0 : Int) [1, 2] ≠ List.foldr (· - ·) (0 : Int) [1, 2] := by decide
  exact hne hEq

/-! ============================================================================
    SECTION 8: MASTER SOUNDNESS THEOREM & ZERO-TRUST KERNEL AXIOM AUDIT
    ============================================================================ -/

/-- **Master Soundness Theorem (`third_homomorphism_parallel_fold_master_soundness`)**:
    Unifies:
      1. Constructive Third Homomorphism Theorem (`synthJoinL` / `synthJoinR` homomorphism,
         image associativity, image identity, and mutual image agreement);
      2. Classical Gibbons Third Homomorphism Theorem (existence & image uniqueness);
      3. Universal parallel tree-fold soundness, tree-shape invariance, balanced builder
         equivalence, rotation/rebalancing invariance, and arbitrary chunk-partition invariance;
      4. Concrete verified compiler synthesis instances (MSS/Kadane, Affine/Horner recurrence,
         and constructive weak-inverse `(sum, len)`);
      5. All five fail-closed negative-control refutation theorems. -/
theorem third_homomorphism_parallel_fold_master_soundness :
    -- (1) Constructive Third Homomorphism Theorem
    (∀ {α : Type u} {β : Type v}
        {h : List α → β} {g : β → α → β} {f : α → β → β} {e : β} {inv : β → List α},
        IsLeftwards h g e → IsRightwards h f e → IsWeakInverse h inv →
        IsListHom h (synthJoinL g inv) ∧
        IsListHom h (synthJoinR f inv) ∧
        ImageAssoc h (synthJoinL g inv) ∧
        ImageId h (synthJoinL g inv) e) ∧
    -- (2) Classical Gibbons Third Homomorphism Theorem
    (∀ {α : Type u} {β : Type v}
        {h : List α → β} {g : β → α → β} {f : α → β → β} {e : β},
        IsLeftwards h g e → IsRightwards h f e →
        ∃ join : β → β → β, IsListHom h join ∧ ImageAssoc h join ∧ ImageId h join e) ∧
    -- (3) Universal Parallel Tree-Fold & Arbitrary Chunk-Partition Soundness
    (∀ {α : Type u} {β : Type v}
        (ir : MonoidFoldIR α β), ValidMonoidFold ir →
        (∀ xs : List α,
          parFold ir.emptyVal ir.single ir.join (buildBalancedTree xs) =
            List.foldl ir.stepL ir.emptyVal xs ∧
          parFold ir.emptyVal ir.single ir.join (buildBalancedTree xs) =
            List.foldr ir.stepR ir.emptyVal xs) ∧
        (∀ t : ParTree (List α),
          parFold ir.emptyVal (List.foldl ir.stepL ir.emptyVal) ir.join t =
            List.foldl ir.stepL ir.emptyVal t.flatten.flatten)) ∧
    -- (4) Concrete Verified Synthesis Instances
    ((∀ t : ParTree Int,
        parFold mssEmpty mssSingle mssJoin t = List.foldl mssStepL mssEmpty t.flatten ∧
        parFold mssEmpty mssSingle mssJoin t = List.foldr mssStepR mssEmpty t.flatten) ∧
      (∀ xs : List (Int × Int),
        parFold affineIR.emptyVal affineIR.single affineIR.join (buildBalancedTree xs) =
          List.foldl affineIR.stepL affineIR.emptyVal xs) ∧
      (∀ t : ParTree Int,
        parFold (0, 0) (fun a => sumLenStepL (0, 0) a) (synthJoinL sumLenStepL sumLenInv) t =
          List.foldl sumLenStepL (0, 0) t.flatten)) ∧
    -- (5) Negative Controls (all 5 fail-closed refutations)
    ((¬ ∃ join : Int → Int → Int, IsListHom hornerH join) ∧
     (¬ ∃ join : Int → Int → Int, IsListHom revHornerH join) ∧
     (parFold (0 : Int) id (· - ·) subTreeLeft ≠ parFold (0 : Int) id (· - ·) subTreeRight) ∧
     (¬ IsListHom sumH (synthJoinL (· + ·) badSumInv)) ∧
     (List.foldl (· - ·) (0 : Int) [1, 2] ≠ List.foldr (· - ·) (0 : Int) [1, 2])) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro _ _ _ _ _ _ _ hL hR hInv
    have ⟨h1, h2, h3, h4, _⟩ := constructive_third_homomorphism_sound hL hR hInv
    exact ⟨h1, h2, h3, h4⟩
  · intro _ _ _ _ _ _ hL hR
    obtain ⟨join, hHom, hAssoc, hId, _⟩ := third_hom_classical hL hR
    exact ⟨join, hHom, hAssoc, hId⟩
  · intro _ _ ir hM
    exact ⟨parFold_buildBalancedTree_eq_folds ir hM,
           chunked_parallel_fold_sound rfl (monoid_foldl_isListHom ir hM)⟩
  · exact ⟨witness_1_mss_parallel_tree_fold_sound,
           fun xs => (witness_2_affine_recurrence_parallel_sound xs).1,
           fun t => (witness_3_sumLen_constructive_synth_sound t).1⟩
  · exact ⟨neg_ctrl_1_leftwards_only_not_homomorphism.2.1,
           neg_ctrl_2_rightwards_only_not_homomorphism.2.1,
           neg_ctrl_3_non_associative_join_breaks_tree_invariance.2.2.2,
           neg_ctrl_4_bad_weak_inverse_breaks_synthJoinL.2.2,
           by decide⟩

#print axioms ZedVerify.ThirdHomomorphismParallelFoldSound.constructive_third_homomorphism_sound
#print axioms ZedVerify.ThirdHomomorphismParallelFoldSound.third_homomorphism_parallel_fold_master_soundness

end ZedVerify.ThirdHomomorphismParallelFoldSound
