/-
  Stage1RefinementRangeSubtypingSound.lean
  Stage1 Integer Refinement Range Subtyping & Guard-Narrowing Soundness.

  Zero-trust Lean 4.36 formalization (pure Lean 4 core + Init, zero external imports):
    1. Closed integer refinement range types `int[lo..=hi]` (`IntRange`), denotation `mem`,
       inhabitation `NonEmpty`, and decidable subtyping `[a, b] <: [c, d] <-> c <= a /\ b <= d`.
    2. Partial-order laws (reflexivity, transitivity, antisymmetry), semantic subsumption
       soundness, semantic completeness for inhabited ranges, and meet/join lattice laws.
    3. Branch guard narrowing (`x < k`, `x <= k`, `x >= k`, `x > k`, `x == k`, `x != k`,
       including `x >= 0` and `x != 0` specializations) for both true and false branches:
       soundness, refinement (`narrow <: self`), monotonicity, chained guards, and non-zero
       refinement for safe division/predecessor indexing.
    4. Arithmetic interval preservation (`add`, `sub`, `neg`, `mul`) with soundness,
       monotonicity, and abstract expression evaluator soundness (`evalRange_sound`).
    5. Safe array indexing from `0 <= i < len`: bounds-check elision soundness, guard-narrowed
       indexing (`i >= 0` and `i < arr.size`), subtyping preservation, and predecessor indexing
       (`i - 1` after `i != 0`).
    6. Negative-control counterexamples for unsound subtyping, off-by-one `<` narrowing,
       and empty-range completeness failure.
-/

namespace Stage1RefinementRangeSubtypingSound

/-! ## 1. Integer Refinement Ranges `int[lo..=hi]` and Subtyping -/

/-- Closed integer refinement range `int[lo..=hi]`.
    When `hi < lo`, the range is empty (uninhabited). -/
structure IntRange where
  lo : Int
  hi : Int
  deriving DecidableEq, Repr

namespace IntRange

/-- Singleton refinement range `int[k..=k]`. -/
def singleton (k : Int) : IntRange := ⟨k, k⟩

/-- Concrete membership semantics: `x ∈ int[lo..=hi]` iff `lo ≤ x ∧ x ≤ hi`. -/
def mem (r : IntRange) (x : Int) : Prop :=
  r.lo ≤ x ∧ x ≤ r.hi

/-- Inhabitation predicate: `int[lo..=hi]` contains at least one integer. -/
def NonEmpty (r : IntRange) : Prop :=
  r.lo ≤ r.hi

/-- Disjointness from zero (e.g., for safe division or predecessor indexing). -/
def NonZero (r : IntRange) : Prop :=
  ¬ r.mem 0

/-- Syntactic range subtyping: `[a, b] <: [c, d] ↔ c ≤ a ∧ b ≤ d`. -/
def SubRange (r1 r2 : IntRange) : Prop :=
  r2.lo ≤ r1.lo ∧ r1.hi ≤ r2.hi

/-- Decidable boolean range subtyping check used by Stage 1 type checking. -/
def subRangeBool (r1 r2 : IntRange) : Bool :=
  decide (r2.lo ≤ r1.lo) && decide (r1.hi ≤ r2.hi)

/-- Greatest lower bound (interval intersection): `[max a c, min b d]`. -/
def meet (r1 r2 : IntRange) : IntRange :=
  ⟨max r1.lo r2.lo, min r1.hi r2.hi⟩

/-- Least upper bound (interval convex hull): `[min a c, max b d]`. -/
def join (r1 r2 : IntRange) : IntRange :=
  ⟨min r1.lo r2.lo, max r1.hi r2.hi⟩

/-! ### Partial-Order and Subtyping Theorems -/

/-- Theorem 1: Range subtyping is reflexive (`r <: r`). -/
theorem subRange_refl (r : IntRange) : SubRange r r :=
  ⟨Int.le_refl r.lo, Int.le_refl r.hi⟩

/-- Theorem 2: Range subtyping is transitive (`r1 <: r2 → r2 <: r3 → r1 <: r3`). -/
theorem subRange_trans {r1 r2 r3 : IntRange}
    (h12 : SubRange r1 r2) (h23 : SubRange r2 r3) : SubRange r1 r3 :=
  ⟨Int.le_trans h23.1 h12.1, Int.le_trans h12.2 h23.2⟩

/-- Theorem 3: Range subtyping is antisymmetric (`r1 <: r2 → r2 <: r1 → r1 = r2`). -/
theorem subRange_antisymm {r1 r2 : IntRange}
    (h12 : SubRange r1 r2) (h21 : SubRange r2 r1) : r1 = r2 := by
  cases r1 with
  | mk a b =>
    cases r2 with
    | mk c d =>
      simp only [SubRange] at h12 h21
      have hlo : a = c := Int.le_antisymm h21.1 h12.1
      have hhi : b = d := Int.le_antisymm h12.2 h21.2
      rw [hlo, hhi]

/-- Theorem 4: Boolean subtyping `subRangeBool` reflects propositional `SubRange`. -/
theorem subRangeBool_iff (r1 r2 : IntRange) :
    subRangeBool r1 r2 = true ↔ SubRange r1 r2 := by
  simp only [subRangeBool, SubRange, Bool.and_eq_true, decide_eq_true_eq]

/-- Theorem 5: Semantic subsumption soundness: if `r1 <: r2`, every member of `r1` is in `r2`. -/
theorem subRange_sound {r1 r2 : IntRange} {x : Int}
    (hsub : SubRange r1 r2) (hx : r1.mem x) : r2.mem x :=
  ⟨Int.le_trans hsub.1 hx.1, Int.le_trans hx.2 hsub.2⟩

/-- Theorem 6: Semantic completeness for inhabited ranges: if `r1` is non-empty and
    every member of `r1` is in `r2`, then `r1 <: r2`. -/
theorem subRange_complete_of_nonEmpty {r1 r2 : IntRange}
    (hne : r1.NonEmpty) (himp : ∀ x, r1.mem x → r2.mem x) : SubRange r1 r2 := by
  have hlo : r2.mem r1.lo := himp r1.lo ⟨Int.le_refl r1.lo, hne⟩
  have hhi : r2.mem r1.hi := himp r1.hi ⟨hne, Int.le_refl r1.hi⟩
  exact ⟨hlo.1, hhi.2⟩

/-- Theorem 7: `NonEmpty r` holds iff there exists a concrete integer in `r`. -/
theorem nonEmpty_iff_exists_mem (r : IntRange) :
    r.NonEmpty ↔ ∃ x, r.mem x := by
  constructor
  · intro hne
    exact ⟨r.lo, Int.le_refl r.lo, hne⟩
  · rintro ⟨x, hlo, hhi⟩
    exact Int.le_trans hlo hhi

/-- Theorem 8: Membership in `singleton k` is equivalent to equality with `k`. -/
theorem mem_singleton_iff (k x : Int) :
    (singleton k).mem x ↔ x = k := by
  simp only [singleton, mem]
  omega

/-- Theorem 9: Subtyping preserves inhabitation (`NonEmpty`). -/
theorem nonEmpty_of_subRange {r1 r2 : IntRange}
    (hne : r1.NonEmpty) (hsub : SubRange r1 r2) : r2.NonEmpty :=
  Int.le_trans (Int.le_trans hsub.1 hne) hsub.2

/-! ### Lattice Laws for `meet` and `join` -/

/-- Theorem 10: `x ∈ meet r1 r2` iff `x ∈ r1 ∧ x ∈ r2`. -/
theorem meet_mem_iff (r1 r2 : IntRange) (x : Int) :
    (meet r1 r2).mem x ↔ r1.mem x ∧ r2.mem x := by
  simp only [meet, mem]
  omega

/-- Theorem 11: `meet r1 r2` is a lower bound of both `r1` and `r2`. -/
theorem meet_sub_both (r1 r2 : IntRange) :
    SubRange (meet r1 r2) r1 ∧ SubRange (meet r1 r2) r2 := by
  simp only [meet, SubRange]
  omega

/-- Theorem 12: `meet r1 r2` is the greatest lower bound under `SubRange`. -/
theorem meet_greatest {r r1 r2 : IntRange}
    (h1 : SubRange r r1) (h2 : SubRange r r2) : SubRange r (meet r1 r2) := by
  simp only [meet, SubRange] at *
  omega

/-- Theorem 13: `join r1 r2` contains all members of `r1` and all members of `r2`. -/
theorem join_mem_of_or {r1 r2 : IntRange} {x : Int}
    (hx : r1.mem x ∨ r2.mem x) : (join r1 r2).mem x := by
  simp only [join, mem] at *
  rcases hx with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ <;> omega

/-- Theorem 14: `join r1 r2` is the least upper bound under `SubRange`. -/
theorem join_least {r1 r2 r : IntRange}
    (h1 : SubRange r1 r) (h2 : SubRange r2 r) : SubRange (join r1 r2) r := by
  simp only [join, SubRange] at *
  omega

/-- Theorem 15: `join r1 r2` is an upper bound of both `r1` and `r2`. -/
theorem sub_join_both (r1 r2 : IntRange) :
    SubRange r1 (join r1 r2) ∧ SubRange r2 (join r1 r2) := by
  simp only [join, SubRange]
  omega

/-! ## 2. Branch Guard Narrowing (`x < k`, `x >= 0`, `x != 0`, ...) -/

/-- Comparison guards on a refined integer variable `x`. -/
inductive Guard where
  | lt (k : Int)
  | le (k : Int)
  | ge (k : Int)
  | gt (k : Int)
  | eq (k : Int)
  | ne (k : Int)
  deriving DecidableEq, Repr

/-- Concrete boolean semantics of a guard on an integer `x`. -/
def evalGuard (g : Guard) (x : Int) : Bool :=
  match g with
  | .lt k => decide (x < k)
  | .le k => decide (x ≤ k)
  | .ge k => decide (x ≥ k)
  | .gt k => decide (x > k)
  | .eq k => decide (x = k)
  | .ne k => decide (x ≠ k)

/-- Endpoint-shrinking helper for `x ≠ k`: strips `k` whenever it coincides with
    either endpoint (both independently, ensuring monotonicity even on singletons). -/
def narrowNe (r : IntRange) (k : Int) : IntRange :=
  ⟨if r.lo = k then r.lo + 1 else r.lo, if r.hi = k then r.hi - 1 else r.hi⟩

/-- Branch-sensitive range narrowing for `if g(x) { true-branch } else { false-branch }`. -/
def narrow (r : IntRange) (g : Guard) (branch : Bool) : IntRange :=
  match g, branch with
  | .lt k, true  => ⟨r.lo, min r.hi (k - 1)⟩
  | .lt k, false => ⟨max r.lo k, r.hi⟩
  | .le k, true  => ⟨r.lo, min r.hi k⟩
  | .le k, false => ⟨max r.lo (k + 1), r.hi⟩
  | .ge k, true  => ⟨max r.lo k, r.hi⟩
  | .ge k, false => ⟨r.lo, min r.hi (k - 1)⟩
  | .gt k, true  => ⟨max r.lo (k + 1), r.hi⟩
  | .gt k, false => ⟨r.lo, min r.hi k⟩
  | .eq k, true  => meet r (singleton k)
  | .eq k, false => narrowNe r k
  | .ne k, true  => narrowNe r k
  | .ne k, false => meet r (singleton k)

/-- Specialized Stage 1 guard narrowers for `x < k`, `x >= 0`, and `x != 0`. -/
def narrowLt (r : IntRange) (k : Int) : IntRange := narrow r (.lt k) true
def narrowGeZero (r : IntRange) : IntRange := narrow r (.ge 0) true
def narrowNeZero (r : IntRange) : IntRange := narrow r (.ne 0) true

/-- Sequential narrowing across a chain of branch guards `(guard, branchPolarity)`. -/
def narrowChain (r : IntRange) (gs : List (Guard × Bool)) : IntRange :=
  gs.foldl (fun acc gb => narrow acc gb.1 gb.2) r

private theorem narrowNe_sound {r : IntRange} {k x : Int}
    (hx : r.mem x) (hne : x ≠ k) : (narrowNe r k).mem x := by
  simp only [narrowNe, mem] at hx ⊢
  constructor
  · split <;> omega
  · split <;> omega

private theorem narrowNe_sub_self (r : IntRange) (k : Int) :
    SubRange (narrowNe r k) r := by
  simp only [narrowNe, SubRange]
  constructor
  · split <;> omega
  · split <;> omega

private theorem narrowNe_mono {r1 r2 : IntRange} (k : Int)
    (hsub : SubRange r1 r2) : SubRange (narrowNe r1 k) (narrowNe r2 k) := by
  simp only [narrowNe, SubRange] at hsub ⊢
  constructor
  · split <;> split <;> omega
  · split <;> split <;> omega

/-- Theorem 16: Unified branch guard narrowing soundness for all guards and both polarities. -/
theorem narrow_sound {r : IntRange} {g : Guard} {b : Bool} {x : Int}
    (hx : r.mem x) (hg : evalGuard g x = b) : (narrow r g b).mem x := by
  cases g with
  | lt k =>
    cases b <;>
      simp only [narrow, evalGuard, mem, decide_eq_true_eq, decide_eq_false_iff_not] at hx hg ⊢ <;>
      omega
  | le k =>
    cases b <;>
      simp only [narrow, evalGuard, mem, decide_eq_true_eq, decide_eq_false_iff_not] at hx hg ⊢ <;>
      omega
  | ge k =>
    cases b <;>
      simp only [narrow, evalGuard, mem, decide_eq_true_eq, decide_eq_false_iff_not] at hx hg ⊢ <;>
      omega
  | gt k =>
    cases b <;>
      simp only [narrow, evalGuard, mem, decide_eq_true_eq, decide_eq_false_iff_not] at hx hg ⊢ <;>
      omega
  | eq k =>
    cases b with
    | true =>
      simp only [narrow, meet, singleton, evalGuard, mem, decide_eq_true_eq] at hx hg ⊢
      omega
    | false =>
      simp only [narrow, evalGuard, decide_eq_false_iff_not] at hg ⊢
      exact narrowNe_sound hx hg
  | ne k =>
    cases b with
    | true =>
      simp only [narrow, evalGuard, decide_eq_true_eq] at hg ⊢
      exact narrowNe_sound hx hg
    | false =>
      simp only [narrow, meet, singleton, evalGuard, mem, decide_eq_false_iff_not] at hx hg ⊢
      omega

/-- Theorem 17: Narrowing always refines the input range (`narrow r g b <: r`). -/
theorem narrow_sub_self (r : IntRange) (g : Guard) (b : Bool) :
    SubRange (narrow r g b) r := by
  cases g with
  | lt k => cases b <;> simp only [narrow, SubRange] <;> omega
  | le k => cases b <;> simp only [narrow, SubRange] <;> omega
  | ge k => cases b <;> simp only [narrow, SubRange] <;> omega
  | gt k => cases b <;> simp only [narrow, SubRange] <;> omega
  | eq k =>
    cases b with
    | true => exact (meet_sub_both r (singleton k)).1
    | false => exact narrowNe_sub_self r k
  | ne k =>
    cases b with
    | true => exact narrowNe_sub_self r k
    | false => exact (meet_sub_both r (singleton k)).1

/-- Theorem 18: Guard narrowing is monotone with respect to range subtyping. -/
theorem narrow_mono {r1 r2 : IntRange} (g : Guard) (b : Bool)
    (hsub : SubRange r1 r2) : SubRange (narrow r1 g b) (narrow r2 g b) := by
  cases g with
  | lt k => cases b <;> simp only [narrow, SubRange] at hsub ⊢ <;> omega
  | le k => cases b <;> simp only [narrow, SubRange] at hsub ⊢ <;> omega
  | ge k => cases b <;> simp only [narrow, SubRange] at hsub ⊢ <;> omega
  | gt k => cases b <;> simp only [narrow, SubRange] at hsub ⊢ <;> omega
  | eq k =>
    cases b with
    | true =>
      simp only [narrow, meet, singleton, SubRange] at hsub ⊢
      omega
    | false => exact narrowNe_mono k hsub
  | ne k =>
    cases b with
    | true => exact narrowNe_mono k hsub
    | false =>
      simp only [narrow, meet, singleton, SubRange] at hsub ⊢
      omega

/-- Theorem 19: `x < k` narrows the upper bound to at most `k - 1`. -/
theorem narrowLt_upper (r : IntRange) (k : Int) :
    (narrowLt r k).hi ≤ k - 1 := by
  simp only [narrowLt, narrow]
  omega

/-- Theorem 20: Else-branch of `x < k` narrows the lower bound to at least `k`. -/
theorem narrow_lt_false_lower (r : IntRange) (k : Int) :
    k ≤ (narrow r (.lt k) false).lo := by
  simp only [narrow]
  omega

/-- Theorem 21: `x >= 0` narrows the lower bound to at least `0`. -/
theorem narrowGeZero_nonneg (r : IntRange) :
    0 ≤ (narrowGeZero r).lo := by
  simp only [narrowGeZero, narrow]
  omega

/-- Theorem 22: `x != 0` on a range with lower bound `0` yields a strictly positive
    (`1 ≤ lo`) and therefore `NonZero` range. -/
theorem narrowNeZero_of_lo_zero {r : IntRange} (hlo : r.lo = 0) :
    1 ≤ (narrowNeZero r).lo ∧ (narrowNeZero r).NonZero := by
  simp only [narrowNeZero, narrow, narrowNe, NonZero, mem, hlo, ↓reduceIte]
  constructor
  · omega
  · intro h
    omega

/-- Theorem 23: `x != 0` on a range with upper bound `0` yields a strictly negative
    (`hi ≤ -1`) and therefore `NonZero` range. -/
theorem narrowNeZero_of_hi_zero {r : IntRange} (hhi : r.hi = 0) :
    (narrowNeZero r).hi ≤ -1 ∧ (narrowNeZero r).NonZero := by
  simp only [narrowNeZero, narrow, narrowNe, NonZero, mem, hhi, ↓reduceIte]
  constructor
  · omega
  · intro h
    omega

/-- Theorem 24: Combining `x >= 0` and `x != 0` on any range guarantees `1 ≤ lo` and `NonZero`. -/
theorem narrow_geZero_then_neZero_pos (r : IntRange) :
    1 ≤ (narrowNeZero (narrowGeZero r)).lo ∧ (narrowNeZero (narrowGeZero r)).NonZero := by
  simp only [narrowNeZero, narrowGeZero, narrow, narrowNe, NonZero, mem]
  by_cases h0 : max r.lo 0 = 0
  · simp only [h0, ↓reduceIte]
    constructor
    · omega
    · intro h
      omega
  · simp only [h0, ↓reduceIte]
    constructor
    · omega
    · intro h
      omega

/-- Theorem 25: Chained guard narrowing preserves membership whenever all guards hold. -/
theorem narrowChain_sound {r : IntRange} {gs : List (Guard × Bool)} {x : Int}
    (hx : r.mem x) (hgs : ∀ gb ∈ gs, evalGuard gb.1 x = gb.2) :
    (narrowChain r gs).mem x := by
  induction gs generalizing r with
  | nil => exact hx
  | cons gb rest ih =>
    simp only [narrowChain, List.foldl_cons]
    have hhead : evalGuard gb.1 x = gb.2 := hgs gb (List.mem_cons_self ..)
    have hrest : ∀ gb' ∈ rest, evalGuard gb'.1 x = gb'.2 :=
      fun gb' hmem => hgs gb' (List.mem_cons_of_mem gb hmem)
    exact ih (narrow_sound hx hhead) hrest

/-- Theorem 26: Chained guard narrowing always produces a subtype of the initial range. -/
theorem narrowChain_sub_self (r : IntRange) (gs : List (Guard × Bool)) :
    SubRange (narrowChain r gs) r := by
  induction gs generalizing r with
  | nil => exact subRange_refl r
  | cons gb rest ih =>
    simp only [narrowChain, List.foldl_cons]
    exact subRange_trans (ih (narrow r gb.1 gb.2)) (narrow_sub_self r gb.1 gb.2)

/-! ## 3. Arithmetic Interval Preservation -/

/-- Interval addition: `[a, b] + [c, d] = [a + c, b + d]`. -/
def add (r1 r2 : IntRange) : IntRange :=
  ⟨r1.lo + r2.lo, r1.hi + r2.hi⟩

/-- Interval subtraction: `[a, b] - [c, d] = [a - d, b - c]`. -/
def sub (r1 r2 : IntRange) : IntRange :=
  ⟨r1.lo - r2.hi, r1.hi - r2.lo⟩

/-- Interval negation: `-[a, b] = [-b, -a]`. -/
def neg (r : IntRange) : IntRange :=
  ⟨-r.hi, -r.lo⟩

/-- Four-way minimum for interval multiplication endpoints. -/
def min4 (a b c d : Int) : Int :=
  min (min a b) (min c d)

/-- Four-way maximum for interval multiplication endpoints. -/
def max4 (a b c d : Int) : Int :=
  max (max a b) (max c d)

/-- Interval multiplication over all four endpoint products. -/
def mul (r1 r2 : IntRange) : IntRange :=
  let p1 := r1.lo * r2.lo
  let p2 := r1.lo * r2.hi
  let p3 := r1.hi * r2.lo
  let p4 := r1.hi * r2.hi
  ⟨min4 p1 p2 p3 p4, max4 p1 p2 p3 p4⟩

/-- Theorem 27: Interval addition preserves concrete membership. -/
theorem add_sound {r1 r2 : IntRange} {x y : Int}
    (hx : r1.mem x) (hy : r2.mem y) : (add r1 r2).mem (x + y) := by
  simp only [add, mem] at hx hy ⊢
  omega

/-- Theorem 28: Interval addition is monotone in both arguments under `SubRange`. -/
theorem add_mono {r1 r1' r2 r2' : IntRange}
    (h1 : SubRange r1 r1') (h2 : SubRange r2 r2') :
    SubRange (add r1 r2) (add r1' r2') := by
  simp only [add, SubRange] at h1 h2 ⊢
  omega

/-- Theorem 29: Interval subtraction preserves concrete membership. -/
theorem sub_sound {r1 r2 : IntRange} {x y : Int}
    (hx : r1.mem x) (hy : r2.mem y) : (sub r1 r2).mem (x - y) := by
  simp only [sub, mem] at hx hy ⊢
  omega

/-- Theorem 30: Interval subtraction is monotone in both arguments under `SubRange`. -/
theorem sub_mono {r1 r1' r2 r2' : IntRange}
    (h1 : SubRange r1 r1') (h2 : SubRange r2 r2') :
    SubRange (sub r1 r2) (sub r1' r2') := by
  simp only [sub, SubRange] at h1 h2 ⊢
  omega

/-- Theorem 31: Interval negation preserves concrete membership and is involutive. -/
theorem neg_sound {r : IntRange} {x : Int} (hx : r.mem x) : (neg r).mem (-x) := by
  simp only [neg, mem] at hx ⊢
  omega

theorem neg_involutive (r : IntRange) : neg (neg r) = r := by
  cases r with
  | mk lo hi =>
    simp only [neg, Int.neg_neg]

private theorem mul_between_endpoints_right {x c d : Int}
    (hlo : c ≤ x) (hhi : x ≤ d) (y : Int) :
    min (c * y) (d * y) ≤ x * y ∧ x * y ≤ max (c * y) (d * y) := by
  by_cases hy : 0 ≤ y
  · have h1 : c * y ≤ x * y := Int.mul_le_mul_of_nonneg_right hlo hy
    have h2 : x * y ≤ d * y := Int.mul_le_mul_of_nonneg_right hhi hy
    omega
  · have hy' : y ≤ 0 := by omega
    have h1 : x * y ≤ c * y := Int.mul_le_mul_of_nonpos_right hlo hy'
    have h2 : d * y ≤ x * y := Int.mul_le_mul_of_nonpos_right hhi hy'
    omega

private theorem mul_between_endpoints_left {y c d : Int}
    (hlo : c ≤ y) (hhi : y ≤ d) (x : Int) :
    min (x * c) (x * d) ≤ x * y ∧ x * y ≤ max (x * c) (x * d) := by
  have h := mul_between_endpoints_right hlo hhi x
  rw [Int.mul_comm c x, Int.mul_comm d x, Int.mul_comm y x] at h
  exact h

/-- Theorem 32: Interval multiplication preserves concrete membership across all signs. -/
theorem mul_sound {r1 r2 : IntRange} {x y : Int}
    (hx : r1.mem x) (hy : r2.mem y) : (mul r1 r2).mem (x * y) := by
  have hxy := mul_between_endpoints_right hx.1 hx.2 y
  have hlo := mul_between_endpoints_left hy.1 hy.2 r1.lo
  have hhi := mul_between_endpoints_left hy.1 hy.2 r1.hi
  simp only [mul, min4, max4, mem]
  omega

/-- Theorem 33: Interval multiplication is monotone under `SubRange` for inhabited ranges. -/
theorem mul_mono {r1 r1' r2 r2' : IntRange}
    (hne1 : r1.NonEmpty) (hne2 : r2.NonEmpty)
    (h1 : SubRange r1 r1') (h2 : SubRange r2 r2') :
    SubRange (mul r1 r2) (mul r1' r2') := by
  have h1lo : r1'.mem r1.lo := subRange_sound h1 ⟨Int.le_refl r1.lo, hne1⟩
  have h1hi : r1'.mem r1.hi := subRange_sound h1 ⟨hne1, Int.le_refl r1.hi⟩
  have h2lo : r2'.mem r2.lo := subRange_sound h2 ⟨Int.le_refl r2.lo, hne2⟩
  have h2hi : r2'.mem r2.hi := subRange_sound h2 ⟨hne2, Int.le_refl r2.hi⟩
  have hp1 := mul_sound h1lo h2lo
  have hp2 := mul_sound h1lo h2hi
  have hp3 := mul_sound h1hi h2lo
  have hp4 := mul_sound h1hi h2hi
  simp only [mul, min4, max4, SubRange, mem] at hp1 hp2 hp3 hp4 ⊢
  omega

/-! ## 4. Abstract Range Expression Evaluation -/

/-- Simple Stage 1 arithmetic expressions over integer variables. -/
inductive RExpr where
  | lit (k : Int)
  | var (id : Nat)
  | add (e1 e2 : RExpr)
  | sub (e1 e2 : RExpr)
  | neg (e : RExpr)
  | mul (e1 e2 : RExpr)
  deriving DecidableEq, Repr

/-- Concrete evaluation of `RExpr` under a runtime valuation `ρ`. -/
def evalConcrete (ρ : Nat → Int) : RExpr → Int
  | .lit k     => k
  | .var id    => ρ id
  | .add e1 e2 => evalConcrete ρ e1 + evalConcrete ρ e2
  | .sub e1 e2 => evalConcrete ρ e1 - evalConcrete ρ e2
  | .neg e     => -(evalConcrete ρ e)
  | .mul e1 e2 => evalConcrete ρ e1 * evalConcrete ρ e2

/-- Abstract range evaluation of `RExpr` under a refinement environment `Γ`. -/
def evalRange (Γ : Nat → IntRange) : RExpr → IntRange
  | .lit k     => singleton k
  | .var id    => Γ id
  | .add e1 e2 => add (evalRange Γ e1) (evalRange Γ e2)
  | .sub e1 e2 => sub (evalRange Γ e1) (evalRange Γ e2)
  | .neg e     => neg (evalRange Γ e)
  | .mul e1 e2 => mul (evalRange Γ e1) (evalRange Γ e2)

/-- Environment soundness: every variable's concrete value inhabits its refinement range. -/
def EnvSound (Γ : Nat → IntRange) (ρ : Nat → Int) : Prop :=
  ∀ id, (Γ id).mem (ρ id)

/-- Theorem 34: Structural soundness of abstract range evaluation (`evalRange`). -/
theorem evalRange_sound {Γ : Nat → IntRange} {ρ : Nat → Int}
    (henv : EnvSound Γ ρ) (e : RExpr) :
    (evalRange Γ e).mem (evalConcrete ρ e) := by
  induction e with
  | lit k =>
    simp only [evalRange, evalConcrete]
    exact (mem_singleton_iff k k).2 rfl
  | var id =>
    exact henv id
  | add e1 e2 ih1 ih2 =>
    exact add_sound ih1 ih2
  | sub e1 e2 ih1 ih2 =>
    exact sub_sound ih1 ih2
  | neg e ih =>
    exact neg_sound ih
  | mul e1 e2 ih1 ih2 =>
    exact mul_sound ih1 ih2

/-! ## 5. Safe Array Indexing from `0 ≤ i < len` -/

/-- Static safe-index refinement predicate for an array of length `len`. -/
def SafeIndexRange (r : IntRange) (len : Nat) : Prop :=
  0 ≤ r.lo ∧ r.hi < (len : Int)

/-- Runtime checked array lookup accepting a signed `Int` index. -/
def checkedGet {α : Type} (arr : Array α) (i : Int) : Option α :=
  if h : 0 ≤ i ∧ i < (arr.size : Int) then
    have hnat : i.toNat < arr.size := by omega
    some (arr[i.toNat]'hnat)
  else
    none

/-- Theorem 35: Safe-index range refinement implies `0 ≤ i < len` and `i.toNat < len`. -/
theorem safeIndex_in_bounds {r : IntRange} {len : Nat} {i : Int}
    (hsafe : SafeIndexRange r len) (hi : r.mem i) :
    0 ≤ i ∧ i < (len : Int) ∧ i.toNat < len ∧ (i.toNat : Int) = i := by
  simp only [SafeIndexRange, mem] at hsafe hi
  omega

/-- Theorem 36: Safe-index range refinement is preserved under range subtyping. -/
theorem safeIndex_of_subRange {r1 r2 : IntRange} {len : Nat}
    (hsub : SubRange r1 r2) (hsafe : SafeIndexRange r2 len) :
    SafeIndexRange r1 len := by
  simp only [SubRange, SafeIndexRange] at hsub hsafe ⊢
  omega

/-- Theorem 37: When `SafeIndexRange r arr.size` holds and `i ∈ r`, bounds-check elision
    is exact: `checkedGet arr i` equals `some arr[i.toNat]` (never `none`). -/
theorem checkedGet_eq_unchecked_of_safeIndex {α : Type} (arr : Array α)
    {r : IntRange} {i : Int}
    (hsafe : SafeIndexRange r arr.size) (hi : r.mem i) :
    ∃ hnat : i.toNat < arr.size, checkedGet arr i = some (arr[i.toNat]'hnat) := by
  have hb := safeIndex_in_bounds hsafe hi
  refine ⟨hb.2.2.1, ?_⟩
  unfold checkedGet
  have hcond : 0 ≤ i ∧ i < (arr.size : Int) := ⟨hb.1, hb.2.1⟩
  simp only [hcond, and_self, ↓reduceDIte]

/-- Theorem 38: End-to-end guard-narrowed array indexing soundness.
    Narrowing any range `r` by `i >= 0` and `i < arr.size` guarantees safe unchecked indexing. -/
theorem guard_narrowed_array_index_safe {α : Type} (arr : Array α)
    {r : IntRange} {i : Int}
    (hi : r.mem i)
    (hge0 : evalGuard (.ge 0) i = true)
    (hlt : evalGuard (.lt (arr.size : Int)) i = true) :
    let r' := narrowLt (narrowGeZero r) (arr.size : Int)
    SafeIndexRange r' arr.size ∧ r'.mem i ∧
    ∃ hnat : i.toNat < arr.size, checkedGet arr i = some (arr[i.toNat]'hnat) := by
  have hge0' : (narrowGeZero r).mem i := narrow_sound hi hge0
  have hr' : (narrowLt (narrowGeZero r) (arr.size : Int)).mem i := narrow_sound hge0' hlt
  have hsafe : SafeIndexRange (narrowLt (narrowGeZero r) (arr.size : Int)) arr.size := by
    simp only [SafeIndexRange, narrowLt, narrowGeZero, narrow]
    omega
  exact ⟨hsafe, hr', checkedGet_eq_unchecked_of_safeIndex arr hsafe hr'⟩

/-- Theorem 39: Guard-narrowed predecessor indexing soundness.
    If `i ∈ r` with `SafeIndexRange r arr.size` and `i != 0` holds, then `i - 1` lies in
    `sub (narrowNeZero r) (singleton 1)`, which is also a `SafeIndexRange` for `arr.size`. -/
theorem guard_narrowed_pred_index_safe {α : Type} (arr : Array α)
    {r : IntRange} {i : Int}
    (hsafe : SafeIndexRange r arr.size)
    (hi : r.mem i)
    (hne0 : evalGuard (.ne 0) i = true) :
    let rPred := sub (narrowNeZero r) (singleton 1)
    SafeIndexRange rPred arr.size ∧ rPred.mem (i - 1) ∧
    ∃ hnat : (i - 1).toNat < arr.size,
      checkedGet arr (i - 1) = some (arr[(i - 1).toNat]'hnat) := by
  have hne' : (narrowNeZero r).mem i := narrow_sound hi hne0
  have h1 : (singleton 1).mem 1 := (mem_singleton_iff 1 1).2 rfl
  have hpredMem : (sub (narrowNeZero r) (singleton 1)).mem (i - 1) := sub_sound hne' h1
  have hpredSafe : SafeIndexRange (sub (narrowNeZero r) (singleton 1)) arr.size := by
    simp only [SafeIndexRange, sub, narrowNeZero, narrow, narrowNe, singleton] at hsafe ⊢
    constructor
    · split <;> omega
    · split <;> omega
  exact ⟨hpredSafe, hpredMem, checkedGet_eq_unchecked_of_safeIndex arr hpredSafe hpredMem⟩

/-- Theorem 40: Safe indexing from explicit closed range subtype `r <: [0, len - 1]`. -/
theorem safeIndex_of_closed_subtype {r : IntRange} {len : Nat}
    (hsub : SubRange r ⟨0, (len : Int) - 1⟩) :
    SafeIndexRange r len := by
  simp only [SubRange, SafeIndexRange] at hsub ⊢
  omega

/-! ## 6. Negative-Control Counterexample Theorems -/

/-- Buggy subtyping rule that reverses the lower-bound comparison (`a ≤ c ∧ b ≤ d`). -/
def buggySubRange (r1 r2 : IntRange) : Prop :=
  r1.lo ≤ r2.lo ∧ r1.hi ≤ r2.hi

/-- Theorem 41 (Negative Control 1): Reversing the lower-bound comparison in subtyping is
    UNSOUND: `[0, 5]` satisfies `buggySubRange [0, 5] [2, 10]` yet `0 ∈ [0, 5]` and `0 ∉ [2, 10]`. -/
theorem buggy_reversed_subtyping_unsound :
    let r1 : IntRange := ⟨0, 5⟩
    let r2 : IntRange := ⟨2, 10⟩
    buggySubRange r1 r2 ∧ r1.mem 0 ∧ ¬ r2.mem 0 := by
  simp only [buggySubRange, mem]
  omega

/-- Buggy `< k` narrowing that forgets the `- 1` adjustment (`hi := min hi k`). -/
def buggyNarrowLt (r : IntRange) (k : Int) : IntRange :=
  ⟨r.lo, min r.hi k⟩

/-- Theorem 42 (Negative Control 2): Off-by-one `< len` narrowing (`hi := min hi len`) fails
    to establish `SafeIndexRange` and admits out-of-bounds index `i = len`. -/
theorem buggy_lt_off_by_one_index_unsound :
    let arr : Array Nat := #[10, 20, 30]
    let r : IntRange := ⟨0, 10⟩
    let rBug := buggyNarrowLt r (arr.size : Int)
    ¬ SafeIndexRange rBug arr.size ∧ rBug.mem (arr.size : Int) ∧
      checkedGet arr (arr.size : Int) = none := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [SafeIndexRange, buggyNarrowLt]
    decide
  · simp only [buggyNarrowLt, mem]
    decide
  · simp only [checkedGet]
    decide

/-- Theorem 43 (Negative Control 3): Semantic completeness fails for empty ranges:
    `[5, 2]` and `[10, 1]` both denote `∅`, yet `[5, 2]` is not a syntactic subtype of `[10, 1]`. -/
theorem buggy_empty_range_completeness_fails :
    let r1 : IntRange := ⟨5, 2⟩
    let r2 : IntRange := ⟨10, 1⟩
    (∀ x, r1.mem x → r2.mem x) ∧ ¬ SubRange r1 r2 := by
  simp only [mem, SubRange]
  constructor
  · intro x hx
    omega
  · omega

end IntRange
end Stage1RefinementRangeSubtypingSound
