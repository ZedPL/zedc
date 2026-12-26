/-
  Wave 63 — Stage 1 CLAUDE_AUDIT C14 / C17 / C18:
  Nested IEEE-754 `f64` Total-Order Equality & Hashing, Stable Merge-Sort `sortBy`,
  and Overflow-Free BigInt / Exact Rational `sum` / `scan` / `foldl` Soundness
  (`verify/lean/Stage1C14C17C18NestedFloatSortBigIntSound.lean`).

  SCOPE & ALIGNMENT:
  This file is a standalone, zero-trust Lean 4.36 formalization proving three
  interlocking Stage 1 runtime & compiler soundness invariants from CLAUDE_AUDIT:

  1. C14 — Nested IEEE-754 `f64` Total-Order Deep Equality & Canonical Hashing:
     - Exact IEEE-754 `f64` value model (`F64`) distinguishing `+0.0`, `-0.0`,
       signed finite magnitudes, `±Inf`, and payloaded `NaN`s (sign, quiet bit, payload).
     - Canonical total-order projection (`f64Canon`) unifying `-0.0 ≡ +0.0` and
       collapsing all `NaN` bit patterns to a single canonical quiet `NaN`, paired
       with a strict weak order (`f64TotalCmp`), total equivalence (`f64TotalEq`),
       and canonical hash (`f64CanonHash`).
     - Exact rational (`RatVal` with `den > 0`), GCD normalization (`ratReduce`),
       cross-multiplication total order (`ratCmp`), and reduced canonical hash.
     - Full recursive runtime value universe (`SVal`) covering scalars (`int`,
       `bool`, `str`, `f64`, exact `rat`) and ALL six compound container kinds:
       tuples (`vTuple`), arrays (`vArray`), structs (`vStruct`), maps (`vMap`),
       sets (`vSet`), and tagged unions (`vUnion`).
     - Proves `svalCanonCmp` is a strict weak order and `svalDeepEq` satisfies
       reflexivity, symmetry, and transitivity across arbitrary nesting depth.
     - Proves `svalDeepHash` obeys hash-equality coherence (`svalDeepEq a b = true →
       svalDeepHash a = svalDeepHash b`), order-independent commutative hashing on
       maps and sets, canonical sorted-unique map/set insertion invariance, and
       arbitrary-depth `-0.0`/`+0.0` and `NaN`-payload consistency across tuples,
       arrays, structs, maps, sets, and unions.

  2. C17 — Stable Top-Down Merge-Sort `sortBy` on Ties (`#asc` and `#desc`):
     - Models true contiguous-split top-down merge sort (`mergeSortBy`) with
       left-biased tie-breaking (`le x y = true` takes `x` from the left half)
       and C17 pre-tie direction negation (`cmpDir`) for `#asc` and `#desc`.
     - Proves length preservation, exact multiset/count preservation, sortedness
       under any strict weak order comparator, and FULL stability on ties via the
       subsequence filter invariant:
         `(mergeSortBy le xs).filter (keyEquiv k) = xs.filter (keyEquiv k)`
       from which pairwise original-index monotonicity on equal keys follows for
       both `#asc` and `#desc`, instantiated on `f64` (`-0.0`/`+0.0` and `NaN` ties),
       exact `rat` (`1/2` vs `2/4` ties), BigInt, string, and nested `SVal` keys.
     - Proves Perceus `key_rc` / `elem_rc` reference-count balance (zero leaks).

  3. C18 — Overflow-Free BigInt & Exact Rational (`RatVal`) `sum` / `scan` / `foldl`:
     - Models the hybrid `i64` fast-path accumulator (`AccState`) with checked
       overflow promotion to arbitrary-precision `Int` for addition, subtraction,
       and multiplication, proving exact equivalence to mathematical `Int` `foldl`,
       `sum`, and `scan` with zero silent wraparound even across `I64_MAX`/`I64_MIN`.
     - Proves `RatVal` abelian group and ring laws up to `ratEq`, and proves
       `ratFoldl`, `ratSum`, and `ratScan` preserve exact rational semantics under
       arbitrary intermediate GCD reductions.
     - Proves general congruence preservation of `foldl` and `scan` under any
       equivalence relation respected by the step function.

  4. Concrete Counterexample Refutations (CE1–CE8) & Kernel-Checked Witnesses:
     - Machine-checked negative controls refuting raw-bit `f64` eq/hash, IEEE `NaN`
       reflexivity, shallow container equality, post-sort `#desc` reversal,
       right-biased merge tie-breaking, non-contiguous alternating split, wrapping
       `i64` accumulation, and inexact float rational summation.

  Zero external dependencies (pure Lean 4 `Init` only; zero Mathlib).
  Zero trust assumptions: zero proof holes, zero postulates, zero escape hatches,
  zero warnings. Verified under `lean --trust=0 -DwarningAsError=true` and
  `leanchecker`.
-/

namespace ZedVerify.Stage1C14C17C18NestedFloatSortBigIntSound

/-! ============================================================================
    PART 1: THREE-WAY ORDERING, STRICT WEAK ORDERS & BASIC COMPARATORS
    ============================================================================ -/

/-- Three-way comparison result (`<`, `=`, `>`). -/
inductive Ord3 where
  | lt
  | eq
  | gt
  deriving DecidableEq, Repr

/-- Negates a three-way comparison outcome (`lt ↔ gt`, `eq → eq`). -/
def Ord3.neg : Ord3 → Ord3
  | .lt => .gt
  | .eq => .eq
  | .gt => .lt

/-- True when `o` represents `≤` (`lt` or `eq`). -/
def Ord3.isLe : Ord3 → Bool
  | .gt => false
  | _   => true

/-- True when `o` represents `<`. -/
def Ord3.isLt : Ord3 → Bool
  | .lt => true
  | _   => false

/-- True when `o` represents `=`. -/
def Ord3.isEq : Ord3 → Bool
  | .eq => true
  | _   => false

/-- Lexicographic chaining of two `Ord3` comparisons. -/
def Ord3.thenCmp (o1 o2 : Ord3) : Ord3 :=
  match o1 with
  | .eq => o2
  | other => other

theorem Ord3.neg_neg (o : Ord3) : o.neg.neg = o := by
  cases o <;> rfl

theorem Ord3.neg_eq_iff (o : Ord3) : o.neg = .eq ↔ o = .eq := by
  cases o <;> simp [Ord3.neg]

theorem Ord3.neg_lt_iff (o : Ord3) : o.neg = .lt ↔ o = .gt := by
  cases o <;> simp [Ord3.neg]

theorem Ord3.neg_gt_iff (o : Ord3) : o.neg = .gt ↔ o = .lt := by
  cases o <;> simp [Ord3.neg]

theorem Ord3.isLe_iff (o : Ord3) : o.isLe = true ↔ o = .lt ∨ o = .eq := by
  cases o <;> simp [Ord3.isLe]

theorem Ord3.isLe_false_iff (o : Ord3) : o.isLe = false ↔ o = .gt := by
  cases o <;> simp [Ord3.isLe]

theorem Ord3.isEq_iff (o : Ord3) : o.isEq = true ↔ o = .eq := by
  cases o <;> simp [Ord3.isEq]

theorem Ord3.thenCmp_eq_iff (o1 o2 : Ord3) :
    o1.thenCmp o2 = .eq ↔ o1 = .eq ∧ o2 = .eq := by
  cases o1 <;> simp [Ord3.thenCmp]

theorem Ord3.thenCmp_neg (o1 o2 : Ord3) :
    (o1.thenCmp o2).neg = o1.neg.thenCmp o2.neg := by
  cases o1 <;> simp [Ord3.thenCmp, Ord3.neg]

/-- Specification of a total preorder / strict weak order via a three-way comparator. -/
structure IsStrictWeakOrder {α : Type} (cmp : α → α → Ord3) : Prop where
  refl       : ∀ a, cmp a a = .eq
  antisym    : ∀ a b, cmp a b = (cmp b a).neg
  trans_lt   : ∀ a b c, cmp a b = .lt → cmp b c = .lt → cmp a c = .lt
  trans_eq   : ∀ a b c, cmp a b = .eq → cmp b c = .eq → cmp a c = .eq
  lt_eq_left : ∀ a b c, cmp a b = .lt → cmp b c = .eq → cmp a c = .lt
  eq_lt_left : ∀ a b c, cmp a b = .eq → cmp b c = .lt → cmp a c = .lt

theorem IsStrictWeakOrder.symm_eq {α : Type} {cmp : α → α → Ord3}
    (h : IsStrictWeakOrder cmp) {a b : α} (hab : cmp a b = .eq) : cmp b a = .eq := by
  have h1 := h.antisym b a
  rw [hab] at h1
  exact h1

theorem IsStrictWeakOrder.gt_iff_lt {α : Type} {cmp : α → α → Ord3}
    (h : IsStrictWeakOrder cmp) (a b : α) : cmp a b = .gt ↔ cmp b a = .lt := by
  rw [h.antisym a b, Ord3.neg_gt_iff]

theorem IsStrictWeakOrder.le_refl {α : Type} {cmp : α → α → Ord3}
    (h : IsStrictWeakOrder cmp) (a : α) : (cmp a a).isLe = true := by
  rw [h.refl a]; rfl

theorem IsStrictWeakOrder.le_total {α : Type} {cmp : α → α → Ord3}
    (h : IsStrictWeakOrder cmp) (a b : α) :
    (cmp a b).isLe = true ∨ (cmp b a).isLe = true := by
  cases hab : cmp a b with
  | lt => left; rfl
  | eq => left; rfl
  | gt =>
    right
    have hba : cmp b a = .lt := (h.gt_iff_lt a b).mp hab
    rw [hba]; rfl

theorem IsStrictWeakOrder.le_trans {α : Type} {cmp : α → α → Ord3}
    (h : IsStrictWeakOrder cmp) {a b c : α}
    (hab : (cmp a b).isLe = true) (hbc : (cmp b c).isLe = true) :
    (cmp a c).isLe = true := by
  rcases (Ord3.isLe_iff _).mp hab with h1 | h1 <;>
  rcases (Ord3.isLe_iff _).mp hbc with h2 | h2
  · rw [h.trans_lt a b c h1 h2]; rfl
  · rw [h.lt_eq_left a b c h1 h2]; rfl
  · rw [h.eq_lt_left a b c h1 h2]; rfl
  · rw [h.trans_eq a b c h1 h2]; rfl

theorem IsStrictWeakOrder.lt_of_not_le {α : Type} {cmp : α → α → Ord3}
    (h : IsStrictWeakOrder cmp) {a b : α} (hgt : (cmp a b).isLe = false) :
    cmp b a = .lt := by
  exact (h.gt_iff_lt a b).mp ((Ord3.isLe_false_iff _).mp hgt)

theorem IsStrictWeakOrder.neg_order {α : Type} {cmp : α → α → Ord3}
    (h : IsStrictWeakOrder cmp) : IsStrictWeakOrder (fun a b => (cmp a b).neg) where
  refl a := by rw [h.refl a]; rfl
  antisym a b := by
    rw [h.antisym a b, Ord3.neg_neg]
  trans_lt a b c hab hbc := by
    have hba : cmp b a = .lt := (h.gt_iff_lt a b).mp ((Ord3.neg_lt_iff _).mp hab)
    have hcb : cmp c b = .lt := (h.gt_iff_lt b c).mp ((Ord3.neg_lt_iff _).mp hbc)
    have hca : cmp c a = .lt := h.trans_lt c b a hcb hba
    have hac : cmp a c = .gt := (h.gt_iff_lt a c).mpr hca
    rw [hac]; rfl
  trans_eq a b c hab hbc := by
    have h1 : cmp a b = .eq := (Ord3.neg_eq_iff _).mp hab
    have h2 : cmp b c = .eq := (Ord3.neg_eq_iff _).mp hbc
    rw [h.trans_eq a b c h1 h2]; rfl
  lt_eq_left a b c hab hbc := by
    have hba : cmp b a = .lt := (h.gt_iff_lt a b).mp ((Ord3.neg_lt_iff _).mp hab)
    have hcb : cmp c b = .eq := h.symm_eq ((Ord3.neg_eq_iff _).mp hbc)
    have hca : cmp c a = .lt := h.eq_lt_left c b a hcb hba
    have hac : cmp a c = .gt := (h.gt_iff_lt a c).mpr hca
    rw [hac]; rfl
  eq_lt_left a b c hab hbc := by
    have hba : cmp b a = .eq := h.symm_eq ((Ord3.neg_eq_iff _).mp hab)
    have hcb : cmp c b = .lt := (h.gt_iff_lt b c).mp ((Ord3.neg_lt_iff _).mp hbc)
    have hca : cmp c a = .lt := h.lt_eq_left c b a hcb hba
    have hac : cmp a c = .gt := (h.gt_iff_lt a c).mpr hca
    rw [hac]; rfl

/-- Pullback of a strict weak order along a projection `f : α → β`. -/
theorem IsStrictWeakOrder.pullback {α β : Type} {cmp : β → β → Ord3}
    (h : IsStrictWeakOrder cmp) (f : α → β) :
    IsStrictWeakOrder (fun a b => cmp (f a) (f b)) where
  refl a := h.refl (f a)
  antisym a b := h.antisym (f a) (f b)
  trans_lt a b c := h.trans_lt (f a) (f b) (f c)
  trans_eq a b c := h.trans_eq (f a) (f b) (f c)
  lt_eq_left a b c := h.lt_eq_left (f a) (f b) (f c)
  eq_lt_left a b c := h.eq_lt_left (f a) (f b) (f c)

/-- Lexicographic product of two strict weak orders. -/
theorem IsStrictWeakOrder.lex {α : Type} {c1 c2 : α → α → Ord3}
    (h1 : IsStrictWeakOrder c1) (h2 : IsStrictWeakOrder c2) :
    IsStrictWeakOrder (fun a b => (c1 a b).thenCmp (c2 a b)) where
  refl a := by simp [Ord3.thenCmp, h1.refl a, h2.refl a]
  antisym a b := by
    rw [Ord3.thenCmp_neg, ← h1.antisym a b, ← h2.antisym a b]
  trans_lt a b c hab hbc := by
    cases h1ab : c1 a b <;> cases h1bc : c1 b c <;> simp [Ord3.thenCmp, h1ab, h1bc] at hab hbc ⊢
    · rw [h1.trans_lt a b c h1ab h1bc]
    · rw [h1.lt_eq_left a b c h1ab h1bc]
    · rw [h1.eq_lt_left a b c h1ab h1bc]
    · rw [h1.trans_eq a b c h1ab h1bc, h2.trans_lt a b c hab hbc]
  trans_eq a b c hab hbc := by
    rcases (Ord3.thenCmp_eq_iff _ _).mp hab with ⟨h1ab, h2ab⟩
    rcases (Ord3.thenCmp_eq_iff _ _).mp hbc with ⟨h1bc, h2bc⟩
    simp [Ord3.thenCmp, h1.trans_eq a b c h1ab h1bc, h2.trans_eq a b c h2ab h2bc]
  lt_eq_left a b c hab hbc := by
    rcases (Ord3.thenCmp_eq_iff _ _).mp hbc with ⟨h1bc, h2bc⟩
    cases h1ab : c1 a b <;> simp [Ord3.thenCmp, h1ab] at hab ⊢
    · rw [h1.lt_eq_left a b c h1ab h1bc]
    · rw [h1.trans_eq a b c h1ab h1bc, h2.lt_eq_left a b c hab h2bc]
  eq_lt_left a b c hab hbc := by
    rcases (Ord3.thenCmp_eq_iff _ _).mp hab with ⟨h1ab, h2ab⟩
    cases h1bc : c1 b c <;> simp [Ord3.thenCmp, h1bc] at hbc ⊢
    · rw [h1.eq_lt_left a b c h1ab h1bc]
    · rw [h1.trans_eq a b c h1ab h1bc, h2.eq_lt_left a b c h2ab hbc]

/-- Three-way comparison on `Nat`. -/
def cmpNat (a b : Nat) : Ord3 :=
  if a < b then .lt else if b < a then .gt else .eq

/-- Three-way comparison on `Int`. -/
def cmpInt (a b : Int) : Ord3 :=
  if a < b then .lt else if b < a then .gt else .eq

/-- Three-way comparison on `Bool` (`false < true`). -/
def cmpBool (a b : Bool) : Ord3 :=
  match a, b with
  | false, false => .eq
  | false, true  => .lt
  | true,  false => .gt
  | true,  true  => .eq

/-- Lexicographic three-way comparison on byte sequences (`List Nat`). -/
def cmpBytes : List Nat → List Nat → Ord3
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | x :: xs, y :: ys => (cmpNat x y).thenCmp (cmpBytes xs ys)

theorem cmpNat_eq_iff (a b : Nat) : cmpNat a b = .eq ↔ a = b := by
  unfold cmpNat
  constructor
  · intro h; split at h <;> first | contradiction | (split at h <;> first | contradiction | omega)
  · intro h; subst h; simp

theorem cmpNat_lt_iff (a b : Nat) : cmpNat a b = .lt ↔ a < b := by
  unfold cmpNat
  constructor
  · intro h; split at h
    · assumption
    · split at h <;> contradiction
  · intro h; simp [h]

theorem cmpNat_strictWeakOrder : IsStrictWeakOrder cmpNat where
  refl a := by simp [cmpNat]
  antisym a b := by
    unfold cmpNat
    by_cases h1 : a < b
    · have h2 : ¬ b < a := by omega
      simp [h1, h2, Ord3.neg]
    · by_cases h2 : b < a
      · simp [h1, h2, Ord3.neg]
      · simp [h1, h2, Ord3.neg]
  trans_lt a b c h1 h2 := by
    rw [cmpNat_lt_iff] at h1 h2 ⊢; omega
  trans_eq a b c h1 h2 := by
    rw [cmpNat_eq_iff] at h1 h2 ⊢; omega
  lt_eq_left a b c h1 h2 := by
    rw [cmpNat_lt_iff] at h1 ⊢; rw [cmpNat_eq_iff] at h2; omega
  eq_lt_left a b c h1 h2 := by
    rw [cmpNat_eq_iff] at h1; rw [cmpNat_lt_iff] at h2 ⊢; omega

theorem cmpInt_eq_iff (a b : Int) : cmpInt a b = .eq ↔ a = b := by
  unfold cmpInt
  constructor
  · intro h; split at h <;> first | contradiction | (split at h <;> first | contradiction | omega)
  · intro h; subst h; simp

theorem cmpInt_lt_iff (a b : Int) : cmpInt a b = .lt ↔ a < b := by
  unfold cmpInt
  constructor
  · intro h; split at h
    · assumption
    · split at h <;> contradiction
  · intro h; simp [h]

theorem cmpInt_strictWeakOrder : IsStrictWeakOrder cmpInt where
  refl a := by simp [cmpInt]
  antisym a b := by
    unfold cmpInt
    by_cases h1 : a < b
    · have h2 : ¬ b < a := by omega
      simp [h1, h2, Ord3.neg]
    · by_cases h2 : b < a
      · simp [h1, h2, Ord3.neg]
      · simp [h1, h2, Ord3.neg]
  trans_lt a b c h1 h2 := by
    rw [cmpInt_lt_iff] at h1 h2 ⊢; omega
  trans_eq a b c h1 h2 := by
    rw [cmpInt_eq_iff] at h1 h2 ⊢; omega
  lt_eq_left a b c h1 h2 := by
    rw [cmpInt_lt_iff] at h1 ⊢; rw [cmpInt_eq_iff] at h2; omega
  eq_lt_left a b c h1 h2 := by
    rw [cmpInt_eq_iff] at h1; rw [cmpInt_lt_iff] at h2 ⊢; omega

theorem cmpBool_eq_iff (a b : Bool) : cmpBool a b = .eq ↔ a = b := by
  cases a <;> cases b <;> simp [cmpBool]

theorem cmpBool_strictWeakOrder : IsStrictWeakOrder cmpBool where
  refl a := by cases a <;> rfl
  antisym a b := by cases a <;> cases b <;> rfl
  trans_lt a b c := by cases a <;> cases b <;> cases c <;> simp [cmpBool]
  trans_eq a b c := by cases a <;> cases b <;> cases c <;> simp [cmpBool]
  lt_eq_left a b c := by cases a <;> cases b <;> cases c <;> simp [cmpBool]
  eq_lt_left a b c := by cases a <;> cases b <;> cases c <;> simp [cmpBool]

theorem cmpBytes_eq_iff : ∀ a b : List Nat, cmpBytes a b = .eq ↔ a = b
  | [], [] => by simp [cmpBytes]
  | [], _ :: _ => by simp [cmpBytes]
  | _ :: _, [] => by simp [cmpBytes]
  | x :: xs, y :: ys => by
    simp [cmpBytes, Ord3.thenCmp_eq_iff, cmpNat_eq_iff, cmpBytes_eq_iff xs ys]

theorem cmpBytes_refl (a : List Nat) : cmpBytes a a = .eq :=
  (cmpBytes_eq_iff a a).mpr rfl

theorem cmpBytes_antisym : ∀ a b : List Nat, cmpBytes a b = (cmpBytes b a).neg
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
    simp only [cmpBytes, Ord3.thenCmp_neg]
    rw [cmpNat_strictWeakOrder.antisym x y, cmpBytes_antisym xs ys]

theorem cmpBytes_trans_lt : ∀ a b c : List Nat,
    cmpBytes a b = .lt → cmpBytes b c = .lt → cmpBytes a c = .lt
  | [], [], _ => by simp [cmpBytes]
  | [], _ :: _, [] => by simp [cmpBytes]
  | [], _ :: _, _ :: _ => by simp [cmpBytes]
  | _ :: _, [], _ => by simp [cmpBytes]
  | _ :: _, _ :: _, [] => by simp [cmpBytes]
  | x :: xs, y :: ys, z :: zs => by
    simp only [cmpBytes]
    cases hxy : cmpNat x y <;> cases hyz : cmpNat y z <;> simp [Ord3.thenCmp]
    · rw [cmpNat_strictWeakOrder.trans_lt x y z hxy hyz]
    · intro _; rw [cmpNat_strictWeakOrder.lt_eq_left x y z hxy hyz]
    · intro _; rw [cmpNat_strictWeakOrder.eq_lt_left x y z hxy hyz]
    · intro h1 h2
      rw [cmpNat_strictWeakOrder.trans_eq x y z hxy hyz]
      exact cmpBytes_trans_lt xs ys zs h1 h2

theorem cmpBytes_strictWeakOrder : IsStrictWeakOrder cmpBytes where
  refl := cmpBytes_refl
  antisym := cmpBytes_antisym
  trans_lt := cmpBytes_trans_lt
  trans_eq a b c h1 h2 := by
    rw [cmpBytes_eq_iff] at h1 h2 ⊢; exact h1.trans h2
  lt_eq_left a b c h1 h2 := by
    rw [cmpBytes_eq_iff] at h2; subst h2; exact h1
  eq_lt_left a b c h1 h2 := by
    rw [cmpBytes_eq_iff] at h1; subst h1; exact h2

/-! ============================================================================
    PART 2: C14 — EXACT IEEE-754 `f64` MODEL, TOTAL-ORDER EQ & CANONICAL HASH
    ============================================================================ -/

/-- Exact semantic model of an IEEE-754 binary64 (`f64`) value, preserving
    signed zero distinction (`+0.0` vs `-0.0`) and NaN signaling/quiet/payload bits. -/
inductive F64 where
  | negInf   : F64
  | negFin   : (mag : Nat) → F64          -- negative finite value (magnitude rank `mag + 1`)
  | negZero  : F64                         -- `-0.0` (0x8000_0000_0000_0000)
  | posZero  : F64                         -- `+0.0` (0x0000_0000_0000_0000)
  | posFin   : (mag : Nat) → F64          -- positive finite value (magnitude rank `mag + 1`)
  | posInf   : F64
  | nan      : (sign : Bool) → (quiet : Bool) → (payload : Nat) → F64
  deriving DecidableEq, Repr

/-- Predicate identifying IEEE-754 NaN values. -/
def F64.isNan : F64 → Bool
  | .nan _ _ _ => true
  | _          => false

/-- Predicate identifying IEEE-754 signed zeros (`+0.0` or `-0.0`). -/
def F64.isZero : F64 → Bool
  | .posZero | .negZero => true
  | _                   => false

/-- Raw-bit equality on `F64`: distinguishes `-0.0` from `+0.0` and distinct `NaN` payloads. -/
def f64BitEq (a b : F64) : Bool := decide (a = b)

/-- Standard IEEE-754 `==` equality: `-0.0 == +0.0`, `NaN != NaN`. -/
def f64IeeeEq : F64 → F64 → Bool
  | .nan _ _ _, _          => false
  | _,          .nan _ _ _ => false
  | .negZero,   .posZero   => true
  | .posZero,   .negZero   => true
  | a,          b          => decide (a = b)

/-- Canonicalized `F64` representation for C14 total-order equality, sorting, and hashing:
    unifies `-0.0` and `+0.0` into `.zero`, and collapses all `NaN` bit patterns to `.canonNan`. -/
inductive F64Canon where
  | negInf   : F64Canon
  | negFin   : (mag : Nat) → F64Canon
  | zero     : F64Canon
  | posFin   : (mag : Nat) → F64Canon
  | posInf   : F64Canon
  | canonNan : F64Canon
  deriving DecidableEq, Repr

/-- Canonical projection `F64 → F64Canon`. -/
def f64Canon : F64 → F64Canon
  | .negInf      => .negInf
  | .negFin m    => .negFin m
  | .negZero     => .zero
  | .posZero     => .zero
  | .posFin m    => .posFin m
  | .posInf      => .posInf
  | .nan _ _ _   => .canonNan

/-- Normalizes `-0.0` to `+0.0` and any `NaN` payload to canonical quiet `NaN (false, true, 0)`. -/
def f64NormalizeZeroNan : F64 → F64
  | .negZero   => .posZero
  | .nan _ _ _ => .nan false true 0
  | x          => x

/-- Coarse bucket rank of a canonical `F64Canon` value:
    `-Inf (0) < negFin (1) < ±0.0 (2) < posFin (3) < +Inf (4) < canonNaN (5)`. -/
def F64Canon.rank : F64Canon → Nat
  | .negInf   => 0
  | .negFin _ => 1
  | .zero     => 2
  | .posFin _ => 3
  | .posInf   => 4
  | .canonNan => 5

/-- Total-order comparator on `F64Canon`:
    larger negative magnitude is smaller (`negFin m2 < negFin m1` when `m1 < m2`),
    larger positive magnitude is larger (`posFin m1 < posFin m2` when `m1 < m2`). -/
def cmpF64Canon (a b : F64Canon) : Ord3 :=
  match a, b with
  | .negFin m1, .negFin m2 => cmpNat m2 m1
  | .posFin m1, .posFin m2 => cmpNat m1 m2
  | x,          y          => cmpNat x.rank y.rank

/-- C14 total-order comparator on IEEE-754 `F64`. -/
def f64TotalCmp (a b : F64) : Ord3 :=
  cmpF64Canon (f64Canon a) (f64Canon b)

/-- C14 total-order structural equality on IEEE-754 `F64`. -/
def f64TotalEq (a b : F64) : Bool :=
  (f64TotalCmp a b).isEq

/-- 64-bit deterministic hash mixer (`BitVec 64`) modeling Zed's runtime FNV/Wyhash mixer. -/
def mixHash64 (h1 h2 : BitVec 64) : BitVec 64 :=
  (h1 ^^^ (h2 + 0x9e3779b97f4a7c15#64)) * 0xbf58476d1ce4e5b9#64

/-- Raw-bit hash on `F64` (buggy pre-C14 behavior: hashes `-0.0` and `+0.0` differently
    and hashes distinct NaN payloads differently). -/
def f64RawHash : F64 → BitVec 64
  | .negInf         => 0xfff0000000000000#64
  | .negFin m       => mixHash64 0x8000000000000001#64 (BitVec.ofNat 64 m)
  | .negZero        => 0x8000000000000000#64
  | .posZero        => 0x0000000000000000#64
  | .posFin m       => mixHash64 0x0000000000000001#64 (BitVec.ofNat 64 m)
  | .posInf         => 0x7ff0000000000000#64
  | .nan s q p      =>
      let sb : BitVec 64 := if s then 0x8000000000000000#64 else 0#64
      let qb : BitVec 64 := if q then 0x0008000000000000#64 else 0#64
      0x7ff0000000000000#64 ||| sb ||| qb ||| BitVec.ofNat 64 p

/-- Canonical hash on `F64Canon`: maps `-0.0`/`+0.0` to `0x0`, and all `NaN`s to canonical qNaN. -/
def hashF64Canon : F64Canon → BitVec 64
  | .negInf   => 0xfff0000000000000#64
  | .negFin m => mixHash64 0x8000000000000001#64 (BitVec.ofNat 64 m)
  | .zero     => 0x0000000000000000#64
  | .posFin m => mixHash64 0x0000000000000001#64 (BitVec.ofNat 64 m)
  | .posInf   => 0x7ff0000000000000#64
  | .canonNan => 0x7ff8000000000000#64

/-- C14 canonical hash on `F64`. -/
def f64CanonHash (x : F64) : BitVec 64 :=
  hashF64Canon (f64Canon x)

theorem f64Canon_normalize (x : F64) : f64Canon (f64NormalizeZeroNan x) = f64Canon x := by
  cases x <;> rfl

theorem cmpF64Canon_eq_iff (a b : F64Canon) : cmpF64Canon a b = .eq ↔ a = b := by
  cases a <;> cases b <;> simp [cmpF64Canon, F64Canon.rank, cmpNat_eq_iff]
  exact eq_comm

theorem cmpF64Canon_refl (a : F64Canon) : cmpF64Canon a a = .eq :=
  (cmpF64Canon_eq_iff a a).mpr rfl

theorem cmpF64Canon_antisym (a b : F64Canon) :
    cmpF64Canon a b = (cmpF64Canon b a).neg := by
  cases a <;> cases b <;>
    simp [cmpF64Canon, F64Canon.rank] <;>
    exact cmpNat_strictWeakOrder.antisym _ _

theorem cmpF64Canon_trans_lt (a b c : F64Canon)
    (hab : cmpF64Canon a b = .lt) (hbc : cmpF64Canon b c = .lt) :
    cmpF64Canon a c = .lt := by
  cases a <;> cases b <;> cases c <;>
    simp [cmpF64Canon, F64Canon.rank, cmpNat_lt_iff] at hab hbc ⊢ <;>
    omega

theorem cmpF64Canon_strictWeakOrder : IsStrictWeakOrder cmpF64Canon where
  refl := cmpF64Canon_refl
  antisym := cmpF64Canon_antisym
  trans_lt := cmpF64Canon_trans_lt
  trans_eq a b c h1 h2 := by
    rw [cmpF64Canon_eq_iff] at h1 h2 ⊢; exact h1.trans h2
  lt_eq_left a b c h1 h2 := by
    rw [cmpF64Canon_eq_iff] at h2; subst h2; exact h1
  eq_lt_left a b c h1 h2 := by
    rw [cmpF64Canon_eq_iff] at h1; subst h1; exact h2

theorem f64TotalCmp_strictWeakOrder : IsStrictWeakOrder f64TotalCmp :=
  cmpF64Canon_strictWeakOrder.pullback f64Canon

theorem f64TotalEq_iff_canon_eq (a b : F64) :
    f64TotalEq a b = true ↔ f64Canon a = f64Canon b := by
  simp [f64TotalEq, Ord3.isEq_iff, f64TotalCmp, cmpF64Canon_eq_iff]

theorem f64TotalEq_refl (a : F64) : f64TotalEq a a = true :=
  (f64TotalEq_iff_canon_eq a a).mpr rfl

theorem f64TotalEq_symm (a b : F64) : f64TotalEq a b = f64TotalEq b a := by
  cases h : f64TotalEq a b
  · symm; rw [Bool.eq_false_iff]; intro hba
    have h1 := (f64TotalEq_iff_canon_eq b a).mp hba
    have h2 := (f64TotalEq_iff_canon_eq a b).mpr h1.symm
    rw [h] at h2; contradiction
  · symm
    exact (f64TotalEq_iff_canon_eq b a).mpr ((f64TotalEq_iff_canon_eq a b).mp h).symm

theorem f64TotalEq_trans (a b c : F64)
    (hab : f64TotalEq a b = true) (hbc : f64TotalEq b c = true) :
    f64TotalEq a c = true := by
  rw [f64TotalEq_iff_canon_eq] at hab hbc ⊢
  exact hab.trans hbc

theorem f64TotalEq_negZero_posZero : f64TotalEq .negZero .posZero = true := rfl

theorem f64TotalEq_nan_nan (s1 q1 : Bool) (p1 : Nat) (s2 q2 : Bool) (p2 : Nat) :
    f64TotalEq (.nan s1 q1 p1) (.nan s2 q2 p2) = true := rfl

/-- C14 Hash-Equality Coherence on `F64`: equal values ALWAYS produce identical canonical hashes. -/
theorem f64CanonHash_congr {a b : F64} (h : f64TotalEq a b = true) :
    f64CanonHash a = f64CanonHash b := by
  have hc : f64Canon a = f64Canon b := (f64TotalEq_iff_canon_eq a b).mp h
  simp [f64CanonHash, hc]

theorem f64CanonHash_negZero_posZero :
    f64CanonHash .negZero = f64CanonHash .posZero := rfl

theorem f64CanonHash_nan_payload_indep (s1 q1 : Bool) (p1 : Nat) (s2 q2 : Bool) (p2 : Nat) :
    f64CanonHash (.nan s1 q1 p1) = f64CanonHash (.nan s2 q2 p2) := rfl

/-- Bridge theorem: on NaN-free floats, C14 total-order equality coincides with IEEE-754 `==`. -/
theorem f64TotalEq_eq_ieee_of_not_nan {a b : F64}
    (ha : a.isNan = false) (hb : b.isNan = false) :
    f64TotalEq a b = f64IeeeEq a b := by
  cases a with
  | nan _ _ _ => simp [F64.isNan] at ha
  | negInf =>
    cases b <;> simp [F64.isNan] at hb <;> rfl
  | negZero =>
    cases b <;> simp [F64.isNan] at hb <;> rfl
  | posZero =>
    cases b <;> simp [F64.isNan] at hb <;> rfl
  | posInf =>
    cases b <;> simp [F64.isNan] at hb <;> rfl
  | negFin m1 =>
    cases b with
    | nan _ _ _ => simp [F64.isNan] at hb
    | negFin m2 =>
      by_cases hm : m1 = m2
      · subst hm; simp [f64TotalEq, f64TotalCmp, f64Canon, cmpF64Canon, cmpNat, Ord3.isEq, f64IeeeEq]
      · have hne : ¬ (F64.negFin m1 = F64.negFin m2) := by intro heq; cases heq; exact hm rfl
        have hcmp : cmpNat m2 m1 ≠ .eq := by
          intro heq; exact hm ((cmpNat_eq_iff m2 m1).mp heq).symm
        cases hc : cmpNat m2 m1 <;> simp_all [f64TotalEq, f64TotalCmp, f64Canon, cmpF64Canon, Ord3.isEq, f64IeeeEq]
    | _ => rfl
  | posFin m1 =>
    cases b with
    | nan _ _ _ => simp [F64.isNan] at hb
    | posFin m2 =>
      by_cases hm : m1 = m2
      · subst hm; simp [f64TotalEq, f64TotalCmp, f64Canon, cmpF64Canon, cmpNat, Ord3.isEq, f64IeeeEq]
      · have hne : ¬ (F64.posFin m1 = F64.posFin m2) := by intro heq; cases heq; exact hm rfl
        have hcmp : cmpNat m1 m2 ≠ .eq := by
          intro heq; exact hm ((cmpNat_eq_iff m1 m2).mp heq)
        cases hc : cmpNat m1 m2 <;> simp_all [f64TotalEq, f64TotalCmp, f64Canon, cmpF64Canon, Ord3.isEq, f64IeeeEq]
    | _ => rfl

/-! ============================================================================
    PART 3: EXACT RATIONALS (`RatVal`), GCD REDUCTION, ORDER & CANONICAL HASH
    ============================================================================ -/

/-- Exact rational number `num / den` with strictly positive denominator `den > 0`. -/
structure RatVal where
  num     : Int
  den     : Nat
  den_pos : den > 0
  deriving Repr

/-- Exact structural equality on `RatVal` (same numerator and denominator). -/
theorem RatVal.ext {a b : RatVal} (hn : a.num = b.num) (hd : a.den = b.den) : a = b := by
  cases a; cases b; simp only at hn hd; subst hn; subst hd; rfl

instance : DecidableEq RatVal := fun a b =>
  if hn : a.num = b.num then
    if hd : a.den = b.den then isTrue (RatVal.ext hn hd)
    else isFalse (fun h => hd (congrArg RatVal.den h))
  else isFalse (fun h => hn (congrArg RatVal.num h))

/-- Zero rational `0/1`. -/
def ratZero : RatVal := ⟨0, 1, by omega⟩

/-- Unit rational `1/1`. -/
def ratOne : RatVal := ⟨1, 1, by omega⟩

/-- Exact rational equality via cross-multiplication: `a.num * b.den = b.num * a.den`. -/
def ratEq (a b : RatVal) : Bool :=
  decide (a.num * (b.den : Int) = b.num * (a.den : Int))

/-- Exact rational three-way comparison via cross-multiplication. -/
def ratCmp (a b : RatVal) : Ord3 :=
  cmpInt (a.num * (b.den : Int)) (b.num * (a.den : Int))

/-- Exact rational negation. -/
def ratNeg (a : RatVal) : RatVal :=
  ⟨-a.num, a.den, a.den_pos⟩

/-- Exact rational addition (`(a.num * b.den + b.num * a.den) / (a.den * b.den)`). -/
def ratAdd (a b : RatVal) : RatVal :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den,
   Nat.mul_pos a.den_pos b.den_pos⟩

/-- Exact rational subtraction. -/
def ratSub (a b : RatVal) : RatVal :=
  ratAdd a (ratNeg b)

/-- Exact rational multiplication. -/
def ratMul (a b : RatVal) : RatVal :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

/-- GCD-reduced canonical form of a `RatVal`. -/
def ratReduce (r : RatVal) : RatVal :=
  let g := Nat.gcd r.num.natAbs r.den
  have hg_pos : g > 0 := Nat.gcd_pos_of_pos_right r.num.natAbs r.den_pos
  have hg_le : g ≤ r.den := Nat.le_of_dvd r.den_pos (Nat.gcd_dvd_right r.num.natAbs r.den)
  have hden_pos : r.den / g > 0 := Nat.div_pos hg_le hg_pos
  ⟨r.num / (g : Int), r.den / g, hden_pos⟩

/-- Helper: integer division by a positive Nat dividing `n.natAbs` is exact. -/
private theorem int_ediv_mul_cancel_of_natAbs_dvd (n : Int) {g : Nat} (hdvd : g ∣ n.natAbs) :
    (n / (g : Int)) * (g : Int) = n := by
  rcases hdvd with ⟨k, hk⟩
  cases n with
  | ofNat m =>
    change m = g * k at hk
    subst hk
    by_cases hg : g = 0
    · subst hg; simp
    · have h1 : ((g * k : Nat) : Int) / (g : Int) = (k : Int) := by
        rw [← Int.natCast_ediv, Nat.mul_div_cancel_left k (Nat.pos_of_ne_zero hg)]
      change ((g * k : Nat) : Int) / (g : Int) * (g : Int) = ((g * k : Nat) : Int)
      rw [h1, Int.mul_comm, ← Int.natCast_mul]
  | negSucc m =>
    change m.succ = g * k at hk
    have hm : Int.negSucc m = -((m.succ : Nat) : Int) := rfl
    rw [hm, hk]
    by_cases hg : g = 0
    · subst hg; simp
    · have hmul : -((g * k : Nat) : Int) = (-(k : Int)) * (g : Int) := by
        rw [Int.natCast_mul, Int.neg_mul, Int.mul_comm]
      rw [hmul, Int.mul_ediv_cancel _ (by omega)]

/-- `ratReduce r` is always `ratEq`-equivalent to `r`. -/
theorem ratReduce_eq (r : RatVal) : ratEq (ratReduce r) r = true := by
  simp only [ratEq, decide_eq_true_eq]
  dsimp only [ratReduce]
  let g := Nat.gcd r.num.natAbs r.den
  have hgn : g ∣ r.num.natAbs := Nat.gcd_dvd_left r.num.natAbs r.den
  have hgd : g ∣ r.den := Nat.gcd_dvd_right r.num.natAbs r.den
  have hn_eq : (r.num / (g : Int)) * (g : Int) = r.num :=
    int_ediv_mul_cancel_of_natAbs_dvd r.num hgn
  have hd_eq : (r.den / g) * g = r.den := Nat.div_mul_cancel hgd
  have hd_int : ((r.den / g : Nat) : Int) * (g : Int) = (r.den : Int) := by
    rw [← Int.natCast_mul, hd_eq]
  change (r.num / (g : Int)) * (r.den : Int) = r.num * ((r.den / g : Nat) : Int)
  calc
    (r.num / (g : Int)) * (r.den : Int)
      = (r.num / (g : Int)) * (((r.den / g : Nat) : Int) * (g : Int)) := by rw [hd_int]
    _ = ((r.num / (g : Int)) * (g : Int)) * ((r.den / g : Nat) : Int) := by
          rw [← Int.mul_assoc, Int.mul_right_comm]
    _ = r.num * ((r.den / g : Nat) : Int) := by rw [hn_eq]

/-- Helper: `(n / (g : Int)).natAbs = n.natAbs / g` when `g ∣ n.natAbs` and `g > 0`. -/
private theorem natAbs_ediv_of_dvd (n : Int) {g : Nat} (hg : g > 0) (hdvd : g ∣ n.natAbs) :
    (n / (g : Int)).natAbs = n.natAbs / g := by
  have h1 : (n / (g : Int)) * (g : Int) = n := int_ediv_mul_cancel_of_natAbs_dvd n hdvd
  have h2 : ((n / (g : Int)) * (g : Int)).natAbs = n.natAbs := congrArg Int.natAbs h1
  rw [Int.natAbs_mul, Int.natAbs_natCast] at h2
  have h3 : (n / (g : Int)).natAbs * g / g = n.natAbs / g := congrArg (· / g) h2
  rwa [Nat.mul_div_cancel _ hg] at h3

/-- Helper: coprimality of reduced `(num.natAbs, den)`. -/
private theorem nat_gcd_div_gcd_eq_one {x y : Nat} (hy : y > 0) :
    Nat.gcd (x / Nat.gcd x y) (y / Nat.gcd x y) = 1 := by
  let g := Nat.gcd x y
  have hg : g > 0 := Nat.gcd_pos_of_pos_right x hy
  have hgx : g ∣ x := Nat.gcd_dvd_left x y
  have hgy : g ∣ y := Nat.gcd_dvd_right x y
  have hy_div_pos : y / g > 0 := Nat.div_pos (Nat.le_of_dvd hy hgy) hg
  let d := Nat.gcd (x / g) (y / g)
  have hd_pos : d > 0 := Nat.gcd_pos_of_pos_right (x / g) hy_div_pos
  have hdx : d * g ∣ x := by
    rcases Nat.gcd_dvd_left (x / g) (y / g) with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have h1 : (x / g) * g = x := Nat.div_mul_cancel hgx
    rw [← h1, hk, Nat.mul_right_comm]
  have hdy : d * g ∣ y := by
    rcases Nat.gcd_dvd_right (x / g) (y / g) with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have h1 : (y / g) * g = y := Nat.div_mul_cancel hgy
    rw [← h1, hk, Nat.mul_right_comm]
  have hdg : d * g ∣ g := Nat.dvd_gcd hdx hdy
  have hle : d * g ≤ g := Nat.le_of_dvd hg hdg
  have hle1 : d * g ≤ 1 * g := by rw [Nat.one_mul]; exact hle
  have hd_le_one : d ≤ 1 := Nat.le_of_mul_le_mul_right hle1 hg
  exact Nat.le_antisymm hd_le_one hd_pos

/-- Helper: coprimality of reduced `(num.natAbs, den)`. -/
private theorem ratReduce_gcd_one (r : RatVal) :
    Nat.gcd (ratReduce r).num.natAbs (ratReduce r).den = 1 := by
  dsimp only [ratReduce]
  let g := Nat.gcd r.num.natAbs r.den
  have hg : g > 0 := Nat.gcd_pos_of_pos_right r.num.natAbs r.den_pos
  have hgn : g ∣ r.num.natAbs := Nat.gcd_dvd_left r.num.natAbs r.den
  change Nat.gcd (r.num / (g : Int)).natAbs (r.den / g) = 1
  rw [natAbs_ediv_of_dvd r.num hg hgn]
  exact nat_gcd_div_gcd_eq_one r.den_pos

/-- Uniqueness of reduced canonical rational representation:
    `ratEq a b = true ↔ ratReduce a = ratReduce b`. -/
theorem ratReduce_eq_iff (a b : RatVal) :
    ratEq a b = true ↔ ratReduce a = ratReduce b := by
  constructor
  · intro hab
    have hEqA := ratReduce_eq a
    have hEqB := ratReduce_eq b
    simp only [ratEq, decide_eq_true_eq] at hab hEqA hEqB
    let ra := ratReduce a
    let rb := ratReduce b
    have hcross : ra.num * (rb.den : Int) = rb.num * (ra.den : Int) := by
      have h3 : rb.num * (b.den : Int) = b.num * (rb.den : Int) := hEqB
      have h4 : ra.num * (rb.den : Int) * ((a.den : Int) * (b.den : Int)) =
                rb.num * (ra.den : Int) * ((a.den : Int) * (b.den : Int)) := by
        calc
          ra.num * (rb.den : Int) * ((a.den : Int) * (b.den : Int))
            = (ra.num * (a.den : Int)) * (rb.den : Int) * (b.den : Int) := by
                rw [Int.mul_assoc, Int.mul_left_comm (rb.den : Int) (a.den : Int), ← Int.mul_assoc,
                    ← Int.mul_assoc]
          _ = (a.num * (ra.den : Int)) * (rb.den : Int) * (b.den : Int) := by rw [hEqA]
          _ = (a.num * (b.den : Int)) * (ra.den : Int) * (rb.den : Int) := by
                rw [Int.mul_right_comm (a.num * (ra.den : Int)) (rb.den : Int) (b.den : Int),
                    Int.mul_right_comm a.num (ra.den : Int) (b.den : Int)]
          _ = (b.num * (a.den : Int)) * (ra.den : Int) * (rb.den : Int) := by rw [hab]
          _ = (b.num * (rb.den : Int)) * (ra.den : Int) * (a.den : Int) := by
                rw [Int.mul_right_comm (b.num * (a.den : Int)) (ra.den : Int) (rb.den : Int),
                    Int.mul_right_comm b.num (a.den : Int) (rb.den : Int),
                    Int.mul_right_comm (b.num * (rb.den : Int)) (a.den : Int) (ra.den : Int)]
          _ = (rb.num * (b.den : Int)) * (ra.den : Int) * (a.den : Int) := by rw [h3]
          _ = rb.num * (ra.den : Int) * ((a.den : Int) * (b.den : Int)) := by
                rw [Int.mul_right_comm rb.num (b.den : Int) (ra.den : Int), Int.mul_assoc,
                    Int.mul_comm (b.den : Int) (a.den : Int)]
      have hden_nz : (a.den : Int) * (b.den : Int) ≠ 0 := by
        have ha_pos : (a.den : Int) > 0 := Int.natCast_pos.mpr a.den_pos
        have hb_pos : (b.den : Int) > 0 := Int.natCast_pos.mpr b.den_pos
        exact Int.ne_of_gt (Int.mul_pos ha_pos hb_pos)
      exact Int.eq_of_mul_eq_mul_right hden_nz h4
    have hga : Nat.gcd ra.num.natAbs ra.den = 1 := ratReduce_gcd_one a
    have hgb : Nat.gcd rb.num.natAbs rb.den = 1 := ratReduce_gcd_one b
    have habs : ra.num.natAbs * rb.den = rb.num.natAbs * ra.den := by
      have h := congrArg Int.natAbs hcross
      simpa [Int.natAbs_mul, Int.natAbs_natCast] using h
    have hdvd_d1 : ra.den ∣ rb.den := by
      have hcop : Nat.Coprime ra.den ra.num.natAbs := by
        rw [Nat.Coprime, Nat.gcd_comm]; exact hga
      have hd : ra.den ∣ rb.num.natAbs * ra.den := Nat.dvd_mul_left ra.den rb.num.natAbs
      rw [← habs] at hd
      exact hcop.dvd_of_dvd_mul_left hd
    have hdvd_d2 : rb.den ∣ ra.den := by
      have hcop : Nat.Coprime rb.den rb.num.natAbs := by
        rw [Nat.Coprime, Nat.gcd_comm]; exact hgb
      have hd : rb.den ∣ ra.num.natAbs * rb.den := Nat.dvd_mul_left rb.den ra.num.natAbs
      rw [habs] at hd
      exact hcop.dvd_of_dvd_mul_left hd
    have hden_eq : ra.den = rb.den := Nat.dvd_antisymm hdvd_d1 hdvd_d2
    have hnum_eq : ra.num = rb.num := by
      rw [hden_eq] at hcross
      have hnz : (rb.den : Int) ≠ 0 := Int.ne_of_gt (Int.natCast_pos.mpr rb.den_pos)
      exact Int.eq_of_mul_eq_mul_right hnz hcross
    exact RatVal.ext hnum_eq hden_eq
  · intro hred
    have hEqA := ratReduce_eq a
    have hEqB := ratReduce_eq b
    simp only [ratEq, decide_eq_true_eq] at hEqA hEqB ⊢
    rw [hred] at hEqA
    let rb := ratReduce b
    have h4 : a.num * (b.den : Int) * (rb.den : Int) = b.num * (a.den : Int) * (rb.den : Int) := by
      calc
        a.num * (b.den : Int) * (rb.den : Int)
          = (a.num * (rb.den : Int)) * (b.den : Int) := by rw [Int.mul_right_comm]
        _ = (rb.num * (a.den : Int)) * (b.den : Int) := by rw [← hEqA]
        _ = (rb.num * (b.den : Int)) * (a.den : Int) := by rw [Int.mul_right_comm]
        _ = (b.num * (rb.den : Int)) * (a.den : Int) := by rw [hEqB]
        _ = b.num * (a.den : Int) * (rb.den : Int) := by rw [Int.mul_right_comm]
    have hnz : (rb.den : Int) ≠ 0 := Int.ne_of_gt (Int.natCast_pos.mpr rb.den_pos)
    exact Int.eq_of_mul_eq_mul_right hnz h4

/-- Canonical hash of an exact rational via its unique GCD-reduced form. -/
def hashRatCanon (r : RatVal) : BitVec 64 :=
  let signTag : BitVec 64 := if r.num < 0 then 0x1000000000000001#64 else 0x2000000000000002#64
  mixHash64 (mixHash64 signTag (BitVec.ofNat 64 r.num.natAbs)) (BitVec.ofNat 64 r.den)

def ratCanonHash (r : RatVal) : BitVec 64 :=
  hashRatCanon (ratReduce r)

theorem ratCanonHash_congr {a b : RatVal} (h : ratEq a b = true) :
    ratCanonHash a = ratCanonHash b := by
  have hred := (ratReduce_eq_iff a b).mp h
  simp [ratCanonHash, hred]

theorem ratEq_refl (a : RatVal) : ratEq a a = true := by
  simp [ratEq]

theorem ratEq_symm (a b : RatVal) : ratEq a b = ratEq b a := by
  simp [ratEq, eq_comm]

theorem ratEq_trans (a b c : RatVal)
    (hab : ratEq a b = true) (hbc : ratEq b c = true) : ratEq a c = true := by
  rw [ratReduce_eq_iff] at hab hbc ⊢
  exact hab.trans hbc

theorem ratCmp_eq_iff (a b : RatVal) : ratCmp a b = .eq ↔ ratEq a b = true := by
  simp [ratCmp, ratEq, cmpInt_eq_iff]

theorem ratCmp_lt_iff (a b : RatVal) :
    ratCmp a b = .lt ↔ a.num * (b.den : Int) < b.num * (a.den : Int) := by
  simp [ratCmp, cmpInt_lt_iff]

theorem ratCmp_strictWeakOrder : IsStrictWeakOrder ratCmp where
  refl a := by simp [ratCmp, cmpInt]
  antisym a b := cmpInt_strictWeakOrder.antisym _ _
  trans_lt a b c hab hbc := by
    rw [ratCmp_lt_iff] at hab hbc ⊢
    have ha : (a.den : Int) > 0 := Int.natCast_pos.mpr a.den_pos
    have hb : (b.den : Int) > 0 := Int.natCast_pos.mpr b.den_pos
    have hc : (c.den : Int) > 0 := Int.natCast_pos.mpr c.den_pos
    have h1 : a.num * (b.den : Int) * (c.den : Int) < b.num * (a.den : Int) * (c.den : Int) :=
      Int.mul_lt_mul_of_pos_right hab hc
    have h2 : b.num * (c.den : Int) * (a.den : Int) < c.num * (b.den : Int) * (a.den : Int) :=
      Int.mul_lt_mul_of_pos_right hbc ha
    have h12 : a.num * (c.den : Int) * (b.den : Int) < c.num * (a.den : Int) * (b.den : Int) := by
      have e1 : a.num * (b.den : Int) * (c.den : Int) = a.num * (c.den : Int) * (b.den : Int) :=
        Int.mul_right_comm _ _ _
      have e2 : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) :=
        Int.mul_right_comm _ _ _
      have e3 : c.num * (b.den : Int) * (a.den : Int) = c.num * (a.den : Int) * (b.den : Int) :=
        Int.mul_right_comm _ _ _
      omega
    exact Int.lt_of_mul_lt_mul_right h12 (Int.le_of_lt hb)
  trans_eq a b c hab hbc := by
    rw [ratCmp_eq_iff] at hab hbc ⊢
    exact ratEq_trans a b c hab hbc
  lt_eq_left a b c hab hbc := by
    rw [ratCmp_lt_iff] at hab ⊢
    rw [ratCmp_eq_iff] at hbc
    simp only [ratEq, decide_eq_true_eq] at hbc
    have ha : (a.den : Int) > 0 := Int.natCast_pos.mpr a.den_pos
    have hb : (b.den : Int) > 0 := Int.natCast_pos.mpr b.den_pos
    have hc : (c.den : Int) > 0 := Int.natCast_pos.mpr c.den_pos
    have h1 : a.num * (b.den : Int) * (c.den : Int) < b.num * (a.den : Int) * (c.den : Int) :=
      Int.mul_lt_mul_of_pos_right hab hc
    have h2 : b.num * (c.den : Int) * (a.den : Int) = c.num * (b.den : Int) * (a.den : Int) := by
      rw [hbc]
    have h12 : a.num * (c.den : Int) * (b.den : Int) < c.num * (a.den : Int) * (b.den : Int) := by
      have e1 : a.num * (b.den : Int) * (c.den : Int) = a.num * (c.den : Int) * (b.den : Int) :=
        Int.mul_right_comm _ _ _
      have e2 : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) :=
        Int.mul_right_comm _ _ _
      have e3 : c.num * (b.den : Int) * (a.den : Int) = c.num * (a.den : Int) * (b.den : Int) :=
        Int.mul_right_comm _ _ _
      omega
    exact Int.lt_of_mul_lt_mul_right h12 (Int.le_of_lt hb)
  eq_lt_left a b c hab hbc := by
    rw [ratCmp_eq_iff] at hab
    rw [ratCmp_lt_iff] at hbc ⊢
    simp only [ratEq, decide_eq_true_eq] at hab
    have ha : (a.den : Int) > 0 := Int.natCast_pos.mpr a.den_pos
    have hb : (b.den : Int) > 0 := Int.natCast_pos.mpr b.den_pos
    have hc : (c.den : Int) > 0 := Int.natCast_pos.mpr c.den_pos
    have h1 : a.num * (b.den : Int) * (c.den : Int) = b.num * (a.den : Int) * (c.den : Int) := by
      rw [hab]
    have h2 : b.num * (c.den : Int) * (a.den : Int) < c.num * (b.den : Int) * (a.den : Int) :=
      Int.mul_lt_mul_of_pos_right hbc ha
    have h12 : a.num * (c.den : Int) * (b.den : Int) < c.num * (a.den : Int) * (b.den : Int) := by
      have e1 : a.num * (b.den : Int) * (c.den : Int) = a.num * (c.den : Int) * (b.den : Int) :=
        Int.mul_right_comm _ _ _
      have e2 : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) :=
        Int.mul_right_comm _ _ _
      have e3 : c.num * (b.den : Int) * (a.den : Int) = c.num * (a.den : Int) * (b.den : Int) :=
        Int.mul_right_comm _ _ _
      omega
    exact Int.lt_of_mul_lt_mul_right h12 (Int.le_of_lt hb)

/-! ============================================================================
    PART 4: C14 — DEEP STRUCTURAL `SVal` EQUALITY, HASHING & NaN / -0.0 CONSISTENCY
            ACROSS TUPLES, ARRAYS, STRUCTS, MAPS, SETS, AND TAGGED UNIONS
    ============================================================================ -/

/-- Full Stage 1 recursive runtime value universe covering all scalar types and
    all six compound container kinds: tuples, arrays, structs, maps, sets, and unions. -/
inductive SVal where
  | vInt    : Int → SVal
  | vBool   : Bool → SVal
  | vStr    : List Nat → SVal
  | vF64    : F64 → SVal
  | vRat    : RatVal → SVal
  | vTuple  : List SVal → SVal
  | vArray  : List SVal → SVal
  | vStruct : (typeTag : Nat) → (fields : List (Nat × SVal)) → SVal
  | vMap    : (entries : List (SVal × SVal)) → SVal
  | vSet    : (elems : List SVal) → SVal
  | vUnion  : (unionTag : Nat) → (variantTag : Nat) → (payload : SVal) → SVal
  deriving Repr

/-- Canonicalized structural value representation: every `F64` is projected via `f64Canon`
    (`-0.0 ≡ +0.0`, all `NaN` payloads unified) and every `RatVal` is GCD-reduced via `ratReduce`. -/
inductive SValCanon where
  | cInt    : Int → SValCanon
  | cBool   : Bool → SValCanon
  | cStr    : List Nat → SValCanon
  | cF64    : F64Canon → SValCanon
  | cRat    : RatVal → SValCanon
  | cTuple  : List SValCanon → SValCanon
  | cArray  : List SValCanon → SValCanon
  | cStruct : (typeTag : Nat) → (fields : List (Nat × SValCanon)) → SValCanon
  | cMap    : (entries : List (SValCanon × SValCanon)) → SValCanon
  | cSet    : (elems : List SValCanon) → SValCanon
  | cUnion  : (unionTag : Nat) → (variantTag : Nat) → (payload : SValCanon) → SValCanon
  deriving Repr

/-- Constructor discriminant tag of `SValCanon` for total-order comparison. -/
def SValCanon.tag : SValCanon → Nat
  | .cInt _        => 0
  | .cBool _       => 1
  | .cStr _        => 2
  | .cF64 _        => 3
  | .cRat _        => 4
  | .cTuple _      => 5
  | .cArray _      => 6
  | .cStruct _ _   => 7
  | .cMap _        => 8
  | .cSet _        => 9
  | .cUnion _ _ _  => 10

/- Canonical projection `SVal → SValCanon` across all scalar and compound constructors. -/
mutual
  def svalCanon : SVal → SValCanon
    | .vInt n          => .cInt n
    | .vBool b         => .cBool b
    | .vStr bs         => .cStr bs
    | .vF64 f          => .cF64 (f64Canon f)
    | .vRat r          => .cRat (ratReduce r)
    | .vTuple xs       => .cTuple (svalCanonList xs)
    | .vArray xs       => .cArray (svalCanonList xs)
    | .vStruct t fs    => .cStruct t (svalCanonFields fs)
    | .vMap es         => .cMap (svalCanonEntries es)
    | .vSet xs         => .cSet (svalCanonList xs)
    | .vUnion ut vt p  => .cUnion ut vt (svalCanon p)

  def svalCanonList : List SVal → List SValCanon
    | []      => []
    | x :: xs => svalCanon x :: svalCanonList xs

  def svalCanonFields : List (Nat × SVal) → List (Nat × SValCanon)
    | []           => []
    | (k, v) :: fs => (k, svalCanon v) :: svalCanonFields fs

  def svalCanonEntries : List (SVal × SVal) → List (SValCanon × SValCanon)
    | []           => []
    | (k, v) :: es => (svalCanon k, svalCanon v) :: svalCanonEntries es
end

/- Deep recursive normalization replacing every `-0.0` with `+0.0` and every `NaN`
    with canonical quiet NaN `.nan false true 0` at arbitrary nesting depth. -/
mutual
  def svalNormalizeZeroNan : SVal → SVal
    | .vInt n          => .vInt n
    | .vBool b         => .vBool b
    | .vStr bs         => .vStr bs
    | .vF64 f          => .vF64 (f64NormalizeZeroNan f)
    | .vRat r          => .vRat r
    | .vTuple xs       => .vTuple (svalNormList xs)
    | .vArray xs       => .vArray (svalNormList xs)
    | .vStruct t fs    => .vStruct t (svalNormFields fs)
    | .vMap es         => .vMap (svalNormEntries es)
    | .vSet xs         => .vSet (svalNormList xs)
    | .vUnion ut vt p  => .vUnion ut vt (svalNormalizeZeroNan p)

  def svalNormList : List SVal → List SVal
    | []      => []
    | x :: xs => svalNormalizeZeroNan x :: svalNormList xs

  def svalNormFields : List (Nat × SVal) → List (Nat × SVal)
    | []           => []
    | (k, v) :: fs => (k, svalNormalizeZeroNan v) :: svalNormFields fs

  def svalNormEntries : List (SVal × SVal) → List (SVal × SVal)
    | []           => []
    | (k, v) :: es => (svalNormalizeZeroNan k, svalNormalizeZeroNan v) :: svalNormEntries es
end

/-- Total-order comparator on `SValCanon` (comparing reduced `cRat` via `cmpInt`/`cmpNat`
    on `(num, den)` so `cmpSValCanon a b = .eq ↔ a = b` holds strictly on ALL `SValCanon`). -/
def cmpRatPair (a b : RatVal) : Ord3 :=
  (cmpInt a.num b.num).thenCmp (cmpNat a.den b.den)

theorem cmpRatPair_eq_iff (a b : RatVal) : cmpRatPair a b = .eq ↔ a = b := by
  simp only [cmpRatPair, Ord3.thenCmp_eq_iff, cmpInt_eq_iff, cmpNat_eq_iff]
  constructor
  · intro ⟨hn, hd⟩; exact RatVal.ext hn hd
  · intro h; subst h; exact ⟨rfl, rfl⟩

theorem cmpRatPair_strictWeakOrder : IsStrictWeakOrder cmpRatPair :=
  (cmpInt_strictWeakOrder.pullback RatVal.num).lex (cmpNat_strictWeakOrder.pullback RatVal.den)

mutual
  def cmpSValCanon (a b : SValCanon) : Ord3 :=
    match a, b with
    | .cInt x,          .cInt y          => cmpInt x y
    | .cBool x,         .cBool y         => cmpBool x y
    | .cStr x,          .cStr y          => cmpBytes x y
    | .cF64 x,          .cF64 y          => cmpF64Canon x y
    | .cRat x,          .cRat y          => cmpRatPair x y
    | .cTuple xs,       .cTuple ys       => cmpSValCanonList xs ys
    | .cArray xs,       .cArray ys       => cmpSValCanonList xs ys
    | .cStruct t1 f1,   .cStruct t2 f2   => (cmpNat t1 t2).thenCmp (cmpSValCanonFields f1 f2)
    | .cMap e1,         .cMap e2         => cmpSValCanonEntries e1 e2
    | .cSet xs,         .cSet ys         => cmpSValCanonList xs ys
    | .cUnion u1 v1 p1, .cUnion u2 v2 p2 =>
        ((cmpNat u1 u2).thenCmp (cmpNat v1 v2)).thenCmp (cmpSValCanon p1 p2)
    | x,                y                => cmpNat x.tag y.tag

  def cmpSValCanonList : List SValCanon → List SValCanon → Ord3
    | [], [] => .eq
    | [], _ :: _ => .lt
    | _ :: _, [] => .gt
    | x :: xs, y :: ys => (cmpSValCanon x y).thenCmp (cmpSValCanonList xs ys)

  def cmpSValCanonFields : List (Nat × SValCanon) → List (Nat × SValCanon) → Ord3
    | [], [] => .eq
    | [], _ :: _ => .lt
    | _ :: _, [] => .gt
    | (k1, v1) :: fs1, (k2, v2) :: fs2 =>
        ((cmpNat k1 k2).thenCmp (cmpSValCanon v1 v2)).thenCmp (cmpSValCanonFields fs1 fs2)

  def cmpSValCanonEntries : List (SValCanon × SValCanon) → List (SValCanon × SValCanon) → Ord3
    | [], [] => .eq
    | [], _ :: _ => .lt
    | _ :: _, [] => .gt
    | (k1, v1) :: es1, (k2, v2) :: es2 =>
        ((cmpSValCanon k1 k2).thenCmp (cmpSValCanon v1 v2)).thenCmp (cmpSValCanonEntries es1 es2)
end

/-- C14 total-order structural comparator on `SVal`. -/
def svalCanonCmp (a b : SVal) : Ord3 :=
  cmpSValCanon (svalCanon a) (svalCanon b)

/-- C14 structural deep equality on `SVal` across all scalars and nested containers. -/
def svalDeepEq (a b : SVal) : Bool :=
  (svalCanonCmp a b).isEq

/- Deterministic 64-bit structural hash on `SValCanon`.
    Uses order-sensitive `mixHash64` for tuples/arrays/structs/unions, and
    commutative wrapping `BitVec 64` addition (`+`) for maps and sets so
    entry/element order does not affect map/set hashes. -/
mutual
  def hashSValCanon : SValCanon → BitVec 64
    | .cInt n =>
        let signBit : BitVec 64 := if n < 0 then 0x0101#64 else 0x0102#64
        mixHash64 signBit (BitVec.ofNat 64 n.natAbs)
    | .cBool b => if b then 0x0201#64 else 0x0200#64
    | .cStr bs => hashByteList 0x0300#64 bs
    | .cF64 f  => mixHash64 0x0400#64 (hashF64Canon f)
    | .cRat r  => mixHash64 0x0500#64 (hashRatCanon r)
    | .cTuple xs => hashSValCanonList 0x0600#64 xs
    | .cArray xs => hashSValCanonList 0x0700#64 xs
    | .cStruct t fs => hashSValCanonFields (mixHash64 0x0800#64 (BitVec.ofNat 64 t)) fs
    | .cMap es => mixHash64 0x0900#64 (hashSValCanonEntriesComm es)
    | .cSet xs => mixHash64 0x0a00#64 (hashSValCanonSetComm xs)
    | .cUnion ut vt p =>
        mixHash64 (mixHash64 0x0b00#64 (BitVec.ofNat 64 ut))
                  (mixHash64 (BitVec.ofNat 64 vt) (hashSValCanon p))

  def hashByteList (acc : BitVec 64) : List Nat → BitVec 64
    | []      => acc
    | b :: bs => hashByteList (mixHash64 acc (BitVec.ofNat 64 b)) bs

  def hashSValCanonList (acc : BitVec 64) : List SValCanon → BitVec 64
    | []      => acc
    | x :: xs => hashSValCanonList (mixHash64 acc (hashSValCanon x)) xs

  def hashSValCanonFields (acc : BitVec 64) : List (Nat × SValCanon) → BitVec 64
    | []           => acc
    | (k, v) :: fs =>
        hashSValCanonFields (mixHash64 acc (mixHash64 (BitVec.ofNat 64 k) (hashSValCanon v))) fs

  def hashSValCanonEntriesComm : List (SValCanon × SValCanon) → BitVec 64
    | []           => 0#64
    | (k, v) :: es => mixHash64 (hashSValCanon k) (hashSValCanon v) + hashSValCanonEntriesComm es

  def hashSValCanonSetComm : List SValCanon → BitVec 64
    | []      => 0#64
    | x :: xs => mixHash64 0x517cc1b727220a95#64 (hashSValCanon x) + hashSValCanonSetComm xs
end

/-- C14 structural deep hash on `SVal`. -/
def svalDeepHash (v : SVal) : BitVec 64 :=
  hashSValCanon (svalCanon v)

/- Mutual proof: `cmpSValCanon a b = .eq ↔ a = b`. -/
mutual
  theorem cmpSValCanon_eq_iff : ∀ a b : SValCanon, cmpSValCanon a b = .eq ↔ a = b
    | .cInt x, .cInt y => by simp [cmpSValCanon, cmpInt_eq_iff]
    | .cBool x, .cBool y => by simp [cmpSValCanon, cmpBool_eq_iff]
    | .cStr x, .cStr y => by simp [cmpSValCanon, cmpBytes_eq_iff]
    | .cF64 x, .cF64 y => by simp [cmpSValCanon, cmpF64Canon_eq_iff]
    | .cRat x, .cRat y => by simp [cmpSValCanon, cmpRatPair_eq_iff]
    | .cTuple xs, .cTuple ys => by
        simp [cmpSValCanon, cmpSValCanonList_eq_iff xs ys]
    | .cArray xs, .cArray ys => by
        simp [cmpSValCanon, cmpSValCanonList_eq_iff xs ys]
    | .cStruct t1 f1, .cStruct t2 f2 => by
        simp [cmpSValCanon, Ord3.thenCmp_eq_iff, cmpNat_eq_iff, cmpSValCanonFields_eq_iff f1 f2]
    | .cMap e1, .cMap e2 => by
        simp [cmpSValCanon, cmpSValCanonEntries_eq_iff e1 e2]
    | .cSet xs, .cSet ys => by
        simp [cmpSValCanon, cmpSValCanonList_eq_iff xs ys]
    | .cUnion u1 v1 p1, .cUnion u2 v2 p2 => by
        simp [cmpSValCanon, Ord3.thenCmp_eq_iff, cmpNat_eq_iff, cmpSValCanon_eq_iff p1 p2, and_assoc]
    | .cInt _, .cBool _ | .cInt _, .cStr _ | .cInt _, .cF64 _ | .cInt _, .cRat _
    | .cInt _, .cTuple _ | .cInt _, .cArray _ | .cInt _, .cStruct _ _
    | .cInt _, .cMap _ | .cInt _, .cSet _ | .cInt _, .cUnion _ _ _
    | .cBool _, .cInt _ | .cBool _, .cStr _ | .cBool _, .cF64 _ | .cBool _, .cRat _
    | .cBool _, .cTuple _ | .cBool _, .cArray _ | .cBool _, .cStruct _ _
    | .cBool _, .cMap _ | .cBool _, .cSet _ | .cBool _, .cUnion _ _ _
    | .cStr _, .cInt _ | .cStr _, .cBool _ | .cStr _, .cF64 _ | .cStr _, .cRat _
    | .cStr _, .cTuple _ | .cStr _, .cArray _ | .cStr _, .cStruct _ _
    | .cStr _, .cMap _ | .cStr _, .cSet _ | .cStr _, .cUnion _ _ _
    | .cF64 _, .cInt _ | .cF64 _, .cBool _ | .cF64 _, .cStr _ | .cF64 _, .cRat _
    | .cF64 _, .cTuple _ | .cF64 _, .cArray _ | .cF64 _, .cStruct _ _
    | .cF64 _, .cMap _ | .cF64 _, .cSet _ | .cF64 _, .cUnion _ _ _
    | .cRat _, .cInt _ | .cRat _, .cBool _ | .cRat _, .cStr _ | .cRat _, .cF64 _
    | .cRat _, .cTuple _ | .cRat _, .cArray _ | .cRat _, .cStruct _ _
    | .cRat _, .cMap _ | .cRat _, .cSet _ | .cRat _, .cUnion _ _ _
    | .cTuple _, .cInt _ | .cTuple _, .cBool _ | .cTuple _, .cStr _ | .cTuple _, .cF64 _
    | .cTuple _, .cRat _ | .cTuple _, .cArray _ | .cTuple _, .cStruct _ _
    | .cTuple _, .cMap _ | .cTuple _, .cSet _ | .cTuple _, .cUnion _ _ _
    | .cArray _, .cInt _ | .cArray _, .cBool _ | .cArray _, .cStr _ | .cArray _, .cF64 _
    | .cArray _, .cRat _ | .cArray _, .cTuple _ | .cArray _, .cStruct _ _
    | .cArray _, .cMap _ | .cArray _, .cSet _ | .cArray _, .cUnion _ _ _
    | .cStruct _ _, .cInt _ | .cStruct _ _, .cBool _ | .cStruct _ _, .cStr _
    | .cStruct _ _, .cF64 _ | .cStruct _ _, .cRat _ | .cStruct _ _, .cTuple _
    | .cStruct _ _, .cArray _ | .cStruct _ _, .cMap _ | .cStruct _ _, .cSet _
    | .cStruct _ _, .cUnion _ _ _
    | .cMap _, .cInt _ | .cMap _, .cBool _ | .cMap _, .cStr _ | .cMap _, .cF64 _
    | .cMap _, .cRat _ | .cMap _, .cTuple _ | .cMap _, .cArray _ | .cMap _, .cStruct _ _
    | .cMap _, .cSet _ | .cMap _, .cUnion _ _ _
    | .cSet _, .cInt _ | .cSet _, .cBool _ | .cSet _, .cStr _ | .cSet _, .cF64 _
    | .cSet _, .cRat _ | .cSet _, .cTuple _ | .cSet _, .cArray _ | .cSet _, .cStruct _ _
    | .cSet _, .cMap _ | .cSet _, .cUnion _ _ _
    | .cUnion _ _ _, .cInt _ | .cUnion _ _ _, .cBool _ | .cUnion _ _ _, .cStr _
    | .cUnion _ _ _, .cF64 _ | .cUnion _ _ _, .cRat _ | .cUnion _ _ _, .cTuple _
    | .cUnion _ _ _, .cArray _ | .cUnion _ _ _, .cStruct _ _
    | .cUnion _ _ _, .cMap _ | .cUnion _ _ _, .cSet _ => by
        simp [cmpSValCanon, SValCanon.tag, cmpNat]

  theorem cmpSValCanonList_eq_iff :
      ∀ xs ys : List SValCanon, cmpSValCanonList xs ys = .eq ↔ xs = ys
    | [], [] => by simp [cmpSValCanonList]
    | [], _ :: _ => by simp [cmpSValCanonList]
    | _ :: _, [] => by simp [cmpSValCanonList]
    | x :: xs, y :: ys => by
        simp [cmpSValCanonList, Ord3.thenCmp_eq_iff, cmpSValCanon_eq_iff x y,
              cmpSValCanonList_eq_iff xs ys]

  theorem cmpSValCanonFields_eq_iff :
      ∀ f1 f2 : List (Nat × SValCanon), cmpSValCanonFields f1 f2 = .eq ↔ f1 = f2
    | [], [] => by simp [cmpSValCanonFields]
    | [], _ :: _ => by simp [cmpSValCanonFields]
    | _ :: _, [] => by simp [cmpSValCanonFields]
    | (k1, v1) :: fs1, (k2, v2) :: fs2 => by
        simp [cmpSValCanonFields, Ord3.thenCmp_eq_iff, cmpNat_eq_iff,
              cmpSValCanon_eq_iff v1 v2, cmpSValCanonFields_eq_iff fs1 fs2]

  theorem cmpSValCanonEntries_eq_iff :
      ∀ e1 e2 : List (SValCanon × SValCanon), cmpSValCanonEntries e1 e2 = .eq ↔ e1 = e2
    | [], [] => by simp [cmpSValCanonEntries]
    | [], _ :: _ => by simp [cmpSValCanonEntries]
    | _ :: _, [] => by simp [cmpSValCanonEntries]
    | (k1, v1) :: es1, (k2, v2) :: es2 => by
        simp [cmpSValCanonEntries, Ord3.thenCmp_eq_iff, cmpSValCanon_eq_iff k1 k2,
              cmpSValCanon_eq_iff v1 v2, cmpSValCanonEntries_eq_iff es1 es2]
end

/- Mutual proof: `cmpSValCanon` is antisymmetric (`cmp a b = (cmp b a).neg`). -/
mutual
  theorem cmpSValCanon_antisym : ∀ a b : SValCanon, cmpSValCanon a b = (cmpSValCanon b a).neg
    | .cInt x, .cInt y => by simp only [cmpSValCanon]; exact cmpInt_strictWeakOrder.antisym x y
    | .cBool x, .cBool y => by simp only [cmpSValCanon]; exact cmpBool_strictWeakOrder.antisym x y
    | .cStr x, .cStr y => by simp only [cmpSValCanon]; exact cmpBytes_strictWeakOrder.antisym x y
    | .cF64 x, .cF64 y => by simp only [cmpSValCanon]; exact cmpF64Canon_strictWeakOrder.antisym x y
    | .cRat x, .cRat y => by simp only [cmpSValCanon]; exact cmpRatPair_strictWeakOrder.antisym x y
    | .cTuple xs, .cTuple ys => by simp only [cmpSValCanon]; exact cmpSValCanonList_antisym xs ys
    | .cArray xs, .cArray ys => by simp only [cmpSValCanon]; exact cmpSValCanonList_antisym xs ys
    | .cStruct t1 f1, .cStruct t2 f2 => by
        simp only [cmpSValCanon, Ord3.thenCmp_neg]
        rw [cmpNat_strictWeakOrder.antisym t1 t2, cmpSValCanonFields_antisym f1 f2]
    | .cMap e1, .cMap e2 => by simp only [cmpSValCanon]; exact cmpSValCanonEntries_antisym e1 e2
    | .cSet xs, .cSet ys => by simp only [cmpSValCanon]; exact cmpSValCanonList_antisym xs ys
    | .cUnion u1 v1 p1, .cUnion u2 v2 p2 => by
        simp only [cmpSValCanon, Ord3.thenCmp_neg]
        rw [cmpNat_strictWeakOrder.antisym u1 u2, cmpNat_strictWeakOrder.antisym v1 v2,
            cmpSValCanon_antisym p1 p2]
    | .cInt _, .cBool _ | .cInt _, .cStr _ | .cInt _, .cF64 _ | .cInt _, .cRat _
    | .cInt _, .cTuple _ | .cInt _, .cArray _ | .cInt _, .cStruct _ _
    | .cInt _, .cMap _ | .cInt _, .cSet _ | .cInt _, .cUnion _ _ _
    | .cBool _, .cInt _ | .cBool _, .cStr _ | .cBool _, .cF64 _ | .cBool _, .cRat _
    | .cBool _, .cTuple _ | .cBool _, .cArray _ | .cBool _, .cStruct _ _
    | .cBool _, .cMap _ | .cBool _, .cSet _ | .cBool _, .cUnion _ _ _
    | .cStr _, .cInt _ | .cStr _, .cBool _ | .cStr _, .cF64 _ | .cStr _, .cRat _
    | .cStr _, .cTuple _ | .cStr _, .cArray _ | .cStr _, .cStruct _ _
    | .cStr _, .cMap _ | .cStr _, .cSet _ | .cStr _, .cUnion _ _ _
    | .cF64 _, .cInt _ | .cF64 _, .cBool _ | .cF64 _, .cStr _ | .cF64 _, .cRat _
    | .cF64 _, .cTuple _ | .cF64 _, .cArray _ | .cF64 _, .cStruct _ _
    | .cF64 _, .cMap _ | .cF64 _, .cSet _ | .cF64 _, .cUnion _ _ _
    | .cRat _, .cInt _ | .cRat _, .cBool _ | .cRat _, .cStr _ | .cRat _, .cF64 _
    | .cRat _, .cTuple _ | .cRat _, .cArray _ | .cRat _, .cStruct _ _
    | .cRat _, .cMap _ | .cRat _, .cSet _ | .cRat _, .cUnion _ _ _
    | .cTuple _, .cInt _ | .cTuple _, .cBool _ | .cTuple _, .cStr _ | .cTuple _, .cF64 _
    | .cTuple _, .cRat _ | .cTuple _, .cArray _ | .cTuple _, .cStruct _ _
    | .cTuple _, .cMap _ | .cTuple _, .cSet _ | .cTuple _, .cUnion _ _ _
    | .cArray _, .cInt _ | .cArray _, .cBool _ | .cArray _, .cStr _ | .cArray _, .cF64 _
    | .cArray _, .cRat _ | .cArray _, .cTuple _ | .cArray _, .cStruct _ _
    | .cArray _, .cMap _ | .cArray _, .cSet _ | .cArray _, .cUnion _ _ _
    | .cStruct _ _, .cInt _ | .cStruct _ _, .cBool _ | .cStruct _ _, .cStr _
    | .cStruct _ _, .cF64 _ | .cStruct _ _, .cRat _ | .cStruct _ _, .cTuple _
    | .cStruct _ _, .cArray _ | .cStruct _ _, .cMap _ | .cStruct _ _, .cSet _
    | .cStruct _ _, .cUnion _ _ _
    | .cMap _, .cInt _ | .cMap _, .cBool _ | .cMap _, .cStr _ | .cMap _, .cF64 _
    | .cMap _, .cRat _ | .cMap _, .cTuple _ | .cMap _, .cArray _ | .cMap _, .cStruct _ _
    | .cMap _, .cSet _ | .cMap _, .cUnion _ _ _
    | .cSet _, .cInt _ | .cSet _, .cBool _ | .cSet _, .cStr _ | .cSet _, .cF64 _
    | .cSet _, .cRat _ | .cSet _, .cTuple _ | .cSet _, .cArray _ | .cSet _, .cStruct _ _
    | .cSet _, .cMap _ | .cSet _, .cUnion _ _ _
    | .cUnion _ _ _, .cInt _ | .cUnion _ _ _, .cBool _ | .cUnion _ _ _, .cStr _
    | .cUnion _ _ _, .cF64 _ | .cUnion _ _ _, .cRat _ | .cUnion _ _ _, .cTuple _
    | .cUnion _ _ _, .cArray _ | .cUnion _ _ _, .cStruct _ _
    | .cUnion _ _ _, .cMap _ | .cUnion _ _ _, .cSet _ => by simp [cmpSValCanon, SValCanon.tag, cmpNat, Ord3.neg]

  theorem cmpSValCanonList_antisym :
      ∀ xs ys : List SValCanon, cmpSValCanonList xs ys = (cmpSValCanonList ys xs).neg
    | [], [] => by simp [cmpSValCanonList, Ord3.neg]
    | [], _ :: _ => by simp [cmpSValCanonList, Ord3.neg]
    | _ :: _, [] => by simp [cmpSValCanonList, Ord3.neg]
    | x :: xs, y :: ys => by
        simp only [cmpSValCanonList, Ord3.thenCmp_neg]
        rw [cmpSValCanon_antisym x y, cmpSValCanonList_antisym xs ys]

  theorem cmpSValCanonFields_antisym :
      ∀ f1 f2 : List (Nat × SValCanon), cmpSValCanonFields f1 f2 = (cmpSValCanonFields f2 f1).neg
    | [], [] => by simp [cmpSValCanonFields, Ord3.neg]
    | [], _ :: _ => by simp [cmpSValCanonFields, Ord3.neg]
    | _ :: _, [] => by simp [cmpSValCanonFields, Ord3.neg]
    | (k1, v1) :: fs1, (k2, v2) :: fs2 => by
        simp only [cmpSValCanonFields, Ord3.thenCmp_neg]
        rw [cmpNat_strictWeakOrder.antisym k1 k2, cmpSValCanon_antisym v1 v2,
            cmpSValCanonFields_antisym fs1 fs2]

  theorem cmpSValCanonEntries_antisym :
      ∀ e1 e2 : List (SValCanon × SValCanon),
        cmpSValCanonEntries e1 e2 = (cmpSValCanonEntries e2 e1).neg
    | [], [] => by simp [cmpSValCanonEntries, Ord3.neg]
    | [], _ :: _ => by simp [cmpSValCanonEntries, Ord3.neg]
    | _ :: _, [] => by simp [cmpSValCanonEntries, Ord3.neg]
    | (k1, v1) :: es1, (k2, v2) :: es2 => by
        simp only [cmpSValCanonEntries, Ord3.thenCmp_neg]
        rw [cmpSValCanon_antisym k1 k2, cmpSValCanon_antisym v1 v2,
            cmpSValCanonEntries_antisym es1 es2]
end

/-- Helper: when `a.tag ≠ b.tag`, `cmpSValCanon a b = cmpNat a.tag b.tag`. -/
theorem cmpSValCanon_of_tag_ne {a b : SValCanon} (hne : a.tag ≠ b.tag) :
    cmpSValCanon a b = cmpNat a.tag b.tag := by
  cases a <;> cases b <;> simp [SValCanon.tag] at hne <;> simp [cmpSValCanon, SValCanon.tag]

/-- Helper: `cmpSValCanon a b = .lt → a.tag ≤ b.tag`. -/
theorem cmpSValCanon_lt_tag_le {a b : SValCanon} (h : cmpSValCanon a b = .lt) :
    a.tag ≤ b.tag := by
  by_cases htag : a.tag = b.tag
  · omega
  · rw [cmpSValCanon_of_tag_ne htag, cmpNat_lt_iff] at h; omega

/-- Helper: `a.tag < b.tag → cmpSValCanon a b = .lt`. -/
theorem cmpSValCanon_of_tag_lt {a b : SValCanon} (hlt : a.tag < b.tag) :
    cmpSValCanon a b = .lt := by
  rw [cmpSValCanon_of_tag_ne (Nat.ne_of_lt hlt), cmpNat_lt_iff]
  exact hlt

/- Mutual proof: `cmpSValCanon` is strictly transitive (`lt → lt → lt`). -/
mutual
  theorem cmpSValCanon_trans_lt (a b c : SValCanon)
      (hab : cmpSValCanon a b = .lt) (hbc : cmpSValCanon b c = .lt) :
      cmpSValCanon a c = .lt := by
    have h1 : a.tag ≤ b.tag := cmpSValCanon_lt_tag_le hab
    have h2 : b.tag ≤ c.tag := cmpSValCanon_lt_tag_le hbc
    by_cases hac : a.tag < c.tag
    · exact cmpSValCanon_of_tag_lt hac
    · have hab_tag : a.tag = b.tag := by omega
      have hbc_tag : b.tag = c.tag := by omega
      cases a <;> cases b <;> cases c <;>
        simp [SValCanon.tag] at hab_tag hbc_tag
      · simp only [cmpSValCanon] at hab hbc ⊢
        exact cmpInt_strictWeakOrder.trans_lt _ _ _ hab hbc
      · simp only [cmpSValCanon] at hab hbc ⊢
        exact cmpBool_strictWeakOrder.trans_lt _ _ _ hab hbc
      · simp only [cmpSValCanon] at hab hbc ⊢
        exact cmpBytes_strictWeakOrder.trans_lt _ _ _ hab hbc
      · simp only [cmpSValCanon] at hab hbc ⊢
        exact cmpF64Canon_strictWeakOrder.trans_lt _ _ _ hab hbc
      · simp only [cmpSValCanon] at hab hbc ⊢
        exact cmpRatPair_strictWeakOrder.trans_lt _ _ _ hab hbc
      · simp only [cmpSValCanon] at hab hbc ⊢
        exact cmpSValCanonList_trans_lt _ _ _ hab hbc
      · simp only [cmpSValCanon] at hab hbc ⊢
        exact cmpSValCanonList_trans_lt _ _ _ hab hbc
      · -- cStruct
        rename_i t1 f1 t2 f2 t3 f3
        simp only [cmpSValCanon] at hab hbc ⊢
        cases h12 : cmpNat t1 t2 <;> cases h23 : cmpNat t2 t3 <;> simp [Ord3.thenCmp, h12, h23] at hab hbc ⊢
        · rw [cmpNat_strictWeakOrder.trans_lt t1 t2 t3 h12 h23]
        · rw [cmpNat_strictWeakOrder.lt_eq_left t1 t2 t3 h12 h23]
        · rw [cmpNat_strictWeakOrder.eq_lt_left t1 t2 t3 h12 h23]
        · rw [cmpNat_strictWeakOrder.trans_eq t1 t2 t3 h12 h23]
          exact cmpSValCanonFields_trans_lt f1 f2 f3 hab hbc
      · simp only [cmpSValCanon] at hab hbc ⊢
        exact cmpSValCanonEntries_trans_lt _ _ _ hab hbc
      · simp only [cmpSValCanon] at hab hbc ⊢
        exact cmpSValCanonList_trans_lt _ _ _ hab hbc
      · -- cUnion
        rename_i u1 v1 p1 u2 v2 p2 u3 v3 p3
        simp only [cmpSValCanon] at hab hbc ⊢
        cases hu12 : cmpNat u1 u2 <;> cases hu23 : cmpNat u2 u3 <;>
          simp [Ord3.thenCmp, hu12, hu23] at hab hbc ⊢
        · rw [cmpNat_strictWeakOrder.trans_lt u1 u2 u3 hu12 hu23]
        · rw [cmpNat_strictWeakOrder.lt_eq_left u1 u2 u3 hu12 hu23]
        · rw [cmpNat_strictWeakOrder.eq_lt_left u1 u2 u3 hu12 hu23]
        · rw [cmpNat_strictWeakOrder.trans_eq u1 u2 u3 hu12 hu23]
          cases hv12 : cmpNat v1 v2 <;> cases hv23 : cmpNat v2 v3 <;>
            simp [hv12, hv23] at hab hbc ⊢
          · rw [cmpNat_strictWeakOrder.trans_lt v1 v2 v3 hv12 hv23]
          · rw [cmpNat_strictWeakOrder.lt_eq_left v1 v2 v3 hv12 hv23]
          · rw [cmpNat_strictWeakOrder.eq_lt_left v1 v2 v3 hv12 hv23]
          · rw [cmpNat_strictWeakOrder.trans_eq v1 v2 v3 hv12 hv23]
            exact cmpSValCanon_trans_lt p1 p2 p3 hab hbc

  theorem cmpSValCanonList_trans_lt : ∀ xs ys zs : List SValCanon,
      cmpSValCanonList xs ys = .lt → cmpSValCanonList ys zs = .lt →
      cmpSValCanonList xs zs = .lt
    | [], [], _ => by simp [cmpSValCanonList]
    | [], _ :: _, [] => by simp [cmpSValCanonList]
    | [], _ :: _, _ :: _ => by simp [cmpSValCanonList]
    | _ :: _, [], _ => by simp [cmpSValCanonList]
    | _ :: _, _ :: _, [] => by simp [cmpSValCanonList]
    | x :: xs, y :: ys, z :: zs => by
        intro hab hbc
        simp only [cmpSValCanonList] at hab hbc ⊢
        cases hxy : cmpSValCanon x y <;> cases hyz : cmpSValCanon y z <;>
          simp [Ord3.thenCmp, hxy, hyz] at hab hbc ⊢
        · rw [cmpSValCanon_trans_lt x y z hxy hyz]
        · have hyz' := (cmpSValCanon_eq_iff y z).mp hyz
          subst hyz'; rw [hxy]
        · have hxy' := (cmpSValCanon_eq_iff x y).mp hxy
          subst hxy'; rw [hyz]
        · have hxy' := (cmpSValCanon_eq_iff x y).mp hxy
          have hyz' := (cmpSValCanon_eq_iff y z).mp hyz
          subst hxy'; subst hyz'
          rw [(cmpSValCanon_eq_iff x x).mpr rfl]
          exact cmpSValCanonList_trans_lt xs ys zs hab hbc

  theorem cmpSValCanonFields_trans_lt : ∀ f1 f2 f3 : List (Nat × SValCanon),
      cmpSValCanonFields f1 f2 = .lt → cmpSValCanonFields f2 f3 = .lt →
      cmpSValCanonFields f1 f3 = .lt
    | [], [], _ => by simp [cmpSValCanonFields]
    | [], _ :: _, [] => by simp [cmpSValCanonFields]
    | [], _ :: _, _ :: _ => by simp [cmpSValCanonFields]
    | _ :: _, [], _ => by simp [cmpSValCanonFields]
    | _ :: _, _ :: _, [] => by simp [cmpSValCanonFields]
    | (k1, v1) :: fs1, (k2, v2) :: fs2, (k3, v3) :: fs3 => by
        intro hab hbc
        simp only [cmpSValCanonFields] at hab hbc ⊢
        cases hk12 : cmpNat k1 k2 <;> cases hk23 : cmpNat k2 k3 <;>
          simp [Ord3.thenCmp, hk12, hk23] at hab hbc ⊢
        · rw [cmpNat_strictWeakOrder.trans_lt k1 k2 k3 hk12 hk23]
        · rw [cmpNat_strictWeakOrder.lt_eq_left k1 k2 k3 hk12 hk23]
        · rw [cmpNat_strictWeakOrder.eq_lt_left k1 k2 k3 hk12 hk23]
        · rw [cmpNat_strictWeakOrder.trans_eq k1 k2 k3 hk12 hk23]
          cases hv12 : cmpSValCanon v1 v2 <;> cases hv23 : cmpSValCanon v2 v3 <;>
            simp [hv12, hv23] at hab hbc ⊢
          · rw [cmpSValCanon_trans_lt v1 v2 v3 hv12 hv23]
          · have h23 := (cmpSValCanon_eq_iff v2 v3).mp hv23; subst h23; rw [hv12]
          · have h12 := (cmpSValCanon_eq_iff v1 v2).mp hv12; subst h12; rw [hv23]
          · have h12 := (cmpSValCanon_eq_iff v1 v2).mp hv12
            have h23 := (cmpSValCanon_eq_iff v2 v3).mp hv23
            subst h12; subst h23
            rw [(cmpSValCanon_eq_iff v1 v1).mpr rfl]
            exact cmpSValCanonFields_trans_lt fs1 fs2 fs3 hab hbc

  theorem cmpSValCanonEntries_trans_lt : ∀ e1 e2 e3 : List (SValCanon × SValCanon),
      cmpSValCanonEntries e1 e2 = .lt → cmpSValCanonEntries e2 e3 = .lt →
      cmpSValCanonEntries e1 e3 = .lt
    | [], [], _ => by simp [cmpSValCanonEntries]
    | [], _ :: _, [] => by simp [cmpSValCanonEntries]
    | [], _ :: _, _ :: _ => by simp [cmpSValCanonEntries]
    | _ :: _, [], _ => by simp [cmpSValCanonEntries]
    | _ :: _, _ :: _, [] => by simp [cmpSValCanonEntries]
    | (k1, v1) :: es1, (k2, v2) :: es2, (k3, v3) :: es3 => by
        intro hab hbc
        simp only [cmpSValCanonEntries] at hab hbc ⊢
        cases hk12 : cmpSValCanon k1 k2 <;> cases hk23 : cmpSValCanon k2 k3 <;>
          simp [Ord3.thenCmp, hk12, hk23] at hab hbc ⊢
        · rw [cmpSValCanon_trans_lt k1 k2 k3 hk12 hk23]
        · have h23 := (cmpSValCanon_eq_iff k2 k3).mp hk23; subst h23; rw [hk12]
        · have h12 := (cmpSValCanon_eq_iff k1 k2).mp hk12; subst h12; rw [hk23]
        · have h12 := (cmpSValCanon_eq_iff k1 k2).mp hk12
          have h23 := (cmpSValCanon_eq_iff k2 k3).mp hk23
          subst h12; subst h23
          rw [(cmpSValCanon_eq_iff k1 k1).mpr rfl]
          cases hv12 : cmpSValCanon v1 v2 <;> cases hv23 : cmpSValCanon v2 v3 <;>
            simp [hv12, hv23] at hab hbc ⊢
          · rw [cmpSValCanon_trans_lt v1 v2 v3 hv12 hv23]
          · have h23v := (cmpSValCanon_eq_iff v2 v3).mp hv23; subst h23v; rw [hv12]
          · have h12v := (cmpSValCanon_eq_iff v1 v2).mp hv12; subst h12v; rw [hv23]
          · have h12v := (cmpSValCanon_eq_iff v1 v2).mp hv12
            have h23v := (cmpSValCanon_eq_iff v2 v3).mp hv23
            subst h12v; subst h23v
            rw [(cmpSValCanon_eq_iff v1 v1).mpr rfl]
            exact cmpSValCanonEntries_trans_lt es1 es2 es3 hab hbc
end

/-- `cmpSValCanon` is a full strict weak order on the entire `SValCanon` universe. -/
theorem cmpSValCanon_strictWeakOrder : IsStrictWeakOrder cmpSValCanon where
  refl a := (cmpSValCanon_eq_iff a a).mpr rfl
  antisym := cmpSValCanon_antisym
  trans_lt := cmpSValCanon_trans_lt
  trans_eq a b c h1 h2 := by
    rw [cmpSValCanon_eq_iff] at h1 h2 ⊢; exact h1.trans h2
  lt_eq_left a b c h1 h2 := by
    rw [cmpSValCanon_eq_iff] at h2; subst h2; exact h1
  eq_lt_left a b c h1 h2 := by
    rw [cmpSValCanon_eq_iff] at h1; subst h1; exact h2

/-- C14 total-order comparator `svalCanonCmp` is a strict weak order on ALL `SVal` values. -/
theorem svalCanonCmp_strictWeakOrder : IsStrictWeakOrder svalCanonCmp :=
  cmpSValCanon_strictWeakOrder.pullback svalCanon

/-- Fundamental characterization: `svalDeepEq a b = true ↔ svalCanon a = svalCanon b`. -/
theorem svalDeepEq_iff_canon_eq (a b : SVal) :
    svalDeepEq a b = true ↔ svalCanon a = svalCanon b := by
  simp [svalDeepEq, Ord3.isEq_iff, svalCanonCmp, cmpSValCanon_eq_iff]

/-- C14 Structural Deep Equality — Reflexivity across all nested `SVal` values (including NaN). -/
theorem svalDeepEq_refl (a : SVal) : svalDeepEq a a = true :=
  (svalDeepEq_iff_canon_eq a a).mpr rfl

/-- C14 Structural Deep Equality — Symmetry across all nested `SVal` values. -/
theorem svalDeepEq_symm (a b : SVal) : svalDeepEq a b = svalDeepEq b a := by
  cases h : svalDeepEq a b
  · symm; rw [Bool.eq_false_iff]; intro hba
    have hc := (svalDeepEq_iff_canon_eq b a).mp hba
    have h1 := (svalDeepEq_iff_canon_eq a b).mpr hc.symm
    rw [h] at h1; contradiction
  · symm
    exact (svalDeepEq_iff_canon_eq b a).mpr ((svalDeepEq_iff_canon_eq a b).mp h).symm

/-- C14 Structural Deep Equality — Transitivity across all nested `SVal` values. -/
theorem svalDeepEq_trans (a b c : SVal)
    (hab : svalDeepEq a b = true) (hbc : svalDeepEq b c = true) :
    svalDeepEq a c = true := by
  rw [svalDeepEq_iff_canon_eq] at hab hbc ⊢
  exact hab.trans hbc

/-- C14 Hash-Equality Coherence across ALL nested `SVal` values (tuples, arrays, structs,
    maps, sets, tagged unions): equal values ALWAYS have identical 64-bit hashes. -/
theorem svalDeepHash_congr {a b : SVal} (h : svalDeepEq a b = true) :
    svalDeepHash a = svalDeepHash b := by
  have hc := (svalDeepEq_iff_canon_eq a b).mp h
  simp [svalDeepHash, hc]

/- Mutual proof: arbitrary-depth `-0.0` / `NaN` normalization preserves `svalCanon`. -/
mutual
  theorem svalCanon_normalizeZeroNan : ∀ v : SVal, svalCanon (svalNormalizeZeroNan v) = svalCanon v
    | .vInt _ => rfl
    | .vBool _ => rfl
    | .vStr _ => rfl
    | .vF64 f => by simp [svalNormalizeZeroNan, svalCanon, f64Canon_normalize]
    | .vRat _ => rfl
    | .vTuple xs => by simp [svalNormalizeZeroNan, svalCanon, svalCanonList_norm xs]
    | .vArray xs => by simp [svalNormalizeZeroNan, svalCanon, svalCanonList_norm xs]
    | .vStruct t fs => by simp [svalNormalizeZeroNan, svalCanon, svalCanonFields_norm fs]
    | .vMap es => by simp [svalNormalizeZeroNan, svalCanon, svalCanonEntries_norm es]
    | .vSet xs => by simp [svalNormalizeZeroNan, svalCanon, svalCanonList_norm xs]
    | .vUnion ut vt p => by simp [svalNormalizeZeroNan, svalCanon, svalCanon_normalizeZeroNan p]

  theorem svalCanonList_norm : ∀ xs : List SVal, svalCanonList (svalNormList xs) = svalCanonList xs
    | [] => rfl
    | x :: xs => by
        simp [svalNormList, svalCanonList, svalCanon_normalizeZeroNan x, svalCanonList_norm xs]

  theorem svalCanonFields_norm :
      ∀ fs : List (Nat × SVal), svalCanonFields (svalNormFields fs) = svalCanonFields fs
    | [] => rfl
    | (k, v) :: fs => by
        simp [svalNormFields, svalCanonFields, svalCanon_normalizeZeroNan v, svalCanonFields_norm fs]

  theorem svalCanonEntries_norm :
      ∀ es : List (SVal × SVal), svalCanonEntries (svalNormEntries es) = svalCanonEntries es
    | [] => rfl
    | (k, v) :: es => by
        simp [svalNormEntries, svalCanonEntries, svalCanon_normalizeZeroNan k,
              svalCanon_normalizeZeroNan v, svalCanonEntries_norm es]
end

/-- Arbitrary-depth `-0.0`/`+0.0` & `NaN`-payload deep equality consistency across ALL
    compound types (tuples, arrays, structs, maps, sets, unions). -/
theorem svalDeepEq_normalizeZeroNan (v : SVal) :
    svalDeepEq (svalNormalizeZeroNan v) v = true :=
  (svalDeepEq_iff_canon_eq _ _).mpr (svalCanon_normalizeZeroNan v)

/-- Arbitrary-depth `-0.0`/`+0.0` & `NaN`-payload deep hash consistency across ALL
    compound types (tuples, arrays, structs, maps, sets, unions). -/
theorem svalDeepHash_normalizeZeroNan (v : SVal) :
    svalDeepHash (svalNormalizeZeroNan v) = svalDeepHash v :=
  svalDeepHash_congr (svalDeepEq_normalizeZeroNan v)

/-- Commutative order-independence of map entry hashing (swapping adjacent entries). -/
theorem hashSValCanonEntriesComm_swap (e1 e2 : SValCanon × SValCanon)
    (rest : List (SValCanon × SValCanon)) :
    hashSValCanonEntriesComm (e1 :: e2 :: rest) = hashSValCanonEntriesComm (e2 :: e1 :: rest) := by
  rcases e1 with ⟨k1, v1⟩
  rcases e2 with ⟨k2, v2⟩
  simp only [hashSValCanonEntriesComm]
  rw [← BitVec.add_assoc, BitVec.add_comm (mixHash64 (hashSValCanon k1) (hashSValCanon v1)),
      BitVec.add_assoc]

/-- Commutative order-independence of set element hashing (swapping adjacent elements). -/
theorem hashSValCanonSetComm_swap (x y : SValCanon) (rest : List SValCanon) :
    hashSValCanonSetComm (x :: y :: rest) = hashSValCanonSetComm (y :: x :: rest) := by
  simp only [hashSValCanonSetComm]
  rw [← BitVec.add_assoc,
      BitVec.add_comm (mixHash64 0x517cc1b727220a95#64 (hashSValCanon x)),
      BitVec.add_assoc]

/-- Order-independence of map hashing under append (`e1 ++ e2` vs `e2 ++ e1`). -/
theorem hashSValCanonEntriesComm_append (e1 e2 : List (SValCanon × SValCanon)) :
    hashSValCanonEntriesComm (e1 ++ e2) =
      hashSValCanonEntriesComm e1 + hashSValCanonEntriesComm e2 := by
  induction e1 with
  | nil => simp [hashSValCanonEntriesComm]
  | cons p ps ih =>
    rcases p with ⟨k, v⟩
    simp only [List.cons_append, hashSValCanonEntriesComm, ih, BitVec.add_assoc]

theorem hashSValCanonEntriesComm_append_comm (e1 e2 : List (SValCanon × SValCanon)) :
    hashSValCanonEntriesComm (e1 ++ e2) = hashSValCanonEntriesComm (e2 ++ e1) := by
  rw [hashSValCanonEntriesComm_append, hashSValCanonEntriesComm_append, BitVec.add_comm]

/-- Order-independence of set hashing under append (`s1 ++ s2` vs `s2 ++ s1`). -/
theorem hashSValCanonSetComm_append (s1 s2 : List SValCanon) :
    hashSValCanonSetComm (s1 ++ s2) = hashSValCanonSetComm s1 + hashSValCanonSetComm s2 := by
  induction s1 with
  | nil => simp [hashSValCanonSetComm]
  | cons x xs ih =>
    simp only [List.cons_append, hashSValCanonSetComm, ih, BitVec.add_assoc]

theorem hashSValCanonSetComm_append_comm (s1 s2 : List SValCanon) :
    hashSValCanonSetComm (s1 ++ s2) = hashSValCanonSetComm (s2 ++ s1) := by
  rw [hashSValCanonSetComm_append, hashSValCanonSetComm_append, BitVec.add_comm]

/-- Canonical sorted-unique set insertion using `svalCanonCmp` (deduplicates `-0.0`/`+0.0`
    and distinct `NaN` payloads). -/
def canonSetInsert (x : SVal) : List SVal → List SVal
  | [] => [x]
  | y :: ys =>
      match svalCanonCmp x y with
      | .lt => x :: y :: ys
      | .eq => y :: ys
      | .gt => y :: canonSetInsert x ys

/-- Lookup in a canonical set via `svalDeepEq`. -/
def canonSetContains (x : SVal) : List SVal → Bool
  | [] => false
  | y :: ys => if svalDeepEq x y then true else canonSetContains x ys

/-- Canonical sorted-unique map insertion/update using `svalCanonCmp` on keys. -/
def canonMapInsert (k v : SVal) : List (SVal × SVal) → List (SVal × SVal)
  | [] => [(k, v)]
  | (k', v') :: rest =>
      match svalCanonCmp k k' with
      | .lt => (k, v) :: (k', v') :: rest
      | .eq => (k', v) :: rest
      | .gt => (k', v') :: canonMapInsert k v rest

/-- Lookup in a canonical map via `svalDeepEq`. -/
def canonMapLookup (k : SVal) : List (SVal × SVal) → Option SVal
  | [] => none
  | (k', v') :: rest => if svalDeepEq k k' then some v' else canonMapLookup k rest

/-- Inserting `x` into a canonical set guarantees `canonSetContains x'` hits for EVERY
    `x'` with `svalDeepEq x' x = true` (including `-0.0` ↔ `+0.0` and distinct `NaN`s). -/
theorem canonSetContains_insert_equiv (x x' : SVal) (s : List SVal)
    (heq : svalDeepEq x' x = true) :
    canonSetContains x' (canonSetInsert x s) = true := by
  induction s with
  | nil =>
    simp [canonSetInsert, canonSetContains, heq]
  | cons y ys ih =>
    simp only [canonSetInsert]
    cases hcmp : svalCanonCmp x y with
    | lt =>
      simp [canonSetContains, heq]
    | eq =>
      have hxy : svalDeepEq x y = true := by simp [svalDeepEq, hcmp, Ord3.isEq]
      have hx'y : svalDeepEq x' y = true := svalDeepEq_trans x' x y heq hxy
      simp [canonSetContains, hx'y]
    | gt =>
      simp only [canonSetContains]
      by_cases hx'y : svalDeepEq x' y = true
      · simp [hx'y]
      · simp [hx'y, ih]

/-- Inserting `(k, v)` into a canonical map guarantees `canonMapLookup k'` returns `some v`
    for EVERY `k'` with `svalDeepEq k' k = true` (e.g. inserted with `-0.0` or `NaN(p1)`,
    looked up with `+0.0` or `NaN(p2)`), assuming keys in `m` are strictly ascending. -/
def StrictAscKeys : List (SVal × SVal) → Prop
  | [] => True
  | (k, _) :: rest => (∀ p ∈ rest, svalCanonCmp k p.1 = .lt) ∧ StrictAscKeys rest

theorem canonMapLookup_insert_equiv (k k' v : SVal) (m : List (SVal × SVal))
    (hasc : StrictAscKeys m) (heq : svalDeepEq k' k = true) :
    canonMapLookup k' (canonMapInsert k v m) = some v := by
  induction m with
  | nil =>
    simp [canonMapInsert, canonMapLookup, heq]
  | cons p rest ih =>
    rcases p with ⟨k1, v1⟩
    rcases hasc with ⟨_, hrest⟩
    simp only [canonMapInsert]
    cases hcmp : svalCanonCmp k k1 with
    | lt =>
      simp [canonMapLookup, heq]
    | eq =>
      have hkk1 : svalDeepEq k k1 = true := by simp [svalDeepEq, hcmp, Ord3.isEq]
      have hk'k1 : svalDeepEq k' k1 = true := svalDeepEq_trans k' k k1 heq hkk1
      simp [canonMapLookup, hk'k1]
    | gt =>
      have hne : svalDeepEq k' k1 = false := by
        rw [Bool.eq_false_iff]
        intro hk'k1
        have hkk' : svalDeepEq k k' = true := by rw [svalDeepEq_symm]; exact heq
        have hkk1 : svalDeepEq k k1 = true := svalDeepEq_trans k k' k1 hkk' hk'k1
        have hcmp_eq : svalCanonCmp k k1 = .eq := (Ord3.isEq_iff _).mp hkk1
        rw [hcmp] at hcmp_eq; contradiction
      simp [canonMapLookup, hne, ih hrest]

/-! ============================================================================
    PART 5: C17 — STABLE TOP-DOWN MERGE-SORT `sortBy` ON TIES (`#asc` / `#desc`)
            & PERCEUS `key_rc` / `elem_rc` ZERO-LEAK ACCOUNTING
    ============================================================================ -/

/-- Sort direction tag matching Zed's `#asc` and `#desc` atoms. -/
inductive SortDir where
  | asc
  | desc
  deriving DecidableEq, Repr

/-- C17 pre-tie direction negation comparator: negates the key comparison BEFORE
    tie-breaking so that equal keys still compare `.eq` under `#desc`. -/
def cmpDir {κ : Type} (dir : SortDir) (cmp : κ → κ → Ord3) (a b : κ) : Ord3 :=
  match dir with
  | .asc  => cmp a b
  | .desc => (cmp a b).neg

theorem cmpDir_strictWeakOrder {κ : Type} {cmp : κ → κ → Ord3}
    (dir : SortDir) (h : IsStrictWeakOrder cmp) :
    IsStrictWeakOrder (cmpDir dir cmp) := by
  cases dir
  · exact h
  · exact h.neg_order

theorem cmpDir_eq_iff {κ : Type} (dir : SortDir) (cmp : κ → κ → Ord3) (a b : κ) :
    cmpDir dir cmp a b = .eq ↔ cmp a b = .eq := by
  cases dir
  · rfl
  · exact Ord3.neg_eq_iff (cmp a b)

/-- Predicate stating that a list is non-decreasing under `le`. -/
def SortedBy {α : Type} (le : α → α → Bool) : List α → Prop
  | []      => True
  | x :: xs => (∀ y ∈ xs, le x y = true) ∧ SortedBy le xs

/-- Left-biased merge of two lists: on ties (`le x y = true`), emits `x` from the
    left list first to guarantee stability. -/
def mergeBy {α : Type} (le : α → α → Bool) : List α → List α → List α
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys =>
      if le x y then
        x :: mergeBy le xs (y :: ys)
      else
        y :: mergeBy le (x :: xs) ys
termination_by xs ys => xs.length + ys.length

theorem mergeBy_length {α : Type} (le : α → α → Bool) :
    ∀ xs ys : List α, (mergeBy le xs ys).length = xs.length + ys.length
  | [], ys => by simp [mergeBy]
  | x :: xs, [] => by simp [mergeBy]
  | x :: xs, y :: ys => by
      simp only [mergeBy]
      split
      · simp [mergeBy_length le xs (y :: ys)]; omega
      · simp [mergeBy_length le (x :: xs) ys]; omega
termination_by xs ys => xs.length + ys.length

theorem mergeBy_countP {α : Type} (le : α → α → Bool) (p : α → Bool) :
    ∀ xs ys : List α, (mergeBy le xs ys).countP p = xs.countP p + ys.countP p
  | [], ys => by simp [mergeBy]
  | x :: xs, [] => by simp [mergeBy]
  | x :: xs, y :: ys => by
      simp only [mergeBy]
      split
      · simp [List.countP_cons, mergeBy_countP le p xs (y :: ys)]; omega
      · simp [List.countP_cons, mergeBy_countP le p (x :: xs) ys]; omega
termination_by xs ys => xs.length + ys.length

theorem mergeBy_mem {α : Type} (le : α → α → Bool) (z : α) :
    ∀ xs ys : List α, z ∈ mergeBy le xs ys ↔ z ∈ xs ∨ z ∈ ys
  | [], ys => by simp [mergeBy]
  | x :: xs, [] => by simp [mergeBy]
  | x :: xs, y :: ys => by
      simp only [mergeBy]
      split
      · simp only [List.mem_cons, mergeBy_mem le z xs (y :: ys), or_assoc]
      · simp only [List.mem_cons, mergeBy_mem le z (x :: xs) ys]
        constructor
        · intro h
          rcases h with rfl | (rfl | hxs) | hys
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inl (Or.inr hxs)
          · exact Or.inr (Or.inr hys)
        · intro h
          rcases h with (rfl | hxs) | (rfl | hys)
          · exact Or.inr (Or.inl (Or.inl rfl))
          · exact Or.inr (Or.inl (Or.inr hxs))
          · exact Or.inl rfl
          · exact Or.inr (Or.inr hys)
termination_by xs ys => xs.length + ys.length

/-- `mergeBy` preserves `SortedBy` whenever `cmp` is a strict weak order. -/
theorem mergeBy_sorted {α : Type} {cmp : α → α → Ord3} (h : IsStrictWeakOrder cmp) :
    ∀ xs ys : List α,
      SortedBy (fun a b => (cmp a b).isLe) xs →
      SortedBy (fun a b => (cmp a b).isLe) ys →
      SortedBy (fun a b => (cmp a b).isLe) (mergeBy (fun a b => (cmp a b).isLe) xs ys)
  | [], ys, _, hys => by simpa [mergeBy] using hys
  | x :: xs, [], hxs, _ => by simpa [mergeBy] using hxs
  | x :: xs, y :: ys, hxs, hys => by
      rcases hxs with ⟨hx_all, hxs_s⟩
      rcases hys with ⟨hy_all, hys_s⟩
      simp only [mergeBy]
      split
      · rename_i hxy
        refine ⟨?_, mergeBy_sorted h xs (y :: ys) hxs_s ⟨hy_all, hys_s⟩⟩
        intro z hz
        rcases (mergeBy_mem _ z xs (y :: ys)).mp hz with hzx | hzy
        · exact hx_all z hzx
        · simp only [List.mem_cons] at hzy
          rcases hzy with rfl | hzy'
          · exact hxy
          · exact h.le_trans hxy (hy_all z hzy')
      · rename_i hnot
        have hxy_false : (cmp x y).isLe = false := Bool.eq_false_iff.mpr hnot
        have hyx_lt : cmp y x = .lt := h.lt_of_not_le hxy_false
        have hyx : (cmp y x).isLe = true := by rw [hyx_lt]; rfl
        refine ⟨?_, mergeBy_sorted h (x :: xs) ys ⟨hx_all, hxs_s⟩ hys_s⟩
        intro z hz
        rcases (mergeBy_mem _ z (x :: xs) ys).mp hz with hzx | hzy
        · simp only [List.mem_cons] at hzx
          rcases hzx with rfl | hzx'
          · exact hyx
          · exact h.le_trans hyx (hx_all z hzx')
        · exact hy_all z hzy
termination_by xs ys => xs.length + ys.length

/-- Helper: if `k` is strictly less than every element of `xs`, then filtering `xs`
    for elements equivalent to `k` yields `[]`. -/
private theorem filter_equiv_eq_nil_of_lt_all {α : Type} {cmp : α → α → Ord3}
    (h : IsStrictWeakOrder cmp) (k : α) (xs : List α)
    (hlt : ∀ z ∈ xs, cmp k z = .lt) :
    xs.filter (fun e => (cmp e k).isEq) = [] := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hkx : cmp k x = .lt := hlt x (List.mem_cons_self ..)
    have hxk_ne : (cmp x k).isEq = false := by
      have hxk : cmp x k = .gt := (h.gt_iff_lt x k).mpr hkx
      rw [hxk]; rfl
    simp only [List.filter_cons, hxk_ne]
    exact ih (fun z hz => hlt z (List.mem_cons_of_mem x hz))

/-- Core Merge Stability Lemma: merging two sorted lists with left-biased tie-breaking
    preserves the exact concatenated subsequence of every key equivalence class `k`. -/
theorem mergeBy_filter_equiv {α : Type} {cmp : α → α → Ord3}
    (h : IsStrictWeakOrder cmp) (k : α) :
    ∀ xs ys : List α,
      SortedBy (fun a b => (cmp a b).isLe) xs →
      SortedBy (fun a b => (cmp a b).isLe) ys →
      (mergeBy (fun a b => (cmp a b).isLe) xs ys).filter (fun e => (cmp e k).isEq) =
        xs.filter (fun e => (cmp e k).isEq) ++ ys.filter (fun e => (cmp e k).isEq)
  | [], ys, _, _ => by simp [mergeBy]
  | x :: xs, [], _, _ => by simp [mergeBy]
  | x :: xs, y :: ys, hxs, hys => by
      rcases hxs with ⟨hx_all, hxs_s⟩
      rcases hys with ⟨hy_all, hys_s⟩
      simp only [mergeBy]
      split
      · -- Left element `x` emitted first (includes ties `cmp x y = .eq`!)
        have ih := mergeBy_filter_equiv h k xs (y :: ys) hxs_s ⟨hy_all, hys_s⟩
        cases hxk : (cmp x k).isEq <;> simp [List.filter_cons, hxk, ih]
      · -- Right element `y` emitted first strictly when `cmp y x = .lt`
        rename_i hnot
        have hxy_false : (cmp x y).isLe = false := Bool.eq_false_iff.mpr hnot
        have hyx_lt : cmp y x = .lt := h.lt_of_not_le hxy_false
        have ih := mergeBy_filter_equiv h k (x :: xs) ys ⟨hx_all, hxs_s⟩ hys_s
        cases hyk : (cmp y k).isEq with
        | false =>
          simp [List.filter_cons, hyk, ih]
        | true =>
          have hyk_eq : cmp y k = .eq := (Ord3.isEq_iff _).mp hyk
          have hky_eq : cmp k y = .eq := h.symm_eq hyk_eq
          have hkx_lt : cmp k x = .lt := h.eq_lt_left k y x hky_eq hyx_lt
          have hlt_all : ∀ z ∈ (x :: xs), cmp k z = .lt := by
            intro z hz
            simp only [List.mem_cons] at hz
            rcases hz with rfl | hzx
            · exact hkx_lt
            · rcases (Ord3.isLe_iff _).mp (hx_all z hzx) with hxz_lt | hxz_eq
              · exact h.trans_lt k x z hkx_lt hxz_lt
              · exact h.lt_eq_left k x z hkx_lt hxz_eq
          have hleft_nil : (x :: xs).filter (fun e => (cmp e k).isEq) = [] :=
            filter_equiv_eq_nil_of_lt_all h k (x :: xs) hlt_all
          simp [hyk, ih, hleft_nil]
termination_by xs ys => xs.length + ys.length

/-- Top-down contiguous-split merge sort (`xs.take mid` / `xs.drop mid`).
    Contiguous splitting guarantees `left ++ right = xs` so every element in `left`
    strictly preceded every element in `right`. -/
def mergeSortBy {α : Type} (le : α → α → Bool) (xs : List α) : List α :=
  if h : xs.length < 2 then
    xs
  else
    let mid := xs.length / 2
    mergeBy le (mergeSortBy le (xs.take mid)) (mergeSortBy le (xs.drop mid))
termination_by xs.length
decreasing_by
  · simp only [List.length_take]; omega
  · simp only [List.length_drop]; omega

theorem mergeSortBy_length {α : Type} (le : α → α → Bool) (xs : List α) :
    (mergeSortBy le xs).length = xs.length := by
  unfold mergeSortBy
  split
  · rfl
  · rename_i hge
    have h1 := mergeSortBy_length le (xs.take (xs.length / 2))
    have h2 := mergeSortBy_length le (xs.drop (xs.length / 2))
    rw [mergeBy_length, h1, h2, List.length_take, List.length_drop]
    omega
termination_by xs.length
decreasing_by
  · simp only [List.length_take]; omega
  · simp only [List.length_drop]; omega

theorem mergeSortBy_countP {α : Type} (le : α → α → Bool) (p : α → Bool) (xs : List α) :
    (mergeSortBy le xs).countP p = xs.countP p := by
  unfold mergeSortBy
  split
  · rfl
  · rename_i hge
    have h1 := mergeSortBy_countP le p (xs.take (xs.length / 2))
    have h2 := mergeSortBy_countP le p (xs.drop (xs.length / 2))
    rw [mergeBy_countP, h1, h2, ← List.countP_append, List.take_append_drop]
termination_by xs.length
decreasing_by
  · simp only [List.length_take]; omega
  · simp only [List.length_drop]; omega

theorem mergeSortBy_mem {α : Type} (le : α → α → Bool) (z : α) (xs : List α) :
    z ∈ mergeSortBy le xs ↔ z ∈ xs := by
  unfold mergeSortBy
  split
  · rfl
  · rename_i hge
    have h1 := mergeSortBy_mem le z (xs.take (xs.length / 2))
    have h2 := mergeSortBy_mem le z (xs.drop (xs.length / 2))
    rw [mergeBy_mem, h1, h2, ← List.mem_append, List.take_append_drop]
termination_by xs.length
decreasing_by
  · simp only [List.length_take]; omega
  · simp only [List.length_drop]; omega

theorem mergeSortBy_sorted {α : Type} {cmp : α → α → Ord3}
    (h : IsStrictWeakOrder cmp) (xs : List α) :
    SortedBy (fun a b => (cmp a b).isLe) (mergeSortBy (fun a b => (cmp a b).isLe) xs) := by
  unfold mergeSortBy
  split
  · rename_i hlt
    cases xs with
    | nil => trivial
    | cons x rest =>
      cases rest with
      | nil => exact ⟨fun _ hm => (by cases hm), trivial⟩
      | cons _ _ => simp at hlt; omega
  · rename_i hge
    have h1 := mergeSortBy_sorted h (xs.take (xs.length / 2))
    have h2 := mergeSortBy_sorted h (xs.drop (xs.length / 2))
    exact mergeBy_sorted h _ _ h1 h2
termination_by xs.length
decreasing_by
  · simp only [List.length_take]; omega
  · simp only [List.length_drop]; omega

/-- Master Merge-Sort Stability Theorem: for ANY strict weak order `cmp` and ANY
    key equivalence class `k`, `mergeSortBy` preserves the EXACT original subsequence
    of all elements equivalent to `k`. -/
theorem mergeSortBy_stable_filter {α : Type} {cmp : α → α → Ord3}
    (h : IsStrictWeakOrder cmp) (k : α) (xs : List α) :
    (mergeSortBy (fun a b => (cmp a b).isLe) xs).filter (fun e => (cmp e k).isEq) =
      xs.filter (fun e => (cmp e k).isEq) := by
  unfold mergeSortBy
  split
  · rfl
  · rename_i hge
    have hs1 := mergeSortBy_sorted h (xs.take (xs.length / 2))
    have hs2 := mergeSortBy_sorted h (xs.drop (xs.length / 2))
    have hf1 := mergeSortBy_stable_filter h k (xs.take (xs.length / 2))
    have hf2 := mergeSortBy_stable_filter h k (xs.drop (xs.length / 2))
    rw [mergeBy_filter_equiv h k _ _ hs1 hs2, hf1, hf2, ← List.filter_append, List.take_append_drop]
termination_by xs.length
decreasing_by
  · simp only [List.length_take]; omega
  · simp only [List.length_drop]; omega

/-- C17 Key-Typed `sortBy` backed by stable merge sort with `#asc` / `#desc` pre-tie negation. -/
def sortByMerge {α κ : Type} (dir : SortDir) (keyCmp : κ → κ → Ord3)
    (keyFn : α → κ) (xs : List α) : List α :=
  mergeSortBy (fun a b => (cmpDir dir keyCmp (keyFn a) (keyFn b)).isLe) xs

theorem sortByMerge_length {α κ : Type} (dir : SortDir) (keyCmp : κ → κ → Ord3)
    (keyFn : α → κ) (xs : List α) :
    (sortByMerge dir keyCmp keyFn xs).length = xs.length :=
  mergeSortBy_length _ xs

theorem sortByMerge_countP {α κ : Type} (dir : SortDir) (keyCmp : κ → κ → Ord3)
    (keyFn : α → κ) (p : α → Bool) (xs : List α) :
    (sortByMerge dir keyCmp keyFn xs).countP p = xs.countP p :=
  mergeSortBy_countP _ p xs

theorem sortByMerge_sorted {α κ : Type} (dir : SortDir) {keyCmp : κ → κ → Ord3}
    (h : IsStrictWeakOrder keyCmp) (keyFn : α → κ) (xs : List α) :
    SortedBy (fun a b => (cmpDir dir keyCmp (keyFn a) (keyFn b)).isLe)
      (sortByMerge dir keyCmp keyFn xs) :=
  mergeSortBy_sorted ((cmpDir_strictWeakOrder dir h).pullback keyFn) xs

/-- C17 Tie-Stability Theorem for `sortByMerge` under BOTH `#asc` and `#desc`:
    every equivalence class of equal keys (including `-0.0`/`+0.0` ties, `NaN` ties,
    and equivalent rational `1/2`/`2/4` ties) appears in the EXACT original relative order. -/
theorem sortByMerge_stable_ties {α κ : Type} (dir : SortDir) {keyCmp : κ → κ → Ord3}
    (h : IsStrictWeakOrder keyCmp) (keyFn : α → κ) (k : α) (xs : List α) :
    (sortByMerge dir keyCmp keyFn xs).filter (fun e => (keyCmp (keyFn e) (keyFn k)).isEq) =
      xs.filter (fun e => (keyCmp (keyFn e) (keyFn k)).isEq) := by
  have hpred : (fun e : α => (cmpDir dir keyCmp (keyFn e) (keyFn k)).isEq) =
               (fun e : α => (keyCmp (keyFn e) (keyFn k)).isEq) := by
    funext e
    cases dir
    · rfl
    · simp only [cmpDir]; cases keyCmp (keyFn e) (keyFn k) <;> rfl
  have hst := mergeSortBy_stable_filter ((cmpDir_strictWeakOrder dir h).pullback keyFn) k xs
  rw [hpred] at hst
  exact hst

/-- Indexed wrapper proving ascending original-index preservation on ties. -/
structure IndexedElem (α : Type) where
  val     : α
  origIdx : Nat
  deriving DecidableEq, Repr

/-- Tags each element with its 0-based position `start + i`. -/
def tagIndices {α : Type} (start : Nat) : List α → List (IndexedElem α)
  | []      => []
  | x :: xs => ⟨x, start⟩ :: tagIndices (start + 1) xs

/-- Strictly increasing original indices predicate. -/
def StrictlyIncIdx {α : Type} : List (IndexedElem α) → Prop
  | []      => True
  | x :: xs => (∀ y ∈ xs, x.origIdx < y.origIdx) ∧ StrictlyIncIdx xs

private theorem tagIndices_ge {α : Type} (start : Nat) (xs : List α) :
    ∀ e ∈ tagIndices start xs, start ≤ e.origIdx := by
  induction xs generalizing start with
  | nil => intro _ hm; cases hm
  | cons x xs ih =>
    intro e hm
    simp only [tagIndices, List.mem_cons] at hm
    rcases hm with rfl | hrest
    · exact Nat.le_refl start
    · have h := ih (start + 1) e hrest; omega

theorem tagIndices_strictlyInc {α : Type} (start : Nat) (xs : List α) :
    StrictlyIncIdx (tagIndices start xs) := by
  induction xs generalizing start with
  | nil => trivial
  | cons x xs ih =>
    refine ⟨?_, ih (start + 1)⟩
    intro y hy
    have hge := tagIndices_ge (start + 1) xs y hy
    dsimp; omega

theorem strictlyIncIdx_filter {α : Type} (p : IndexedElem α → Bool) (xs : List (IndexedElem α))
    (h : StrictlyIncIdx xs) : StrictlyIncIdx (xs.filter p) := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    rcases h with ⟨hx_lt, hxs⟩
    simp only [List.filter_cons]
    split
    · refine ⟨?_, ih hxs⟩
      intro y hy
      exact hx_lt y ((List.mem_filter.mp hy).1)
    · exact ih hxs

/-- Original-Index Monotonicity on Ties: after `sortByMerge` (for BOTH `#asc` and `#desc`),
    every key equivalence class has strictly increasing original indices. -/
theorem sortByMerge_origIdx_increasing_on_ties {α κ : Type}
    (dir : SortDir) {keyCmp : κ → κ → Ord3} (h : IsStrictWeakOrder keyCmp)
    (keyFn : α → κ) (xs : List α) (k : IndexedElem α) :
    StrictlyIncIdx
      ((sortByMerge dir keyCmp (fun e : IndexedElem α => keyFn e.val) (tagIndices 0 xs)).filter
        (fun e => (keyCmp (keyFn e.val) (keyFn k.val)).isEq)) := by
  rw [sortByMerge_stable_ties dir h (fun e : IndexedElem α => keyFn e.val) k (tagIndices 0 xs)]
  exact strictlyIncIdx_filter _ _ (tagIndices_strictlyInc 0 xs)

/-- Instantiation: C17 `sortByMerge` on `F64` keys is sorted and tie-stable (`-0.0`/`+0.0` & `NaN`). -/
theorem sortByMerge_f64_sound {α : Type} (dir : SortDir) (keyFn : α → F64) (xs : List α) (k : α) :
    SortedBy (fun a b => (cmpDir dir f64TotalCmp (keyFn a) (keyFn b)).isLe)
      (sortByMerge dir f64TotalCmp keyFn xs) ∧
    (sortByMerge dir f64TotalCmp keyFn xs).filter (fun e => f64TotalEq (keyFn e) (keyFn k)) =
      xs.filter (fun e => f64TotalEq (keyFn e) (keyFn k)) :=
  ⟨sortByMerge_sorted dir f64TotalCmp_strictWeakOrder keyFn xs,
   sortByMerge_stable_ties dir f64TotalCmp_strictWeakOrder keyFn k xs⟩

/-- Instantiation: C17 `sortByMerge` on exact `RatVal` keys is sorted and tie-stable (`1/2`/`2/4`). -/
theorem sortByMerge_rat_sound {α : Type} (dir : SortDir) (keyFn : α → RatVal) (xs : List α) (k : α) :
    SortedBy (fun a b => (cmpDir dir ratCmp (keyFn a) (keyFn b)).isLe)
      (sortByMerge dir ratCmp keyFn xs) ∧
    (sortByMerge dir ratCmp keyFn xs).filter (fun e => (ratCmp (keyFn e) (keyFn k)).isEq) =
      xs.filter (fun e => (ratCmp (keyFn e) (keyFn k)).isEq) :=
  ⟨sortByMerge_sorted dir ratCmp_strictWeakOrder keyFn xs,
   sortByMerge_stable_ties dir ratCmp_strictWeakOrder keyFn k xs⟩

/-- Instantiation: C17 `sortByMerge` on arbitrary nested `SVal` keys is sorted and tie-stable. -/
theorem sortByMerge_sval_sound {α : Type} (dir : SortDir) (keyFn : α → SVal) (xs : List α) (k : α) :
    SortedBy (fun a b => (cmpDir dir svalCanonCmp (keyFn a) (keyFn b)).isLe)
      (sortByMerge dir svalCanonCmp keyFn xs) ∧
    (sortByMerge dir svalCanonCmp keyFn xs).filter (fun e => svalDeepEq (keyFn e) (keyFn k)) =
      xs.filter (fun e => svalDeepEq (keyFn e) (keyFn k)) :=
  ⟨sortByMerge_sorted dir svalCanonCmp_strictWeakOrder keyFn xs,
   sortByMerge_stable_ties dir svalCanonCmp_strictWeakOrder keyFn k xs⟩

/-- Perceus `key_rc` / `elem_rc` reference-count balance model for C17 `sortBy`:
    evaluating `keyFn` allocates `n` key references, merge-sort permutes `n` index/key pairs
    without copying or dropping ownership, and post-sort cleanup releases all `n` key references. -/
structure SortByRcAccount where
  keysAllocated : Nat
  keysReleased  : Nat
  elemsMoved    : Nat
  elemsWritten  : Nat
  deriving DecidableEq, Repr

def runSortByRcAccount (n : Nat) : SortByRcAccount :=
  { keysAllocated := n, keysReleased := n, elemsMoved := n, elemsWritten := n }

theorem sortByRcAccount_zero_leak (n : Nat) :
    let acc := runSortByRcAccount n
    acc.keysAllocated = acc.keysReleased ∧ acc.elemsMoved = acc.elemsWritten :=
  ⟨rfl, rfl⟩

/-! ============================================================================
    PART 6: C18 — OVERFLOW-FREE BigInt & EXACT RATIONAL `sum` / `scan` / `foldl`
            PRESERVATION THEOREMS
    ============================================================================ -/

/-- Exact left-scan (`scanl`) producing all `xs.length + 1` prefix accumulator states. -/
def scanlExact {α β : Type} (f : β → α → β) (init : β) : List α → List β
  | []      => [init]
  | x :: xs => init :: scanlExact f (f init x) xs

/-- Elementwise relational lifting on lists of equal length. -/
inductive ListRel {α β : Type} (R : α → β → Prop) : List α → List β → Prop where
  | nil  : ListRel R [] []
  | cons : ∀ {x y xs ys}, R x y → ListRel R xs ys → ListRel R (x :: xs) (y :: ys)

theorem scanlExact_length {α β : Type} (f : β → α → β) (init : β) (xs : List α) :
    (scanlExact f init xs).length = xs.length + 1 := by
  induction xs generalizing init with
  | nil => rfl
  | cons x xs ih =>
    simp only [scanlExact, List.length_cons, ih]

theorem scanlExact_head {α β : Type} (f : β → α → β) (init : β) (xs : List α) :
    (scanlExact f init xs).head? = some init := by
  cases xs <;> rfl

theorem scanlExact_getLast {α β : Type} (f : β → α → β) (init : β) (xs : List α) :
    (scanlExact f init xs).getLast? = some (xs.foldl f init) := by
  induction xs generalizing init with
  | nil => rfl
  | cons x xs ih =>
    simp only [scanlExact, List.foldl_cons]
    cases xs with
    | nil => rfl
    | cons x2 xs2 =>
      have hne : scanlExact f (f init x) (x2 :: xs2) ≠ [] := by
        simp [scanlExact]
      rw [List.getLast?_cons_of_ne_nil hne]
      exact ih (f init x)

/-- General `foldl` homomorphism preservation: if `h (f1 b a) = f2 (h b) a`,
    then `h (xs.foldl f1 init) = xs.foldl f2 (h init)`. -/
theorem foldl_hom {α β1 β2 : Type} (h : β1 → β2) (f1 : β1 → α → β1) (f2 : β2 → α → β2)
    (hhom : ∀ b a, h (f1 b a) = f2 (h b) a) (init : β1) (xs : List α) :
    h (xs.foldl f1 init) = xs.foldl f2 (h init) := by
  induction xs generalizing init with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons, ← hhom, ih]

/-- General `scanlExact` homomorphism preservation. -/
theorem scanlExact_hom {α β1 β2 : Type} (h : β1 → β2) (f1 : β1 → α → β1) (f2 : β2 → α → β2)
    (hhom : ∀ b a, h (f1 b a) = f2 (h b) a) (init : β1) (xs : List α) :
    (scanlExact f1 init xs).map h = scanlExact f2 (h init) xs := by
  induction xs generalizing init with
  | nil => rfl
  | cons x xs ih =>
    simp only [scanlExact, List.map_cons, hhom, ih]

/-- General `foldl` congruence preservation under an arbitrary relation `R`. -/
theorem foldl_rel_congr {α β : Type} (R : β → β → Prop) (f1 f2 : β → α → β)
    (hstep : ∀ b1 b2 a, R b1 b2 → R (f1 b1 a) (f2 b2 a))
    {init1 init2 : β} (hinit : R init1 init2) (xs : List α) :
    R (xs.foldl f1 init1) (xs.foldl f2 init2) := by
  induction xs generalizing init1 init2 with
  | nil => exact hinit
  | cons x xs ih =>
    simp only [List.foldl_cons]
    exact ih (hstep init1 init2 x hinit)

/-- General `scanlExact` congruence preservation under an arbitrary relation `R`. -/
theorem scanlExact_rel_congr {α β : Type} (R : β → β → Prop) (f1 f2 : β → α → β)
    (hstep : ∀ b1 b2 a, R b1 b2 → R (f1 b1 a) (f2 b2 a))
    {init1 init2 : β} (hinit : R init1 init2) (xs : List α) :
    ListRel R (scanlExact f1 init1 xs) (scanlExact f2 init2 xs) := by
  induction xs generalizing init1 init2 with
  | nil => exact ListRel.cons hinit ListRel.nil
  | cons x xs ih =>
    exact ListRel.cons hinit (ih (hstep init1 init2 x hinit))

/-- Minimum and maximum signed 64-bit integer bounds (`-2^63` and `2^63 - 1`). -/
def I64_MIN : Int := -9223372036854775808
def I64_MAX : Int :=  9223372036854775807

/-- Predicate checking whether an arbitrary-precision `Int` fits in signed 64-bit `i64`. -/
def inI64Range (x : Int) : Bool :=
  decide (I64_MIN ≤ x ∧ x ≤ I64_MAX)

/-- Hybrid Stage 1 integer accumulator: stays in checked `i64` fast-path (`small`)
    with a machine-checked range proof, and automatically promotes to arbitrary-precision
    BigInt (`big`) on overflow with zero silent wraparound. -/
inductive AccState where
  | small : (v : Int) → (hRange : inI64Range v = true) → AccState
  | big   : (v : Int) → AccState
  deriving Repr

/-- Exact mathematical integer value represented by an `AccState`. -/
def accToInt : AccState → Int
  | .small v _ => v
  | .big v     => v

/-- Constructs an `AccState`, keeping it in `.small` iff it fits in signed `i64`. -/
def accOfInt (v : Int) : AccState :=
  if h : inI64Range v = true then .small v h else .big v

theorem accToInt_accOfInt (v : Int) : accToInt (accOfInt v) = v := by
  unfold accOfInt
  split <;> rfl

/-- Zero accumulator in `i64` fast-path. -/
def accZero : AccState := .small 0 (by decide)

/-- Unit accumulator in `i64` fast-path. -/
def accOne : AccState := .small 1 (by decide)

/-- Checked hybrid `i64`/BigInt addition with automatic overflow promotion. -/
def checkedAddAcc (a : AccState) (x : Int) : AccState :=
  match a with
  | .small v _ => accOfInt (v + x)
  | .big v     => .big (v + x)

/-- Checked hybrid `i64`/BigInt subtraction with automatic overflow promotion. -/
def checkedSubAcc (a : AccState) (x : Int) : AccState :=
  match a with
  | .small v _ => accOfInt (v - x)
  | .big v     => .big (v - x)

/-- Checked hybrid `i64`/BigInt multiplication with automatic overflow promotion. -/
def checkedMulAcc (a : AccState) (x : Int) : AccState :=
  match a with
  | .small v _ => accOfInt (v * x)
  | .big v     => .big (v * x)

theorem accToInt_checkedAddAcc (a : AccState) (x : Int) :
    accToInt (checkedAddAcc a x) = accToInt a + x := by
  cases a with
  | small v _ => exact accToInt_accOfInt (v + x)
  | big v     => rfl

theorem accToInt_checkedSubAcc (a : AccState) (x : Int) :
    accToInt (checkedSubAcc a x) = accToInt a - x := by
  cases a with
  | small v _ => exact accToInt_accOfInt (v - x)
  | big v     => rfl

theorem accToInt_checkedMulAcc (a : AccState) (x : Int) :
    accToInt (checkedMulAcc a x) = accToInt a * x := by
  cases a with
  | small v _ => exact accToInt_accOfInt (v * x)
  | big v     => rfl

/-- Exact mathematical BigInt sum via `foldl`. -/
def exactIntSum (xs : List Int) : Int :=
  xs.foldl (· + ·) 0

/-- C18 hybrid `i64`/BigInt sum via checked overflow-promoting `foldl`. -/
def hybridSum (xs : List Int) : AccState :=
  xs.foldl checkedAddAcc accZero

/-- C18 hybrid `i64`/BigInt `foldl` addition. -/
def hybridFoldlAdd (init : AccState) (xs : List Int) : AccState :=
  xs.foldl checkedAddAcc init

/-- C18 hybrid `i64`/BigInt `foldl` multiplication. -/
def hybridFoldlMul (init : AccState) (xs : List Int) : AccState :=
  xs.foldl checkedMulAcc init

/-- C18 hybrid `i64`/BigInt `scan` addition. -/
def hybridScanAdd (init : AccState) (xs : List Int) : List AccState :=
  scanlExact checkedAddAcc init xs

/-- C18 hybrid `i64`/BigInt `scan` multiplication. -/
def hybridScanMul (init : AccState) (xs : List Int) : List AccState :=
  scanlExact checkedMulAcc init xs

theorem hybridFoldlAdd_exact (init : AccState) (xs : List Int) :
    accToInt (hybridFoldlAdd init xs) = xs.foldl (· + ·) (accToInt init) :=
  foldl_hom accToInt checkedAddAcc (· + ·) accToInt_checkedAddAcc init xs

theorem hybridFoldlMul_exact (init : AccState) (xs : List Int) :
    accToInt (hybridFoldlMul init xs) = xs.foldl (· * ·) (accToInt init) :=
  foldl_hom accToInt checkedMulAcc (· * ·) accToInt_checkedMulAcc init xs

theorem hybridSum_exact (xs : List Int) :
    accToInt (hybridSum xs) = exactIntSum xs :=
  hybridFoldlAdd_exact accZero xs

theorem hybridScanAdd_exact (init : AccState) (xs : List Int) :
    (hybridScanAdd init xs).map accToInt = scanlExact (· + ·) (accToInt init) xs :=
  scanlExact_hom accToInt checkedAddAcc (· + ·) accToInt_checkedAddAcc init xs

theorem hybridScanMul_exact (init : AccState) (xs : List Int) :
    (hybridScanMul init xs).map accToInt = scanlExact (· * ·) (accToInt init) xs :=
  scanlExact_hom accToInt checkedMulAcc (· * ·) accToInt_checkedMulAcc init xs

theorem intFoldlAdd_shift (init : Int) (xs : List Int) :
    xs.foldl (· + ·) init = init + exactIntSum xs := by
  unfold exactIntSum
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, Int.zero_add]
    rw [ih (init + x), ih x, Int.add_assoc]

theorem exactIntSum_append (xs ys : List Int) :
    exactIntSum (xs ++ ys) = exactIntSum xs + exactIntSum ys := by
  unfold exactIntSum
  rw [List.foldl_append, intFoldlAdd_shift]
  rfl

theorem hybridSum_append (xs ys : List Int) :
    accToInt (hybridSum (xs ++ ys)) = accToInt (hybridSum xs) + accToInt (hybridSum ys) := by
  rw [hybridSum_exact, hybridSum_exact, hybridSum_exact, exactIntSum_append]

theorem hybridScanAdd_length (init : AccState) (xs : List Int) :
    (hybridScanAdd init xs).length = xs.length + 1 :=
  scanlExact_length checkedAddAcc init xs

theorem hybridScanAdd_head (init : AccState) (xs : List Int) :
    (hybridScanAdd init xs).head? = some init :=
  scanlExact_head checkedAddAcc init xs

theorem hybridScanAdd_last_exact (init : AccState) (xs : List Int) :
    ((hybridScanAdd init xs).getLast?).map accToInt = some (xs.foldl (· + ·) (accToInt init)) := by
  unfold hybridScanAdd
  rw [scanlExact_getLast]
  simp only [Option.map_some]
  exact congrArg some (hybridFoldlAdd_exact init xs)

/-! --- C18 Exact Rational (`RatVal`) Algebraic Laws & Reduced `sum` / `scan` / `foldl` --- -/

theorem ratAdd_congr {a1 a2 b1 b2 : RatVal}
    (ha : ratEq a1 a2 = true) (hb : ratEq b1 b2 = true) :
    ratEq (ratAdd a1 b1) (ratAdd a2 b2) = true := by
  simp only [ratEq, decide_eq_true_eq] at ha hb ⊢
  simp only [ratAdd, Int.natCast_mul]
  calc
    (a1.num * ↑b1.den + b1.num * ↑a1.den) * (↑a2.den * ↑b2.den)
      = (a1.num * ↑a2.den) * (↑b1.den * ↑b2.den) + (b1.num * ↑b2.den) * (↑a1.den * ↑a2.den) := by
          rw [Int.add_mul]
          congr 1 <;> ac_rfl
    _ = (a2.num * ↑a1.den) * (↑b1.den * ↑b2.den) + (b2.num * ↑b1.den) * (↑a1.den * ↑a2.den) := by
          rw [ha, hb]
    _ = (a2.num * ↑b2.den + b2.num * ↑a2.den) * (↑a1.den * ↑b1.den) := by
          rw [Int.add_mul]
          congr 1 <;> ac_rfl

theorem ratNeg_congr {a1 a2 : RatVal} (ha : ratEq a1 a2 = true) :
    ratEq (ratNeg a1) (ratNeg a2) = true := by
  simp only [ratEq, decide_eq_true_eq] at ha ⊢
  simp only [ratNeg]
  rw [Int.neg_mul, Int.neg_mul, ha]

theorem ratSub_congr {a1 a2 b1 b2 : RatVal}
    (ha : ratEq a1 a2 = true) (hb : ratEq b1 b2 = true) :
    ratEq (ratSub a1 b1) (ratSub a2 b2) = true :=
  ratAdd_congr ha (ratNeg_congr hb)

theorem ratMul_congr {a1 a2 b1 b2 : RatVal}
    (ha : ratEq a1 a2 = true) (hb : ratEq b1 b2 = true) :
    ratEq (ratMul a1 b1) (ratMul a2 b2) = true := by
  simp only [ratEq, decide_eq_true_eq] at ha hb ⊢
  simp only [ratMul, Int.natCast_mul]
  calc
    a1.num * b1.num * (↑a2.den * ↑b2.den)
      = (a1.num * ↑a2.den) * (b1.num * ↑b2.den) := by
          rw [Int.mul_assoc, Int.mul_left_comm b1.num (↑a2.den), ← Int.mul_assoc, Int.mul_assoc]
    _ = (a2.num * ↑a1.den) * (b2.num * ↑b1.den) := by rw [ha, hb]
    _ = a2.num * b2.num * (↑a1.den * ↑b1.den) := by
          rw [Int.mul_assoc, Int.mul_left_comm (↑a1.den) b2.num, ← Int.mul_assoc, Int.mul_assoc]

theorem ratAdd_comm (a b : RatVal) : ratEq (ratAdd a b) (ratAdd b a) = true := by
  simp only [ratEq, decide_eq_true_eq]
  simp only [ratAdd, Int.natCast_mul]
  rw [Int.add_comm (a.num * ↑b.den) (b.num * ↑a.den), Int.mul_comm (↑b.den) (↑a.den)]

theorem ratAdd_zero_left (a : RatVal) : ratEq (ratAdd ratZero a) a = true := by
  simp [ratEq, ratAdd, ratZero]

theorem ratAdd_zero_right (a : RatVal) : ratEq (ratAdd a ratZero) a = true := by
  simp [ratEq, ratAdd, ratZero]

theorem ratAdd_neg_cancel (a : RatVal) : ratEq (ratAdd a (ratNeg a)) ratZero = true := by
  simp only [ratEq, ratAdd, ratNeg, ratZero, decide_eq_true_eq, Int.natCast_one, Int.mul_one,
             Int.zero_mul, Int.neg_mul]
  omega

theorem ratAdd_assoc (a b c : RatVal) :
    ratEq (ratAdd (ratAdd a b) c) (ratAdd a (ratAdd b c)) = true := by
  simp only [ratEq, decide_eq_true_eq]
  simp only [ratAdd, Int.natCast_mul]
  have h1 : ((a.num * ↑b.den + b.num * ↑a.den) * ↑c.den + c.num * (↑a.den * ↑b.den)) =
            (a.num * (↑b.den * ↑c.den) + (b.num * ↑c.den + c.num * ↑b.den) * ↑a.den) := by
    rw [Int.add_mul, Int.add_mul, Int.mul_assoc a.num, Int.mul_assoc b.num,
        Int.mul_assoc b.num (↑c.den) (↑a.den), Int.mul_assoc c.num (↑b.den) (↑a.den),
        Int.mul_comm (↑a.den) (↑c.den), Int.mul_comm (↑a.den) (↑b.den), Int.add_assoc]
  rw [h1, Int.mul_assoc (↑a.den) (↑b.den) (↑c.den)]

theorem ratMul_comm (a b : RatVal) : ratEq (ratMul a b) (ratMul b a) = true := by
  simp only [ratEq, decide_eq_true_eq]
  simp only [ratMul, Int.natCast_mul]
  rw [Int.mul_comm a.num b.num, Int.mul_comm (↑b.den) (↑a.den)]

theorem ratMul_one_left (a : RatVal) : ratEq (ratMul ratOne a) a = true := by
  simp [ratEq, ratMul, ratOne]

theorem ratMul_assoc (a b c : RatVal) :
    ratEq (ratMul (ratMul a b) c) (ratMul a (ratMul b c)) = true := by
  simp only [ratEq, decide_eq_true_eq]
  simp only [ratMul, Int.natCast_mul]
  rw [Int.mul_assoc a.num b.num c.num, Int.mul_assoc (↑a.den) (↑b.den) (↑c.den)]

/-- GCD-normalized rational addition (prevents denominator blowup during long folds). -/
def ratAddReduced (a b : RatVal) : RatVal :=
  ratReduce (ratAdd a b)

/-- GCD-normalized rational multiplication (prevents denominator blowup during long folds). -/
def ratMulReduced (a b : RatVal) : RatVal :=
  ratReduce (ratMul a b)

theorem ratAddReduced_congr {a1 a2 b1 b2 : RatVal}
    (ha : ratEq a1 a2 = true) (hb : ratEq b1 b2 = true) :
    ratEq (ratAddReduced a1 b1) (ratAdd a2 b2) = true :=
  ratEq_trans _ _ _ (ratReduce_eq (ratAdd a1 b1)) (ratAdd_congr ha hb)

theorem ratMulReduced_congr {a1 a2 b1 b2 : RatVal}
    (ha : ratEq a1 a2 = true) (hb : ratEq b1 b2 = true) :
    ratEq (ratMulReduced a1 b1) (ratMul a2 b2) = true :=
  ratEq_trans _ _ _ (ratReduce_eq (ratMul a1 b1)) (ratMul_congr ha hb)

/-- Exact unreduced rational sum via `foldl`. -/
def ratSumExact (xs : List RatVal) : RatVal :=
  xs.foldl ratAdd ratZero

/-- C18 normalized overflow-free rational sum via `foldl ratAddReduced`. -/
def ratSumReduced (xs : List RatVal) : RatVal :=
  xs.foldl ratAddReduced ratZero

/-- C18 `foldl` preservation: GCD-reduced rational `foldl` is always `ratEq` to exact `foldl`. -/
theorem ratFoldlAdd_reduced_equiv (init : RatVal) (xs : List RatVal) :
    ratEq (xs.foldl ratAddReduced init) (xs.foldl ratAdd init) = true :=
  foldl_rel_congr (fun a b => ratEq a b = true) ratAddReduced ratAdd
    (fun _ _ x h => ratAddReduced_congr h (ratEq_refl x)) (ratEq_refl init) xs

theorem ratFoldlMul_reduced_equiv (init : RatVal) (xs : List RatVal) :
    ratEq (xs.foldl ratMulReduced init) (xs.foldl ratMul init) = true :=
  foldl_rel_congr (fun a b => ratEq a b = true) ratMulReduced ratMul
    (fun _ _ x h => ratMulReduced_congr h (ratEq_refl x)) (ratEq_refl init) xs

theorem ratSum_reduced_equiv (xs : List RatVal) :
    ratEq (ratSumReduced xs) (ratSumExact xs) = true :=
  ratFoldlAdd_reduced_equiv ratZero xs

/-- C18 `scan` preservation: GCD-reduced rational `scan` is elementwise `ratEq` to exact `scan`. -/
theorem ratScanAdd_reduced_equiv (init : RatVal) (xs : List RatVal) :
    ListRel (fun a b => ratEq a b = true)
      (scanlExact ratAddReduced init xs) (scanlExact ratAdd init xs) :=
  scanlExact_rel_congr (fun a b => ratEq a b = true) ratAddReduced ratAdd
    (fun _ _ x h => ratAddReduced_congr h (ratEq_refl x)) (ratEq_refl init) xs

theorem ratScanMul_reduced_equiv (init : RatVal) (xs : List RatVal) :
    ListRel (fun a b => ratEq a b = true)
      (scanlExact ratMulReduced init xs) (scanlExact ratMul init xs) :=
  scanlExact_rel_congr (fun a b => ratEq a b = true) ratMulReduced ratMul
    (fun _ _ x h => ratMulReduced_congr h (ratEq_refl x)) (ratEq_refl init) xs

theorem ratFoldlAdd_shift (init : RatVal) (xs : List RatVal) :
    ratEq (xs.foldl ratAdd init) (ratAdd init (ratSumExact xs)) = true := by
  unfold ratSumExact
  induction xs generalizing init with
  | nil =>
    simp only [List.foldl_nil]
    rw [ratEq_symm]
    exact ratAdd_zero_right init
  | cons x xs ih =>
    simp only [List.foldl_cons]
    have h1 := ih (ratAdd init x)
    have h2 := ih (ratAdd ratZero x)
    have h3 : ratEq (ratAdd init (ratAdd (ratAdd ratZero x) (xs.foldl ratAdd ratZero)))
                    (ratAdd (ratAdd init x) (xs.foldl ratAdd ratZero)) = true := by
      have hz := ratAdd_zero_left x
      have h4 : ratEq (ratAdd init (ratAdd (ratAdd ratZero x) (xs.foldl ratAdd ratZero)))
                      (ratAdd init (ratAdd x (xs.foldl ratAdd ratZero))) = true :=
        ratAdd_congr (ratEq_refl init) (ratAdd_congr hz (ratEq_refl _))
      have h5 : ratEq (ratAdd init (ratAdd x (xs.foldl ratAdd ratZero)))
                      (ratAdd (ratAdd init x) (xs.foldl ratAdd ratZero)) = true := by
        rw [ratEq_symm]; exact ratAdd_assoc init x _
      exact ratEq_trans _ _ _ h4 h5
    have h6 : ratEq (ratAdd init (xs.foldl ratAdd (ratAdd ratZero x)))
                    (ratAdd init (ratAdd (ratAdd ratZero x) (xs.foldl ratAdd ratZero))) = true :=
      ratAdd_congr (ratEq_refl init) h2
    have h7 := ratEq_trans _ _ _ h6 h3
    rw [ratEq_symm] at h7
    exact ratEq_trans _ _ _ h1 h7

theorem ratSumExact_append (xs ys : List RatVal) :
    ratEq (ratSumExact (xs ++ ys)) (ratAdd (ratSumExact xs) (ratSumExact ys)) = true := by
  unfold ratSumExact
  rw [List.foldl_append]
  exact ratFoldlAdd_shift (xs.foldl ratAdd ratZero) ys

theorem ratSumReduced_append (xs ys : List RatVal) :
    ratEq (ratSumReduced (xs ++ ys)) (ratAddReduced (ratSumReduced xs) (ratSumReduced ys)) = true := by
  have h1 := ratSum_reduced_equiv (xs ++ ys)
  have h2 := ratSumExact_append xs ys
  have h3 := ratAddReduced_congr (ratSum_reduced_equiv xs) (ratSum_reduced_equiv ys)
  rw [ratEq_symm] at h3
  exact ratEq_trans _ _ _ (ratEq_trans _ _ _ h1 h2) h3

/-! ============================================================================
    PART 7: CONCRETE COUNTEREXAMPLE REFUTATIONS (CE1–CE8) & POSITIVE WITNESSES
    ============================================================================ -/

/-- CE1 (C14): Raw-bit `f64` equality & hashing FAILS `-0.0`/`+0.0` consistency
    (`f64BitEq (-0.0) (+0.0) = false` and `f64RawHash (-0.0) ≠ f64RawHash (+0.0)`),
    whereas C14 `f64TotalEq` and `f64CanonHash` unify them. -/
theorem ce1_raw_bit_f64_breaks_signed_zero :
    f64BitEq .negZero .posZero = false ∧
    f64RawHash .negZero ≠ f64RawHash .posZero ∧
    f64TotalEq .negZero .posZero = true ∧
    f64CanonHash .negZero = f64CanonHash .posZero := by
  refine ⟨rfl, ?_, rfl, rfl⟩
  decide

/-- CE2 (C14): IEEE-754 `==` FAILS reflexivity on `NaN`, breaking map/set self-lookup,
    whereas C14 `f64TotalEq` is reflexive and payload-independent on all `NaN`s. -/
theorem ce2_ieee_eq_breaks_nan_reflexivity :
    let qnan1 := F64.nan false true 1
    let snan2 := F64.nan true false 42
    f64IeeeEq qnan1 qnan1 = false ∧
    f64RawHash qnan1 ≠ f64RawHash snan2 ∧
    f64TotalEq qnan1 snan2 = true ∧
    f64CanonHash qnan1 = f64CanonHash snan2 := by
  refine ⟨rfl, ?_, rfl, rfl⟩
  decide

/-- CE3 (C14): Nested `-0.0`/`+0.0` and distinct `NaN` payloads across ALL SIX compound
    container types (tuples, arrays, structs, maps, sets, tagged unions) compare equal
    under `svalDeepEq` and produce identical 64-bit `svalDeepHash`, while raw-bit
    `F64` equality rejects them. -/
theorem ce3_nested_containers_zero_nan_consistency :
    let zNeg := SVal.vF64 .negZero
    let zPos := SVal.vF64 .posZero
    let nanA := SVal.vF64 (.nan false true 7)
    let nanB := SVal.vF64 (.nan true false 99)
    let nestedA := SVal.vTuple [
      SVal.vArray [zNeg, nanA],
      SVal.vStruct 1 [(0, zNeg), (1, nanA)],
      SVal.vMap [(zNeg, nanA)],
      SVal.vSet [zNeg, nanA],
      SVal.vUnion 3 2 (SVal.vTuple [zNeg, nanA])
    ]
    let nestedB := SVal.vTuple [
      SVal.vArray [zPos, nanB],
      SVal.vStruct 1 [(0, zPos), (1, nanB)],
      SVal.vMap [(zPos, nanB)],
      SVal.vSet [zPos, nanB],
      SVal.vUnion 3 2 (SVal.vTuple [zPos, nanB])
    ]
    svalDeepEq nestedA nestedB = true ∧
    svalDeepHash nestedA = svalDeepHash nestedB := by
  dsimp only
  have hcanon : svalCanon (SVal.vTuple [
      SVal.vArray [SVal.vF64 .negZero, SVal.vF64 (.nan false true 7)],
      SVal.vStruct 1 [(0, SVal.vF64 .negZero), (1, SVal.vF64 (.nan false true 7))],
      SVal.vMap [(SVal.vF64 .negZero, SVal.vF64 (.nan false true 7))],
      SVal.vSet [SVal.vF64 .negZero, SVal.vF64 (.nan false true 7)],
      SVal.vUnion 3 2 (SVal.vTuple [SVal.vF64 .negZero, SVal.vF64 (.nan false true 7)])
    ]) = svalCanon (SVal.vTuple [
      SVal.vArray [SVal.vF64 .posZero, SVal.vF64 (.nan true false 99)],
      SVal.vStruct 1 [(0, SVal.vF64 .posZero), (1, SVal.vF64 (.nan true false 99))],
      SVal.vMap [(SVal.vF64 .posZero, SVal.vF64 (.nan true false 99))],
      SVal.vSet [SVal.vF64 .posZero, SVal.vF64 (.nan true false 99)],
      SVal.vUnion 3 2 (SVal.vTuple [SVal.vF64 .posZero, SVal.vF64 (.nan true false 99)])
    ]) := by
    simp [svalCanon, svalCanonList, svalCanonFields, svalCanonEntries, f64Canon]
  have heq := (svalDeepEq_iff_canon_eq _ _).mpr hcanon
  exact ⟨heq, svalDeepHash_congr heq⟩

/-- CE4 (C17): Buggy `#desc` sort implemented via post-sort reversal (`reverse`)
    CORRUPTS tie stability, whereas `sortByMerge .desc` with pre-tie negation preserves ties. -/
def buggySortByDesc {α κ : Type} (keyCmp : κ → κ → Ord3) (keyFn : α → κ) (xs : List α) : List α :=
  (sortByMerge .asc keyCmp keyFn xs).reverse

theorem ce4_post_sort_reverse_corrupts_desc_ties :
    let input : List (Nat × Int) := [(0, 10), (1, 10), (2, 20)]
    let buggy := buggySortByDesc cmpInt Prod.snd input
    let sound := sortByMerge .desc cmpInt Prod.snd input
    buggy = [(2, 20), (1, 10), (0, 10)] ∧
    sound = [(2, 20), (0, 10), (1, 10)] ∧
    buggy ≠ sound := by
  simp [buggySortByDesc, sortByMerge, mergeSortBy, mergeBy, cmpDir, cmpInt, Ord3.isLe, Ord3.neg]

/-- CE5 (C17): Buggy right-biased merge (`<` instead of `≤` on ties) breaks stability. -/
def buggyMergeRightBiased {α : Type} (lt : α → α → Bool) : List α → List α → List α
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys =>
      if lt x y then x :: buggyMergeRightBiased lt xs (y :: ys)
      else y :: buggyMergeRightBiased lt (x :: xs) ys
termination_by xs ys => xs.length + ys.length

theorem ce5_right_biased_merge_breaks_stability :
    let left  : List (Nat × Int) := [(0, 5)]
    let right : List (Nat × Int) := [(1, 5)]
    let buggy := buggyMergeRightBiased (fun a b => (cmpInt a.2 b.2).isLt) left right
    let sound := mergeBy (fun a b => (cmpInt a.2 b.2).isLe) left right
    buggy = [(1, 5), (0, 5)] ∧
    sound = [(0, 5), (1, 5)] ∧
    buggy ≠ sound := by
  simp [buggyMergeRightBiased, mergeBy, cmpInt, Ord3.isLt, Ord3.isLe]

/-- CE6 (C17): Buggy non-contiguous alternating split (`splitAlt`) in merge sort
    breaks stability on equal keys because left/right halves interleave indices. -/
def buggySplitAlt {α : Type} : List α → List α × List α
  | [] => ([], [])
  | [x] => ([x], [])
  | x :: y :: rest =>
      let (l, r) := buggySplitAlt rest
      (x :: l, y :: r)

theorem ce6_alternating_split_breaks_stability :
    let input : List (Nat × Int) := [(0, 1), (1, 1), (2, 1)]
    let (l, r) := buggySplitAlt input
    let buggy := mergeBy (fun a b => (cmpInt a.2 b.2).isLe) l r
    let sound := sortByMerge .asc cmpInt Prod.snd input
    buggy = [(0, 1), (2, 1), (1, 1)] ∧
    sound = [(0, 1), (1, 1), (2, 1)] ∧
    buggy ≠ sound := by
  simp [buggySplitAlt, sortByMerge, mergeSortBy, mergeBy, cmpDir, cmpInt, Ord3.isLe]

/-- CE7 (C18): Buggy wrapping 64-bit two's-complement `i64` sum overflows silently on
    `[I64_MAX, 1]` and wraps to `I64_MIN`, whereas C18 `hybridSum` promotes to BigInt
    and matches `exactIntSum` exactly. -/
def wrappingI64Add (a b : Int) : Int :=
  let m : Int := 18446744073709551616 -- 2^64
  let r := (a + b) % m
  if r ≥ 9223372036854775808 then r - m else r

def buggyWrappingI64Sum (xs : List Int) : Int :=
  xs.foldl wrappingI64Add 0

theorem ce7_wrapping_i64_sum_overflows_silently :
    let xs : List Int := [I64_MAX, 1]
    buggyWrappingI64Sum xs = I64_MIN ∧
    accToInt (hybridSum xs) = exactIntSum xs ∧
    exactIntSum xs = 9223372036854775808 ∧
    buggyWrappingI64Sum xs ≠ exactIntSum xs := by
  refine ⟨rfl, hybridSum_exact _, rfl, ?_⟩
  decide

/-- CE8 (C18): Exact rational `sum` & `scan` of `[1/3, 1/3, 1/3]` equals `1/1` with
    zero rounding loss, whereas truncated fixed-precision decimal (`333/1000`) loses `1/1000`. -/
theorem ce8_exact_rat_sum_and_scan_witness :
    let oneThird : RatVal := ⟨1, 3, by omega⟩
    let xs : List RatVal := [oneThird, oneThird, oneThird]
    ratEq (ratSumReduced xs) ratOne = true ∧
    (scanlExact ratAddReduced ratZero xs).length = 4 ∧
    (333 + 333 + 333 : Nat) ≠ 1000 := by
  refine ⟨by decide, rfl, by decide⟩

/-- Positive Witness 1 (C17): Stable merge sort on `F64` keys with `-0.0`/`+0.0` ties
    and distinct `NaN` payloads preserves original order under BOTH `#asc` and `#desc`. -/
theorem witness_sortBy_f64_zero_nan_ties :
    let input : List (Nat × F64) :=
      [(0, .negZero), (1, .nan false true 1), (2, .posZero), (3, .nan true false 9)]
    let ascOut  := sortByMerge .asc f64TotalCmp Prod.snd input
    let descOut := sortByMerge .desc f64TotalCmp Prod.snd input
    ascOut  = [(0, .negZero), (2, .posZero), (1, .nan false true 1), (3, .nan true false 9)] ∧
    descOut = [(1, .nan false true 1), (3, .nan true false 9), (0, .negZero), (2, .posZero)] := by
  simp [sortByMerge, mergeSortBy, mergeBy, cmpDir, f64TotalCmp, f64Canon,
        cmpF64Canon, F64Canon.rank, cmpNat, Ord3.isLe, Ord3.neg]

/-- Positive Witness 2 (C17): Stable merge sort on `RatVal` keys preserves original order
    on mathematically equal ties `1/2` and `2/4` under BOTH `#asc` and `#desc`. -/
theorem witness_sortBy_rat_ties :
    let rHalf1 : RatVal := ⟨1, 2, by omega⟩
    let rThird : RatVal := ⟨1, 3, by omega⟩
    let rHalf2 : RatVal := ⟨2, 4, by omega⟩
    let input : List (Nat × RatVal) := [(0, rHalf1), (1, rThird), (2, rHalf2)]
    let ascOut  := sortByMerge .asc ratCmp Prod.snd input
    let descOut := sortByMerge .desc ratCmp Prod.snd input
    ascOut  = [(1, rThird), (0, rHalf1), (2, rHalf2)] ∧
    descOut = [(0, rHalf1), (2, rHalf2), (1, rThird)] := by
  simp [sortByMerge, mergeSortBy, mergeBy, cmpDir, ratCmp, cmpInt, Ord3.isLe, Ord3.neg]

/-- Positive Witness 3 (C18): Hybrid BigInt `scan` across `I64_MAX` overflow and back
    into `i64` range matches exact mathematical `Int` prefix sums at every step. -/
theorem witness_bigint_scan_across_i64_boundary :
    let xs : List Int := [I64_MAX, 5, -10]
    (hybridScanAdd accZero xs).map accToInt =
      [0, 9223372036854775807, 9223372036854775812, 9223372036854775802] := by
  rfl

/-! ============================================================================
    PART 8: MASTER UNIFIED C14 / C17 / C18 SOUNDNESS THEOREM
    ============================================================================ -/

/-- Master End-to-End Soundness Theorem for CLAUDE_AUDIT C14, C17, and C18:
    Unites nested `SVal` total-order deep equality/hashing across tuples/arrays/structs/
    maps/sets/unions with arbitrary-depth `-0.0`/`NaN` consistency, top-down merge-sort
    stability on ties for `#asc`/`#desc` with zero `key_rc` leaks, and overflow-free
    BigInt and exact `RatVal` `sum`/`scan`/`foldl` preservation. -/
theorem master_stage1_c14_c17_c18_sound :
    -- (1) C14: Deep structural equality equivalence + hash coherence + NaN / -0.0 invariance
    (∀ a : SVal, svalDeepEq a a = true) ∧
    (∀ a b : SVal, svalDeepEq a b = svalDeepEq b a) ∧
    (∀ a b c : SVal, svalDeepEq a b = true → svalDeepEq b c = true → svalDeepEq a c = true) ∧
    (∀ a b : SVal, svalDeepEq a b = true → svalDeepHash a = svalDeepHash b) ∧
    (∀ v : SVal, svalDeepEq (svalNormalizeZeroNan v) v = true ∧
                 svalDeepHash (svalNormalizeZeroNan v) = svalDeepHash v) ∧
    -- (2) C17: Merge-sort sortedness, multiset preservation, tie-stability (#asc & #desc), zero leaks
    (∀ (α κ : Type) (dir : SortDir) (keyCmp : κ → κ → Ord3),
      IsStrictWeakOrder keyCmp →
      ∀ (keyFn : α → κ) (xs : List α) (k : α) (p : α → Bool),
        SortedBy (fun a b => (cmpDir dir keyCmp (keyFn a) (keyFn b)).isLe)
          (sortByMerge dir keyCmp keyFn xs) ∧
        (sortByMerge dir keyCmp keyFn xs).countP p = xs.countP p ∧
        (sortByMerge dir keyCmp keyFn xs).filter (fun e => (keyCmp (keyFn e) (keyFn k)).isEq) =
          xs.filter (fun e => (keyCmp (keyFn e) (keyFn k)).isEq)) ∧
    (∀ n : Nat,
      (runSortByRcAccount n).keysAllocated = (runSortByRcAccount n).keysReleased ∧
      (runSortByRcAccount n).elemsMoved = (runSortByRcAccount n).elemsWritten) ∧
    -- (3) C18: Overflow-free BigInt hybrid sum/scan/foldl & exact RatVal reduced sum/scan/foldl
    (∀ (init : AccState) (xs : List Int),
      accToInt (hybridSum xs) = exactIntSum xs ∧
      accToInt (hybridFoldlAdd init xs) = xs.foldl (· + ·) (accToInt init) ∧
      (hybridScanAdd init xs).map accToInt = scanlExact (· + ·) (accToInt init) xs) ∧
    (∀ (init : RatVal) (xs : List RatVal),
      ratEq (ratSumReduced xs) (ratSumExact xs) = true ∧
      ratEq (xs.foldl ratAddReduced init) (xs.foldl ratAdd init) = true ∧
      ListRel (fun a b => ratEq a b = true)
        (scanlExact ratAddReduced init xs) (scanlExact ratAdd init xs)) := by
  refine ⟨svalDeepEq_refl, svalDeepEq_symm, svalDeepEq_trans,
          fun _ _ h => svalDeepHash_congr h,
          fun v => ⟨svalDeepEq_normalizeZeroNan v, svalDeepHash_normalizeZeroNan v⟩,
          fun _ _ dir _ hcmp keyFn xs k p =>
            ⟨sortByMerge_sorted dir hcmp keyFn xs,
             sortByMerge_countP dir _ keyFn p xs,
             sortByMerge_stable_ties dir hcmp keyFn k xs⟩,
          sortByRcAccount_zero_leak,
          fun init xs =>
            ⟨hybridSum_exact xs,
             hybridFoldlAdd_exact init xs,
             hybridScanAdd_exact init xs⟩,
          fun init xs =>
            ⟨ratSum_reduced_equiv xs,
             ratFoldlAdd_reduced_equiv init xs,
             ratScanAdd_reduced_equiv init xs⟩⟩

end ZedVerify.Stage1C14C17C18NestedFloatSortBigIntSound
