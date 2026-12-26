/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proof:
  IEEE-754 `f64` Total-Order Sorting (`-0.0 < +0.0`, Canonical NaN) vs Value Equality
  (`-0.0 == +0.0`) Soundness, Permutation Determinism, and IEEE 754-2019
  `minimum` / `maximum` Commutativity (CLAUDE_AUDIT C57 / C58)

  Scope:
  1. Constructive canonical IEEE-754 binary64 value domain `CanonF64` distinguishing
     `-Inf`, negative finite non-zero values, `-0.0`, `+0.0`, positive finite non-zero
     values, `+Inf`, and canonical positive quiet NaN (`+0x7ff8000000000000`), together
     with bit-level decoding (`decodeCanonF64`) and the 64-bit IEEE-754 `totalOrder` key
     (`ieeeTotalOrderKey`).
  2. Formal proof that `totalLe` / `totalLt` / `totalCmp` form a strict total order
     (reflexive, antisymmetric, transitive, total, trichotomous) agreeing exactly with
     `ieeeTotalOrderKey`, with `-0.0 < +0.0` and `x < canonNaN` for all non-NaN `x`.
  3. Formal separation from IEEE-754 value equality (`valEq`) and value ordering (`valLe`):
     `valEq (-0.0) (+0.0) = true` while `-0.0 ≠ +0.0`, and `valEq canonNaN canonNaN = false`.
  4. Executable total-order sort (`totalSort`) with full proofs of sortedness, multiset
     permutation preservation, uniqueness of sorted permutations, idempotence, and
     complete permutation determinism across all input permutations (including lists
     containing both `-0.0` and `+0.0`, where `-0.0` always precedes `+0.0`).
  5. IEEE 754-2019 `minimum`, `maximum`, `minimumNumber`, and `maximumNumber` with proofs
     of exact bit-level commutativity, associativity, idempotence, signed-zero ordering,
     symmetric NaN propagation, and negation duality.
  6. Concrete negative-control refutation theorems (`¬ ...`) proving that value-ordered
     sorting (`buggyValSort`) is non-deterministic across `[-0.0, +0.0]` permutations,
     `valLe` fails antisymmetry and totality, `valEq` fails reflexivity, and naive
     `min`/`max` (`buggyNaiveMin`/`buggyNaiveMax`) fail commutativity.
  7. Executable `rfl` / `decide` witnesses and zero-trust `#print axioms` audit.

  Standalone (zero imports beyond Lean 4 `Init`), zero-trust checked with:
    lean --trust=0 -DwarningAsError=true verify/lean/Ieee754TotalOrderNegZeroSortSound.lean
-/

namespace ZedVerify.Ieee754TotalOrderNegZeroSortSound

/-! ## Section 1: Canonical IEEE-754 `f64` Domain & Bit-Level Decoding -/

/-- Canonical positive quiet NaN bit pattern (`+0x7ff8000000000000`). -/
def CANON_F64_NAN_BITS : UInt64 := 0x7ff8000000000000

/-- IEEE-754 `f64` `+Inf` (`0x7ff0000000000000`). -/
def F64_POS_INF_BITS : UInt64 := 0x7ff0000000000000

/-- IEEE-754 `f64` `-Inf` (`0xfff0000000000000`). -/
def F64_NEG_INF_BITS : UInt64 := 0xfff0000000000000

/-- IEEE-754 `f64` `+0.0` (`0x0000000000000000`). -/
def F64_POS_ZERO_BITS : UInt64 := 0x0000000000000000

/-- IEEE-754 `f64` `-0.0` (`0x8000000000000000`). -/
def F64_NEG_ZERO_BITS : UInt64 := 0x8000000000000000

/-- IEEE-754 `f64` `+1.0` (`0x3ff0000000000000`). -/
def F64_POS_ONE_BITS : UInt64 := 0x3ff0000000000000

/-- IEEE-754 `f64` `-1.0` (`0xbff0000000000000`). -/
def F64_NEG_ONE_BITS : UInt64 := 0xbff0000000000000

/-- x86-64 default negative quiet NaN (`0xfff8000000000000`). -/
def X86_NEG_NAN_BITS : UInt64 := 0xfff8000000000000

/-- 2^63 (sign bit threshold). -/
def F64_SIGN_POW : Nat := 9223372036854775808

/-- 2^64 (full 64-bit modulus). -/
def F64_BITS_MOD : Nat := 18446744073709551616

/-- Magnitude of `+Inf` (`0x7ff0000000000000`). -/
def F64_POS_INF_NAT : Nat := 9218868437227405312

/-- Canonical NaN magnitude (`0x7ff8000000000000`). -/
def F64_CANON_NAN_NAT : Nat := 9221120237041090560

/-- Canonical IEEE-754 binary64 value domain with all NaNs normalized to `canonNaN`.
    - `negFin mag`: negative finite non-zero value with magnitude `mag` (larger `mag` = more negative)
    - `posFin mag`: positive finite non-zero value with magnitude `mag` (larger `mag` = more positive) -/
inductive CanonF64 where
  | negInf
  | negFin (mag : Nat)
  | negZero
  | posZero
  | posFin (mag : Nat)
  | posInf
  | canonNaN
  deriving Repr, DecidableEq

/-- Lower 63-bit magnitude field of a raw `UInt64` bit pattern. -/
def absBits (x : UInt64) : Nat :=
  x.toNat % F64_SIGN_POW

/-- Sign bit of a raw `UInt64` bit pattern (`true` iff negative). -/
def signBit (x : UInt64) : Bool :=
  decide (x.toNat ≥ F64_SIGN_POW)

/-- True iff `x` is any IEEE-754 `f64` NaN bit pattern (quiet or signaling, either sign). -/
def isNaNBits (x : UInt64) : Bool :=
  decide (absBits x > F64_POS_INF_NAT)

/-- Normalizes any NaN bit pattern to `CANON_F64_NAN_BITS`; preserves all non-NaN bits. -/
def canonBits (x : UInt64) : UInt64 :=
  if isNaNBits x then CANON_F64_NAN_BITS else x

/-- Decodes a raw 64-bit IEEE-754 bit pattern into `CanonF64`, collapsing all NaNs to `canonNaN`. -/
def decodeCanonF64 (x : UInt64) : CanonF64 :=
  let m := absBits x
  if m > F64_POS_INF_NAT then .canonNaN
  else if m = F64_POS_INF_NAT then
    if signBit x then .negInf else .posInf
  else if m = 0 then
    if signBit x then .negZero else .posZero
  else
    if signBit x then .negFin m else .posFin m

/-- Monotonic 64-bit unsigned IEEE-754 `totalOrder` key after canonical NaN normalization.
    Matches the standard bit-flip transform:
    - negative values (`sign = 1`): `(2^64 - 1) - c.toNat` (bitwise NOT)
    - non-negative values (`sign = 0`): `c.toNat + 2^63` (flip sign bit) -/
def ieeeTotalOrderKey (x : UInt64) : Nat :=
  let c := canonBits x
  if signBit c then (F64_BITS_MOD - 1) - c.toNat
  else c.toNat + F64_SIGN_POW

/-- Magnitude validity predicate for IEEE-754 binary64 values decoded from `UInt64`. -/
def ValidF64Mag : CanonF64 → Prop
  | .negFin m => 1 ≤ m ∧ m < F64_POS_INF_NAT
  | .posFin m => 1 ≤ m ∧ m < F64_POS_INF_NAT
  | _ => True

/-- Symbolic total-order key on `CanonF64` matching `ieeeTotalOrderKey`. -/
def canonKey : CanonF64 → Nat
  | .negInf => (F64_SIGN_POW - 1) - F64_POS_INF_NAT
  | .negFin m => (F64_SIGN_POW - 1) - m
  | .negZero => F64_SIGN_POW - 1
  | .posZero => F64_SIGN_POW
  | .posFin m => F64_SIGN_POW + m
  | .posInf => F64_SIGN_POW + F64_POS_INF_NAT
  | .canonNaN => F64_SIGN_POW + F64_CANON_NAN_NAT

/-- Predicate testing whether a `CanonF64` value is canonical NaN. -/
def isNaN : CanonF64 → Bool
  | .canonNaN => true
  | _ => false

/-- Predicate testing whether a `CanonF64` value is signed zero (`-0.0` or `+0.0`). -/
def isZero : CanonF64 → Bool
  | .negZero => true
  | .posZero => true
  | _ => false

/-- IEEE-754 unary negation on `CanonF64` (flips sign bit on non-NaNs, preserves `canonNaN`). -/
def neg : CanonF64 → CanonF64
  | .negInf => .posInf
  | .negFin m => .posFin m
  | .negZero => .posZero
  | .posZero => .negZero
  | .posFin m => .negFin m
  | .posInf => .negInf
  | .canonNaN => .canonNaN

theorem uint64_toNat_lt (x : UInt64) : x.toNat < F64_BITS_MOD := by
  simpa [F64_BITS_MOD] using x.toBitVec.isLt

theorem canonBits_nan_eq (x : UInt64) (h : isNaNBits x = true) :
    canonBits x = CANON_F64_NAN_BITS := by
  simp [canonBits, h]

theorem decodeCanonF64_nan_eq (x : UInt64) (h : isNaNBits x = true) :
    decodeCanonF64 x = .canonNaN := by
  have hm : absBits x > F64_POS_INF_NAT := by simpa [isNaNBits] using h
  simp [decodeCanonF64, hm]

theorem decodeCanonF64_canonBits (x : UInt64) :
    decodeCanonF64 (canonBits x) = decodeCanonF64 x := by
  unfold canonBits
  split
  · rename_i h
    have h1 : decodeCanonF64 x = .canonNaN := decodeCanonF64_nan_eq x h
    rw [h1]
    decide
  · rfl

theorem decodeCanonF64_validMag (x : UInt64) : ValidF64Mag (decodeCanonF64 x) := by
  unfold decodeCanonF64
  dsimp only
  split
  · trivial
  · split
    · split <;> trivial
    · split
      · split <;> trivial
      · split <;> simp only [ValidF64Mag] <;> omega

theorem ieeeTotalOrderKey_eq_canonKey (x : UInt64) :
    ieeeTotalOrderKey x = canonKey (decodeCanonF64 x) := by
  have hx := uint64_toNat_lt x
  unfold ieeeTotalOrderKey canonBits decodeCanonF64
  by_cases hnan : absBits x > F64_POS_INF_NAT
  · have hnanB : isNaNBits x = true := by simp [isNaNBits, hnan]
    simp only [hnanB, hnan, ↓reduceIte, canonKey, signBit, CANON_F64_NAN_BITS,
      F64_SIGN_POW, F64_CANON_NAN_NAT]
    decide
  · have hnanB : isNaNBits x = false := by simp [isNaNBits, hnan]
    simp only [hnanB, hnan, Bool.false_eq_true, ↓reduceIte]
    by_cases hinf : absBits x = F64_POS_INF_NAT
    · simp only [hinf, ↓reduceIte]
      by_cases hs : x.toNat ≥ F64_SIGN_POW
      · have hsB : signBit x = true := by simp [signBit, hs]
        simp only [hsB, ↓reduceIte, canonKey]
        simp only [absBits, F64_SIGN_POW, F64_BITS_MOD, F64_POS_INF_NAT] at hinf hs hx ⊢
        omega
      · have hsB : signBit x = false := by simp [signBit, hs]
        simp only [hsB, Bool.false_eq_true, ↓reduceIte, canonKey]
        simp only [absBits, F64_SIGN_POW, F64_POS_INF_NAT] at hinf hs hx ⊢
        omega
    · simp only [hinf, ↓reduceIte]
      by_cases hz : absBits x = 0
      · simp only [hz, ↓reduceIte]
        by_cases hs : x.toNat ≥ F64_SIGN_POW
        · have hsB : signBit x = true := by simp [signBit, hs]
          simp only [hsB, ↓reduceIte, canonKey]
          simp only [absBits, F64_SIGN_POW, F64_BITS_MOD] at hz hs hx ⊢
          omega
        · have hsB : signBit x = false := by simp [signBit, hs]
          simp only [hsB, Bool.false_eq_true, ↓reduceIte, canonKey]
          simp only [absBits, F64_SIGN_POW] at hz hs hx ⊢
          omega
      · simp only [hz, ↓reduceIte]
        by_cases hs : x.toNat ≥ F64_SIGN_POW
        · have hsB : signBit x = true := by simp [signBit, hs]
          simp only [hsB, ↓reduceIte, canonKey]
          simp only [absBits, F64_SIGN_POW, F64_BITS_MOD] at hs hx ⊢
          omega
        · have hsB : signBit x = false := by simp [signBit, hs]
          simp only [hsB, Bool.false_eq_true, ↓reduceIte, canonKey]
          simp only [absBits, F64_SIGN_POW] at hs hx ⊢
          omega

theorem neg_neg (a : CanonF64) : neg (neg a) = a := by
  cases a <;> rfl

/-! ## Section 2: IEEE-754 Total Order vs Value Equality -/

/-- Coarse order stratum of a `CanonF64` value (`0..6`). -/
def rank : CanonF64 → Nat
  | .negInf => 0
  | .negFin _ => 1
  | .negZero => 2
  | .posZero => 3
  | .posFin _ => 4
  | .posInf => 5
  | .canonNaN => 6

/-- Within-stratum order coordinate (reversed for `negFin` since larger magnitude is more negative). -/
def subrank : CanonF64 → Int
  | .negInf => 0
  | .negFin m => -(m : Int)
  | .negZero => 0
  | .posZero => 0
  | .posFin m => (m : Int)
  | .posInf => 0
  | .canonNaN => 0

/-- Executable IEEE-754 total-order `≤` predicate on `CanonF64` (`-0.0 < +0.0`, `canonNaN` top). -/
def totalLe (a b : CanonF64) : Bool :=
  decide (rank a < rank b ∨ (rank a = rank b ∧ subrank a ≤ subrank b))

/-- Executable IEEE-754 strict total-order `<` predicate on `CanonF64`. -/
def totalLt (a b : CanonF64) : Bool :=
  decide (rank a < rank b ∨ (rank a = rank b ∧ subrank a < subrank b))

/-- Executable three-way IEEE-754 total-order comparator on `CanonF64`. -/
def totalCmp (a b : CanonF64) : Ordering :=
  if totalLt a b then .lt
  else if a = b then .eq
  else .gt

/-- IEEE-754 value equality (`==`): `-0.0 == +0.0`, `NaN != NaN`. -/
def valEq (a b : CanonF64) : Bool :=
  match a, b with
  | .canonNaN, _ => false
  | _, .canonNaN => false
  | .negZero, .posZero => true
  | .posZero, .negZero => true
  | x, y => decide (x = y)

/-- IEEE-754 strict value comparison (`<`): `NaN` is unordered, `-0.0 < +0.0` is `false`. -/
def valLt (a b : CanonF64) : Bool :=
  match a, b with
  | .canonNaN, _ => false
  | _, .canonNaN => false
  | .negZero, .posZero => false
  | .posZero, .negZero => false
  | x, y => totalLt x y

/-- IEEE-754 value comparison (`<=`): `a < b ∨ a == b` (unordered on `NaN`, ties `-0.0` and `+0.0`). -/
def valLe (a b : CanonF64) : Bool :=
  valLt a b || valEq a b

theorem rank_subrank_injective {a b : CanonF64}
    (hr : rank a = rank b) (hs : subrank a = subrank b) : a = b := by
  cases a <;> cases b <;> simp [rank, subrank] at hr hs ⊢ <;> omega

theorem totalLe_iff (a b : CanonF64) :
    totalLe a b = true ↔ rank a < rank b ∨ (rank a = rank b ∧ subrank a ≤ subrank b) := by
  simp [totalLe]

theorem totalLt_iff (a b : CanonF64) :
    totalLt a b = true ↔ rank a < rank b ∨ (rank a = rank b ∧ subrank a < subrank b) := by
  simp [totalLt]

theorem totalLe_refl (a : CanonF64) : totalLe a a = true := by
  rw [totalLe_iff]
  exact Or.inr ⟨rfl, Int.le_refl _⟩

theorem totalLe_antisymm {a b : CanonF64}
    (hab : totalLe a b = true) (hba : totalLe b a = true) : a = b := by
  rw [totalLe_iff] at hab hba
  have hr : rank a = rank b := by omega
  have hs : subrank a = subrank b := by omega
  exact rank_subrank_injective hr hs

theorem totalLe_trans {a b c : CanonF64}
    (hab : totalLe a b = true) (hbc : totalLe b c = true) : totalLe a c = true := by
  rw [totalLe_iff] at hab hbc ⊢
  omega

theorem totalLe_total (a b : CanonF64) : totalLe a b = true ∨ totalLe b a = true := by
  rw [totalLe_iff, totalLe_iff]
  omega

theorem totalLe_false_iff_totalLt (a b : CanonF64) :
    totalLe a b = false ↔ totalLt b a = true := by
  constructor
  · intro h
    rw [totalLt_iff]
    have hnot : ¬ (rank a < rank b ∨ (rank a = rank b ∧ subrank a ≤ subrank b)) := by
      intro hle
      have : totalLe a b = true := (totalLe_iff a b).2 hle
      rw [this] at h
      cases h
    omega
  · intro h
    rw [totalLt_iff] at h
    cases hle : totalLe a b with
    | false => rfl
    | true =>
      rw [totalLe_iff] at hle
      omega

theorem totalLt_irrefl (a : CanonF64) : totalLt a a = false := by
  cases h : totalLt a a with
  | false => rfl
  | true =>
    rw [totalLt_iff] at h
    omega

theorem totalLt_asymm {a b : CanonF64} (hab : totalLt a b = true) : totalLt b a = false := by
  rw [totalLt_iff] at hab
  cases hba : totalLt b a with
  | false => rfl
  | true =>
    rw [totalLt_iff] at hba
    omega

theorem totalLt_trans {a b c : CanonF64}
    (hab : totalLt a b = true) (hbc : totalLt b c = true) : totalLt a c = true := by
  rw [totalLt_iff] at hab hbc ⊢
  omega

theorem totalLt_trichotomy (a b : CanonF64) :
    totalLt a b = true ∨ a = b ∨ totalLt b a = true := by
  by_cases hlt : totalLt a b = true
  · exact Or.inl hlt
  · by_cases heq : a = b
    · exact Or.inr (Or.inl heq)
    · right; right
      rw [totalLt_iff]
      have hnot : ¬ (rank a < rank b ∨ (rank a = rank b ∧ subrank a < subrank b)) := by
        intro h
        exact hlt ((totalLt_iff a b).2 h)
      have hneq : ¬ (rank a = rank b ∧ subrank a = subrank b) := by
        intro ⟨hr, hs⟩
        exact heq (rank_subrank_injective hr hs)
      omega

theorem totalLt_implies_totalLe {a b : CanonF64} (h : totalLt a b = true) :
    totalLe a b = true := by
  rw [totalLt_iff] at h
  rw [totalLe_iff]
  omega

theorem totalCmp_eq_iff (a b : CanonF64) : totalCmp a b = .eq ↔ a = b := by
  unfold totalCmp
  by_cases hlt : totalLt a b = true
  · simp [hlt]
    intro heq
    subst heq
    have hirr := totalLt_irrefl a
    rw [hlt] at hirr
    cases hirr
  · by_cases heq : a = b
    · subst heq
      simp [totalLt_irrefl]
    · simp [hlt, heq]

theorem totalLe_iff_totalCmp_ne_gt (a b : CanonF64) :
    totalLe a b = true ↔ totalCmp a b ≠ .gt := by
  unfold totalCmp
  by_cases hlt : totalLt a b = true
  · simp [hlt, totalLt_implies_totalLe hlt]
  · by_cases heq : a = b
    · subst heq
      simp [hlt, totalLe_refl]
    · simp [hlt, heq]
      cases hle : totalLe a b with
      | false => simp
      | true =>
        exfalso
        rw [totalLe_iff] at hle
        have hnot : ¬ (rank a < rank b ∨ (rank a = rank b ∧ subrank a < subrank b)) := by
          intro h; exact hlt ((totalLt_iff a b).2 h)
        have hneq : ¬ (rank a = rank b ∧ subrank a = subrank b) := by
          intro ⟨hr, hs⟩; exact heq (rank_subrank_injective hr hs)
        omega

theorem totalOrder_negZero_lt_posZero :
    totalLt .negZero .posZero = true ∧
    totalLe .negZero .posZero = true ∧
    totalLe .posZero .negZero = false := by
  decide

theorem totalOrder_canonNaN_top (a : CanonF64) :
    totalLe a .canonNaN = true ∧ (a ≠ .canonNaN → totalLt a .canonNaN = true) := by
  constructor
  · cases a <;> simp [totalLe, rank, subrank]
  · intro hne
    cases a with
    | canonNaN => exact False.elim (hne rfl)
    | _ => simp [totalLt, rank, subrank]

theorem canonKey_le_iff_totalLe {a b : CanonF64} (ha : ValidF64Mag a) (hb : ValidF64Mag b) :
    canonKey a ≤ canonKey b ↔ totalLe a b = true := by
  rw [totalLe_iff]
  cases a <;> cases b <;>
    simp [ValidF64Mag, canonKey, rank, subrank, F64_SIGN_POW,
      F64_POS_INF_NAT, F64_CANON_NAN_NAT] at ha hb ⊢ <;>
    first | omega | (constructor <;> intro h <;> omega)

/-- Exact bit-level soundness: the 64-bit `ieeeTotalOrderKey` agrees with `totalLe ∘ decodeCanonF64`
    for every pair of 64-bit IEEE-754 binary64 bit patterns `x, y : UInt64`. -/
theorem ieeeTotalOrderKey_le_iff_totalLe (x y : UInt64) :
    ieeeTotalOrderKey x ≤ ieeeTotalOrderKey y ↔
    totalLe (decodeCanonF64 x) (decodeCanonF64 y) = true := by
  rw [ieeeTotalOrderKey_eq_canonKey x, ieeeTotalOrderKey_eq_canonKey y]
  exact canonKey_le_iff_totalLe (decodeCanonF64_validMag x) (decodeCanonF64_validMag y)

theorem valEq_symm (a b : CanonF64) : valEq a b = valEq b a := by
  cases a <;> cases b <;> simp [valEq] <;> omega

theorem valEq_negZero_posZero :
    valEq .negZero .posZero = true ∧
    valEq .posZero .negZero = true ∧
    CanonF64.negZero ≠ CanonF64.posZero := by
  decide

theorem valEq_nan_false (a : CanonF64) :
    valEq .canonNaN a = false ∧ valEq a .canonNaN = false := by
  cases a <;> simp [valEq]

theorem valEq_eq_iff_nonZero_nonNaN {a b : CanonF64}
    (hnan : isNaN a = false) (hzero : isZero a = false) :
    valEq a b = true ↔ a = b := by
  cases a with
  | canonNaN => simp [isNaN] at hnan
  | negZero => simp [isZero] at hzero
  | posZero => simp [isZero] at hzero
  | negInf => cases b <;> simp [valEq]
  | posInf => cases b <;> simp [valEq]
  | negFin m => cases b <;> simp [valEq]
  | posFin m => cases b <;> simp [valEq]

theorem valLt_implies_totalLt {a b : CanonF64} (h : valLt a b = true) :
    totalLt a b = true := by
  cases a <;> cases b <;> simp [valLt] at h ⊢ <;> exact h

/-! ## Section 3: Executable `.sort` (`totalSort`) & Permutation Determinism -/

/-- Element multiplicity in a list. -/
def countElem [DecidableEq α] (x : α) : List α → Nat
  | [] => 0
  | y :: ys => (if x = y then 1 else 0) + countElem x ys

/-- Multiset permutation relation: two lists are permutations iff every element has the same count. -/
def IsPerm [DecidableEq α] (xs ys : List α) : Prop :=
  ∀ x, countElem x xs = countElem x ys

theorem IsPerm.refl [DecidableEq α] (xs : List α) : IsPerm xs xs :=
  fun _ => rfl

theorem IsPerm.symm [DecidableEq α] {xs ys : List α} (h : IsPerm xs ys) : IsPerm ys xs :=
  fun x => (h x).symm

theorem IsPerm.trans [DecidableEq α] {xs ys zs : List α}
    (h1 : IsPerm xs ys) (h2 : IsPerm ys zs) : IsPerm xs zs :=
  fun x => (h1 x).trans (h2 x)

theorem countElem_append [DecidableEq α] (x : α) (xs ys : List α) :
    countElem x (xs ++ ys) = countElem x xs + countElem x ys := by
  induction xs with
  | nil => simp [countElem]
  | cons a as ih =>
    simp [countElem, ih]
    omega

theorem countElem_pos_iff_mem [DecidableEq α] {x : α} {xs : List α} :
    0 < countElem x xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [countElem]
  | cons a as ih =>
    simp only [countElem, List.mem_cons]
    by_cases h : x = a
    · subst h
      simp only [↓reduceIte, true_or, iff_true]
      omega
    · simp [h, ih]

/-- Pairwise sortedness predicate under `totalLe`. -/
inductive IsSorted : List CanonF64 → Prop where
  | nil : IsSorted []
  | single (a : CanonF64) : IsSorted [a]
  | cons {a b : CanonF64} {xs : List CanonF64} :
      totalLe a b = true → IsSorted (b :: xs) → IsSorted (a :: b :: xs)

/-- Inserts `x` into a `totalLe`-sorted list preserving sortedness. -/
def insertTotal (x : CanonF64) : List CanonF64 → List CanonF64
  | [] => [x]
  | y :: ys =>
    if totalLe x y then x :: y :: ys
    else y :: insertTotal x ys

/-- Executable IEEE-754 total-order sort (`.sort` model). -/
def totalSort : List CanonF64 → List CanonF64
  | [] => []
  | x :: xs => insertTotal x (totalSort xs)

theorem insertTotal_count (x y : CanonF64) (xs : List CanonF64) :
    countElem y (insertTotal x xs) = (if y = x then 1 else 0) + countElem y xs := by
  induction xs with
  | nil => simp [insertTotal, countElem]
  | cons a as ih =>
    unfold insertTotal
    split
    · simp [countElem]
    · simp [countElem, ih]
      omega

theorem insertTotal_sorted (x : CanonF64) {xs : List CanonF64} (h : IsSorted xs) :
    IsSorted (insertTotal x xs) := by
  induction h with
  | nil => exact IsSorted.single x
  | single a =>
    unfold insertTotal
    cases hle : totalLe x a with
    | true =>
      simp only [↓reduceIte]
      exact IsSorted.cons hle (IsSorted.single a)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, insertTotal]
      have hlt : totalLt a x = true := (totalLe_false_iff_totalLt x a).1 hle
      exact IsSorted.cons (totalLt_implies_totalLe hlt) (IsSorted.single x)
  | @cons a b rest hab hrest ih =>
    unfold insertTotal
    cases hxa : totalLe x a with
    | true =>
      simp only [↓reduceIte]
      exact IsSorted.cons hxa (IsSorted.cons hab hrest)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hax : totalLe a x = true :=
        totalLt_implies_totalLe ((totalLe_false_iff_totalLt x a).1 hxa)
      unfold insertTotal at ih ⊢
      cases hxb : totalLe x b with
      | true =>
        simp only [hxb, ↓reduceIte] at ih ⊢
        exact IsSorted.cons hax ih
      | false =>
        simp only [hxb, Bool.false_eq_true, ↓reduceIte] at ih ⊢
        exact IsSorted.cons hab ih

theorem totalSort_sorted (xs : List CanonF64) : IsSorted (totalSort xs) := by
  induction xs with
  | nil => exact IsSorted.nil
  | cons x xs ih => exact insertTotal_sorted x ih

theorem totalSort_perm (xs : List CanonF64) : IsPerm (totalSort xs) xs := by
  induction xs with
  | nil => exact IsPerm.refl []
  | cons x xs ih =>
    intro y
    simp only [totalSort, insertTotal_count, countElem, ih y]

theorem sorted_tail {a : CanonF64} {xs : List CanonF64} (h : IsSorted (a :: xs)) :
    IsSorted xs := by
  cases h with
  | single _ => exact IsSorted.nil
  | cons _ htail => exact htail

theorem sorted_head_le_mem {a : CanonF64} {xs : List CanonF64} (h : IsSorted (a :: xs)) :
    ∀ b ∈ xs, totalLe a b = true := by
  induction xs generalizing a with
  | nil => intro b hb; cases hb
  | cons y ys ih =>
    cases h with
    | cons hay hy =>
      intro b hb
      cases hb with
      | head => exact hay
      | tail _ hmem => exact totalLe_trans hay (ih hy b hmem)

/-- Fundamental uniqueness theorem: any two `totalLe`-sorted lists that are permutations
    of one another are identically equal. -/
theorem sorted_perm_unique {xs ys : List CanonF64}
    (hxs : IsSorted xs) (hys : IsSorted ys) (hp : IsPerm xs ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y rest =>
      have hc := hp y
      simp only [countElem, ↓reduceIte] at hc
      omega
  | cons x xs ih =>
    cases ys with
    | nil =>
      have hc := hp x
      simp only [countElem, ↓reduceIte] at hc
      omega
    | cons y ys =>
      have hxy : x = y := by
        by_cases heq : x = y
        · exact heq
        · have hx_in_yys : x ∈ y :: ys := by
            rw [← countElem_pos_iff_mem, ← hp x]
            simp only [countElem, ↓reduceIte]
            omega
          have hy_in_xxs : y ∈ x :: xs := by
            rw [← countElem_pos_iff_mem, hp y]
            simp only [countElem, ↓reduceIte]
            omega
          have hx_in_ys : x ∈ ys := by
            cases hx_in_yys with
            | head => exact False.elim (heq rfl)
            | tail _ hm => exact hm
          have hy_in_xs : y ∈ xs := by
            cases hy_in_xxs with
            | head => exact False.elim (heq rfl)
            | tail _ hm => exact hm
          have hle1 : totalLe x y = true := sorted_head_le_mem hxs y hy_in_xs
          have hle2 : totalLe y x = true := sorted_head_le_mem hys x hx_in_ys
          exact totalLe_antisymm hle1 hle2
      subst hxy
      have hp_tail : IsPerm xs ys := by
        intro z
        have hc := hp z
        simp only [countElem] at hc
        omega
      congr 1
      exact ih (sorted_tail hxs) (sorted_tail hys) hp_tail

/-- Permutation determinism of `.sort`: for any two permutations `xs` and `ys`
    (including any input containing both `-0.0` and `+0.0`), `totalSort xs = totalSort ys`. -/
theorem totalSort_perm_deterministic {xs ys : List CanonF64} (h : IsPerm xs ys) :
    totalSort xs = totalSort ys := by
  apply sorted_perm_unique (totalSort_sorted xs) (totalSort_sorted ys)
  exact (totalSort_perm xs).trans (h.trans (totalSort_perm ys).symm)

theorem totalSort_idempotent (xs : List CanonF64) :
    totalSort (totalSort xs) = totalSort xs :=
  sorted_perm_unique (totalSort_sorted _) (totalSort_sorted xs) (totalSort_perm _)

/-- Swapping adjacent `-0.0` and `+0.0` anywhere in an input list leaves `totalSort` invariant. -/
theorem totalSort_negZero_posZero_swap_invariant (pre suf : List CanonF64) :
    totalSort (pre ++ [.posZero, .negZero] ++ suf) =
    totalSort (pre ++ [.negZero, .posZero] ++ suf) := by
  apply totalSort_perm_deterministic
  intro z
  simp only [countElem_append, countElem]
  omega

/-- In any `totalLe`-sorted list, once `+0.0` appears, `-0.0` can never appear after it. -/
theorem sorted_no_negZero_after_posZero {xs : List CanonF64}
    (h : IsSorted (.posZero :: xs)) : .negZero ∉ xs := by
  intro hmem
  have hle := sorted_head_le_mem h .negZero hmem
  have hfalse : totalLe .posZero .negZero = false := by decide
  rw [hfalse] at hle
  cases hle

/-! ## Section 4: IEEE 754-2019 `minimum`, `maximum`, `minimumNumber`, `maximumNumber` -/

/-- IEEE 754-2019 §9.6 `minimum`: propagates `canonNaN`; orders `-0.0 < +0.0`. -/
def ieeeMinimum (a b : CanonF64) : CanonF64 :=
  if isNaN a || isNaN b then .canonNaN
  else if totalLe a b then a else b

/-- IEEE 754-2019 §9.6 `maximum`: propagates `canonNaN`; orders `-0.0 < +0.0`. -/
def ieeeMaximum (a b : CanonF64) : CanonF64 :=
  if isNaN a || isNaN b then .canonNaN
  else if totalLe b a then a else b

/-- IEEE 754-2019 §9.6 `minimumNumber`: returns the non-NaN operand if one is NaN;
    orders `-0.0 < +0.0`. -/
def ieeeMinimumNumber (a b : CanonF64) : CanonF64 :=
  if isNaN a then b
  else if isNaN b then a
  else if totalLe a b then a else b

/-- IEEE 754-2019 §9.6 `maximumNumber`: returns the non-NaN operand if one is NaN;
    orders `-0.0 < +0.0`. -/
def ieeeMaximumNumber (a b : CanonF64) : CanonF64 :=
  if isNaN a then b
  else if isNaN b then a
  else if totalLe b a then a else b

theorem ieeeMinimum_comm (a b : CanonF64) : ieeeMinimum a b = ieeeMinimum b a := by
  unfold ieeeMinimum
  cases ha : isNaN a <;> cases hb : isNaN b
  · simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    cases hab : totalLe a b <;> cases hba : totalLe b a
    · exfalso
      rcases totalLe_total a b with h | h <;> simp_all
    · simp
    · simp
    · simp [totalLe_antisymm hab hba]
  · simp
  · simp
  · simp

theorem ieeeMaximum_comm (a b : CanonF64) : ieeeMaximum a b = ieeeMaximum b a := by
  unfold ieeeMaximum
  cases ha : isNaN a <;> cases hb : isNaN b
  · simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    cases hba : totalLe b a <;> cases hab : totalLe a b
    · exfalso
      rcases totalLe_total a b with h | h <;> simp_all
    · simp
    · simp
    · simp [totalLe_antisymm hab hba]
  · simp
  · simp
  · simp

theorem ieeeMinimum_idem (a : CanonF64) : ieeeMinimum a a = a := by
  cases a <;> simp [ieeeMinimum, isNaN, totalLe_refl]

theorem ieeeMaximum_idem (a : CanonF64) : ieeeMaximum a a = a := by
  cases a <;> simp [ieeeMaximum, isNaN, totalLe_refl]

theorem ieeeMinimum_nan_propagates (a : CanonF64) :
    ieeeMinimum .canonNaN a = .canonNaN ∧ ieeeMinimum a .canonNaN = .canonNaN := by
  cases a <;> simp [ieeeMinimum, isNaN]

theorem ieeeMaximum_nan_propagates (a : CanonF64) :
    ieeeMaximum .canonNaN a = .canonNaN ∧ ieeeMaximum a .canonNaN = .canonNaN := by
  cases a <;> simp [ieeeMaximum, isNaN]

theorem ieeeMinimum_signed_zeros :
    ieeeMinimum .negZero .posZero = .negZero ∧
    ieeeMinimum .posZero .negZero = .negZero := by
  decide

theorem ieeeMaximum_signed_zeros :
    ieeeMaximum .negZero .posZero = .posZero ∧
    ieeeMaximum .posZero .negZero = .posZero := by
  decide

theorem isNaN_eq_true_iff (a : CanonF64) : isNaN a = true ↔ a = .canonNaN := by
  cases a <;> simp [isNaN]

theorem ieeeMinimum_assoc (a b c : CanonF64) :
    ieeeMinimum (ieeeMinimum a b) c = ieeeMinimum a (ieeeMinimum b c) := by
  cases ha : isNaN a
  · cases hb : isNaN b
    · cases hc : isNaN c
      · unfold ieeeMinimum
        simp only [ha, hb, hc, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
        cases hab : totalLe a b <;> cases hbc : totalLe b c
        · have hba : totalLe b a = true :=
            totalLt_implies_totalLe ((totalLe_false_iff_totalLt a b).1 hab)
          have hcb : totalLe c b = true :=
            totalLt_implies_totalLe ((totalLe_false_iff_totalLt b c).1 hbc)
          have hca : totalLe c a = true := totalLe_trans hcb hba
          have hac : totalLe a c = false := by
            cases h : totalLe a c with
            | false => rfl
            | true =>
              have heq := totalLe_antisymm h hca
              subst heq
              have heq2 := totalLe_antisymm hcb hba
              subst heq2
              rw [totalLe_refl] at hab
              cases hab
          simp [hb, hc, hbc, hac]
        · simp [hb, hbc, hab]
        · simp only [↓reduceIte, ha, hc, Bool.false_or, Bool.false_eq_true]
        · have hac : totalLe a c = true := totalLe_trans hab hbc
          simp [ha, hb, hac, hab]
      · have hcn : c = .canonNaN := (isNaN_eq_true_iff c).1 hc
        subst hcn
        rw [(ieeeMinimum_nan_propagates _).2, (ieeeMinimum_nan_propagates _).2,
            (ieeeMinimum_nan_propagates _).2]
    · have hbn : b = .canonNaN := (isNaN_eq_true_iff b).1 hb
      subst hbn
      rw [(ieeeMinimum_nan_propagates _).2, (ieeeMinimum_nan_propagates _).1,
          (ieeeMinimum_nan_propagates _).2]
  · have han : a = .canonNaN := (isNaN_eq_true_iff a).1 ha
    subst han
    rw [(ieeeMinimum_nan_propagates _).1, (ieeeMinimum_nan_propagates _).1,
        (ieeeMinimum_nan_propagates _).1]

theorem ieeeMaximum_assoc (a b c : CanonF64) :
    ieeeMaximum (ieeeMaximum a b) c = ieeeMaximum a (ieeeMaximum b c) := by
  cases ha : isNaN a
  · cases hb : isNaN b
    · cases hc : isNaN c
      · unfold ieeeMaximum
        simp only [ha, hb, hc, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
        cases hba : totalLe b a <;> cases hcb : totalLe c b
        · have hab : totalLe a b = true :=
            totalLt_implies_totalLe ((totalLe_false_iff_totalLt b a).1 hba)
          have hbc : totalLe b c = true :=
            totalLt_implies_totalLe ((totalLe_false_iff_totalLt c b).1 hcb)
          have hac : totalLe a c = true := totalLe_trans hab hbc
          have hca : totalLe c a = false := by
            cases h : totalLe c a with
            | false => rfl
            | true =>
              have heq := totalLe_antisymm hac h
              subst heq
              have heq2 := totalLe_antisymm hab hbc
              subst heq2
              rw [totalLe_refl] at hba
              cases hba
          simp [hb, hc, hcb, hca]
        · simp [hb, hcb, hba]
        · simp only [↓reduceIte, ha, hc, Bool.false_or, Bool.false_eq_true]
        · have hca : totalLe c a = true := totalLe_trans hcb hba
          simp [ha, hb, hca, hba]
      · have hcn : c = .canonNaN := (isNaN_eq_true_iff c).1 hc
        subst hcn
        rw [(ieeeMaximum_nan_propagates _).2, (ieeeMaximum_nan_propagates _).2,
            (ieeeMaximum_nan_propagates _).2]
    · have hbn : b = .canonNaN := (isNaN_eq_true_iff b).1 hb
      subst hbn
      rw [(ieeeMaximum_nan_propagates _).2, (ieeeMaximum_nan_propagates _).1,
          (ieeeMaximum_nan_propagates _).2]
  · have han : a = .canonNaN := (isNaN_eq_true_iff a).1 ha
    subst han
    rw [(ieeeMaximum_nan_propagates _).1, (ieeeMaximum_nan_propagates _).1,
        (ieeeMaximum_nan_propagates _).1]

theorem totalLe_neg_rev {a b : CanonF64}
    (ha : isNaN a = false) (hb : isNaN b = false) :
    totalLe (neg a) (neg b) = totalLe b a := by
  cases a <;> cases b <;>
    simp [isNaN, neg, totalLe, rank, subrank] at ha hb ⊢ <;>
    omega

theorem isNaN_neg (a : CanonF64) : isNaN (neg a) = isNaN a := by
  cases a <;> rfl

theorem ieeeMinimum_neg_duality (a b : CanonF64) :
    neg (ieeeMinimum a b) = ieeeMaximum (neg a) (neg b) := by
  unfold ieeeMinimum ieeeMaximum
  simp only [isNaN_neg]
  cases ha : isNaN a <;> cases hb : isNaN b
  · simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    rw [totalLe_neg_rev hb ha]
    cases totalLe a b <;> rfl
  · rfl
  · rfl
  · rfl

theorem ieeeMaximum_neg_duality (a b : CanonF64) :
    neg (ieeeMaximum a b) = ieeeMinimum (neg a) (neg b) := by
  have h := ieeeMinimum_neg_duality (neg a) (neg b)
  rw [neg_neg, neg_neg] at h
  have h2 := congrArg neg h
  rw [neg_neg] at h2
  exact h2.symm

theorem ieeeMinimumNumber_comm (a b : CanonF64) :
    ieeeMinimumNumber a b = ieeeMinimumNumber b a := by
  unfold ieeeMinimumNumber
  cases ha : isNaN a <;> cases hb : isNaN b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases hab : totalLe a b <;> cases hba : totalLe b a
    · exfalso
      rcases totalLe_total a b with h | h <;> simp_all
    · simp
    · simp
    · simp [totalLe_antisymm hab hba]
  · simp
  · simp
  · cases a <;> cases b <;> simp [isNaN] at ha hb ⊢

theorem ieeeMaximumNumber_comm (a b : CanonF64) :
    ieeeMaximumNumber a b = ieeeMaximumNumber b a := by
  unfold ieeeMaximumNumber
  cases ha : isNaN a <;> cases hb : isNaN b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases hba : totalLe b a <;> cases hab : totalLe a b
    · exfalso
      rcases totalLe_total a b with h | h <;> simp_all
    · simp
    · simp
    · simp [totalLe_antisymm hab hba]
  · simp
  · simp
  · cases a <;> cases b <;> simp [isNaN] at ha hb ⊢

/-! ## Section 5: Concrete Negative-Control Refutation Theorems -/

/-- Buggy insertion using IEEE value `<=` (`valLe`), which treats `-0.0` and `+0.0` as tied. -/
def buggyInsertVal (x : CanonF64) : List CanonF64 → List CanonF64
  | [] => [x]
  | y :: ys =>
    if valLe x y then x :: y :: ys
    else y :: buggyInsertVal x ys

/-- Buggy sort using IEEE value `<=` (`valLe`) instead of `totalLe` (CLAUDE_AUDIT C57 bug). -/
def buggyValSort : List CanonF64 → List CanonF64
  | [] => []
  | x :: xs => buggyInsertVal x (buggyValSort xs)

/-- Buggy naive min (`if a < b then a else b`, matching unguarded x86 `minsd`, C58 bug). -/
def buggyNaiveMin (a b : CanonF64) : CanonF64 :=
  if valLt a b then a else b

/-- Buggy naive max (`if b < a then a else b`, matching unguarded x86 `maxsd`, C58 bug). -/
def buggyNaiveMax (a b : CanonF64) : CanonF64 :=
  if valLt b a then a else b

/-- Negative control 1: IEEE value `<=` (`valLe`) is NOT antisymmetric on `-0.0` and `+0.0`. -/
theorem neg_control_valLe_not_antisymmetric :
    ¬ (∀ a b : CanonF64, valLe a b = true → valLe b a = true → a = b) := by
  intro h
  have h1 : valLe .negZero .posZero = true := by decide
  have h2 : valLe .posZero .negZero = true := by decide
  have heq := h .negZero .posZero h1 h2
  cases heq

/-- Negative control 2: IEEE value `<=` (`valLe`) is NOT total (fails on `canonNaN`). -/
theorem neg_control_valLe_not_total :
    ¬ (∀ a b : CanonF64, valLe a b = true ∨ valLe b a = true) := by
  intro h
  rcases h .canonNaN .posZero with h1 | h1 <;> simp [valLe, valLt, valEq] at h1

/-- Negative control 3: IEEE value equality (`valEq`) is NOT reflexive (fails on `canonNaN`). -/
theorem neg_control_valEq_not_reflexive :
    ¬ (∀ a : CanonF64, valEq a a = true) := by
  intro h
  have hnan := h .canonNaN
  simp [valEq] at hnan

/-- Negative control 4 (C57): Sorting with IEEE value `<=` (`buggyValSort`) is NOT
    permutation-deterministic on inputs containing both `-0.0` and `+0.0`. -/
theorem neg_control_valSort_not_perm_deterministic :
    ¬ (∀ xs ys : List CanonF64, IsPerm xs ys → buggyValSort xs = buggyValSort ys) := by
  intro h
  have hp : IsPerm [CanonF64.posZero, .negZero] [CanonF64.negZero, .posZero] := by
    intro z
    simp [countElem]
    omega
  have heq := h [CanonF64.posZero, .negZero] [CanonF64.negZero, .posZero] hp
  have hneq : buggyValSort [CanonF64.posZero, .negZero] ≠
              buggyValSort [CanonF64.negZero, .posZero] := by decide
  exact hneq heq

/-- Negative control 5 (C58): Naive `min` (`if a < b then a else b`) is NOT commutative
    on `(-0.0, +0.0)`. -/
theorem neg_control_naiveMin_not_commutative :
    ¬ (∀ a b : CanonF64, buggyNaiveMin a b = buggyNaiveMin b a) := by
  intro h
  have heq := h .negZero .posZero
  have hneq : buggyNaiveMin .negZero .posZero ≠ buggyNaiveMin .posZero .negZero := by decide
  exact hneq heq

/-- Negative control 6 (C58): Naive `max` (`if b < a then a else b`) is NOT commutative
    on `(-0.0, +0.0)`. -/
theorem neg_control_naiveMax_not_commutative :
    ¬ (∀ a b : CanonF64, buggyNaiveMax a b = buggyNaiveMax b a) := by
  intro h
  have heq := h .negZero .posZero
  have hneq : buggyNaiveMax .negZero .posZero ≠ buggyNaiveMax .posZero .negZero := by decide
  exact hneq heq

/-! ## Section 6: Executable `rfl` / `decide` Witnesses -/

theorem witness_bit_decode_landmarks :
    decodeCanonF64 F64_NEG_INF_BITS = .negInf ∧
    decodeCanonF64 F64_NEG_ZERO_BITS = .negZero ∧
    decodeCanonF64 F64_POS_ZERO_BITS = .posZero ∧
    decodeCanonF64 F64_POS_INF_BITS = .posInf ∧
    decodeCanonF64 CANON_F64_NAN_BITS = .canonNaN ∧
    decodeCanonF64 X86_NEG_NAN_BITS = .canonNaN := by
  decide

theorem witness_totalSort_signed_zeros_and_nan :
    totalSort [.canonNaN, .posZero, .negZero, .posInf, .negInf] =
    [.negInf, .negZero, .posZero, .posInf, .canonNaN] := rfl

theorem witness_totalSort_two_permutations_equal :
    totalSort [.posZero, .negFin 5, .negZero, .posFin 3, .canonNaN] =
    totalSort [.canonNaN, .negZero, .posFin 3, .posZero, .negFin 5] := rfl

theorem witness_ieeeMinimum_maximum_signed_zeros :
    ieeeMinimum .negZero .posZero = .negZero ∧
    ieeeMinimum .posZero .negZero = .negZero ∧
    ieeeMaximum .negZero .posZero = .posZero ∧
    ieeeMaximum .posZero .negZero = .posZero := by
  decide

theorem witness_ieeeMinimum_maximum_nan :
    ieeeMinimum .canonNaN .negZero = .canonNaN ∧
    ieeeMinimum .negZero .canonNaN = .canonNaN ∧
    ieeeMaximum .canonNaN .posZero = .canonNaN ∧
    ieeeMaximum .posZero .canonNaN = .canonNaN := by
  decide

theorem witness_buggyValSort_diverges_on_zeros :
    buggyValSort [.posZero, .negZero] = [.posZero, .negZero] ∧
    buggyValSort [.negZero, .posZero] = [.negZero, .posZero] := by
  decide

/-! ## Section 7: Master Soundness Theorem & Kernel Axiom Audit -/

/-- Master C57/C58 Soundness Theorem:
    Combines bit-level IEEE-754 total-order key equivalence, strict total-order axioms
    (reflexivity, antisymmetry, transitivity, totality), `-0.0 < +0.0` vs `-0.0 == +0.0`,
    permutation determinism of `totalSort`, and IEEE 754-2019 `minimum`/`maximum`
    commutativity. -/
theorem ieee754_total_order_neg_zero_sort_master_sound :
    (∀ a : CanonF64, totalLe a a = true) ∧
    (∀ a b : CanonF64, totalLe a b = true → totalLe b a = true → a = b) ∧
    (∀ a b c : CanonF64, totalLe a b = true → totalLe b c = true → totalLe a c = true) ∧
    (∀ a b : CanonF64, totalLe a b = true ∨ totalLe b a = true) ∧
    (totalLt .negZero .posZero = true ∧ valEq .negZero .posZero = true) ∧
    (∀ x y : UInt64,
      ieeeTotalOrderKey x ≤ ieeeTotalOrderKey y ↔
      totalLe (decodeCanonF64 x) (decodeCanonF64 y) = true) ∧
    (∀ xs ys : List CanonF64, IsPerm xs ys → totalSort xs = totalSort ys) ∧
    (∀ a b : CanonF64, ieeeMinimum a b = ieeeMinimum b a) ∧
    (∀ a b : CanonF64, ieeeMaximum a b = ieeeMaximum b a) ∧
    (∀ a b : CanonF64, ieeeMinimumNumber a b = ieeeMinimumNumber b a) ∧
    (∀ a b : CanonF64, ieeeMaximumNumber a b = ieeeMaximumNumber b a) :=
  ⟨totalLe_refl,
   fun _ _ => totalLe_antisymm,
   fun _ _ _ => totalLe_trans,
   totalLe_total,
   ⟨totalOrder_negZero_lt_posZero.1, valEq_negZero_posZero.1⟩,
   ieeeTotalOrderKey_le_iff_totalLe,
   fun _ _ => totalSort_perm_deterministic,
   ieeeMinimum_comm,
   ieeeMaximum_comm,
   ieeeMinimumNumber_comm,
   ieeeMaximumNumber_comm⟩

end ZedVerify.Ieee754TotalOrderNegZeroSortSound

#print axioms ZedVerify.Ieee754TotalOrderNegZeroSortSound.totalLe_antisymm
#print axioms ZedVerify.Ieee754TotalOrderNegZeroSortSound.totalLe_trans
#print axioms ZedVerify.Ieee754TotalOrderNegZeroSortSound.totalLe_total
#print axioms ZedVerify.Ieee754TotalOrderNegZeroSortSound.ieeeTotalOrderKey_le_iff_totalLe
#print axioms ZedVerify.Ieee754TotalOrderNegZeroSortSound.totalSort_perm_deterministic
#print axioms ZedVerify.Ieee754TotalOrderNegZeroSortSound.totalSort_negZero_posZero_swap_invariant
#print axioms ZedVerify.Ieee754TotalOrderNegZeroSortSound.ieeeMinimum_comm
#print axioms ZedVerify.Ieee754TotalOrderNegZeroSortSound.ieeeMaximum_comm
#print axioms ZedVerify.Ieee754TotalOrderNegZeroSortSound.ieeeMinimum_assoc
#print axioms ZedVerify.Ieee754TotalOrderNegZeroSortSound.ieeeMaximum_assoc
#print axioms ZedVerify.Ieee754TotalOrderNegZeroSortSound.neg_control_valSort_not_perm_deterministic
#print axioms ZedVerify.Ieee754TotalOrderNegZeroSortSound.neg_control_naiveMin_not_commutative
#print axioms ZedVerify.Ieee754TotalOrderNegZeroSortSound.neg_control_naiveMax_not_commutative
#print axioms ZedVerify.Ieee754TotalOrderNegZeroSortSound.ieee754_total_order_neg_zero_sort_master_sound
