/-
  Stage1FloatRoundNotFiniteGuardSound.lean
  ---------------------------------------------------------------------------
  S57 Non-Finite Float Rounding (`floor`/`ceil`/`round`/`trunc`)
  `#notFinite` Guard Soundness (Zero-Trust Pure Lean 4 Core + Init).

  Formalizes Stage-1 float classes (`Finite(q)`, `PosInf`, `NegInf`, `NaN`),
  IEEE-754 binary64 bitfield decoding, exact mathematical specifications for
  `floor`, `ceil`, `round` (half away from zero), and `trunc` on finite
  rationals, guarded (`int | #notFinite`) vs. unguarded (UB-prone) lowering,
  and Stage-1 static typing with `else #notFinite -> fallback` handling.

  Zero external imports; zero `sorry`/`admit`/`axiom`/`native_decide`/
  `partial`/`unsafe`/`opaque`/`implemented_by`.
-/

namespace ZedVerify.Stage1FloatRoundNotFiniteGuardSound

-- ============================================================================
-- Section 1: Exact Finite Rational Values, Float Classes, and IEEE-754 Bits
-- ============================================================================

/-- Exact finite rational `num / (denPred + 1)`, structurally guaranteeing a
    strictly positive denominator. Subsumes all finite IEEE-754 dyadic values. -/
structure FinRat where
  num     : Int
  denPred : Nat
deriving DecidableEq, Repr

/-- Positive natural denominator `den = denPred + 1 ≥ 1`. -/
def FinRat.den (q : FinRat) : Nat := q.denPred + 1

/-- Positive integer denominator `denInt = (denPred + 1 : Int) ≥ 1`. -/
def FinRat.denInt (q : FinRat) : Int := Int.ofNat q.den

theorem FinRat.denInt_pos (q : FinRat) : 0 < q.denInt :=
  Int.ofNat_lt.mpr (Nat.succ_pos q.denPred)

/-- Embed an exact integer `z` as the finite rational `z / 1`. -/
def FinRat.ofInt (z : Int) : FinRat := ⟨z, 0⟩

/-- Exact negation `-q`. -/
def FinRat.neg (q : FinRat) : FinRat := ⟨-q.num, q.denPred⟩

/-- Exact integer shift `q + z = (num + z * den) / den`. -/
def FinRat.addInt (q : FinRat) (z : Int) : FinRat :=
  ⟨q.num + z * q.denInt, q.denPred⟩

/-- Exact order `q₁ ≤ q₂` via cross-multiplication over positive denominators. -/
def FinRat.le (q₁ q₂ : FinRat) : Prop :=
  q₁.num * q₂.denInt ≤ q₂.num * q₁.denInt

/-- Four disjoint IEEE-754 float classes. -/
inductive FloatClass where
  | finite | posInf | negInf | nan
deriving DecidableEq, Repr

/-- Semantic floating-point value domain: finite rational or non-finite class. -/
inductive FloatVal where
  | finite (q : FinRat) | posInf | negInf | nan
deriving DecidableEq, Repr

/-- Classify a `FloatVal` into its `FloatClass`. -/
def FloatVal.classify : FloatVal → FloatClass
  | .finite _ => .finite
  | .posInf   => .posInf
  | .negInf   => .negInf
  | .nan      => .nan

/-- Runtime finiteness guard predicate (`isFinite`). -/
def FloatVal.isFinite : FloatVal → Bool
  | .finite _ => true
  | .posInf   => false
  | .negInf   => false
  | .nan      => false

/-- IEEE-754 binary64 bitfield decomposition (`sign`, 11-bit `exp`, 52-bit `mant`). -/
structure F64Bits where
  sign : Bool
  exp  : Nat
  mant : Nat
deriving DecidableEq, Repr

/-- Exact dyadic decoding of a finite binary64 bit pattern (`exp < 2047`). -/
def decodeFiniteBits (sign : Bool) (exp mant : Nat) : FinRat :=
  let sig : Nat := if exp = 0 then mant else (2 ^ 52) + mant
  let signedSig : Int := if sign then -(Int.ofNat sig) else Int.ofNat sig
  let unbiased : Int := if exp = 0 then -1074 else (Int.ofNat exp) - 1075
  if 0 ≤ unbiased then
    ⟨signedSig * Int.ofNat (2 ^ unbiased.toNat), 0⟩
  else
    ⟨signedSig, (2 ^ (-unbiased).toNat) - 1⟩

/-- Decode an IEEE-754 binary64 bit pattern into `FloatVal`. -/
def decodeF64 (b : F64Bits) : FloatVal :=
  if b.exp = 2047 then
    if b.mant = 0 then
      if b.sign then .negInf else .posInf
    else .nan
  else
    .finite (decodeFiniteBits b.sign b.exp b.mant)

-- ============================================================================
-- Section 2: Exact Mathematical Specifications & Computable Rounding Ops
-- ============================================================================

/-- The four S57 float-to-integer rounding operations. -/
inductive RoundOp where
  | floor | ceil | round | trunc
deriving DecidableEq, Repr

/-- Exact mathematical floor specification: `k ≤ q < k + 1`. -/
def IsFloor (q : FinRat) (k : Int) : Prop :=
  k * q.denInt ≤ q.num ∧ q.num < (k + 1) * q.denInt

/-- Exact mathematical ceiling specification: `k - 1 < q ≤ k`. -/
def IsCeil (q : FinRat) (k : Int) : Prop :=
  (k - 1) * q.denInt < q.num ∧ q.num ≤ k * q.denInt

/-- Exact mathematical truncation-toward-zero specification. -/
def IsTrunc (q : FinRat) (k : Int) : Prop :=
  (0 ≤ q.num → IsFloor q k) ∧ (q.num < 0 → IsCeil q k)

/-- Exact mathematical round-half-away-from-zero specification:
    for `q ≥ 0`, `k - 1/2 ≤ q < k + 1/2`;
    for `q < 0`, `k - 1/2 < q ≤ k + 1/2`. -/
def IsRoundHalfAway (q : FinRat) (k : Int) : Prop :=
  (0 ≤ q.num →
    (2 * k - 1) * q.denInt ≤ 2 * q.num ∧ 2 * q.num < (2 * k + 1) * q.denInt) ∧
  (q.num < 0 →
    (2 * k - 1) * q.denInt < 2 * q.num ∧ 2 * q.num ≤ (2 * k + 1) * q.denInt)

/-- Unified mathematical specification predicate indexed by `RoundOp`. -/
def MeetsSpec (op : RoundOp) (q : FinRat) (k : Int) : Prop :=
  match op with
  | .floor => IsFloor q k
  | .ceil  => IsCeil q k
  | .round => IsRoundHalfAway q k
  | .trunc => IsTrunc q k

/-- Computable exact floor on `FinRat` using Euclidean division (`d > 0`). -/
def floorRat (q : FinRat) : Int := q.num / q.denInt

/-- Computable exact ceiling on `FinRat` via `-floor(-q)`. -/
def ceilRat (q : FinRat) : Int := -((-q.num) / q.denInt)

/-- Computable exact truncation toward zero on `FinRat`. -/
def truncRat (q : FinRat) : Int :=
  if 0 ≤ q.num then floorRat q else ceilRat q

/-- Computable exact round-half-away-from-zero on `FinRat`. -/
def roundRat (q : FinRat) : Int :=
  if 0 ≤ q.num then
    (2 * q.num + q.denInt) / (2 * q.denInt)
  else
    -((2 * (-q.num) + q.denInt) / (2 * q.denInt))

/-- Dispatch exact rounding on a finite rational `q`. -/
def evalFinRat (op : RoundOp) (q : FinRat) : Int :=
  match op with
  | .floor => floorRat q
  | .ceil  => ceilRat q
  | .round => roundRat q
  | .trunc => truncRat q

-- ============================================================================
-- Section 3: Helper Division Lemmas (Pure Core + Init)
-- ============================================================================

private theorem ediv_bounds (a d : Int) (hd : 0 < d) :
    (a / d) * d ≤ a ∧ a < ((a / d) + 1) * d := by
  have h1 : d * (a / d) + a % d = a := Int.mul_ediv_add_emod a d
  have h2 : 0 ≤ a % d := Int.emod_nonneg a (by omega)
  have h3 : a % d < d := Int.emod_lt_of_pos a hd
  have hmul : (a / d) * d = d * (a / d) := Int.mul_comm (a / d) d
  have hmul1 : ((a / d) + 1) * d = d * (a / d) + d := by
    rw [Int.add_mul, Int.one_mul, Int.mul_comm]
  omega

private theorem le_of_mul_lt_mul_right {a b d : Int} (hd : 0 < d)
    (h : a * d < (b + 1) * d) : a ≤ b := by
  by_cases hle : a ≤ b
  · exact hle
  · have hba : b + 1 ≤ a := by omega
    have hmul : (b + 1) * d ≤ a * d := Int.mul_le_mul_of_nonneg_right hba (by omega)
    omega

private theorem lt_of_mul_lt_mul_right {a b d : Int} (hd : 0 < d)
    (h : a * d < b * d) : a < b := by
  by_cases hlt : a < b
  · exact hlt
  · have hba : b ≤ a := by omega
    have hmul : b * d ≤ a * d := Int.mul_le_mul_of_nonneg_right hba (by omega)
    omega

private theorem le_of_mul_le_mul_right {a b d : Int} (hd : 0 < d)
    (h : a * d ≤ b * d) : a ≤ b := by
  by_cases hle : a ≤ b
  · exact hle
  · have hba : b + 1 ≤ a := by omega
    have hmul : (b + 1) * d ≤ a * d := Int.mul_le_mul_of_nonneg_right hba (by omega)
    have hstrict : b * d < (b + 1) * d := by
      rw [Int.add_mul, Int.one_mul]; omega
    omega

-- ============================================================================
-- Section 4: Uniqueness & Mathematical Soundness on Finite Inputs (Thms 1–9)
-- ============================================================================

/-- Theorem 1: Mathematical `floor` is unique for every finite rational. -/
theorem isFloor_unique (q : FinRat) (k₁ k₂ : Int)
    (h₁ : IsFloor q k₁) (h₂ : IsFloor q k₂) : k₁ = k₂ := by
  have hd := q.denInt_pos
  have h12 : k₁ ≤ k₂ := le_of_mul_lt_mul_right hd (Int.lt_of_le_of_lt h₁.1 h₂.2)
  have h21 : k₂ ≤ k₁ := le_of_mul_lt_mul_right hd (Int.lt_of_le_of_lt h₂.1 h₁.2)
  omega

/-- Theorem 2: Mathematical `ceil` is unique for every finite rational. -/
theorem isCeil_unique (q : FinRat) (k₁ k₂ : Int)
    (h₁ : IsCeil q k₁) (h₂ : IsCeil q k₂) : k₁ = k₂ := by
  have hd := q.denInt_pos
  have h12 : k₁ - 1 < k₂ := lt_of_mul_lt_mul_right hd (Int.lt_of_lt_of_le h₁.1 h₂.2)
  have h21 : k₂ - 1 < k₁ := lt_of_mul_lt_mul_right hd (Int.lt_of_lt_of_le h₂.1 h₁.2)
  omega

/-- Theorem 3: Mathematical `trunc` is unique for every finite rational. -/
theorem isTrunc_unique (q : FinRat) (k₁ k₂ : Int)
    (h₁ : IsTrunc q k₁) (h₂ : IsTrunc q k₂) : k₁ = k₂ := by
  by_cases hsign : 0 ≤ q.num
  · exact isFloor_unique q k₁ k₂ (h₁.1 hsign) (h₂.1 hsign)
  · have hneg : q.num < 0 := by omega
    exact isCeil_unique q k₁ k₂ (h₁.2 hneg) (h₂.2 hneg)

/-- Theorem 4: Mathematical `round` (half away from zero) is unique. -/
theorem isRoundHalfAway_unique (q : FinRat) (k₁ k₂ : Int)
    (h₁ : IsRoundHalfAway q k₁) (h₂ : IsRoundHalfAway q k₂) : k₁ = k₂ := by
  have hd := q.denInt_pos
  by_cases hsign : 0 ≤ q.num
  · have a1 := h₁.1 hsign; have a2 := h₂.1 hsign
    have h12 : 2 * k₁ - 1 < 2 * k₂ + 1 :=
      lt_of_mul_lt_mul_right hd (Int.lt_of_le_of_lt a1.1 a2.2)
    have h21 : 2 * k₂ - 1 < 2 * k₁ + 1 :=
      lt_of_mul_lt_mul_right hd (Int.lt_of_le_of_lt a2.1 a1.2)
    omega
  · have hneg : q.num < 0 := by omega
    have a1 := h₁.2 hneg; have a2 := h₂.2 hneg
    have h12 : 2 * k₁ - 1 < 2 * k₂ + 1 :=
      lt_of_mul_lt_mul_right hd (Int.lt_of_lt_of_le a1.1 a2.2)
    have h21 : 2 * k₂ - 1 < 2 * k₁ + 1 :=
      lt_of_mul_lt_mul_right hd (Int.lt_of_lt_of_le a2.1 a1.2)
    omega

/-- Theorem 5: `floorRat` satisfies the exact mathematical `IsFloor` spec. -/
theorem floorRat_spec (q : FinRat) : IsFloor q (floorRat q) :=
  ediv_bounds q.num q.denInt q.denInt_pos

/-- Theorem 6: `ceilRat` satisfies the exact mathematical `IsCeil` spec. -/
theorem ceilRat_spec (q : FinRat) : IsCeil q (ceilRat q) := by
  unfold IsCeil ceilRat
  have h := ediv_bounds (-q.num) q.denInt q.denInt_pos
  have hl : (-((-q.num) / q.denInt) - 1) * q.denInt =
      -(((((-q.num) / q.denInt) + 1) * q.denInt)) := by
    rw [Int.sub_mul, Int.neg_mul, Int.one_mul, Int.add_mul, Int.one_mul]; omega
  have hr : (-((-q.num) / q.denInt)) * q.denInt =
      -((-q.num) / q.denInt * q.denInt) := Int.neg_mul _ _
  omega

/-- Theorem 7: `truncRat` satisfies the exact mathematical `IsTrunc` spec. -/
theorem truncRat_spec (q : FinRat) : IsTrunc q (truncRat q) := by
  unfold IsTrunc truncRat
  constructor
  · intro h; simp only [h, ↓reduceIte]; exact floorRat_spec q
  · intro h; have hnot : ¬ (0 ≤ q.num) := by omega
    simp only [hnot, ↓reduceIte]; exact ceilRat_spec q

/-- Theorem 8: `roundRat` satisfies the exact mathematical `IsRoundHalfAway` spec. -/
theorem roundRat_spec (q : FinRat) : IsRoundHalfAway q (roundRat q) := by
  have hd := q.denInt_pos
  have hd2 : 0 < 2 * q.denInt := by omega
  unfold IsRoundHalfAway roundRat
  constructor
  · intro hsign
    simp only [hsign, ↓reduceIte]
    have hb := ediv_bounds (2 * q.num + q.denInt) (2 * q.denInt) hd2
    generalize (2 * q.num + q.denInt) / (2 * q.denInt) = k at hb ⊢
    have hmul : (2 * k) * q.denInt = k * (2 * q.denInt) := by
      rw [Int.mul_comm 2 k, Int.mul_assoc]
    have h1 : (2 * k - 1) * q.denInt = k * (2 * q.denInt) - q.denInt := by
      rw [Int.sub_mul, Int.one_mul, hmul]
    have h2 : (2 * k + 1) * q.denInt = (k + 1) * (2 * q.denInt) - q.denInt := by
      rw [Int.add_mul, Int.add_mul, Int.one_mul, Int.one_mul, hmul]; omega
    omega
  · intro hneg
    have hnot : ¬ (0 ≤ q.num) := by omega
    simp only [hnot, ↓reduceIte]
    have hb := ediv_bounds (2 * (-q.num) + q.denInt) (2 * q.denInt) hd2
    generalize (2 * (-q.num) + q.denInt) / (2 * q.denInt) = k' at hb ⊢
    have hmul : (2 * k') * q.denInt = k' * (2 * q.denInt) := by
      rw [Int.mul_comm 2 k', Int.mul_assoc]
    have h1 : (2 * (-k') - 1) * q.denInt = -((k' + 1) * (2 * q.denInt)) + q.denInt := by
      rw [Int.sub_mul, Int.one_mul, Int.add_mul, Int.one_mul,
          Int.mul_neg, Int.neg_mul, hmul]; omega
    have h2 : (2 * (-k') + 1) * q.denInt = -(k' * (2 * q.denInt)) + q.denInt := by
      rw [Int.add_mul, Int.one_mul, Int.mul_neg, Int.neg_mul, hmul]
    omega

/-- Theorem 9: Unified finite soundness — every `RoundOp` computes the exact
    unique mathematical specification on every finite rational `q`. -/
theorem evalFinRat_satisfies_spec (op : RoundOp) (q : FinRat) :
    MeetsSpec op q (evalFinRat op q) := by
  cases op with
  | floor => exact floorRat_spec q
  | ceil  => exact ceilRat_spec q
  | round => exact roundRat_spec q
  | trunc => exact truncRat_spec q

-- ============================================================================
-- Section 5: Algebraic, Ordering, Symmetry & Translation Laws (Thms 10–22)
-- ============================================================================

/-- Theorem 10: Every exact integer `z` is a fixed point of all four rounding ops. -/
theorem evalFinRat_ofInt (op : RoundOp) (z : Int) :
    evalFinRat op (FinRat.ofInt z) = z := by
  have hspec := evalFinRat_satisfies_spec op (FinRat.ofInt z)
  cases op with
  | floor =>
    apply isFloor_unique (FinRat.ofInt z) _ z hspec
    simp [IsFloor, FinRat.ofInt, FinRat.denInt, FinRat.den]; omega
  | ceil =>
    apply isCeil_unique (FinRat.ofInt z) _ z hspec
    simp [IsCeil, FinRat.ofInt, FinRat.denInt, FinRat.den]; omega
  | trunc =>
    apply isTrunc_unique (FinRat.ofInt z) _ z hspec
    simp [IsTrunc, IsFloor, IsCeil, FinRat.ofInt, FinRat.denInt, FinRat.den]
    constructor <;> (intro _; omega)
  | round =>
    apply isRoundHalfAway_unique (FinRat.ofInt z) _ z hspec
    simp [IsRoundHalfAway, FinRat.ofInt, FinRat.denInt, FinRat.den]
    constructor <;> (intro _; omega)

/-- Theorem 11: Floor never exceeds ceiling (`floor(q) ≤ ceil(q)`). -/
theorem floorRat_le_ceilRat (q : FinRat) : floorRat q ≤ ceilRat q := by
  have hf := floorRat_spec q
  have hc := ceilRat_spec q
  exact le_of_mul_le_mul_right q.denInt_pos (Int.le_trans hf.1 hc.2)

/-- Theorem 12: Truncation always lies within `[floor(q), ceil(q)]`. -/
theorem floorRat_le_truncRat_le_ceilRat (q : FinRat) :
    floorRat q ≤ truncRat q ∧ truncRat q ≤ ceilRat q := by
  unfold truncRat
  by_cases h : 0 ≤ q.num
  · simp only [h, ↓reduceIte]; exact ⟨Int.le_refl _, floorRat_le_ceilRat q⟩
  · simp only [h, ↓reduceIte]; exact ⟨floorRat_le_ceilRat q, Int.le_refl _⟩

/-- Theorem 13: Round-half-away always lies within `[floor(q), ceil(q)]`. -/
theorem floorRat_le_roundRat_le_ceilRat (q : FinRat) :
    floorRat q ≤ roundRat q ∧ roundRat q ≤ ceilRat q := by
  have hd := q.denInt_pos
  have ⟨hf1, _⟩ := floorRat_spec q
  have ⟨_, hc2⟩ := ceilRat_spec q
  have hr := roundRat_spec q
  have hflEq : (2 * floorRat q) * q.denInt = 2 * (floorRat q * q.denInt) := Int.mul_assoc _ _ _
  have hceEq : (2 * ceilRat q) * q.denInt = 2 * (ceilRat q * q.denInt) := Int.mul_assoc _ _ _
  by_cases hsign : 0 ≤ q.num
  · have ⟨a1, a2⟩ := hr.1 hsign
    have hfl : (2 * floorRat q) * q.denInt < (2 * roundRat q + 1) * q.denInt := by omega
    have hce : (2 * roundRat q - 1) * q.denInt ≤ (2 * ceilRat q) * q.denInt := by omega
    have h1 := lt_of_mul_lt_mul_right hd hfl
    have h2 := le_of_mul_le_mul_right hd hce
    omega
  · have hneg : q.num < 0 := by omega
    have ⟨a1, a2⟩ := hr.2 hneg
    have hfl : (2 * floorRat q) * q.denInt ≤ (2 * roundRat q + 1) * q.denInt := by omega
    have hce : (2 * roundRat q - 1) * q.denInt < (2 * ceilRat q) * q.denInt := by omega
    have h1 := le_of_mul_le_mul_right hd hfl
    have h2 := lt_of_mul_lt_mul_right hd hce
    omega

/-- Theorem 14: Tight bracket — ceiling and floor differ by at most `1`. -/
theorem ceilRat_sub_floorRat_le_one (q : FinRat) : ceilRat q - floorRat q ≤ 1 := by
  have hd := q.denInt_pos
  have hf := floorRat_spec q
  have hc := ceilRat_spec q
  have h := lt_of_mul_lt_mul_right hd (Int.lt_trans hc.1 hf.2)
  omega

/-- Theorem 15: Negation duality `floor(-q) = -ceil(q)`. -/
theorem floorRat_neg (q : FinRat) : floorRat (FinRat.neg q) = -ceilRat q := by
  unfold floorRat ceilRat FinRat.neg FinRat.denInt FinRat.den
  simp [Int.neg_neg]

/-- Theorem 16: Negation duality `ceil(-q) = -floor(q)`. -/
theorem ceilRat_neg (q : FinRat) : ceilRat (FinRat.neg q) = -floorRat q := by
  unfold ceilRat floorRat FinRat.neg FinRat.denInt FinRat.den
  simp [Int.neg_neg]

/-- Theorem 17: Odd symmetry of truncation `trunc(-q) = -trunc(q)`. -/
theorem truncRat_neg (q : FinRat) : truncRat (FinRat.neg q) = -truncRat q := by
  by_cases h0 : q.num = 0
  · have hq : FinRat.neg q = q := by
      cases q with | mk n d => simp only [FinRat.neg] at *; congr; omega
    have hz : truncRat q = 0 := by
      apply isTrunc_unique q _ 0 (truncRat_spec q)
      unfold IsTrunc IsFloor IsCeil
      have hd := q.denInt_pos
      exact ⟨fun _ => by rw [h0]; simp [hd], fun hlt => by omega⟩
    rw [hq, hz]; rfl
  · by_cases hp : 0 < q.num
    · have h1 : ¬ (0 ≤ (FinRat.neg q).num) := by simp [FinRat.neg]; omega
      have h2 : 0 ≤ q.num := by omega
      unfold truncRat; simp only [h1, h2, ↓reduceIte]; exact ceilRat_neg q
    · have h1 : 0 ≤ (FinRat.neg q).num := by simp [FinRat.neg]; omega
      have h2 : ¬ (0 ≤ q.num) := by omega
      unfold truncRat; simp only [h1, h2, ↓reduceIte]; exact floorRat_neg q

/-- Theorem 18: Odd symmetry of round-half-away `round(-q) = -round(q)`. -/
theorem roundRat_neg (q : FinRat) : roundRat (FinRat.neg q) = -roundRat q := by
  by_cases h0 : q.num = 0
  · have hq : FinRat.neg q = q := by
      cases q with | mk n d => simp only [FinRat.neg] at *; congr; omega
    have hz : roundRat q = 0 := by
      apply isRoundHalfAway_unique q _ 0 (roundRat_spec q)
      unfold IsRoundHalfAway
      have hd := q.denInt_pos
      exact ⟨fun _ => by rw [h0]; simp; omega, fun hlt => by omega⟩
    rw [hq, hz]; rfl
  · by_cases hp : 0 < q.num
    · have h1 : ¬ (0 ≤ -q.num) := by omega
      have h2 : 0 ≤ q.num := by omega
      unfold roundRat
      simp only [FinRat.neg, FinRat.denInt, FinRat.den, h1, h2, ↓reduceIte, Int.neg_neg]
    · have h1 : 0 ≤ -q.num := by omega
      have h2 : ¬ (0 ≤ q.num) := by omega
      unfold roundRat
      simp only [FinRat.neg, FinRat.denInt, FinRat.den, h1, h2, ↓reduceIte, Int.neg_neg]

/-- Theorem 19: `floorRat` is monotone with respect to `FinRat.le`. -/
theorem floorRat_monotone (q₁ q₂ : FinRat) (hle : FinRat.le q₁ q₂) :
    floorRat q₁ ≤ floorRat q₂ := by
  have hd1 := q₁.denInt_pos; have hd2 := q₂.denInt_pos
  have hf1 := floorRat_spec q₁; have hf2 := floorRat_spec q₂
  have h1 : floorRat q₁ * q₁.denInt * q₂.denInt ≤ q₁.num * q₂.denInt :=
    Int.mul_le_mul_of_nonneg_right hf1.1 (by omega)
  have h2 : q₂.num * q₁.denInt < (floorRat q₂ + 1) * q₂.denInt * q₁.denInt :=
    Int.mul_lt_mul_of_pos_right hf2.2 hd1
  have hprod_pos : 0 < q₁.denInt * q₂.denInt := Int.mul_pos hd1 hd2
  have hchain : floorRat q₁ * (q₁.denInt * q₂.denInt) <
      (floorRat q₂ + 1) * (q₁.denInt * q₂.denInt) := by
    have ha : floorRat q₁ * (q₁.denInt * q₂.denInt) =
        floorRat q₁ * q₁.denInt * q₂.denInt := (Int.mul_assoc _ _ _).symm
    have hb : (floorRat q₂ + 1) * (q₁.denInt * q₂.denInt) =
        (floorRat q₂ + 1) * q₂.denInt * q₁.denInt := by
      rw [Int.mul_comm q₁.denInt q₂.denInt, Int.mul_assoc]
    rw [ha, hb]
    exact Int.lt_of_le_of_lt (Int.le_trans h1 hle) h2
  exact le_of_mul_lt_mul_right hprod_pos hchain

/-- Theorem 20: `ceilRat` is monotone with respect to `FinRat.le`. -/
theorem ceilRat_monotone (q₁ q₂ : FinRat) (hle : FinRat.le q₁ q₂) :
    ceilRat q₁ ≤ ceilRat q₂ := by
  have hneg : FinRat.le (FinRat.neg q₂) (FinRat.neg q₁) := by
    unfold FinRat.le FinRat.neg FinRat.denInt FinRat.den at *
    dsimp only; rw [Int.neg_mul, Int.neg_mul]; omega
  have hf := floorRat_monotone (FinRat.neg q₂) (FinRat.neg q₁) hneg
  rw [floorRat_neg, floorRat_neg] at hf; omega

/-- Theorem 21: Integer translation invariance `floor(q + z) = floor(q) + z`. -/
theorem floorRat_addInt (q : FinRat) (z : Int) :
    floorRat (q.addInt z) = floorRat q + z := by
  apply isFloor_unique (q.addInt z) _ (floorRat q + z) (floorRat_spec (q.addInt z))
  have hf := floorRat_spec q
  unfold IsFloor FinRat.addInt FinRat.denInt FinRat.den at *; dsimp only at *
  constructor
  · rw [Int.add_mul]; omega
  · have h : (floorRat q + z + 1) * Int.ofNat (q.denPred + 1) =
        (floorRat q + 1) * Int.ofNat (q.denPred + 1) + z * Int.ofNat (q.denPred + 1) := by
      rw [Int.add_mul, Int.add_mul, Int.add_mul]; omega
    omega

/-- Theorem 22: Integer translation invariance `ceil(q + z) = ceil(q) + z`. -/
theorem ceilRat_addInt (q : FinRat) (z : Int) :
    ceilRat (q.addInt z) = ceilRat q + z := by
  apply isCeil_unique (q.addInt z) _ (ceilRat q + z) (ceilRat_spec (q.addInt z))
  have hc := ceilRat_spec q
  unfold IsCeil FinRat.addInt FinRat.denInt FinRat.den at *; dsimp only at *
  constructor
  · have h : (ceilRat q + z - 1) * Int.ofNat (q.denPred + 1) =
        (ceilRat q - 1) * Int.ofNat (q.denPred + 1) + z * Int.ofNat (q.denPred + 1) := by
      rw [Int.sub_mul, Int.add_mul, Int.sub_mul]; omega
    omega
  · rw [Int.add_mul]; omega

-- ============================================================================
-- Section 6: Guarded S57 Semantics (`int | #notFinite`) vs Unguarded UB
-- ============================================================================

/-- Return union `int | #notFinite` for Stage-1 float rounding operations. -/
inductive RoundResult where
  | intVal (n : Int) | notFinite
deriving DecidableEq, Repr

/-- Execution outcome distinguishing defined evaluation from undefined behavior. -/
inductive ExecOutcome where
  | ok (r : RoundResult) | ub
deriving DecidableEq, Repr

/-- Stage-1 S57 guarded lowering: checks `isFinite` BEFORE integer conversion,
    branching all non-finite inputs (`+Inf`, `-Inf`, `NaN`) directly to
    `#notFinite` with zero undefined behavior. -/
def evalGuarded (op : RoundOp) (v : FloatVal) : ExecOutcome :=
  match v with
  | .finite q => .ok (.intVal (evalFinRat op q))
  | .posInf | .negInf | .nan => .ok .notFinite

/-- Legacy unguarded lowering (e.g. raw `cvttsd2si` without finiteness check):
    triggers `.ub` on any non-finite input. -/
def evalUnguarded (op : RoundOp) (v : FloatVal) : ExecOutcome :=
  match v with
  | .finite q => .ok (.intVal (evalFinRat op q))
  | .posInf | .negInf | .nan => .ub

/-- Theorem 23: Total UB-freedom — S57 guarded rounding NEVER triggers UB. -/
theorem evalGuarded_never_ub (op : RoundOp) (v : FloatVal) :
    evalGuarded op v ≠ .ub := by
  cases v <;> simp [evalGuarded]

/-- Theorem 24: Every non-finite input (`PosInf`, `NegInf`, `NaN`) produces
    `.ok .notFinite` under all four rounding operations. -/
theorem evalGuarded_nonFinite_eq_notFinite (op : RoundOp) (v : FloatVal)
    (hnf : v.classify ≠ .finite) :
    evalGuarded op v = .ok .notFinite := by
  cases v with
  | finite _ => exact absurd rfl hnf
  | posInf | negInf | nan => rfl

/-- Theorem 25: Explicit `#notFinite` guarantees for `+Inf`, `-Inf`, and `NaN`. -/
theorem evalGuarded_posInf_negInf_nan (op : RoundOp) :
    evalGuarded op .posInf = .ok .notFinite ∧
    evalGuarded op .negInf = .ok .notFinite ∧
    evalGuarded op .nan = .ok .notFinite := ⟨rfl, rfl, rfl⟩

/-- Theorem 26: Exact biconditional — `evalGuarded` returns `#notFinite`
    if and only if the input is non-finite. -/
theorem evalGuarded_notFinite_iff (op : RoundOp) (v : FloatVal) :
    evalGuarded op v = .ok .notFinite ↔ v.classify ≠ .finite := by
  cases v <;> simp [evalGuarded, FloatVal.classify]

/-- Theorem 27: Every finite input maps to `.ok (.intVal k)` where `k`
    satisfies the exact mathematical specification `MeetsSpec op q k`. -/
theorem evalGuarded_finite_exact (op : RoundOp) (q : FinRat) :
    ∃ k : Int, evalGuarded op (.finite q) = .ok (.intVal k) ∧ MeetsSpec op q k :=
  ⟨evalFinRat op q, rfl, evalFinRat_satisfies_spec op q⟩

/-- Theorem 28: Zero semantic drift on valid inputs — guarded and unguarded
    lowering produce identical results on all finite floats. -/
theorem evalGuarded_agrees_unguarded_on_finite (op : RoundOp) (q : FinRat) :
    evalGuarded op (.finite q) = evalUnguarded op (.finite q) := rfl

/-- Theorem 29: Bit-level IEEE-754 non-finite inputs (`exp = 2047`, covering
    `+Inf`, `-Inf`, and all quiet/signaling `NaN` payloads) ALWAYS evaluate
    to `.ok .notFinite` without UB. -/
theorem evalGuarded_bits_exp2047_notFinite (op : RoundOp) (b : F64Bits)
    (hexp : b.exp = 2047) :
    evalGuarded op (decodeF64 b) = .ok .notFinite := by
  unfold decodeF64; simp only [hexp, ↓reduceIte]
  split
  · split <;> rfl
  · rfl

-- ============================================================================
-- Section 7: Stage-1 Expression Language, Static Typing & `else #notFinite`
-- ============================================================================

/-- Stage-1 static types for float rounding expressions. -/
inductive Ty where
  | intTy | f64Ty | intOrNotFiniteTy
deriving DecidableEq, Repr

/-- Stage-1 runtime values. -/
inductive Val where
  | vInt (n : Int) | vF64 (x : FloatVal) | vIntOrNotFinite (r : RoundResult)
deriving DecidableEq, Repr

/-- Value-type inhabitation judgment. -/
inductive HasTy : Val → Ty → Prop where
  | intTy (n : Int) : HasTy (.vInt n) .intTy
  | f64Ty (x : FloatVal) : HasTy (.vF64 x) .f64Ty
  | intOrNotFiniteTy (r : RoundResult) : HasTy (.vIntOrNotFinite r) .intOrNotFiniteTy

/-- Stage-1 expression AST with float literals, rounding ops, and
    `else #notFinite -> fallback` unwrapping. -/
inductive Expr where
  | litInt (n : Int)
  | litF64 (x : FloatVal)
  | roundOp (op : RoundOp) (arg : Expr)
  | handleNotFinite (scrut : Expr) (fallback : Expr)
  | addInt (lhs rhs : Expr)
deriving DecidableEq, Repr

/-- Stage-1 static typechecker enforcing `int | #notFinite` on `roundOp`. -/
def typeOf : Expr → Option Ty
  | .litInt _ => some .intTy
  | .litF64 _ => some .f64Ty
  | .roundOp _ arg =>
    match typeOf arg with
    | some .f64Ty => some .intOrNotFiniteTy
    | _ => none
  | .handleNotFinite scrut fb =>
    match typeOf scrut, typeOf fb with
    | some .intOrNotFiniteTy, some .intTy => some .intTy
    | _, _ => none
  | .addInt lhs rhs =>
    match typeOf lhs, typeOf rhs with
    | some .intTy, some .intTy => some .intTy
    | _, _ => none

/-- Stage-1 evaluation outcome for expressions. -/
inductive EvalRes where
  | ok (v : Val) | stuckOrUb
deriving DecidableEq, Repr

/-- Stage-1 total guarded evaluator. -/
def evalExpr : Expr → EvalRes
  | .litInt n => .ok (.vInt n)
  | .litF64 x => .ok (.vF64 x)
  | .roundOp op arg =>
    match evalExpr arg with
    | .ok (.vF64 x) =>
      match evalGuarded op x with
      | .ok r => .ok (.vIntOrNotFinite r)
      | .ub   => .stuckOrUb
    | _ => .stuckOrUb
  | .handleNotFinite scrut fb =>
    match evalExpr scrut with
    | .ok (.vIntOrNotFinite (.intVal n)) => .ok (.vInt n)
    | .ok (.vIntOrNotFinite .notFinite) => evalExpr fb
    | _ => .stuckOrUb
  | .addInt lhs rhs =>
    match evalExpr lhs, evalExpr rhs with
    | .ok (.vInt a), .ok (.vInt b) => .ok (.vInt (a + b))
    | _, _ => .stuckOrUb

/-- Theorem 30 (Stage-1 Type Soundness & UB-Freedom): Every well-typed
    expression evaluates without UB/stuckness to a value inhabiting its type. -/
theorem type_soundness_no_ub (e : Expr) (t : Ty) (ht : typeOf e = some t) :
    ∃ v : Val, evalExpr e = .ok v ∧ HasTy v t := by
  induction e generalizing t with
  | litInt n =>
    simp only [typeOf, Option.some.injEq] at ht; subst ht
    exact ⟨.vInt n, rfl, .intTy n⟩
  | litF64 x =>
    simp only [typeOf, Option.some.injEq] at ht; subst ht
    exact ⟨.vF64 x, rfl, .f64Ty x⟩
  | roundOp op arg ih =>
    simp only [typeOf] at ht
    cases harg : typeOf arg with
    | none => simp [harg] at ht
    | some targ =>
      cases targ with
      | f64Ty =>
        simp only [harg, Option.some.injEq] at ht; subst ht
        rcases ih .f64Ty harg with ⟨varg, hev, hty⟩
        cases hty with
        | f64Ty x =>
          cases x with
          | finite q =>
            exact ⟨.vIntOrNotFinite (.intVal (evalFinRat op q)),
                   by simp [evalExpr, hev, evalGuarded], .intOrNotFiniteTy _⟩
          | posInf | negInf | nan =>
            exact ⟨.vIntOrNotFinite .notFinite,
                   by simp [evalExpr, hev, evalGuarded], .intOrNotFiniteTy _⟩
      | intTy | intOrNotFiniteTy => simp [harg] at ht
  | handleNotFinite scrut fb ihs ihf =>
    simp only [typeOf] at ht
    cases hs : typeOf scrut with
    | none => simp [hs] at ht
    | some ts =>
      cases hf : typeOf fb with
      | none => simp [hs, hf] at ht
      | some tf =>
        cases ts with
        | intOrNotFiniteTy =>
          cases tf with
          | intTy =>
            simp only [hs, hf, Option.some.injEq] at ht; subst ht
            rcases ihs .intOrNotFiniteTy hs with ⟨vs, hevs, htys⟩
            rcases ihf .intTy hf with ⟨vf, hevf, htyf⟩
            cases htys with
            | intOrNotFiniteTy r =>
              cases r with
              | intVal n => exact ⟨.vInt n, by simp [evalExpr, hevs], .intTy n⟩
              | notFinite => exact ⟨vf, by simp [evalExpr, hevs, hevf], htyf⟩
          | f64Ty | intOrNotFiniteTy => simp [hs, hf] at ht
        | intTy | f64Ty => simp [hs, hf] at ht
  | addInt lhs rhs ihl ihr =>
    simp only [typeOf] at ht
    cases hl : typeOf lhs with
    | none => simp [hl] at ht
    | some tl =>
      cases hr : typeOf rhs with
      | none => simp [hl, hr] at ht
      | some tr =>
        cases tl with
        | intTy =>
          cases tr with
          | intTy =>
            simp only [hl, hr, Option.some.injEq] at ht; subst ht
            rcases ihl .intTy hl with ⟨vl, hevl, htyl⟩
            rcases ihr .intTy hr with ⟨vr, hevr, htyr⟩
            cases htyl with
            | intTy a =>
              cases htyr with
              | intTy b =>
                exact ⟨.vInt (a + b), by simp [evalExpr, hevl, hevr], .intTy (a + b)⟩
          | f64Ty | intOrNotFiniteTy => simp [hl, hr] at ht
        | f64Ty | intOrNotFiniteTy => simp [hl, hr] at ht

/-- Theorem 31: `else #notFinite -> fb` deterministically returns `fb` for
    every non-finite float input across all four rounding ops. -/
theorem handleNotFinite_nonFinite_uses_fallback (op : RoundOp) (v : FloatVal)
    (fb : Int) (hnf : v.classify ≠ .finite) :
    evalExpr (.handleNotFinite (.roundOp op (.litF64 v)) (.litInt fb)) = .ok (.vInt fb) := by
  have h := evalGuarded_nonFinite_eq_notFinite op v hnf
  simp [evalExpr, h]

/-- Theorem 32: `else #notFinite -> fb` preserves the exact rounded integer on
    all finite inputs (never swallows valid finite results with fallback). -/
theorem handleNotFinite_finite_preserves_exact (op : RoundOp) (q : FinRat) (fb : Int) :
    evalExpr (.handleNotFinite (.roundOp op (.litF64 (.finite q))) (.litInt fb)) =
      .ok (.vInt (evalFinRat op q)) := by
  simp [evalExpr, evalGuarded]

-- ============================================================================
-- Section 8: Negative Counterexamples & Rejection Theorems (Thms 33–37)
-- ============================================================================

/-- Theorem 33 (Negative Counterexample — Necessity of S57 Guard):
    Unguarded lowering triggers `.ub` on `+Inf`, `-Inf`, and `NaN` for every
    `RoundOp`, proving the finiteness guard cannot be elided. -/
theorem neg_unguarded_triggers_ub_on_all_nonFinite (op : RoundOp) :
    evalUnguarded op .posInf = .ub ∧
    evalUnguarded op .negInf = .ub ∧
    evalUnguarded op .nan = .ub := ⟨rfl, rfl, rfl⟩

/-- Unsound legacy typing rule that assigns plain `intTy` to `roundOp`. -/
def unsoundTypeOf : Expr → Option Ty
  | .roundOp _ arg =>
    match typeOf arg with
    | some .f64Ty => some .intTy
    | _ => none
  | e => typeOf e

/-- Theorem 34 (Negative Counterexample — Unsound `int` Typing Rejection):
    Omitting `| #notFinite` from `roundOp`'s return type violates type
    preservation on every non-finite float (`+Inf`, `-Inf`, `NaN`). -/
theorem neg_unsound_int_typing_fails (op : RoundOp) (v : FloatVal)
    (hnf : v.classify ≠ .finite) :
    unsoundTypeOf (.roundOp op (.litF64 v)) = some .intTy ∧
    evalExpr (.roundOp op (.litF64 v)) = .ok (.vIntOrNotFinite .notFinite) ∧
    ¬ HasTy (.vIntOrNotFinite .notFinite) .intTy := by
  refine ⟨rfl, ?_, ?_⟩
  · simp [evalExpr, evalGuarded_nonFinite_eq_notFinite op v hnf]
  · intro h; cases h

/-- Theorem 35 (Negative Counterexample — No Silent Integer Coercion):
    No non-finite float (`+Inf`, `-Inf`, `NaN`) can ever evaluate to
    `.ok (.intVal z)` for any integer `z` (rejecting silent `0` or
    `INT64_MIN` sentinel coercion). -/
theorem neg_nonFinite_never_produces_intVal (op : RoundOp) (v : FloatVal)
    (hnf : v.classify ≠ .finite) (z : Int) :
    evalGuarded op v ≠ .ok (.intVal z) := by
  rw [evalGuarded_nonFinite_eq_notFinite op v hnf]
  intro h; cases h

/-- Theorem 36 (Negative Counterexample — Pairwise Distinctness of All 4 Ops):
    On concrete rational witnesses `+1/2` and `-1/2`, the four rounding ops
    produce pairwise distinct behaviors, proving no optimizer pass may
    conflate any two of `floor`/`ceil`/`round`/`trunc`. -/
theorem neg_halfway_witness_distinguishes_all_four_ops :
    let qPos : FinRat := ⟨1, 1⟩
    let qNeg : FinRat := ⟨-1, 1⟩
    (floorRat qPos = 0 ∧ ceilRat qPos = 1 ∧ truncRat qPos = 0 ∧ roundRat qPos = 1) ∧
    (floorRat qNeg = -1 ∧ ceilRat qNeg = 0 ∧ truncRat qNeg = 0 ∧ roundRat qNeg = -1) := by
  refine ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩⟩

/-- Theorem 37 (Negative Rejection — Unhandled Union Rejected by Typechecker):
    Passing `roundOp op (.litF64 x)` directly into an `int`-expecting operation
    (`addInt`) without an `else #notFinite -> ...` handler is rejected (`none`). -/
theorem neg_typechecker_rejects_unhandled_union_as_int (op : RoundOp) (x : FloatVal) (k : Int) :
    typeOf (.addInt (.roundOp op (.litF64 x)) (.litInt k)) = none := rfl

end ZedVerify.Stage1FloatRoundNotFiniteGuardSound
