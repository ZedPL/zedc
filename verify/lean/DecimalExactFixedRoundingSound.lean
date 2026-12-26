/-
  Wave 86 — Exact Decimal `dec128` Base-10 Half-to-Even Rounding & Zero Binary-Float
  Representation Drift Soundness (`verify/lean/DecimalExactFixedRoundingSound.lean`).

  SCOPE:
    1. Exact rational semantics (`ExactRat`) and IEEE-754 `decimal128` (`Dec128`) fixed-scale
       representation (`coeff * 10^(-scale)`, 34-digit precision cap `10^34 - 1`, scale bound `6176`).
    2. Dyadic binary-float (`BinFloat`, `m / 2^k`) representation drift obstruction: proves that
       NO finite binary floating-point value of ANY bit width can exactly represent `0.1`, `0.01`,
       or any reduced decimal fraction whose denominator retains a factor of `5`, whereas `Dec128`
       represents every decimal literal and unrounded `{+, -, neg, *}` expression with zero drift.
    3. Exact base-10 half-to-even (banker's) rounding (`roundHalfToEvenNat`, `roundHalfToEvenInt`,
       `Dec128.roundToScale`) with formal proofs of:
       - Exact-multiple identity (zero drift on representable values)
       - Nearest-neighbor optimality (`|n - q * 10^k| ≤ |n - m * 10^k|` and `2 * err ≤ 10^k`)
       - Strict uniqueness off exact midpoints
       - Exact tie-breaking parity (`2 ∣ q` at every midpoint `r = 5 * 10^(k-1)`)
       - Monotonicity and odd sign symmetry (`round(-n) = -round(n)`)
       - Idempotence and `Dec128Valid` invariant preservation
       - Zero cumulative bias across consecutive half-way ties
    4. Concrete `DecExpr` IR lowering soundness and master soundness theorem.
    5. Six concrete negative-control counterexample/refutation theorems (`f64` `0.1 + 0.2 ≠ 0.3`,
       half-away-from-zero tie bias, truncation nearest-neighbor violation, half-up sign asymmetry,
       double-rounding drift, and 34-digit overflow rejection).

  Standalone zero-trust Lean 4.36 (`Init` only). Zero `sorry`, `admit`, `axiom`, `unsafe`,
  `implemented_by`, `partial`, or `native_decide`.
-/

namespace ZedVerify.DecimalExactFixedRoundingSound

/-! ## 1. Exact Rational Semantics & Powers of 10 / 2 -/

/-- Exact power of 10 in `Nat`. -/
def pow10 (n : Nat) : Nat := 10 ^ n

theorem pow10_pos (n : Nat) : 0 < pow10 n := by
  unfold pow10
  exact Nat.pow_pos (by decide : 0 < 10)

theorem pow10_succ (n : Nat) : pow10 (n + 1) = pow10 n * 10 := by
  unfold pow10
  exact Nat.pow_succ 10 n

theorem pow10_add (a b : Nat) : pow10 (a + b) = pow10 a * pow10 b := by
  unfold pow10
  exact Nat.pow_add 10 a b

/-- Exact power of 2 in `Nat`. -/
def pow2 (n : Nat) : Nat := 2 ^ n

theorem pow2_pos (n : Nat) : 0 < pow2 n := by
  unfold pow2
  exact Nat.pow_pos (by decide : 0 < 2)

/-- Exact rational `num / den` with strictly positive denominator `den > 0`. -/
structure ExactRat where
  num : Int
  den : Nat
  den_pos : 0 < den
  deriving DecidableEq, Repr

/-- Cross-multiplied rational equality `a.num / a.den = b.num / b.den`. -/
def ExactRat.equiv (a b : ExactRat) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

instance (a b : ExactRat) : Decidable (ExactRat.equiv a b) :=
  inferInstanceAs (Decidable (a.num * (b.den : Int) = b.num * (a.den : Int)))

theorem ExactRat.equiv_refl (a : ExactRat) : ExactRat.equiv a a := rfl

theorem ExactRat.equiv_symm {a b : ExactRat} (h : ExactRat.equiv a b) :
    ExactRat.equiv b a := h.symm

theorem ExactRat.equiv_trans {a b c : ExactRat}
    (hab : ExactRat.equiv a b) (hbc : ExactRat.equiv b c) :
    ExactRat.equiv a c := by
  unfold ExactRat.equiv at *
  have hb_ne : (b.den : Int) ≠ 0 := by
    have := b.den_pos
    omega
  have h1 : a.num * (c.den : Int) * (b.den : Int) =
            c.num * (a.den : Int) * (b.den : Int) := by
    calc
      a.num * (c.den : Int) * (b.den : Int)
          = (a.num * (b.den : Int)) * (c.den : Int) := by ac_rfl
      _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [hab]
      _ = (b.num * (c.den : Int)) * (a.den : Int) := by ac_rfl
      _ = (c.num * (b.den : Int)) * (a.den : Int) := by rw [hbc]
      _ = c.num * (a.den : Int) * (b.den : Int) := by ac_rfl
  exact Int.eq_of_mul_eq_mul_right hb_ne h1

/-- Exact rational addition. -/
def ExactRat.add (a b : ExactRat) : ExactRat :=
  { num := a.num * (b.den : Int) + b.num * (a.den : Int)
    den := a.den * b.den
    den_pos := Nat.mul_pos a.den_pos b.den_pos }

/-- Exact rational negation. -/
def ExactRat.neg (a : ExactRat) : ExactRat :=
  { num := -a.num
    den := a.den
    den_pos := a.den_pos }

/-- Exact rational subtraction. -/
def ExactRat.sub (a b : ExactRat) : ExactRat :=
  ExactRat.add a (ExactRat.neg b)

/-- Exact rational multiplication. -/
def ExactRat.mul (a b : ExactRat) : ExactRat :=
  { num := a.num * b.num
    den := a.den * b.den
    den_pos := Nat.mul_pos a.den_pos b.den_pos }

theorem ExactRat.add_congr {a1 a2 b1 b2 : ExactRat}
    (ha : ExactRat.equiv a1 a2) (hb : ExactRat.equiv b1 b2) :
    ExactRat.equiv (ExactRat.add a1 b1) (ExactRat.add a2 b2) := by
  unfold ExactRat.equiv ExactRat.add at *
  simp only [Int.natCast_mul]
  rw [Int.add_mul, Int.add_mul]
  have h1 : a1.num * (b1.den : Int) * ((a2.den : Int) * (b2.den : Int)) =
            a2.num * (b2.den : Int) * ((a1.den : Int) * (b1.den : Int)) := by
    calc
      a1.num * (b1.den : Int) * ((a2.den : Int) * (b2.den : Int))
          = (a1.num * (a2.den : Int)) * ((b1.den : Int) * (b2.den : Int)) := by ac_rfl
      _ = (a2.num * (a1.den : Int)) * ((b1.den : Int) * (b2.den : Int)) := by rw [ha]
      _ = a2.num * (b2.den : Int) * ((a1.den : Int) * (b1.den : Int)) := by ac_rfl
  have h2 : b1.num * (a1.den : Int) * ((a2.den : Int) * (b2.den : Int)) =
            b2.num * (a2.den : Int) * ((a1.den : Int) * (b1.den : Int)) := by
    calc
      b1.num * (a1.den : Int) * ((a2.den : Int) * (b2.den : Int))
          = (b1.num * (b2.den : Int)) * ((a1.den : Int) * (a2.den : Int)) := by ac_rfl
      _ = (b2.num * (b1.den : Int)) * ((a1.den : Int) * (a2.den : Int)) := by rw [hb]
      _ = b2.num * (a2.den : Int) * ((a1.den : Int) * (b1.den : Int)) := by ac_rfl
  rw [h1, h2]

theorem ExactRat.neg_congr {a1 a2 : ExactRat} (ha : ExactRat.equiv a1 a2) :
    ExactRat.equiv (ExactRat.neg a1) (ExactRat.neg a2) := by
  unfold ExactRat.equiv ExactRat.neg at *
  rw [Int.neg_mul, Int.neg_mul, ha]

theorem ExactRat.sub_congr {a1 a2 b1 b2 : ExactRat}
    (ha : ExactRat.equiv a1 a2) (hb : ExactRat.equiv b1 b2) :
    ExactRat.equiv (ExactRat.sub a1 b1) (ExactRat.sub a2 b2) :=
  ExactRat.add_congr ha (ExactRat.neg_congr hb)

theorem ExactRat.mul_congr {a1 a2 b1 b2 : ExactRat}
    (ha : ExactRat.equiv a1 a2) (hb : ExactRat.equiv b1 b2) :
    ExactRat.equiv (ExactRat.mul a1 b1) (ExactRat.mul a2 b2) := by
  unfold ExactRat.equiv ExactRat.mul at *
  simp only [Int.natCast_mul]
  calc
    a1.num * b1.num * ((a2.den : Int) * (b2.den : Int))
        = (a1.num * (a2.den : Int)) * (b1.num * (b2.den : Int)) := by ac_rfl
    _ = (a2.num * (a1.den : Int)) * (b2.num * (b1.den : Int)) := by rw [ha, hb]
    _ = a2.num * b2.num * ((a1.den : Int) * (b1.den : Int)) := by ac_rfl

/-! ## 2. IEEE-754 `dec128` Fixed-Scale Decimal Representation & Invariants -/

/-- IEEE-754-2008 `decimal128` significand precision: 34 decimal digits. -/
def DEC128_MAX_DIGITS : Nat := 34

/-- Maximum significand magnitude for `decimal128`: `10^34 - 1`. -/
def DEC128_MAX_COEFF : Nat := pow10 DEC128_MAX_DIGITS - 1

/-- Maximum non-negative fractional scale for `decimal128` (`|q_min| = 6176`). -/
def DEC128_MAX_SCALE : Nat := 6176

/-- Fixed-scale `dec128` decimal value representing `coeff / 10^scale`. -/
structure Dec128 where
  coeff : Int
  scale : Nat
  deriving DecidableEq, Repr

/-- IEEE-754 `dec128` representation validity invariant. -/
def Dec128Valid (d : Dec128) : Prop :=
  d.coeff.natAbs ≤ DEC128_MAX_COEFF ∧ d.scale ≤ DEC128_MAX_SCALE

instance (d : Dec128) : Decidable (Dec128Valid d) :=
  inferInstanceAs (Decidable (d.coeff.natAbs ≤ DEC128_MAX_COEFF ∧ d.scale ≤ DEC128_MAX_SCALE))

/-- Exact rational denotation of a `Dec128` value. -/
def Dec128.toRat (d : Dec128) : ExactRat :=
  { num := d.coeff
    den := pow10 d.scale
    den_pos := pow10_pos d.scale }

/-- Lift a `Dec128` to a finer (larger or equal) base-10 scale without changing value. -/
def Dec128.alignUp (d : Dec128) (targetScale : Nat) : Dec128 :=
  if d.scale ≤ targetScale then
    { coeff := d.coeff * (pow10 (targetScale - d.scale) : Int)
      scale := targetScale }
  else d

theorem Dec128.alignUp_exact (d : Dec128) (targetScale : Nat) :
    ExactRat.equiv (d.alignUp targetScale).toRat d.toRat := by
  unfold Dec128.alignUp
  split
  · rename_i hle
    unfold ExactRat.equiv Dec128.toRat
    dsimp only
    have hpow : pow10 targetScale = pow10 d.scale * pow10 (targetScale - d.scale) := by
      have hadd : d.scale + (targetScale - d.scale) = targetScale := Nat.add_sub_of_le hle
      conv => lhs; rw [← hadd]
      exact pow10_add d.scale (targetScale - d.scale)
    rw [hpow, Int.natCast_mul]
    ac_rfl
  · exact ExactRat.equiv_refl d.toRat

/-- Exact base-10 addition on `Dec128` (aligns both operands to `max a.scale b.scale`). -/
def Dec128.add (a b : Dec128) : Dec128 :=
  let s := max a.scale b.scale
  let a' := a.alignUp s
  let b' := b.alignUp s
  { coeff := a'.coeff + b'.coeff, scale := s }

/-- Exact base-10 negation on `Dec128`. -/
def Dec128.neg (a : Dec128) : Dec128 :=
  { coeff := -a.coeff, scale := a.scale }

/-- Exact base-10 subtraction on `Dec128`. -/
def Dec128.sub (a b : Dec128) : Dec128 :=
  Dec128.add a (Dec128.neg b)

/-- Exact base-10 multiplication on `Dec128`. -/
def Dec128.mul (a b : Dec128) : Dec128 :=
  { coeff := a.coeff * b.coeff, scale := a.scale + b.scale }

theorem Dec128.alignUp_scale {d : Dec128} {s : Nat} (h : d.scale ≤ s) :
    (d.alignUp s).scale = s := by
  unfold Dec128.alignUp
  simp [h]

theorem Dec128.add_exact (a b : Dec128) :
    ExactRat.equiv (Dec128.add a b).toRat (ExactRat.add a.toRat b.toRat) := by
  let s := max a.scale b.scale
  have ha_le : a.scale ≤ s := Nat.le_max_left a.scale b.scale
  have hb_le : b.scale ≤ s := Nat.le_max_right a.scale b.scale
  have ha_eq : ExactRat.equiv (a.alignUp s).toRat a.toRat := Dec128.alignUp_exact a s
  have hb_eq : ExactRat.equiv (b.alignUp s).toRat b.toRat := Dec128.alignUp_exact b s
  have hsum_same : ExactRat.equiv (Dec128.add a b).toRat
      (ExactRat.add (a.alignUp s).toRat (b.alignUp s).toRat) := by
    unfold ExactRat.equiv ExactRat.add Dec128.add Dec128.toRat
    dsimp only
    have hsa : (a.alignUp s).scale = s := Dec128.alignUp_scale ha_le
    have hsb : (b.alignUp s).scale = s := Dec128.alignUp_scale hb_le
    rw [hsa, hsb]
    simp only [Int.natCast_mul]
    rw [Int.add_mul, Int.add_mul]
    have ht1 : (a.alignUp s).coeff * ((pow10 s : Int) * (pow10 s : Int)) =
               (a.alignUp s).coeff * (pow10 s : Int) * (pow10 s : Int) := by ac_rfl
    have ht2 : (b.alignUp s).coeff * ((pow10 s : Int) * (pow10 s : Int)) =
               (b.alignUp s).coeff * (pow10 s : Int) * (pow10 s : Int) := by ac_rfl
    rw [ht1, ht2]
  exact ExactRat.equiv_trans hsum_same (ExactRat.add_congr ha_eq hb_eq)

theorem Dec128.neg_exact (a : Dec128) :
    ExactRat.equiv (Dec128.neg a).toRat (ExactRat.neg a.toRat) := rfl

theorem Dec128.sub_exact (a b : Dec128) :
    ExactRat.equiv (Dec128.sub a b).toRat (ExactRat.sub a.toRat b.toRat) := by
  unfold Dec128.sub ExactRat.sub
  exact ExactRat.equiv_trans (Dec128.add_exact a (Dec128.neg b))
    (ExactRat.add_congr (ExactRat.equiv_refl a.toRat) (Dec128.neg_exact b))

theorem Dec128.mul_exact (a b : Dec128) :
    ExactRat.equiv (Dec128.mul a b).toRat (ExactRat.mul a.toRat b.toRat) := by
  unfold ExactRat.equiv ExactRat.mul Dec128.mul Dec128.toRat
  dsimp only
  rw [pow10_add]

/-! ## 3. Binary Floating-Point Representation Drift Obstruction -/

/-- Finite dyadic binary floating-point value `mantissa / 2^exp2` (arbitrary precision). -/
structure BinFloat where
  mantissa : Int
  exp2 : Nat
  deriving DecidableEq, Repr

/-- Exact rational denotation of a binary float. -/
def BinFloat.toRat (f : BinFloat) : ExactRat :=
  { num := f.mantissa
    den := pow2 f.exp2
    den_pos := pow2_pos f.exp2 }

/-- Representation drift predicate: two rational denotations fail to be equal. -/
def HasReprDrift (actual target : ExactRat) : Prop :=
  ¬ ExactRat.equiv actual target

instance (actual target : ExactRat) : Decidable (HasReprDrift actual target) :=
  inferInstanceAs (Decidable (¬ ExactRat.equiv actual target))

/-- Fundamental arithmetic obstruction: no power of 2 is divisible by 5. -/
theorem pow2_mod_five_ne_zero (k : Nat) : pow2 k % 5 ≠ 0 := by
  induction k with
  | zero => decide
  | succ k ih =>
    unfold pow2 at *
    rw [Nat.pow_succ]
    omega

/-- Helper: product of two `Nat`s coprime to 5 is not divisible by 5. -/
private theorem mul_mod_five_ne_zero {x y : Nat} (hx : x % 5 ≠ 0) (hy : y % 5 ≠ 0) :
    (x * y) % 5 ≠ 0 := by
  rw [Nat.mul_mod]
  have hx' : x % 5 = 1 ∨ x % 5 = 2 ∨ x % 5 = 3 ∨ x % 5 = 4 := by omega
  have hy' : y % 5 = 1 ∨ y % 5 = 2 ∨ y % 5 = 3 ∨ y % 5 = 4 := by omega
  rcases hx' with h1 | h1 | h1 | h1 <;>
  rcases hy' with h2 | h2 | h2 | h2 <;>
  rw [h1, h2] <;> decide

/-- General dyadic-vs-decimal obstruction: if `scale ≥ 1` and `5` does not divide `coeff`,
    NO finite binary float of ANY bit width can represent `coeff / 10^scale` without drift. -/
theorem no_binfloat_represents_non_dyadic_decimal
    (coeff : Int) (scale : Nat) (hscale : 1 ≤ scale) (hnot5 : coeff.natAbs % 5 ≠ 0)
    (f : BinFloat) :
    HasReprDrift f.toRat (Dec128.mk coeff scale).toRat := by
  unfold HasReprDrift ExactRat.equiv BinFloat.toRat Dec128.toRat
  dsimp only
  intro heq
  have habs : (f.mantissa * (pow10 scale : Int)).natAbs =
              (coeff * (pow2 f.exp2 : Int)).natAbs := by
    rw [heq]
  simp only [Int.natAbs_mul, Int.natAbs_natCast] at habs
  have h5_pow10 : pow10 scale % 5 = 0 := by
    cases scale with
    | zero => omega
    | succ s' =>
      rw [pow10_succ]
      omega
  have hlhs_mod5 : (f.mantissa.natAbs * pow10 scale) % 5 = 0 := by
    rw [Nat.mul_mod, h5_pow10]
    simp
  have hrhs_mod5 : (coeff.natAbs * pow2 f.exp2) % 5 = 0 := by
    rw [← habs]
    exact hlhs_mod5
  exact mul_mod_five_ne_zero hnot5 (pow2_mod_five_ne_zero f.exp2) hrhs_mod5

/-- Concrete decimal `0.1` (`1 / 10^1`). -/
def decOneTenth : Dec128 := { coeff := 1, scale := 1 }

/-- Concrete decimal `0.01` (`1 / 10^2`). -/
def decOneCent : Dec128 := { coeff := 1, scale := 2 }

/-- No binary float of ANY precision can represent `0.1` without drift. -/
theorem no_binfloat_represents_one_tenth (f : BinFloat) :
    HasReprDrift f.toRat decOneTenth.toRat :=
  no_binfloat_represents_non_dyadic_decimal 1 1 (by decide) (by decide) f

/-- No binary float of ANY precision can represent `0.01` without drift. -/
theorem no_binfloat_represents_one_cent (f : BinFloat) :
    HasReprDrift f.toRat decOneCent.toRat :=
  no_binfloat_represents_non_dyadic_decimal 1 2 (by decide) (by decide) f

/-- Conversely, every decimal literal `c / 10^s` has zero drift in `Dec128`. -/
theorem dec128_zero_literal_drift (c : Int) (s : Nat) :
    ExactRat.equiv (Dec128.mk c s).toRat ⟨c, pow10 s, pow10_pos s⟩ :=
  ExactRat.equiv_refl _

/-! ## 4. Exact Base-10 Half-to-Even (Banker's) Rounding & Core Theorems -/

/-- Half of `10^(k' + 1)` is `5 * 10^k'`. -/
def halfPow10 (k' : Nat) : Nat := 5 * pow10 k'

theorem two_mul_halfPow10 (k' : Nat) : 2 * halfPow10 k' = pow10 (k' + 1) := by
  unfold halfPow10
  rw [pow10_succ]
  omega

theorem halfPow10_pos (k' : Nat) : 0 < halfPow10 k' := by
  unfold halfPow10
  have hp := pow10_pos k'
  omega

/-- Exact non-negative base-10 half-to-even rounding dividing `a` by `10^k`. -/
def roundHalfToEvenNat (a : Nat) : Nat → Nat
  | 0 => a
  | k' + 1 =>
    let d := pow10 (k' + 1)
    let q := a / d
    let r := a % d
    let h := halfPow10 k'
    if r < h then q
    else if h < r then q + 1
    else if q % 2 == 0 then q else q + 1

/-- Exact signed base-10 half-to-even rounding dividing `n` by `10^k`. -/
def roundHalfToEvenInt (n : Int) (k : Nat) : Int :=
  if n < 0 then - (roundHalfToEvenNat n.natAbs k : Int)
  else (roundHalfToEvenNat n.natAbs k : Int)

/-- Exact distance `|x - y|` in `Nat`. -/
def intAbsDist (x y : Int) : Nat := (x - y).natAbs

theorem roundHalfToEvenNat_zero (k : Nat) : roundHalfToEvenNat 0 k = 0 := by
  cases k with
  | zero => rfl
  | succ k' =>
    unfold roundHalfToEvenNat
    have hpos : 0 < halfPow10 k' := halfPow10_pos k'
    simp [hpos]

theorem roundHalfToEvenInt_zero (k : Nat) : roundHalfToEvenInt 0 k = 0 := by
  unfold roundHalfToEvenInt
  simp [roundHalfToEvenNat_zero]

/-- Odd sign symmetry: `roundHalfToEvenInt (-n) k = - roundHalfToEvenInt n k`. -/
theorem roundHalfToEvenInt_neg (n : Int) (k : Nat) :
    roundHalfToEvenInt (-n) k = - roundHalfToEvenInt n k := by
  unfold roundHalfToEvenInt
  simp only [Int.natAbs_neg]
  by_cases hn0 : n = 0
  · subst hn0
    simp [roundHalfToEvenNat_zero]
  · by_cases hneg : n < 0
    · have hpos : ¬ (-n < 0) := by omega
      simp only [hneg, hpos, ↓reduceIte, Int.neg_neg]
    · have hpos : -n < 0 := by omega
      simp only [hneg, hpos, ↓reduceIte]

/-- Exact-multiple identity on `Nat`: no drift when `a = m * 10^k`. -/
theorem roundHalfToEvenNat_exact_multiple (m k : Nat) :
    roundHalfToEvenNat (m * pow10 k) k = m := by
  cases k with
  | zero =>
    unfold roundHalfToEvenNat pow10
    simp
  | succ k' =>
    unfold roundHalfToEvenNat
    have hd_pos : 0 < pow10 (k' + 1) := pow10_pos (k' + 1)
    have hq : (m * pow10 (k' + 1)) / pow10 (k' + 1) = m := Nat.mul_div_cancel m hd_pos
    have hr : (m * pow10 (k' + 1)) % pow10 (k' + 1) = 0 := Nat.mul_mod_left m (pow10 (k' + 1))
    have hh_pos : 0 < halfPow10 k' := halfPow10_pos k'
    simp [hq, hr, hh_pos]

/-- Exact-multiple identity on `Int`: zero drift on already-representable values. -/
theorem roundHalfToEvenInt_exact_multiple (m : Int) (k : Nat) :
    roundHalfToEvenInt (m * (pow10 k : Int)) k = m := by
  have hd_pos : 0 < pow10 k := pow10_pos k
  unfold roundHalfToEvenInt
  have habs : (m * (pow10 k : Int)).natAbs = m.natAbs * pow10 k := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
  rw [habs, roundHalfToEvenNat_exact_multiple]
  by_cases hm : m < 0
  · have hmul : m * (pow10 k : Int) < 0 :=
      Int.mul_neg_of_neg_of_pos hm (by omega)
    simp only [hmul, ↓reduceIte]
    omega
  · have hmul : ¬ (m * (pow10 k : Int) < 0) := by
      have hge : 0 ≤ m := by omega
      have hge2 : 0 ≤ (pow10 k : Int) := by omega
      have := Int.mul_nonneg hge hge2
      omega
    simp only [hmul, ↓reduceIte]
    omega

/-- Magnitude bound: `roundHalfToEvenNat a k ≤ a` for all `a, k : Nat`. -/
theorem roundHalfToEvenNat_le_self (a k : Nat) :
    roundHalfToEvenNat a k ≤ a := by
  cases k with
  | zero =>
    unfold roundHalfToEvenNat
    exact Nat.le_refl a
  | succ k' =>
    unfold roundHalfToEvenNat
    dsimp only
    have hd_ge : 10 ≤ pow10 (k' + 1) := by
      rw [pow10_succ]
      have hp := pow10_pos k'
      omega
    have hdiv_eq : pow10 (k' + 1) * (a / pow10 (k' + 1)) + a % pow10 (k' + 1) = a :=
      Nat.div_add_mod a (pow10 (k' + 1))
    have hq_mul : 10 * (a / pow10 (k' + 1)) ≤ pow10 (k' + 1) * (a / pow10 (k' + 1)) :=
      Nat.mul_le_mul_right (a / pow10 (k' + 1)) hd_ge
    have hq_le : a / pow10 (k' + 1) ≤ a := Nat.div_le_self a (pow10 (k' + 1))
    have hhalf_ge : 5 ≤ halfPow10 k' := by
      unfold halfPow10
      have hp := pow10_pos k'
      omega
    split
    · exact hq_le
    · split
      · rename_i _ hgt
        omega
      · split
        · exact hq_le
        · rename_i hlt_not hgt_not _
          omega

/-- Half-ULP error bound on `Nat`: `2 * |a - roundHalfToEvenNat a k * 10^k| ≤ 10^k`. -/
theorem roundHalfToEvenNat_half_ulp (a k : Nat) :
    2 * intAbsDist (a : Int) ((roundHalfToEvenNat a k * pow10 k : Nat) : Int) ≤ pow10 k := by
  cases k with
  | zero =>
    unfold roundHalfToEvenNat intAbsDist pow10
    simp
  | succ k' =>
    unfold roundHalfToEvenNat intAbsDist
    dsimp only
    have hdiv : pow10 (k' + 1) * (a / pow10 (k' + 1)) + a % pow10 (k' + 1) = a :=
      Nat.div_add_mod a (pow10 (k' + 1))
    have h2h : 2 * halfPow10 k' = pow10 (k' + 1) := two_mul_halfPow10 k'
    have hr_lt : a % pow10 (k' + 1) < pow10 (k' + 1) := Nat.mod_lt a (pow10_pos (k' + 1))
    have hqd : (a / pow10 (k' + 1)) * pow10 (k' + 1) = pow10 (k' + 1) * (a / pow10 (k' + 1)) :=
      Nat.mul_comm _ _
    have hq1d : (a / pow10 (k' + 1) + 1) * pow10 (k' + 1) =
                pow10 (k' + 1) * (a / pow10 (k' + 1)) + pow10 (k' + 1) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
    split
    · rename_i hlt
      omega
    · split
      · rename_i _ hgt
        omega
      · rename_i hlt_not hgt_not
        split <;> omega

/-- Nearest-neighbor optimality on `Nat`: for EVERY integer `m : Int`,
    `roundHalfToEvenNat a k` is at least as close to `a` as `m * 10^k`. -/
theorem roundHalfToEvenNat_nearest (a k : Nat) (m : Int) :
    intAbsDist (a : Int) ((roundHalfToEvenNat a k : Int) * (pow10 k : Int)) ≤
    intAbsDist (a : Int) (m * (pow10 k : Int)) := by
  have hhalf : 2 * intAbsDist (a : Int) ((roundHalfToEvenNat a k * pow10 k : Nat) : Int) ≤ pow10 k :=
    roundHalfToEvenNat_half_ulp a k
  have hmul_eq : (roundHalfToEvenNat a k : Int) * (pow10 k : Int) =
                 ((roundHalfToEvenNat a k * pow10 k : Nat) : Int) := by
    rw [Int.natCast_mul]
  rw [hmul_eq]
  by_cases hm : m = (roundHalfToEvenNat a k : Int)
  · subst hm
    rw [Int.natCast_mul]
    exact Nat.le_refl _
  · unfold intAbsDist at *
    have hdiff_ge : pow10 k ≤ (((roundHalfToEvenNat a k : Int) - m) * (pow10 k : Int)).natAbs := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      have hne : ((roundHalfToEvenNat a k : Int) - m).natAbs ≥ 1 := by omega
      calc
        pow10 k = 1 * pow10 k := (Nat.one_mul (pow10 k)).symm
        _ ≤ ((roundHalfToEvenNat a k : Int) - m).natAbs * pow10 k :=
            Nat.mul_le_mul_right (pow10 k) hne
    have htri : (((roundHalfToEvenNat a k : Int) - m) * (pow10 k : Int)).natAbs ≤
                ((a : Int) - m * (pow10 k : Int)).natAbs +
                ((a : Int) - ((roundHalfToEvenNat a k * pow10 k : Nat) : Int)).natAbs := by
      have hrewrite : ((roundHalfToEvenNat a k : Int) - m) * (pow10 k : Int) =
                      ((a : Int) - m * (pow10 k : Int)) -
                      ((a : Int) - ((roundHalfToEvenNat a k * pow10 k : Nat) : Int)) := by
        rw [Int.sub_mul, ← Int.natCast_mul]
        omega
      rw [hrewrite]
      omega
    omega

/-- Strict uniqueness off exact ties on `Nat`: when `r ≠ half`, `roundHalfToEvenNat a k`
    is strictly closer than every other integer `m`. -/
theorem roundHalfToEvenNat_unique_off_tie (a k' : Nat)
    (hnot_tie : a % pow10 (k' + 1) ≠ halfPow10 k') (m : Int)
    (hm : m ≠ (roundHalfToEvenNat a (k' + 1) : Int)) :
    intAbsDist (a : Int) ((roundHalfToEvenNat a (k' + 1) : Int) * (pow10 (k' + 1) : Int)) <
    intAbsDist (a : Int) (m * (pow10 (k' + 1) : Int)) := by
  have hstrict_half :
      2 * intAbsDist (a : Int) ((roundHalfToEvenNat a (k' + 1) * pow10 (k' + 1) : Nat) : Int) <
      pow10 (k' + 1) := by
    unfold roundHalfToEvenNat intAbsDist
    dsimp only
    have hdiv : pow10 (k' + 1) * (a / pow10 (k' + 1)) + a % pow10 (k' + 1) = a :=
      Nat.div_add_mod a (pow10 (k' + 1))
    have h2h : 2 * halfPow10 k' = pow10 (k' + 1) := two_mul_halfPow10 k'
    have hr_lt : a % pow10 (k' + 1) < pow10 (k' + 1) := Nat.mod_lt a (pow10_pos (k' + 1))
    have hqd : (a / pow10 (k' + 1)) * pow10 (k' + 1) = pow10 (k' + 1) * (a / pow10 (k' + 1)) :=
      Nat.mul_comm _ _
    have hq1d : (a / pow10 (k' + 1) + 1) * pow10 (k' + 1) =
                pow10 (k' + 1) * (a / pow10 (k' + 1)) + pow10 (k' + 1) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
    split
    · rename_i hlt; omega
    · split
      · rename_i _ hgt; omega
      · rename_i hlt_not hgt_not
        exfalso
        exact hnot_tie (by omega)
  have hmul_eq : (roundHalfToEvenNat a (k' + 1) : Int) * (pow10 (k' + 1) : Int) =
                 ((roundHalfToEvenNat a (k' + 1) * pow10 (k' + 1) : Nat) : Int) := by
    rw [Int.natCast_mul]
  rw [hmul_eq]
  unfold intAbsDist at *
  have hdiff_ge :
      pow10 (k' + 1) ≤ (((roundHalfToEvenNat a (k' + 1) : Int) - m) * (pow10 (k' + 1) : Int)).natAbs := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    have hne : ((roundHalfToEvenNat a (k' + 1) : Int) - m).natAbs ≥ 1 := by omega
    calc
      pow10 (k' + 1) = 1 * pow10 (k' + 1) := (Nat.one_mul (pow10 (k' + 1))).symm
      _ ≤ ((roundHalfToEvenNat a (k' + 1) : Int) - m).natAbs * pow10 (k' + 1) :=
          Nat.mul_le_mul_right (pow10 (k' + 1)) hne
  have htri :
      (((roundHalfToEvenNat a (k' + 1) : Int) - m) * (pow10 (k' + 1) : Int)).natAbs ≤
      ((a : Int) - m * (pow10 (k' + 1) : Int)).natAbs +
      ((a : Int) - ((roundHalfToEvenNat a (k' + 1) * pow10 (k' + 1) : Nat) : Int)).natAbs := by
    have hrewrite :
        ((roundHalfToEvenNat a (k' + 1) : Int) - m) * (pow10 (k' + 1) : Int) =
        ((a : Int) - m * (pow10 (k' + 1) : Int)) -
        ((a : Int) - ((roundHalfToEvenNat a (k' + 1) * pow10 (k' + 1) : Nat) : Int)) := by
      rw [Int.sub_mul, ← Int.natCast_mul]
      omega
    rw [hrewrite]
    omega
  omega

/-- Signed nearest-neighbor optimality: for EVERY `n, m : Int` and `k : Nat`,
    `roundHalfToEvenInt n k` is at least as close to `n` as `m * 10^k`. -/
theorem roundHalfToEvenInt_nearest (n : Int) (k : Nat) (m : Int) :
    intAbsDist n (roundHalfToEvenInt n k * (pow10 k : Int)) ≤
    intAbsDist n (m * (pow10 k : Int)) := by
  by_cases hneg : n < 0
  · have hnat : (n.natAbs : Int) = -n := by omega
    have hstep := roundHalfToEvenNat_nearest n.natAbs k (-m)
    unfold roundHalfToEvenInt
    simp only [hneg, ↓reduceIte]
    unfold intAbsDist at *
    have h1 : (-(roundHalfToEvenNat n.natAbs k : Int)) * (pow10 k : Int) =
              -((roundHalfToEvenNat n.natAbs k : Int) * (pow10 k : Int)) := Int.neg_mul _ _
    have h2 : (n - -((roundHalfToEvenNat n.natAbs k : Int) * (pow10 k : Int))).natAbs =
              ((n.natAbs : Int) - (roundHalfToEvenNat n.natAbs k : Int) * (pow10 k : Int)).natAbs := by
      rw [hnat]
      have : -n - (roundHalfToEvenNat n.natAbs k : Int) * (pow10 k : Int) =
             -(n - -((roundHalfToEvenNat n.natAbs k : Int) * (pow10 k : Int))) := by omega
      rw [this, Int.natAbs_neg]
    have h3 : (n - m * (pow10 k : Int)).natAbs =
              ((n.natAbs : Int) - (-m) * (pow10 k : Int)).natAbs := by
      rw [hnat, Int.neg_mul]
      have : -n - -(m * (pow10 k : Int)) = -(n - m * (pow10 k : Int)) := by omega
      rw [this, Int.natAbs_neg]
    rw [h1, h2, h3]
    exact hstep
  · have hnat : (n.natAbs : Int) = n := by omega
    unfold roundHalfToEvenInt
    simp only [hneg, ↓reduceIte]
    have hstep := roundHalfToEvenNat_nearest n.natAbs k m
    rw [hnat] at hstep
    exact hstep

/-- Signed half-ULP error bound: `2 * |n - roundHalfToEvenInt n k * 10^k| ≤ 10^k`. -/
theorem roundHalfToEvenInt_half_ulp (n : Int) (k : Nat) :
    2 * intAbsDist n (roundHalfToEvenInt n k * (pow10 k : Int)) ≤ pow10 k := by
  by_cases hneg : n < 0
  · have hnat : (n.natAbs : Int) = -n := by omega
    have hstep := roundHalfToEvenNat_half_ulp n.natAbs k
    unfold roundHalfToEvenInt
    simp only [hneg, ↓reduceIte]
    unfold intAbsDist at *
    have h1 : (-(roundHalfToEvenNat n.natAbs k : Int)) * (pow10 k : Int) =
              -((roundHalfToEvenNat n.natAbs k * pow10 k : Nat) : Int) := by
      rw [Int.neg_mul, Int.natCast_mul]
    rw [h1]
    have h2 : (n - -((roundHalfToEvenNat n.natAbs k * pow10 k : Nat) : Int)).natAbs =
              ((n.natAbs : Int) - ((roundHalfToEvenNat n.natAbs k * pow10 k : Nat) : Int)).natAbs := by
      rw [hnat]
      have : -n - ((roundHalfToEvenNat n.natAbs k * pow10 k : Nat) : Int) =
             -(n - -((roundHalfToEvenNat n.natAbs k * pow10 k : Nat) : Int)) := by omega
      rw [this, Int.natAbs_neg]
    rw [h2]
    exact hstep
  · have hnat : (n.natAbs : Int) = n := by omega
    unfold roundHalfToEvenInt
    simp only [hneg, ↓reduceIte]
    have hstep := roundHalfToEvenNat_half_ulp n.natAbs k
    rw [← Int.natCast_mul]
    unfold intAbsDist at *
    rw [← hnat]
    exact hstep

/-- Exact tie-breaking parity on `Nat`: at every midpoint `a % 10^(k'+1) = 5 * 10^k'`,
    the rounded quotient is even. -/
theorem roundHalfToEvenNat_tie_even (a k' : Nat)
    (htie : a % pow10 (k' + 1) = halfPow10 k') :
    roundHalfToEvenNat a (k' + 1) % 2 = 0 := by
  unfold roundHalfToEvenNat
  dsimp only
  rw [htie]
  have h1 : ¬ (halfPow10 k' < halfPow10 k') := Nat.lt_irrefl _
  simp only [h1, ↓reduceIte]
  split
  · rename_i heven
    exact beq_iff_eq.mp heven
  · rename_i hodd
    have hne : a / pow10 (k' + 1) % 2 ≠ 0 := by
      intro h0
      exact hodd (beq_iff_eq.mpr h0)
    omega

/-- Signed tie-breaking parity: at every midpoint `n.natAbs % 10^(k'+1) = 5 * 10^k'`,
    `roundHalfToEvenInt n (k'+1)` is even (`% 2 = 0`). -/
theorem roundHalfToEvenInt_tie_even (n : Int) (k' : Nat)
    (htie : n.natAbs % pow10 (k' + 1) = halfPow10 k') :
    roundHalfToEvenInt n (k' + 1) % 2 = 0 := by
  have heven := roundHalfToEvenNat_tie_even n.natAbs k' htie
  unfold roundHalfToEvenInt
  split <;> omega

/-- Lower and upper quotient bracket: `a / d ≤ roundHalfToEvenNat a (k'+1) ≤ a / d + 1`. -/
theorem roundHalfToEvenNat_bounds (a k' : Nat) :
    a / pow10 (k' + 1) ≤ roundHalfToEvenNat a (k' + 1) ∧
    roundHalfToEvenNat a (k' + 1) ≤ a / pow10 (k' + 1) + 1 := by
  unfold roundHalfToEvenNat
  dsimp only
  split
  · omega
  · split
    · omega
    · split <;> omega

/-- Monotonicity on `Nat`: `a ≤ b → roundHalfToEvenNat a k ≤ roundHalfToEvenNat b k`. -/
theorem roundHalfToEvenNat_mono {a b : Nat} (hab : a ≤ b) (k : Nat) :
    roundHalfToEvenNat a k ≤ roundHalfToEvenNat b k := by
  cases k with
  | zero => exact hab
  | succ k' =>
    have hq_le : a / pow10 (k' + 1) ≤ b / pow10 (k' + 1) := Nat.div_le_div_right hab
    by_cases hq_eq : a / pow10 (k' + 1) = b / pow10 (k' + 1)
    · have hr_le : a % pow10 (k' + 1) ≤ b % pow10 (k' + 1) := by
        have hda := Nat.div_add_mod a (pow10 (k' + 1))
        have hdb := Nat.div_add_mod b (pow10 (k' + 1))
        rw [hq_eq] at hda
        omega
      unfold roundHalfToEvenNat
      dsimp only
      rw [hq_eq]
      by_cases ha1 : a % pow10 (k' + 1) < halfPow10 k'
      · simp only [ha1, ↓reduceIte]
        by_cases hb1 : b % pow10 (k' + 1) < halfPow10 k'
        · simp only [hb1, ↓reduceIte]; omega
        · simp only [hb1, ↓reduceIte]
          by_cases hb2 : halfPow10 k' < b % pow10 (k' + 1)
          · simp only [hb2, ↓reduceIte]; omega
          · simp only [hb2, ↓reduceIte]; split <;> omega
      · simp only [ha1, ↓reduceIte]
        have hb1 : ¬ (b % pow10 (k' + 1) < halfPow10 k') := by omega
        simp only [hb1, ↓reduceIte]
        by_cases ha2 : halfPow10 k' < a % pow10 (k' + 1)
        · have hb2 : halfPow10 k' < b % pow10 (k' + 1) := by omega
          simp only [ha2, hb2, ↓reduceIte]; omega
        · simp only [ha2, ↓reduceIte]
          by_cases hb2 : halfPow10 k' < b % pow10 (k' + 1)
          · simp only [hb2, ↓reduceIte]; split <;> omega
          · simp only [hb2, ↓reduceIte]; split <;> omega
    · have ha_hi := (roundHalfToEvenNat_bounds a k').2
      have hb_lo := (roundHalfToEvenNat_bounds b k').1
      omega

/-- Monotonicity on `Int`: `a ≤ b → roundHalfToEvenInt a k ≤ roundHalfToEvenInt b k`. -/
theorem roundHalfToEvenInt_mono {a b : Int} (hab : a ≤ b) (k : Nat) :
    roundHalfToEvenInt a k ≤ roundHalfToEvenInt b k := by
  unfold roundHalfToEvenInt
  by_cases ha : a < 0
  · by_cases hb : b < 0
    · simp only [ha, hb, ↓reduceIte]
      have hnat : b.natAbs ≤ a.natAbs := by omega
      have hmono := roundHalfToEvenNat_mono hnat k
      omega
    · simp only [ha, hb, ↓reduceIte]
      omega
  · have hb : ¬ (b < 0) := by omega
    simp only [ha, hb, ↓reduceIte]
    have hnat : a.natAbs ≤ b.natAbs := by omega
    have hmono := roundHalfToEvenNat_mono hnat k
    omega

/-- Zero cumulative bias across consecutive half-way ties at `k = 1`:
    for every `m : Nat`, rounding `(2m + 0.5)` and `(2m + 1.5)` sums to `4m + 2`,
    matching the exact rational sum `(20m + 5 + 20m + 15) / 10 = 4m + 2` with ZERO drift. -/
theorem roundHalfToEvenNat_adjacent_ties_unbiased (m : Nat) :
    roundHalfToEvenNat (20 * m + 5) 1 + roundHalfToEvenNat (20 * m + 15) 1 = 4 * m + 2 := by
  unfold roundHalfToEvenNat halfPow10 pow10
  dsimp only
  have h1 : (20 * m + 5) / 10 = 2 * m := by omega
  have h2 : (20 * m + 5) % 10 = 5 := by omega
  have h3 : (20 * m + 15) / 10 = 2 * m + 1 := by omega
  have h4 : (20 * m + 15) % 10 = 5 := by omega
  have h5 : (2 * m) % 2 = 0 := by omega
  have h6 : (2 * m + 1) % 2 = 1 := by omega
  simp [h1, h2, h3, h4, h5, h6]
  omega

/-! ## 5. `Dec128.roundToScale`, Idempotence & Validity Preservation -/

/-- Rescale a `Dec128` value to `targetScale`:
    - If `targetScale ≥ d.scale`, lift exactly (`alignUp`).
    - If `targetScale < d.scale`, apply exact base-10 half-to-even rounding by `10^(d.scale - targetScale)`. -/
def Dec128.roundToScale (d : Dec128) (targetScale : Nat) : Dec128 :=
  if d.scale ≤ targetScale then
    d.alignUp targetScale
  else
    { coeff := roundHalfToEvenInt d.coeff (d.scale - targetScale)
      scale := targetScale }

theorem Dec128.roundToScale_scale (d : Dec128) (targetScale : Nat) :
    (d.roundToScale targetScale).scale = targetScale := by
  unfold Dec128.roundToScale
  split
  · rename_i hle
    exact Dec128.alignUp_scale hle
  · rfl

/-- Rescaling to the same or finer scale has zero rounding error. -/
theorem Dec128.roundToScale_exact_when_finer (d : Dec128) {targetScale : Nat}
    (hle : d.scale ≤ targetScale) :
    ExactRat.equiv (d.roundToScale targetScale).toRat d.toRat := by
  unfold Dec128.roundToScale
  simp only [hle, ↓reduceIte]
  exact Dec128.alignUp_exact d targetScale

/-- Idempotence: rounding twice to the same `targetScale` is identical to rounding once. -/
theorem Dec128.roundToScale_idempotent (d : Dec128) (targetScale : Nat) :
    (d.roundToScale targetScale).roundToScale targetScale = d.roundToScale targetScale := by
  have hs : (d.roundToScale targetScale).scale = targetScale :=
    Dec128.roundToScale_scale d targetScale
  cases hr : d.roundToScale targetScale with
  | mk c s =>
    rw [hr] at hs
    dsimp only at hs
    subst hs
    unfold Dec128.roundToScale Dec128.alignUp pow10
    simp

/-- Validity preservation: coarsening a valid `Dec128` via half-to-even rounding
    always stays within the 34-digit significand cap and 6176 scale cap. -/
theorem Dec128.roundToScale_preserves_valid (d : Dec128) (targetScale : Nat)
    (hvalid : Dec128Valid d) (hcoarser : targetScale ≤ d.scale) :
    Dec128Valid (d.roundToScale targetScale) := by
  unfold Dec128Valid at *
  rcases hvalid with ⟨hcoeff, hscale⟩
  unfold Dec128.roundToScale
  by_cases hle : d.scale ≤ targetScale
  · have heq : targetScale = d.scale := Nat.le_antisymm hcoarser hle
    subst heq
    simp only [Nat.le_refl, ↓reduceIte]
    unfold Dec128.alignUp pow10
    simp [hcoeff, hscale]
  · simp only [hle, ↓reduceIte]
    constructor
    · unfold roundHalfToEvenInt
      split
      · rw [Int.natAbs_neg, Int.natAbs_natCast]
        exact Nat.le_trans (roundHalfToEvenNat_le_self d.coeff.natAbs (d.scale - targetScale)) hcoeff
      · rw [Int.natAbs_natCast]
        exact Nat.le_trans (roundHalfToEvenNat_le_self d.coeff.natAbs (d.scale - targetScale)) hcoeff
    · exact Nat.le_trans hcoarser hscale

/-- Nearest-neighbor optimality of `Dec128.roundToScale` when coarsening (`targetScale < d.scale`). -/
theorem Dec128.roundToScale_coarsen_nearest (d : Dec128) (targetScale : Nat)
    (hlt : targetScale < d.scale) (m : Int) :
    intAbsDist d.coeff ((d.roundToScale targetScale).coeff * (pow10 (d.scale - targetScale) : Int)) ≤
    intAbsDist d.coeff (m * (pow10 (d.scale - targetScale) : Int)) := by
  unfold Dec128.roundToScale
  have hnot : ¬ (d.scale ≤ targetScale) := by omega
  simp only [hnot, ↓reduceIte]
  exact roundHalfToEvenInt_nearest d.coeff (d.scale - targetScale) m

/-! ## 6. Concrete `DecExpr` IR Lowering & Master Soundness Theorem -/

/-- Concrete Zed decimal fixed-point expression IR. -/
inductive DecExpr where
  | lit (coeff : Int) (scale : Nat)
  | add (a b : DecExpr)
  | sub (a b : DecExpr)
  | neg (a : DecExpr)
  | mul (a b : DecExpr)
  | roundTo (e : DecExpr) (targetScale : Nat)
  deriving DecidableEq, Repr

/-- Predicate identifying the exact unrounded fragment of `DecExpr`. -/
def DecExpr.isUnrounded : DecExpr → Bool
  | .lit _ _ => true
  | .add a b => a.isUnrounded && b.isUnrounded
  | .sub a b => a.isUnrounded && b.isUnrounded
  | .neg a => a.isUnrounded
  | .mul a b => a.isUnrounded && b.isUnrounded
  | .roundTo _ _ => false

/-- Exact `Dec128` operational evaluator for `DecExpr`. -/
def evalDec128 : DecExpr → Dec128
  | .lit c s => { coeff := c, scale := s }
  | .add a b => Dec128.add (evalDec128 a) (evalDec128 b)
  | .sub a b => Dec128.sub (evalDec128 a) (evalDec128 b)
  | .neg a => Dec128.neg (evalDec128 a)
  | .mul a b => Dec128.mul (evalDec128 a) (evalDec128 b)
  | .roundTo e s => (evalDec128 e).roundToScale s

/-- Reference exact rational evaluator for `DecExpr` (rounds only at explicit `roundTo` nodes). -/
def evalExactRat : DecExpr → ExactRat
  | .lit c s => { num := c, den := pow10 s, den_pos := pow10_pos s }
  | .add a b => ExactRat.add (evalExactRat a) (evalExactRat b)
  | .sub a b => ExactRat.sub (evalExactRat a) (evalExactRat b)
  | .neg a => ExactRat.neg (evalExactRat a)
  | .mul a b => ExactRat.mul (evalExactRat a) (evalExactRat b)
  | .roundTo e s => ((evalDec128 e).roundToScale s).toRat

/-- Zero representation drift across arbitrary unrounded `DecExpr` trees:
    `Dec128` evaluation is exact with respect to mathematical rational arithmetic. -/
theorem evalDec128_unrounded_exact (e : DecExpr) (hu : e.isUnrounded = true) :
    ExactRat.equiv (evalDec128 e).toRat (evalExactRat e) := by
  induction e with
  | lit c s =>
    exact ExactRat.equiv_refl _
  | add a b iha ihb =>
    unfold DecExpr.isUnrounded at hu
    have ha : a.isUnrounded = true := by cases h : a.isUnrounded <;> simp [h] at hu ⊢
    have hb : b.isUnrounded = true := by cases h : b.isUnrounded <;> simp [h] at hu ⊢
    unfold evalDec128 evalExactRat
    exact ExactRat.equiv_trans (Dec128.add_exact (evalDec128 a) (evalDec128 b))
      (ExactRat.add_congr (iha ha) (ihb hb))
  | sub a b iha ihb =>
    unfold DecExpr.isUnrounded at hu
    have ha : a.isUnrounded = true := by cases h : a.isUnrounded <;> simp [h] at hu ⊢
    have hb : b.isUnrounded = true := by cases h : b.isUnrounded <;> simp [h] at hu ⊢
    unfold evalDec128 evalExactRat
    exact ExactRat.equiv_trans (Dec128.sub_exact (evalDec128 a) (evalDec128 b))
      (ExactRat.sub_congr (iha ha) (ihb hb))
  | neg a iha =>
    unfold DecExpr.isUnrounded at hu
    unfold evalDec128 evalExactRat
    exact ExactRat.equiv_trans (Dec128.neg_exact (evalDec128 a))
      (ExactRat.neg_congr (iha hu))
  | mul a b iha ihb =>
    unfold DecExpr.isUnrounded at hu
    have ha : a.isUnrounded = true := by cases h : a.isUnrounded <;> simp [h] at hu ⊢
    have hb : b.isUnrounded = true := by cases h : b.isUnrounded <;> simp [h] at hu ⊢
    unfold evalDec128 evalExactRat
    exact ExactRat.equiv_trans (Dec128.mul_exact (evalDec128 a) (evalDec128 b))
      (ExactRat.mul_congr (iha ha) (ihb hb))
  | roundTo _ _ =>
    unfold DecExpr.isUnrounded at hu
    contradiction

/-- Master Soundness Theorem for `dec128` base-10 half-to-even rounding and zero
    binary-float representation drift. -/
theorem dec128_fixed_rounding_master_soundness :
    (∀ f : BinFloat, HasReprDrift f.toRat decOneTenth.toRat) ∧
    (∀ e : DecExpr, e.isUnrounded = true →
      ExactRat.equiv (evalDec128 e).toRat (evalExactRat e)) ∧
    (∀ n : Int, ∀ k : Nat, ∀ m : Int,
      intAbsDist n (roundHalfToEvenInt n k * (pow10 k : Int)) ≤
      intAbsDist n (m * (pow10 k : Int))) ∧
    (∀ n : Int, ∀ k' : Nat,
      n.natAbs % pow10 (k' + 1) = halfPow10 k' →
      roundHalfToEvenInt n (k' + 1) % 2 = 0) ∧
    (∀ a b : Int, ∀ k : Nat, a ≤ b →
      roundHalfToEvenInt a k ≤ roundHalfToEvenInt b k) ∧
    (∀ n : Int, ∀ k : Nat,
      roundHalfToEvenInt (-n) k = - roundHalfToEvenInt n k) ∧
    (∀ d : Dec128, ∀ s : Nat, Dec128Valid d → s ≤ d.scale →
      Dec128Valid (d.roundToScale s)) ∧
    (∀ m : Nat,
      roundHalfToEvenNat (20 * m + 5) 1 + roundHalfToEvenNat (20 * m + 15) 1 = 4 * m + 2) :=
  ⟨no_binfloat_represents_one_tenth,
   evalDec128_unrounded_exact,
   roundHalfToEvenInt_nearest,
   roundHalfToEvenInt_tie_even,
   fun _ _ k h => roundHalfToEvenInt_mono h k,
   roundHalfToEvenInt_neg,
   Dec128.roundToScale_preserves_valid,
   roundHalfToEvenNat_adjacent_ties_unbiased⟩

/-! ## 7. Negative-Control Counterexample & Refutation Theorems -/

/-- Exact IEEE-754 `f64` 53-bit nearest dyadic approximations of `0.1`, `0.2`, and `0.3`. -/
def f64_01 : BinFloat := { mantissa := 3602879701896397, exp2 := 55 }
def f64_02 : BinFloat := { mantissa := 3602879701896397, exp2 := 54 }
def f64_03 : BinFloat := { mantissa := 5404319552844595, exp2 := 54 }

/-- Negative Control 1: IEEE-754 `f64` exhibits `0.1 + 0.2 ≠ 0.3` representation drift,
    whereas `Dec128` evaluates `0.1 + 0.2 = 0.3` with zero drift. -/
theorem cex_1_f64_binary_drift_01_plus_02_ne_03 :
    HasReprDrift (ExactRat.add f64_01.toRat f64_02.toRat) f64_03.toRat ∧
    Dec128.add { coeff := 1, scale := 1 } { coeff := 2, scale := 1 } = { coeff := 3, scale := 1 } ∧
    ExactRat.equiv
      (evalDec128 (.add (.lit 1 1) (.lit 2 1))).toRat
      (Dec128.mk 3 1).toRat := by
  decide

/-- Buggy rounding model 1: half-away-from-zero (ties always round away from 0). -/
def buggyRoundHalfAwayNat (a : Nat) : Nat → Nat
  | 0 => a
  | k' + 1 =>
    let d := pow10 (k' + 1)
    let q := a / d
    let r := a % d
    if r < halfPow10 k' then q else q + 1

/-- Negative Control 2: half-away-from-zero violates tie-to-even on `2.5` (yields odd `3`)
    and accumulates upward `+1` bias on consecutive ties `(0.5, 1.5)`, whereas
    `roundHalfToEvenNat` yields even `2` and zero cumulative bias (`0 + 2 = 2`). -/
theorem cex_2_buggy_half_away_breaks_tie_even_and_accumulates_bias :
    buggyRoundHalfAwayNat 25 1 = 3 ∧
    buggyRoundHalfAwayNat 25 1 % 2 ≠ 0 ∧
    roundHalfToEvenNat 25 1 = 2 ∧
    roundHalfToEvenNat 25 1 % 2 = 0 ∧
    buggyRoundHalfAwayNat 5 1 + buggyRoundHalfAwayNat 15 1 = 3 ∧
    roundHalfToEvenNat 5 1 + roundHalfToEvenNat 15 1 = 2 := by
  decide

/-- Buggy rounding model 2: truncation toward zero. -/
def buggyRoundTruncNat (a k : Nat) : Nat := a / pow10 k

/-- Negative Control 3: truncation violates nearest-neighbor optimality on `1.9` (`19 / 10`),
    incurring `0.9 ULP` error (`9 > 1`), whereas half-to-even yields `2` with `0.1 ULP` error. -/
theorem cex_3_buggy_truncation_violates_nearest_neighbor :
    buggyRoundTruncNat 19 1 = 1 ∧
    roundHalfToEvenNat 19 1 = 2 ∧
    intAbsDist 19 ((roundHalfToEvenNat 19 1 : Int) * (pow10 1 : Int)) <
    intAbsDist 19 ((buggyRoundTruncNat 19 1 : Int) * (pow10 1 : Int)) := by
  decide

/-- Buggy rounding model 3: half-up toward `+∞` (`⌊(n + half) / d⌋`), breaking sign symmetry. -/
def buggyRoundHalfUpInt (n : Int) : Nat → Int
  | 0 => n
  | k' + 1 =>
    let d := (pow10 (k' + 1) : Int)
    let h := (halfPow10 k' : Int)
    (n + h) / d

/-- Negative Control 4: half-up breaks odd sign symmetry on `±2.5` (`-25` vs `+25`),
    yielding `-2 ≠ -3`, whereas `roundHalfToEvenInt` is strictly odd-symmetric (`-2 = -2`). -/
theorem cex_4_buggy_half_up_breaks_sign_symmetry :
    buggyRoundHalfUpInt (-25) 1 ≠ - buggyRoundHalfUpInt 25 1 ∧
    roundHalfToEvenInt (-25) 1 = - roundHalfToEvenInt 25 1 := by
  decide

/-- Negative Control 5: double-rounding drift! Rounding `1.499` directly to scale `0`
    yields `1` (`0.499 ULP` error), whereas rounding `scale 3 → scale 1 → scale 0`
    falsely yields `2` (`0.501 ULP > 0.5 ULP`, violating nearest-neighbor optimality). -/
theorem cex_5_buggy_double_rounding_drift :
    let x : Dec128 := { coeff := 1499, scale := 3 }
    let direct := x.roundToScale 0
    let doubleRounded := (x.roundToScale 1).roundToScale 0
    direct = { coeff := 1, scale := 0 } ∧
    doubleRounded = { coeff := 2, scale := 0 } ∧
    direct ≠ doubleRounded ∧
    intAbsDist 1499 (direct.coeff * (pow10 3 : Int)) <
    intAbsDist 1499 (doubleRounded.coeff * (pow10 3 : Int)) := by
  decide

/-- Negative Control 6: a significand exceeding `10^34 - 1` (35 decimal digits) is
    strictly rejected by `Dec128Valid`, enforcing the IEEE-754 `decimal128` precision cap. -/
theorem cex_6_overflow_coeff_rejected_by_valid_invariant :
    let over : Dec128 := { coeff := ((DEC128_MAX_COEFF + 1 : Nat) : Int), scale := 2 }
    ¬ Dec128Valid over ∧
    Dec128Valid { coeff := (DEC128_MAX_COEFF : Int), scale := 2 } := by
  decide

end ZedVerify.DecimalExactFixedRoundingSound

/-! ## 8. Zero-Trust Axiom Audit -/
#print axioms ZedVerify.DecimalExactFixedRoundingSound.dec128_fixed_rounding_master_soundness
