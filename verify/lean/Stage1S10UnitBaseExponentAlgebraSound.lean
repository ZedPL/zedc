/-
  Wave 60 — Stage 1 S10 Structured `(base_exponents, scale, offset)` Unit Dimension
  Abelian Group, Multiplicative Cancellation, Affine Temperature Conversion, and
  Exact-Integer Refusal Soundness
  (`verify/lean/Stage1S10UnitBaseExponentAlgebraSound.lean`).

  IMPORTANT SCOPE STATEMENT:
  This file is a formal soundness proof about a self-contained, zero-trust Lean 4
  model of the Zed compiler Stage 1 S10 unit base-exponent algebra invariant/pass
  (CLAUDE_AUDIT S10 HIGH, corresponding to `zed/selfhost/stage1_driver/static_units.zed`
  and `zed/selfhost/stage1_driver/static_units_algebra.zed`). It relies exclusively
  on Lean 4 `Init` with zero external libraries, zero custom axioms, and zero
  unverified tactics.

  Formalized Properties:
  1. Exact positive rational scales (`PosRat`) and signed exact rationals (`RatVal`)
     with algebraic group/field-like laws and order compatibility up to cross-multiplied
     equivalence, avoiding floating-point rounding drift in the model.
  2. Structured 7-base SI dimension vector (`BaseExp` ≅ Z^7 over m, kg, s, A, K, mol, cd)
     proven to form a strict abelian group with integer scalar exponentiation (`smul`),
     establishing `(m/s) * (m/s) = m^2/s^2 ≠ m/s^2` and `J / kg = m^2/s^2` cancellation.
  3. Structured unit descriptors `UnitSpec = (dims, scale, offset)` with coherent SI
     base-unit denotational semantics (`toBaseSI` / `fromBaseSI`), proven to form an
     exact order-preserving bijection for every linear and affine unit.
  4. Multiplicative unit algebra (`unitMul`, `unitDiv`, `unitPow`) enforcing fail-closed
     rejection of affine point-units (`degC`, `degF`) in compound products/quotients
     and preserving coherent SI multiplicative semantics on linear units.
  5. General affine/linear conversion (`convertRat`) proving SI base-value invariance,
     self-identity, round-trip invertibility, transitivity, order preservation, and exact
     `degC <-> K <-> degF` affine temperature formulas (`0 degC = 273.15 K`,
     `100 degC = 373.15 K`, `-40 degC = -40 degF`).
  6. Exact-integer rescaling (`rescaleInt`) and cross-multiplied integer comparison
     (`cmpIntUnitsLe`), proving zero-truncation SI preservation on accepted conversions,
     fail-closed refusal of lossy integer truncation (`1500 m -> km`, `10 km/h -> m/s`),
     affine integer conversion (`degC <-> K`), and incommensurable units, paired with
     constructive negative-control counterexamples and an end-to-end master bundle.
-/

namespace ZedVerify.Stage1S10UnitBaseExponentAlgebraSound

/-! ## 0. Constructive Arithmetic Helpers (Zero External Dependencies) -/

private theorem ofNat_mul (a b : Nat) :
    Int.ofNat (a * b) = Int.ofNat a * Int.ofNat b := by
  rfl

private theorem ofNat_pos_of_pos {n : Nat} (h : 0 < n) : (0 : Int) < Int.ofNat n := by
  change (0 : Int) < (n : Int)
  omega

private theorem ofNat_ne_zero_of_pos {n : Nat} (h : 0 < n) : Int.ofNat n ≠ 0 := by
  change (n : Int) ≠ 0
  omega

private theorem bool_and_left {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a <;> cases b <;> simp at h ⊢

private theorem bool_and_right {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a <;> cases b <;> simp at h ⊢

private theorem nat_gcd_div_eq_one (a b : Nat) (ha : 0 < a) :
    Nat.gcd (a / Nat.gcd a b) (b / Nat.gcd a b) = 1 := by
  let g := Nat.gcd a b
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left b ha
  let k := Nat.gcd (a / g) (b / g)
  have hk_dvd_a : k ∣ a / g := Nat.gcd_dvd_left (a / g) (b / g)
  have hk_dvd_b : k ∣ b / g := Nat.gcd_dvd_right (a / g) (b / g)
  rcases hk_dvd_a with ⟨qa, hqa⟩
  rcases hk_dvd_b with ⟨qb, hqb⟩
  have hga : a / g * g = a := Nat.div_mul_cancel (Nat.gcd_dvd_left a b)
  have hgb : b / g * g = b := Nat.div_mul_cancel (Nat.gcd_dvd_right a b)
  have hkg_a : k * g ∣ a := by
    refine ⟨qa, ?_⟩
    calc a = a / g * g := hga.symm
      _ = (k * qa) * g := by rw [hqa]
      _ = k * g * qa := by ac_rfl
  have hkg_b : k * g ∣ b := by
    refine ⟨qb, ?_⟩
    calc b = b / g * g := hgb.symm
      _ = (k * qb) * g := by rw [hqb]
      _ = k * g * qb := by ac_rfl
  have hkg_g : k * g ∣ g := Nat.dvd_gcd hkg_a hkg_b
  have hle : k * g ≤ g := Nat.le_of_dvd hg_pos hkg_g
  have hk_pos : 0 < k := by
    have hag_pos : 0 < a / g := Nat.div_pos (Nat.le_of_dvd ha (Nat.gcd_dvd_left a b)) hg_pos
    exact Nat.gcd_pos_of_pos_left (b / g) hag_pos
  have hk_le_1 : k ≤ 1 := by
    cases hk_eq : k with
    | zero => omega
    | succ k' =>
      cases k' with
      | zero => exact Nat.le_refl 1
      | succ k'' =>
        rw [hk_eq] at hle
        have hgt : g < (k'' + 1 + 1) * g := by
          calc g = 1 * g := (Nat.one_mul g).symm
            _ < (k'' + 1 + 1) * g := Nat.mul_lt_mul_of_pos_right (by omega) hg_pos
        omega
  exact Nat.le_antisymm hk_le_1 hk_pos

/-! ## 1. Exact Positive Rational Scale Algebra (`PosRat`) -/

/-- Strictly positive rational number `num / den` representing a coherent SI unit scale. -/
structure PosRat where
  num : Nat
  den : Nat
  num_pos : 0 < num
  den_pos : 0 < den
  deriving DecidableEq, Repr

/-- Exact rational equality on `PosRat` via cross-multiplication. -/
def PosRat.equiv (a b : PosRat) : Prop :=
  a.num * b.den = b.num * a.den

/-- Decidable boolean version of `PosRat.equiv`. -/
def PosRat.equivB (a b : PosRat) : Bool :=
  a.num * b.den == b.num * a.den

theorem PosRat.equivB_iff (a b : PosRat) : a.equivB b = true ↔ a.equiv b := by
  simp [PosRat.equivB, PosRat.equiv]

/-- Multiplicative identity `1/1`. -/
def PosRat.one : PosRat :=
  ⟨1, 1, by omega, by omega⟩

/-- Exact multiplication of positive rationals. -/
def PosRat.mul (a b : PosRat) : PosRat :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.num_pos b.num_pos, Nat.mul_pos a.den_pos b.den_pos⟩

/-- Exact reciprocal of a positive rational. -/
def PosRat.inv (a : PosRat) : PosRat :=
  ⟨a.den, a.num, a.den_pos, a.num_pos⟩

/-- Exact division of positive rationals (`a / b = a * b⁻¹`). -/
def PosRat.div (a b : PosRat) : PosRat :=
  PosRat.mul a (PosRat.inv b)

/-- Natural-number exponentiation on positive rationals. -/
def PosRat.powNat (a : PosRat) : Nat → PosRat
  | 0     => PosRat.one
  | n + 1 => PosRat.mul a (PosRat.powNat a n)

/-- Integer exponentiation on positive rationals (`a^(-k) = (a⁻¹)^k`). -/
def PosRat.powInt (a : PosRat) : Int → PosRat
  | Int.ofNat n   => PosRat.powNat a n
  | Int.negSucc n => PosRat.powNat (PosRat.inv a) (n + 1)

/-- Reduce a `PosRat` by `Nat.gcd` while preserving positivity and exact value. -/
def PosRat.reduce (a : PosRat) : PosRat :=
  let g := Nat.gcd a.num a.den
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left a.den a.num_pos
  have hg_le_n : g ≤ a.num := Nat.le_of_dvd a.num_pos (Nat.gcd_dvd_left a.num a.den)
  have hg_le_d : g ≤ a.den := Nat.le_of_dvd a.den_pos (Nat.gcd_dvd_right a.num a.den)
  ⟨a.num / g, a.den / g, Nat.div_pos hg_le_n hg_pos, Nat.div_pos hg_le_d hg_pos⟩

theorem PosRat.equiv_refl (a : PosRat) : a.equiv a := rfl

theorem PosRat.equiv_symm {a b : PosRat} (h : a.equiv b) : b.equiv a :=
  h.symm

theorem PosRat.equiv_trans {a b c : PosRat} (hab : a.equiv b) (hbc : b.equiv c) : a.equiv c := by
  unfold PosRat.equiv at *
  have hmul : a.num * c.den * b.den = c.num * a.den * b.den := by
    calc a.num * c.den * b.den
        = (a.num * b.den) * c.den := by ac_rfl
      _ = (b.num * a.den) * c.den := by rw [hab]
      _ = (b.num * c.den) * a.den := by ac_rfl
      _ = (c.num * b.den) * a.den := by rw [hbc]
      _ = c.num * a.den * b.den := by ac_rfl
  exact Nat.eq_of_mul_eq_mul_right b.den_pos hmul

theorem PosRat.mul_congr {a1 a2 b1 b2 : PosRat} (ha : a1.equiv a2) (hb : b1.equiv b2) :
    (a1.mul b1).equiv (a2.mul b2) := by
  unfold PosRat.equiv PosRat.mul at *
  dsimp only
  calc (a1.num * b1.num) * (a2.den * b2.den)
      = (a1.num * a2.den) * (b1.num * b2.den) := by ac_rfl
    _ = (a2.num * a1.den) * (b2.num * b1.den) := by rw [ha, hb]
    _ = (a2.num * b2.num) * (a1.den * b1.den) := by ac_rfl

theorem PosRat.inv_congr {a b : PosRat} (h : a.equiv b) : (a.inv).equiv (b.inv) := by
  unfold PosRat.equiv PosRat.inv at *
  dsimp only
  calc a.den * b.num = b.num * a.den := Nat.mul_comm _ _
    _ = a.num * b.den := h.symm
    _ = b.den * a.num := Nat.mul_comm _ _

theorem PosRat.div_congr {a1 a2 b1 b2 : PosRat} (ha : a1.equiv a2) (hb : b1.equiv b2) :
    (a1.div b1).equiv (a2.div b2) :=
  PosRat.mul_congr ha (PosRat.inv_congr hb)

theorem PosRat.mul_assoc (a b c : PosRat) : ((a.mul b).mul c).equiv (a.mul (b.mul c)) := by
  unfold PosRat.equiv PosRat.mul
  dsimp only
  ac_rfl

theorem PosRat.mul_comm (a b : PosRat) : (a.mul b).equiv (b.mul a) := by
  unfold PosRat.equiv PosRat.mul
  dsimp only
  ac_rfl

theorem PosRat.one_mul (a : PosRat) : (PosRat.one.mul a).equiv a := by
  unfold PosRat.equiv PosRat.mul PosRat.one
  simp

theorem PosRat.mul_one (a : PosRat) : (a.mul PosRat.one).equiv a := by
  unfold PosRat.equiv PosRat.mul PosRat.one
  simp

theorem PosRat.mul_inv_self (a : PosRat) : (a.mul a.inv).equiv PosRat.one := by
  unfold PosRat.equiv PosRat.mul PosRat.inv PosRat.one
  simp [Nat.mul_comm]

theorem PosRat.inv_mul_self (a : PosRat) : (a.inv.mul a).equiv PosRat.one := by
  unfold PosRat.equiv PosRat.mul PosRat.inv PosRat.one
  simp [Nat.mul_comm]

theorem PosRat.div_self (a : PosRat) : (a.div a).equiv PosRat.one :=
  PosRat.mul_inv_self a

theorem PosRat.inv_inv (a : PosRat) : a.inv.inv = a := by
  cases a
  rfl

theorem PosRat.reduce_equiv (a : PosRat) : a.reduce.equiv a := by
  unfold PosRat.equiv PosRat.reduce
  dsimp only
  have hgn : a.num / Nat.gcd a.num a.den * Nat.gcd a.num a.den = a.num :=
    Nat.div_mul_cancel (Nat.gcd_dvd_left a.num a.den)
  have hgd : a.den / Nat.gcd a.num a.den * Nat.gcd a.num a.den = a.den :=
    Nat.div_mul_cancel (Nat.gcd_dvd_right a.num a.den)
  have hg_pos : 0 < Nat.gcd a.num a.den := Nat.gcd_pos_of_pos_left a.den a.num_pos
  have hmul :
      (a.num / Nat.gcd a.num a.den) * a.den * Nat.gcd a.num a.den =
      a.num * (a.den / Nat.gcd a.num a.den) * Nat.gcd a.num a.den := by
    calc (a.num / Nat.gcd a.num a.den) * a.den * Nat.gcd a.num a.den
        = (a.num / Nat.gcd a.num a.den * Nat.gcd a.num a.den) * a.den := by ac_rfl
      _ = a.num * a.den := by rw [hgn]
      _ = a.num * (a.den / Nat.gcd a.num a.den * Nat.gcd a.num a.den) := by rw [hgd]
      _ = a.num * (a.den / Nat.gcd a.num a.den) * Nat.gcd a.num a.den := by ac_rfl
  exact Nat.eq_of_mul_eq_mul_right hg_pos hmul

theorem PosRat.reduce_coprime (a : PosRat) : Nat.gcd a.reduce.num a.reduce.den = 1 := by
  unfold PosRat.reduce
  dsimp only
  exact nat_gcd_div_eq_one a.num a.den a.num_pos

theorem PosRat.powNat_add (a : PosRat) (m n : Nat) :
    (a.powNat (m + n)).equiv ((a.powNat m).mul (a.powNat n)) := by
  induction m with
  | zero =>
    simp only [Nat.zero_add, PosRat.powNat]
    exact PosRat.equiv_symm (PosRat.one_mul (a.powNat n))
  | succ k ih =>
    have hstep : k + 1 + n = (k + n) + 1 := by omega
    rw [hstep]
    simp only [PosRat.powNat]
    have h1 := PosRat.mul_congr (PosRat.equiv_refl a) ih
    have h2 := PosRat.equiv_symm (PosRat.mul_assoc a (a.powNat k) (a.powNat n))
    exact PosRat.equiv_trans h1 h2

theorem PosRat.powNat_mul_inv (a : PosRat) (n : Nat) :
    ((a.powNat n).mul (a.inv.powNat n)).equiv PosRat.one := by
  induction n with
  | zero =>
    simp [PosRat.powNat, PosRat.one, PosRat.mul, PosRat.equiv]
  | succ k ih =>
    simp only [PosRat.powNat]
    have h1 : ((a.mul (a.powNat k)).mul (a.inv.mul (a.inv.powNat k))).equiv
              ((a.mul a.inv).mul ((a.powNat k).mul (a.inv.powNat k))) := by
      unfold PosRat.equiv PosRat.mul
      dsimp only
      ac_rfl
    have h2 : ((a.mul a.inv).mul ((a.powNat k).mul (a.inv.powNat k))).equiv
              (PosRat.one.mul PosRat.one) :=
      PosRat.mul_congr (PosRat.mul_inv_self a) ih
    have h3 : (PosRat.one.mul PosRat.one).equiv PosRat.one := PosRat.one_mul PosRat.one
    exact PosRat.equiv_trans h1 (PosRat.equiv_trans h2 h3)

/-! ## 2. Signed Exact Rational Arithmetic (`RatVal`) -/

/-- Exact signed rational `num / den` (`den > 0`) for physical quantities and affine offsets. -/
structure RatVal where
  num : Int
  den : Nat
  den_pos : 0 < den
  deriving DecidableEq, Repr

/-- Cross-multiplied exact equality on `RatVal`. -/
def RatVal.equiv (a b : RatVal) : Prop :=
  a.num * Int.ofNat b.den = b.num * Int.ofNat a.den

/-- Decidable boolean equality on `RatVal`. -/
def RatVal.equivB (a b : RatVal) : Bool :=
  a.num * Int.ofNat b.den == b.num * Int.ofNat a.den

theorem RatVal.equivB_iff (a b : RatVal) : a.equivB b = true ↔ a.equiv b := by
  simp [RatVal.equivB, RatVal.equiv]

/-- Exact rational order `a ≤ b` via positive-denominator cross-multiplication. -/
def RatVal.le (a b : RatVal) : Prop :=
  a.num * Int.ofNat b.den ≤ b.num * Int.ofNat a.den

/-- Exact strict rational order `a < b`. -/
def RatVal.lt (a b : RatVal) : Prop :=
  a.num * Int.ofNat b.den < b.num * Int.ofNat a.den

def RatVal.zero : RatVal := ⟨0, 1, by omega⟩
def RatVal.one  : RatVal := ⟨1, 1, by omega⟩

def RatVal.ofInt (n : Int) : RatVal := ⟨n, 1, by omega⟩

def RatVal.ofPosRat (p : PosRat) : RatVal := ⟨Int.ofNat p.num, p.den, p.den_pos⟩

def RatVal.add (a b : RatVal) : RatVal :=
  ⟨a.num * Int.ofNat b.den + b.num * Int.ofNat a.den, a.den * b.den,
   Nat.mul_pos a.den_pos b.den_pos⟩

def RatVal.neg (a : RatVal) : RatVal :=
  ⟨-a.num, a.den, a.den_pos⟩

def RatVal.sub (a b : RatVal) : RatVal :=
  RatVal.add a (RatVal.neg b)

def RatVal.mul (a b : RatVal) : RatVal :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

/-- Divide a `RatVal` by a strictly positive `PosRat`. -/
def RatVal.divPos (a : RatVal) (p : PosRat) : RatVal :=
  RatVal.mul a (RatVal.ofPosRat p.inv)

theorem RatVal.equiv_refl (a : RatVal) : a.equiv a := rfl

theorem RatVal.equiv_symm {a b : RatVal} (h : a.equiv b) : b.equiv a := h.symm

theorem RatVal.equiv_trans {a b c : RatVal} (hab : a.equiv b) (hbc : b.equiv c) : a.equiv c := by
  unfold RatVal.equiv at *
  have hb_ne : Int.ofNat b.den ≠ 0 := ofNat_ne_zero_of_pos b.den_pos
  apply Int.eq_of_mul_eq_mul_right hb_ne
  calc a.num * Int.ofNat c.den * Int.ofNat b.den
      = (a.num * Int.ofNat b.den) * Int.ofNat c.den := by rw [Int.mul_right_comm]
    _ = (b.num * Int.ofNat a.den) * Int.ofNat c.den := by rw [hab]
    _ = (b.num * Int.ofNat c.den) * Int.ofNat a.den := by rw [Int.mul_right_comm]
    _ = (c.num * Int.ofNat b.den) * Int.ofNat a.den := by rw [hbc]
    _ = c.num * Int.ofNat a.den * Int.ofNat b.den := by rw [Int.mul_right_comm]

theorem RatVal.add_congr {a1 a2 b1 b2 : RatVal} (ha : a1.equiv a2) (hb : b1.equiv b2) :
    (a1.add b1).equiv (a2.add b2) := by
  unfold RatVal.equiv RatVal.add at *
  dsimp only
  simp only [ofNat_mul]
  rw [Int.add_mul, Int.add_mul]
  have t1 :
      a1.num * Int.ofNat b1.den * (Int.ofNat a2.den * Int.ofNat b2.den) =
      a2.num * Int.ofNat b2.den * (Int.ofNat a1.den * Int.ofNat b1.den) := by
    calc a1.num * Int.ofNat b1.den * (Int.ofNat a2.den * Int.ofNat b2.den)
        = (a1.num * Int.ofNat a2.den) * (Int.ofNat b1.den * Int.ofNat b2.den) := by ac_rfl
      _ = (a2.num * Int.ofNat a1.den) * (Int.ofNat b1.den * Int.ofNat b2.den) := by rw [ha]
      _ = a2.num * Int.ofNat b2.den * (Int.ofNat a1.den * Int.ofNat b1.den) := by ac_rfl
  have t2 :
      b1.num * Int.ofNat a1.den * (Int.ofNat a2.den * Int.ofNat b2.den) =
      b2.num * Int.ofNat a2.den * (Int.ofNat a1.den * Int.ofNat b1.den) := by
    calc b1.num * Int.ofNat a1.den * (Int.ofNat a2.den * Int.ofNat b2.den)
        = (b1.num * Int.ofNat b2.den) * (Int.ofNat a1.den * Int.ofNat a2.den) := by ac_rfl
      _ = (b2.num * Int.ofNat b1.den) * (Int.ofNat a1.den * Int.ofNat a2.den) := by rw [hb]
      _ = b2.num * Int.ofNat a2.den * (Int.ofNat a1.den * Int.ofNat b1.den) := by ac_rfl
  rw [t1, t2]

theorem RatVal.neg_congr {a b : RatVal} (h : a.equiv b) : a.neg.equiv b.neg := by
  unfold RatVal.equiv RatVal.neg at *
  dsimp only
  rw [Int.neg_mul, Int.neg_mul, h]

theorem RatVal.sub_congr {a1 a2 b1 b2 : RatVal} (ha : a1.equiv a2) (hb : b1.equiv b2) :
    (a1.sub b1).equiv (a2.sub b2) :=
  RatVal.add_congr ha (RatVal.neg_congr hb)

theorem RatVal.mul_congr {a1 a2 b1 b2 : RatVal} (ha : a1.equiv a2) (hb : b1.equiv b2) :
    (a1.mul b1).equiv (a2.mul b2) := by
  unfold RatVal.equiv RatVal.mul at *
  dsimp only
  simp only [ofNat_mul]
  calc a1.num * b1.num * (Int.ofNat a2.den * Int.ofNat b2.den)
      = (a1.num * Int.ofNat a2.den) * (b1.num * Int.ofNat b2.den) := by ac_rfl
    _ = (a2.num * Int.ofNat a1.den) * (b2.num * Int.ofNat b1.den) := by rw [ha, hb]
    _ = a2.num * b2.num * (Int.ofNat a1.den * Int.ofNat b1.den) := by ac_rfl

theorem RatVal.ofPosRat_congr {p q : PosRat} (h : p.equiv q) :
    (RatVal.ofPosRat p).equiv (RatVal.ofPosRat q) := by
  unfold RatVal.equiv RatVal.ofPosRat PosRat.equiv at *
  dsimp only
  have hcast : Int.ofNat (p.num * q.den) = Int.ofNat (q.num * p.den) := congrArg Int.ofNat h
  simpa only [ofNat_mul] using hcast

theorem RatVal.divPos_congr {a1 a2 : RatVal} {p1 p2 : PosRat}
    (ha : a1.equiv a2) (hp : p1.equiv p2) :
    (a1.divPos p1).equiv (a2.divPos p2) :=
  RatVal.mul_congr ha (RatVal.ofPosRat_congr (PosRat.inv_congr hp))

theorem RatVal.add_zero (a : RatVal) : (a.add RatVal.zero).equiv a := by
  unfold RatVal.equiv RatVal.add RatVal.zero
  simp

theorem RatVal.zero_add (a : RatVal) : (RatVal.zero.add a).equiv a := by
  unfold RatVal.equiv RatVal.add RatVal.zero
  simp

theorem RatVal.add_comm (a b : RatVal) : (a.add b).equiv (b.add a) := by
  unfold RatVal.equiv RatVal.add
  dsimp only
  simp only [ofNat_mul]
  have hc : a.num * Int.ofNat b.den + b.num * Int.ofNat a.den =
            b.num * Int.ofNat a.den + a.num * Int.ofNat b.den := Int.add_comm _ _
  have hd : Int.ofNat b.den * Int.ofNat a.den = Int.ofNat a.den * Int.ofNat b.den := Int.mul_comm _ _
  rw [hc, hd]

theorem RatVal.sub_add_cancel (a b : RatVal) : ((a.sub b).add b).equiv a := by
  unfold RatVal.equiv RatVal.sub RatVal.add RatVal.neg
  dsimp only
  simp only [ofNat_mul, Int.neg_mul]
  rw [Int.add_mul, Int.add_mul, Int.add_mul, Int.neg_mul, Int.neg_mul]
  have hcancel :
      -(b.num * Int.ofNat a.den * Int.ofNat b.den * Int.ofNat a.den) +
      b.num * (Int.ofNat a.den * Int.ofNat b.den) * Int.ofNat a.den = 0 := by
    have heq :
        b.num * Int.ofNat a.den * Int.ofNat b.den * Int.ofNat a.den =
        b.num * (Int.ofNat a.den * Int.ofNat b.den) * Int.ofNat a.den := by ac_rfl
    rw [heq]
    exact Int.add_left_neg _
  rw [Int.add_assoc, hcancel, Int.add_zero]
  ac_rfl

theorem RatVal.add_sub_cancel (a b : RatVal) : ((a.add b).sub b).equiv a := by
  unfold RatVal.equiv RatVal.sub RatVal.add RatVal.neg
  dsimp only
  simp only [ofNat_mul, Int.neg_mul]
  rw [Int.add_mul, Int.add_mul, Int.add_mul, Int.neg_mul]
  have hcancel :
      b.num * Int.ofNat a.den * Int.ofNat b.den * Int.ofNat a.den +
      -(b.num * (Int.ofNat a.den * Int.ofNat b.den) * Int.ofNat a.den) = 0 := by
    have heq :
        b.num * Int.ofNat a.den * Int.ofNat b.den * Int.ofNat a.den =
        b.num * (Int.ofNat a.den * Int.ofNat b.den) * Int.ofNat a.den := by ac_rfl
    rw [heq]
    exact Int.add_right_neg _
  rw [Int.add_assoc, hcancel, Int.add_zero]
  ac_rfl

theorem RatVal.mul_divPos_cancel (a : RatVal) (p : PosRat) :
    ((a.divPos p).mul (RatVal.ofPosRat p)).equiv a := by
  unfold RatVal.equiv RatVal.divPos RatVal.mul RatVal.ofPosRat PosRat.inv
  dsimp only
  simp only [ofNat_mul]
  ac_rfl

theorem RatVal.divPos_mul_cancel (a : RatVal) (p : PosRat) :
    ((a.mul (RatVal.ofPosRat p)).divPos p).equiv a := by
  unfold RatVal.equiv RatVal.divPos RatVal.mul RatVal.ofPosRat PosRat.inv
  dsimp only
  simp only [ofNat_mul]
  ac_rfl

theorem RatVal.mul_ofPosRat_mul (a : RatVal) (p q : PosRat) :
    (a.mul (RatVal.ofPosRat (p.mul q))).equiv ((a.mul (RatVal.ofPosRat p)).mul (RatVal.ofPosRat q)) := by
  unfold RatVal.equiv RatVal.mul RatVal.ofPosRat PosRat.mul
  dsimp only
  simp only [ofNat_mul]
  ac_rfl

theorem RatVal.mul_assoc (a b c : RatVal) : ((a.mul b).mul c).equiv (a.mul (b.mul c)) := by
  unfold RatVal.equiv RatVal.mul
  dsimp only
  simp only [ofNat_mul]
  ac_rfl

theorem RatVal.mul_comm (a b : RatVal) : (a.mul b).equiv (b.mul a) := by
  unfold RatVal.equiv RatVal.mul
  dsimp only
  simp only [ofNat_mul]
  ac_rfl

theorem RatVal.mul_one (a : RatVal) : (a.mul RatVal.one).equiv a := by
  unfold RatVal.equiv RatVal.mul RatVal.one
  simp

theorem RatVal.one_mul (a : RatVal) : (RatVal.one.mul a).equiv a := by
  unfold RatVal.equiv RatVal.mul RatVal.one
  simp

theorem RatVal.mul_zero (a : RatVal) : (a.mul RatVal.zero).equiv RatVal.zero := by
  unfold RatVal.equiv RatVal.mul RatVal.zero
  simp

theorem RatVal.ofPosRat_one : RatVal.ofPosRat PosRat.one = RatVal.one := rfl

theorem RatVal.ofPosRat_mul (p q : PosRat) :
    (RatVal.ofPosRat (p.mul q)).equiv ((RatVal.ofPosRat p).mul (RatVal.ofPosRat q)) := by
  unfold RatVal.equiv RatVal.ofPosRat RatVal.mul PosRat.mul
  dsimp only
  simp only [ofNat_mul]

theorem RatVal.le_refl (a : RatVal) : a.le a :=
  Int.le_refl _

theorem RatVal.le_of_equiv_left {a1 a2 b : RatVal} (heq : a1.equiv a2) (hle : a1.le b) :
    a2.le b := by
  unfold RatVal.equiv RatVal.le at *
  have ha1_pos : (0 : Int) < Int.ofNat a1.den := ofNat_pos_of_pos a1.den_pos
  have h1 : a1.num * Int.ofNat b.den * Int.ofNat a2.den ≤
            b.num * Int.ofNat a1.den * Int.ofNat a2.den :=
    Int.mul_le_mul_of_nonneg_right hle (Int.le_of_lt (ofNat_pos_of_pos a2.den_pos))
  have h2 : a2.num * Int.ofNat b.den * Int.ofNat a1.den ≤
            b.num * Int.ofNat a2.den * Int.ofNat a1.den := by
    have lhs_eq :
        a1.num * Int.ofNat b.den * Int.ofNat a2.den =
        a2.num * Int.ofNat b.den * Int.ofNat a1.den := by
      calc a1.num * Int.ofNat b.den * Int.ofNat a2.den
          = (a1.num * Int.ofNat a2.den) * Int.ofNat b.den := by ac_rfl
        _ = (a2.num * Int.ofNat a1.den) * Int.ofNat b.den := by rw [heq]
        _ = a2.num * Int.ofNat b.den * Int.ofNat a1.den := by ac_rfl
    have rhs_eq :
        b.num * Int.ofNat a1.den * Int.ofNat a2.den =
        b.num * Int.ofNat a2.den * Int.ofNat a1.den := by ac_rfl
    rw [← lhs_eq, ← rhs_eq]
    exact h1
  exact Int.le_of_mul_le_mul_right h2 ha1_pos

theorem RatVal.le_of_equiv_right {a b1 b2 : RatVal} (heq : b1.equiv b2) (hle : a.le b1) :
    a.le b2 := by
  unfold RatVal.equiv RatVal.le at *
  have hb1_pos : (0 : Int) < Int.ofNat b1.den := ofNat_pos_of_pos b1.den_pos
  have h1 : a.num * Int.ofNat b1.den * Int.ofNat b2.den ≤
            b1.num * Int.ofNat a.den * Int.ofNat b2.den :=
    Int.mul_le_mul_of_nonneg_right hle (Int.le_of_lt (ofNat_pos_of_pos b2.den_pos))
  have h2 : a.num * Int.ofNat b2.den * Int.ofNat b1.den ≤
            b2.num * Int.ofNat a.den * Int.ofNat b1.den := by
    have lhs_eq :
        a.num * Int.ofNat b1.den * Int.ofNat b2.den =
        a.num * Int.ofNat b2.den * Int.ofNat b1.den := by ac_rfl
    have rhs_eq :
        b1.num * Int.ofNat a.den * Int.ofNat b2.den =
        b2.num * Int.ofNat a.den * Int.ofNat b1.den := by
      calc b1.num * Int.ofNat a.den * Int.ofNat b2.den
          = (b1.num * Int.ofNat b2.den) * Int.ofNat a.den := by ac_rfl
        _ = (b2.num * Int.ofNat b1.den) * Int.ofNat a.den := by rw [heq]
        _ = b2.num * Int.ofNat a.den * Int.ofNat b1.den := by ac_rfl
    rw [← lhs_eq, ← rhs_eq]
    exact h1
  exact Int.le_of_mul_le_mul_right h2 hb1_pos

theorem RatVal.le_add_right {a b : RatVal} (c : RatVal) (h : a.le b) :
    (a.add c).le (b.add c) := by
  unfold RatVal.le RatVal.add at *
  dsimp only
  simp only [ofNat_mul]
  rw [Int.add_mul, Int.add_mul]
  have h1 : a.num * Int.ofNat c.den * (Int.ofNat b.den * Int.ofNat c.den) ≤
            b.num * Int.ofNat c.den * (Int.ofNat a.den * Int.ofNat c.den) := by
    have hmul := Int.mul_le_mul_of_nonneg_right h
      (Int.le_of_lt (Int.mul_pos (ofNat_pos_of_pos c.den_pos) (ofNat_pos_of_pos c.den_pos)))
    have hl : a.num * Int.ofNat b.den * (Int.ofNat c.den * Int.ofNat c.den) =
              a.num * Int.ofNat c.den * (Int.ofNat b.den * Int.ofNat c.den) := by ac_rfl
    have hr : b.num * Int.ofNat a.den * (Int.ofNat c.den * Int.ofNat c.den) =
              b.num * Int.ofNat c.den * (Int.ofNat a.den * Int.ofNat c.den) := by ac_rfl
    rw [← hl, ← hr]
    exact hmul
  have h2 : c.num * Int.ofNat a.den * (Int.ofNat b.den * Int.ofNat c.den) =
            c.num * Int.ofNat b.den * (Int.ofNat a.den * Int.ofNat c.den) := by ac_rfl
  rw [h2]
  exact Int.add_le_add_right h1 _

theorem RatVal.le_mul_pos_left {a b : RatVal} (p : PosRat) (h : a.le b) :
    ((RatVal.ofPosRat p).mul a).le ((RatVal.ofPosRat p).mul b) := by
  unfold RatVal.le RatVal.mul RatVal.ofPosRat at *
  dsimp only
  simp only [ofNat_mul]
  have hp_pos : (0 : Int) < Int.ofNat p.num * Int.ofNat p.den :=
    Int.mul_pos (ofNat_pos_of_pos p.num_pos) (ofNat_pos_of_pos p.den_pos)
  have hmul := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hp_pos)
  have hl : a.num * Int.ofNat b.den * (Int.ofNat p.num * Int.ofNat p.den) =
            Int.ofNat p.num * a.num * (Int.ofNat p.den * Int.ofNat b.den) := by ac_rfl
  have hr : b.num * Int.ofNat a.den * (Int.ofNat p.num * Int.ofNat p.den) =
            Int.ofNat p.num * b.num * (Int.ofNat p.den * Int.ofNat a.den) := by ac_rfl
  rw [← hl, ← hr]
  exact hmul

theorem RatVal.le_divPos_right {a b : RatVal} (p : PosRat) (h : a.le b) :
    (a.divPos p).le (b.divPos p) := by
  have h1 := RatVal.le_mul_pos_left p.inv h
  have h2 := RatVal.le_of_equiv_left (RatVal.mul_comm (RatVal.ofPosRat p.inv) a) h1
  exact RatVal.le_of_equiv_right (RatVal.mul_comm (RatVal.ofPosRat p.inv) b) h2

/-! ## 3. Structured 7-Base SI Dimension Vector (`BaseExp` ≅ Z^7) -/

/-- Exact 7-dimensional SI base-exponent vector matching S10's canonical base-dimension
    representation: length (`m`), mass (`kg`), time (`s`), current (`A`),
    thermodynamic temperature (`K`), amount of substance (`mol`), luminous intensity (`cd`). -/
structure BaseExp where
  m   : Int
  kg  : Int
  s   : Int
  A   : Int
  K   : Int
  mol : Int
  cd  : Int
  deriving DecidableEq, Repr

/-- Dimensionless identity element `0 ∈ Z^7`. -/
def BaseExp.zero : BaseExp := ⟨0, 0, 0, 0, 0, 0, 0⟩

/-- Pointwise exponent addition (corresponds to unit multiplication `u * v`). -/
def BaseExp.add (x y : BaseExp) : BaseExp :=
  ⟨x.m + y.m, x.kg + y.kg, x.s + y.s, x.A + y.A, x.K + y.K, x.mol + y.mol, x.cd + y.cd⟩

/-- Pointwise exponent negation (corresponds to unit reciprocal `1 / u`). -/
def BaseExp.neg (x : BaseExp) : BaseExp :=
  ⟨-x.m, -x.kg, -x.s, -x.A, -x.K, -x.mol, -x.cd⟩

/-- Pointwise exponent subtraction (corresponds to unit division `u / v`). -/
def BaseExp.sub (x y : BaseExp) : BaseExp :=
  ⟨x.m - y.m, x.kg - y.kg, x.s - y.s, x.A - y.A, x.K - y.K, x.mol - y.mol, x.cd - y.cd⟩

/-- Integer scalar multiplication (corresponds to unit exponentiation `u ^ k`). -/
def BaseExp.smul (k : Int) (x : BaseExp) : BaseExp :=
  ⟨k * x.m, k * x.kg, k * x.s, k * x.A, k * x.K, k * x.mol, k * x.cd⟩

/-! ### Abelian Group Laws on `BaseExp` -/

theorem BaseExp.add_assoc (a b c : BaseExp) :
    (a.add b).add c = a.add (b.add c) := by
  cases a; cases b; cases c
  simp [BaseExp.add, Int.add_assoc]

theorem BaseExp.add_comm (a b : BaseExp) :
    a.add b = b.add a := by
  cases a; cases b
  simp [BaseExp.add, Int.add_comm]

theorem BaseExp.zero_add (a : BaseExp) :
    BaseExp.zero.add a = a := by
  cases a
  simp [BaseExp.zero, BaseExp.add]

theorem BaseExp.add_zero (a : BaseExp) :
    a.add BaseExp.zero = a := by
  cases a
  simp [BaseExp.zero, BaseExp.add]

theorem BaseExp.add_left_neg (a : BaseExp) :
    a.neg.add a = BaseExp.zero := by
  cases a
  simp [BaseExp.zero, BaseExp.add, BaseExp.neg, Int.add_left_neg]

theorem BaseExp.add_right_neg (a : BaseExp) :
    a.add a.neg = BaseExp.zero := by
  cases a
  simp [BaseExp.zero, BaseExp.add, BaseExp.neg, Int.add_right_neg]

theorem BaseExp.neg_neg (a : BaseExp) :
    a.neg.neg = a := by
  cases a
  simp [BaseExp.neg]

theorem BaseExp.neg_zero : BaseExp.zero.neg = BaseExp.zero := rfl

theorem BaseExp.neg_add (a b : BaseExp) :
    (a.add b).neg = a.neg.add b.neg := by
  cases a; cases b
  simp [BaseExp.add, BaseExp.neg, Int.neg_add]

theorem BaseExp.sub_eq_add_neg (a b : BaseExp) :
    a.sub b = a.add b.neg := by
  cases a; cases b
  simp [BaseExp.sub, BaseExp.add, BaseExp.neg, Int.sub_eq_add_neg]

theorem BaseExp.sub_self (a : BaseExp) :
    a.sub a = BaseExp.zero := by
  rw [BaseExp.sub_eq_add_neg, BaseExp.add_right_neg]

theorem BaseExp.add_sub_cancel (a b : BaseExp) :
    (a.add b).sub b = a := by
  rw [BaseExp.sub_eq_add_neg, BaseExp.add_assoc, BaseExp.add_right_neg, BaseExp.add_zero]

theorem BaseExp.sub_add_cancel (a b : BaseExp) :
    (a.sub b).add b = a := by
  rw [BaseExp.sub_eq_add_neg, BaseExp.add_assoc, BaseExp.add_left_neg, BaseExp.add_zero]

theorem BaseExp.add_left_cancel {a b c : BaseExp} (h : a.add b = a.add c) : b = c := by
  have h1 : a.neg.add (a.add b) = a.neg.add (a.add c) := congrArg (BaseExp.add a.neg) h
  rw [← BaseExp.add_assoc, ← BaseExp.add_assoc, BaseExp.add_left_neg,
      BaseExp.zero_add, BaseExp.zero_add] at h1
  exact h1

theorem BaseExp.add_right_cancel {a b c : BaseExp} (h : a.add c = b.add c) : a = b := by
  rw [BaseExp.add_comm a c, BaseExp.add_comm b c] at h
  exact BaseExp.add_left_cancel h

/-! ### Z-Module (Integer Power) Laws on `BaseExp` -/

theorem BaseExp.zero_smul (a : BaseExp) :
    BaseExp.smul 0 a = BaseExp.zero := by
  cases a
  simp [BaseExp.smul, BaseExp.zero]

theorem BaseExp.smul_zero (k : Int) :
    BaseExp.smul k BaseExp.zero = BaseExp.zero := by
  simp [BaseExp.smul, BaseExp.zero]

theorem BaseExp.one_smul (a : BaseExp) :
    BaseExp.smul 1 a = a := by
  cases a
  simp [BaseExp.smul]

theorem BaseExp.neg_one_smul (a : BaseExp) :
    BaseExp.smul (-1) a = a.neg := by
  cases a
  simp [BaseExp.smul, BaseExp.neg]

theorem BaseExp.smul_add (k : Int) (a b : BaseExp) :
    BaseExp.smul k (a.add b) = (BaseExp.smul k a).add (BaseExp.smul k b) := by
  cases a; cases b
  simp [BaseExp.smul, BaseExp.add, Int.mul_add]

theorem BaseExp.add_smul (k1 k2 : Int) (a : BaseExp) :
    BaseExp.smul (k1 + k2) a = (BaseExp.smul k1 a).add (BaseExp.smul k2 a) := by
  cases a
  simp [BaseExp.smul, BaseExp.add, Int.add_mul]

theorem BaseExp.smul_mul (k1 k2 : Int) (a : BaseExp) :
    BaseExp.smul (k1 * k2) a = BaseExp.smul k1 (BaseExp.smul k2 a) := by
  cases a
  simp [BaseExp.smul, Int.mul_assoc]

/-! ### Canonical SI Base & Derived Dimensions and S10 Cancellation Theorems -/

def dimOne      : BaseExp := BaseExp.zero
def dimM        : BaseExp := ⟨1, 0, 0, 0, 0, 0, 0⟩
def dimKg       : BaseExp := ⟨0, 1, 0, 0, 0, 0, 0⟩
def dimS        : BaseExp := ⟨0, 0, 1, 0, 0, 0, 0⟩
def dimA        : BaseExp := ⟨0, 0, 0, 1, 0, 0, 0⟩
def dimK        : BaseExp := ⟨0, 0, 0, 0, 1, 0, 0⟩
def dimMol      : BaseExp := ⟨0, 0, 0, 0, 0, 1, 0⟩
def dimCd       : BaseExp := ⟨0, 0, 0, 0, 0, 0, 1⟩

def dimHz       : BaseExp := ⟨0, 0, -1, 0, 0, 0, 0⟩
def dimArea     : BaseExp := ⟨2, 0, 0, 0, 0, 0, 0⟩
def dimVol      : BaseExp := ⟨3, 0, 0, 0, 0, 0, 0⟩
def dimVel      : BaseExp := ⟨1, 0, -1, 0, 0, 0, 0⟩
def dimAcc      : BaseExp := ⟨1, 0, -2, 0, 0, 0, 0⟩
def dimVelSq    : BaseExp := ⟨2, 0, -2, 0, 0, 0, 0⟩
def dimForce    : BaseExp := ⟨1, 1, -2, 0, 0, 0, 0⟩
def dimEnergy   : BaseExp := ⟨2, 1, -2, 0, 0, 0, 0⟩
def dimPower    : BaseExp := ⟨2, 1, -3, 0, 0, 0, 0⟩
def dimPressure : BaseExp := ⟨-1, 1, -2, 0, 0, 0, 0⟩
def dimSpecHeat : BaseExp := ⟨2, 0, -2, 0, -1, 0, 0⟩

/-- S10 Core Theorem 1: `(m/s) * (m/s) = m^2/s^2`. -/
theorem s10_dim_vel_mul_vel : dimVel.add dimVel = dimVelSq := by decide

/-- S10 Core Theorem 2: `(m/s) * (m/s) ≠ m/s^2` (rules out naive pre-S10 string-concat bug). -/
theorem s10_dim_vel_mul_vel_ne_acc : dimVel.add dimVel ≠ dimAcc := by decide

/-- S10 Core Theorem 3: `(m/s)^2 = m^2/s^2`. -/
theorem s10_dim_vel_sq : BaseExp.smul 2 dimVel = dimVelSq := by decide

/-- S10 Core Theorem 4: `(m/s) / s = m/s^2` and `(m/s^2) * s = m/s`. -/
theorem s10_dim_vel_div_s : dimVel.sub dimS = dimAcc := by decide
theorem s10_dim_acc_mul_s : dimAcc.add dimS = dimVel := by decide
theorem s10_dim_velSq_div_vel : dimVelSq.sub dimVel = dimVel := by decide

/-- S10 Core Theorem 5: `J / kg = m^2/s^2` exact mass-exponent cancellation. -/
theorem s10_dim_joule_div_kg_eq_velSq : dimEnergy.sub dimKg = dimVelSq := by decide

/-- S10 Core Theorem 6: Coherent SI derived-unit identities (`N`, `J`, `W`, `Pa`, `Hz`, `J/(kg*K)`). -/
theorem s10_dim_kg_mul_acc_eq_force : dimKg.add dimAcc = dimForce := by decide
theorem s10_dim_force_mul_m_eq_energy : dimForce.add dimM = dimEnergy := by decide
theorem s10_dim_energy_div_s_eq_power : dimEnergy.sub dimS = dimPower := by decide
theorem s10_dim_force_div_area_eq_pressure : dimForce.sub dimArea = dimPressure := by decide
theorem s10_dim_one_div_s_eq_hz : dimOne.sub dimS = dimHz := by decide
theorem s10_dim_spec_heat : (dimEnergy.sub dimKg).sub dimK = dimSpecHeat := by decide

/-- S10 Core Theorem 7: Dimension separation between distinct physical quantities. -/
theorem s10_dim_sep_velSq_acc : dimVelSq ≠ dimAcc := by decide
theorem s10_dim_sep_m_s : dimM ≠ dimS := by decide
theorem s10_dim_sep_force_energy : dimForce ≠ dimEnergy := by decide
theorem s10_dim_sep_temp_len : dimK ≠ dimM := by decide

/-! ## 4. Structured Unit Descriptor `(base_exponents, scale, offset)` & SI Semantics -/

/-- Structured S10 unit descriptor:
    - `dims` (`base_exponents`): exact 7-base SI dimension vector in `Z^7`.
    - `scale`: strictly positive exact rational scale factor to the coherent SI base unit.
    - `offset`: exact signed rational affine offset in coherent SI base units (`0` for linear units,
      `27315/100` for `degC`, `45967/180` for `degF`).
    Denotational meaning of a scalar `v` in unit `u` is `toBaseSI u v = u.scale * v + u.offset`. -/
structure UnitSpec where
  dims   : BaseExp
  scale  : PosRat
  offset : RatVal
  deriving DecidableEq, Repr

/-- Decidable check that a unit is linear (zero affine offset). -/
def UnitSpec.isLinearB (u : UnitSpec) : Bool :=
  u.offset.equivB RatVal.zero

/-- Propositional linearity predicate (`u.offset ≈ 0`). -/
def UnitSpec.isLinear (u : UnitSpec) : Prop :=
  u.offset.equiv RatVal.zero

theorem UnitSpec.isLinearB_iff (u : UnitSpec) : u.isLinearB = true ↔ u.isLinear :=
  RatVal.equivB_iff u.offset RatVal.zero

/-- Decidable check that a unit is an affine point-unit (nonzero offset, e.g., `degC`, `degF`). -/
def UnitSpec.isAffineB (u : UnitSpec) : Bool :=
  !u.isLinearB

/-- Two units are commensurable iff they share identical SI base-exponent vectors. -/
def UnitSpec.commensurable (u v : UnitSpec) : Bool :=
  u.dims == v.dims

theorem UnitSpec.commensurable_iff (u v : UnitSpec) :
    u.commensurable v = true ↔ u.dims = v.dims := by
  simp [UnitSpec.commensurable]

theorem UnitSpec.commensurable_refl (u : UnitSpec) : u.commensurable u = true := by
  simp [UnitSpec.commensurable]

theorem UnitSpec.commensurable_symm {u v : UnitSpec} (h : u.commensurable v = true) :
    v.commensurable u = true := by
  rw [UnitSpec.commensurable_iff] at *
  exact h.symm

theorem UnitSpec.commensurable_trans {u v w : UnitSpec}
    (h1 : u.commensurable v = true) (h2 : v.commensurable w = true) :
    u.commensurable w = true := by
  rw [UnitSpec.commensurable_iff] at *
  exact h1.trans h2

/-- Map a scalar value `v` in unit `u` into its coherent SI base-unit value:
    `toBaseSI u v = scale * v + offset`. -/
def toBaseSI (u : UnitSpec) (v : RatVal) : RatVal :=
  RatVal.add (RatVal.mul (RatVal.ofPosRat u.scale) v) u.offset

/-- Map a coherent SI base-unit value `b` back into unit `u`:
    `fromBaseSI u b = (b - offset) / scale`. -/
def fromBaseSI (u : UnitSpec) (b : RatVal) : RatVal :=
  RatVal.divPos (RatVal.sub b u.offset) u.scale

theorem toBaseSI_congr (u : UnitSpec) {x y : RatVal} (h : x.equiv y) :
    (toBaseSI u x).equiv (toBaseSI u y) :=
  RatVal.add_congr (RatVal.mul_congr (RatVal.equiv_refl _) h) (RatVal.equiv_refl _)

theorem fromBaseSI_congr (u : UnitSpec) {x y : RatVal} (h : x.equiv y) :
    (fromBaseSI u x).equiv (fromBaseSI u y) :=
  RatVal.divPos_congr (RatVal.sub_congr h (RatVal.equiv_refl _)) (PosRat.equiv_refl _)

/-- Exact right-inverse property: `toBaseSI u (fromBaseSI u b) ≈ b`. -/
theorem toBaseSI_fromBaseSI (u : UnitSpec) (b : RatVal) :
    (toBaseSI u (fromBaseSI u b)).equiv b := by
  unfold toBaseSI fromBaseSI
  have h1 :
      (RatVal.mul (RatVal.ofPosRat u.scale) (RatVal.divPos (RatVal.sub b u.offset) u.scale)).equiv
      (RatVal.sub b u.offset) := by
    have hc := RatVal.mul_comm (RatVal.ofPosRat u.scale)
                 (RatVal.divPos (RatVal.sub b u.offset) u.scale)
    exact RatVal.equiv_trans hc (RatVal.mul_divPos_cancel (RatVal.sub b u.offset) u.scale)
  have h2 := RatVal.add_congr h1 (RatVal.equiv_refl u.offset)
  exact RatVal.equiv_trans h2 (RatVal.sub_add_cancel b u.offset)

/-- Exact left-inverse property: `fromBaseSI u (toBaseSI u v) ≈ v`. -/
theorem fromBaseSI_toBaseSI (u : UnitSpec) (v : RatVal) :
    (fromBaseSI u (toBaseSI u v)).equiv v := by
  unfold toBaseSI fromBaseSI
  have h1 := RatVal.add_sub_cancel (RatVal.mul (RatVal.ofPosRat u.scale) v) u.offset
  have h2 := RatVal.divPos_congr h1 (PosRat.equiv_refl u.scale)
  have h3 := RatVal.divPos_congr (RatVal.mul_comm (RatVal.ofPosRat u.scale) v) (PosRat.equiv_refl u.scale)
  exact RatVal.equiv_trans h2 (RatVal.equiv_trans h3 (RatVal.divPos_mul_cancel v u.scale))

/-- Injectivity of `toBaseSI u`: equal SI base values imply equal unit values. -/
theorem toBaseSI_injective (u : UnitSpec) {x y : RatVal}
    (h : (toBaseSI u x).equiv (toBaseSI u y)) : x.equiv y := by
  have h1 := fromBaseSI_congr u h
  exact RatVal.equiv_trans (RatVal.equiv_symm (fromBaseSI_toBaseSI u x))
          (RatVal.equiv_trans h1 (fromBaseSI_toBaseSI u y))

/-- Order monotonicity of `toBaseSI u` (since `u.scale > 0`). -/
theorem toBaseSI_monotone (u : UnitSpec) {x y : RatVal} (h : x.le y) :
    (toBaseSI u x).le (toBaseSI u y) :=
  RatVal.le_add_right u.offset (RatVal.le_mul_pos_left u.scale h)

/-- Order monotonicity of `fromBaseSI u` (since `u.scale > 0`). -/
theorem fromBaseSI_monotone (u : UnitSpec) {x y : RatVal} (h : x.le y) :
    (fromBaseSI u x).le (fromBaseSI u y) :=
  RatVal.le_divPos_right u.scale (RatVal.le_add_right u.offset.neg h)

/-- For linear units (`offset ≈ 0`), `toBaseSI u v ≈ u.scale * v`. -/
theorem toBaseSI_linear (u : UnitSpec) (hlin : u.isLinear) (v : RatVal) :
    (toBaseSI u v).equiv (RatVal.mul (RatVal.ofPosRat u.scale) v) := by
  unfold toBaseSI
  have h1 := RatVal.add_congr (RatVal.equiv_refl (RatVal.mul (RatVal.ofPosRat u.scale) v)) hlin
  exact RatVal.equiv_trans h1 (RatVal.add_zero _)

/-- For linear units (`offset ≈ 0`), `fromBaseSI u b ≈ b / u.scale`. -/
theorem fromBaseSI_linear (u : UnitSpec) (hlin : u.isLinear) (b : RatVal) :
    (fromBaseSI u b).equiv (RatVal.divPos b u.scale) := by
  unfold fromBaseSI
  have hneg : u.offset.neg.equiv RatVal.zero := by
    have h0 := RatVal.neg_congr hlin
    simpa [RatVal.neg, RatVal.zero] using h0
  have hsub : (RatVal.sub b u.offset).equiv b := by
    unfold RatVal.sub
    exact RatVal.equiv_trans (RatVal.add_congr (RatVal.equiv_refl b) hneg) (RatVal.add_zero b)
  exact RatVal.divPos_congr hsub (PosRat.equiv_refl u.scale)

/-! ### Canonical Stage 1 SI & Compound Unit Catalog -/

abbrev mkLinUnit (d : BaseExp) (n m : Nat) (hn : 0 < n) (hm : 0 < m) : UnitSpec :=
  ⟨d, ⟨n, m, hn, hm⟩, RatVal.zero⟩

def uOne    : UnitSpec := mkLinUnit dimOne      1 1 (by omega) (by omega)
def uM      : UnitSpec := mkLinUnit dimM        1 1 (by omega) (by omega)
def uKm     : UnitSpec := mkLinUnit dimM        1000 1 (by omega) (by omega)
def uCm     : UnitSpec := mkLinUnit dimM        1 100 (by omega) (by omega)
def uMm     : UnitSpec := mkLinUnit dimM        1 1000 (by omega) (by omega)
def uS      : UnitSpec := mkLinUnit dimS        1 1 (by omega) (by omega)
def uMs     : UnitSpec := mkLinUnit dimS        1 1000 (by omega) (by omega)
def uUs     : UnitSpec := mkLinUnit dimS        1 1000000 (by omega) (by omega)
def uNs     : UnitSpec := mkLinUnit dimS        1 1000000000 (by omega) (by omega)
def uMin    : UnitSpec := mkLinUnit dimS        60 1 (by omega) (by omega)
def uH      : UnitSpec := mkLinUnit dimS        3600 1 (by omega) (by omega)
def uKg     : UnitSpec := mkLinUnit dimKg       1 1 (by omega) (by omega)
def uG      : UnitSpec := mkLinUnit dimKg       1 1000 (by omega) (by omega)
def uHz     : UnitSpec := mkLinUnit dimHz       1 1 (by omega) (by omega)
def uN      : UnitSpec := mkLinUnit dimForce    1 1 (by omega) (by omega)
def uKN     : UnitSpec := mkLinUnit dimForce    1000 1 (by omega) (by omega)
def uJ      : UnitSpec := mkLinUnit dimEnergy   1 1 (by omega) (by omega)
def uW      : UnitSpec := mkLinUnit dimPower    1 1 (by omega) (by omega)
def uMS     : UnitSpec := mkLinUnit dimVel      1 1 (by omega) (by omega)
def uKmH    : UnitSpec := mkLinUnit dimVel      5 18 (by omega) (by omega)
def uMS2    : UnitSpec := mkLinUnit dimAcc      1 1 (by omega) (by omega)
def uM2S2   : UnitSpec := mkLinUnit dimVelSq    1 1 (by omega) (by omega)
def uKm2H2  : UnitSpec := mkLinUnit dimVelSq    25 324 (by omega) (by omega)
def uJKg    : UnitSpec := mkLinUnit dimVelSq    1 1 (by omega) (by omega)
def uK      : UnitSpec := mkLinUnit dimK        1 1 (by omega) (by omega)

/-- Degrees Celsius: `K = 1 * degC + 27315/100`. -/
def uDegC   : UnitSpec := ⟨dimK, PosRat.one, ⟨27315, 100, by omega⟩⟩

/-- Degrees Fahrenheit: `K = (5/9) * degF + 45967/180`. -/
def uDegF   : UnitSpec := ⟨dimK, ⟨5, 9, by omega, by omega⟩, ⟨45967, 180, by omega⟩⟩

/-! ## 5. Multiplicative Unit Algebra (`unitMul`, `unitDiv`, `unitPow`) & Affine Guard -/

/-- Multiplicative composition of two units. Fail-closed (`none`) if either operand is
    an affine point-unit (e.g., `degC * m`), matching `si_decompose_unit` in Stage 1. -/
def unitMul (u v : UnitSpec) : Option UnitSpec :=
  if u.isLinearB && v.isLinearB then
    some ⟨u.dims.add v.dims, u.scale.mul v.scale, RatVal.zero⟩
  else
    none

/-- Quotient composition of two units. Fail-closed (`none`) if either operand is affine. -/
def unitDiv (u v : UnitSpec) : Option UnitSpec :=
  if u.isLinearB && v.isLinearB then
    some ⟨u.dims.sub v.dims, u.scale.div v.scale, RatVal.zero⟩
  else
    none

/-- Integer power of a unit. `k = 1` preserves any unit; any other exponent requires a
    linear unit (rejecting `degC^2`, `1/degC`, `degC^0`). -/
def unitPow (u : UnitSpec) (k : Int) : Option UnitSpec :=
  if k == 1 then
    some u
  else if u.isLinearB then
    some ⟨BaseExp.smul k u.dims, u.scale.powInt k, RatVal.zero⟩
  else
    none

theorem unitMul_preserves_linear {u v w : UnitSpec} (h : unitMul u v = some w) :
    w.isLinear := by
  unfold unitMul at h
  split at h
  · injection h with hw
    subst hw
    exact RatVal.equiv_refl RatVal.zero
  · cases h

theorem unitDiv_preserves_linear {u v w : UnitSpec} (h : unitDiv u v = some w) :
    w.isLinear := by
  unfold unitDiv at h
  split at h
  · injection h with hw
    subst hw
    exact RatVal.equiv_refl RatVal.zero
  · cases h

theorem unitMul_rejects_affine_left (u v : UnitSpec) (h : u.isAffineB = true) :
    unitMul u v = none := by
  unfold unitMul UnitSpec.isAffineB at *
  have hlin : u.isLinearB = false := by
    cases hb : u.isLinearB <;> simp [hb] at h ⊢
  simp [hlin]

theorem unitMul_rejects_affine_right (u v : UnitSpec) (h : v.isAffineB = true) :
    unitMul u v = none := by
  unfold unitMul UnitSpec.isAffineB at *
  have hlin : v.isLinearB = false := by
    cases hb : v.isLinearB <;> simp [hb] at h ⊢
  simp [hlin]

theorem unitDiv_rejects_affine_left (u v : UnitSpec) (h : u.isAffineB = true) :
    unitDiv u v = none := by
  unfold unitDiv UnitSpec.isAffineB at *
  have hlin : u.isLinearB = false := by
    cases hb : u.isLinearB <;> simp [hb] at h ⊢
  simp [hlin]

theorem unitDiv_rejects_affine_right (u v : UnitSpec) (h : v.isAffineB = true) :
    unitDiv u v = none := by
  unfold unitDiv UnitSpec.isAffineB at *
  have hlin : v.isLinearB = false := by
    cases hb : v.isLinearB <;> simp [hb] at h ⊢
  simp [hlin]

/-- Multiplicative denotational soundness: whenever `unitMul u v = some w`, multiplying
    values `x` (in `u`) and `y` (in `v`) and interpreting in `w` yields the exact product
    of their coherent SI base-unit values. -/
theorem unitMul_semantic_sound {u v w : UnitSpec} (h : unitMul u v = some w)
    (x y : RatVal) :
    (toBaseSI w (x.mul y)).equiv ((toBaseSI u x).mul (toBaseSI v y)) := by
  unfold unitMul at h
  split at h
  · rename_i hlin
    injection h with hw
    subst hw
    have hu_lin : u.isLinear := (UnitSpec.isLinearB_iff u).mp (bool_and_left hlin)
    have hv_lin : v.isLinear := (UnitSpec.isLinearB_iff v).mp (bool_and_right hlin)
    let w0 : UnitSpec := ⟨u.dims.add v.dims, u.scale.mul v.scale, RatVal.zero⟩
    have hw_lin : w0.isLinear := RatVal.equiv_refl RatVal.zero
    have hw_eval : (toBaseSI w0 (x.mul y)).equiv
        (RatVal.mul (RatVal.ofPosRat (u.scale.mul v.scale)) (x.mul y)) :=
      toBaseSI_linear w0 hw_lin (x.mul y)
    have hu_eval := toBaseSI_linear u hu_lin x
    have hv_eval := toBaseSI_linear v hv_lin y
    have hprod_rhs := RatVal.mul_congr (RatVal.equiv_symm hu_eval) (RatVal.equiv_symm hv_eval)
    have hreassoc :
        (RatVal.mul (RatVal.ofPosRat (u.scale.mul v.scale)) (x.mul y)).equiv
        (RatVal.mul (RatVal.mul (RatVal.ofPosRat u.scale) x)
                    (RatVal.mul (RatVal.ofPosRat v.scale) y)) := by
      unfold RatVal.equiv RatVal.mul RatVal.ofPosRat PosRat.mul
      dsimp only
      simp only [ofNat_mul]
      ac_rfl
    exact RatVal.equiv_trans hw_eval (RatVal.equiv_trans hreassoc hprod_rhs)
  · cases h

/-- Division denotational soundness for positive divisors (`y : PosRat`):
    `toBaseSI (u / v) (x / y) ≈ (toBaseSI u x) / (toBaseSI v y)`. -/
theorem unitDiv_semantic_sound {u v w : UnitSpec} (h : unitDiv u v = some w)
    (x : RatVal) (y : PosRat) :
    (toBaseSI w (x.divPos y)).equiv
    ((toBaseSI u x).divPos (v.scale.mul y)) := by
  unfold unitDiv at h
  split at h
  · rename_i hlin
    injection h with hw
    subst hw
    have hu_lin : u.isLinear := (UnitSpec.isLinearB_iff u).mp (bool_and_left hlin)
    let w0 : UnitSpec := ⟨u.dims.sub v.dims, u.scale.div v.scale, RatVal.zero⟩
    have hw_lin : w0.isLinear := RatVal.equiv_refl RatVal.zero
    have hw_eval : (toBaseSI w0 (x.divPos y)).equiv
        (RatVal.mul (RatVal.ofPosRat (u.scale.div v.scale)) (x.divPos y)) :=
      toBaseSI_linear w0 hw_lin (x.divPos y)
    have hu_eval := toBaseSI_linear u hu_lin x
    have hdiv_rhs := RatVal.divPos_congr (RatVal.equiv_symm hu_eval) (PosRat.equiv_refl (v.scale.mul y))
    have hreassoc :
        (RatVal.mul (RatVal.ofPosRat (u.scale.div v.scale)) (x.divPos y)).equiv
        ((RatVal.mul (RatVal.ofPosRat u.scale) x).divPos (v.scale.mul y)) := by
      unfold RatVal.equiv RatVal.divPos RatVal.mul RatVal.ofPosRat PosRat.div PosRat.mul PosRat.inv
      dsimp only
      simp only [ofNat_mul]
      ac_rfl
    exact RatVal.equiv_trans hw_eval (RatVal.equiv_trans hreassoc hdiv_rhs)
  · cases h

/-! ### Concrete S10 Multiplicative & Cancellation Theorems -/

/-- `(m/s) * (m/s)` succeeds with exact dimension `m^2/s^2` (NEVER `m/s^2`) and scale `1`. -/
theorem s10_unitMul_ms_ms :
    ∃ w, unitMul uMS uMS = some w ∧ w.dims = dimVelSq ∧ w.dims ≠ dimAcc ∧ w.scale.equiv PosRat.one := by
  refine ⟨⟨dimVelSq, PosRat.one.mul PosRat.one, RatVal.zero⟩, ?_, rfl, ?_, ?_⟩
  · decide
  · decide
  · exact PosRat.one_mul PosRat.one

/-- `J / kg` succeeds with exact mass cancellation `dims = m^2/s^2` and coherent scale `1`. -/
theorem s10_unitDiv_j_kg_eq_m2s2 :
    ∃ w, unitDiv uJ uKg = some w ∧ w.dims = uM2S2.dims ∧ w.scale.equiv uM2S2.scale := by
  refine ⟨⟨dimVelSq, PosRat.one.div PosRat.one, RatVal.zero⟩, ?_, rfl, ?_⟩
  · decide
  · exact PosRat.div_self PosRat.one

/-- `(km/h) * (km/h)` succeeds with `m^2/s^2` dimension and exact scale `25/324`. -/
theorem s10_unitMul_kmh_kmh :
    ∃ w, unitMul uKmH uKmH = some w ∧ w.dims = dimVelSq ∧ w.scale.equiv uKm2H2.scale := by
  refine ⟨⟨dimVelSq, uKmH.scale.mul uKmH.scale, RatVal.zero⟩, ?_, rfl, ?_⟩
  · decide
  · unfold PosRat.equiv PosRat.mul uKmH uKm2H2
    decide

/-- `kg * (m/s^2) = N`, `N * m = J`, `J / s = W`, `m / m = 1` (dimensionless). -/
theorem s10_coherent_si_derived_identities :
    (∃ w, unitMul uKg uMS2 = some w ∧ w.dims = uN.dims ∧ w.scale.equiv PosRat.one) ∧
    (∃ w, unitMul uN uM = some w ∧ w.dims = uJ.dims ∧ w.scale.equiv PosRat.one) ∧
    (∃ w, unitDiv uJ uS = some w ∧ w.dims = uW.dims ∧ w.scale.equiv PosRat.one) ∧
    (∃ w, unitDiv uM uM = some w ∧ w.dims = dimOne ∧ w.scale.equiv PosRat.one) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ⟨⟨dimForce, PosRat.one.mul PosRat.one, RatVal.zero⟩, by decide, rfl, PosRat.one_mul _⟩
  · exact ⟨⟨dimEnergy, PosRat.one.mul PosRat.one, RatVal.zero⟩, by decide, rfl, PosRat.one_mul _⟩
  · exact ⟨⟨dimPower, PosRat.one.div PosRat.one, RatVal.zero⟩, by decide, rfl, PosRat.div_self _⟩
  · exact ⟨⟨dimOne, PosRat.one.div PosRat.one, RatVal.zero⟩, by decide, rfl, PosRat.div_self _⟩

/-- Affine temperature units (`degC`, `degF`) are rejected in multiplicative/power contexts. -/
theorem s10_affine_rejected_in_mul_div_pow :
    unitMul uDegC uM = none ∧
    unitMul uM uDegC = none ∧
    unitDiv uJ uDegC = none ∧
    unitDiv uDegF uS = none ∧
    unitPow uDegC 2 = none ∧
    unitPow uDegC (-1) = none ∧
    unitPow uDegC 1 = some uDegC := by
  decide

/-! ## 6. General Affine & Linear Unit Conversion (`convertRat`) and `degC <-> K <-> degF` -/

/-- Exact rational conversion between commensurable units (linear or affine).
    Returns `none` fail-closed when `src.dims ≠ dst.dims`. -/
def convertRat (src dst : UnitSpec) (v : RatVal) : Option RatVal :=
  if src.commensurable dst then
    some (fromBaseSI dst (toBaseSI src v))
  else
    none

/-- Fail-closed rejection of incommensurable unit conversion. -/
theorem convertRat_incommensurable_none {src dst : UnitSpec} (h : src.dims ≠ dst.dims)
    (v : RatVal) : convertRat src dst v = none := by
  unfold convertRat UnitSpec.commensurable
  have hbeq : (src.dims == dst.dims) = false := by
    cases hb : (src.dims == dst.dims)
    · rfl
    · exfalso; exact h (eq_of_beq hb)
  simp [hbeq]

/-- **MASTER CONVERSION INVARIANCE THEOREM**: Every accepted conversion preserves exact
    coherent SI base-unit physical quantity (`toBaseSI dst v' ≈ toBaseSI src v`). -/
theorem convertRat_preserves_baseSI {src dst : UnitSpec} {v v' : RatVal}
    (h : convertRat src dst v = some v') :
    (toBaseSI dst v').equiv (toBaseSI src v) := by
  unfold convertRat at h
  split at h
  · injection h with hv
    subst hv
    exact toBaseSI_fromBaseSI dst (toBaseSI src v)
  · cases h

/-- Self-conversion is the identity up to exact rational equivalence. -/
theorem convertRat_self (u : UnitSpec) (v : RatVal) :
    ∃ v', convertRat u u v = some v' ∧ v'.equiv v := by
  refine ⟨fromBaseSI u (toBaseSI u v), ?_, fromBaseSI_toBaseSI u v⟩
  simp [convertRat, UnitSpec.commensurable]

/-- Round-trip invertibility: converting `src -> dst -> src` recovers `v` exactly. -/
theorem convertRat_roundtrip {src dst : UnitSpec} (hcomm : src.dims = dst.dims) (v : RatVal) :
    ∃ v1 v2, convertRat src dst v = some v1 ∧
             convertRat dst src v1 = some v2 ∧
             v2.equiv v := by
  have h1 : src.commensurable dst = true := (UnitSpec.commensurable_iff src dst).mpr hcomm
  have h2 : dst.commensurable src = true := (UnitSpec.commensurable_iff dst src).mpr hcomm.symm
  let v1 := fromBaseSI dst (toBaseSI src v)
  let v2 := fromBaseSI src (toBaseSI dst v1)
  refine ⟨v1, v2, by simp [convertRat, h1, v1], by simp [convertRat, h2, v2], ?_⟩
  have hmid : (toBaseSI dst v1).equiv (toBaseSI src v) := toBaseSI_fromBaseSI dst (toBaseSI src v)
  have hback : v2.equiv (fromBaseSI src (toBaseSI src v)) := fromBaseSI_congr src hmid
  exact RatVal.equiv_trans hback (fromBaseSI_toBaseSI src v)

/-- Transitivity / compositionality: converting `u1 -> u2 -> u3` equals `u1 -> u3`. -/
theorem convertRat_compose {u1 u2 u3 : UnitSpec}
    (h12 : u1.dims = u2.dims) (h23 : u2.dims = u3.dims) (v : RatVal) :
    ∃ v12 v23 v13,
      convertRat u1 u2 v = some v12 ∧
      convertRat u2 u3 v12 = some v23 ∧
      convertRat u1 u3 v = some v13 ∧
      v23.equiv v13 := by
  have c12 : u1.commensurable u2 = true := (UnitSpec.commensurable_iff _ _).mpr h12
  have c23 : u2.commensurable u3 = true := (UnitSpec.commensurable_iff _ _).mpr h23
  have c13 : u1.commensurable u3 = true := (UnitSpec.commensurable_iff _ _).mpr (h12.trans h23)
  let v12 := fromBaseSI u2 (toBaseSI u1 v)
  let v23 := fromBaseSI u3 (toBaseSI u2 v12)
  let v13 := fromBaseSI u3 (toBaseSI u1 v)
  refine ⟨v12, v23, v13,
          by simp [convertRat, c12, v12],
          by simp [convertRat, c23, v23],
          by simp [convertRat, c13, v13], ?_⟩
  exact fromBaseSI_congr u3 (toBaseSI_fromBaseSI u2 (toBaseSI u1 v))

/-- Order preservation: unit conversion is monotone for all commensurable units. -/
theorem convertRat_monotone {src dst : UnitSpec} {x y x' y' : RatVal}
    (hx : convertRat src dst x = some x')
    (hy : convertRat src dst y = some y')
    (hle : x.le y) : x'.le y' := by
  unfold convertRat at hx hy
  split at hx
  · rename_i hcomm
    simp [hcomm] at hy
    injection hx with hx'
    subst hx'
    subst hy
    exact fromBaseSI_monotone dst (toBaseSI_monotone src hle)
  · cases hx

/-- Linear conversion formula: when both `src` and `dst` are linear, conversion reduces
    to exact multiplication by `src.scale / dst.scale`. -/
theorem convertRat_linear_formula {src dst : UnitSpec}
    (hcomm : src.dims = dst.dims) (hsrc : src.isLinear) (hdst : dst.isLinear) (v : RatVal) :
    ∃ v', convertRat src dst v = some v' ∧
          v'.equiv (RatVal.mul (RatVal.ofPosRat (src.scale.div dst.scale)) v) := by
  have hc : src.commensurable dst = true := (UnitSpec.commensurable_iff _ _).mpr hcomm
  refine ⟨fromBaseSI dst (toBaseSI src v), by simp [convertRat, hc], ?_⟩
  have h1 := fromBaseSI_linear dst hdst (toBaseSI src v)
  have h2 := RatVal.divPos_congr (toBaseSI_linear src hsrc v) (PosRat.equiv_refl dst.scale)
  have h3 : ((RatVal.mul (RatVal.ofPosRat src.scale) v).divPos dst.scale).equiv
            (RatVal.mul (RatVal.ofPosRat (src.scale.div dst.scale)) v) := by
    unfold RatVal.equiv RatVal.divPos RatVal.mul RatVal.ofPosRat PosRat.div PosRat.mul PosRat.inv
    dsimp only
    simp only [ofNat_mul]
    ac_rfl
  exact RatVal.equiv_trans h1 (RatVal.equiv_trans h2 h3)

/-! ### Exact Affine Temperature Conversions (`degC <-> K <-> degF`) -/

def kOffset : RatVal := ⟨27315, 100, by omega⟩

/-- Exact `degC -> K` formula: `K = degC + 27315/100`. -/
theorem s10_degC_to_K_formula (v : RatVal) :
    ∃ r, convertRat uDegC uK v = some r ∧ r.equiv (v.add kOffset) := by
  refine ⟨fromBaseSI uK (toBaseSI uDegC v), by simp [convertRat, UnitSpec.commensurable, uDegC, uK], ?_⟩
  have h1 : (fromBaseSI uK (toBaseSI uDegC v)).equiv (toBaseSI uDegC v) := by
    have hlin := fromBaseSI_linear uK (RatVal.equiv_refl RatVal.zero) (toBaseSI uDegC v)
    have hdiv1 : (RatVal.divPos (toBaseSI uDegC v) PosRat.one).equiv (toBaseSI uDegC v) :=
      RatVal.mul_one _
    exact RatVal.equiv_trans hlin hdiv1
  have h2 : (toBaseSI uDegC v).equiv (v.add kOffset) := by
    unfold toBaseSI uDegC kOffset
    exact RatVal.add_congr (RatVal.one_mul v) (RatVal.equiv_refl _)
  exact RatVal.equiv_trans h1 h2

/-- Exact `K -> degC` formula: `degC = K - 27315/100`. -/
theorem s10_K_to_degC_formula (v : RatVal) :
    ∃ r, convertRat uK uDegC v = some r ∧ r.equiv (v.sub kOffset) := by
  refine ⟨fromBaseSI uDegC (toBaseSI uK v), by simp [convertRat, UnitSpec.commensurable, uDegC, uK], ?_⟩
  have h1 : (toBaseSI uK v).equiv v := by
    have hlin := toBaseSI_linear uK (RatVal.equiv_refl RatVal.zero) v
    exact RatVal.equiv_trans hlin (RatVal.one_mul v)
  have h2 : (fromBaseSI uDegC (toBaseSI uK v)).equiv (fromBaseSI uDegC v) :=
    fromBaseSI_congr uDegC h1
  have h3 : (fromBaseSI uDegC v).equiv (v.sub kOffset) := by
    unfold fromBaseSI uDegC kOffset
    exact RatVal.mul_one _
  exact RatVal.equiv_trans h2 h3

/-- Round-trip `degC -> K -> degC` and `K -> degC -> K` exactness. -/
theorem s10_degC_K_roundtrip (v : RatVal) :
    ∃ v1 v2, convertRat uDegC uK v = some v1 ∧
             convertRat uK uDegC v1 = some v2 ∧
             v2.equiv v :=
  convertRat_roundtrip (show uDegC.dims = uK.dims from rfl) v

theorem s10_K_degC_roundtrip (v : RatVal) :
    ∃ v1 v2, convertRat uK uDegC v = some v1 ∧
             convertRat uDegC uK v1 = some v2 ∧
             v2.equiv v :=
  convertRat_roundtrip (show uK.dims = uDegC.dims from rfl) v

/-- Concrete temperature anchor points verified by kernel `decide`. -/
theorem s10_temp_anchor_points :
    (match convertRat uDegC uK (RatVal.ofInt 0) with
     | some r => r.equivB ⟨5463, 20, by omega⟩
     | none   => false) = true ∧
    (match convertRat uDegC uK (RatVal.ofInt 100) with
     | some r => r.equivB ⟨7463, 20, by omega⟩
     | none   => false) = true ∧
    (match convertRat uK uDegC ⟨5463, 20, by omega⟩ with
     | some r => r.equivB (RatVal.ofInt 0)
     | none   => false) = true ∧
    (match convertRat uDegC uDegF (RatVal.ofInt (-40)) with
     | some r => r.equivB (RatVal.ofInt (-40))
     | none   => false) = true ∧
    (match convertRat uDegF uDegC (RatVal.ofInt 32) with
     | some r => r.equivB (RatVal.ofInt 0)
     | none   => false) = true ∧
    (match convertRat uDegF uDegC (RatVal.ofInt 212) with
     | some r => r.equivB (RatVal.ofInt 100)
     | none   => false) = true := by
  decide

/-! ## 7. Exact-Integer Rescaling, Fail-Closed Refusal & Cross-Multiplied Comparison -/

/-- Exact reduced linear conversion ratio `(num, den)` between two commensurable linear units.
    Returns `none` if the units are incommensurable OR if either unit is affine (`degC`, `degF`). -/
def unitLinearRatio (src dst : UnitSpec) : Option PosRat :=
  if src.commensurable dst && src.isLinearB && dst.isLinearB then
    some (src.scale.div dst.scale).reduce
  else
    none

theorem unitLinearRatio_spec {src dst : UnitSpec} {r : PosRat}
    (h : unitLinearRatio src dst = some r) :
    src.dims = dst.dims ∧ src.isLinear ∧ dst.isLinear ∧
    r.equiv (src.scale.div dst.scale) ∧ Nat.gcd r.num r.den = 1 := by
  unfold unitLinearRatio at h
  split at h
  · rename_i hcond
    injection h with hr
    subst hr
    have h1 := bool_and_left hcond
    have hdst_b := bool_and_right hcond
    have hcomm_b := bool_and_left h1
    have hsrc_b := bool_and_right h1
    refine ⟨(UnitSpec.commensurable_iff _ _).mp hcomm_b,
            (UnitSpec.isLinearB_iff _).mp hsrc_b,
            (UnitSpec.isLinearB_iff _).mp hdst_b,
            PosRat.reduce_equiv _,
            PosRat.reduce_coprime _⟩
  · cases h

/-- Affine units (`degC`, `degF`) never yield a linear conversion ratio. -/
theorem unitLinearRatio_refuses_degC_K :
    unitLinearRatio uDegC uK = none ∧
    unitLinearRatio uK uDegC = none ∧
    unitLinearRatio uDegF uK = none ∧
    unitLinearRatio uDegC uDegF = none := by
  decide

/-- Concrete linear ratios matching `audit_claude_s10_s18_c44_units_crypto_rtg_tests.zed`. -/
theorem s10_concrete_linear_ratios :
    (match unitLinearRatio uKmH uMS with
     | some r => r.num == 5 && r.den == 18
     | none   => false) = true ∧
    (match unitLinearRatio uKm2H2 uM2S2 with
     | some r => r.num == 25 && r.den == 324
     | none   => false) = true ∧
    (match unitLinearRatio uUs uNs with
     | some r => r.num == 1000 && r.den == 1
     | none   => false) = true ∧
    (match unitLinearRatio uKg uG with
     | some r => r.num == 1000 && r.den == 1
     | none   => false) = true ∧
    (match unitLinearRatio uKN uN with
     | some r => r.num == 1000 && r.den == 1
     | none   => false) = true ∧
    (match unitLinearRatio uJKg uM2S2 with
     | some r => r.num == 1 && r.den == 1
     | none   => false) = true ∧
    unitLinearRatio uM2S2 uMS2 = none := by
  decide

/-- Structured error codes for Stage 1 S10 integer unit rescaling and comparison. -/
inductive UnitErr where
  | incommensurable
  | affineIntRefused
  | lossyIntTruncation
  | mixedCarrierMismatch
  deriving DecidableEq, Repr

/-- Result of exact-integer unit rescaling. -/
inductive IntRescaleResult where
  | ok (val : Int)
  | err (code : UnitErr)
  deriving DecidableEq, Repr

/-- Stage 1 S10 exact-integer rescaler (`alg_emit_unit_rescale` integer branch):
    1. Rejects incommensurable units (`err .incommensurable`).
    2. Rejects any affine source or destination unit (`err .affineIntRefused`).
    3. Computes reduced ratio `(num, den)`. If `den > 1` and `x % den ≠ 0`, rejects
       lossy truncation fail-closed (`err .lossyIntTruncation`).
    4. Otherwise emits exact `(x * num) / den` (with zero remainder!). -/
def rescaleInt (src dst : UnitSpec) (x : Int) : IntRescaleResult :=
  if !src.commensurable dst then
    .err .incommensurable
  else if !src.isLinearB || !dst.isLinearB then
    .err .affineIntRefused
  else
    let r := (src.scale.div dst.scale).reduce
    if r.den > 1 && x % Int.ofNat r.den != 0 then
      .err .lossyIntTruncation
    else
      .ok ((x * Int.ofNat r.num) / Int.ofNat r.den)

private theorem int_mul_div_exact_of_mod_zero (x : Int) (num den : Nat)
    (hden : 0 < den) (hmod : x % Int.ofNat den = 0) :
    ((x * Int.ofNat num) / Int.ofNat den) * Int.ofNat den = x * Int.ofNat num := by
  have hdvd : Int.ofNat den ∣ x := Int.dvd_of_emod_eq_zero hmod
  rcases hdvd with ⟨k, hk⟩
  have hden_ne : Int.ofNat den ≠ 0 := ofNat_ne_zero_of_pos hden
  have hmul : x * Int.ofNat num = (k * Int.ofNat num) * Int.ofNat den := by
    rw [hk]
    ac_rfl
  rw [hmul, Int.mul_ediv_cancel _ hden_ne]

/-- **S10 MASTER THEOREM (EXACT-INTEGER ZERO-TRUNCATION SOUNDNESS)**:
    Whenever `rescaleInt src dst x = .ok y`, the units are commensurable and linear,
    and `y` in `dst` denotes the **exact** same coherent SI base-unit value as `x` in `src`
    with zero truncation error. -/
theorem rescaleInt_exact_zero_truncation {src dst : UnitSpec} {x y : Int}
    (h : rescaleInt src dst x = .ok y) :
    src.dims = dst.dims ∧ src.isLinear ∧ dst.isLinear ∧
    (toBaseSI dst (RatVal.ofInt y)).equiv (toBaseSI src (RatVal.ofInt x)) := by
  unfold rescaleInt at h
  split at h
  · cases h
  · rename_i hcomm_not
    split at h
    · cases h
    · rename_i hlin_not
      dsimp only at h
      split at h
      · cases h
      · rename_i hloss_not
        injection h with hy
        subst hy
        have hcomm : src.commensurable dst = true := by
          cases hb : src.commensurable dst <;> simp [hb] at hcomm_not ⊢
        have hsrc_lin_b : src.isLinearB = true := by
          cases hb : src.isLinearB <;> simp [hb] at hlin_not ⊢
        have hdst_lin_b : dst.isLinearB = true := by
          cases hb : dst.isLinearB <;> simp [hb] at hlin_not ⊢
        have hsrc_lin : src.isLinear := (UnitSpec.isLinearB_iff src).mp hsrc_lin_b
        have hdst_lin : dst.isLinear := (UnitSpec.isLinearB_iff dst).mp hdst_lin_b
        refine ⟨(UnitSpec.commensurable_iff _ _).mp hcomm, hsrc_lin, hdst_lin, ?_⟩
        let r := (src.scale.div dst.scale).reduce
        have hr_eq : r.equiv (src.scale.div dst.scale) := PosRat.reduce_equiv _
        have hexact : ((x * Int.ofNat r.num) / Int.ofNat r.den) * Int.ofNat r.den =
                      x * Int.ofNat r.num := by
          by_cases hgt : r.den > 1
          · have hmod : x % Int.ofNat r.den = 0 := by
              cases hbeq : (x % Int.ofNat r.den == 0)
              · exfalso
                apply hloss_not
                have hbne : (x % Int.ofNat r.den != 0) = true := by
                  rw [bne, hbeq]
                  rfl
                exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true hgt, hbne⟩
              · exact eq_of_beq hbeq
            exact int_mul_div_exact_of_mod_zero x r.num r.den r.den_pos hmod
          · have hden1 : r.den = 1 := by
              have := r.den_pos
              omega
            rw [hden1]
            simp
        have hdst_eval := toBaseSI_linear dst hdst_lin (RatVal.ofInt ((x * Int.ofNat r.num) / Int.ofNat r.den))
        have hsrc_eval := toBaseSI_linear src hsrc_lin (RatVal.ofInt x)
        have hcore :
            (RatVal.mul (RatVal.ofPosRat dst.scale) (RatVal.ofInt ((x * Int.ofNat r.num) / Int.ofNat r.den))).equiv
            (RatVal.mul (RatVal.ofPosRat src.scale) (RatVal.ofInt x)) := by
          unfold RatVal.equiv RatVal.mul RatVal.ofPosRat RatVal.ofInt
          dsimp only
          simp only [Nat.mul_one]
          have hr_int :
              Int.ofNat r.num * (Int.ofNat src.scale.den * Int.ofNat dst.scale.num) =
              (Int.ofNat src.scale.num * Int.ofNat dst.scale.den) * Int.ofNat r.den := by
            unfold PosRat.equiv PosRat.div PosRat.mul PosRat.inv at hr_eq
            dsimp only at hr_eq
            have hcast := congrArg Int.ofNat hr_eq
            simpa only [ofNat_mul] using hcast
          have hr_den_ne : Int.ofNat r.den ≠ 0 := ofNat_ne_zero_of_pos r.den_pos
          apply Int.eq_of_mul_eq_mul_right hr_den_ne
          calc Int.ofNat dst.scale.num * ((x * Int.ofNat r.num) / Int.ofNat r.den) *
                 Int.ofNat src.scale.den * Int.ofNat r.den
              = Int.ofNat dst.scale.num * Int.ofNat src.scale.den *
                (((x * Int.ofNat r.num) / Int.ofNat r.den) * Int.ofNat r.den) := by ac_rfl
            _ = Int.ofNat dst.scale.num * Int.ofNat src.scale.den * (x * Int.ofNat r.num) := by
                rw [hexact]
            _ = x * (Int.ofNat r.num * (Int.ofNat src.scale.den * Int.ofNat dst.scale.num)) := by
                ac_rfl
            _ = x * ((Int.ofNat src.scale.num * Int.ofNat dst.scale.den) * Int.ofNat r.den) := by
                rw [hr_int]
            _ = Int.ofNat src.scale.num * x * Int.ofNat dst.scale.den * Int.ofNat r.den := by
                ac_rfl
        exact RatVal.equiv_trans hdst_eval (RatVal.equiv_trans hcore (RatVal.equiv_symm hsrc_eval))

/-- Fail-closed refusal theorems for `rescaleInt`. -/
theorem rescaleInt_refuses_incommensurable {src dst : UnitSpec} (h : src.dims ≠ dst.dims) (x : Int) :
    rescaleInt src dst x = .err .incommensurable := by
  unfold rescaleInt UnitSpec.commensurable
  have hbeq : (src.dims == dst.dims) = false := by
    cases hb : (src.dims == dst.dims)
    · rfl
    · exfalso; exact h (eq_of_beq hb)
  simp [hbeq]

theorem rescaleInt_refuses_affine_src {src dst : UnitSpec}
    (hcomm : src.dims = dst.dims) (haff : src.isAffineB = true) (x : Int) :
    rescaleInt src dst x = .err .affineIntRefused := by
  unfold rescaleInt UnitSpec.isAffineB at *
  have hc : src.commensurable dst = true := (UnitSpec.commensurable_iff _ _).mpr hcomm
  have hlin : src.isLinearB = false := by
    cases hb : src.isLinearB <;> simp [hb] at haff ⊢
  simp [hc, hlin]

theorem rescaleInt_refuses_affine_dst {src dst : UnitSpec}
    (hcomm : src.dims = dst.dims) (haff : dst.isAffineB = true) (x : Int) :
    rescaleInt src dst x = .err .affineIntRefused := by
  unfold rescaleInt UnitSpec.isAffineB at *
  have hc : src.commensurable dst = true := (UnitSpec.commensurable_iff _ _).mpr hcomm
  have hlin : dst.isLinearB = false := by
    cases hb : dst.isLinearB <;> simp [hb] at haff ⊢
  simp [hc, hlin]

/-- Carrier type for Stage 1 comparison guard (rejecting mixed `f64`/`int` comparisons). -/
inductive CarrierTy where
  | intTy
  | f64Ty
  deriving DecidableEq, Repr

/-- Exact cross-multiplied integer comparison `x (in lu) ≤ y (in ru)`:
    uses `unitLinearRatio lu ru = some (num, den)` and compares `x * num ≤ y * den`
    without any integer division or truncation. -/
inductive IntCmpResult where
  | ok (res : Bool)
  | err (code : UnitErr)
  deriving DecidableEq, Repr

def cmpIntUnitsLe (lu ru : UnitSpec) (tl tr : CarrierTy) (x y : Int) : IntCmpResult :=
  if !lu.commensurable ru then
    .err .incommensurable
  else if tl != .intTy || tr != .intTy then
    .err .mixedCarrierMismatch
  else
    match unitLinearRatio lu ru with
    | none   => .err .affineIntRefused
    | some r => .ok (decide (x * Int.ofNat r.num ≤ y * Int.ofNat r.den))

/-- **S10 MASTER THEOREM (EXACT CROSS-MULTIPLIED INT COMPARISON SOUNDNESS)**:
    Whenever `cmpIntUnitsLe lu ru .intTy .intTy x y = .ok b`, the boolean result `b`
    matches the exact coherent SI base-unit inequality `toBaseSI lu x ≤ toBaseSI ru y`. -/
theorem cmpIntUnitsLe_sound {lu ru : UnitSpec} {x y : Int} {b : Bool}
    (h : cmpIntUnitsLe lu ru .intTy .intTy x y = .ok b) :
    (b = true ↔ (toBaseSI lu (RatVal.ofInt x)).le (toBaseSI ru (RatVal.ofInt y))) := by
  unfold cmpIntUnitsLe at h
  split at h
  · cases h
  · split at h
    · cases h
    · cases hrat : unitLinearRatio lu ru with
      | none => simp [hrat] at h
      | some r =>
        simp [hrat] at h
        subst h
        obtain ⟨_, hlu_lin, hru_lin, hr_eq, _⟩ := unitLinearRatio_spec hrat
        have hlu_eval := toBaseSI_linear lu hlu_lin (RatVal.ofInt x)
        have hru_eval := toBaseSI_linear ru hru_lin (RatVal.ofInt y)
        have hiff_si :
            (toBaseSI lu (RatVal.ofInt x)).le (toBaseSI ru (RatVal.ofInt y)) ↔
            (RatVal.mul (RatVal.ofPosRat lu.scale) (RatVal.ofInt x)).le
            (RatVal.mul (RatVal.ofPosRat ru.scale) (RatVal.ofInt y)) := by
          constructor
          · intro hle
            exact RatVal.le_of_equiv_right hru_eval (RatVal.le_of_equiv_left hlu_eval hle)
          · intro hle
            exact RatVal.le_of_equiv_right (RatVal.equiv_symm hru_eval)
                    (RatVal.le_of_equiv_left (RatVal.equiv_symm hlu_eval) hle)
        rw [decide_eq_true_eq, hiff_si]
        unfold RatVal.le RatVal.mul RatVal.ofPosRat RatVal.ofInt
        dsimp only
        simp only [Nat.mul_one]
        have hr_int :
            Int.ofNat r.num * (Int.ofNat lu.scale.den * Int.ofNat ru.scale.num) =
            (Int.ofNat lu.scale.num * Int.ofNat ru.scale.den) * Int.ofNat r.den := by
          unfold PosRat.equiv PosRat.div PosRat.mul PosRat.inv at hr_eq
          dsimp only at hr_eq
          have hcast := congrArg Int.ofNat hr_eq
          simpa only [ofNat_mul] using hcast
        have hpos_scale : (0 : Int) < Int.ofNat lu.scale.den * Int.ofNat ru.scale.num :=
          Int.mul_pos (ofNat_pos_of_pos lu.scale.den_pos) (ofNat_pos_of_pos ru.scale.num_pos)
        have hpos_rden : (0 : Int) < Int.ofNat r.den := ofNat_pos_of_pos r.den_pos
        constructor
        · intro hle
          have h1 := Int.mul_le_mul_of_nonneg_right hle (Int.le_of_lt hpos_scale)
          have h2 :
              Int.ofNat lu.scale.num * x * Int.ofNat ru.scale.den * Int.ofNat r.den ≤
              Int.ofNat ru.scale.num * y * Int.ofNat lu.scale.den * Int.ofNat r.den := by
            have hl :
                x * Int.ofNat r.num * (Int.ofNat lu.scale.den * Int.ofNat ru.scale.num) =
                Int.ofNat lu.scale.num * x * Int.ofNat ru.scale.den * Int.ofNat r.den := by
              calc x * Int.ofNat r.num * (Int.ofNat lu.scale.den * Int.ofNat ru.scale.num)
                  = x * (Int.ofNat r.num * (Int.ofNat lu.scale.den * Int.ofNat ru.scale.num)) := by ac_rfl
                _ = x * ((Int.ofNat lu.scale.num * Int.ofNat ru.scale.den) * Int.ofNat r.den) := by rw [hr_int]
                _ = Int.ofNat lu.scale.num * x * Int.ofNat ru.scale.den * Int.ofNat r.den := by ac_rfl
            have hr :
                y * Int.ofNat r.den * (Int.ofNat lu.scale.den * Int.ofNat ru.scale.num) =
                Int.ofNat ru.scale.num * y * Int.ofNat lu.scale.den * Int.ofNat r.den := by ac_rfl
            rw [← hl, ← hr]
            exact h1
          exact Int.le_of_mul_le_mul_right h2 hpos_rden
        · intro hle
          have h1 := Int.mul_le_mul_of_nonneg_right hle (Int.le_of_lt hpos_rden)
          have h2 :
              x * Int.ofNat r.num * (Int.ofNat lu.scale.den * Int.ofNat ru.scale.num) ≤
              y * Int.ofNat r.den * (Int.ofNat lu.scale.den * Int.ofNat ru.scale.num) := by
            have hl :
                Int.ofNat lu.scale.num * x * Int.ofNat ru.scale.den * Int.ofNat r.den =
                x * Int.ofNat r.num * (Int.ofNat lu.scale.den * Int.ofNat ru.scale.num) := by
              calc Int.ofNat lu.scale.num * x * Int.ofNat ru.scale.den * Int.ofNat r.den
                  = x * ((Int.ofNat lu.scale.num * Int.ofNat ru.scale.den) * Int.ofNat r.den) := by ac_rfl
                _ = x * (Int.ofNat r.num * (Int.ofNat lu.scale.den * Int.ofNat ru.scale.num)) := by rw [← hr_int]
                _ = x * Int.ofNat r.num * (Int.ofNat lu.scale.den * Int.ofNat ru.scale.num) := by ac_rfl
            have hr :
                Int.ofNat ru.scale.num * y * Int.ofNat lu.scale.den * Int.ofNat r.den =
                y * Int.ofNat r.den * (Int.ofNat lu.scale.den * Int.ofNat ru.scale.num) := by ac_rfl
            rw [← hl, ← hr]
            exact h1
          exact Int.le_of_mul_le_mul_right h2 hpos_scale

/-! ## 8. Executable Witnesses & Constructive Negative Controls -/

/-- Positive & negative witnesses for `rescaleInt` and `cmpIntUnitsLe`. -/
theorem s10_int_rescale_and_cmp_witnesses :
    rescaleInt uM uKm 1500 = .err .lossyIntTruncation ∧
    rescaleInt uM uKm 2000 = .ok 2 ∧
    rescaleInt uKmH uMS 18 = .ok 5 ∧
    rescaleInt uKmH uMS 10 = .err .lossyIntTruncation ∧
    rescaleInt uDegC uK 0 = .err .affineIntRefused ∧
    rescaleInt uK uDegC 300 = .err .affineIntRefused ∧
    rescaleInt uM2S2 uMS2 1 = .err .incommensurable ∧
    rescaleInt uJKg uM2S2 1000 = .ok 1000 ∧
    cmpIntUnitsLe uKm uM .intTy .intTy 2 1500 = .ok false ∧
    cmpIntUnitsLe uM uKm .intTy .intTy 1500 2 = .ok true ∧
    cmpIntUnitsLe uKm uM .f64Ty .intTy 2 2000 = .err .mixedCarrierMismatch ∧
    cmpIntUnitsLe uDegC uK .intTy .intTy 0 273 = .err .affineIntRefused := by
  decide

/-- Naive buggy integer rescaler that omits the `x % den == 0` lossy-truncation guard. -/
def buggyTruncatingRescaleInt (src dst : UnitSpec) (x : Int) : Int :=
  let r := (src.scale.div dst.scale).reduce
  (x * Int.ofNat r.num) / Int.ofNat r.den

/-- Negative Control 1: Omitting the lossy-truncation guard silently turns `1500 m` into
    `1 km` (`1000 m`), violating coherent SI base-unit preservation (`1000 ≠ 1500`). -/
theorem s10_neg_control_lossy_truncation_breaks_si :
    let y := buggyTruncatingRescaleInt uM uKm 1500
    y = 1 ∧ ¬ (toBaseSI uKm (RatVal.ofInt y)).equiv (toBaseSI uM (RatVal.ofInt 1500)) := by
  constructor
  · decide
  · intro h
    have hb : (toBaseSI uKm (RatVal.ofInt (buggyTruncatingRescaleInt uM uKm 1500))).equivB
              (toBaseSI uM (RatVal.ofInt 1500)) = true :=
      (RatVal.equivB_iff _ _).mpr h
    have hf : (toBaseSI uKm (RatVal.ofInt (buggyTruncatingRescaleInt uM uKm 1500))).equivB
              (toBaseSI uM (RatVal.ofInt 1500)) = false := by decide
    rw [hf] at hb
    cases hb

/-- Negative Control 2: Confusing `(m/s) * (m/s)` with `m/s^2` violates the `BaseExp`
    abelian group law (`m^2/s^2 ≠ m/s^2`). -/
theorem s10_neg_control_naive_mul_vel_breaks_dims :
    ∃ w, unitMul uMS uMS = some w ∧ w.dims ≠ uMS2.dims := by
  exact ⟨⟨dimVelSq, PosRat.one.mul PosRat.one, RatVal.zero⟩, by decide, by decide⟩

/-- Negative Control 3: Treating `degC -> K` as a linear ratio `1/1` (ignoring `offset`)
    maps `0 degC` to `0 K` instead of `273.15 K`, violating SI temperature preservation. -/
theorem s10_neg_control_ignoring_degC_offset_breaks_si :
    ¬ (toBaseSI uK (RatVal.ofInt 0)).equiv (toBaseSI uDegC (RatVal.ofInt 0)) := by
  intro h
  have hb : (toBaseSI uK (RatVal.ofInt 0)).equivB (toBaseSI uDegC (RatVal.ofInt 0)) = true :=
    (RatVal.equivB_iff _ _).mpr h
  have hf : (toBaseSI uK (RatVal.ofInt 0)).equivB (toBaseSI uDegC (RatVal.ofInt 0)) = false := by
    decide
  rw [hf] at hb
  cases hb

/-! ## 9. End-to-End Stage 1 S10 Master Soundness Bundle -/

/-- Master Soundness Bundle for CLAUDE_AUDIT S10 HIGH:
    Packages all five Stage 1 unit base-exponent algebra pillars into a single
    kernel-checked theorem with zero custom axioms. -/
theorem stage1_s10_unit_base_exponent_algebra_sound :
    -- (1) Abelian group laws on 7-base SI dimension vectors
    (∀ a b c : BaseExp, (a.add b).add c = a.add (b.add c)) ∧
    (∀ a b : BaseExp, a.add b = b.add a) ∧
    (∀ a : BaseExp, a.add BaseExp.zero = a ∧ a.add a.neg = BaseExp.zero) ∧
    -- (2) Multiplicative `(m/s)*(m/s) = m^2/s^2 ≠ m/s^2` and `J/kg = m^2/s^2` cancellation
    (∃ w, unitMul uMS uMS = some w ∧ w.dims = dimVelSq ∧ w.dims ≠ dimAcc ∧ w.scale.equiv PosRat.one) ∧
    (∃ w, unitDiv uJ uKg = some w ∧ w.dims = uM2S2.dims ∧ w.scale.equiv uM2S2.scale) ∧
    -- (3) Affine temperature `degC <-> K` exact bijection & linear-ratio / compound rejection
    (∀ v : RatVal, ∃ v1 v2, convertRat uDegC uK v = some v1 ∧
                            convertRat uK uDegC v1 = some v2 ∧ v2.equiv v) ∧
    (unitLinearRatio uDegC uK = none ∧ unitMul uDegC uM = none) ∧
    -- (4) Exact-integer zero-truncation soundness & fail-closed refusal
    (∀ src dst x y, rescaleInt src dst x = .ok y →
        src.dims = dst.dims ∧ src.isLinear ∧ dst.isLinear ∧
        (toBaseSI dst (RatVal.ofInt y)).equiv (toBaseSI src (RatVal.ofInt x))) ∧
    (rescaleInt uM uKm 1500 = .err .lossyIntTruncation ∧
     rescaleInt uDegC uK 0 = .err .affineIntRefused ∧
     rescaleInt uM2S2 uMS2 1 = .err .incommensurable) ∧
    -- (5) Exact cross-multiplied integer comparison soundness
    (∀ lu ru x y b, cmpIntUnitsLe lu ru .intTy .intTy x y = .ok b →
        (b = true ↔ (toBaseSI lu (RatVal.ofInt x)).le (toBaseSI ru (RatVal.ofInt y)))) := by
  refine ⟨BaseExp.add_assoc,
          BaseExp.add_comm,
          fun a => ⟨BaseExp.add_zero a, BaseExp.add_right_neg a⟩,
          s10_unitMul_ms_ms,
          s10_unitDiv_j_kg_eq_m2s2,
          s10_degC_K_roundtrip,
          ⟨unitLinearRatio_refuses_degC_K.1, s10_affine_rejected_in_mul_div_pow.1⟩,
          fun _ _ _ _ h => rescaleInt_exact_zero_truncation h,
          ⟨s10_int_rescale_and_cmp_witnesses.1,
           s10_int_rescale_and_cmp_witnesses.2.2.2.2.1,
           s10_int_rescale_and_cmp_witnesses.2.2.2.2.2.2.1⟩,
          fun _ _ _ _ _ h => cmpIntUnitsLe_sound h⟩

end ZedVerify.Stage1S10UnitBaseExponentAlgebraSound
