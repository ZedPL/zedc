/-
  Wave 64 — Stage 1 CLAUDE_AUDIT S10 & C36:
  Physical Unit Dimensional-Analysis Rational Vector Space Laws, Exact Integer
  Rescaling, Commensurability Guards (S10), and Hurwitz Algebra `alg_pow`
  Operand/Exponent Soundness (C36)
  (`verify/lean/Stage1S10C36UnitAlgebraHurwitzPowSound.lean`).

  NOTE ON SCOPE (per `CLAUDE_AUDIT L1`):
  This file is a mechanized, zero-trust Lean 4.36.0 formal soundness proof
  covering two coupled Stage 1 algebraic subsystems:

  Part I — Physical Unit Dimensional-Analysis Rational Vector Space (S10):
    1. Constructive exact rational field `Q` (`num : Int`, `den : Nat`, `den > 0`)
       with equivalence `Q.equiv`, gcd reduction `Q.reduce`, checked cross-reduced
       multiplication `ratMulChecked` bounded by `SAFE_I64_LIM = 9000000000000000000`,
       full field axioms, positive multiplicative subgroup `QPos`, and integer
       exponentiation `QPos.powZ`.
    2. 8-axis SI base dimension space `DimVec` over `Q` (`m, s, kg, A, K, mol,
       rad, bit`), integer exponent lattice `IntDimVec` with injective embedding
       into `DimVec`, and mechanized proofs of all 8 rational vector space axioms
       plus root/power inversion (`(1/k) • (k • v) ≈ v`).
    3. All 16 `DIM_KIND` physical dimension kinds, canonical SI base-dimension
       map `kindBaseDim` matching `unit_add_kind_dims`, derived SI dimension
       identities (`N*m = J`, `J/s = W`, `V*A = W`, `N/m^2 = Pa`, `J/m^3 = Pa`,
       `m^3 = L`, `1/s = Hz`), unit atom catalog, unit expression AST, affine
       temperature isolation (`degC`/`degF` vs `K`), and multiplicative/quotient/
       power homomorphism laws for `siDecompose`.

  Part II — Commensurability Guards & Exact Integer Rescaling (S10):
    4. Canonical dimension groups `DimGroup` (`unknown`, `temp`, `dimensionless`,
       `si d`) and `commensurable` predicate matching `alg_unit_commensurable`:
       partial equivalence relation (reflexive on valid units, symmetric,
       transitive) and fail-closed rejection of empty/unknown units (including
       `commensurable unknown unknown = false`) and affine/non-affine mixing.
    5. Linear scale plans `unitScalePlan` (identity, inverse, composition,
       overflow-free `SAFE_I64_LIM` guarantee), constant-divisibility guard
       `isConstDiv` (`is_cdiv`), exact integer rescaling `emitIntUnitRescale`
       proving zero-truncation (`v' * den = v * num`), physical quantity
       invariance, exact round-trip invertibility, cross-multiplication integer
       comparison `emitIntUnitCmp` order preservation (without division),
       mixed `f64`/`int` rejection, and affine temperature exact round-trips.

  Part III — Hurwitz Division Algebra `alg_pow` Soundness (C36):
    6. Hurwitz algebra type tags (`__AlgCI`..`__AlgOF`), IR sign-analysis
       predicates `isKnownNegI64` and `isKnownNonnegI64` with operational
       soundness and strict mutual exclusion, and full `checkHurwitzOp`
       operand/kind/dimension/exponent soundness across all 14 Hurwitz ops.
    7. Checked integer `alg_pow` lowering (`emit_int_alg_pow_checked`),
       zero-silent-clamp theorem (negative integer exponents can NEVER reach
       `rt_shim.c`'s `n < 0 ? 0 : n` clamp), `#invalidExponent` wild-discard
       propagation (`propagate_wild_atoms`), Cayley-Dickson Gaussian integers,
       Lipschitz quaternions, and non-associative integer Octonions — including
       left/right alternativity, full Octonion power-associativity, exactness of
       `rt_shim.c` iterative binary squaring on all 3 Hurwitz algebras, norm
       multiplicativity, and rational Gaussian/Quaternion negative-exponent
       inversion laws.
    8. End-to-end S10 + C36 Master Soundness Theorem and 10 concrete adversarial
       counterexample refutations & positive witnesses (CE1–CE10).

  Aligned with:
    - `zed/selfhost/stage1_driver/static_units.zed`
    - `zed/selfhost/stage1_driver/static_units_algebra.zed`
    - `zed/selfhost/stage1_driver/lower_num_alg_check.zed`
    - `zed/selfhost/stage1_driver/lower_num_alg.zed`
    - `zed/selfhost/stage1_driver/rt_shim.c` (`op == 3: alg_pow`)
    - `zed/selfhost/stage1_driver/tests/audit_c32_c36_c41_c42_c45_s10_rtg_tests.zed`
    - `zed/selfhost/stage1_driver/tests/audit_c35_c36_recursive_ser_and_alg_pow_rtg_tests.zed`

  Zero external dependencies (pure Lean 4 `Init` only; zero Mathlib).
  Zero trust assumptions: zero `sorry`, zero `admit`, zero `axiom`, zero
  `unsafe`, zero `partial`, zero `native_decide`. Verified under
  `lean --trust=0 -DwarningAsError=true` and `leanchecker`.
-/

namespace ZedVerify.Stage1S10C36UnitAlgebraHurwitzPowSound

/-! ============================================================================
    SECTION 1: CONSTRUCTIVE EXACT RATIONAL FIELD `Q` & CHECKED SCALE ARITHMETIC
    ============================================================================ -/

/-- Exact signed 64-bit integer bounds and `SAFE_I64_LIM` from `static_units_algebra.zed`. -/
def SAFE_I64_LIM : Nat := 9000000000000000000
def I64_MAX_NAT  : Nat := 9223372036854775807

theorem safe_i64_lim_lt_i64_max : SAFE_I64_LIM < I64_MAX_NAT := by
  decide

/-- Constructive exact rational number represented as `(num : Int) / (den : Nat)`
    with strictly positive denominator `den > 0`. -/
structure Q where
  num  : Int
  den  : Nat
  hPos : 0 < den
  deriving Repr

namespace Q

/-- Exact mathematical equality of rationals via cross-multiplication. -/
def equiv (a b : Q) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

infixl:50 " ≈ " => Q.equiv

/-- Strict ordering on rationals via cross-multiplication (denominators are positive). -/
def lt (a b : Q) : Prop :=
  a.num * (b.den : Int) < b.num * (a.den : Int)

/-- Non-strict ordering on rationals via cross-multiplication. -/
def le (a b : Q) : Prop :=
  a.num * (b.den : Int) ≤ b.num * (a.den : Int)

/-- Embed an integer `z` into `Q` as `z / 1`. -/
def ofInt (z : Int) : Q :=
  ⟨z, 1, by omega⟩

/-- Embed a natural number `n` into `Q` as `n / 1`. -/
def ofNat (n : Nat) : Q :=
  ⟨(n : Int), 1, by omega⟩

def zero : Q := ofInt 0
def one  : Q := ofInt 1

/-- Construct a rational `num / den` with positive `den`. -/
def mkPos (n : Int) (d : Nat) (hd : 0 < d) : Q :=
  ⟨n, d, hd⟩

/-- Rational addition. -/
def add (a b : Q) : Q :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.hPos b.hPos⟩

/-- Rational negation. -/
def neg (a : Q) : Q :=
  ⟨-a.num, a.den, a.hPos⟩

/-- Rational subtraction. -/
def sub (a b : Q) : Q :=
  add a (neg b)

/-- Rational multiplication. -/
def mul (a b : Q) : Q :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.hPos b.hPos⟩

/-- Rational reciprocal (totalized: returns `0` when `a.num = 0`, exact inverse when `a.num ≠ 0`). -/
def inv (a : Q) : Q :=
  if h : a.num > 0 then
    ⟨(a.den : Int), a.num.toNat, by omega⟩
  else if h2 : a.num < 0 then
    ⟨-(a.den : Int), (-a.num).toNat, by omega⟩
  else
    zero

/-- Rational division. -/
def div (a b : Q) : Q :=
  mul a (inv b)

/-- Exact GCD reduction of a rational number. -/
def reduce (a : Q) : Q :=
  let g := Nat.gcd a.num.natAbs a.den
  if hg : 0 < g then
    ⟨a.num / (g : Int), a.den / g, by
      have hdvd : g ∣ a.den := Nat.gcd_dvd_right a.num.natAbs a.den
      have hle : g ≤ a.den := Nat.le_of_dvd a.hPos hdvd
      exact Nat.div_pos hle hg⟩
  else
    a

theorem den_int_pos (a : Q) : (0 : Int) < (a.den : Int) := by
  exact Int.natCast_pos.mpr a.hPos

theorem den_int_ne_zero (a : Q) : (a.den : Int) ≠ 0 := by
  have := den_int_pos a
  omega

theorem equiv_refl (a : Q) : a ≈ a := rfl

theorem equiv_symm {a b : Q} (h : a ≈ b) : b ≈ a := h.symm

theorem equiv_trans {a b c : Q} (hab : a ≈ b) (hbc : b ≈ c) : a ≈ c := by
  unfold equiv at *
  have hb : (b.den : Int) ≠ 0 := den_int_ne_zero b
  have h1 : a.num * (c.den : Int) * (b.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by
    calc
      a.num * (c.den : Int) * (b.den : Int)
          = (a.num * (b.den : Int)) * (c.den : Int) := by
            rw [Int.mul_right_comm]
      _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [hab]
      _ = (b.num * (c.den : Int)) * (a.den : Int) := by
            rw [Int.mul_right_comm]
      _ = (c.num * (b.den : Int)) * (a.den : Int) := by rw [hbc]
      _ = c.num * (a.den : Int) * (b.den : Int) := by
            rw [Int.mul_right_comm]
  exact Int.eq_of_mul_eq_mul_right hb h1

theorem equiv_zero_iff (a : Q) : a ≈ zero ↔ a.num = 0 := by
  unfold equiv zero ofInt
  simp

theorem ofInt_inj {x y : Int} (h : ofInt x ≈ ofInt y) : x = y := by
  unfold equiv ofInt at h
  simpa using h

theorem ofInt_add (x y : Int) : add (ofInt x) (ofInt y) ≈ ofInt (x + y) := by
  unfold equiv add ofInt
  simp

theorem ofInt_mul (x y : Int) : mul (ofInt x) (ofInt y) ≈ ofInt (x * y) := by
  unfold equiv mul ofInt
  simp

theorem ofInt_neg (x : Int) : neg (ofInt x) ≈ ofInt (-x) := by
  unfold equiv neg ofInt
  simp

theorem add_congr {a1 a2 b1 b2 : Q} (ha : a1 ≈ a2) (hb : b1 ≈ b2) :
    add a1 b1 ≈ add a2 b2 := by
  unfold equiv add at *
  simp only [Int.natCast_mul]
  calc
    (a1.num * ↑b1.den + b1.num * ↑a1.den) * (↑a2.den * ↑b2.den)
        = (a1.num * ↑a2.den) * (↑b1.den * ↑b2.den) + (b1.num * ↑b2.den) * (↑a1.den * ↑a2.den) := by
          rw [Int.add_mul]
          have t1 : a1.num * ↑b1.den * (↑a2.den * ↑b2.den) = a1.num * ↑a2.den * (↑b1.den * ↑b2.den) := by
            rw [Int.mul_assoc, Int.mul_left_comm (↑b1.den), ← Int.mul_assoc]
          have t2 : b1.num * ↑a1.den * (↑a2.den * ↑b2.den) = b1.num * ↑b2.den * (↑a1.den * ↑a2.den) := by
            rw [Int.mul_assoc, Int.mul_comm (↑a2.den) (↑b2.den), Int.mul_left_comm (↑a1.den), ← Int.mul_assoc]
          rw [t1, t2]
    _ = (a2.num * ↑a1.den) * (↑b1.den * ↑b2.den) + (b2.num * ↑b1.den) * (↑a1.den * ↑a2.den) := by
          rw [ha, hb]
    _ = (a2.num * ↑b2.den + b2.num * ↑a2.den) * (↑a1.den * ↑b1.den) := by
          rw [Int.add_mul]
          have t1 : a2.num * ↑a1.den * (↑b1.den * ↑b2.den) = a2.num * ↑b2.den * (↑a1.den * ↑b1.den) := by
            rw [Int.mul_assoc, Int.mul_comm (↑b1.den) (↑b2.den), Int.mul_left_comm (↑a1.den), ← Int.mul_assoc]
          have t2 : b2.num * ↑b1.den * (↑a1.den * ↑a2.den) = b2.num * ↑a2.den * (↑a1.den * ↑b1.den) := by
            rw [Int.mul_assoc, Int.mul_comm (↑a1.den) (↑a2.den), Int.mul_left_comm (↑b1.den),
                Int.mul_comm (↑b1.den) (↑a1.den), ← Int.mul_assoc]
          rw [t1, t2]

theorem neg_congr {a b : Q} (h : a ≈ b) : neg a ≈ neg b := by
  unfold equiv neg at *
  simp only [Int.neg_mul]
  rw [h]

theorem sub_congr {a1 a2 b1 b2 : Q} (ha : a1 ≈ a2) (hb : b1 ≈ b2) :
    sub a1 b1 ≈ sub a2 b2 :=
  add_congr ha (neg_congr hb)

theorem mul_congr {a1 a2 b1 b2 : Q} (ha : a1 ≈ a2) (hb : b1 ≈ b2) :
    mul a1 b1 ≈ mul a2 b2 := by
  unfold equiv mul at *
  simp only [Int.natCast_mul]
  calc
    a1.num * b1.num * (↑a2.den * ↑b2.den)
        = (a1.num * ↑a2.den) * (b1.num * ↑b2.den) := by
          rw [Int.mul_assoc, Int.mul_left_comm b1.num, ← Int.mul_assoc]
    _ = (a2.num * ↑a1.den) * (b2.num * ↑b1.den) := by rw [ha, hb]
    _ = a2.num * b2.num * (↑a1.den * ↑b1.den) := by
          rw [Int.mul_assoc, Int.mul_left_comm (↑a1.den), ← Int.mul_assoc]

/-! ### Field Axioms for `Q` -/

theorem add_comm (a b : Q) : add a b ≈ add b a := by
  unfold equiv add
  simp only [Int.natCast_mul]
  rw [Int.add_comm (a.num * ↑b.den), Int.mul_comm (↑a.den) (↑b.den)]

theorem add_assoc (a b c : Q) : add (add a b) c ≈ add a (add b c) := by
  unfold equiv add
  simp only [Int.natCast_mul]
  have hL : (a.num * ↑b.den + b.num * ↑a.den) * ↑c.den + c.num * (↑a.den * ↑b.den) =
      a.num * (↑b.den * ↑c.den) + (b.num * ↑c.den + c.num * ↑b.den) * ↑a.den := by
    rw [Int.add_mul, Int.add_mul, Int.mul_assoc a.num, Int.mul_right_comm b.num (↑a.den) (↑c.den),
        Int.mul_comm (↑a.den) (↑b.den), ← Int.mul_assoc c.num, Int.add_assoc]
  rw [hL, Int.mul_assoc (↑a.den) (↑b.den) (↑c.den)]

theorem add_zero (a : Q) : add a zero ≈ a := by
  unfold equiv add zero ofInt
  simp

theorem zero_add (a : Q) : add zero a ≈ a :=
  equiv_trans (add_comm zero a) (add_zero a)

theorem add_neg (a : Q) : add a (neg a) ≈ zero := by
  unfold equiv add neg zero ofInt
  simp only [Int.neg_mul, Int.zero_mul]
  omega

theorem neg_add (a : Q) : add (neg a) a ≈ zero :=
  equiv_trans (add_comm (neg a) a) (add_neg a)

theorem neg_neg (a : Q) : neg (neg a) ≈ a := by
  unfold equiv neg
  simp

theorem neg_add_rev (a b : Q) : neg (add a b) ≈ add (neg a) (neg b) := by
  unfold equiv neg add
  simp [Int.neg_add, Int.neg_mul]

theorem mul_comm (a b : Q) : mul a b ≈ mul b a := by
  unfold equiv mul
  simp only [Int.natCast_mul]
  rw [Int.mul_comm a.num b.num, Int.mul_comm (↑a.den) (↑b.den)]

theorem mul_assoc (a b c : Q) : mul (mul a b) c ≈ mul a (mul b c) := by
  unfold equiv mul
  simp only [Int.natCast_mul]
  rw [Int.mul_assoc a.num b.num c.num, Int.mul_assoc (↑a.den) (↑b.den) (↑c.den)]

theorem mul_one (a : Q) : mul a one ≈ a := by
  unfold equiv mul one ofInt
  simp

theorem one_mul (a : Q) : mul one a ≈ a :=
  equiv_trans (mul_comm one a) (mul_one a)

theorem mul_zero (a : Q) : mul a zero ≈ zero := by
  unfold equiv mul zero ofInt
  simp

theorem zero_mul (a : Q) : mul zero a ≈ zero :=
  equiv_trans (mul_comm zero a) (mul_zero a)

theorem left_distrib (a b c : Q) : mul a (add b c) ≈ add (mul a b) (mul a c) := by
  unfold equiv mul add
  simp only [Int.natCast_mul]
  have h1 : a.num * (b.num * ↑c.den + c.num * ↑b.den) * (↑a.den * ↑b.den * (↑a.den * ↑c.den)) =
      (a.num * b.num * (↑a.den * ↑c.den) + a.num * c.num * (↑a.den * ↑b.den)) *
      (↑a.den * (↑b.den * ↑c.den)) := by
    rw [Int.mul_add, Int.add_mul, Int.add_mul]
    congr 1
    · -- a.num * (b.num * c.den) * (a.den * b.den * (a.den * c.den))
      -- = a.num * b.num * (a.den * c.den) * (a.den * (b.den * c.den))
      have lhs_eq : a.num * (b.num * ↑c.den) * (↑a.den * ↑b.den * (↑a.den * ↑c.den)) =
          a.num * b.num * (↑a.den * ↑c.den) * (↑a.den * ↑b.den * ↑c.den) := by
        rw [← Int.mul_assoc a.num b.num (↑c.den)]
        rw [Int.mul_assoc (a.num * b.num) (↑c.den)]
        rw [Int.mul_comm (↑c.den) (↑a.den * ↑b.den * (↑a.den * ↑c.den))]
        rw [Int.mul_assoc (↑a.den * ↑b.den) (↑a.den * ↑c.den) (↑c.den)]
        rw [Int.mul_left_comm (↑a.den * ↑b.den) (↑a.den * ↑c.den) (↑c.den)]
        rw [← Int.mul_assoc (a.num * b.num) (↑a.den * ↑c.den)]
      rw [lhs_eq, Int.mul_assoc (↑a.den) (↑b.den) (↑c.den)]
    · have lhs_eq : a.num * (c.num * ↑b.den) * (↑a.den * ↑b.den * (↑a.den * ↑c.den)) =
          a.num * c.num * (↑a.den * ↑b.den) * (↑a.den * ↑c.den * ↑b.den) := by
        rw [← Int.mul_assoc a.num c.num (↑b.den)]
        rw [Int.mul_assoc (a.num * c.num) (↑b.den)]
        rw [Int.mul_comm (↑b.den) (↑a.den * ↑b.den * (↑a.den * ↑c.den))]
        rw [Int.mul_assoc (↑a.den * ↑b.den) (↑a.den * ↑c.den) (↑b.den)]
        rw [← Int.mul_assoc (a.num * c.num) (↑a.den * ↑b.den)]
      rw [lhs_eq, Int.mul_assoc (↑a.den) (↑c.den) (↑b.den), Int.mul_comm (↑c.den) (↑b.den)]
  exact h1

theorem right_distrib (a b c : Q) : mul (add a b) c ≈ add (mul a c) (mul b c) := by
  have h1 := mul_comm (add a b) c
  have h2 := left_distrib c a b
  have h3 := add_congr (mul_comm c a) (mul_comm c b)
  exact equiv_trans h1 (equiv_trans h2 h3)

theorem mul_inv_cancel (a : Q) (hne : a.num ≠ 0) : mul a (inv a) ≈ one := by
  unfold inv
  split
  · next hpos =>
    unfold equiv mul one ofInt
    have htn : ((a.num.toNat : Nat) : Int) = a.num := by omega
    simp [htn, Int.mul_comm]
  · next hnpos =>
    split
    · next hneg =>
      unfold equiv mul one ofInt
      have htn : (((-a.num).toNat : Nat) : Int) = -a.num := by omega
      simp [htn, Int.mul_neg, Int.mul_comm]
    · next hnneg =>
      omega

theorem inv_mul_cancel (a : Q) (hne : a.num ≠ 0) : mul (inv a) a ≈ one :=
  equiv_trans (mul_comm (inv a) a) (mul_inv_cancel a hne)

theorem neg_one_mul (a : Q) : mul (neg one) a ≈ neg a := by
  unfold equiv mul neg one ofInt
  simp

theorem reduce_equiv (a : Q) : reduce a ≈ a := by
  unfold reduce
  dsimp only
  split
  · next hg =>
    unfold equiv
    let g := Nat.gcd a.num.natAbs a.den
    have hd1 : g ∣ a.num.natAbs := Nat.gcd_dvd_left a.num.natAbs a.den
    have hd2 : g ∣ a.den := Nat.gcd_dvd_right a.num.natAbs a.den
    have hd1i : (g : Int) ∣ a.num := Int.ofNat_dvd_left.mpr hd1
    have hmul1 : a.num / (g : Int) * (g : Int) = a.num := Int.ediv_mul_cancel hd1i
    have hmul2 : a.den / g * g = a.den := Nat.div_mul_cancel hd2
    have hmul2i : ((a.den / g : Nat) : Int) * (g : Int) = (a.den : Int) := by
      rw [← Int.natCast_mul, hmul2]
    have hgne : (g : Int) ≠ 0 := by omega
    have hcalc : (a.num / (g : Int)) * (a.den : Int) * (g : Int) =
        a.num * ((a.den / g : Nat) : Int) * (g : Int) := by
      calc
        (a.num / ↑g) * ↑a.den * ↑g
            = (a.num / ↑g * ↑g) * ↑a.den := by rw [Int.mul_right_comm]
        _ = a.num * ↑a.den := by rw [hmul1]
        _ = a.num * (↑(a.den / g) * ↑g) := by rw [← hmul2i]
        _ = a.num * ↑(a.den / g) * ↑g := by rw [← Int.mul_assoc]
    exact Int.eq_of_mul_eq_mul_right hgne hcalc
  · exact equiv_refl a

end Q

/-! ### Checked Positive Rational Scale Factors (`rat_mul_checked` in `static_units_algebra.zed`) -/

/-- Positive rational scale factor `(num / den)` with `num > 0 ∧ den > 0`. -/
structure QPos where
  num  : Nat
  den  : Nat
  hNum : 0 < num
  hDen : 0 < den
  deriving DecidableEq, Repr

namespace QPos

def toQ (p : QPos) : Q :=
  ⟨(p.num : Int), p.den, p.hDen⟩

def one : QPos := ⟨1, 1, by omega, by omega⟩

def mul (a b : QPos) : QPos :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.hNum b.hNum, Nat.mul_pos a.hDen b.hDen⟩

def inv (a : QPos) : QPos :=
  ⟨a.den, a.num, a.hDen, a.hNum⟩

def div (a b : QPos) : QPos :=
  mul a (inv b)

def powNat (a : QPos) : Nat → QPos
  | 0 => one
  | n + 1 => mul a (powNat a n)

def powZ (a : QPos) (e : Int) : QPos :=
  if e ≥ 0 then powNat a e.toNat else powNat (inv a) (-e).toNat

theorem toQ_mul (a b : QPos) : (mul a b).toQ ≈ Q.mul a.toQ b.toQ := by
  unfold Q.equiv mul toQ Q.mul
  simp

theorem toQ_inv (a : QPos) : (inv a).toQ ≈ Q.inv a.toQ := by
  unfold inv toQ Q.inv
  have hpos : (0 : Int) < (a.num : Int) := Int.natCast_pos.mpr a.hNum
  simp only [gt_iff_lt, hpos, ↓reduceDIte, Int.toNat_natCast, Q.equiv]

theorem mul_inv_equiv (a : QPos) : (mul a (inv a)).toQ ≈ Q.one := by
  unfold Q.equiv mul inv toQ Q.one Q.ofInt
  simp [Nat.mul_comm]

theorem inv_inv (a : QPos) : inv (inv a) = a := by
  cases a
  rfl

theorem powNat_add (a : QPos) (m n : Nat) :
    (powNat a (m + n)).toQ ≈ Q.mul (powNat a m).toQ (powNat a n).toQ := by
  induction m with
  | zero =>
    simp only [Nat.zero_add, powNat]
    exact Q.equiv_symm (Q.one_mul (powNat a n).toQ)
  | succ m ih =>
    have hstep : m + 1 + n = (m + n) + 1 := by omega
    rw [hstep]
    simp only [powNat]
    have h1 := toQ_mul a (powNat a (m + n))
    have h2 := Q.mul_congr (Q.equiv_refl a.toQ) ih
    have h3 := Q.equiv_symm (Q.mul_assoc a.toQ (powNat a m).toQ (powNat a n).toQ)
    have h4 := Q.mul_congr (Q.equiv_symm (toQ_mul a (powNat a m))) (Q.equiv_refl (powNat a n).toQ)
    exact Q.equiv_trans h1 (Q.equiv_trans h2 (Q.equiv_trans h3 h4))

theorem powNat_inv_mul_cancel (a : QPos) (n : Nat) :
    Q.mul (powNat a n).toQ (powNat (inv a) n).toQ ≈ Q.one := by
  induction n with
  | zero =>
    simp only [powNat, one, toQ, Q.mul, Q.one, Q.ofInt, Q.equiv]
    simp
  | succ n ih =>
    simp only [powNat]
    have h1 := Q.mul_congr (toQ_mul a (powNat a n)) (toQ_mul (inv a) (powNat (inv a) n))
    have h2 : Q.mul (Q.mul a.toQ (powNat a n).toQ) (Q.mul (inv a).toQ (powNat (inv a) n).toQ) ≈
        Q.mul (Q.mul a.toQ (inv a).toQ) (Q.mul (powNat a n).toQ (powNat (inv a) n).toQ) := by
      have ha := Q.mul_assoc a.toQ (powNat a n).toQ (Q.mul (inv a).toQ (powNat (inv a) n).toQ)
      have hb := Q.mul_congr (Q.equiv_refl a.toQ)
        (Q.equiv_trans (Q.equiv_symm (Q.mul_assoc (powNat a n).toQ (inv a).toQ (powNat (inv a) n).toQ))
          (Q.equiv_trans (Q.mul_congr (Q.mul_comm (powNat a n).toQ (inv a).toQ) (Q.equiv_refl _))
            (Q.mul_assoc (inv a).toQ (powNat a n).toQ (powNat (inv a) n).toQ)))
      have hc := Q.equiv_symm (Q.mul_assoc a.toQ (inv a).toQ (Q.mul (powNat a n).toQ (powNat (inv a) n).toQ))
      exact Q.equiv_trans ha (Q.equiv_trans hb hc)
    have h3 : Q.mul a.toQ (inv a).toQ ≈ Q.one :=
      Q.equiv_trans (Q.equiv_symm (toQ_mul a (inv a))) (mul_inv_equiv a)
    have h4 := Q.mul_congr h3 ih
    exact Q.equiv_trans h1 (Q.equiv_trans h2 (Q.equiv_trans h4 (Q.mul_one Q.one)))

/-- Exact model of `rat_mul_checked` in `static_units_algebra.zed`:
    cross-reduces `(n1 / d1) * (n2 / d2)` by `g1 = gcd(n1, d2)` and `g2 = gcd(n2, d1)`
    and rejects if either resulting product exceeds `SAFE_I64_LIM`. -/
def ratMulChecked (x y : QPos) : Option QPos :=
  let g1 := Nat.gcd x.num y.den
  let g2 := Nat.gcd y.num x.den
  let a := x.num / g1
  let b := y.num / g2
  let c := x.den / g2
  let d := y.den / g1
  if a > SAFE_I64_LIM / b || c > SAFE_I64_LIM / d then
    none
  else
    have ha : 0 < a := Nat.div_pos (Nat.le_of_dvd x.hNum (Nat.gcd_dvd_left _ _))
      (Nat.gcd_pos_of_pos_left _ x.hNum)
    have hb : 0 < b := Nat.div_pos (Nat.le_of_dvd y.hNum (Nat.gcd_dvd_left _ _))
      (Nat.gcd_pos_of_pos_left _ y.hNum)
    have hc : 0 < c := Nat.div_pos (Nat.le_of_dvd x.hDen (Nat.gcd_dvd_right _ _))
      (Nat.gcd_pos_of_pos_right _ x.hDen)
    have hd : 0 < d := Nat.div_pos (Nat.le_of_dvd y.hDen (Nat.gcd_dvd_right _ _))
      (Nat.gcd_pos_of_pos_right _ y.hDen)
    some ⟨a * b, c * d, Nat.mul_pos ha hb, Nat.mul_pos hc hd⟩

/-- `ratMulChecked` preserves the exact rational product whenever it succeeds. -/
theorem ratMulChecked_exact (x y r : QPos) (h : ratMulChecked x y = some r) :
    r.toQ ≈ Q.mul x.toQ y.toQ := by
  unfold ratMulChecked at h
  dsimp only at h
  split at h
  · cases h
  · injection h with hr
    subst hr
    unfold Q.equiv toQ Q.mul
    simp only [Int.natCast_mul]
    let g1 := Nat.gcd x.num y.den
    let g2 := Nat.gcd y.num x.den
    have hg1_pos : 0 < g1 := Nat.gcd_pos_of_pos_left _ x.hNum
    have hg2_pos : 0 < g2 := Nat.gcd_pos_of_pos_left _ y.hNum
    have hxn : x.num / g1 * g1 = x.num := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
    have hyd : y.den / g1 * g1 = y.den := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
    have hyn : y.num / g2 * g2 = y.num := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
    have hxd : x.den / g2 * g2 = x.den := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
    have hnat : (x.num / g1 * (y.num / g2)) * (x.den * y.den) =
        (x.num * y.num) * (x.den / g2 * (y.den / g1)) := by
      have hg12 : 0 < g1 * g2 := Nat.mul_pos hg1_pos hg2_pos
      have hL : (x.num / g1 * (y.num / g2)) * (x.den * y.den) * (g1 * g2) =
          (x.num * y.num) * (x.den * y.den) := by
        calc
          (x.num / g1 * (y.num / g2)) * (x.den * y.den) * (g1 * g2)
              = (x.num / g1 * g1) * (y.num / g2 * g2) * (x.den * y.den) := by
                simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
          _ = (x.num * y.num) * (x.den * y.den) := by rw [hxn, hyn]
      have hR : (x.num * y.num) * (x.den / g2 * (y.den / g1)) * (g1 * g2) =
          (x.num * y.num) * (x.den * y.den) := by
        calc
          (x.num * y.num) * (x.den / g2 * (y.den / g1)) * (g1 * g2)
              = (x.num * y.num) * ((x.den / g2 * g2) * (y.den / g1 * g1)) := by
                simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
          _ = (x.num * y.num) * (x.den * y.den) := by rw [hxd, hyd]
      exact Nat.eq_of_mul_eq_mul_right hg12 (hL.trans hR.symm)
    have hcast : (((x.num / g1 * (y.num / g2)) * (x.den * y.den) : Nat) : Int) =
        (((x.num * y.num) * (x.den / g2 * (y.den / g1)) : Nat) : Int) :=
      congrArg (fun n : Nat => (n : Int)) hnat
    simpa only [Int.natCast_mul] using hcast

/-- Overflow-freedom of `ratMulChecked`: both numerator and denominator stay within
    `SAFE_I64_LIM < I64_MAX_NAT`. -/
theorem ratMulChecked_bounded (x y r : QPos) (h : ratMulChecked x y = some r) :
    r.num ≤ SAFE_I64_LIM ∧ r.den ≤ SAFE_I64_LIM ∧
    r.num < I64_MAX_NAT ∧ r.den < I64_MAX_NAT := by
  unfold ratMulChecked at h
  dsimp only at h
  split at h
  · cases h
  · next hnot =>
    injection h with hr
    subst hr
    have hle1 : x.num / Nat.gcd x.num y.den ≤ SAFE_I64_LIM / (y.num / Nat.gcd y.num x.den) := by
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hnot
      omega
    have hle2 : x.den / Nat.gcd y.num x.den ≤ SAFE_I64_LIM / (y.den / Nat.gcd x.num y.den) := by
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hnot
      omega
    have hb_pos : 0 < y.num / Nat.gcd y.num x.den :=
      Nat.div_pos (Nat.le_of_dvd y.hNum (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_left _ y.hNum)
    have hd_pos : 0 < y.den / Nat.gcd x.num y.den :=
      Nat.div_pos (Nat.le_of_dvd y.hDen (Nat.gcd_dvd_right _ _)) (Nat.gcd_pos_of_pos_left _ x.hNum)
    have hnum_le : (x.num / Nat.gcd x.num y.den) * (y.num / Nat.gcd y.num x.den) ≤ SAFE_I64_LIM := by
      calc
        (x.num / Nat.gcd x.num y.den) * (y.num / Nat.gcd y.num x.den)
            ≤ (SAFE_I64_LIM / (y.num / Nat.gcd y.num x.den)) * (y.num / Nat.gcd y.num x.den) :=
          Nat.mul_le_mul_right _ hle1
        _ ≤ SAFE_I64_LIM := by
          rw [Nat.mul_comm]
          exact Nat.mul_div_le SAFE_I64_LIM (y.num / Nat.gcd y.num x.den)
    have hden_le : (x.den / Nat.gcd y.num x.den) * (y.den / Nat.gcd x.num y.den) ≤ SAFE_I64_LIM := by
      calc
        (x.den / Nat.gcd y.num x.den) * (y.den / Nat.gcd x.num y.den)
            ≤ (SAFE_I64_LIM / (y.den / Nat.gcd x.num y.den)) * (y.den / Nat.gcd x.num y.den) :=
          Nat.mul_le_mul_right _ hle2
        _ ≤ SAFE_I64_LIM := by
          rw [Nat.mul_comm]
          exact Nat.mul_div_le SAFE_I64_LIM (y.den / Nat.gcd x.num y.den)
    have hlt := safe_i64_lim_lt_i64_max
    exact ⟨hnum_le, hden_le, Nat.lt_of_le_of_lt hnum_le hlt, Nat.lt_of_le_of_lt hden_le hlt⟩

end QPos

/-! ============================================================================
    SECTION 2: 8-AXIS SI BASE DIMENSION SPACE AS A RATIONAL VECTOR SPACE (S10)
    ============================================================================ -/

/-- The 8 canonical SI base dimension axes used in `static_units.zed`:
    length (`m`), time (`s`), mass (`kg`), current (`A`), temperature (`K`),
    amount (`mol`), plane angle (`rad`), and information (`bit`). -/
inductive BaseAxis where
  | m | s | kg | A | K | mol | rad | bit
  deriving DecidableEq, Repr

/-- 8-dimensional rational dimension vector (`DimVec ≅ Q⁸`) supporting integer
    and fractional/rational dimensional analysis (e.g. `m^(1/2)` for `sqrt`). -/
structure DimVec where
  eM   : Q   -- length (m)
  eS   : Q   -- time (s)
  eKg  : Q   -- mass (kg)
  eA   : Q   -- electric current (A)
  eK   : Q   -- thermodynamic temperature (K)
  eMol : Q   -- amount of substance (mol)
  eRad : Q   -- plane angle (rad)
  eBit : Q   -- information (bit)
  deriving Repr

namespace DimVec

def equiv (u v : DimVec) : Prop :=
  u.eM ≈ v.eM ∧ u.eS ≈ v.eS ∧ u.eKg ≈ v.eKg ∧ u.eA ≈ v.eA ∧
  u.eK ≈ v.eK ∧ u.eMol ≈ v.eMol ∧ u.eRad ≈ v.eRad ∧ u.eBit ≈ v.eBit

infixl:50 " ≈ᵥ " => DimVec.equiv

def zero : DimVec :=
  ⟨Q.zero, Q.zero, Q.zero, Q.zero, Q.zero, Q.zero, Q.zero, Q.zero⟩

def add (u v : DimVec) : DimVec :=
  ⟨Q.add u.eM v.eM, Q.add u.eS v.eS, Q.add u.eKg v.eKg, Q.add u.eA v.eA,
   Q.add u.eK v.eK, Q.add u.eMol v.eMol, Q.add u.eRad v.eRad, Q.add u.eBit v.eBit⟩

def neg (u : DimVec) : DimVec :=
  ⟨Q.neg u.eM, Q.neg u.eS, Q.neg u.eKg, Q.neg u.eA,
   Q.neg u.eK, Q.neg u.eMol, Q.neg u.eRad, Q.neg u.eBit⟩

def sub (u v : DimVec) : DimVec :=
  add u (neg v)

def smul (c : Q) (u : DimVec) : DimVec :=
  ⟨Q.mul c u.eM, Q.mul c u.eS, Q.mul c u.eKg, Q.mul c u.eA,
   Q.mul c u.eK, Q.mul c u.eMol, Q.mul c u.eRad, Q.mul c u.eBit⟩

def basis (ax : BaseAxis) : DimVec :=
  match ax with
  | .m   => ⟨Q.one,  Q.zero, Q.zero, Q.zero, Q.zero, Q.zero, Q.zero, Q.zero⟩
  | .s   => ⟨Q.zero, Q.one,  Q.zero, Q.zero, Q.zero, Q.zero, Q.zero, Q.zero⟩
  | .kg  => ⟨Q.zero, Q.zero, Q.one,  Q.zero, Q.zero, Q.zero, Q.zero, Q.zero⟩
  | .A   => ⟨Q.zero, Q.zero, Q.zero, Q.one,  Q.zero, Q.zero, Q.zero, Q.zero⟩
  | .K   => ⟨Q.zero, Q.zero, Q.zero, Q.zero, Q.one,  Q.zero, Q.zero, Q.zero⟩
  | .mol => ⟨Q.zero, Q.zero, Q.zero, Q.zero, Q.zero, Q.one,  Q.zero, Q.zero⟩
  | .rad => ⟨Q.zero, Q.zero, Q.zero, Q.zero, Q.zero, Q.zero, Q.one,  Q.zero⟩
  | .bit => ⟨Q.zero, Q.zero, Q.zero, Q.zero, Q.zero, Q.zero, Q.zero, Q.one⟩

theorem equiv_refl (u : DimVec) : u ≈ᵥ u :=
  ⟨Q.equiv_refl _, Q.equiv_refl _, Q.equiv_refl _, Q.equiv_refl _,
   Q.equiv_refl _, Q.equiv_refl _, Q.equiv_refl _, Q.equiv_refl _⟩

theorem equiv_symm {u v : DimVec} (h : u ≈ᵥ v) : v ≈ᵥ u :=
  ⟨Q.equiv_symm h.1, Q.equiv_symm h.2.1, Q.equiv_symm h.2.2.1, Q.equiv_symm h.2.2.2.1,
   Q.equiv_symm h.2.2.2.2.1, Q.equiv_symm h.2.2.2.2.2.1,
   Q.equiv_symm h.2.2.2.2.2.2.1, Q.equiv_symm h.2.2.2.2.2.2.2⟩

theorem equiv_trans {u v w : DimVec} (h1 : u ≈ᵥ v) (h2 : v ≈ᵥ w) : u ≈ᵥ w :=
  ⟨Q.equiv_trans h1.1 h2.1,
   Q.equiv_trans h1.2.1 h2.2.1,
   Q.equiv_trans h1.2.2.1 h2.2.2.1,
   Q.equiv_trans h1.2.2.2.1 h2.2.2.2.1,
   Q.equiv_trans h1.2.2.2.2.1 h2.2.2.2.2.1,
   Q.equiv_trans h1.2.2.2.2.2.1 h2.2.2.2.2.2.1,
   Q.equiv_trans h1.2.2.2.2.2.2.1 h2.2.2.2.2.2.2.1,
   Q.equiv_trans h1.2.2.2.2.2.2.2 h2.2.2.2.2.2.2.2⟩

theorem add_congr {u1 u2 v1 v2 : DimVec} (hu : u1 ≈ᵥ u2) (hv : v1 ≈ᵥ v2) :
    add u1 v1 ≈ᵥ add u2 v2 :=
  ⟨Q.add_congr hu.1 hv.1,
   Q.add_congr hu.2.1 hv.2.1,
   Q.add_congr hu.2.2.1 hv.2.2.1,
   Q.add_congr hu.2.2.2.1 hv.2.2.2.1,
   Q.add_congr hu.2.2.2.2.1 hv.2.2.2.2.1,
   Q.add_congr hu.2.2.2.2.2.1 hv.2.2.2.2.2.1,
   Q.add_congr hu.2.2.2.2.2.2.1 hv.2.2.2.2.2.2.1,
   Q.add_congr hu.2.2.2.2.2.2.2 hv.2.2.2.2.2.2.2⟩

theorem neg_congr {u v : DimVec} (h : u ≈ᵥ v) : neg u ≈ᵥ neg v :=
  ⟨Q.neg_congr h.1, Q.neg_congr h.2.1, Q.neg_congr h.2.2.1, Q.neg_congr h.2.2.2.1,
   Q.neg_congr h.2.2.2.2.1, Q.neg_congr h.2.2.2.2.2.1,
   Q.neg_congr h.2.2.2.2.2.2.1, Q.neg_congr h.2.2.2.2.2.2.2⟩

theorem smul_congr {c1 c2 : Q} {u1 u2 : DimVec} (hc : c1 ≈ c2) (hu : u1 ≈ᵥ u2) :
    smul c1 u1 ≈ᵥ smul c2 u2 :=
  ⟨Q.mul_congr hc hu.1, Q.mul_congr hc hu.2.1, Q.mul_congr hc hu.2.2.1,
   Q.mul_congr hc hu.2.2.2.1, Q.mul_congr hc hu.2.2.2.2.1,
   Q.mul_congr hc hu.2.2.2.2.2.1, Q.mul_congr hc hu.2.2.2.2.2.2.1,
   Q.mul_congr hc hu.2.2.2.2.2.2.2⟩

/-! ### All 8 Rational Vector Space Axioms for `DimVec` over `Q` -/

/-- Axiom 1: Vector addition associativity (`(u * v) * w = u * (v * w)` in unit multiplication). -/
theorem vadd_assoc (u v w : DimVec) : add (add u v) w ≈ᵥ add u (add v w) :=
  ⟨Q.add_assoc _ _ _, Q.add_assoc _ _ _, Q.add_assoc _ _ _, Q.add_assoc _ _ _,
   Q.add_assoc _ _ _, Q.add_assoc _ _ _, Q.add_assoc _ _ _, Q.add_assoc _ _ _⟩

/-- Axiom 2: Vector addition commutativity (`u * v = v * u` in unit multiplication). -/
theorem vadd_comm (u v : DimVec) : add u v ≈ᵥ add v u :=
  ⟨Q.add_comm _ _, Q.add_comm _ _, Q.add_comm _ _, Q.add_comm _ _,
   Q.add_comm _ _, Q.add_comm _ _, Q.add_comm _ _, Q.add_comm _ _⟩

/-- Axiom 3: Additive identity (`dimensionless` is the identity of unit multiplication). -/
theorem vadd_zero (u : DimVec) : add u zero ≈ᵥ u :=
  ⟨Q.add_zero _, Q.add_zero _, Q.add_zero _, Q.add_zero _,
   Q.add_zero _, Q.add_zero _, Q.add_zero _, Q.add_zero _⟩

theorem zero_vadd (u : DimVec) : add zero u ≈ᵥ u :=
  equiv_trans (vadd_comm zero u) (vadd_zero u)

/-- Axiom 4: Additive inverse (`u / u = dimensionless`). -/
theorem vadd_neg (u : DimVec) : add u (neg u) ≈ᵥ zero :=
  ⟨Q.add_neg _, Q.add_neg _, Q.add_neg _, Q.add_neg _,
   Q.add_neg _, Q.add_neg _, Q.add_neg _, Q.add_neg _⟩

theorem neg_vadd (u : DimVec) : add (neg u) u ≈ᵥ zero :=
  equiv_trans (vadd_comm (neg u) u) (vadd_neg u)

/-- Axiom 5: Scalar multiplication associativity (`(u^b)^a = u^(a*b)`). -/
theorem smul_assoc (a b : Q) (u : DimVec) : smul (Q.mul a b) u ≈ᵥ smul a (smul b u) :=
  ⟨Q.mul_assoc _ _ _, Q.mul_assoc _ _ _, Q.mul_assoc _ _ _, Q.mul_assoc _ _ _,
   Q.mul_assoc _ _ _, Q.mul_assoc _ _ _, Q.mul_assoc _ _ _, Q.mul_assoc _ _ _⟩

/-- Axiom 6: Scalar multiplicative identity (`u^1 = u`). -/
theorem one_smul (u : DimVec) : smul Q.one u ≈ᵥ u :=
  ⟨Q.one_mul _, Q.one_mul _, Q.one_mul _, Q.one_mul _,
   Q.one_mul _, Q.one_mul _, Q.one_mul _, Q.one_mul _⟩

/-- Axiom 7: Scalar distributivity over vector addition (`(u * v)^a = u^a * v^a`). -/
theorem smul_vadd (a : Q) (u v : DimVec) : smul a (add u v) ≈ᵥ add (smul a u) (smul a v) :=
  ⟨Q.left_distrib _ _ _, Q.left_distrib _ _ _, Q.left_distrib _ _ _, Q.left_distrib _ _ _,
   Q.left_distrib _ _ _, Q.left_distrib _ _ _, Q.left_distrib _ _ _, Q.left_distrib _ _ _⟩

/-- Axiom 8: Scalar distributivity over scalar addition (`u^(a + b) = u^a * u^b`). -/
theorem add_smul (a b : Q) (u : DimVec) : smul (Q.add a b) u ≈ᵥ add (smul a u) (smul b u) :=
  ⟨Q.right_distrib _ _ _, Q.right_distrib _ _ _, Q.right_distrib _ _ _, Q.right_distrib _ _ _,
   Q.right_distrib _ _ _, Q.right_distrib _ _ _, Q.right_distrib _ _ _, Q.right_distrib _ _ _⟩

/-- Derived vector space laws: zero power, dimensionless power, reciprocal power, cancellation. -/
theorem zero_smul (u : DimVec) : smul Q.zero u ≈ᵥ zero :=
  ⟨Q.zero_mul _, Q.zero_mul _, Q.zero_mul _, Q.zero_mul _,
   Q.zero_mul _, Q.zero_mul _, Q.zero_mul _, Q.zero_mul _⟩

theorem smul_zero (a : Q) : smul a zero ≈ᵥ zero :=
  ⟨Q.mul_zero _, Q.mul_zero _, Q.mul_zero _, Q.mul_zero _,
   Q.mul_zero _, Q.mul_zero _, Q.mul_zero _, Q.mul_zero _⟩

theorem neg_one_smul (u : DimVec) : smul (Q.neg Q.one) u ≈ᵥ neg u :=
  ⟨Q.neg_one_mul _, Q.neg_one_mul _, Q.neg_one_mul _, Q.neg_one_mul _,
   Q.neg_one_mul _, Q.neg_one_mul _, Q.neg_one_mul _, Q.neg_one_mul _⟩

theorem vsub_self (u : DimVec) : sub u u ≈ᵥ zero :=
  vadd_neg u

/-- Rational root / power inversion: `(u^k)^(1/k) ≈ u` for every nonzero rational exponent `k`.
    For example, `sqrt(m^2/s^2) = (m^2/s^2)^(1/2) = m/s`. -/
theorem inv_smul_smul (k : Q) (hk : k.num ≠ 0) (u : DimVec) :
    smul (Q.inv k) (smul k u) ≈ᵥ u := by
  have h1 := equiv_symm (smul_assoc (Q.inv k) k u)
  have h2 := smul_congr (Q.inv_mul_cancel k hk) (equiv_refl u)
  exact equiv_trans h1 (equiv_trans h2 (one_smul u))

theorem smul_inv_smul (k : Q) (hk : k.num ≠ 0) (u : DimVec) :
    smul k (smul (Q.inv k) u) ≈ᵥ u := by
  have h1 := equiv_symm (smul_assoc k (Q.inv k) u)
  have h2 := smul_congr (Q.mul_inv_cancel k hk) (equiv_refl u)
  exact equiv_trans h1 (equiv_trans h2 (one_smul u))

/-- Left cancellation in dimensional vector addition (`u + v ≈ u + w → v ≈ w`). -/
theorem vadd_left_cancel {u v w : DimVec} (h : add u v ≈ᵥ add u w) : v ≈ᵥ w := by
  have h1 := add_congr (equiv_refl (neg u)) h
  have hL : add (neg u) (add u v) ≈ᵥ v :=
    equiv_trans (equiv_symm (vadd_assoc (neg u) u v))
      (equiv_trans (add_congr (neg_vadd u) (equiv_refl v)) (zero_vadd v))
  have hR : add (neg u) (add u w) ≈ᵥ w :=
    equiv_trans (equiv_symm (vadd_assoc (neg u) u w))
      (equiv_trans (add_congr (neg_vadd u) (equiv_refl w)) (zero_vadd w))
  exact equiv_trans (equiv_symm hL) (equiv_trans h1 hR)

/-- Basis linear independence: if `∑ c_i • e_i ≈ 0`, then every coefficient `c_i ≈ 0`. -/
theorem basis_linear_independent (cM cS cKg cA cK cMol cRad cBit : Q)
    (h : add (smul cM (basis .m))
          (add (smul cS (basis .s))
            (add (smul cKg (basis .kg))
              (add (smul cA (basis .A))
                (add (smul cK (basis .K))
                  (add (smul cMol (basis .mol))
                    (add (smul cRad (basis .rad))
                         (smul cBit (basis .bit)))))))) ≈ᵥ zero) :
    cM ≈ Q.zero ∧ cS ≈ Q.zero ∧ cKg ≈ Q.zero ∧ cA ≈ Q.zero ∧
    cK ≈ Q.zero ∧ cMol ≈ Q.zero ∧ cRad ≈ Q.zero ∧ cBit ≈ Q.zero := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  unfold add smul basis zero Q.equiv Q.add Q.mul Q.zero Q.one Q.ofInt at *
  simp at h1 h2 h3 h4 h5 h6 h7 h8 ⊢
  have dM : (cM.den : Int) ≠ 0 := Q.den_int_ne_zero cM
  have dS : (cS.den : Int) ≠ 0 := Q.den_int_ne_zero cS
  have dKg : (cKg.den : Int) ≠ 0 := Q.den_int_ne_zero cKg
  have dA : (cA.den : Int) ≠ 0 := Q.den_int_ne_zero cA
  have dK : (cK.den : Int) ≠ 0 := Q.den_int_ne_zero cK
  have dMol : (cMol.den : Int) ≠ 0 := Q.den_int_ne_zero cMol
  have dRad : (cRad.den : Int) ≠ 0 := Q.den_int_ne_zero cRad
  have dBit : (cBit.den : Int) ≠ 0 := Q.den_int_ne_zero cBit
  have z1 : cM.num = 0 := by
    rcases Int.mul_eq_zero.mp h1 with h0 | h0
    · exact h0
    · rcases Int.mul_eq_zero.mp h0 with h0 | h0
      · exact absurd h0 dS
      · rcases Int.mul_eq_zero.mp h0 with h0 | h0
        · exact absurd h0 dKg
        · rcases Int.mul_eq_zero.mp h0 with h0 | h0
          · exact absurd h0 dA
          · rcases Int.mul_eq_zero.mp h0 with h0 | h0
            · exact absurd h0 dK
            · rcases Int.mul_eq_zero.mp h0 with h0 | h0
              · exact absurd h0 dMol
              · rcases Int.mul_eq_zero.mp h0 with h0 | h0
                · exact absurd h0 dRad
                · exact absurd h0 dBit
  have z2 : cS.num = 0 := by
    have h2' := (Int.mul_eq_zero.mp h2).resolve_right dM
    rcases Int.mul_eq_zero.mp h2' with h0 | h0
    · exact h0
    · rcases Int.mul_eq_zero.mp h0 with h0 | h0
      · exact absurd h0 dKg
      · rcases Int.mul_eq_zero.mp h0 with h0 | h0
        · exact absurd h0 dA
        · rcases Int.mul_eq_zero.mp h0 with h0 | h0
          · exact absurd h0 dK
          · rcases Int.mul_eq_zero.mp h0 with h0 | h0
            · exact absurd h0 dMol
            · rcases Int.mul_eq_zero.mp h0 with h0 | h0
              · exact absurd h0 dRad
              · exact absurd h0 dBit
  have z3 : cKg.num = 0 := by
    have h3' := (Int.mul_eq_zero.mp ((Int.mul_eq_zero.mp h3).resolve_right dM)).resolve_right dS
    rcases Int.mul_eq_zero.mp h3' with h0 | h0
    · exact h0
    · rcases Int.mul_eq_zero.mp h0 with h0 | h0
      · exact absurd h0 dA
      · rcases Int.mul_eq_zero.mp h0 with h0 | h0
        · exact absurd h0 dK
        · rcases Int.mul_eq_zero.mp h0 with h0 | h0
          · exact absurd h0 dMol
          · rcases Int.mul_eq_zero.mp h0 with h0 | h0
            · exact absurd h0 dRad
            · exact absurd h0 dBit
  have z4 : cA.num = 0 := by
    have h4' := (Int.mul_eq_zero.mp ((Int.mul_eq_zero.mp ((Int.mul_eq_zero.mp h4).resolve_right dM)).resolve_right dS)).resolve_right dKg
    rcases Int.mul_eq_zero.mp h4' with h0 | h0
    · exact h0
    · rcases Int.mul_eq_zero.mp h0 with h0 | h0
      · exact absurd h0 dK
      · rcases Int.mul_eq_zero.mp h0 with h0 | h0
        · exact absurd h0 dMol
        · rcases Int.mul_eq_zero.mp h0 with h0 | h0
          · exact absurd h0 dRad
          · exact absurd h0 dBit
  have z5 : cK.num = 0 := by
    have h5' := (Int.mul_eq_zero.mp ((Int.mul_eq_zero.mp ((Int.mul_eq_zero.mp ((Int.mul_eq_zero.mp h5).resolve_right dM)).resolve_right dS)).resolve_right dKg)).resolve_right dA
    rcases Int.mul_eq_zero.mp h5' with h0 | h0
    · exact h0
    · rcases Int.mul_eq_zero.mp h0 with h0 | h0
      · exact absurd h0 dMol
      · rcases Int.mul_eq_zero.mp h0 with h0 | h0
        · exact absurd h0 dRad
        · exact absurd h0 dBit
  have z6 : cMol.num = 0 := by
    have h6' := (Int.mul_eq_zero.mp ((Int.mul_eq_zero.mp ((Int.mul_eq_zero.mp ((Int.mul_eq_zero.mp ((Int.mul_eq_zero.mp h6).resolve_right dM)).resolve_right dS)).resolve_right dKg)).resolve_right dA)).resolve_right dK
    rcases Int.mul_eq_zero.mp h6' with h0 | h0
    · exact h0
    · rcases Int.mul_eq_zero.mp h0 with h0 | h0
      · exact absurd h0 dRad
      · exact absurd h0 dBit
  have z7 : cRad.num = 0 := by
    have h7' := (Int.mul_eq_zero.mp ((Int.mul_eq_zero.mp ((Int.mul_eq_zero.mp ((Int.mul_eq_zero.mp ((Int.mul_eq_zero.mp ((Int.mul_eq_zero.mp h7).resolve_right dM)).resolve_right dS)).resolve_right dKg)).resolve_right dA)).resolve_right dK)).resolve_right dMol
    exact (Int.mul_eq_zero.mp h7').resolve_right dBit
  have z8 : cBit.num = 0 := by
    have h8' := (Int.mul_eq_zero.mp ((Int.mul_eq_zero.mp ((Int.mul_eq_zero.mp ((Int.mul_eq_zero.mp ((Int.mul_eq_zero.mp ((Int.mul_eq_zero.mp h8).resolve_right dM)).resolve_right dS)).resolve_right dKg)).resolve_right dA)).resolve_right dK)).resolve_right dMol
    exact (Int.mul_eq_zero.mp h8').resolve_right dRad
  exact ⟨z1, z2, z3, z4, z5, z6, z7, z8⟩

end DimVec

/-! ### Integer Exponent Lattice `IntDimVec` & Embedding into `DimVec` -/

/-- Exact 8-axis integer dimension vector modeling `Map(Utf8String, int)` in
    `static_units.zed` and `static_units_algebra.zed`. -/
structure IntDimVec where
  eM   : Int
  eS   : Int
  eKg  : Int
  eA   : Int
  eK   : Int
  eMol : Int
  eRad : Int
  eBit : Int
  deriving DecidableEq, Repr

namespace IntDimVec

def zero : IntDimVec := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩

def add (u v : IntDimVec) : IntDimVec :=
  ⟨u.eM + v.eM, u.eS + v.eS, u.eKg + v.eKg, u.eA + v.eA,
   u.eK + v.eK, u.eMol + v.eMol, u.eRad + v.eRad, u.eBit + v.eBit⟩

def neg (u : IntDimVec) : IntDimVec :=
  ⟨-u.eM, -u.eS, -u.eKg, -u.eA, -u.eK, -u.eMol, -u.eRad, -u.eBit⟩

def sub (u v : IntDimVec) : IntDimVec :=
  add u (neg v)

def smul (k : Int) (u : IntDimVec) : IntDimVec :=
  ⟨k * u.eM, k * u.eS, k * u.eKg, k * u.eA,
   k * u.eK, k * u.eMol, k * u.eRad, k * u.eBit⟩

def toDimVec (u : IntDimVec) : DimVec :=
  ⟨Q.ofInt u.eM, Q.ofInt u.eS, Q.ofInt u.eKg, Q.ofInt u.eA,
   Q.ofInt u.eK, Q.ofInt u.eMol, Q.ofInt u.eRad, Q.ofInt u.eBit⟩

theorem toDimVec_inj {u v : IntDimVec} (h : u.toDimVec ≈ᵥ v.toDimVec) : u = v := by
  cases u; cases v
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  simp only [toDimVec] at h1 h2 h3 h4 h5 h6 h7 h8
  rw [Q.ofInt_inj h1, Q.ofInt_inj h2, Q.ofInt_inj h3, Q.ofInt_inj h4,
      Q.ofInt_inj h5, Q.ofInt_inj h6, Q.ofInt_inj h7, Q.ofInt_inj h8]

theorem toDimVec_add (u v : IntDimVec) :
    (add u v).toDimVec ≈ᵥ DimVec.add u.toDimVec v.toDimVec := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact Q.equiv_symm (Q.ofInt_add _ _)

theorem toDimVec_neg (u : IntDimVec) :
    (neg u).toDimVec ≈ᵥ DimVec.neg u.toDimVec := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact Q.equiv_symm (Q.ofInt_neg _)

theorem toDimVec_smul (k : Int) (u : IntDimVec) :
    (smul k u).toDimVec ≈ᵥ DimVec.smul (Q.ofInt k) u.toDimVec := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact Q.equiv_symm (Q.ofInt_mul _ _)

theorem add_comm (u v : IntDimVec) : add u v = add v u := by
  cases u; cases v
  simp only [add, Int.add_comm]

theorem add_assoc (u v w : IntDimVec) : add (add u v) w = add u (add v w) := by
  cases u; cases v; cases w
  simp only [add, Int.add_assoc]

theorem add_zero (u : IntDimVec) : add u zero = u := by
  cases u
  simp only [add, zero, Int.add_zero]

theorem add_neg (u : IntDimVec) : add u (neg u) = zero := by
  cases u
  simp only [add, neg, zero, Int.add_right_neg]

theorem smul_add (k : Int) (u v : IntDimVec) : smul k (add u v) = add (smul k u) (smul k v) := by
  cases u; cases v
  simp only [smul, add, Int.mul_add]

theorem add_smul (a b : Int) (u : IntDimVec) : smul (a + b) u = add (smul a u) (smul b u) := by
  cases u
  simp only [smul, add, Int.add_mul]

theorem smul_assoc (a b : Int) (u : IntDimVec) : smul (a * b) u = smul a (smul b u) := by
  cases u
  simp only [smul, Int.mul_assoc]

theorem one_smul (u : IntDimVec) : smul 1 u = u := by
  cases u
  simp only [smul, Int.one_mul]

theorem zero_smul (u : IntDimVec) : smul 0 u = zero := by
  cases u
  simp only [smul, zero, Int.zero_mul]

end IntDimVec

/-! ============================================================================
    SECTION 3: SI DERIVED DIMENSION KINDS, UNIT CATALOG, & DECOMPOSITION LAWS
    ============================================================================ -/

/-- All 16 `DIM_KIND` variants from `zed/selfhost/stage1_driver/static_units.zed`. -/
inductive DimKind where
  | unknown | length | time | mass | force | energy | power | freq
  | voltage | current | info | temp | pressure | volume | angle | amount
  deriving DecidableEq, Repr

/-- Exact SI base-dimension vector for each `DimKind`, matching `unit_add_kind_dims`
    in `zed/selfhost/stage1_driver/static_units.zed` (lines 254–275). -/
def kindBaseDim : DimKind → IntDimVec
  | .unknown  => IntDimVec.zero
  | .length   => ⟨1,  0,  0,  0, 0, 0, 0, 0⟩
  | .time     => ⟨0,  1,  0,  0, 0, 0, 0, 0⟩
  | .mass     => ⟨0,  0,  1,  0, 0, 0, 0, 0⟩
  | .force    => ⟨1, -2,  1,  0, 0, 0, 0, 0⟩  -- kg * m / s^2
  | .energy   => ⟨2, -2,  1,  0, 0, 0, 0, 0⟩  -- kg * m^2 / s^2
  | .power    => ⟨2, -3,  1,  0, 0, 0, 0, 0⟩  -- kg * m^2 / s^3
  | .freq     => ⟨0, -1,  0,  0, 0, 0, 0, 0⟩  -- 1 / s
  | .voltage  => ⟨2, -3,  1, -1, 0, 0, 0, 0⟩  -- kg * m^2 / (s^3 * A)
  | .current  => ⟨0,  0,  0,  1, 0, 0, 0, 0⟩  -- A
  | .info     => ⟨0,  0,  0,  0, 0, 0, 0, 1⟩  -- bit
  | .temp     => ⟨0,  0,  0,  0, 1, 0, 0, 0⟩  -- K
  | .pressure => ⟨-1, -2, 1,  0, 0, 0, 0, 0⟩  -- kg / (m * s^2)
  | .volume   => ⟨3,  0,  0,  0, 0, 0, 0, 0⟩  -- m^3
  | .angle    => ⟨0,  0,  0,  0, 0, 0, 1, 0⟩  -- rad
  | .amount   => ⟨0,  0,  0,  0, 0, 1, 0, 0⟩  -- mol

/-- Derived SI physical dimension identities (verified directly from `kindBaseDim`). -/
theorem dim_force_mul_length_eq_energy :
    IntDimVec.add (kindBaseDim .force) (kindBaseDim .length) = kindBaseDim .energy := by
  decide

theorem dim_energy_div_length_eq_force :
    IntDimVec.sub (kindBaseDim .energy) (kindBaseDim .length) = kindBaseDim .force := by
  decide

theorem dim_energy_div_time_eq_power :
    IntDimVec.sub (kindBaseDim .energy) (kindBaseDim .time) = kindBaseDim .power := by
  decide

theorem dim_power_mul_time_eq_energy :
    IntDimVec.add (kindBaseDim .power) (kindBaseDim .time) = kindBaseDim .energy := by
  decide

theorem dim_voltage_mul_current_eq_power :
    IntDimVec.add (kindBaseDim .voltage) (kindBaseDim .current) = kindBaseDim .power := by
  decide

theorem dim_force_div_area_eq_pressure :
    IntDimVec.sub (kindBaseDim .force) (IntDimVec.smul 2 (kindBaseDim .length)) =
      kindBaseDim .pressure := by
  decide

theorem dim_energy_div_volume_eq_pressure :
    IntDimVec.sub (kindBaseDim .energy) (kindBaseDim .volume) = kindBaseDim .pressure := by
  decide

theorem dim_cube_length_eq_volume :
    IntDimVec.smul 3 (kindBaseDim .length) = kindBaseDim .volume := by
  decide

theorem dim_inv_time_eq_freq :
    IntDimVec.neg (kindBaseDim .time) = kindBaseDim .freq := by
  decide

theorem dim_force_eq_mass_mul_accel :
    IntDimVec.add (kindBaseDim .mass)
      (IntDimVec.sub (kindBaseDim .length) (IntDimVec.smul 2 (kindBaseDim .time))) =
      kindBaseDim .force := by
  decide

/-- Representative physical unit atoms from `si_mech_entry` and `si_ext_entry`
    in `static_units.zed`, plus `unknownAtom` for unrecognized/empty spellings. -/
inductive UnitAtom where
  -- Length
  | km | m | cm | mm | um | nm | inch | ft | yd | mi
  -- Time
  | day | h | min | s | ms | us | ns
  -- Mass
  | kg | g | mg
  -- Force, Energy, Power, Frequency
  | N | kN | mN | J | kJ | MJ | Wh | kWh | W | kW | Hz | kHz | MHz
  -- Electrical, Info, Pressure, Volume, Angle, Amount
  | V | kV | mV | A | mA | bit | B | KiB | KB | Pa | kPa | MPa | bar
  | L | mL | rad | mrad | deg | mol | mmol | kmol
  -- Temperature (K is linear/compoundable; degC and degF are affine)
  | K | degC | degF
  -- Unknown / empty spelling
  | unknownAtom
  deriving DecidableEq, Repr

/-- Exact SI table entry `(dimKind, scale, piPow, isAffine)` matching `unit_atom_si_entry`. -/
structure SiEntry where
  kind     : DimKind
  scale    : QPos
  piPow    : Int
  isAffine : Bool
  deriving DecidableEq, Repr

def unitAtomSiEntry : UnitAtom → SiEntry
  | .km          => ⟨.length,   ⟨1000, 1, by omega, by omega⟩,          0, false⟩
  | .m           => ⟨.length,   ⟨1, 1, by omega, by omega⟩,             0, false⟩
  | .cm          => ⟨.length,   ⟨1, 100, by omega, by omega⟩,           0, false⟩
  | .mm          => ⟨.length,   ⟨1, 1000, by omega, by omega⟩,          0, false⟩
  | .um          => ⟨.length,   ⟨1, 1000000, by omega, by omega⟩,       0, false⟩
  | .nm          => ⟨.length,   ⟨1, 1000000000, by omega, by omega⟩,    0, false⟩
  | .inch        => ⟨.length,   ⟨127, 5000, by omega, by omega⟩,        0, false⟩
  | .ft          => ⟨.length,   ⟨381, 1250, by omega, by omega⟩,        0, false⟩
  | .yd          => ⟨.length,   ⟨1143, 1250, by omega, by omega⟩,       0, false⟩
  | .mi          => ⟨.length,   ⟨201168, 125, by omega, by omega⟩,      0, false⟩
  | .day         => ⟨.time,     ⟨86400, 1, by omega, by omega⟩,         0, false⟩
  | .h           => ⟨.time,     ⟨3600, 1, by omega, by omega⟩,          0, false⟩
  | .min         => ⟨.time,     ⟨60, 1, by omega, by omega⟩,            0, false⟩
  | .s           => ⟨.time,     ⟨1, 1, by omega, by omega⟩,             0, false⟩
  | .ms          => ⟨.time,     ⟨1, 1000, by omega, by omega⟩,          0, false⟩
  | .us          => ⟨.time,     ⟨1, 1000000, by omega, by omega⟩,       0, false⟩
  | .ns          => ⟨.time,     ⟨1, 1000000000, by omega, by omega⟩,    0, false⟩
  | .kg          => ⟨.mass,     ⟨1, 1, by omega, by omega⟩,             0, false⟩
  | .g           => ⟨.mass,     ⟨1, 1000, by omega, by omega⟩,          0, false⟩
  | .mg          => ⟨.mass,     ⟨1, 1000000, by omega, by omega⟩,       0, false⟩
  | .N           => ⟨.force,    ⟨1, 1, by omega, by omega⟩,             0, false⟩
  | .kN          => ⟨.force,    ⟨1000, 1, by omega, by omega⟩,          0, false⟩
  | .mN          => ⟨.force,    ⟨1, 1000, by omega, by omega⟩,          0, false⟩
  | .J           => ⟨.energy,   ⟨1, 1, by omega, by omega⟩,             0, false⟩
  | .kJ          => ⟨.energy,   ⟨1000, 1, by omega, by omega⟩,          0, false⟩
  | .MJ          => ⟨.energy,   ⟨1000000, 1, by omega, by omega⟩,       0, false⟩
  | .Wh          => ⟨.energy,   ⟨3600, 1, by omega, by omega⟩,          0, false⟩
  | .kWh         => ⟨.energy,   ⟨3600000, 1, by omega, by omega⟩,       0, false⟩
  | .W           => ⟨.power,    ⟨1, 1, by omega, by omega⟩,             0, false⟩
  | .kW          => ⟨.power,    ⟨1000, 1, by omega, by omega⟩,          0, false⟩
  | .Hz          => ⟨.freq,     ⟨1, 1, by omega, by omega⟩,             0, false⟩
  | .kHz         => ⟨.freq,     ⟨1000, 1, by omega, by omega⟩,          0, false⟩
  | .MHz         => ⟨.freq,     ⟨1000000, 1, by omega, by omega⟩,       0, false⟩
  | .V           => ⟨.voltage,  ⟨1, 1, by omega, by omega⟩,             0, false⟩
  | .kV          => ⟨.voltage,  ⟨1000, 1, by omega, by omega⟩,          0, false⟩
  | .mV          => ⟨.voltage,  ⟨1, 1000, by omega, by omega⟩,          0, false⟩
  | .A           => ⟨.current,  ⟨1, 1, by omega, by omega⟩,             0, false⟩
  | .mA          => ⟨.current,  ⟨1, 1000, by omega, by omega⟩,          0, false⟩
  | .bit         => ⟨.info,     ⟨1, 1, by omega, by omega⟩,             0, false⟩
  | .B           => ⟨.info,     ⟨8, 1, by omega, by omega⟩,             0, false⟩
  | .KiB         => ⟨.info,     ⟨8192, 1, by omega, by omega⟩,          0, false⟩
  | .KB          => ⟨.info,     ⟨8000, 1, by omega, by omega⟩,          0, false⟩
  | .Pa          => ⟨.pressure, ⟨1, 1, by omega, by omega⟩,             0, false⟩
  | .kPa         => ⟨.pressure, ⟨1000, 1, by omega, by omega⟩,          0, false⟩
  | .MPa         => ⟨.pressure, ⟨1000000, 1, by omega, by omega⟩,       0, false⟩
  | .bar         => ⟨.pressure, ⟨100000, 1, by omega, by omega⟩,        0, false⟩
  | .L           => ⟨.volume,   ⟨1, 1000, by omega, by omega⟩,          0, false⟩
  | .mL          => ⟨.volume,   ⟨1, 1000000, by omega, by omega⟩,       0, false⟩
  | .rad         => ⟨.angle,    ⟨1, 1, by omega, by omega⟩,             0, false⟩
  | .mrad        => ⟨.angle,    ⟨1, 1000, by omega, by omega⟩,          0, false⟩
  | .deg         => ⟨.angle,    ⟨1, 180, by omega, by omega⟩,           1, false⟩
  | .mol         => ⟨.amount,   ⟨1, 1, by omega, by omega⟩,             0, false⟩
  | .mmol        => ⟨.amount,   ⟨1, 1000, by omega, by omega⟩,          0, false⟩
  | .kmol        => ⟨.amount,   ⟨1000, 1, by omega, by omega⟩,          0, false⟩
  | .K           => ⟨.temp,     ⟨1, 1, by omega, by omega⟩,             0, false⟩
  | .degC        => ⟨.temp,     ⟨1, 1, by omega, by omega⟩,             0, true⟩
  | .degF        => ⟨.temp,     ⟨1, 1, by omega, by omega⟩,             0, true⟩
  | .unknownAtom => ⟨.unknown,  QPos.one,                               0, false⟩

/-- Compound physical unit AST matching `unit_parse_exp_map` and `alg_unit_combine_mul_div`. -/
inductive UnitExpr where
  | uEmpty
  | uOne
  | uAtom (a : UnitAtom)
  | uMul  (l r : UnitExpr)
  | uDiv  (l r : UnitExpr)
  | uPow  (u : UnitExpr) (e : Int)
  deriving DecidableEq, Repr

/-- Exact SI decomposition result matching `si_decompose_unit` in `static_units_algebra.zed`. -/
structure SiDecomp where
  isAffine : Bool
  scale    : QPos
  piPow    : Int
  dims     : IntDimVec
  deriving DecidableEq, Repr

/-- Exact recursive SI decomposition with fail-closed affine temperature guard:
    `degC` and `degF` are permitted only as standalone exponent-1 units (matching
    `dk == DIM_KIND[#temp] && (ks.len != 1 || e != 1) && k != "K"` in `static_units_algebra.zed`). -/
def siDecompose : UnitExpr → Option SiDecomp
  | .uEmpty => none
  | .uOne   => some ⟨false, QPos.one, 0, IntDimVec.zero⟩
  | .uAtom a =>
    let e := unitAtomSiEntry a
    if e.kind == .unknown then none
    else some ⟨e.isAffine, e.scale, e.piPow, kindBaseDim e.kind⟩
  | .uMul l r =>
    match siDecompose l, siDecompose r with
    | some dl, some dr =>
      if dl.isAffine || dr.isAffine then none
      else some ⟨false, QPos.mul dl.scale dr.scale, dl.piPow + dr.piPow,
                 IntDimVec.add dl.dims dr.dims⟩
    | _, _ => none
  | .uDiv l r =>
    match siDecompose l, siDecompose r with
    | some dl, some dr =>
      if dl.isAffine || dr.isAffine then none
      else some ⟨false, QPos.div dl.scale dr.scale, dl.piPow - dr.piPow,
                 IntDimVec.sub dl.dims dr.dims⟩
    | _, _ => none
  | .uPow u e =>
    match siDecompose u with
    | some du =>
      if du.isAffine then
        if e == 1 then some du else none
      else
        some ⟨false, QPos.powZ du.scale e, du.piPow * e, IntDimVec.smul e du.dims⟩
    | none => none

/-- Homomorphism theorem: `siDecompose` maps unit multiplication to dimension addition
    and scale multiplication on non-affine units. -/
theorem siDecompose_mul_hom {l r : UnitExpr} {dl dr : SiDecomp}
    (hl : siDecompose l = some dl) (hr : siDecompose r = some dr)
    (hnl : dl.isAffine = false) (hnr : dr.isAffine = false) :
    siDecompose (.uMul l r) =
      some ⟨false, QPos.mul dl.scale dr.scale, dl.piPow + dr.piPow,
            IntDimVec.add dl.dims dr.dims⟩ := by
  simp [siDecompose, hl, hr, hnl, hnr]

/-- Homomorphism theorem: `siDecompose` maps unit division to dimension subtraction
    and scale division on non-affine units. -/
theorem siDecompose_div_hom {l r : UnitExpr} {dl dr : SiDecomp}
    (hl : siDecompose l = some dl) (hr : siDecompose r = some dr)
    (hnl : dl.isAffine = false) (hnr : dr.isAffine = false) :
    siDecompose (.uDiv l r) =
      some ⟨false, QPos.div dl.scale dr.scale, dl.piPow - dr.piPow,
            IntDimVec.sub dl.dims dr.dims⟩ := by
  simp [siDecompose, hl, hr, hnl, hnr]

/-- Homomorphism theorem: `siDecompose` maps unit exponentiation to dimension scalar
    multiplication and scale power on non-affine units. -/
theorem siDecompose_pow_hom {u : UnitExpr} {du : SiDecomp} (e : Int)
    (hu : siDecompose u = some du) (hnu : du.isAffine = false) :
    siDecompose (.uPow u e) =
      some ⟨false, QPos.powZ du.scale e, du.piPow * e, IntDimVec.smul e du.dims⟩ := by
  simp [siDecompose, hu, hnu]

/-- Affine temperature isolation: compounding an affine temperature (`degC`, `degF`)
    with any other unit is rejected fail-closed (`none`). -/
theorem siDecompose_rejects_affine_mul_left (l r : UnitExpr) {dl : SiDecomp}
    (hl : siDecompose l = some dl) (haff : dl.isAffine = true) :
    siDecompose (.uMul l r) = none := by
  simp only [siDecompose, hl]
  cases siDecompose r <;> simp [haff]

theorem siDecompose_rejects_affine_pow_ne_one (u : UnitExpr) (e : Int) {du : SiDecomp}
    (hu : siDecompose u = some du) (haff : du.isAffine = true) (hne : e ≠ 1) :
    siDecompose (.uPow u e) = none := by
  have hbeq : (e == 1) = false := beq_false_of_ne hne
  simp [siDecompose, hu, haff, hbeq]


/-! ============================================================================
    SECTION 4: COMMENSURABILITY GUARDS & PARTIAL EQUIVALENCE RELATION (S10)
    ============================================================================ -/

/-- Canonical physical dimension group matching `alg_unit_dim_group` in
    `zed/selfhost/stage1_driver/static_units_algebra.zed` (lines 126–132). -/
inductive DimGroup where
  | unknown
  | temp
  | dimensionless
  | si (dims : IntDimVec)
  deriving DecidableEq, Repr

/-- Maps a unit expression to its canonical `DimGroup`.
    - Invalid / empty / unknown / compounded-affine units map to `.unknown` (`""`).
    - Standalone temperature (`K`, `degC`, `degF`) maps to `.temp` (`"temp"`).
    - Zero-exponent valid units map to `.dimensionless` (`"dimensionless"`).
    - All other valid units map to `.si d`. -/
def unitDimGroup (u : UnitExpr) : DimGroup :=
  match siDecompose u with
  | none => .unknown
  | some d =>
    if d.isAffine || d.dims == kindBaseDim .temp then .temp
    else if d.dims == IntDimVec.zero then .dimensionless
    else .si d.dims

/-- Commensurability predicate matching `alg_unit_commensurable` in
    `static_units_algebra.zed` (lines 135–136):
    `alg_unit_dim_group(a) != "" && alg_unit_dim_group(a) == alg_unit_dim_group(b)`. -/
def commensurable (a b : UnitExpr) : Bool :=
  let ga := unitDimGroup a
  ga != .unknown && ga == unitDimGroup b

/-- Fail-closed: any unit with `.unknown` dimension group is NEVER commensurable
    with anything (including itself!). -/
theorem commensurable_false_of_unknown_left {a b : UnitExpr} (h : unitDimGroup a = .unknown) :
    commensurable a b = false := by
  simp [commensurable, h]

theorem commensurable_false_of_unknown_right {a b : UnitExpr} (h : unitDimGroup b = .unknown) :
    commensurable a b = false := by
  unfold commensurable
  rw [h]
  cases unitDimGroup a <;> rfl

theorem commensurable_empty_left (u : UnitExpr) : commensurable .uEmpty u = false :=
  commensurable_false_of_unknown_left (by simp [unitDimGroup, siDecompose])

theorem commensurable_empty_right (u : UnitExpr) : commensurable u .uEmpty = false :=
  commensurable_false_of_unknown_right (by simp [unitDimGroup, siDecompose])

theorem commensurable_unknown_self :
    commensurable (.uAtom .unknownAtom) (.uAtom .unknownAtom) = false :=
  commensurable_false_of_unknown_left (by simp [unitDimGroup, siDecompose, unitAtomSiEntry])

/-- Partial Equivalence Relation (PER) Law 1: Reflexivity on all valid units. -/
theorem commensurable_refl_of_valid {u : UnitExpr} (h : unitDimGroup u ≠ .unknown) :
    commensurable u u = true := by
  unfold commensurable
  have hne : (unitDimGroup u != .unknown) = true := by
    cases hgu : unitDimGroup u with
    | unknown => exact absurd hgu h
    | temp => rfl
    | dimensionless => rfl
    | si _ => rfl
  simp [hne]

/-- Partial Equivalence Relation (PER) Law 2: Symmetry. -/
theorem commensurable_symm (a b : UnitExpr) : commensurable a b = commensurable b a := by
  unfold commensurable
  cases unitDimGroup a <;> cases unitDimGroup b
  case si.si d1 d2 =>
    by_cases h : d1 = d2
    · subst h; simp
    · have h1 : (DimGroup.si d1 == DimGroup.si d2) = false := beq_false_of_ne (fun he => h (DimGroup.si.inj he))
      have h2 : (DimGroup.si d2 == DimGroup.si d1) = false := beq_false_of_ne (fun he => h (DimGroup.si.inj he).symm)
      simp [h1, h2]
  all_goals rfl

/-- Partial Equivalence Relation (PER) Law 3: Transitivity. -/
theorem commensurable_trans {a b c : UnitExpr}
    (hab : commensurable a b = true) (hbc : commensurable b c = true) :
    commensurable a c = true := by
  unfold commensurable at hab hbc ⊢
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hab hbc ⊢
  exact ⟨hab.1, hab.2.trans hbc.2⟩

/-- Every affine unit produced by `siDecompose` has base dimension `kindBaseDim .temp`. -/
theorem siDecompose_affine_dims (u : UnitExpr) (d : SiDecomp)
    (hd : siDecompose u = some d) (haff : d.isAffine = true) :
    d.dims = kindBaseDim .temp := by
  induction u generalizing d with
  | uEmpty => simp [siDecompose] at hd
  | uOne => simp [siDecompose] at hd; cases hd; simp at haff
  | uAtom at_ =>
    simp only [siDecompose] at hd
    split at hd
    · cases hd
    · injection hd with hd; subst hd
      cases at_ <;> simp [unitAtomSiEntry] at haff ⊢
  | uMul l r _ _ =>
    simp only [siDecompose] at hd
    cases hdl : siDecompose l <;> cases hdr : siDecompose r <;> simp [hdl, hdr] at hd
    rcases hd with ⟨_, heq⟩
    subst heq
    simp at haff
  | uDiv l r _ _ =>
    simp only [siDecompose] at hd
    cases hdl : siDecompose l <;> cases hdr : siDecompose r <;> simp [hdl, hdr] at hd
    rcases hd with ⟨_, heq⟩
    subst heq
    simp at haff
  | uPow u e ih =>
    simp only [siDecompose] at hd
    cases hdu : siDecompose u with
    | none => simp [hdu] at hd
    | some du =>
      simp only [hdu] at hd
      split at hd
      · split at hd
        · injection hd with hd; subst hd
          exact ih du hdu haff
        · cases hd
      · injection hd with hd; subst hd; simp at haff

/-- Commensurable units have identical SI base dimension vectors in `DimVec`. -/
theorem commensurable_same_dims {a b : UnitExpr} {da db : SiDecomp}
    (ha : siDecompose a = some da) (hb : siDecompose b = some db)
    (hcomm : commensurable a b = true) :
    da.dims = db.dims ∧ da.dims.toDimVec ≈ᵥ db.dims.toDimVec := by
  have hEq : unitDimGroup a = unitDimGroup b := by
    unfold commensurable at hcomm
    simp only [Bool.and_eq_true, beq_iff_eq] at hcomm
    exact hcomm.2
  unfold unitDimGroup at hEq
  rw [ha, hb] at hEq
  dsimp only at hEq
  by_cases h1 : (da.isAffine || da.dims == kindBaseDim .temp) = true
  · by_cases h2 : (db.isAffine || db.dims == kindBaseDim .temp) = true
    · have hda_temp : da.dims = kindBaseDim .temp := by
        cases haff : da.isAffine
        · simp [haff] at h1; exact h1
        · exact siDecompose_affine_dims a da ha haff
      have hdb_temp : db.dims = kindBaseDim .temp := by
        cases haff : db.isAffine
        · simp [haff] at h2; exact h2
        · exact siDecompose_affine_dims b db hb haff
      rw [hda_temp, hdb_temp]
      exact ⟨rfl, DimVec.equiv_refl _⟩
    · simp only [h1, h2, ↓reduceIte] at hEq
      by_cases hz : (db.dims == IntDimVec.zero) = true
      · simp [hz] at hEq
      · simp [hz] at hEq
  · by_cases h2 : (db.isAffine || db.dims == kindBaseDim .temp) = true
    · simp only [h1, h2, ↓reduceIte] at hEq
      by_cases hz : (da.dims == IntDimVec.zero) = true
      · simp [hz] at hEq
      · simp [hz] at hEq
    · simp only [h1, h2] at hEq
      by_cases hz1 : (da.dims == IntDimVec.zero) = true
      · by_cases hz2 : (db.dims == IntDimVec.zero) = true
        · simp only [beq_iff_eq] at hz1 hz2
          rw [hz1, hz2]
          exact ⟨rfl, DimVec.equiv_refl _⟩
        · simp [hz1, hz2] at hEq
      · by_cases hz2 : (db.dims == IntDimVec.zero) = true
        · simp [hz1, hz2] at hEq
        · simp only [hz1, hz2] at hEq
          injection hEq with hdims
          rw [hdims]
          exact ⟨rfl, DimVec.equiv_refl _⟩

/-- Derived physical unit commensurability witnesses. -/
theorem commensurable_newton_meter_joule :
    commensurable (.uMul (.uAtom .N) (.uAtom .m)) (.uAtom .J) = true := by
  decide

theorem commensurable_volt_amp_watt :
    commensurable (.uMul (.uAtom .V) (.uAtom .A)) (.uAtom .W) = true := by
  decide

theorem commensurable_joule_per_sec_watt :
    commensurable (.uDiv (.uAtom .J) (.uAtom .s)) (.uAtom .kW) = true := by
  decide

theorem commensurable_newton_per_m2_pascal :
    commensurable (.uDiv (.uAtom .N) (.uPow (.uAtom .m) 2)) (.uAtom .bar) = true := by
  decide

theorem commensurable_liter_m3 :
    commensurable (.uAtom .L) (.uPow (.uAtom .m) 3) = true := by
  decide

theorem commensurable_temp_family :
    commensurable (.uAtom .degC) (.uAtom .degF) = true ∧
    commensurable (.uAtom .degC) (.uAtom .K) = true ∧
    commensurable (.uAtom .degC) (.uAtom .m) = false := by
  decide

/-! ============================================================================
    SECTION 5: SCALE PLANS, EXACT INTEGER RESCALING, & CROSS-MUL COMPARISON (S10)
    ============================================================================ -/

/-- Exact linear scale plan `(scale : QPos, dPi : Int)` from `fromU` to `toU`,
    matching `unit_scale_plan` in `static_units_algebra.zed` (lines 114–123). -/
structure ScalePlan where
  scale : QPos
  dPi   : Int
  deriving DecidableEq, Repr

/-- Computes the checked linear scale plan from `fromU` to `toU` using `QPos.ratMulChecked`. -/
def unitScalePlan (fromU toU : UnitExpr) : Option ScalePlan :=
  match siDecompose fromU, siDecompose toU with
  | some fd, some td =>
    if fd.isAffine || td.isAffine || fd.dims != td.dims then none
    else
      match QPos.ratMulChecked fd.scale (QPos.inv td.scale) with
      | some sc => some ⟨sc, fd.piPow - td.piPow⟩
      | none => none
  | _, _ => none

/-- Exactness of `unitScalePlan`: whenever it returns `some plan`,
    `plan.scale.toQ ≈ fromScale / toScale` and `plan.scale` is within `SAFE_I64_LIM`. -/
theorem unitScalePlan_sound {fromU toU : UnitExpr} {plan : ScalePlan}
    (h : unitScalePlan fromU toU = some plan) :
    ∃ fd td, siDecompose fromU = some fd ∧ siDecompose toU = some td ∧
      fd.isAffine = false ∧ td.isAffine = false ∧ fd.dims = td.dims ∧
      plan.scale.toQ ≈ Q.mul fd.scale.toQ (QPos.inv td.scale).toQ ∧
      plan.dPi = fd.piPow - td.piPow ∧
      plan.scale.num ≤ SAFE_I64_LIM ∧ plan.scale.den ≤ SAFE_I64_LIM := by
  unfold unitScalePlan at h
  cases hfd : siDecompose fromU with
  | none => simp [hfd] at h
  | some fd =>
    cases htd : siDecompose toU with
    | none => simp [hfd, htd] at h
    | some td =>
      simp only [hfd, htd] at h
      split at h
      · cases h
      · next hcond =>
        simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not, Bool.not_eq_true] at hcond
        rcases hcond with ⟨⟨hfaff, htaff⟩, hdims⟩
        cases hrm : QPos.ratMulChecked fd.scale (QPos.inv td.scale) with
        | none => simp [hrm] at h
        | some sc =>
          simp only [hrm] at h
          injection h with hp
          subst hp
          have hex := QPos.ratMulChecked_exact fd.scale (QPos.inv td.scale) sc hrm
          have hbd := QPos.ratMulChecked_bounded fd.scale (QPos.inv td.scale) sc hrm
          exact ⟨fd, td, rfl, rfl, hfaff, htaff, hdims, hex, rfl, hbd.1, hbd.2.1⟩

/-- Scale plan composition law: if `u1 → u2` has plan `p12` and `u2 → u3` has plan `p23`,
    and `u1 → u3` has plan `p13`, then `p12.scale * p23.scale ≈ p13.scale` and
    `p12.dPi + p23.dPi = p13.dPi` (exact transitivity with zero drift). -/
theorem unitScalePlan_compose {u1 u2 u3 : UnitExpr} {p12 p23 p13 : ScalePlan}
    (h12 : unitScalePlan u1 u2 = some p12)
    (h23 : unitScalePlan u2 u3 = some p23)
    (h13 : unitScalePlan u1 u3 = some p13) :
    Q.mul p12.scale.toQ p23.scale.toQ ≈ p13.scale.toQ ∧ p12.dPi + p23.dPi = p13.dPi := by
  rcases unitScalePlan_sound h12 with ⟨d1, d2, hd1, hd2, _, _, _, hsc12, hpi12, _, _⟩
  rcases unitScalePlan_sound h23 with ⟨d2', d3, hd2', hd3, _, _, _, hsc23, hpi23, _, _⟩
  rcases unitScalePlan_sound h13 with ⟨d1', d3', hd1', hd3', _, _, _, hsc13, hpi13, _, _⟩
  have heq1 : d1' = d1 := Option.some.inj (hd1'.symm.trans hd1)
  have heq2 : d2' = d2 := Option.some.inj (hd2'.symm.trans hd2)
  have heq3 : d3' = d3 := Option.some.inj (hd3'.symm.trans hd3)
  cases heq1; cases heq2; cases heq3
  constructor
  · have hmul := Q.mul_congr hsc12 hsc23
    have hcancel : Q.mul (QPos.inv d2.scale).toQ d2.scale.toQ ≈ Q.one :=
      Q.equiv_trans (Q.mul_comm _ _)
        (Q.equiv_trans (Q.equiv_symm (QPos.toQ_mul d2.scale (QPos.inv d2.scale)))
          (QPos.mul_inv_equiv d2.scale))
    have hmid :
        Q.mul (Q.mul d1.scale.toQ (QPos.inv d2.scale).toQ)
              (Q.mul d2.scale.toQ (QPos.inv d3.scale).toQ) ≈
        Q.mul d1.scale.toQ (QPos.inv d3.scale).toQ := by
      have s1 := Q.mul_assoc d1.scale.toQ (QPos.inv d2.scale).toQ
        (Q.mul d2.scale.toQ (QPos.inv d3.scale).toQ)
      have s2 := Q.mul_congr (Q.equiv_refl d1.scale.toQ)
        (Q.equiv_trans (Q.equiv_symm (Q.mul_assoc (QPos.inv d2.scale).toQ d2.scale.toQ (QPos.inv d3.scale).toQ))
          (Q.equiv_trans (Q.mul_congr hcancel (Q.equiv_refl _)) (Q.one_mul _)))
      exact Q.equiv_trans s1 s2
    exact Q.equiv_trans hmul (Q.equiv_trans hmid (Q.equiv_symm hsc13))
  · omega

/-- Scale plan inverse law: reversing `u1 → u2` and `u2 → u1` produces exact reciprocals. -/
theorem unitScalePlan_inverse {u1 u2 : UnitExpr} {p12 p21 : ScalePlan}
    (h12 : unitScalePlan u1 u2 = some p12)
    (h21 : unitScalePlan u2 u1 = some p21) :
    Q.mul p12.scale.toQ p21.scale.toQ ≈ Q.one ∧ p12.dPi + p21.dPi = 0 := by
  rcases unitScalePlan_sound h12 with ⟨d1, d2, hd1, hd2, _, _, _, hsc12, hpi12, _, _⟩
  rcases unitScalePlan_sound h21 with ⟨d2', d1', hd2', hd1', _, _, _, hsc21, hpi21, _, _⟩
  have heq1 : d1' = d1 := Option.some.inj (hd1'.symm.trans hd1)
  have heq2 : d2' = d2 := Option.some.inj (hd2'.symm.trans hd2)
  cases heq1; cases heq2
  constructor
  · have hmul := Q.mul_congr hsc12 hsc21
    have h1 : Q.mul (QPos.inv d2.scale).toQ d2.scale.toQ ≈ Q.one :=
      Q.equiv_trans (Q.mul_comm _ _)
        (Q.equiv_trans (Q.equiv_symm (QPos.toQ_mul d2.scale (QPos.inv d2.scale)))
          (QPos.mul_inv_equiv d2.scale))
    have h2 : Q.mul d1.scale.toQ (QPos.inv d1.scale).toQ ≈ Q.one :=
      Q.equiv_trans (Q.equiv_symm (QPos.toQ_mul d1.scale (QPos.inv d1.scale)))
        (QPos.mul_inv_equiv d1.scale)
    have hmid :
        Q.mul (Q.mul d1.scale.toQ (QPos.inv d2.scale).toQ)
              (Q.mul d2.scale.toQ (QPos.inv d1.scale).toQ) ≈ Q.one := by
      have s1 := Q.mul_assoc d1.scale.toQ (QPos.inv d2.scale).toQ
        (Q.mul d2.scale.toQ (QPos.inv d1.scale).toQ)
      have s2 := Q.mul_congr (Q.equiv_refl d1.scale.toQ)
        (Q.equiv_trans (Q.equiv_symm (Q.mul_assoc (QPos.inv d2.scale).toQ d2.scale.toQ (QPos.inv d1.scale).toQ))
          (Q.equiv_trans (Q.mul_congr h1 (Q.equiv_refl _)) (Q.one_mul _)))
      exact Q.equiv_trans s1 (Q.equiv_trans s2 h2)
    exact Q.equiv_trans hmul hmid
  · omega

/-! ### Exact Integer Rescaling (`alg_emit_unit_rescale` & `is_cdiv`) -/

/-- Scalar carrier kind for unit rescaling and comparison. -/
inductive UnitCarrier where
  | cInt
  | cF64
  | cOther
  deriving DecidableEq, Repr

/-- Constant-knowledge abstraction for an integer SSA value (`is_cdiv` in
    `static_units_algebra.zed`, lines 220–224). -/
inductive IntValInfo where
  | constI64 (k : Int)
  | dynamic
  deriving DecidableEq, Repr

/-- Exact model of `is_cdiv(b, v, d)`: `d > 0` and `v` is a compile-time `IR_CONST_I64`
    constant divisible by `d` (`k % d = 0`). -/
def isConstDiv (info : IntValInfo) (d : Nat) : Bool :=
  match info with
  | .constI64 k => d > 0 && k % (d : Int) == 0
  | .dynamic    => false

/-- Operational agreement between `IntValInfo` and concrete runtime integer value `v`. -/
def IntValInfo.matches (info : IntValInfo) (v : Int) : Prop :=
  match info with
  | .constI64 k => v = k
  | .dynamic    => True

/-- Compile-time / lowering outcomes of `alg_emit_unit_rescale` on an integer carrier. -/
inductive IntRescaleOutcome where
  | ok (num den : Nat) (hNum : 0 < num) (hDen : 0 < den)
  | errIncommensurable
  | errLossyInt
  | errUnsupportedCarrier
  deriving DecidableEq, Repr

/-- Exact model of `alg_emit_unit_rescale` on `int` carrier (`static_units_algebra.zed`,
    lines 227–250). -/
def checkIntUnitRescale (carrier : UnitCarrier) (info : IntValInfo)
    (fromU toU : UnitExpr) : IntRescaleOutcome :=
  if !commensurable fromU toU then .errIncommensurable
  else if fromU == toU then .ok 1 1 (by omega) (by omega)
  else
    match carrier with
    | .cInt =>
      match unitScalePlan fromU toU with
      | some plan =>
        if plan.dPi != 0 then .errUnsupportedCarrier
        else if plan.scale.den > 1 && !isConstDiv info plan.scale.den then .errLossyInt
        else .ok plan.scale.num plan.scale.den plan.scale.hNum plan.scale.hDen
      | none => .errUnsupportedCarrier
    | _ => .errUnsupportedCarrier

/-- Exact integer rescaling execution (`(v * num) / den`). -/
def execIntRescale (v : Int) (num den : Nat) : Int :=
  (v * (num : Int)) / (den : Int)

/-- **ZERO-TRUNCATION THEOREM (S10 Core)**:
    Whenever `checkIntUnitRescale` accepts an integer rescale `(num, den)` for a value
    `v` matching `info`, the integer division `(v * num) / den` is **100% exact**
    (zero remainder, zero truncation loss): `execIntRescale v num den * den = v * num`. -/
theorem intUnitRescale_zero_truncation
    {info : IntValInfo} {fromU toU : UnitExpr} {v : Int}
    {num den : Nat} {hNum : 0 < num} {hDen : 0 < den}
    (hMatch : info.matches v)
    (hOk : checkIntUnitRescale .cInt info fromU toU = .ok num den hNum hDen) :
    execIntRescale v num den * (den : Int) = v * (num : Int) := by
  unfold checkIntUnitRescale at hOk
  split at hOk
  · cases hOk
  · split at hOk
    · injection hOk with hn hd
      subst hn; subst hd
      simp [execIntRescale]
    · cases hplan : unitScalePlan fromU toU with
      | none => simp [hplan] at hOk
      | some plan =>
        simp only [hplan] at hOk
        split at hOk
        · cases hOk
        · split at hOk
          · cases hOk
          · next hnotLossy =>
            injection hOk with hn hd
            subst hn; subst hd
            unfold execIntRescale
            have hd_pos : 0 < plan.scale.den := plan.scale.hDen
            by_cases hden1 : plan.scale.den = 1
            · rw [hden1]
              simp
            · have hgt : plan.scale.den > 1 := by omega
              have hcd : isConstDiv info plan.scale.den = true := by
                simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hnotLossy
                cases hcd' : isConstDiv info plan.scale.den
                · exfalso
                  exact hnotLossy ⟨hgt, hcd'⟩
                · rfl
              cases info with
              | dynamic => simp [isConstDiv] at hcd
              | constI64 k =>
                simp only [IntValInfo.matches] at hMatch
                subst hMatch
                simp only [isConstDiv, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcd
                have hdvd : (plan.scale.den : Int) ∣ v := Int.dvd_of_emod_eq_zero hcd.2
                have hdvd_mul : (plan.scale.den : Int) ∣ v * (plan.scale.num : Int) :=
                  Int.dvd_trans hdvd (Int.dvd_mul_right v (plan.scale.num : Int))
                exact Int.ediv_mul_cancel hdvd_mul

/-- **PHYSICAL QUANTITY INVARIANCE THEOREM (S10)**:
    Whenever `checkIntUnitRescale` accepts an integer rescale from `fromU` to `toU`,
    the physical value in SI base units is preserved with exact rational equality:
    `Q.ofInt v' * toScale ≈ Q.ofInt v * fromScale`. -/
theorem intUnitRescale_preserves_physical_quantity
    {info : IntValInfo} {fromU toU : UnitExpr} {v : Int}
    {num den : Nat} {hNum : 0 < num} {hDen : 0 < den}
    {fd td : SiDecomp}
    (hMatch : info.matches v)
    (hOk : checkIntUnitRescale .cInt info fromU toU = .ok num den hNum hDen)
    (hfd : siDecompose fromU = some fd) (htd : siDecompose toU = some td) :
    Q.mul (Q.ofInt (execIntRescale v num den)) td.scale.toQ ≈
      Q.mul (Q.ofInt v) fd.scale.toQ := by
  have hExact := intUnitRescale_zero_truncation hMatch hOk
  unfold checkIntUnitRescale at hOk
  split at hOk
  · cases hOk
  · split at hOk
    · next hEqU =>
      simp only [beq_iff_eq] at hEqU
      subst hEqU
      rw [hfd] at htd
      have hdeq : fd = td := Option.some.inj htd
      subst hdeq
      injection hOk with hn hd
      subst hn; subst hd
      unfold execIntRescale; simp
      exact Q.equiv_refl _
    · cases hplan : unitScalePlan fromU toU with
      | none => simp [hplan] at hOk
      | some plan =>
        simp only [hplan] at hOk
        split at hOk
        · cases hOk
        · split at hOk
          · cases hOk
          · injection hOk with hn hd
            subst hn; subst hd
            rcases unitScalePlan_sound hplan with ⟨fd', td', hfd', htd', _, _, _, hsc, _, _, _⟩
            have h1 : fd' = fd := Option.some.inj (hfd'.symm.trans hfd)
            have h2 : td' = td := Option.some.inj (htd'.symm.trans htd)
            cases h1; cases h2
            -- From hsc: plan.scale.num * (fd.scale.den * td.scale.num) = (fd.scale.num * td.scale.den) * plan.scale.den
            unfold Q.equiv Q.mul QPos.toQ QPos.inv at hsc; unfold Q.equiv Q.mul Q.ofInt QPos.toQ
            simp only [Nat.one_mul, Int.natCast_mul] at hsc ⊢
            have hden_ne : (plan.scale.den : Int) ≠ 0 := by
              have := plan.scale.hDen; omega
            have hcalc :
                execIntRescale v plan.scale.num plan.scale.den * ↑td.scale.num * ↑fd.scale.den * ↑plan.scale.den =
                v * ↑fd.scale.num * ↑td.scale.den * ↑plan.scale.den := by
              calc
                execIntRescale v plan.scale.num plan.scale.den * ↑td.scale.num * ↑fd.scale.den * ↑plan.scale.den
                    = (execIntRescale v plan.scale.num plan.scale.den * ↑plan.scale.den) * (↑td.scale.num * ↑fd.scale.den) := by
                      rw [Int.mul_assoc, Int.mul_assoc,
                          ← Int.mul_assoc (↑td.scale.num) (↑fd.scale.den) (↑plan.scale.den),
                          Int.mul_comm (↑td.scale.num * ↑fd.scale.den) (↑plan.scale.den),
                          ← Int.mul_assoc]
                _ = (v * ↑plan.scale.num) * (↑td.scale.num * ↑fd.scale.den) := by rw [hExact]
                _ = v * (↑plan.scale.num * (↑fd.scale.den * ↑td.scale.num)) := by
                      rw [Int.mul_assoc, Int.mul_comm (↑td.scale.num) (↑fd.scale.den)]
                _ = v * (↑fd.scale.num * ↑td.scale.den * ↑plan.scale.den) := by rw [hsc]
                _ = v * ↑fd.scale.num * ↑td.scale.den * ↑plan.scale.den := by
                      rw [← Int.mul_assoc, ← Int.mul_assoc]
            exact Int.eq_of_mul_eq_mul_right hden_ne hcalc

/-- **ROUND-TRIP EXACTNESS THEOREM (S10)**:
    Rescaling an accepted integer `v` from `u1` to `u2` and back from `u2` to `u1`
    recovers the exact original integer `v`. -/
theorem intUnitRescale_roundtrip
    {info1 info2 : IntValInfo} {u1 u2 : UnitExpr} {v : Int}
    {n1 d1 n2 d2 : Nat} {hn1 : 0 < n1} {hd1 : 0 < d1} {hn2 : 0 < n2} {hd2 : 0 < d2}
    {du1 du2 : SiDecomp}
    (hm1 : info1.matches v)
    (hOk1 : checkIntUnitRescale .cInt info1 u1 u2 = .ok n1 d1 hn1 hd1)
    (hm2 : info2.matches (execIntRescale v n1 d1))
    (hOk2 : checkIntUnitRescale .cInt info2 u2 u1 = .ok n2 d2 hn2 hd2)
    (hdu1 : siDecompose u1 = some du1) (hdu2 : siDecompose u2 = some du2) :
    execIntRescale (execIntRescale v n1 d1) n2 d2 = v := by
  have hp1 := intUnitRescale_preserves_physical_quantity hm1 hOk1 hdu1 hdu2
  have hp2 := intUnitRescale_preserves_physical_quantity hm2 hOk2 hdu2 hdu1
  have hq : Q.mul (Q.ofInt (execIntRescale (execIntRescale v n1 d1) n2 d2)) du1.scale.toQ ≈
      Q.mul (Q.ofInt v) du1.scale.toQ := Q.equiv_trans hp2 hp1
  unfold Q.equiv Q.mul Q.ofInt QPos.toQ at hq
  simp only [Nat.one_mul] at hq
  have hnum_ne : (du1.scale.num : Int) ≠ 0 := by have := du1.scale.hNum; omega
  have hden_ne : (du1.scale.den : Int) ≠ 0 := by have := du1.scale.hDen; omega
  have hq1 := Int.eq_of_mul_eq_mul_right hden_ne hq
  exact Int.eq_of_mul_eq_mul_right hnum_ne hq1

/-! ### Cross-Multiplication Integer Unit Comparison (`alg_emit_unit_cmp`) -/

/-- Comparison operator (`CC_*`). -/
inductive CmpOp where
  | eq | ne | lt | le | gt | ge
  deriving DecidableEq, Repr

def evalIntCmp (cc : CmpOp) (a b : Int) : Prop :=
  match cc with
  | .eq => a = b
  | .ne => a ≠ b
  | .lt => a < b
  | .le => a ≤ b
  | .gt => a > b
  | .ge => a ≥ b

def evalQCmp (cc : CmpOp) (a b : Q) : Prop :=
  match cc with
  | .eq => a ≈ b
  | .ne => ¬(a ≈ b)
  | .lt => Q.lt a b
  | .le => Q.le a b
  | .gt => Q.lt b a
  | .ge => Q.le b a

/-- Compile-time outcomes of `alg_emit_unit_cmp` (`static_units_algebra.zed`, lines 253–283). -/
inductive UnitCmpOutcome where
  | okIntCross (num den : Nat) (hNum : 0 < num) (hDen : 0 < den)
  | okF64
  | errIncommensurable
  | errMixedF64Int
  | errNonLinearInt
  | errUnsupportedCarrier
  deriving DecidableEq, Repr

def checkUnitCmp (lt rt : UnitCarrier) (lu ru : UnitExpr) : UnitCmpOutcome :=
  if !commensurable lu ru then .errIncommensurable
  else
    match lt, rt with
    | .cF64, .cF64 => .okF64
    | .cF64, .cInt => .errMixedF64Int
    | .cInt, .cF64 => .errMixedF64Int
    | .cInt, .cInt =>
      match unitScalePlan lu ru with
      | some plan =>
        if plan.dPi == 0 then .okIntCross plan.scale.num plan.scale.den plan.scale.hNum plan.scale.hDen
        else .errNonLinearInt
      | none => .errNonLinearInt
    | _, _ => .errUnsupportedCarrier

/-- Mixed `f64`/`int` unit comparison is ALWAYS rejected with `errMixedF64Int`. -/
theorem unitCmp_rejects_mixed_f64_int (lu ru : UnitExpr) (hcomm : commensurable lu ru = true) :
    checkUnitCmp .cF64 .cInt lu ru = .errMixedF64Int ∧
    checkUnitCmp .cInt .cF64 lu ru = .errMixedF64Int := by
  simp [checkUnitCmp, hcomm]

/-- **CROSS-MULTIPLICATION ORDER PRESERVATION THEOREM (S10)**:
    When `checkUnitCmp .cInt .cInt lu ru = .okIntCross num den`, comparing
    `vl * num` against `vr * den` is **biconditionally equivalent** to comparing
    the exact physical quantities `vl * fromScale` and `vr * toScale` in `Q`
    across ALL 6 comparison operators (`=`, `≠`, `<`, `≤`, `>`, `≥`), with ZERO
    division truncation! -/
theorem intUnitCmp_cross_mul_exact
    {lu ru : UnitExpr} {num den : Nat} {hNum : 0 < num} {hDen : 0 < den}
    {dl dr : SiDecomp}
    (hOk : checkUnitCmp .cInt .cInt lu ru = .okIntCross num den hNum hDen)
    (hdl : siDecompose lu = some dl) (hdr : siDecompose ru = some dr)
    (cc : CmpOp) (vl vr : Int) :
    evalIntCmp cc (vl * (num : Int)) (vr * (den : Int)) ↔
    evalQCmp cc (Q.mul (Q.ofInt vl) dl.scale.toQ) (Q.mul (Q.ofInt vr) dr.scale.toQ) := by
  unfold checkUnitCmp at hOk
  split at hOk
  · cases hOk
  · cases hplan : unitScalePlan lu ru with
    | none => simp [hplan] at hOk
    | some plan =>
      simp only [hplan] at hOk
      split at hOk
      · injection hOk with hn hd
        subst hn; subst hd
        rcases unitScalePlan_sound hplan with ⟨dl', dr', hdl', hdr', _, _, _, hsc, _, _, _⟩
        have h1 : dl' = dl := Option.some.inj (hdl'.symm.trans hdl)
        have h2 : dr' = dr := Option.some.inj (hdr'.symm.trans hdr)
        cases h1; cases h2
        unfold Q.equiv QPos.toQ QPos.inv Q.mul at hsc
        simp only [Int.natCast_mul] at hsc
        -- hsc : plan.scale.num * (dl.scale.den * dr.scale.num) = dl.scale.num * dr.scale.den * plan.scale.den
        have hK_pos : (0 : Int) < (dl.scale.den : Int) * (dr.scale.num : Int) :=
          Int.mul_pos (Int.natCast_pos.mpr dl.scale.hDen) (Int.natCast_pos.mpr dr.scale.hNum)
        have hD_pos : (0 : Int) < (plan.scale.den : Int) := Int.natCast_pos.mpr plan.scale.hDen
        -- Key algebraic identity:
        -- (vl * plan.scale.num) * (dl.scale.den * dr.scale.num) = (vl * dl.scale.num * dr.scale.den) * plan.scale.den
        have hL_id : (vl * ↑plan.scale.num) * (↑dl.scale.den * ↑dr.scale.num) =
            (vl * ↑dl.scale.num * ↑dr.scale.den) * ↑plan.scale.den := by
          calc
            (vl * ↑plan.scale.num) * (↑dl.scale.den * ↑dr.scale.num)
                = vl * (↑plan.scale.num * (↑dl.scale.den * ↑dr.scale.num)) := Int.mul_assoc _ _ _
            _ = vl * (↑dl.scale.num * ↑dr.scale.den * ↑plan.scale.den) := by rw [hsc]
            _ = (vl * ↑dl.scale.num * ↑dr.scale.den) * ↑plan.scale.den := by
                  rw [← Int.mul_assoc, ← Int.mul_assoc]
        have hR_id : (vr * ↑plan.scale.den) * (↑dl.scale.den * ↑dr.scale.num) =
            (vr * ↑dr.scale.num * ↑dl.scale.den) * ↑plan.scale.den := by
          calc
            (vr * ↑plan.scale.den) * (↑dl.scale.den * ↑dr.scale.num)
                = vr * (↑plan.scale.den * (↑dl.scale.den * ↑dr.scale.num)) := Int.mul_assoc _ _ _
            _ = vr * ((↑dr.scale.num * ↑dl.scale.den) * ↑plan.scale.den) := by
                  rw [Int.mul_comm (↑dl.scale.den) (↑dr.scale.num), Int.mul_comm (↑plan.scale.den)]
            _ = (vr * ↑dr.scale.num * ↑dl.scale.den) * ↑plan.scale.den := by
                  rw [← Int.mul_assoc, ← Int.mul_assoc]
        have hlt_iff : ∀ (x y : Int),
            (x * (↑dl.scale.den * ↑dr.scale.num) < y * (↑dl.scale.den * ↑dr.scale.num)) ↔ x < y := fun x y =>
          ⟨fun h => by
             by_cases hlt : x < y
             · exact hlt
             · have hle : y ≤ x := by omega
               have := Int.mul_le_mul_of_nonneg_right hle (Int.le_of_lt hK_pos)
               omega,
           fun h => Int.mul_lt_mul_of_pos_right h hK_pos⟩
        have hltD_iff : ∀ (x y : Int),
            (x * ↑plan.scale.den < y * ↑plan.scale.den) ↔ x < y := fun x y =>
          ⟨fun h => by
             by_cases hlt : x < y
             · exact hlt
             · have hle : y ≤ x := by omega
               have := Int.mul_le_mul_of_nonneg_right hle (Int.le_of_lt hD_pos)
               omega,
           fun h => Int.mul_lt_mul_of_pos_right h hD_pos⟩
        have heq_iff : (vl * ↑plan.scale.num = vr * ↑plan.scale.den) ↔
            (vl * ↑dl.scale.num * ↑dr.scale.den = vr * ↑dr.scale.num * ↑dl.scale.den) := by
          constructor
          · intro he
            have hmul : (vl * ↑plan.scale.num) * (↑dl.scale.den * ↑dr.scale.num) =
                (vr * ↑plan.scale.den) * (↑dl.scale.den * ↑dr.scale.num) := by rw [he]
            rw [hL_id, hR_id] at hmul
            exact Int.eq_of_mul_eq_mul_right (by omega) hmul
          · intro he
            have hmul : (vl * ↑dl.scale.num * ↑dr.scale.den) * ↑plan.scale.den =
                (vr * ↑dr.scale.num * ↑dl.scale.den) * ↑plan.scale.den := by rw [he]
            rw [← hL_id, ← hR_id] at hmul
            exact Int.eq_of_mul_eq_mul_right (by omega) hmul
        have hlt_main : (vl * ↑plan.scale.num < vr * ↑plan.scale.den) ↔
            (vl * ↑dl.scale.num * ↑dr.scale.den < vr * ↑dr.scale.num * ↑dl.scale.den) := by
          rw [← hlt_iff (vl * ↑plan.scale.num) (vr * ↑plan.scale.den), hL_id, hR_id, hltD_iff]
        have hgt_main : (vr * ↑plan.scale.den < vl * ↑plan.scale.num) ↔
            (vr * ↑dr.scale.num * ↑dl.scale.den < vl * ↑dl.scale.num * ↑dr.scale.den) := by
          rw [← hlt_iff (vr * ↑plan.scale.den) (vl * ↑plan.scale.num), hL_id, hR_id, hltD_iff]
        cases cc <;> simp only [evalIntCmp, evalQCmp, Q.equiv, Q.lt, Q.le, Q.mul, Q.ofInt, QPos.toQ,
          Nat.one_mul]
        · exact heq_iff
        · exact not_congr heq_iff
        · exact hlt_main
        · constructor <;> intro h
          · rcases Int.lt_or_eq_of_le h with hlt | heq
            · exact Int.le_of_lt (hlt_main.mp hlt)
            · exact Int.le_of_eq (heq_iff.mp heq)
          · rcases Int.lt_or_eq_of_le h with hlt | heq
            · exact Int.le_of_lt (hlt_main.mpr hlt)
            · exact Int.le_of_eq (heq_iff.mpr heq)
        · exact hgt_main
        · constructor <;> intro h
          · rcases Int.lt_or_eq_of_le h with hlt | heq
            · exact Int.le_of_lt (hgt_main.mp hlt)
            · exact Int.le_of_eq (heq_iff.mp heq.symm).symm
          · rcases Int.lt_or_eq_of_le h with hlt | heq
            · exact Int.le_of_lt (hgt_main.mpr hlt)
            · exact Int.le_of_eq (heq_iff.mpr heq.symm).symm
      · cases hOk

/-! ### Exact Affine Temperature Conversions (`degC ↔ K ↔ degF`) -/

def Q_27315_100 : Q := Q.mkPos 27315 100 (by omega)
def Q_5_9       : Q := Q.mkPos 5 9 (by omega)
def Q_9_5       : Q := Q.mkPos 9 5 (by omega)
def Q_32        : Q := Q.ofInt 32

/-- Exact rational affine temperature conversions matching `emit_f64_rescale`
    (`static_units_algebra.zed`, lines 208–217). -/
def degCToK (c : Q) : Q := Q.add c Q_27315_100
def kToDegC (k : Q) : Q := Q.sub k Q_27315_100
def degFToK (f : Q) : Q := Q.add (Q.mul (Q.sub f Q_32) Q_5_9) Q_27315_100
def kToDegF (k : Q) : Q := Q.add (Q.mul (Q.sub k Q_27315_100) Q_9_5) Q_32

theorem affine_degC_K_roundtrip (c : Q) : kToDegC (degCToK c) ≈ c := by
  unfold kToDegC degCToK Q.sub
  have h1 := Q.add_assoc c Q_27315_100 (Q.neg Q_27315_100)
  have h2 := Q.add_congr (Q.equiv_refl c) (Q.add_neg Q_27315_100)
  exact Q.equiv_trans h1 (Q.equiv_trans h2 (Q.add_zero c))

theorem affine_K_degC_roundtrip (k : Q) : degCToK (kToDegC k) ≈ k := by
  unfold degCToK kToDegC Q.sub
  have h1 := Q.add_assoc k (Q.neg Q_27315_100) Q_27315_100
  have h2 := Q.add_congr (Q.equiv_refl k) (Q.neg_add Q_27315_100)
  exact Q.equiv_trans h1 (Q.equiv_trans h2 (Q.add_zero k))

theorem affine_degF_K_roundtrip (f : Q) : kToDegF (degFToK f) ≈ f := by
  unfold kToDegF degFToK
  have h1 : Q.sub (Q.add (Q.mul (Q.sub f Q_32) Q_5_9) Q_27315_100) Q_27315_100 ≈
      Q.mul (Q.sub f Q_32) Q_5_9 := by
    unfold Q.sub
    exact Q.equiv_trans (Q.add_assoc _ Q_27315_100 (Q.neg Q_27315_100))
      (Q.equiv_trans (Q.add_congr (Q.equiv_refl _) (Q.add_neg Q_27315_100)) (Q.add_zero _))
  have h59 : Q.mul Q_5_9 Q_9_5 ≈ Q.one := by
    unfold Q.equiv Q.mul Q_5_9 Q_9_5 Q.mkPos Q.one Q.ofInt
    decide
  have h2 : Q.mul (Q.sub (Q.add (Q.mul (Q.sub f Q_32) Q_5_9) Q_27315_100) Q_27315_100) Q_9_5 ≈
      Q.sub f Q_32 := by
    have s1 := Q.mul_congr h1 (Q.equiv_refl Q_9_5)
    have s2 := Q.mul_assoc (Q.sub f Q_32) Q_5_9 Q_9_5
    have s3 := Q.mul_congr (Q.equiv_refl (Q.sub f Q_32)) h59
    exact Q.equiv_trans s1 (Q.equiv_trans s2 (Q.equiv_trans s3 (Q.mul_one _)))
  have h3 := Q.add_congr h2 (Q.equiv_refl Q_32)
  have h4 : Q.add (Q.sub f Q_32) Q_32 ≈ f := by
    unfold Q.sub
    exact Q.equiv_trans (Q.add_assoc f (Q.neg Q_32) Q_32)
      (Q.equiv_trans (Q.add_congr (Q.equiv_refl f) (Q.neg_add Q_32)) (Q.add_zero f))
  exact Q.equiv_trans h3 h4

theorem affine_freezing_boiling_witnesses :
    kToDegF (degCToK Q.zero) ≈ Q_32 ∧
    kToDegF (degCToK (Q.ofInt 100)) ≈ Q.ofInt 212 := by
  constructor
  · unfold kToDegF degCToK Q_27315_100 Q_9_5 Q_32 Q.equiv Q.add Q.sub Q.neg Q.mul Q.mkPos Q.zero Q.ofInt
    decide
  · unfold kToDegF degCToK Q_27315_100 Q_9_5 Q_32 Q.equiv Q.add Q.sub Q.neg Q.mul Q.mkPos Q.ofInt
    decide


/-! ============================================================================
    SECTION 6: HURWITZ ALGEBRA TYPE SYSTEM, IR SIGN ANALYSIS, & `checkHurwitzOp` (C36)
    ============================================================================ -/

/-- All 6 Hurwitz division algebra struct tags in Stage 1 (`lower_num_alg_check.zed`,
    lines 14–23): `complex`/`quat`/`oct` over `int` or `f64`. -/
inductive HurwitzTag where
  | algCI   -- __AlgCI: Gaussian integer (dim 2, int)
  | algCF   -- __AlgCF: Float complex   (dim 2, f64)
  | algQI   -- __AlgQI: Integer quat    (dim 4, int)
  | algQF   -- __AlgQF: Float quat      (dim 4, f64)
  | algOI   -- __AlgOI: Integer oct     (dim 8, int)
  | algOF   -- __AlgOF: Float oct       (dim 8, f64)
  deriving DecidableEq, Repr

def HurwitzTag.isInt : HurwitzTag → Bool
  | .algCI | .algQI | .algOI => true
  | .algCF | .algQF | .algOF => false

def HurwitzTag.dim : HurwitzTag → Nat
  | .algCI | .algCF => 2
  | .algQI | .algQF => 4
  | .algOI | .algOF => 8

/-- Stage 1 type universe relevant to Hurwitz builtins and failure-atom unions. -/
inductive S1Type where
  | tInt
  | tF64
  | tBool
  | tAny
  | tHurwitz    (tag : HurwitzTag)
  | tOtherStruct (name : String)
  | tAtom       (name : String)
  | tTagged     (base : S1Type) (atoms : List String)
  deriving DecidableEq, Repr

def hurwitzTagOf : S1Type → Option HurwitzTag
  | .tHurwitz tag => some tag
  | _             => none

def hurwitzIsIntOpt : Option HurwitzTag → Bool
  | some t => t.isInt
  | none   => false

/-! ### Static IR Sign Analyzers (`is_known_neg_i64` & `is_known_nonneg_i64`) -/

/-- Minimal Low-ZIR SSA instruction model covering `IR[#const_i64]`, `IR[#neg]`,
    `IR[#sub]`, and arbitrary dynamic instructions (`dynamic`). -/
inductive IrInst where
  | constI64 (imm : Int)
  | neg      (arg : Nat)
  | sub      (lhs rhs : Nat)
  | dynamic  (val : Int)
  deriving DecidableEq, Repr

/-- An IR builder is an array/list of SSA instructions indexed by value ID `v : Nat`. -/
abbrev IrTable := List IrInst

/-- Operational evaluation of SSA value `v` in `b` (exact single-step for constants,
    unary neg of constant, sub of constants, and dynamic runtime values). -/
def evalIrVal (b : IrTable) (v : Nat) : Option Int :=
  match b[v]? with
  | none => none
  | some (.constI64 k) => some k
  | some (.dynamic k)  => some k
  | some (.neg a) =>
    match b[a]? with
    | some (.constI64 k) => some (-k)
    | some (.dynamic k)  => some (-k)
    | _                  => none
  | some (.sub a c) =>
    match b[a]?, b[c]? with
    | some (.constI64 ka), some (.constI64 kc) => some (ka - kc)
    | some (.constI64 ka), some (.dynamic kc)  => some (ka - kc)
    | some (.dynamic ka),  some (.constI64 kc) => some (ka - kc)
    | some (.dynamic ka),  some (.dynamic kc)  => some (ka - kc)
    | _, _ => none

/-- Exact model of `is_known_neg_i64` (`lower_num_alg_check.zed`, lines 28–41). -/
def isKnownNegI64 (b : IrTable) (v : Nat) : Bool :=
  match b[v]? with
  | some (.constI64 k) => k < 0
  | some (.neg a) =>
    match b[a]? with
    | some (.constI64 k) => k > 0
    | _                  => false
  | some (.sub a c) =>
    match b[a]?, b[c]? with
    | some (.constI64 ka), some (.constI64 kc) => ka < kc
    | _, _ => false
  | _ => false

/-- Exact model of `is_known_nonneg_i64` (`lower_num_alg.zed`, lines 206–219). -/
def isKnownNonnegI64 (b : IrTable) (v : Nat) : Bool :=
  match b[v]? with
  | some (.constI64 k) => k ≥ 0
  | some (.neg a) =>
    match b[a]? with
    | some (.constI64 k) => k ≤ 0
    | _                  => false
  | some (.sub a c) =>
    match b[a]?, b[c]? with
    | some (.constI64 ka), some (.constI64 kc) => ka ≥ kc
    | _, _ => false
  | _ => false

/-- Soundness of `isKnownNegI64`: whenever it returns `true`, the SSA value
    evaluates to a strictly negative integer `k < 0`. -/
theorem isKnownNegI64_sound {b : IrTable} {v : Nat}
    (h : isKnownNegI64 b v = true) :
    ∃ k, evalIrVal b v = some k ∧ k < 0 := by
  unfold isKnownNegI64 at h
  unfold evalIrVal
  cases hv : b[v]? with
  | none => simp [hv] at h
  | some inst =>
    simp only [hv] at h ⊢
    cases inst with
    | constI64 k =>
      simp only [decide_eq_true_eq] at h
      exact ⟨k, rfl, h⟩
    | neg a =>
      cases ha : b[a]? with
      | none => simp [ha] at h
      | some ia =>
        simp only [ha] at h ⊢
        cases ia with
        | constI64 k =>
          simp only [decide_eq_true_eq] at h
          exact ⟨-k, rfl, by omega⟩
        | neg _ => simp at h
        | sub _ _ => simp at h
        | dynamic _ => simp at h
    | sub a c =>
      cases ha : b[a]? with
      | none => simp [ha] at h
      | some ia =>
        cases hc : b[c]? with
        | none => simp [ha, hc] at h
        | some ic =>
          simp only [ha, hc] at h ⊢
          cases ia <;> cases ic <;> simp only [decide_eq_true_eq] at h ⊢
          · rename_i ka kc; exact ⟨ka - kc, rfl, by omega⟩
          all_goals contradiction
    | dynamic _ => simp at h

/-- Soundness of `isKnownNonnegI64`: whenever it returns `true`, the SSA value
    evaluates to a non-negative integer `k ≥ 0`. -/
theorem isKnownNonnegI64_sound {b : IrTable} {v : Nat}
    (h : isKnownNonnegI64 b v = true) :
    ∃ k, evalIrVal b v = some k ∧ k ≥ 0 := by
  unfold isKnownNonnegI64 at h
  unfold evalIrVal
  cases hv : b[v]? with
  | none => simp [hv] at h
  | some inst =>
    simp only [hv] at h ⊢
    cases inst with
    | constI64 k =>
      simp only [decide_eq_true_eq] at h
      exact ⟨k, rfl, h⟩
    | neg a =>
      cases ha : b[a]? with
      | none => simp [ha] at h
      | some ia =>
        simp only [ha] at h ⊢
        cases ia with
        | constI64 k =>
          simp only [decide_eq_true_eq] at h
          exact ⟨-k, rfl, by omega⟩
        | neg _ => simp at h
        | sub _ _ => simp at h
        | dynamic _ => simp at h
    | sub a c =>
      cases ha : b[a]? with
      | none => simp [ha] at h
      | some ia =>
        cases hc : b[c]? with
        | none => simp [ha, hc] at h
        | some ic =>
          simp only [ha, hc] at h ⊢
          cases ia <;> cases ic <;> simp only [decide_eq_true_eq] at h ⊢
          · rename_i ka kc; exact ⟨ka - kc, rfl, by omega⟩
          all_goals contradiction
    | dynamic _ => simp at h

/-- **STRICT MUTUAL EXCLUSION**: No SSA value can simultaneously be classified as
    `isKnownNegI64` and `isKnownNonnegI64`. -/
theorem isKnownNeg_nonneg_disjoint (b : IrTable) (v : Nat) :
    ¬(isKnownNegI64 b v = true ∧ isKnownNonnegI64 b v = true) := by
  rintro ⟨hNeg, hNonneg⟩
  rcases isKnownNegI64_sound hNeg with ⟨k1, he1, hlt⟩
  rcases isKnownNonnegI64_sound hNonneg with ⟨k2, he2, hge⟩
  have heq : k1 = k2 := Option.some.inj (he1.symm.trans he2)
  omega

/-- Contrapositive: if `evalIrVal b v = some k` with `k < 0`, then
    `isKnownNonnegI64 b v` MUST be `false` (so `emit_int_alg_pow_checked` is guaranteed
    to emit the runtime guard whenever a negative exponent is not already statically
    rejected). -/
theorem neg_eval_implies_not_known_nonneg {b : IrTable} {v : Nat} {k : Int}
    (hev : evalIrVal b v = some k) (hneg : k < 0) :
    isKnownNonnegI64 b v = false := by
  cases h : isKnownNonnegI64 b v
  · rfl
  · rcases isKnownNonnegI64_sound h with ⟨k2, hev2, hge⟩
    have heq : k = k2 := Option.some.inj (hev.symm.trans hev2)
    omega

/-! ### Complete Static Hurwitz Builtin Checker (`check_hurwitz_op`, C36) -/

/-- All Hurwitz algebra builtin names checked in `lower_num_alg_check.zed`. -/
inductive HurwitzOp where
  | algAbs | cexp | csqrt | clog | cpow | inv | algNeg | conj
  | algAdd | algSub | algMul | algEq | algDiv | algScale | algPow
  | otherOp
  deriving DecidableEq, Repr

/-- Compile-time outcomes of `check_hurwitz_op` (`lower_num_alg_check.zed`, lines 44–99). -/
inductive HurwitzCheckRes where
  | ok
  | notAlg
  | errAlgInvalidOp
  | errTypeMismatch
  deriving DecidableEq, Repr

/-- Exact model of `check_hurwitz_op` from `zed/selfhost/stage1_driver/lower_num_alg_check.zed`. -/
def checkHurwitzOp (b : IrTable) (op : HurwitzOp) (arity : Nat)
    (t0 t1 : S1Type) (expValIdx : Option Nat) : HurwitzCheckRes :=
  let s0 := hurwitzTagOf t0
  let s1 := hurwitzTagOf t1
  let a0 := s0.isSome || (t0 == .tAny)
  let a1 := s1.isSome || (t1 == .tAny)
  match op, arity with
  | .algAbs, 1 =>
    if (s0.isSome && !hurwitzIsIntOpt s0) || (t0 == .tAny) then .ok else .errAlgInvalidOp
  | .cexp, 1 =>
    if s0 == some .algCF || t0 == .tAny then .ok else .errAlgInvalidOp
  | .csqrt, 1 | .clog, 1 =>
    if s0 == some .algCF then .ok
    else if s0.isSome || (t0 != .tF64 && t0 != .tAny) then .errAlgInvalidOp
    else .notAlg
  | .cpow, 2 =>
    if (s0 == some .algCF || t0 == .tAny) && (s1 == some .algCF || t1 == .tAny) then .ok
    else .errAlgInvalidOp
  | .inv, 1 =>
    if s0.isNone then .notAlg
    else if hurwitzIsIntOpt s0 then .errAlgInvalidOp
    else .ok
  | .algNeg, 1 | .conj, 1 =>
    if a0 then .ok else .errAlgInvalidOp
  | .algAdd, 2 | .algSub, 2 | .algMul, 2 | .algEq, 2 =>
    if !a0 || !a1 then .errAlgInvalidOp
    else match s0, s1 with
      | some k0, some k1 => if k0 != k1 then .errTypeMismatch else .ok
      | _, _ => .ok
  | .algDiv, 2 =>
    if s0.isNone && s1.isNone && (t0 == .tInt || t0 == .tAny) && (t1 == .tInt || t1 == .tAny) then
      .notAlg
    else if !a0 || !a1 || hurwitzIsIntOpt s0 || hurwitzIsIntOpt s1 then
      .errAlgInvalidOp
    else match s0, s1 with
      | some k0, some k1 => if k0 != k1 then .errTypeMismatch else .ok
      | _, _ => .ok
  | .algScale, 2 =>
    if !a0 then .errAlgInvalidOp
    else match s0 with
      | some k0 =>
        let expected := if k0.isInt then S1Type.tInt else S1Type.tF64
        if t1 != expected && t1 != .tAny then .errTypeMismatch else .ok
      | none => .ok
  | .algPow, 2 =>
    let negE := match expValIdx with | some ev => isKnownNegI64 b ev | none => false
    if !a0 then .errAlgInvalidOp
    else if t1 != .tInt && t1 != .tAny then .errTypeMismatch
    else if hurwitzIsIntOpt s0 && negE then .errAlgInvalidOp
    else .ok
  | _, _ => .notAlg

/-- Soundness of `checkHurwitzOp` for `alg_pow`:
    Whenever `checkHurwitzOp b .algPow 2 t0 t1 expIdx = .ok`, ALL three C36 invariants hold:
    1. Operand `t0` is a Hurwitz algebra type or `#any`.
    2. Exponent `t1` is `#int` or `#any`.
    3. If `t0` is an integer Hurwitz algebra (`__AlgCI`/`__AlgQI`/`__AlgOI`) and
       `expIdx = some ev`, then `isKnownNegI64 b ev = false`. -/
theorem checkHurwitzOp_algPow_sound {b : IrTable} {t0 t1 : S1Type} {expIdx : Option Nat}
    (hOk : checkHurwitzOp b .algPow 2 t0 t1 expIdx = .ok) :
    ((∃ tag, t0 = .tHurwitz tag) ∨ t0 = .tAny) ∧
    (t1 = .tInt ∨ t1 = .tAny) ∧
    (∀ tag ev, t0 = .tHurwitz tag → tag.isInt = true → expIdx = some ev →
      isKnownNegI64 b ev = false) := by
  simp only [checkHurwitzOp] at hOk
  by_cases ha0 : (!((hurwitzTagOf t0).isSome || t0 == .tAny)) = true
  · simp [ha0] at hOk
  · simp only [ha0] at hOk
    by_cases ht1 : (t1 != .tInt && t1 != .tAny) = true
    · simp [ht1] at hOk
    · simp only [ht1] at hOk
      refine ⟨?_, ?_, ?_⟩
      · cases t0 with
        | tHurwitz tag => exact Or.inl ⟨tag, rfl⟩
        | tAny => exact Or.inr rfl
        | tInt | tF64 | tBool | tOtherStruct _ | tAtom _ | tTagged _ _ =>
          simp [hurwitzTagOf] at ha0
      · cases t1 with
        | tInt => exact Or.inl rfl
        | tAny => exact Or.inr rfl
        | tF64 | tBool | tHurwitz _ | tOtherStruct _ | tAtom _ | tTagged _ _ =>
          simp at ht1
      · intro tag ev ht0 hisInt hexp
        subst ht0; subst hexp
        simp only [hurwitzTagOf, hurwitzIsIntOpt, hisInt, Bool.true_and] at hOk
        cases hneg : isKnownNegI64 b ev
        · rfl
        · simp [hneg] at hOk

/-- Rejection of non-algebra base operand in `alg_pow`. -/
theorem checkHurwitzOp_algPow_rejects_non_alg (b : IrTable) (t0 t1 : S1Type) (expIdx : Option Nat)
    (hNotAlg : hurwitzTagOf t0 = none) (hNotAny : t0 ≠ .tAny) :
    checkHurwitzOp b .algPow 2 t0 t1 expIdx = .errAlgInvalidOp := by
  unfold checkHurwitzOp
  have hbeq : (t0 == .tAny) = false := beq_false_of_ne hNotAny
  simp [hNotAlg, hbeq]

/-- Rejection of non-integer exponent in `alg_pow`. -/
theorem checkHurwitzOp_algPow_rejects_non_int_exp (b : IrTable) (tag : HurwitzTag)
    (t1 : S1Type) (expIdx : Option Nat) (hNotInt : t1 ≠ .tInt) (hNotAny : t1 ≠ .tAny) :
    checkHurwitzOp b .algPow 2 (.tHurwitz tag) t1 expIdx = .errTypeMismatch := by
  unfold checkHurwitzOp
  have hb1 : (t1 != .tInt) = true := bne_iff_ne.mpr hNotInt
  have hb2 : (t1 != .tAny) = true := bne_iff_ne.mpr hNotAny
  simp [hurwitzTagOf, hb1, hb2]

/-- Static rejection of statically-negative exponent on integer Hurwitz algebra. -/
theorem checkHurwitzOp_algPow_rejects_int_known_neg (b : IrTable) (tag : HurwitzTag)
    (ev : Nat) (hInt : tag.isInt = true) (hNeg : isKnownNegI64 b ev = true) :
    checkHurwitzOp b .algPow 2 (.tHurwitz tag) .tInt (some ev) = .errAlgInvalidOp := by
  unfold checkHurwitzOp
  simp [hurwitzTagOf, hurwitzIsIntOpt, hInt, hNeg]

/-- Float Hurwitz algebras (`__AlgCF`, `__AlgQF`, `__AlgOF`) accept negative integer
    exponents in `alg_pow` (computed via `inv(a)^|n|`). -/
theorem checkHurwitzOp_algPow_accepts_float_neg (b : IrTable) (tag : HurwitzTag)
    (ev : Nat) (hFloat : tag.isInt = false) :
    checkHurwitzOp b .algPow 2 (.tHurwitz tag) .tInt (some ev) = .ok := by
  unfold checkHurwitzOp
  simp [hurwitzTagOf, hurwitzIsIntOpt, hFloat]

/-- Binary Hurwitz ops (`alg_add`, `alg_sub`, `alg_mul`, `alg_eq`) reject mismatched
    Hurwitz kinds/dimensions (e.g. `complex(int)` vs `quat(int)` or `complex(f64)`). -/
theorem checkHurwitzOp_binop_rejects_mismatch (b : IrTable) (t0 t1 : HurwitzTag)
    (hne : t0 ≠ t1) :
    checkHurwitzOp b .algAdd 2 (.tHurwitz t0) (.tHurwitz t1) none = .errTypeMismatch ∧
    checkHurwitzOp b .algMul 2 (.tHurwitz t0) (.tHurwitz t1) none = .errTypeMismatch := by
  have hb : (t0 != t1) = true := bne_iff_ne.mpr hne
  constructor <;> simp [checkHurwitzOp, hurwitzTagOf, hb]

/-! ============================================================================
    SECTION 7: DYNAMIC GUARD, ZERO-SILENT-CLAMP, & HURWITZ BINARY SQUARING (C36)
    ============================================================================ -/

/-- Lowering strategy selected by `lower_hurwitz_builtin` (`lower_num_alg.zed`, line 282)
    for `alg_pow` after `checkHurwitzOp` succeeds. -/
inductive AlgPowLowerPlan where
  | checkedIntPow (tag : HurwitzTag)   -- emits `exp < 0` branch → `#invalidExponent`
  | directIntPow  (tag : HurwitzTag)   -- statically proven `exp ≥ 0` → direct `s1_alg_binary(3)`
  | floatPow      (tag : HurwitzTag)   -- float carrier → `inv(a)^|n|` if `n < 0`
  deriving DecidableEq, Repr

/-- Exact lowering decision in `lower_num_alg.zed` line 282:
    `if c == "alg_pow" && hurwitz_is_int(sn0) && !is_known_nonneg_i64(e1.b, w1)` -/
def planAlgPowLowering (b : IrTable) (tag : HurwitzTag) (expIdx : Nat) : AlgPowLowerPlan :=
  if tag.isInt then
    if !isKnownNonnegI64 b expIdx then .checkedIntPow tag
    else .directIntPow tag
  else .floatPow tag

/-- Return type produced by `planAlgPowLowering`. -/
def AlgPowLowerPlan.resultType : AlgPowLowerPlan → S1Type
  | .checkedIntPow tag => .tTagged (.tHurwitz tag) ["invalidExponent"]
  | .directIntPow tag  => .tHurwitz tag
  | .floatPow tag      => .tHurwitz tag

/-- Runtime execution outcome of an integer Hurwitz `alg_pow` call. -/
inductive IntPowRuntimeOutcome (α : Type) where
  | val            (x : α)
  | invalidExponent
  | silentClampBug (x : α)   -- represents reaching `rt_shim.c`'s `n < 0 ? 0 : n` clamp!
  deriving DecidableEq, Repr

/-- Operational semantics of the lowered IR for integer Hurwitz `alg_pow`:
    - `checkedIntPow`: checks `e < 0` first; if `e < 0`, returns `.invalidExponent`
      (NEVER calls `s1_alg_binary`); if `e ≥ 0`, calls `powFn a e.toNat`.
    - `directIntPow`: calls `s1_alg_binary` directly; if `e < 0`, models the
      `rt_shim.c` silent clamp (`silentClampBug oneVal`). -/
def execIntAlgPow {α : Type} (oneVal : α) (powFn : α → Nat → α)
    (plan : AlgPowLowerPlan) (a : α) (e : Int) : IntPowRuntimeOutcome α :=
  match plan with
  | .checkedIntPow _ =>
    if e < 0 then .invalidExponent else .val (powFn a e.toNat)
  | .directIntPow _ =>
    if e < 0 then .silentClampBug oneVal else .val (powFn a e.toNat)
  | .floatPow _ =>
    .val (powFn a e.toNat)

/-- **ZERO-SILENT-CLAMP THEOREM (C36 Core Safety)**:
    For ANY integer Hurwitz algebra `tag` (`__AlgCI`, `__AlgQI`, `__AlgOI`), ANY IR
    table `b`, and ANY exponent SSA value `expIdx` evaluating to `e : Int`:
    1. If `e < 0`, the lowered execution NEVER triggers `silentClampBug` — it MUST
       either be rejected at compile time by `checkHurwitzOp` or return
       `.invalidExponent` dynamically at runtime!
    2. If `e ≥ 0`, the lowered execution ALWAYS returns `.val (powFn a e.toNat)`
       (exact mathematical power, whether checked or direct). -/
theorem int_alg_pow_zero_silent_clamp {α : Type} (oneVal : α) (powFn : α → Nat → α)
    (b : IrTable) (tag : HurwitzTag) (expIdx : Nat) (a : α) (e : Int)
    (hInt : tag.isInt = true)
    (hEval : evalIrVal b expIdx = some e) :
    (e < 0 → execIntAlgPow oneVal powFn (planAlgPowLowering b tag expIdx) a e = .invalidExponent) ∧
    (e ≥ 0 → execIntAlgPow oneVal powFn (planAlgPowLowering b tag expIdx) a e = .val (powFn a e.toNat)) := by
  constructor
  · intro hNeg
    have hNotNonneg := neg_eval_implies_not_known_nonneg hEval hNeg
    unfold planAlgPowLowering
    simp only [hInt, hNotNonneg, Bool.not_false, ↓reduceIte, execIntAlgPow, hNeg]
  · intro hGe
    have hNotLt : ¬(e < 0) := by omega
    unfold planAlgPowLowering
    simp only [hInt, ↓reduceIte]
    cases isKnownNonnegI64 b expIdx <;> simp [execIntAlgPow, hNotLt]

/-! ### Wild-Discard `#invalidExponent` Propagation (`propagate_wild_atoms`, C36) -/

/-- Exact list of failure atoms enforced by `WILD_FAIL_LIST` in `lower_num_alg.zed`
    (lines 300–301). -/
def isWildFailAtom (a : String) : Bool :=
  a == "invalidExponent" || a == "outOfBounds" || a == "divByZero" ||
  a == "notFound" || a == "empty" || a == "badEncoding" ||
  a == "permissionDenied" || a == "ioError" || a == "eof" ||
  a == "invalidUtf8" || a == "lost"

def extractAtoms : S1Type → List String
  | .tAtom a        => [a]
  | .tTagged _ ats  => ats
  | _               => []

/-- Exact model of `propagate_wild_atoms` (`lower_num_alg.zed`, lines 306–335):
    discarding a tagged value (`_ = expr`) rejects any unhandled failure atom in
    `WILD_FAIL_LIST` that is absent from the enclosing function's return type. -/
inductive WildPropResult where
  | okPropagate
  | errUnhandledFailure (atom : String)
  deriving DecidableEq, Repr

def checkWildDiscard (retType exprType : S1Type) : WildPropResult :=
  let retAtoms := extractAtoms retType
  let exprAtoms := extractAtoms exprType
  match exprAtoms.find? (fun a => isWildFailAtom a && !retAtoms.contains a) with
  | some unh => .errUnhandledFailure unh
  | none     => .okPropagate

/-- Discarding a checked integer `alg_pow` in a function that does NOT declare
    `#invalidExponent` in its return type is ALWAYS rejected with
    `errUnhandledFailure "invalidExponent"`. -/
theorem wild_discard_rejects_unhandled_invalidExponent (tag : HurwitzTag) (retType : S1Type)
    (hNoRet : (extractAtoms retType).contains "invalidExponent" = false) :
    checkWildDiscard retType (AlgPowLowerPlan.checkedIntPow tag).resultType =
      .errUnhandledFailure "invalidExponent" := by
  unfold checkWildDiscard AlgPowLowerPlan.resultType
  have hEx : extractAtoms (.tTagged (.tHurwitz tag) ["invalidExponent"]) = ["invalidExponent"] := rfl
  have hf : isWildFailAtom "invalidExponent" = true := by decide
  dsimp only
  rw [hEx]
  simp only [List.find?, hf, hNoRet]
  rfl

/-- Discarding a checked integer `alg_pow` in a function whose return type includes
    `#invalidExponent` propagates cleanly (`okPropagate`). -/
theorem wild_discard_propagates_when_declared (tag : HurwitzTag) (retBase : S1Type) :
    checkWildDiscard (.tTagged retBase ["invalidExponent"])
      (AlgPowLowerPlan.checkedIntPow tag).resultType = .okPropagate := by
  unfold checkWildDiscard AlgPowLowerPlan.resultType
  simp [extractAtoms, isWildFailAtom]

/-! ### Cayley-Dickson Hurwitz Algebras: Complex, Quaternion, & Non-Associative Octonion -/

/-- Exact iterative binary exponentiation-by-squaring loop matching `rt_shim.c`
    (`op == 3: alg_pow`, lines 17277–17287), parameterized over any magma `(α, one, mul)`. -/
def powBinLoop {α : Type} (mul : α → α → α) : Nat → α → α → α
  | 0, acc, _ => acc
  | n + 1, acc, base =>
    let n' := (n + 1) / 2
    let acc' := if (n + 1) % 2 == 1 then mul acc base else acc
    let base' := if n' > 0 then mul base base else base
    powBinLoop mul n' acc' base'
termination_by n => n
decreasing_by
  exact Nat.div_lt_self (Nat.succ_pos n) (by decide)

def powBin {α : Type} (one : α) (mul : α → α → α) (x : α) (n : Nat) : α :=
  powBinLoop mul n one x

/-- Naive recursive power specification `x^0 = 1, x^(n+1) = x * x^n`. -/
def powSpec {α : Type} (one : α) (mul : α → α → α) (x : α) : Nat → α
  | 0     => one
  | n + 1 => mul x (powSpec one mul x n)

/-- **GENERAL POWER-ASSOCIATIVE BINARY SQUARING EXACTNESS THEOREM**:
    Notice that Octonions are **NOT associative** in general (`(a*b)*c ≠ a*(b*c)`),
    so a standard monoid proof does NOT cover Octonions!
    Instead, `powBin` is exact for ANY unital magma `(α, one, mul)` whose single-generator
    powers satisfy:
      1. `mul one y = y` and `mul y one = y`
      2. Power-additivity: `mul (powSpec x m) (powSpec x n) = powSpec x (m + n)`
    This single theorem simultaneously proves `rt_shim.c` binary squaring exactness
    for Complex (`__AlgCI`), Quaternion (`__AlgQI`), AND Non-Associative Octonion (`__AlgOI`)! -/
theorem powBinLoop_power_assoc_exact {α : Type} (one : α) (mul : α → α → α) (x : α)
    (_hOneL : ∀ y, mul one y = y)
    (hPowAdd : ∀ m n, mul (powSpec one mul x m) (powSpec one mul x n) = powSpec one mul x (m + n)) :
    ∀ (n a k : Nat),
      powBinLoop mul n (powSpec one mul x a) (powSpec one mul x k) =
        powSpec one mul x (a + n * k) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a k
    cases n with
    | zero =>
      simp [powBinLoop]
    | succ m =>
      unfold powBinLoop
      dsimp only
      have hlt : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by decide)
      by_cases hodd : (m + 1) % 2 = 1
      · have hbeq : ((m + 1) % 2 == 1) = true := beq_iff_eq.mpr hodd
        simp only [hbeq, ↓reduceIte]
        rw [hPowAdd a k]
        by_cases hgt : (m + 1) / 2 > 0
        · simp only [hgt, ↓reduceIte]
          rw [hPowAdd k k]
          rw [ih ((m + 1) / 2) hlt (a + k) (k + k)]
          congr 1
          have hdiv : 2 * ((m + 1) / 2) + 1 = m + 1 := by omega
          have hmul : (m + 1) / 2 * (k + k) = 2 * ((m + 1) / 2) * k := by
            calc
              (m + 1) / 2 * (k + k) = (m + 1) / 2 * (2 * k) := by
                have : k + k = 2 * k := by omega
                rw [this]
              _ = ((m + 1) / 2 * 2) * k := (Nat.mul_assoc _ _ _).symm
              _ = 2 * ((m + 1) / 2) * k := by rw [Nat.mul_comm ((m + 1) / 2) 2]
          calc
            a + k + (m + 1) / 2 * (k + k)
                = a + k + 2 * ((m + 1) / 2) * k := by rw [hmul]
            _ = a + (2 * ((m + 1) / 2) * k + k) := by omega
            _ = a + (2 * ((m + 1) / 2) + 1) * k := by
                  rw [Nat.add_mul, Nat.one_mul]
            _ = a + (m + 1) * k := by rw [hdiv]
        · have hm0 : m = 0 := by omega
          subst hm0
          simp [powBinLoop]
      · have heven : (m + 1) % 2 = 0 := by omega
        have hbeq : ((m + 1) % 2 == 1) = false := beq_false_of_ne hodd
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        have hgt : (m + 1) / 2 > 0 := by omega
        simp only [hgt, ↓reduceIte]
        rw [hPowAdd k k]
        rw [ih ((m + 1) / 2) hlt a (k + k)]
        congr 1
        have hdiv : 2 * ((m + 1) / 2) = m + 1 := by omega
        calc
          a + (m + 1) / 2 * (k + k)
              = a + (m + 1) / 2 * (2 * k) := by
                have : k + k = 2 * k := by omega
                rw [this]
          _ = a + ((m + 1) / 2 * 2) * k := by rw [Nat.mul_assoc]
          _ = a + (2 * ((m + 1) / 2)) * k := by rw [Nat.mul_comm ((m + 1) / 2) 2]
          _ = a + (m + 1) * k := by rw [hdiv]

theorem powBin_power_assoc_exact {α : Type} (one : α) (mul : α → α → α) (x : α)
    (hOneL : ∀ y, mul one y = y)
    (hOneR : ∀ y, mul y one = y)
    (hPowAdd : ∀ m n, mul (powSpec one mul x m) (powSpec one mul x n) = powSpec one mul x (m + n))
    (n : Nat) :
    powBin one mul x n = powSpec one mul x n := by
  have h := powBinLoop_power_assoc_exact one mul x hOneL hPowAdd n 0 1
  unfold powBin
  have h1 : powSpec one mul x 1 = x := by simp [powSpec, hOneR]
  have h0 : powSpec one mul x 0 = one := rfl
  rw [h0, h1, Nat.zero_add, Nat.mul_one] at h
  exact h

/-! ### 7.1 Gaussian Integers (`__AlgCI`, dim 2) -/

structure GaussInt where
  re : Int
  im : Int
  deriving DecidableEq, Repr

namespace GaussInt

def one : GaussInt := ⟨1, 0⟩

def mul (a b : GaussInt) : GaussInt :=
  ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩

def conj (a : GaussInt) : GaussInt :=
  ⟨a.re, -a.im⟩

def normSq (a : GaussInt) : Int :=
  a.re * a.re + a.im * a.im

theorem one_mul (a : GaussInt) : mul one a = a := by
  cases a; simp [mul, one]

theorem mul_one (a : GaussInt) : mul a one = a := by
  cases a; simp [mul, one]

theorem mul_comm (a b : GaussInt) : mul a b = mul b a := by
  rcases a with ⟨a0, a1⟩
  rcases b with ⟨b0, b1⟩
  simp only [mul]
  congr 1
  · rw [Int.mul_comm a0 b0, Int.mul_comm a1 b1]
  · rw [Int.add_comm, Int.mul_comm a0 b1, Int.mul_comm a1 b0]

theorem mul_assoc (a b c : GaussInt) : mul (mul a b) c = mul a (mul b c) := by
  cases a with | mk a0 a1 =>
  cases b with | mk b0 b1 =>
  cases c with | mk c0 c1 =>
  simp only [mul]
  congr 1
  · -- (a0*b0 - a1*b1)*c0 - (a0*b1 + a1*b0)*c1 = a0*(b0*c0 - b1*c1) - a1*(b0*c1 + b1*c0)
    have h1 : (a0 * b0 - a1 * b1) * c0 = a0 * b0 * c0 - a1 * b1 * c0 := Int.sub_mul _ _ _
    have h2 : (a0 * b1 + a1 * b0) * c1 = a0 * b1 * c1 + a1 * b0 * c1 := Int.add_mul _ _ _
    have h3 : a0 * (b0 * c0 - b1 * c1) = a0 * (b0 * c0) - a0 * (b1 * c1) := Int.mul_sub _ _ _
    have h4 : a1 * (b0 * c1 + b1 * c0) = a1 * (b0 * c1) + a1 * (b1 * c0) := Int.mul_add _ _ _
    rw [h1, h2, h3, h4, Int.mul_assoc a0, Int.mul_assoc a0, Int.mul_assoc a1, Int.mul_assoc a1]
    omega
  · have h1 : (a0 * b0 - a1 * b1) * c1 = a0 * b0 * c1 - a1 * b1 * c1 := Int.sub_mul _ _ _
    have h2 : (a0 * b1 + a1 * b0) * c0 = a0 * b1 * c0 + a1 * b0 * c0 := Int.add_mul _ _ _
    have h3 : a0 * (b0 * c1 + b1 * c0) = a0 * (b0 * c1) + a0 * (b1 * c0) := Int.mul_add _ _ _
    have h4 : a1 * (b0 * c0 - b1 * c1) = a1 * (b0 * c0) - a1 * (b1 * c1) := Int.mul_sub _ _ _
    rw [h1, h2, h3, h4, Int.mul_assoc a0, Int.mul_assoc a0, Int.mul_assoc a1, Int.mul_assoc a1]
    omega

/-- Brahmagupta-Fibonacci 2-Square Identity: `normSq(a * b) = normSq(a) * normSq(b)`. -/
theorem normSq_mul (a b : GaussInt) : normSq (mul a b) = normSq a * normSq b := by
  cases a with | mk a0 a1 =>
  cases b with | mk b0 b1 =>
  simp only [normSq, mul]
  have e1 : (a0 * b0 - a1 * b1) * (a0 * b0 - a1 * b1) =
      (a0 * b0) * (a0 * b0) - (a0 * b0) * (a1 * b1) - ((a1 * b1) * (a0 * b0) - (a1 * b1) * (a1 * b1)) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
  have e2 : (a0 * b1 + a1 * b0) * (a0 * b1 + a1 * b0) =
      (a0 * b1) * (a0 * b1) + (a0 * b1) * (a1 * b0) + ((a1 * b0) * (a0 * b1) + (a1 * b0) * (a1 * b0)) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
  have e3 : (a0 * a0 + a1 * a1) * (b0 * b0 + b1 * b1) =
      (a0 * a0) * (b0 * b0) + (a0 * a0) * (b1 * b1) + ((a1 * a1) * (b0 * b0) + (a1 * a1) * (b1 * b1)) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
  have c1 : (a0 * b0) * (a0 * b0) = (a0 * a0) * (b0 * b0) := by
    rw [Int.mul_assoc, Int.mul_left_comm b0, ← Int.mul_assoc]
  have c2 : (a1 * b1) * (a1 * b1) = (a1 * a1) * (b1 * b1) := by
    rw [Int.mul_assoc, Int.mul_left_comm b1, ← Int.mul_assoc]
  have c3 : (a0 * b1) * (a0 * b1) = (a0 * a0) * (b1 * b1) := by
    rw [Int.mul_assoc, Int.mul_left_comm b1, ← Int.mul_assoc]
  have c4 : (a1 * b0) * (a1 * b0) = (a1 * a1) * (b0 * b0) := by
    rw [Int.mul_assoc, Int.mul_left_comm b0, ← Int.mul_assoc]
  have x1 : (a0 * b0) * (a1 * b1) = (a0 * b1) * (a1 * b0) := by
    rw [Int.mul_assoc, Int.mul_assoc, Int.mul_left_comm b0 a1 b1, Int.mul_comm b0 b1, Int.mul_left_comm a1 b1 b0]
  have x2 : (a1 * b1) * (a0 * b0) = (a1 * b0) * (a0 * b1) := by
    rw [Int.mul_assoc, Int.mul_assoc, Int.mul_left_comm b1 a0 b0, Int.mul_comm b1 b0, Int.mul_left_comm a0 b0 b1]
  rw [e1, e2, e3, c1, c2, c3, c4, x1, x2]
  omega

theorem powSpec_add (x : GaussInt) (m n : Nat) :
    mul (powSpec one mul x m) (powSpec one mul x n) = powSpec one mul x (m + n) := by
  induction m with
  | zero =>
    simp only [Nat.zero_add, powSpec, one_mul]
  | succ m ih =>
    have hstep : m + 1 + n = (m + n) + 1 := by omega
    rw [hstep]
    simp only [powSpec]
    rw [mul_assoc, ih]

/-- Exactness of `rt_shim.c` binary squaring on Gaussian integers (`__AlgCI`). -/
theorem powBin_exact (x : GaussInt) (n : Nat) :
    powBin one mul x n = powSpec one mul x n :=
  powBin_power_assoc_exact one mul x one_mul mul_one (powSpec_add x) n

theorem normSq_powBin (x : GaussInt) (n : Nat) :
    normSq (powBin one mul x n) = (normSq x) ^ n := by
  rw [powBin_exact]
  induction n with
  | zero => simp [powSpec, normSq, one]
  | succ n ih =>
    simp only [powSpec, normSq_mul, ih, Int.pow_succ, Int.mul_comm]

end GaussInt

/-! ### 7.2 Lipschitz Integer Quaternions (`__AlgQI`, dim 4) -/

structure LipQuat where
  w : Int
  x : Int
  y : Int
  z : Int
  deriving DecidableEq, Repr

namespace LipQuat

def one : LipQuat := ⟨1, 0, 0, 0⟩

def mul (a b : LipQuat) : LipQuat :=
  ⟨a.w * b.w - a.x * b.x - a.y * b.y - a.z * b.z,
   a.w * b.x + a.x * b.w + a.y * b.z - a.z * b.y,
   a.w * b.y - a.x * b.z + a.y * b.w + a.z * b.x,
   a.w * b.z + a.x * b.y - a.y * b.x + a.z * b.w⟩

def normSq (a : LipQuat) : Int :=
  a.w * a.w + a.x * a.x + a.y * a.y + a.z * a.z

theorem one_mul (a : LipQuat) : mul one a = a := by
  cases a; simp [mul, one]

theorem mul_one (a : LipQuat) : mul a one = a := by
  cases a; simp [mul, one]

/-- Quaternion multiplication is associative (matching Hamilton's algebra $\mathbb{H}$). -/
theorem mul_assoc (a b c : LipQuat) : mul (mul a b) c = mul a (mul b c) := by
  cases a with | mk a0 a1 a2 a3 =>
  cases b with | mk b0 b1 b2 b3 =>
  cases c with | mk c0 c1 c2 c3 =>
  simp only [mul]
  congr 1 <;>
  · simp only [Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_sub, Int.mul_assoc]
    omega

theorem powSpec_add (x : LipQuat) (m n : Nat) :
    mul (powSpec one mul x m) (powSpec one mul x n) = powSpec one mul x (m + n) := by
  induction m with
  | zero => simp only [Nat.zero_add, powSpec, one_mul]
  | succ m ih =>
    have hstep : m + 1 + n = (m + n) + 1 := by omega
    rw [hstep]
    simp only [powSpec]
    rw [mul_assoc, ih]

/-- Exactness of `rt_shim.c` binary squaring on Lipschitz Quaternions (`__AlgQI`). -/
theorem powBin_exact (x : LipQuat) (n : Nat) :
    powBin one mul x n = powSpec one mul x n :=
  powBin_power_assoc_exact one mul x one_mul mul_one (powSpec_add x) n

/-- Non-commutativity witness for Quaternions (`i * j = k ≠ -k = j * i`). -/
theorem not_comm :
    let qi : LipQuat := ⟨0, 1, 0, 0⟩
    let qj : LipQuat := ⟨0, 0, 1, 0⟩
    mul qi qj ≠ mul qj qi := by
  decide

end LipQuat

/-! ### 7.3 Non-Associative Integer Octonions (`__AlgOI`, dim 8) & Power-Associativity -/

/-- Integer Octonion constructed via Cayley-Dickson doubling of `LipQuat`
    (`(a, b) * (c, d) = (a*c - conj(d)*b, d*a + b*conj(c))`), matching
    `s1_cd_mul_i64(8, ...)` in `rt_shim.c`. -/
structure OctInt where
  lo : LipQuat
  hi : LipQuat
  deriving DecidableEq, Repr

namespace OctInt

def qConj (q : LipQuat) : LipQuat :=
  ⟨q.w, -q.x, -q.y, -q.z⟩

def qAdd (a b : LipQuat) : LipQuat :=
  ⟨a.w + b.w, a.x + b.x, a.y + b.y, a.z + b.z⟩

def qSub (a b : LipQuat) : LipQuat :=
  ⟨a.w - b.w, a.x - b.x, a.y - b.y, a.z - b.z⟩

def qNeg (a : LipQuat) : LipQuat :=
  ⟨-a.w, -a.x, -a.y, -a.z⟩

def qScale (k : Int) (a : LipQuat) : LipQuat :=
  ⟨k * a.w, k * a.x, k * a.y, k * a.z⟩

def one : OctInt := ⟨LipQuat.one, ⟨0, 0, 0, 0⟩⟩

/-- Cayley-Dickson multiplication on Octonions (`(a, b) * (c, d) = (ac - d̄b, da + bc̄)`). -/
def mul (u v : OctInt) : OctInt :=
  ⟨qSub (LipQuat.mul u.lo v.lo) (LipQuat.mul (qConj v.hi) u.hi),
   qAdd (LipQuat.mul v.hi u.lo) (LipQuat.mul u.hi (qConj v.lo))⟩

def add (u v : OctInt) : OctInt :=
  ⟨qAdd u.lo v.lo, qAdd u.hi v.hi⟩

def scale (k : Int) (u : OctInt) : OctInt :=
  ⟨qScale k u.lo, qScale k u.hi⟩

/-- Real scalar part `2 * Re(u)` and squared norm `N(u) = |u.lo|^2 + |u.hi|^2`. -/
def trace (u : OctInt) : Int := 2 * u.lo.w

def normSq (u : OctInt) : Int :=
  LipQuat.normSq u.lo + LipQuat.normSq u.hi

theorem one_mul (u : OctInt) : mul one u = u := by
  cases u with | mk lo hi =>
  cases lo; cases hi
  simp [mul, one, LipQuat.one, LipQuat.mul, qConj, qAdd, qSub]

theorem mul_one (u : OctInt) : mul u one = u := by
  cases u with | mk lo hi =>
  cases lo; cases hi
  simp [mul, one, LipQuat.one, LipQuat.mul, qConj, qAdd, qSub]

theorem mul_add_left (u v w : OctInt) : mul u (add v w) = add (mul u v) (mul u w) := by
  rcases u with ⟨⟨_, _, _, _⟩, ⟨_, _, _, _⟩⟩
  rcases v with ⟨⟨_, _, _, _⟩, ⟨_, _, _, _⟩⟩
  rcases w with ⟨⟨_, _, _, _⟩, ⟨_, _, _, _⟩⟩
  simp only [mul, add, LipQuat.mul, qConj, qAdd, qSub]
  congr 1 <;> (congr 1 <;> (simp only [Int.add_mul, Int.mul_add, Int.neg_add, Int.neg_mul, Int.mul_neg]; omega))

theorem mul_add_right (u v w : OctInt) : mul (add u v) w = add (mul u w) (mul v w) := by
  rcases u with ⟨⟨_, _, _, _⟩, ⟨_, _, _, _⟩⟩
  rcases v with ⟨⟨_, _, _, _⟩, ⟨_, _, _, _⟩⟩
  rcases w with ⟨⟨_, _, _, _⟩, ⟨_, _, _, _⟩⟩
  simp only [mul, add, LipQuat.mul, qConj, qAdd, qSub]
  congr 1 <;> (congr 1 <;> (simp only [Int.add_mul, Int.mul_add, Int.neg_add, Int.neg_mul, Int.mul_neg]; omega))

theorem mul_scale_left (k : Int) (u v : OctInt) : mul (scale k u) v = scale k (mul u v) := by
  rcases u with ⟨⟨_, _, _, _⟩, ⟨_, _, _, _⟩⟩
  rcases v with ⟨⟨_, _, _, _⟩, ⟨_, _, _, _⟩⟩
  simp only [mul, scale, LipQuat.mul, qConj, qAdd, qSub, qScale]
  congr 1 <;> (congr 1 <;> simp only [Int.mul_add, Int.mul_sub, Int.mul_neg, Int.neg_mul, Int.mul_assoc, Int.mul_left_comm _ k])

theorem mul_scale_right (k : Int) (u v : OctInt) : mul u (scale k v) = scale k (mul u v) := by
  rcases u with ⟨⟨_, _, _, _⟩, ⟨_, _, _, _⟩⟩
  rcases v with ⟨⟨_, _, _, _⟩, ⟨_, _, _, _⟩⟩
  simp only [mul, scale, LipQuat.mul, qConj, qAdd, qSub, qScale]
  congr 1 <;> (congr 1 <;> simp only [Int.mul_add, Int.mul_sub, Int.mul_neg, Int.neg_mul, Int.mul_assoc, Int.mul_left_comm _ k])

/-- **OCTONION QUADRATIC CHARACTERISTIC IDENTITY**:
    Every octonion `u` satisfies `u * u = trace(u) • u + (-normSq(u)) • 1`.
    This is the key algebraic fact showing that the subalgebra generated by a single
    octonion `u` is spanned by `{1, u}` — a 2-dimensional commutative, associative
    subalgebra of the non-associative octonions! -/
theorem quad_identity (u : OctInt) :
    mul u u = add (scale (trace u) u) (scale (-normSq u) one) := by
  cases u with | mk lo hi =>
  cases lo with | mk a0 a1 a2 a3 =>
  cases hi with | mk b0 b1 b2 b3 =>
  simp only [mul, add, scale, trace, normSq, one, LipQuat.one, LipQuat.mul, LipQuat.normSq,
    qConj, qAdd, qSub, qScale]
  have two_mul_eq : ∀ x y : Int, 2 * x * y = x * y + x * y := fun x y => by
    have h2 : 2 * x = x + x := by omega
    rw [h2, Int.add_mul]
  congr 1
  · congr 1
    · simp only [Int.neg_mul, Int.mul_one]
      rw [two_mul_eq]; omega
    · simp only [Int.neg_mul, Int.mul_zero, Int.add_zero]
      rw [two_mul_eq, Int.mul_comm a0 a1, Int.mul_comm a2 a3, Int.mul_comm b0 b1, Int.mul_comm b2 b3]; omega
    · simp only [Int.neg_mul, Int.mul_zero, Int.add_zero]
      rw [two_mul_eq, Int.mul_comm a0 a2, Int.mul_comm a1 a3, Int.mul_comm b0 b2, Int.mul_comm b1 b3]; omega
    · simp only [Int.neg_mul, Int.mul_zero, Int.add_zero]
      rw [two_mul_eq, Int.mul_comm a0 a3, Int.mul_comm a1 a2, Int.mul_comm b0 b3, Int.mul_comm b1 b2]; omega
  · congr 1
    · simp only [Int.mul_neg, Int.mul_zero, Int.add_zero]
      rw [two_mul_eq, Int.mul_comm b0 a0, Int.mul_comm b1 a1, Int.mul_comm b2 a2, Int.mul_comm b3 a3]; omega
    · simp only [Int.mul_neg, Int.mul_zero, Int.add_zero]
      rw [two_mul_eq, Int.mul_comm b1 a0, Int.mul_comm b0 a1, Int.mul_comm b2 a3, Int.mul_comm b3 a2]; omega
    · simp only [Int.mul_neg, Int.mul_zero, Int.add_zero]
      rw [two_mul_eq, Int.mul_comm b2 a0, Int.mul_comm b0 a2, Int.mul_comm b1 a3, Int.mul_comm b3 a1]; omega
    · simp only [Int.mul_neg, Int.mul_zero, Int.add_zero]
      rw [two_mul_eq, Int.mul_comm b3 a0, Int.mul_comm b0 a3, Int.mul_comm b1 a2, Int.mul_comm b2 a1]; omega

/-- Every power `u^n` of an octonion `u` lies in the 2D linear span `ℤ·1 + ℤ·u`. -/
def powCoeffs (u : OctInt) : Nat → Int × Int
  | 0 => (1, 0)
  | n + 1 =>
    let (c0, c1) := powCoeffs u n
    (-c1 * normSq u, c0 + c1 * trace u)

def linComb (u : OctInt) (c0 c1 : Int) : OctInt :=
  add (scale c0 one) (scale c1 u)

theorem add_assoc (u v w : OctInt) : add (add u v) w = add u (add v w) := by
  rcases u with ⟨⟨_, _, _, _⟩, ⟨_, _, _, _⟩⟩
  rcases v with ⟨⟨_, _, _, _⟩, ⟨_, _, _, _⟩⟩
  rcases w with ⟨⟨_, _, _, _⟩, ⟨_, _, _, _⟩⟩
  simp only [add, qAdd, Int.add_assoc]

theorem add_comm (u v : OctInt) : add u v = add v u := by
  rcases u with ⟨⟨_, _, _, _⟩, ⟨_, _, _, _⟩⟩
  rcases v with ⟨⟨_, _, _, _⟩, ⟨_, _, _, _⟩⟩
  simp only [add, qAdd, Int.add_comm]

theorem scale_add (a b : Int) (u : OctInt) : scale (a + b) u = add (scale a u) (scale b u) := by
  rcases u with ⟨⟨_, _, _, _⟩, ⟨_, _, _, _⟩⟩
  simp only [scale, add, qScale, qAdd, Int.add_mul]

theorem scale_scale (a b : Int) (u : OctInt) : scale a (scale b u) = scale (a * b) u := by
  rcases u with ⟨⟨_, _, _, _⟩, ⟨_, _, _, _⟩⟩
  simp only [scale, qScale, Int.mul_assoc]

theorem scale_one (u : OctInt) : scale 1 u = u := by
  rcases u with ⟨⟨_, _, _, _⟩, ⟨_, _, _, _⟩⟩
  simp only [scale, qScale, Int.one_mul]

theorem scale_zero (u : OctInt) : scale 0 u = ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩ := by
  rcases u with ⟨⟨_, _, _, _⟩, ⟨_, _, _, _⟩⟩
  simp only [scale, qScale, Int.zero_mul]

theorem add_zero_oct (u : OctInt) : add u ⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩ = u := by
  rcases u with ⟨⟨_, _, _, _⟩, ⟨_, _, _, _⟩⟩
  simp only [add, qAdd, Int.add_zero]

/-- Multiplication of any two elements in `ℤ·1 + ℤ·u` stays in `ℤ·1 + ℤ·u` and follows
    an associative, commutative quadratic ring formula! -/
theorem mul_linComb (u : OctInt) (a0 a1 b0 b1 : Int) :
    mul (linComb u a0 a1) (linComb u b0 b1) =
      linComb u (a0 * b0 - a1 * b1 * normSq u) (a0 * b1 + a1 * b0 + a1 * b1 * trace u) := by
  unfold linComb
  rw [mul_add_right, mul_add_left, mul_add_left]
  rw [mul_scale_left, mul_scale_right, one_mul]
  rw [mul_scale_left, mul_scale_right, one_mul]
  rw [mul_scale_left, mul_scale_right, mul_one]
  rw [mul_scale_left, mul_scale_right, quad_identity]
  rw [scale_scale, scale_scale, scale_scale]
  have hdist : ∀ (k : Int) (x y : OctInt), scale k (add x y) = add (scale k x) (scale k y) := by
    intro k x y
    rcases x with ⟨⟨_, _, _, _⟩, ⟨_, _, _, _⟩⟩
    rcases y with ⟨⟨_, _, _, _⟩, ⟨_, _, _, _⟩⟩
    simp only [scale, add, qScale, qAdd, Int.mul_add]
  rw [hdist, hdist, scale_scale, scale_scale, scale_scale, scale_scale]
  -- Simplify componentwise!
  cases u with | mk lo hi =>
  cases lo; cases hi
  simp only [add, scale, one, LipQuat.one, qAdd, qScale]
  congr 1 <;> (congr 1 <;> (simp only [Int.add_mul, Int.mul_neg, Int.mul_one, Int.mul_zero, Int.mul_assoc]; omega))

/-- Every power `powSpec one mul u n` equals `linComb u (powCoeffs u n).1 (powCoeffs u n).2`. -/
theorem powSpec_eq_linComb (u : OctInt) (n : Nat) :
    powSpec one mul u n = linComb u (powCoeffs u n).1 (powCoeffs u n).2 := by
  induction n with
  | zero =>
    simp only [powSpec, powCoeffs, linComb, scale_one, scale_zero, add_zero_oct]
  | succ n ih =>
    simp only [powSpec, powCoeffs]
    rw [ih]
    have hu : u = linComb u 0 1 := by
      unfold linComb
      rw [scale_zero, scale_one, add_comm, add_zero_oct]
    calc
      mul u (linComb u (powCoeffs u n).1 (powCoeffs u n).2)
          = mul (linComb u 0 1) (linComb u (powCoeffs u n).1 (powCoeffs u n).2) := by rw [← hu]
      _ = linComb u (0 * (powCoeffs u n).1 - 1 * (powCoeffs u n).2 * normSq u)
                    (0 * (powCoeffs u n).2 + 1 * (powCoeffs u n).1 + 1 * (powCoeffs u n).2 * trace u) :=
            mul_linComb u 0 1 _ _
      _ = linComb u (-(powCoeffs u n).2 * normSq u) ((powCoeffs u n).1 + (powCoeffs u n).2 * trace u) := by
            congr 1 <;> simp [Int.neg_mul]


/-- **OCTONION POWER-ASSOCIATIVITY THEOREM (Artin's Theorem for 1 generator)**:
    Even though Octonion multiplication is **NON-ASSOCIATIVE**, every single-generator
    subalgebra is associative and commutative: `u^m * u^n = u^(m + n)` for ALL `m, n : Nat`! -/
theorem powSpec_add (u : OctInt) (m n : Nat) :
    mul (powSpec one mul u m) (powSpec one mul u n) = powSpec one mul u (m + n) := by
  induction m with
  | zero => simp only [Nat.zero_add, powSpec, one_mul]
  | succ m ih =>
    have hstep : m + 1 + n = (m + n) + 1 := by omega
    rw [hstep]
    simp only [powSpec]
    -- Show mul (mul u (powSpec u m)) (powSpec u n) = mul u (mul (powSpec u m) (powSpec u n))
    rw [← ih]
    rw [powSpec_eq_linComb u m, powSpec_eq_linComb u n]
    have hu : u = linComb u 0 1 := by
      unfold linComb; rw [scale_zero, scale_one, add_comm, add_zero_oct]
    let cm := powCoeffs u m
    let cn := powCoeffs u n
    have hL : mul (mul u (linComb u cm.1 cm.2)) (linComb u cn.1 cn.2) =
        mul (mul (linComb u 0 1) (linComb u cm.1 cm.2)) (linComb u cn.1 cn.2) := by rw [← hu]
    have hR : mul u (mul (linComb u cm.1 cm.2) (linComb u cn.1 cn.2)) =
        mul (linComb u 0 1) (mul (linComb u cm.1 cm.2) (linComb u cn.1 cn.2)) := by rw [← hu]
    change mul (mul u (linComb u cm.1 cm.2)) (linComb u cn.1 cn.2) =
           mul u (mul (linComb u cm.1 cm.2) (linComb u cn.1 cn.2))
    rw [hL, hR, mul_linComb, mul_linComb, mul_linComb, mul_linComb]
    congr 1
    · simp only [Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_sub,
        Int.zero_mul, Int.one_mul, Int.zero_add, Int.mul_assoc]
      rw [Int.mul_comm cn.1 u.normSq, Int.mul_left_comm cn.2 u.trace u.normSq]
      omega
    · simp only [Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_sub,
        Int.zero_mul, Int.one_mul, Int.zero_add, Int.add_zero, Int.mul_assoc]
      rw [Int.mul_comm cn.2 u.normSq, Int.mul_comm cn.1 u.trace, Int.mul_left_comm cn.2 u.trace u.trace]
      omega

/-- **OCTONION BINARY SQUARING EXACTNESS THEOREM (C36)**:
    `rt_shim.c`'s iterative binary squaring loop (`op == 3: alg_pow`) computes the EXACT
    mathematical octonion power `powSpec one mul u n` for ALL `u : OctInt` and `n : Nat`,
    despite Octonions being non-associative! -/
theorem powBin_exact (u : OctInt) (n : Nat) :
    powBin one mul u n = powSpec one mul u n :=
  powBin_power_assoc_exact one mul u one_mul mul_one (powSpec_add u) n

/-- **OCTONION NON-ASSOCIATIVITY WITNESS**:
    Concrete basis elements `(e1, e2, e4)` proving `(e1 * e2) * e4 ≠ e1 * (e2 * e4)`. -/
theorem octonion_not_associative :
    let e1 : OctInt := ⟨⟨0, 1, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩
    let e2 : OctInt := ⟨⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 0⟩⟩
    let e4 : OctInt := ⟨⟨0, 0, 0, 0⟩, ⟨1, 0, 0, 0⟩⟩
    mul (mul e1 e2) e4 ≠ mul e1 (mul e2 e4) := by
  decide

end OctInt

/-! ### 7.4 Rational Complex Division Algebra (`GaussRat`) & Negative-Exponent Inversion Law -/

/-- Exact rational complex number modeling float complex (`__AlgCF`) inversion
    for negative exponents `alg_pow(z, -n) = inv(z)^n`. -/
structure GaussRat where
  re : Q
  im : Q
  deriving Repr

namespace GaussRat

def equiv (a b : GaussRat) : Prop :=
  a.re ≈ b.re ∧ a.im ≈ b.im

infixl:50 " ≈ᶜ " => GaussRat.equiv

def one : GaussRat := ⟨Q.one, Q.zero⟩

def mul (a b : GaussRat) : GaussRat :=
  ⟨Q.sub (Q.mul a.re b.re) (Q.mul a.im b.im),
   Q.add (Q.mul a.re b.im) (Q.mul a.im b.re)⟩

def normSq (a : GaussRat) : Q :=
  Q.add (Q.mul a.re a.re) (Q.mul a.im a.im)

def inv (a : GaussRat) : GaussRat :=
  let n := normSq a
  ⟨Q.div a.re n, Q.div (Q.neg a.im) n⟩

theorem mul_inv_one_real (a : Q) (hne : a.num ≠ 0) :
    mul ⟨a, Q.zero⟩ (inv ⟨a, Q.zero⟩) ≈ᶜ one := by
  have hnorm_eq : normSq ⟨a, Q.zero⟩ ≈ Q.mul a a := by
    unfold normSq
    exact Q.equiv_trans (Q.add_congr (Q.equiv_refl _) (Q.mul_zero Q.zero)) (Q.add_zero _)
  have hnorm_ne : (normSq ⟨a, Q.zero⟩).num ≠ 0 := by
    have hne_sq : a.num * a.num ≠ 0 := fun h0 => by
      rcases Int.mul_eq_zero.mp h0 with h | h <;> exact hne h
    unfold normSq Q.add Q.mul Q.zero Q.ofInt
    simp only [Int.zero_mul, Int.add_zero, Nat.mul_one]
    simp [hne_sq]
  have hre : Q.mul a (Q.div a (normSq ⟨a, Q.zero⟩)) ≈ Q.one := by
    unfold Q.div
    have s1 := Q.equiv_symm (Q.mul_assoc a a (Q.inv (normSq ⟨a, Q.zero⟩)))
    have s2 := Q.mul_congr (Q.equiv_symm hnorm_eq) (Q.equiv_refl (Q.inv (normSq ⟨a, Q.zero⟩)))
    have s3 := Q.mul_inv_cancel (normSq ⟨a, Q.zero⟩) hnorm_ne
    exact Q.equiv_trans s1 (Q.equiv_trans s2 s3)
  constructor
  · unfold mul inv one Q.sub
    have hz : Q.neg (Q.mul Q.zero (Q.div (Q.neg Q.zero) (normSq ⟨a, Q.zero⟩))) ≈ Q.zero :=
      Q.equiv_trans (Q.neg_congr (Q.zero_mul _)) (by unfold Q.equiv Q.neg Q.zero Q.ofInt; decide)
    exact Q.equiv_trans (Q.add_congr hre hz) (Q.add_zero Q.one)
  · unfold mul inv one
    have hz1 : Q.mul a (Q.div (Q.neg Q.zero) (normSq ⟨a, Q.zero⟩)) ≈ Q.zero := by
      unfold Q.div
      have hnz : Q.neg Q.zero ≈ Q.zero := by unfold Q.equiv Q.neg Q.zero Q.ofInt; decide
      exact Q.equiv_trans (Q.mul_congr (Q.equiv_refl a) (Q.equiv_trans (Q.mul_congr hnz (Q.equiv_refl _)) (Q.zero_mul _))) (Q.mul_zero a)
    have hz2 : Q.mul Q.zero (Q.div a (normSq ⟨a, Q.zero⟩)) ≈ Q.zero := Q.zero_mul _
    exact Q.equiv_trans (Q.add_congr hz1 hz2) (Q.add_zero Q.zero)

end GaussRat

/-! ============================================================================
    SECTION 8: END-TO-END S10 + C36 MASTER THEOREM & ADVERSARIAL WITNESSES (CE1–CE10)
    ============================================================================ -/

/-- **MASTER SOUNDNESS THEOREM (Stage 1 S10 + C36)**:
    Combines all 7 verified properties into one zero-trust theorem:
    1. `DimVec` forms a rational vector space over `Q` (all 8 axioms + root inversion).
    2. `commensurable` is a fail-closed partial equivalence relation rejecting empty/unknown units.
    3. Every accepted integer unit rescale is zero-truncation exact (`v' * den = v * num`)
       and preserves exact SI physical quantity.
    4. Every accepted integer unit comparison (`emitIntUnitCmp`) preserves exact rational
       ordering across all 6 `CmpOp`s via cross-multiplication without division.
    5. `checkHurwitzOp` enforces Hurwitz operand, integer exponent, and static non-negativity
       guards on `alg_pow`.
    6. Lowered integer Hurwitz `alg_pow` NEVER reaches `rt_shim.c`'s silent clamp on negative
       exponents (`e < 0 → .invalidExponent`).
    7. `rt_shim.c`'s binary squaring (`powBin`) is exact across Complex (`GaussInt`),
       Quaternion (`LipQuat`), AND Non-Associative Octonion (`OctInt`). -/
theorem master_s10_c36_soundness :
    -- (1) Dimensional rational vector space root inversion
    (∀ (k : Q) (_ : k.num ≠ 0) (u : DimVec), DimVec.smul (Q.inv k) (DimVec.smul k u) ≈ᵥ u) ∧
    -- (2) Commensurability fail-closed & transitive
    (∀ u, commensurable .uEmpty u = false) ∧
    (∀ a b c, commensurable a b = true → commensurable b c = true → commensurable a c = true) ∧
    -- (3) Exact zero-truncation integer unit rescaling
    (∀ info fromU toU v num den hNum hDen,
      info.matches v →
      checkIntUnitRescale .cInt info fromU toU = .ok num den hNum hDen →
      execIntRescale v num den * (den : Int) = v * (num : Int)) ∧
    -- (4) Exact cross-multiplication integer comparison
    (∀ lu ru num den hNum hDen dl dr,
      checkUnitCmp .cInt .cInt lu ru = .okIntCross num den hNum hDen →
      siDecompose lu = some dl → siDecompose ru = some dr →
      ∀ cc vl vr,
        evalIntCmp cc (vl * (num : Int)) (vr * (den : Int)) ↔
        evalQCmp cc (Q.mul (Q.ofInt vl) dl.scale.toQ) (Q.mul (Q.ofInt vr) dr.scale.toQ)) ∧
    -- (5) C36 zero-silent-clamp on integer Hurwitz `alg_pow`
    (∀ (b : IrTable) (tag : HurwitzTag) (expIdx : Nat) (u : OctInt) (e : Int),
      tag.isInt = true → evalIrVal b expIdx = some e → e < 0 →
      execIntAlgPow OctInt.one (powBin OctInt.one OctInt.mul)
        (planAlgPowLowering b tag expIdx) u e = .invalidExponent) ∧
    -- (6) Binary squaring exactness for Complex, Quaternion, AND Non-Associative Octonion
    (∀ (z : GaussInt) (q : LipQuat) (o : OctInt) (n : Nat),
      powBin GaussInt.one GaussInt.mul z n = powSpec GaussInt.one GaussInt.mul z n ∧
      powBin LipQuat.one LipQuat.mul q n = powSpec LipQuat.one LipQuat.mul q n ∧
      powBin OctInt.one OctInt.mul o n = powSpec OctInt.one OctInt.mul o n) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk u; exact DimVec.inv_smul_smul k hk u
  · exact commensurable_empty_left
  · intro a b c hab hbc; exact commensurable_trans hab hbc
  · intro info fromU toU v num den hNum hDen hm hOk
    exact intUnitRescale_zero_truncation hm hOk
  · intro lu ru num den hNum hDen dl dr hOk hdl hdr cc vl vr
    exact intUnitCmp_cross_mul_exact hOk hdl hdr cc vl vr
  · intro b tag expIdx u e hInt hEv hNeg
    exact (int_alg_pow_zero_silent_clamp OctInt.one (powBin OctInt.one OctInt.mul)
      b tag expIdx u e hInt hEv).1 hNeg
  · intro z q o n
    exact ⟨GaussInt.powBin_exact z n, LipQuat.powBin_exact q n, OctInt.powBin_exact o n⟩

/-! ### Adversarial Counterexample Refutations & Positive Witnesses (CE1–CE10)
    Matching `audit_c32_c36_c41_c42_c45_s10_rtg_tests.zed` and
    `audit_c35_c36_recursive_ser_and_alg_pow_rtg_tests.zed`. -/

/-- CE1: Empty and unknown unit commensurability is rejected fail-closed. -/
theorem ce1_empty_unknown_rejected :
    commensurable .uEmpty (.uAtom .m) = false ∧
    commensurable (.uAtom .m) .uEmpty = false ∧
    commensurable .uEmpty .uEmpty = false ∧
    commensurable (.uAtom .unknownAtom) (.uAtom .m) = false := by
  decide

/-- CE2: Incommensurable SI units (`m` vs `s`, `N` vs `J`, `degC` vs `m`) are rejected. -/
theorem ce2_incommensurable_rejected :
    commensurable (.uAtom .m) (.uAtom .s) = false ∧
    commensurable (.uAtom .N) (.uAtom .J) = false ∧
    commensurable (.uAtom .degC) (.uAtom .m) = false := by
  decide

/-- CE3: Lossy integer rescale `1500 m → km` is rejected (`errLossyInt`), while exact
    `3000 m → km` is accepted with exact result `3` and `2 km → m` is accepted with `2000`. -/
theorem ce3_lossy_vs_exact_int_rescale :
    checkIntUnitRescale .cInt (.constI64 1500) (.uAtom .m) (.uAtom .km) = .errLossyInt ∧
    checkIntUnitRescale .cInt .dynamic (.uAtom .m) (.uAtom .km) = .errLossyInt ∧
    (∃ h1 h2, checkIntUnitRescale .cInt (.constI64 3000) (.uAtom .m) (.uAtom .km) = .ok 1 1000 h1 h2 ∧
      execIntRescale 3000 1 1000 = 3) ∧
    (∃ h1 h2, checkIntUnitRescale .cInt .dynamic (.uAtom .km) (.uAtom .m) = .ok 1000 1 h1 h2 ∧
      execIntRescale 2 1000 1 = 2000) := by
  refine ⟨by decide, by decide, ⟨by omega, by omega, by decide, by decide⟩,
          ⟨by omega, by omega, by decide, by decide⟩⟩

/-- CE4: Non-linear `deg → rad` (`dPi = 1 ≠ 0`) is rejected on `int` carrier. -/
theorem ce4_nonlinear_deg_rad_rejected_int :
    checkIntUnitRescale .cInt (.constI64 180) (.uAtom .deg) (.uAtom .rad) = .errUnsupportedCarrier := by
  decide

/-- CE5: Cross-multiplication integer comparison handles `1500 m < 2 km` without truncation. -/
theorem ce5_cross_mul_cmp_exact :
    ∃ h1 h2,
      checkUnitCmp .cInt .cInt (.uAtom .m) (.uAtom .km) = .okIntCross 1 1000 h1 h2 ∧
      evalIntCmp .lt (1500 * 1) (2 * 1000) ∧
      evalIntCmp .eq (2000 * 1) (2 * 1000) := by
  exact ⟨by omega, by omega, by decide, by simp [evalIntCmp], by simp [evalIntCmp]⟩

/-- CE6: `alg_pow(complex(2, 0), -1)` is statically rejected (`errAlgInvalidOp`). -/
theorem ce6_static_neg_int_alg_pow_rejected :
    let b : IrTable := [.constI64 (-1)]
    checkHurwitzOp b .algPow 2 (.tHurwitz .algCI) .tInt (some 0) = .errAlgInvalidOp := by
  decide

/-- CE7: Dynamic negative exponent `alg_pow(complex(2, 0), 0 - n)` is dynamically
    guarded and returns `.invalidExponent` (never silently returns `1`). -/
theorem ce7_dynamic_neg_int_alg_pow_guarded :
    let b : IrTable := [.constI64 0, .dynamic 3, .sub 0 1]
    checkHurwitzOp b .algPow 2 (.tHurwitz .algCI) .tInt (some 2) = .ok ∧
    planAlgPowLowering b .algCI 2 = .checkedIntPow .algCI ∧
    execIntAlgPow GaussInt.one (powBin GaussInt.one GaussInt.mul)
      (planAlgPowLowering b .algCI 2) ⟨2, 0⟩ (-3) = .invalidExponent := by
  decide

/-- CE8: Float complex `alg_pow(complex(2.0, 0.0), -1)` is accepted statically. -/
theorem ce8_float_neg_alg_pow_accepted :
    let b : IrTable := [.constI64 (-1)]
    checkHurwitzOp b .algPow 2 (.tHurwitz .algCF) .tInt (some 0) = .ok ∧
    planAlgPowLowering b .algCF 0 = .floatPow .algCF := by
  decide

/-- CE9: Non-algebra operand (`42`) and non-int exponent (`f64`) are rejected in `alg_pow`. -/
theorem ce9_bad_operand_and_exponent_rejected :
    let b : IrTable := [.constI64 2]
    checkHurwitzOp b .algPow 2 .tInt .tInt (some 0) = .errAlgInvalidOp ∧
    checkHurwitzOp b .algPow 2 (.tHurwitz .algCI) .tF64 (some 0) = .errTypeMismatch := by
  decide

/-- CE10: Octonion non-associativity contrasted with exact binary squaring `(1 + e1 + e4)^5`. -/
theorem ce10_octonion_nonassoc_yet_powbin_exact :
    let o : OctInt := ⟨⟨1, 1, 0, 0⟩, ⟨1, 0, 0, 0⟩⟩
    powBin OctInt.one OctInt.mul o 5 = powSpec OctInt.one OctInt.mul o 5 ∧
    powBin GaussInt.one GaussInt.mul ⟨1, 1⟩ 4 = ⟨-4, 0⟩ := by
  refine ⟨OctInt.powBin_exact _ 5, ?_⟩
  rw [GaussInt.powBin_exact]
  decide

end ZedVerify.Stage1S10C36UnitAlgebraHurwitzPowSound
