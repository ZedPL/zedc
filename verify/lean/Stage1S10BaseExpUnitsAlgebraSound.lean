/-!
# Stage 1 S10: Base-Exponent SI Unit Algebra, Affine Temperature Rescaling & Call-Arg/Cmp Dimensional Invariance

Formalizes and mechanizes the Stage 1 physical-units subsystem in
`zed/selfhost/stage1_driver/static_units.zed` and
`zed/selfhost/stage1_driver/static_units_algebra.zed` (CLAUDE_AUDIT S10):

1. **Base-Exponent SI Dimension Algebra**:
   - 8-axis integer exponent vector `DimVec` (`m, s, kg, A, K, mol, rad, bit`)
     matching `unit_add_kind_dims`.
   - Full Abelian group laws (`add`, `sub`, `neg`, `scale`) and derived SI
     identities (`kg*m/s^2 = N`, `N*m = W*s = J`, `A*V = J/s = W`,
     `N/m^2 = Pa`, `m^3 = L`, `1/s = Hz`).
   - Algebraic separation (`(m/s)*(m/s) = m^2/s^2 ≠ m/s^2`).
2. **Exact Rational Scale & Compound Unit Expression AST (`UnitExpr`)**:
   - Exact rational arithmetic (`QVal`) with positive denominator invariant and
     cross-multiplied equivalence (`qEquiv`), avoiding floating-point axioms.
   - Structural unit decomposition (`decomposeUnit`) enforcing the S10 affine
     temperature guard: `degC` and `degF` are permitted only as standalone
     temperature units, never inside compound products, quotients, or powers
     `≠ 1`, whereas absolute kelvin `K` composes freely (`J/(kg*K)`).
3. **Affine Temperature Rescaling (`degC <-> K <-> degF`) & Linear SI Rescaling**:
   - Denotational SI semantics `toSI` with exact offset `27315/100` (`273.15 K`)
     and Fahrenheit slope `5/9` / `9/5` and offset `32`.
   - Exact roundtrip involutions (`degC -> K -> degC`, `K -> degC -> K`,
     `degF -> K -> degF`, `degC -> degF -> degC`).
   - Master SI physical invariance (`rescaleQ_preserves_SI`), composition
     (`rescaleQ_compose_SI`), and zero-truncation exact integer rescaling
     (`rescaleInt_exact_SI`).
4. **Stage 1 Expression AST, Static Unit Checker & Operational Semantics**:
   - Concrete inductive `Expr` covering `litQ`, `litInt`, `var`, `add`, `sub`,
     `mul`, `div`, `toUnit`, `cmp`, and `call`.
   - Static unit typechecker (`typeCheck`) and big-step operational evaluator
     (`evalExpr`) modeling `alg_emit_unit_rescale`, `alg_emit_unit_cmp`, and
     `alg_emit_unit_call_arg_rescale`.
   - Type & dimension preservation (`evalExpr_preserves_type`), totality for
     well-typed call/div-free `q`-carrier expressions (`evalExpr_total_q`),
     call-argument dimensional invariance (`call_arg_dimensional_invariance`),
     and exact comparison dimensional invariance (`cmp_q_matches_SI`,
     `cmp_int_matches_SI`).
5. **Executable Verification & Counterexample Refutation Theorems (`decide`)**:
   - Concrete positive witnesses and 6 constructive refutation theorems proving
     what breaks when each S10 guard is omitted.

Pure Lean 4 core + `Init` only; zero-trust kernel proof (`lean --trust=0`,
`leanchecker --fresh`, pure constructive kernel proof).
-/

namespace ZedVerify.Stage1S10BaseExpUnitsAlgebraSound

-- ============================================================================
-- Section 1: Base-Exponent SI Dimension Algebra
-- ============================================================================

/-- 8-axis integer base-dimension exponent vector matching `unit_add_kind_dims`
    in `zed/selfhost/stage1_driver/static_units.zed`. -/
structure DimVec where
  m   : Int := 0
  s   : Int := 0
  kg  : Int := 0
  A   : Int := 0
  K   : Int := 0
  mol : Int := 0
  rad : Int := 0
  bit : Int := 0
  deriving Repr, DecidableEq

namespace DimVec

def zero : DimVec := {}

def add (a b : DimVec) : DimVec :=
  { m   := a.m + b.m
    s   := a.s + b.s
    kg  := a.kg + b.kg
    A   := a.A + b.A
    K   := a.K + b.K
    mol := a.mol + b.mol
    rad := a.rad + b.rad
    bit := a.bit + b.bit }

def neg (a : DimVec) : DimVec :=
  { m   := -a.m
    s   := -a.s
    kg  := -a.kg
    A   := -a.A
    K   := -a.K
    mol := -a.mol
    rad := -a.rad
    bit := -a.bit }

def sub (a b : DimVec) : DimVec :=
  { m   := a.m - b.m
    s   := a.s - b.s
    kg  := a.kg - b.kg
    A   := a.A - b.A
    K   := a.K - b.K
    mol := a.mol - b.mol
    rad := a.rad - b.rad
    bit := a.bit - b.bit }

def scale (k : Int) (a : DimVec) : DimVec :=
  { m   := k * a.m
    s   := k * a.s
    kg  := k * a.kg
    A   := k * a.A
    K   := k * a.K
    mol := k * a.mol
    rad := k * a.rad
    bit := k * a.bit }

theorem ext {a b : DimVec}
    (hm : a.m = b.m) (hs : a.s = b.s) (hkg : a.kg = b.kg) (hA : a.A = b.A)
    (hK : a.K = b.K) (hmol : a.mol = b.mol) (hrad : a.rad = b.rad) (hbit : a.bit = b.bit) :
    a = b := by
  cases a; cases b; simp only at *; subst hm hs hkg hA hK hmol hrad hbit; rfl

theorem add_comm (a b : DimVec) : add a b = add b a := by
  apply ext <;> simp [add, Int.add_comm]

theorem add_assoc (a b c : DimVec) : add (add a b) c = add a (add b c) := by
  apply ext <;> simp [add, Int.add_assoc]

theorem add_zero (a : DimVec) : add a zero = a := by
  apply ext <;> simp [add, zero]

theorem zero_add (a : DimVec) : add zero a = a := by
  apply ext <;> simp [add, zero]

theorem add_neg (a : DimVec) : add a (neg a) = zero := by
  apply ext <;> simp [add, neg, zero] <;> omega

theorem neg_add (a : DimVec) : add (neg a) a = zero := by
  apply ext <;> simp [add, neg, zero] <;> omega

theorem sub_eq_add_neg (a b : DimVec) : sub a b = add a (neg b) := by
  apply ext <;> simp [sub, add, neg, Int.sub_eq_add_neg]

theorem sub_self (a : DimVec) : sub a a = zero := by
  apply ext <;> simp [sub, zero]

theorem scale_zero (a : DimVec) : scale 0 a = zero := by
  apply ext <;> simp [scale, zero]

theorem scale_one (a : DimVec) : scale 1 a = a := by
  apply ext <;> simp [scale]

theorem scale_neg_one (a : DimVec) : scale (-1) a = neg a := by
  apply ext <;> simp [scale, neg]

theorem scale_add (k : Int) (a b : DimVec) : scale k (add a b) = add (scale k a) (scale k b) := by
  apply ext <;> simp [scale, add, Int.mul_add]

theorem add_scale (k1 k2 : Int) (a : DimVec) :
    scale (k1 + k2) a = add (scale k1 a) (scale k2 a) := by
  apply ext <;> simp [scale, add, Int.add_mul]

theorem scale_mul (k1 k2 : Int) (a : DimVec) : scale (k1 * k2) a = scale k1 (scale k2 a) := by
  apply ext <;> simp [scale, Int.mul_assoc]

end DimVec

-- Standard SI base & derived dimensions matching `DIM_KIND` / `unit_add_kind_dims`
def dimLength   : DimVec := { m := 1 }
def dimTime     : DimVec := { s := 1 }
def dimMass     : DimVec := { kg := 1 }
def dimCurrent  : DimVec := { A := 1 }
def dimTemp     : DimVec := { K := 1 }
def dimAmount   : DimVec := { mol := 1 }
def dimAngle    : DimVec := { rad := 1 }
def dimInfo     : DimVec := { bit := 1 }
def dimForce    : DimVec := { kg := 1, m := 1, s := -2 }
def dimEnergy   : DimVec := { kg := 1, m := 2, s := -2 }
def dimPower    : DimVec := { kg := 1, m := 2, s := -3 }
def dimFreq     : DimVec := { s := -1 }
def dimVoltage  : DimVec := { kg := 1, m := 2, s := -3, A := -1 }
def dimPressure : DimVec := { kg := 1, m := -1, s := -2 }
def dimVolume   : DimVec := { m := 3 }

-- Derived SI dimension identities matching `unit_derived_alias`
theorem si_force_eq_kg_m_per_s2 :
    DimVec.sub (DimVec.add dimMass dimLength) (DimVec.scale 2 dimTime) = dimForce := by decide

theorem si_energy_eq_force_mul_length :
    DimVec.add dimForce dimLength = dimEnergy := by decide

theorem si_energy_eq_power_mul_time :
    DimVec.add dimPower dimTime = dimEnergy := by decide

theorem si_power_eq_voltage_mul_current :
    DimVec.add dimVoltage dimCurrent = dimPower := by decide

theorem si_power_eq_energy_per_time :
    DimVec.sub dimEnergy dimTime = dimPower := by decide

theorem si_pressure_eq_force_per_area :
    DimVec.sub dimForce (DimVec.scale 2 dimLength) = dimPressure := by decide

theorem si_freq_eq_inv_time :
    DimVec.sub DimVec.zero dimTime = dimFreq := by decide

/-- S10 algebraic separation: `(m/s) * (m/s) = m^2/s^2 ≠ m/s^2`. -/
theorem s10_vel_sq_ne_accel :
    DimVec.add (DimVec.sub dimLength dimTime) (DimVec.sub dimLength dimTime) ≠
    DimVec.sub dimLength (DimVec.scale 2 dimTime) := by decide

-- ============================================================================
-- Section 2: Exact Rational Arithmetic (`QVal`)
-- ============================================================================

/-- Exact rational number `num / den` with positive denominator invariant `0 < den`. -/
structure QVal where
  num : Int
  den : Int
  deriving Repr, DecidableEq

def QVal.valid (q : QVal) : Prop := 0 < q.den
def QVal.pos (q : QVal) : Prop := 0 < q.num ∧ 0 < q.den

def QVal.ofInt (n : Int) : QVal := ⟨n, 1⟩
def QVal.zero : QVal := ⟨0, 1⟩
def QVal.one : QVal := ⟨1, 1⟩

def QVal.add (a b : QVal) : QVal := ⟨a.num * b.den + b.num * a.den, a.den * b.den⟩
def QVal.sub (a b : QVal) : QVal := ⟨a.num * b.den - b.num * a.den, a.den * b.den⟩
def QVal.mul (a b : QVal) : QVal := ⟨a.num * b.num, a.den * b.den⟩
def QVal.inv (a : QVal) : QVal := ⟨a.den, a.num⟩
def QVal.div (a b : QVal) : QVal := ⟨a.num * b.den, a.den * b.num⟩

/-- Exact rational equality via cross-multiplication. -/
def qEquiv (a b : QVal) : Prop := a.num * b.den = b.num * a.den

/-- Executable boolean rational equality. -/
def qEqb (a b : QVal) : Bool := decide (a.num * b.den = b.num * a.den)

/-- Executable boolean strict `<` for valid rationals (`0 < den`). -/
def qLtb (a b : QVal) : Bool := decide (a.num * b.den < b.num * a.den)

/-- Executable boolean `≤` for valid rationals (`0 < den`). -/
def qLeb (a b : QVal) : Bool := decide (a.num * b.den ≤ b.num * a.den)

def qLt (a b : QVal) : Prop := a.num * b.den < b.num * a.den
def qLe (a b : QVal) : Prop := a.num * b.den ≤ b.num * a.den

theorem int_mul_pos {x y : Int} (hx : 0 < x) (hy : 0 < y) : 0 < x * y :=
  Int.mul_pos hx hy

theorem int_mul_right_cancel {a b c : Int} (hc : c ≠ 0) (h : a * c = b * c) : a = b :=
  Int.eq_of_mul_eq_mul_right hc h

theorem qValid_ofInt (n : Int) : (QVal.ofInt n).valid := by
  simp [QVal.ofInt, QVal.valid]

theorem qValid_one : QVal.one.valid := by simp [QVal.one, QVal.valid]
theorem qPos_one : QVal.one.pos := by simp [QVal.one, QVal.pos]

theorem qValid_add {a b : QVal} (ha : a.valid) (hb : b.valid) : (QVal.add a b).valid :=
  int_mul_pos ha hb

theorem qValid_sub {a b : QVal} (ha : a.valid) (hb : b.valid) : (QVal.sub a b).valid :=
  int_mul_pos ha hb

theorem qValid_mul {a b : QVal} (ha : a.valid) (hb : b.valid) : (QVal.mul a b).valid :=
  int_mul_pos ha hb

theorem qPos_mul {a b : QVal} (ha : a.pos) (hb : b.pos) : (QVal.mul a b).pos :=
  ⟨int_mul_pos ha.1 hb.1, int_mul_pos ha.2 hb.2⟩

theorem qPos_inv {a : QVal} (ha : a.pos) : (QVal.inv a).pos :=
  ⟨ha.2, ha.1⟩

theorem qValid_div {a b : QVal} (ha : a.valid) (hb : b.pos) : (QVal.div a b).valid :=
  int_mul_pos ha hb.1

theorem qPos_div {a b : QVal} (ha : a.pos) (hb : b.pos) : (QVal.div a b).pos :=
  ⟨int_mul_pos ha.1 hb.2, int_mul_pos ha.2 hb.1⟩

theorem qEquiv_refl (a : QVal) : qEquiv a a := rfl

theorem qEquiv_symm {a b : QVal} (h : qEquiv a b) : qEquiv b a := h.symm

theorem qEquiv_trans {a b c : QVal} (hb : b.valid) (hab : qEquiv a b) (hbc : qEquiv b c) :
    qEquiv a c := by
  unfold QVal.valid at hb
  unfold qEquiv at *
  have hbne : b.den ≠ 0 := by omega
  apply int_mul_right_cancel hbne
  calc
    a.num * c.den * b.den = (a.num * b.den) * c.den := by
      rw [Int.mul_assoc, Int.mul_comm c.den b.den, ← Int.mul_assoc]
    _ = (b.num * a.den) * c.den := by rw [hab]
    _ = a.den * (b.num * c.den) := by
      rw [Int.mul_assoc, Int.mul_comm b.num (a.den * c.den), Int.mul_assoc]
      rw [Int.mul_comm c.den b.num]
    _ = a.den * (c.num * b.den) := by rw [hbc]
    _ = c.num * a.den * b.den := by
      rw [← Int.mul_assoc, Int.mul_comm a.den c.num]

theorem qEquiv_add_congr {a1 a2 b1 b2 : QVal}
    (ha : qEquiv a1 a2) (hb : qEquiv b1 b2) :
    qEquiv (QVal.add a1 b1) (QVal.add a2 b2) := by
  unfold qEquiv QVal.add at *
  have h1 : a1.num * b1.den * (a2.den * b2.den) = a2.num * b2.den * (a1.den * b1.den) := by
    calc
      a1.num * b1.den * (a2.den * b2.den)
          = (a1.num * a2.den) * (b1.den * b2.den) := by
            simp only [Int.mul_assoc]
            rw [Int.mul_left_comm b1.den a2.den b2.den]
      _ = (a2.num * a1.den) * (b1.den * b2.den) := by rw [ha]
      _ = a2.num * b2.den * (a1.den * b1.den) := by
            simp only [Int.mul_assoc]
            rw [Int.mul_comm b1.den b2.den, Int.mul_left_comm a1.den b2.den b1.den]
  have h2 : b1.num * a1.den * (a2.den * b2.den) = b2.num * a2.den * (a1.den * b1.den) := by
    calc
      b1.num * a1.den * (a2.den * b2.den)
          = (b1.num * b2.den) * (a1.den * a2.den) := by
            simp only [Int.mul_assoc]
            rw [Int.mul_comm a2.den b2.den, Int.mul_left_comm a1.den b2.den a2.den]
      _ = (b2.num * b1.den) * (a1.den * a2.den) := by rw [hb]
      _ = b2.num * a2.den * (a1.den * b1.den) := by
            simp only [Int.mul_assoc]
            rw [Int.mul_comm a1.den a2.den, Int.mul_left_comm b1.den a2.den a1.den,
                Int.mul_comm b1.den a1.den]
  rw [Int.add_mul, Int.add_mul, h1, h2]

theorem qEquiv_sub_congr {a1 a2 b1 b2 : QVal}
    (ha : qEquiv a1 a2) (hb : qEquiv b1 b2) :
    qEquiv (QVal.sub a1 b1) (QVal.sub a2 b2) := by
  unfold qEquiv QVal.sub at *
  have h1 : a1.num * b1.den * (a2.den * b2.den) = a2.num * b2.den * (a1.den * b1.den) := by
    calc
      a1.num * b1.den * (a2.den * b2.den)
          = (a1.num * a2.den) * (b1.den * b2.den) := by
            simp only [Int.mul_assoc]
            rw [Int.mul_left_comm b1.den a2.den b2.den]
      _ = (a2.num * a1.den) * (b1.den * b2.den) := by rw [ha]
      _ = a2.num * b2.den * (a1.den * b1.den) := by
            simp only [Int.mul_assoc]
            rw [Int.mul_comm b1.den b2.den, Int.mul_left_comm a1.den b2.den b1.den]
  have h2 : b1.num * a1.den * (a2.den * b2.den) = b2.num * a2.den * (a1.den * b1.den) := by
    calc
      b1.num * a1.den * (a2.den * b2.den)
          = (b1.num * b2.den) * (a1.den * a2.den) := by
            simp only [Int.mul_assoc]
            rw [Int.mul_comm a2.den b2.den, Int.mul_left_comm a1.den b2.den a2.den]
      _ = (b2.num * b1.den) * (a1.den * a2.den) := by rw [hb]
      _ = b2.num * a2.den * (a1.den * b1.den) := by
            simp only [Int.mul_assoc]
            rw [Int.mul_comm a1.den a2.den, Int.mul_left_comm b1.den a2.den a1.den,
                Int.mul_comm b1.den a1.den]
  rw [Int.sub_mul, Int.sub_mul, h1, h2]

theorem qEquiv_mul_congr {a1 a2 b1 b2 : QVal}
    (ha : qEquiv a1 a2) (hb : qEquiv b1 b2) :
    qEquiv (QVal.mul a1 b1) (QVal.mul a2 b2) := by
  unfold qEquiv QVal.mul at *
  calc
    a1.num * b1.num * (a2.den * b2.den)
        = (a1.num * a2.den) * (b1.num * b2.den) := by
          simp only [Int.mul_assoc]
          rw [Int.mul_left_comm b1.num a2.den b2.den]
    _ = (a2.num * a1.den) * (b2.num * b1.den) := by rw [ha, hb]
    _ = a2.num * b2.num * (a1.den * b1.den) := by
          simp only [Int.mul_assoc]
          rw [Int.mul_left_comm a1.den b2.num b1.den]

theorem qEquiv_div_mul_cancel (a b c : QVal) :
    qEquiv (QVal.mul (QVal.mul a (QVal.div b c)) c) (QVal.mul a b) := by
  unfold qEquiv QVal.mul QVal.div
  simp only
  calc
    a.num * (b.num * c.den) * c.num * (a.den * b.den)
        = (a.num * b.num) * (c.den * c.num * (a.den * b.den)) := by
          simp only [Int.mul_assoc]
    _ = (a.num * b.num) * (a.den * (b.den * c.num) * c.den) := by
          congr 1
          calc
            c.den * c.num * (a.den * b.den)
                = (a.den * b.den) * (c.num * c.den) := by
                  rw [Int.mul_comm (c.den * c.num), Int.mul_comm c.den c.num]
            _ = a.den * (b.den * c.num) * c.den := by
                  simp only [Int.mul_assoc]

theorem qEquiv_add_sub_cancel (a c : QVal) :
    qEquiv (QVal.sub (QVal.add a c) c) a := by
  unfold qEquiv QVal.sub QVal.add
  simp only
  rw [Int.add_mul, Int.mul_assoc c.num a.den c.den, Int.add_sub_cancel,
      Int.mul_assoc, Int.mul_assoc]
  congr 1
  rw [Int.mul_comm (a.den * c.den) c.den, Int.mul_comm a.den c.den]

theorem qEquiv_sub_add_cancel (a c : QVal) :
    qEquiv (QVal.add (QVal.sub a c) c) a := by
  unfold qEquiv QVal.sub QVal.add
  simp only
  rw [Int.sub_mul, Int.mul_assoc c.num a.den c.den, Int.sub_add_cancel,
      Int.mul_assoc, Int.mul_assoc]
  congr 1
  rw [Int.mul_comm (a.den * c.den) c.den, Int.mul_comm a.den c.den]

theorem qEquiv_mul_pair_cancel (a : QVal) :
    qEquiv (QVal.mul (QVal.mul a ⟨9, 5⟩) ⟨5, 9⟩) a := by
  unfold qEquiv QVal.mul
  simp only [Int.mul_assoc]
  congr 1
  rw [Int.mul_comm a.den (5 * 9), Int.mul_comm (5 : Int) 9, Int.mul_assoc]

theorem qEquiv_mul_pair_cancel' (a : QVal) :
    qEquiv (QVal.mul (QVal.mul a ⟨5, 9⟩) ⟨9, 5⟩) a := by
  unfold qEquiv QVal.mul
  simp only [Int.mul_assoc]
  congr 1
  rw [Int.mul_comm a.den (9 * 5), Int.mul_comm (9 : Int) 5, Int.mul_assoc]

theorem qLt_iff_congr {a1 a2 b1 b2 : QVal}
    (ha1 : a1.valid) (ha2 : a2.valid) (hb1 : b1.valid) (hb2 : b2.valid)
    (ha : qEquiv a1 a2) (hb : qEquiv b1 b2) :
    qLt a1 b1 ↔ qLt a2 b2 := by
  unfold qLt qEquiv at *
  have hp1 : 0 < a2.den * b2.den := int_mul_pos ha2 hb2
  have hp2 : 0 < a1.den * b1.den := int_mul_pos ha1 hb1
  have hl : (a1.num * b1.den) * (a2.den * b2.den) = (a2.num * b2.den) * (a1.den * b1.den) := by
    calc
      a1.num * b1.den * (a2.den * b2.den)
          = (a1.num * a2.den) * (b1.den * b2.den) := by
            simp only [Int.mul_assoc]; rw [Int.mul_left_comm b1.den a2.den b2.den]
      _ = (a2.num * a1.den) * (b1.den * b2.den) := by rw [ha]
      _ = a2.num * b2.den * (a1.den * b1.den) := by
            simp only [Int.mul_assoc]
            rw [Int.mul_comm b1.den b2.den, Int.mul_left_comm a1.den b2.den b1.den]
  have hr : (b1.num * a1.den) * (a2.den * b2.den) = (b2.num * a2.den) * (a1.den * b1.den) := by
    calc
      b1.num * a1.den * (a2.den * b2.den)
          = (b1.num * b2.den) * (a1.den * a2.den) := by
            simp only [Int.mul_assoc]
            rw [Int.mul_comm a2.den b2.den, Int.mul_left_comm a1.den b2.den a2.den]
      _ = (b2.num * b1.den) * (a1.den * a2.den) := by rw [hb]
      _ = b2.num * a2.den * (a1.den * b1.den) := by
            simp only [Int.mul_assoc]
            rw [Int.mul_comm a1.den a2.den, Int.mul_left_comm b1.den a2.den a1.den,
                Int.mul_comm b1.den a1.den]
  constructor
  · intro h
    have hmul : (a1.num * b1.den) * (a2.den * b2.den) < (b1.num * a1.den) * (a2.den * b2.den) :=
      Int.mul_lt_mul_of_pos_right h hp1
    rw [hl, hr] at hmul
    exact Int.lt_of_mul_lt_mul_right hmul (Int.le_of_lt hp2)
  · intro h
    have hmul : (a2.num * b2.den) * (a1.den * b1.den) < (b2.num * a2.den) * (a1.den * b1.den) :=
      Int.mul_lt_mul_of_pos_right h hp2
    rw [← hl, ← hr] at hmul
    exact Int.lt_of_mul_lt_mul_right hmul (Int.le_of_lt hp1)

theorem qLe_iff_congr {a1 a2 b1 b2 : QVal}
    (ha1 : a1.valid) (ha2 : a2.valid) (hb1 : b1.valid) (hb2 : b2.valid)
    (ha : qEquiv a1 a2) (hb : qEquiv b1 b2) :
    qLe a1 b1 ↔ qLe a2 b2 := by
  unfold qLe
  have hlt := qLt_iff_congr hb1 hb2 ha1 ha2 hb ha
  unfold qLt at hlt
  constructor
  · intro h
    exact Int.not_lt.mp (fun hgt => Int.not_lt_of_ge h (hlt.mpr hgt))
  · intro h
    exact Int.not_lt.mp (fun hgt => Int.not_lt_of_ge h (hlt.mp hgt))

/-- Exact integer power of a positive rational. -/
def qPowNat (r : QVal) : Nat → QVal
  | 0 => QVal.one
  | n + 1 => QVal.mul r (qPowNat r n)

def qPowInt (r : QVal) (e : Int) : QVal :=
  if e ≥ 0 then qPowNat r e.natAbs
  else qPowNat (QVal.inv r) e.natAbs

theorem qPos_powNat {r : QVal} (hr : r.pos) : ∀ n : Nat, (qPowNat r n).pos
  | 0 => qPos_one
  | n + 1 => qPos_mul hr (qPos_powNat hr n)

theorem qPos_powInt {r : QVal} (hr : r.pos) (e : Int) : (qPowInt r e).pos := by
  unfold qPowInt
  split
  · exact qPos_powNat hr e.natAbs
  · exact qPos_powNat (qPos_inv hr) e.natAbs

-- ============================================================================
-- Section 3: Physical Unit Atoms, Compound `UnitExpr`, and S10 Decomposition
-- ============================================================================

/-- Temperature scale tag for affine temperature rescaling (`degC <-> K <-> degF`). -/
inductive TempScale where
  | kelvin
  | celsius
  | fahrenheit
  deriving Repr, DecidableEq

/-- Canonical Stage 1 physical unit atoms mirroring `si_mech_entry` and
    `si_ext_entry` in `zed/selfhost/stage1_driver/static_units.zed`. -/
inductive UnitAtom where
  | km | m | cm | mm | inch | ft | mi
  | day | h | min | s | ms | us | ns
  | kg | g | mg
  | N | kN | J | kJ | Wh | kWh | W | kW | Hz | kHz
  | V | kV | mV | A | mA | Pa | kPa | bar | L | mL
  | mol | mmol | rad | bit | byte | KiB
  | K | degC | degF
  | unknown (tag : Nat)
  deriving Repr, DecidableEq

/-- Concrete inductive AST for compound physical unit expressions (`m/s`,
    `kg*m/s^2`, `J/(kg*K)`, `degC`, etc.). -/
inductive UnitExpr where
  | one
  | atom (a : UnitAtom)
  | mul (l r : UnitExpr)
  | div (l r : UnitExpr)
  | pow (u : UnitExpr) (e : Int)
  deriving Repr, DecidableEq

/-- Unit scale classification: linear multiplicative SI factor vs. affine
    temperature scale (`degC`, `degF`). Note that `K` is linear in compound
    units and also bridges affine temperature conversions. -/
inductive ScaleKind where
  | linear (scale : QVal)
  | affineTemp (ts : TempScale)
  deriving Repr, DecidableEq

/-- Decomposed physical unit: SI base-dimension vector + scale kind. -/
structure UnitDecomp where
  dims : DimVec
  kind : ScaleKind
  deriving Repr, DecidableEq

def UnitDecomp.valid (d : UnitDecomp) : Prop :=
  match d.kind with
  | .linear s => s.pos
  | .affineTemp _ => d.dims = dimTemp

/-- Lookup table for atomic physical units matching `static_units.zed`. -/
def atomDecomp : UnitAtom → Option UnitDecomp
  | .km      => some ⟨dimLength,   .linear ⟨1000, 1⟩⟩
  | .m       => some ⟨dimLength,   .linear ⟨1, 1⟩⟩
  | .cm      => some ⟨dimLength,   .linear ⟨1, 100⟩⟩
  | .mm      => some ⟨dimLength,   .linear ⟨1, 1000⟩⟩
  | .inch    => some ⟨dimLength,   .linear ⟨127, 5000⟩⟩
  | .ft      => some ⟨dimLength,   .linear ⟨381, 1250⟩⟩
  | .mi      => some ⟨dimLength,   .linear ⟨201168, 125⟩⟩
  | .day     => some ⟨dimTime,     .linear ⟨86400, 1⟩⟩
  | .h       => some ⟨dimTime,     .linear ⟨3600, 1⟩⟩
  | .min     => some ⟨dimTime,     .linear ⟨60, 1⟩⟩
  | .s       => some ⟨dimTime,     .linear ⟨1, 1⟩⟩
  | .ms      => some ⟨dimTime,     .linear ⟨1, 1000⟩⟩
  | .us      => some ⟨dimTime,     .linear ⟨1, 1000000⟩⟩
  | .ns      => some ⟨dimTime,     .linear ⟨1, 1000000000⟩⟩
  | .kg      => some ⟨dimMass,     .linear ⟨1, 1⟩⟩
  | .g       => some ⟨dimMass,     .linear ⟨1, 1000⟩⟩
  | .mg      => some ⟨dimMass,     .linear ⟨1, 1000000⟩⟩
  | .N       => some ⟨dimForce,    .linear ⟨1, 1⟩⟩
  | .kN      => some ⟨dimForce,    .linear ⟨1000, 1⟩⟩
  | .J       => some ⟨dimEnergy,   .linear ⟨1, 1⟩⟩
  | .kJ      => some ⟨dimEnergy,   .linear ⟨1000, 1⟩⟩
  | .Wh      => some ⟨dimEnergy,   .linear ⟨3600, 1⟩⟩
  | .kWh     => some ⟨dimEnergy,   .linear ⟨3600000, 1⟩⟩
  | .W       => some ⟨dimPower,    .linear ⟨1, 1⟩⟩
  | .kW      => some ⟨dimPower,    .linear ⟨1000, 1⟩⟩
  | .Hz      => some ⟨dimFreq,     .linear ⟨1, 1⟩⟩
  | .kHz     => some ⟨dimFreq,     .linear ⟨1000, 1⟩⟩
  | .V       => some ⟨dimVoltage,  .linear ⟨1, 1⟩⟩
  | .kV      => some ⟨dimVoltage,  .linear ⟨1000, 1⟩⟩
  | .mV      => some ⟨dimVoltage,  .linear ⟨1, 1000⟩⟩
  | .A       => some ⟨dimCurrent,  .linear ⟨1, 1⟩⟩
  | .mA      => some ⟨dimCurrent,  .linear ⟨1, 1000⟩⟩
  | .Pa      => some ⟨dimPressure, .linear ⟨1, 1⟩⟩
  | .kPa     => some ⟨dimPressure, .linear ⟨1000, 1⟩⟩
  | .bar     => some ⟨dimPressure, .linear ⟨100000, 1⟩⟩
  | .L       => some ⟨dimVolume,   .linear ⟨1, 1000⟩⟩
  | .mL      => some ⟨dimVolume,   .linear ⟨1, 1000000⟩⟩
  | .mol     => some ⟨dimAmount,   .linear ⟨1, 1⟩⟩
  | .mmol    => some ⟨dimAmount,   .linear ⟨1, 1000⟩⟩
  | .rad     => some ⟨dimAngle,    .linear ⟨1, 1⟩⟩
  | .bit     => some ⟨dimInfo,     .linear ⟨1, 1⟩⟩
  | .byte    => some ⟨dimInfo,     .linear ⟨8, 1⟩⟩
  | .KiB     => some ⟨dimInfo,     .linear ⟨8192, 1⟩⟩
  | .K       => some ⟨dimTemp,     .linear ⟨1, 1⟩⟩
  | .degC    => some ⟨dimTemp,     .affineTemp .celsius⟩
  | .degF    => some ⟨dimTemp,     .affineTemp .fahrenheit⟩
  | .unknown _ => none

theorem atomDecomp_valid {a : UnitAtom} {d : UnitDecomp} (h : atomDecomp a = some d) :
    d.valid := by
  cases a <;> simp [atomDecomp] at h <;> subst h <;> simp [UnitDecomp.valid, QVal.pos]

/-- S10 compound unit decomposition enforcing the affine-temperature guard:
    `degC` and `degF` are rejected in any compound `mul`/`div` or `pow` with `e ≠ 1`,
    matching `si_decompose_unit` line 103 of `static_units_algebra.zed`. -/
def decomposeUnit : UnitExpr → Option UnitDecomp
  | .one => some ⟨DimVec.zero, .linear QVal.one⟩
  | .atom a => atomDecomp a
  | .mul l r =>
    match decomposeUnit l, decomposeUnit r with
    | some ⟨dl, .linear sl⟩, some ⟨dr, .linear sr⟩ =>
      some ⟨DimVec.add dl dr, .linear (QVal.mul sl sr)⟩
    | _, _ => none
  | .div l r =>
    match decomposeUnit l, decomposeUnit r with
    | some ⟨dl, .linear sl⟩, some ⟨dr, .linear sr⟩ =>
      some ⟨DimVec.sub dl dr, .linear (QVal.div sl sr)⟩
    | _, _ => none
  | .pow u e =>
    if e.natAbs > 6 then none
    else match decomposeUnit u with
    | some ⟨du, .linear su⟩ =>
      some ⟨DimVec.scale e du, .linear (qPowInt su e)⟩
    | some ⟨du, .affineTemp ts⟩ =>
      if e = 1 then some ⟨du, .affineTemp ts⟩ else none
    | none => none

/-- Every successfully decomposed unit expression satisfies `UnitDecomp.valid`
    (positive rational scale for linear units, `dimTemp` for affine temperature). -/
theorem decomposeUnit_valid : ∀ (u : UnitExpr) (d : UnitDecomp),
    decomposeUnit u = some d → d.valid
  | .one, d, h => by
    simp [decomposeUnit] at h; subst h; exact qPos_one
  | .atom a, d, h => atomDecomp_valid h
  | .mul l r, d, h => by
    simp only [decomposeUnit] at h
    cases hl : decomposeUnit l with
    | none => simp [hl] at h
    | some dl =>
      cases hr : decomposeUnit r with
      | none => simp [hl, hr] at h
      | some dr =>
        cases dl with
        | mk dl_dims dl_kind =>
          cases dr with
          | mk dr_dims dr_kind =>
            cases dl_kind with
            | affineTemp _ => simp [hl, hr] at h
            | linear sl =>
              cases dr_kind with
              | affineTemp _ => simp [hl, hr] at h
              | linear sr =>
                simp [hl, hr] at h
                subst h
                have hvl := decomposeUnit_valid l ⟨dl_dims, .linear sl⟩ hl
                have hvr := decomposeUnit_valid r ⟨dr_dims, .linear sr⟩ hr
                exact qPos_mul hvl hvr
  | .div l r, d, h => by
    simp only [decomposeUnit] at h
    cases hl : decomposeUnit l with
    | none => simp [hl] at h
    | some dl =>
      cases hr : decomposeUnit r with
      | none => simp [hl, hr] at h
      | some dr =>
        cases dl with
        | mk dl_dims dl_kind =>
          cases dr with
          | mk dr_dims dr_kind =>
            cases dl_kind with
            | affineTemp _ => simp [hl, hr] at h
            | linear sl =>
              cases dr_kind with
              | affineTemp _ => simp [hl, hr] at h
              | linear sr =>
                simp [hl, hr] at h
                subst h
                have hvl := decomposeUnit_valid l ⟨dl_dims, .linear sl⟩ hl
                have hvr := decomposeUnit_valid r ⟨dr_dims, .linear sr⟩ hr
                exact qPos_div hvl hvr
  | .pow u e, d, h => by
    simp only [decomposeUnit] at h
    split at h
    · simp at h
    · cases hu : decomposeUnit u with
      | none => simp [hu] at h
      | some du =>
        cases du with
        | mk du_dims du_kind =>
          cases du_kind with
          | linear su =>
            simp [hu] at h
            subst h
            have hvu := decomposeUnit_valid u ⟨du_dims, .linear su⟩ hu
            exact qPos_powInt hvu e
          | affineTemp ts =>
            simp [hu] at h
            rcases h with ⟨_, rfl⟩
            exact decomposeUnit_valid u ⟨du_dims, .affineTemp ts⟩ hu

/-- Commensurability predicate matching `alg_unit_commensurable`: both units
    decompose cleanly and share identical SI base dimensions. -/
def commensurable (u1 u2 : UnitExpr) : Bool :=
  match decomposeUnit u1, decomposeUnit u2 with
  | some d1, some d2 => decide (d1.dims = d2.dims)
  | _, _ => false

theorem commensurable_symm (u1 u2 : UnitExpr) :
    commensurable u1 u2 = commensurable u2 u1 := by
  unfold commensurable
  cases decomposeUnit u1 with
  | none => cases decomposeUnit u2 <;> rfl
  | some d1 =>
    cases decomposeUnit u2 with
    | none => rfl
    | some d2 =>
      rcases Decidable.em (d1.dims = d2.dims) with h | h
      · simp [h]
      · have h' : d2.dims ≠ d1.dims := Ne.symm h
        simp [h, h']

theorem commensurable_trans {u1 u2 u3 : UnitExpr}
    (h12 : commensurable u1 u2 = true) (h23 : commensurable u2 u3 = true) :
    commensurable u1 u3 = true := by
  unfold commensurable at *
  cases hd1 : decomposeUnit u1 <;> simp [hd1] at h12
  cases hd2 : decomposeUnit u2 <;> simp [hd2] at h12 h23
  cases hd3 : decomposeUnit u3 <;> simp [hd3] at h23
  simp only [decide_eq_true_eq] at h12 h23 ⊢
  exact h12.trans h23

-- ============================================================================
-- Section 4: Denotational SI Semantics & Affine Temperature Rescaling
-- ============================================================================

/-- Exact Kelvin offset `273.15 = 27315 / 100` (matching `static_units_algebra.zed`). -/
def qKelvinOffset : QVal := ⟨27315, 100⟩
def qFahrOffset   : QVal := ⟨32, 1⟩
def qFiveNinths   : QVal := ⟨5, 9⟩
def qNineFifths   : QVal := ⟨9, 5⟩

theorem qValid_kelvinOffset : qKelvinOffset.valid := by simp [QVal.valid, qKelvinOffset]
theorem qValid_fahrOffset   : qFahrOffset.valid   := by simp [QVal.valid, qFahrOffset]
theorem qPos_fiveNinths     : qFiveNinths.pos     := by simp [QVal.pos, qFiveNinths]
theorem qPos_nineFifths     : qNineFifths.pos     := by simp [QVal.pos, qNineFifths]

/-- Convert a temperature value in `TempScale` to canonical Kelvin (`K`). -/
def tempToK (ts : TempScale) (v : QVal) : QVal :=
  match ts with
  | .kelvin     => v
  | .celsius    => QVal.add v qKelvinOffset
  | .fahrenheit => QVal.add (QVal.mul (QVal.sub v qFahrOffset) qFiveNinths) qKelvinOffset

/-- Convert a canonical Kelvin (`K`) value to `TempScale`. -/
def kToTemp (ts : TempScale) (vk : QVal) : QVal :=
  match ts with
  | .kelvin     => vk
  | .celsius    => QVal.sub vk qKelvinOffset
  | .fahrenheit => QVal.add (QVal.mul (QVal.sub vk qKelvinOffset) qNineFifths) qFahrOffset

/-- Extract `TempScale` when a decomposed unit is a temperature unit (`K`, `degC`, `degF`). -/
def asTempScale (d : UnitDecomp) : Option TempScale :=
  match d.kind with
  | .affineTemp ts => some ts
  | .linear s =>
    if d.dims = dimTemp ∧ s = QVal.one then some .kelvin else none

/-- Canonical SI denotational semantics of value `v` in decomposed unit `d`. -/
def toSI (d : UnitDecomp) (v : QVal) : QVal :=
  match d.kind with
  | .linear s => QVal.mul v s
  | .affineTemp ts => tempToK ts v

theorem qValid_tempToK (ts : TempScale) {v : QVal} (hv : v.valid) :
    (tempToK ts v).valid := by
  cases ts with
  | kelvin => exact hv
  | celsius => exact qValid_add hv qValid_kelvinOffset
  | fahrenheit =>
    exact qValid_add (qValid_mul (qValid_sub hv qValid_fahrOffset) qPos_fiveNinths.2) qValid_kelvinOffset

theorem qValid_kToTemp (ts : TempScale) {vk : QVal} (hv : vk.valid) :
    (kToTemp ts vk).valid := by
  cases ts with
  | kelvin => exact hv
  | celsius => exact qValid_sub hv qValid_kelvinOffset
  | fahrenheit =>
    exact qValid_add (qValid_mul (qValid_sub hv qValid_kelvinOffset) qPos_nineFifths.2) qValid_fahrOffset

theorem qValid_toSI {d : UnitDecomp} (hd : d.valid) {v : QVal} (hv : v.valid) :
    (toSI d v).valid := by
  unfold toSI
  cases hk : d.kind with
  | linear s =>
    simp [UnitDecomp.valid, hk] at hd
    exact qValid_mul hv hd.2
  | affineTemp ts =>
    exact qValid_tempToK ts hv

/-- Exact inverse law: `tempToK ts (kToTemp ts vk) ≈ vk`. -/
theorem tempToK_kToTemp (ts : TempScale) {vk : QVal} (hvk : vk.valid) :
    qEquiv (tempToK ts (kToTemp ts vk)) vk := by
  cases ts with
  | kelvin => exact qEquiv_refl vk
  | celsius =>
    unfold tempToK kToTemp
    exact qEquiv_sub_add_cancel vk qKelvinOffset
  | fahrenheit =>
    unfold tempToK kToTemp
    have hv1 : (QVal.mul (QVal.sub vk qKelvinOffset) qNineFifths).valid :=
      qValid_mul (qValid_sub hvk qValid_kelvinOffset) qPos_nineFifths.2
    have h1 : qEquiv (QVal.sub (QVal.add (QVal.mul (QVal.sub vk qKelvinOffset) qNineFifths) qFahrOffset) qFahrOffset)
                     (QVal.mul (QVal.sub vk qKelvinOffset) qNineFifths) :=
      qEquiv_add_sub_cancel _ qFahrOffset
    have h2 : qEquiv (QVal.mul (QVal.sub (QVal.add (QVal.mul (QVal.sub vk qKelvinOffset) qNineFifths) qFahrOffset) qFahrOffset) qFiveNinths)
                     (QVal.mul (QVal.mul (QVal.sub vk qKelvinOffset) qNineFifths) qFiveNinths) :=
      qEquiv_mul_congr h1 (qEquiv_refl qFiveNinths)
    have h3 : qEquiv (QVal.mul (QVal.mul (QVal.sub vk qKelvinOffset) qNineFifths) qFiveNinths)
                     (QVal.sub vk qKelvinOffset) :=
      qEquiv_mul_pair_cancel (QVal.sub vk qKelvinOffset)
    have h23 : qEquiv (QVal.mul (QVal.sub (QVal.add (QVal.mul (QVal.sub vk qKelvinOffset) qNineFifths) qFahrOffset) qFahrOffset) qFiveNinths)
                      (QVal.sub vk qKelvinOffset) :=
      qEquiv_trans (qValid_mul hv1 qPos_fiveNinths.2) h2 h3
    have h4 := qEquiv_add_congr h23 (qEquiv_refl qKelvinOffset)
    have h5 := qEquiv_sub_add_cancel vk qKelvinOffset
    exact qEquiv_trans (qValid_add (qValid_sub hvk qValid_kelvinOffset) qValid_kelvinOffset) h4 h5

/-- Exact inverse law: `kToTemp ts (tempToK ts v) ≈ v`. -/
theorem kToTemp_tempToK (ts : TempScale) {v : QVal} (hv : v.valid) :
    qEquiv (kToTemp ts (tempToK ts v)) v := by
  cases ts with
  | kelvin => exact qEquiv_refl v
  | celsius =>
    unfold tempToK kToTemp
    exact qEquiv_add_sub_cancel v qKelvinOffset
  | fahrenheit =>
    unfold tempToK kToTemp
    have hv1 : (QVal.mul (QVal.sub v qFahrOffset) qFiveNinths).valid :=
      qValid_mul (qValid_sub hv qValid_fahrOffset) qPos_fiveNinths.2
    have h1 : qEquiv (QVal.sub (QVal.add (QVal.mul (QVal.sub v qFahrOffset) qFiveNinths) qKelvinOffset) qKelvinOffset)
                     (QVal.mul (QVal.sub v qFahrOffset) qFiveNinths) :=
      qEquiv_add_sub_cancel _ qKelvinOffset
    have h2 : qEquiv (QVal.mul (QVal.sub (QVal.add (QVal.mul (QVal.sub v qFahrOffset) qFiveNinths) qKelvinOffset) qKelvinOffset) qNineFifths)
                     (QVal.mul (QVal.mul (QVal.sub v qFahrOffset) qFiveNinths) qNineFifths) :=
      qEquiv_mul_congr h1 (qEquiv_refl qNineFifths)
    have h3 : qEquiv (QVal.mul (QVal.mul (QVal.sub v qFahrOffset) qFiveNinths) qNineFifths)
                     (QVal.sub v qFahrOffset) :=
      qEquiv_mul_pair_cancel' (QVal.sub v qFahrOffset)
    have h23 : qEquiv (QVal.mul (QVal.sub (QVal.add (QVal.mul (QVal.sub v qFahrOffset) qFiveNinths) qKelvinOffset) qKelvinOffset) qNineFifths)
                      (QVal.sub v qFahrOffset) :=
      qEquiv_trans (qValid_mul hv1 qPos_nineFifths.2) h2 h3
    have h4 := qEquiv_add_congr h23 (qEquiv_refl qFahrOffset)
    have h5 := qEquiv_sub_add_cancel v qFahrOffset
    exact qEquiv_trans (qValid_add (qValid_sub hv qValid_fahrOffset) qValid_fahrOffset) h4 h5

/-- Exact rational rescaling modeling `alg_emit_unit_rescale` for `f64` carrier:
    handles both linear SI scale ratios and affine temperature conversions (`degC <-> K <-> degF`). -/
def rescaleQ (fromU toU : UnitExpr) (v : QVal) : Option QVal :=
  match decomposeUnit fromU, decomposeUnit toU with
  | some d1, some d2 =>
    if d1.dims ≠ d2.dims then none
    else match d1.kind, d2.kind with
    | .linear s1, .linear s2 =>
      some (QVal.mul v (QVal.div s1 s2))
    | _, _ =>
      match asTempScale d1, asTempScale d2 with
      | some ts1, some ts2 => some (kToTemp ts2 (tempToK ts1 v))
      | _, _ => none
  | _, _ => none

theorem rescaleQ_valid {u1 u2 : UnitExpr} {v v' : QVal} (hv : v.valid)
    (h : rescaleQ u1 u2 v = some v') : v'.valid := by
  unfold rescaleQ at h
  cases hd1 : decomposeUnit u1 with
  | none => simp [hd1] at h
  | some d1 =>
    cases hd2 : decomposeUnit u2 with
    | none => simp [hd1, hd2] at h
    | some d2 =>
      simp only [hd1, hd2] at h
      split at h
      · simp at h
      · have hvd1 := decomposeUnit_valid u1 d1 hd1
        have hvd2 := decomposeUnit_valid u2 d2 hd2
        cases hk1 : d1.kind with
        | linear s1 =>
          cases hk2 : d2.kind with
          | linear s2 =>
            simp [hk1, hk2] at h; subst h
            simp [UnitDecomp.valid, hk1] at hvd1
            simp [UnitDecomp.valid, hk2] at hvd2
            exact qValid_mul hv (qValid_div hvd1.2 hvd2)
          | affineTemp ts2 =>
            simp [hk1, hk2] at h
            cases hts1 : asTempScale d1 with
            | none => simp [hts1] at h
            | some ts1 =>
              cases hts2 : asTempScale d2 with
              | none => simp [hts1, hts2] at h
              | some ts2' =>
                simp [hts1, hts2] at h; subst h
                exact qValid_kToTemp ts2' (qValid_tempToK ts1 hv)
        | affineTemp ts1 =>
          simp [hk1] at h
          cases hts1 : asTempScale d1 with
          | none => simp [hts1] at h
          | some ts1' =>
            cases hts2 : asTempScale d2 with
            | none => simp [hts1, hts2] at h
            | some ts2' =>
              simp [hts1, hts2] at h; subst h
              exact qValid_kToTemp ts2' (qValid_tempToK ts1' hv)

private theorem toSI_eq_tempToK_of_asTempScale {d : UnitDecomp} {ts : TempScale}
    (h : asTempScale d = some ts) (v : QVal) :
    qEquiv (toSI d v) (tempToK ts v) := by
  unfold asTempScale at h
  cases hk : d.kind with
  | affineTemp ts' =>
    simp [hk] at h; subst h
    simp [toSI, hk, qEquiv_refl]
  | linear s =>
    simp [hk] at h
    rcases h with ⟨⟨_, hs⟩, hts⟩
    subst hs; subst hts
    unfold toSI tempToK qEquiv QVal.mul
    simp [hk, QVal.one]

private theorem tempToK_eq_toSI_of_asTempScale {d : UnitDecomp} {ts : TempScale}
    (h : asTempScale d = some ts) (v : QVal) :
    qEquiv (tempToK ts v) (toSI d v) :=
  qEquiv_symm (toSI_eq_tempToK_of_asTempScale h v)

/-- **S10 MASTER THEOREM (PHYSICAL SI INVARIANCE OF RESCALING)**:
    Every accepted rescaling `rescaleQ u1 u2 v = some v'` — whether linear SI
    (`km -> m`, `N*m -> kJ`, `J/(kg*K)`) or affine temperature (`degC <-> K <-> degF`) —
    preserves exact base dimensions and exact canonical SI physical value! -/
theorem rescaleQ_preserves_SI {u1 u2 : UnitExpr} {v v' : QVal} (hv : v.valid)
    (h : rescaleQ u1 u2 v = some v') :
    ∃ d1 d2, decomposeUnit u1 = some d1 ∧ decomposeUnit u2 = some d2 ∧
      d1.dims = d2.dims ∧ qEquiv (toSI d2 v') (toSI d1 v) := by
  unfold rescaleQ at h
  cases hd1 : decomposeUnit u1 with
  | none => simp [hd1] at h
  | some d1 =>
    cases hd2 : decomposeUnit u2 with
    | none => simp [hd1, hd2] at h
    | some d2 =>
      simp only [hd1, hd2] at h
      rcases Decidable.em (d1.dims = d2.dims) with hdim | hdim
      · simp only [hdim, ne_eq, not_true_eq_false, ↓reduceIte] at h
        refine ⟨d1, d2, rfl, rfl, hdim, ?_⟩
        cases hk1 : d1.kind with
        | linear s1 =>
          cases hk2 : d2.kind with
          | linear s2 =>
            simp [hk1, hk2] at h; subst h
            simp only [toSI, hk1, hk2]
            exact qEquiv_div_mul_cancel v s1 s2
          | affineTemp ts2 =>
            simp [hk1, hk2] at h
            cases hts1 : asTempScale d1 with
            | none => simp [hts1] at h
            | some ts1 =>
              cases hts2 : asTempScale d2 with
              | none => simp [hts1, hts2] at h
              | some ts2' =>
                simp [hts1, hts2] at h; subst h
                have hv2 : (tempToK ts1 v).valid := qValid_tempToK ts1 hv
                have h1 := toSI_eq_tempToK_of_asTempScale hts2 (kToTemp ts2' (tempToK ts1 v))
                have h2 := tempToK_kToTemp ts2' hv2
                have h3 := tempToK_eq_toSI_of_asTempScale hts1 v
                have hv1 : (tempToK ts2' (kToTemp ts2' (tempToK ts1 v))).valid :=
                  qValid_tempToK ts2' (qValid_kToTemp ts2' hv2)
                exact qEquiv_trans hv2 (qEquiv_trans hv1 h1 h2) h3
        | affineTemp ts1 =>
          simp [hk1] at h
          cases hts1 : asTempScale d1 with
          | none => simp [hts1] at h
          | some ts1' =>
            cases hts2 : asTempScale d2 with
            | none => simp [hts1, hts2] at h
            | some ts2' =>
              simp [hts1, hts2] at h; subst h
              have hv2 : (tempToK ts1' v).valid := qValid_tempToK ts1' hv
              have h1 := toSI_eq_tempToK_of_asTempScale hts2 (kToTemp ts2' (tempToK ts1' v))
              have h2 := tempToK_kToTemp ts2' hv2
              have h3 := tempToK_eq_toSI_of_asTempScale hts1 v
              have hv1 : (tempToK ts2' (kToTemp ts2' (tempToK ts1' v))).valid :=
                qValid_tempToK ts2' (qValid_kToTemp ts2' hv2)
              exact qEquiv_trans hv2 (qEquiv_trans hv1 h1 h2) h3
      · simp [hdim] at h

/-- **S10 AFFINE TEMPERATURE INVOLUTION (`degC -> K -> degC`)**:
    Rescaling any valid `degC` value to `K` and back to `degC` recovers an
    exact rationally equivalent value. -/
theorem rescale_degC_K_roundtrip (v : QVal) (hv : v.valid) :
    ∃ vk vc, rescaleQ (.atom .degC) (.atom .K) v = some vk ∧
             rescaleQ (.atom .K) (.atom .degC) vk = some vc ∧
             qEquiv vc v := by
  refine ⟨kToTemp .kelvin (tempToK .celsius v),
          kToTemp .celsius (tempToK .kelvin (kToTemp .kelvin (tempToK .celsius v))),
          rfl, rfl, ?_⟩
  exact kToTemp_tempToK .celsius hv

/-- **S10 AFFINE TEMPERATURE INVOLUTION (`K -> degC -> K`)**. -/
theorem rescale_K_degC_roundtrip (v : QVal) (hv : v.valid) :
    ∃ vc vk, rescaleQ (.atom .K) (.atom .degC) v = some vc ∧
             rescaleQ (.atom .degC) (.atom .K) vc = some vk ∧
             qEquiv vk v := by
  refine ⟨kToTemp .celsius (tempToK .kelvin v),
          kToTemp .kelvin (tempToK .celsius (kToTemp .celsius (tempToK .kelvin v))),
          rfl, rfl, ?_⟩
  exact tempToK_kToTemp .celsius hv

/-- **S10 AFFINE TEMPERATURE INVOLUTION (`degC -> degF -> degC`)**. -/
theorem rescale_degC_degF_roundtrip (v : QVal) (hv : v.valid) :
    ∃ vf vc, rescaleQ (.atom .degC) (.atom .degF) v = some vf ∧
             rescaleQ (.atom .degF) (.atom .degC) vf = some vc ∧
             qEquiv vc v := by
  refine ⟨kToTemp .fahrenheit (tempToK .celsius v),
          kToTemp .celsius (tempToK .fahrenheit (kToTemp .fahrenheit (tempToK .celsius v))),
          rfl, rfl, ?_⟩
  have h1 : qEquiv (tempToK .fahrenheit (kToTemp .fahrenheit (tempToK .celsius v))) (tempToK .celsius v) :=
    tempToK_kToTemp .fahrenheit (qValid_tempToK .celsius hv)
  have h2 : qEquiv (kToTemp .celsius (tempToK .fahrenheit (kToTemp .fahrenheit (tempToK .celsius v))))
                   (kToTemp .celsius (tempToK .celsius v)) :=
    qEquiv_sub_congr h1 (qEquiv_refl qKelvinOffset)
  have h3 : qEquiv (kToTemp .celsius (tempToK .celsius v)) v :=
    kToTemp_tempToK .celsius hv
  exact qEquiv_trans (qValid_kToTemp .celsius (qValid_tempToK .celsius hv)) h2 h3

/-- **S10 RESCALE COMPOSITIONALITY**:
    Rescaling `u1 -> u2` then `u2 -> u3` yields a value SI-equivalent to
    rescaling `u1 -> u3` directly. -/
theorem rescaleQ_compose_SI {u1 u2 u3 : UnitExpr} {v v12 v123 v13 : QVal} (hv : v.valid)
    (h12 : rescaleQ u1 u2 v = some v12)
    (h23 : rescaleQ u2 u3 v12 = some v123)
    (h13 : rescaleQ u1 u3 v = some v13) :
    ∃ d3, decomposeUnit u3 = some d3 ∧ qEquiv (toSI d3 v123) (toSI d3 v13) := by
  rcases rescaleQ_preserves_SI hv h12 with ⟨d1, d2, hd1, hd2, _, hsi12⟩
  have hv12 : v12.valid := rescaleQ_valid hv h12
  rcases rescaleQ_preserves_SI hv12 h23 with ⟨d2', d3, hd2', hd3, _, hsi23⟩
  rcases rescaleQ_preserves_SI hv h13 with ⟨d1', d3', hd1', hd3', _, hsi13⟩
  rw [hd2] at hd2'; injection hd2' with hEq2; subst hEq2
  rw [hd1] at hd1'; injection hd1' with hEq1; subst hEq1
  rw [hd3] at hd3'; injection hd3' with hEq3; subst hEq3
  have hvd1 := decomposeUnit_valid u1 d1 hd1
  have hvd2 := decomposeUnit_valid u2 d2 hd2
  have hsi_123_1 : qEquiv (toSI d3 v123) (toSI d1 v) :=
    qEquiv_trans (qValid_toSI hvd2 hv12) hsi23 hsi12
  refine ⟨d3, hd3, qEquiv_trans (qValid_toSI hvd1 hv) hsi_123_1 (qEquiv_symm hsi13)⟩

-- ============================================================================
-- Section 5: Exact Integer Rescaling & Zero-Truncation Guard
-- ============================================================================

/-- Exact integer rescaling modeling `alg_emit_unit_rescale` for `int` carrier:
    rejects affine temperature, incommensurable units, and lossy division
    (`(n * ratio.num) % ratio.den ≠ 0`). -/
def rescaleInt (fromU toU : UnitExpr) (n : Int) : Option Int :=
  match decomposeUnit fromU, decomposeUnit toU with
  | some d1, some d2 =>
    if d1.dims ≠ d2.dims then none
    else match d1.kind, d2.kind with
    | .linear s1, .linear s2 =>
      let ratio := QVal.div s1 s2
      if (n * ratio.num) % ratio.den = 0 then
        some ((n * ratio.num) / ratio.den)
      else none
    | _, _ => none
  | _, _ => none

/-- **S10 ZERO-TRUNCATION INTEGER RESCALING SOUNDNESS**:
    Every accepted integer rescaling `rescaleInt u1 u2 n = some n'` preserves
    exact canonical SI value with zero rounding/truncation loss. -/
theorem rescaleInt_exact_SI {u1 u2 : UnitExpr} {n n' : Int}
    (h : rescaleInt u1 u2 n = some n') :
    ∃ d1 d2, decomposeUnit u1 = some d1 ∧ decomposeUnit u2 = some d2 ∧
      d1.dims = d2.dims ∧ qEquiv (toSI d2 (QVal.ofInt n')) (toSI d1 (QVal.ofInt n)) := by
  unfold rescaleInt at h
  cases hd1 : decomposeUnit u1 with
  | none => simp [hd1] at h
  | some d1 =>
    cases hd2 : decomposeUnit u2 with
    | none => simp [hd1, hd2] at h
    | some d2 =>
      simp only [hd1, hd2] at h
      rcases Decidable.em (d1.dims = d2.dims) with hdim | hdim
      · simp only [hdim, ne_eq, not_true_eq_false, ↓reduceIte] at h
        cases hk1 : d1.kind with
        | affineTemp _ => simp [hk1] at h
        | linear s1 =>
          cases hk2 : d2.kind with
          | affineTemp _ => simp [hk1, hk2] at h
          | linear s2 =>
            simp only [hk1, hk2] at h
            split at h
            · rename_i hmod
              simp only [Option.some.injEq] at h
              subst h
              have hmod0 : (n * (QVal.div s1 s2).num) % (QVal.div s1 s2).den = 0 := by
                simpa using hmod
              have hdiv_exact :
                  ((n * (QVal.div s1 s2).num) / (QVal.div s1 s2).den) * (QVal.div s1 s2).den =
                  n * (QVal.div s1 s2).num := by
                have hdm := Int.emod_add_mul_ediv (n * (QVal.div s1 s2).num) (QVal.div s1 s2).den
                rw [hmod0, Int.zero_add, Int.mul_comm] at hdm
                exact hdm
              refine ⟨d1, d2, rfl, rfl, hdim, ?_⟩
              simp only [toSI, hk1, hk2, qEquiv, QVal.mul, QVal.ofInt, QVal.div, Int.one_mul] at *
              have h1 : ((n * (s1.num * s2.den)) / (s1.den * s2.num)) * (s1.den * s2.num) =
                        n * (s1.num * s2.den) := hdiv_exact
              calc
                ((n * (s1.num * s2.den)) / (s1.den * s2.num)) * s2.num * s1.den
                    = ((n * (s1.num * s2.den)) / (s1.den * s2.num)) * (s1.den * s2.num) := by
                      rw [Int.mul_assoc, Int.mul_comm s2.num s1.den]
                _ = n * (s1.num * s2.den) := h1
                _ = n * s1.num * s2.den := by rw [← Int.mul_assoc]
            · simp at h
      · simp [hdim] at h

-- ============================================================================
-- Section 6: Stage 1 AST, Static Unit Checker & Operational Semantics
-- ============================================================================

/-- Comparison operator (`==`, `<`, `<=`) matching `alg_emit_unit_cmp`. -/
inductive CmpOp where
  | eq
  | lt
  | le
  deriving Repr, DecidableEq

/-- Scalar numeric carrier matching Stage 1 (`#f64` vs `#int`). -/
inductive NumCarrier where
  | q    -- exact rational model of `#f64` unit carrier
  | int  -- exact `#int` unit carrier
  deriving Repr, DecidableEq

/-- Static unit type produced by the Stage 1 unit checker. -/
inductive UnitTy where
  | num (c : NumCarrier) (u : UnitExpr)
  | bool
  deriving Repr, DecidableEq

/-- Concrete Stage 1 expression AST with physical unit annotations, `.to(u)`
    rescaling, comparisons, arithmetic, and function calls. -/
inductive Expr where
  | litQ   (v : QVal) (u : UnitExpr)
  | litInt (n : Int) (u : UnitExpr)
  | var    (x : Nat)
  | add    (e1 e2 : Expr)
  | sub    (e1 e2 : Expr)
  | mul    (e1 e2 : Expr)
  | div    (e1 e2 : Expr)
  | toUnit (e : Expr) (target : UnitExpr)
  | cmp    (op : CmpOp) (e1 e2 : Expr)
  | call   (fnId : Nat) (arg : Expr)
  deriving Repr, DecidableEq

/-- Function signature with parameter carrier/unit, return carrier/unit, and body. -/
structure FnSig where
  paramCarrier : NumCarrier
  paramUnit    : UnitExpr
  retTy        : UnitTy
  body         : Expr
  deriving Repr, DecidableEq

/-- Runtime values carrying their dynamic unit tag for preservation verification. -/
inductive RuntimeVal where
  | vQ    (v : QVal) (u : UnitExpr)
  | vInt  (n : Int) (u : UnitExpr)
  | vBool (b : Bool)
  deriving Repr, DecidableEq

def TyEnv := Nat → Option UnitTy
def ValEnv := Nat → Option RuntimeVal
def FnTable := Nat → Option FnSig

def isLinearUnit (u : UnitExpr) : Bool :=
  match decomposeUnit u with
  | some ⟨_, .linear _⟩ => true
  | _ => false

def canRescaleCarrier (c : NumCarrier) (fromU toU : UnitExpr) : Bool :=
  if !commensurable fromU toU then false
  else match c with
  | .q   =>
    match decomposeUnit fromU, decomposeUnit toU with
    | some d1, some d2 =>
      match d1.kind, d2.kind with
      | .linear _, .linear _ => true
      | _, _ => (asTempScale d1).isSome && (asTempScale d2).isSome
    | _, _ => false
  | .int => isLinearUnit fromU && isLinearUnit toU

/-- Static Stage 1 unit typechecker modeling `static_units_algebra.zed`. -/
def typeCheck (sigs : FnTable) (Γ : TyEnv) : Expr → Option UnitTy
  | .litQ v u =>
    if v.den > 0 && (decomposeUnit u).isSome then some (.num .q u) else none
  | .litInt _ u =>
    if isLinearUnit u then some (.num .int u) else none
  | .var x => Γ x
  | .add e1 e2 =>
    match typeCheck sigs Γ e1, typeCheck sigs Γ e2 with
    | some (.num c1 u1), some (.num c2 u2) =>
      if decide (c1 = c2) && isLinearUnit u1 && isLinearUnit u2 && commensurable u1 u2 then
        some (.num c1 u2)
      else none
    | _, _ => none
  | .sub e1 e2 =>
    match typeCheck sigs Γ e1, typeCheck sigs Γ e2 with
    | some (.num c1 u1), some (.num c2 u2) =>
      if decide (c1 = c2) && isLinearUnit u1 && isLinearUnit u2 && commensurable u1 u2 then
        some (.num c1 u2)
      else none
    | _, _ => none
  | .mul e1 e2 =>
    match typeCheck sigs Γ e1, typeCheck sigs Γ e2 with
    | some (.num c1 u1), some (.num c2 u2) =>
      if decide (c1 = c2) && isLinearUnit u1 && isLinearUnit u2 then
        some (.num c1 (.mul u1 u2))
      else none
    | _, _ => none
  | .div e1 e2 =>
    match typeCheck sigs Γ e1, typeCheck sigs Γ e2 with
    | some (.num c1 u1), some (.num c2 u2) =>
      if decide (c1 = c2) && isLinearUnit u1 && isLinearUnit u2 then
        some (.num c1 (.div u1 u2))
      else none
    | _, _ => none
  | .toUnit e target =>
    match typeCheck sigs Γ e with
    | some (.num c u) =>
      if canRescaleCarrier c u target then some (.num c target) else none
    | _ => none
  | .cmp _ e1 e2 =>
    match typeCheck sigs Γ e1, typeCheck sigs Γ e2 with
    | some (.num c1 u1), some (.num c2 u2) =>
      if decide (c1 = c2) && canRescaleCarrier c1 u1 u2 then some .bool else none
    | _, _ => none
  | .call fnId arg =>
    match sigs fnId, typeCheck sigs Γ arg with
    | some sig, some (.num c au) =>
      if decide (c = sig.paramCarrier) && canRescaleCarrier c au sig.paramUnit then
        some sig.retTy
      else none
    | _, _ => none

/-- Exact `QVal` comparison predicate. -/
def evalCmpOpQ (op : CmpOp) (a b : QVal) : Bool :=
  match op with
  | .eq => qEqb a b
  | .lt => qLtb a b
  | .le => qLeb a b

/-- Exact `Int` comparison predicate. -/
def evalCmpOpInt (op : CmpOp) (a b : Int) : Bool :=
  match op with
  | .eq => decide (a = b)
  | .lt => decide (a < b)
  | .le => decide (a ≤ b)

/-- Models `alg_emit_unit_cmp` for `#f64` (`QVal`) operands: rescales `lhs` from
    `lu` to `ru` and compares in `ru`. -/
def evalCmpQ (op : CmpOp) (vl : QVal) (lu : UnitExpr) (vr : QVal) (ru : UnitExpr) : Option Bool :=
  match rescaleQ lu ru vl with
  | some vls => some (evalCmpOpQ op vls vr)
  | none => none

/-- Models `alg_emit_unit_cmp` for `#int` operands (lines 272–279 of
    `static_units_algebra.zed`): cross-multiplies `vl * ratio.num` vs
    `vr * ratio.den` with ZERO truncation! -/
def evalCmpInt (op : CmpOp) (vl : Int) (lu : UnitExpr) (vr : Int) (ru : UnitExpr) : Option Bool :=
  match decomposeUnit lu, decomposeUnit ru with
  | some d1, some d2 =>
    if d1.dims ≠ d2.dims then none
    else match d1.kind, d2.kind with
    | .linear s1, .linear s2 =>
      let ratio := QVal.div s1 s2
      some (evalCmpOpInt op (vl * ratio.num) (vr * ratio.den))
    | _, _ => none
  | _, _ => none

/-- Models `alg_emit_unit_call_arg_rescale`: rescales call argument from `au` to `pu`. -/
def evalCallArgRescale (rv : RuntimeVal) (pu : UnitExpr) : Option RuntimeVal :=
  match rv with
  | .vQ v au =>
    match rescaleQ au pu v with
    | some v' => some (.vQ v' pu)
    | none => none
  | .vInt n au =>
    match rescaleInt au pu n with
    | some n' => some (.vInt n' pu)
    | none => none
  | .vBool _ => none

/-- Big-step operational semantics for Stage 1 unit expressions. -/
def evalExpr (sigs : FnTable) : Nat → ValEnv → Expr → Option RuntimeVal
  | 0, _, _ => none
  | fuel + 1, ρ, e =>
    match e with
    | .litQ v u =>
      if v.den > 0 && (decomposeUnit u).isSome then some (.vQ v u) else none
    | .litInt n u =>
      if isLinearUnit u then some (.vInt n u) else none
    | .var x => ρ x
    | .add e1 e2 =>
      match evalExpr sigs fuel ρ e1, evalExpr sigs fuel ρ e2 with
      | some (.vQ v1 u1), some (.vQ v2 u2) =>
        if isLinearUnit u1 && isLinearUnit u2 then
          match rescaleQ u1 u2 v1 with
          | some v1' => some (.vQ (QVal.add v1' v2) u2)
          | none => none
        else none
      | some (.vInt n1 u1), some (.vInt n2 u2) =>
        match rescaleInt u1 u2 n1 with
        | some n1' => some (.vInt (n1' + n2) u2)
        | none => none
      | _, _ => none
    | .sub e1 e2 =>
      match evalExpr sigs fuel ρ e1, evalExpr sigs fuel ρ e2 with
      | some (.vQ v1 u1), some (.vQ v2 u2) =>
        if isLinearUnit u1 && isLinearUnit u2 then
          match rescaleQ u1 u2 v1 with
          | some v1' => some (.vQ (QVal.sub v1' v2) u2)
          | none => none
        else none
      | some (.vInt n1 u1), some (.vInt n2 u2) =>
        match rescaleInt u1 u2 n1 with
        | some n1' => some (.vInt (n1' - n2) u2)
        | none => none
      | _, _ => none
    | .mul e1 e2 =>
      match evalExpr sigs fuel ρ e1, evalExpr sigs fuel ρ e2 with
      | some (.vQ v1 u1), some (.vQ v2 u2) =>
        if isLinearUnit u1 && isLinearUnit u2 then
          some (.vQ (QVal.mul v1 v2) (.mul u1 u2))
        else none
      | some (.vInt n1 u1), some (.vInt n2 u2) =>
        if isLinearUnit u1 && isLinearUnit u2 then
          some (.vInt (n1 * n2) (.mul u1 u2))
        else none
      | _, _ => none
    | .div e1 e2 =>
      match evalExpr sigs fuel ρ e1, evalExpr sigs fuel ρ e2 with
      | some (.vQ v1 u1), some (.vQ v2 u2) =>
        if isLinearUnit u1 && isLinearUnit u2 && v2.num > 0 then
          some (.vQ (QVal.div v1 v2) (.div u1 u2))
        else none
      | some (.vInt n1 u1), some (.vInt n2 u2) =>
        if isLinearUnit u1 && isLinearUnit u2 && decide (n2 ≠ 0) && decide (n1 % n2 = 0) then
          some (.vInt (n1 / n2) (.div u1 u2))
        else none
      | _, _ => none
    | .toUnit e target =>
      match evalExpr sigs fuel ρ e with
      | some (.vQ v u) =>
        match rescaleQ u target v with
        | some v' => some (.vQ v' target)
        | none => none
      | some (.vInt n u) =>
        match rescaleInt u target n with
        | some n' => some (.vInt n' target)
        | none => none
      | _ => none
    | .cmp op e1 e2 =>
      match evalExpr sigs fuel ρ e1, evalExpr sigs fuel ρ e2 with
      | some (.vQ v1 u1), some (.vQ v2 u2) =>
        match evalCmpQ op v1 u1 v2 u2 with
        | some b => some (.vBool b)
        | none => none
      | some (.vInt n1 u1), some (.vInt n2 u2) =>
        match evalCmpInt op n1 u1 n2 u2 with
        | some b => some (.vBool b)
        | none => none
      | _, _ => none
    | .call fnId arg =>
      match sigs fnId, evalExpr sigs fuel ρ arg with
      | some sig, some rv =>
        match evalCallArgRescale rv sig.paramUnit with
        | some rv' =>
          let ρ' : ValEnv := fun x => if x = 0 then some rv' else none
          evalExpr sigs fuel ρ' sig.body
        | none => none
      | _, _ => none

-- ============================================================================
-- Section 7: Dimensional Invariance & Type Preservation Theorems
-- ============================================================================

/-- Value-type conformance relation (carries positive denominator validity). -/
def ValHasTy : RuntimeVal → UnitTy → Prop
  | .vQ v u, .num .q u' => u = u' ∧ v.valid ∧ (decomposeUnit u).isSome = true
  | .vInt _ u, .num .int u' => u = u' ∧ isLinearUnit u = true
  | .vBool _, .bool => True
  | _, _ => False

/-- Environment conformance: every typed variable maps to a conforming runtime value. -/
def EnvTyped (Γ : TyEnv) (ρ : ValEnv) : Prop :=
  ∀ x ty, Γ x = some ty → ∃ rv, ρ x = some rv ∧ ValHasTy rv ty

/-- Function table conformance: every declared function body typechecks in its
    parameter environment to its declared return type. -/
def SigsWellTyped (sigs : FnTable) : Prop :=
  ∀ fid sig, sigs fid = some sig →
    typeCheck sigs (fun x => if x = 0 then some (.num sig.paramCarrier sig.paramUnit) else none) sig.body =
      some sig.retTy

theorem isLinearUnit_mul {u1 u2 : UnitExpr}
    (h1 : isLinearUnit u1 = true) (h2 : isLinearUnit u2 = true) :
    isLinearUnit (.mul u1 u2) = true := by
  unfold isLinearUnit at *
  simp only [decomposeUnit]
  cases hd1 : decomposeUnit u1 with
  | none => simp [hd1] at h1
  | some d1 =>
    cases d1 with
    | mk d1_dims d1_kind =>
      cases d1_kind with
      | affineTemp _ => simp [hd1] at h1
      | linear s1 =>
        cases hd2 : decomposeUnit u2 with
        | none => simp [hd2] at h2
        | some d2 =>
          cases d2 with
          | mk d2_dims d2_kind =>
            cases d2_kind with
            | affineTemp _ => simp [hd2] at h2
            | linear s2 => rfl

theorem isLinearUnit_div {u1 u2 : UnitExpr}
    (h1 : isLinearUnit u1 = true) (h2 : isLinearUnit u2 = true) :
    isLinearUnit (.div u1 u2) = true := by
  unfold isLinearUnit at *
  simp only [decomposeUnit]
  cases hd1 : decomposeUnit u1 with
  | none => simp [hd1] at h1
  | some d1 =>
    cases d1 with
    | mk d1_dims d1_kind =>
      cases d1_kind with
      | affineTemp _ => simp [hd1] at h1
      | linear s1 =>
        cases hd2 : decomposeUnit u2 with
        | none => simp [hd2] at h2
        | some d2 =>
          cases d2 with
          | mk d2_dims d2_kind =>
            cases d2_kind with
            | affineTemp _ => simp [hd2] at h2
            | linear s2 => rfl

theorem isSome_of_isLinearUnit {u : UnitExpr} (h : isLinearUnit u = true) :
    (decomposeUnit u).isSome = true := by
  unfold isLinearUnit at h
  cases hd : decomposeUnit u with
  | none => simp [hd] at h
  | some _ => rfl

theorem rescaleQ_target_isSome {u1 u2 : UnitExpr} {v v' : QVal}
    (h : rescaleQ u1 u2 v = some v') : (decomposeUnit u2).isSome = true := by
  unfold rescaleQ at h
  cases hd1 : decomposeUnit u1 <;> simp [hd1] at h
  cases hd2 : decomposeUnit u2 <;> simp [hd2] at h
  rfl

theorem rescaleInt_target_linear {u1 u2 : UnitExpr} {n n' : Int}
    (h : rescaleInt u1 u2 n = some n') : isLinearUnit u2 = true := by
  unfold rescaleInt at h
  cases hd1 : decomposeUnit u1 with
  | none => simp [hd1] at h
  | some d1 =>
    cases hd2 : decomposeUnit u2 with
    | none => simp [hd1, hd2] at h
    | some d2 =>
      simp only [hd1, hd2] at h
      split at h
      · simp at h
      · cases d1 with
        | mk d1_dims d1_kind =>
          cases d1_kind with
          | affineTemp _ => simp at h
          | linear s1 =>
            cases d2 with
            | mk d2_dims d2_kind =>
              cases d2_kind with
              | affineTemp _ => simp at h
              | linear s2 => simp [isLinearUnit, hd2]

/-- **S10 MASTER PRESERVATION THEOREM (`evalExpr_preserves_type`)**:
    Every terminating evaluation of a statically well-typed Stage 1 expression
    preserves its carrier, physical unit annotation, and positive-denominator
    validity invariant. -/
theorem evalExpr_preserves_type (sigs : FnTable) (hsigs : SigsWellTyped sigs) :
    ∀ (fuel : Nat) (Γ : TyEnv) (ρ : ValEnv) (e : Expr) (ty : UnitTy) (rv : RuntimeVal),
      EnvTyped Γ ρ →
      typeCheck sigs Γ e = some ty →
      evalExpr sigs fuel ρ e = some rv →
      ValHasTy rv ty
  | 0, _, _, _, _, _, _, _, hev => by simp [evalExpr] at hev
  | fuel + 1, Γ, ρ, e, ty, rv, henv, htc, hev => by
    cases e with
    | litQ v u =>
      simp [typeCheck] at htc; simp [evalExpr] at hev
      rcases htc with ⟨⟨hv, hu⟩, rfl⟩
      rcases hev with ⟨_, rfl⟩
      exact ⟨rfl, hv, hu⟩
    | litInt n u =>
      simp [typeCheck] at htc; simp [evalExpr] at hev
      rcases htc with ⟨hu, rfl⟩
      rcases hev with ⟨_, rfl⟩
      exact ⟨rfl, hu⟩
    | var x =>
      simp [typeCheck] at htc; simp [evalExpr] at hev
      rcases henv x ty htc with ⟨rv', hrx, hty'⟩
      rw [hrx] at hev; injection hev with hEq; subst hEq
      exact hty'
    | add e1 e2 =>
      simp only [typeCheck] at htc; simp only [evalExpr] at hev
      cases ht1 : typeCheck sigs Γ e1 with
      | none => simp [ht1] at htc
      | some ty1 =>
        cases ht2 : typeCheck sigs Γ e2 with
        | none => simp [ht1, ht2] at htc
        | some ty2 =>
          cases he1 : evalExpr sigs fuel ρ e1 with
          | none => simp [he1] at hev
          | some rv1 =>
            cases he2 : evalExpr sigs fuel ρ e2 with
            | none => simp [he1, he2] at hev
            | some rv2 =>
              have hty1 := evalExpr_preserves_type sigs hsigs fuel Γ ρ e1 ty1 rv1 henv ht1 he1
              have hty2 := evalExpr_preserves_type sigs hsigs fuel Γ ρ e2 ty2 rv2 henv ht2 he2
              cases ty1 with
              | bool => simp [ht1, ht2] at htc
              | num c1 u1 =>
                cases ty2 with
                | bool => simp [ht1, ht2] at htc
                | num c2 u2 =>
                  simp only [ht1, ht2] at htc
                  split at htc
                  · rename_i hcond
                    simp only [Option.some.injEq] at htc; subst htc
                    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
                    rcases hcond with ⟨⟨⟨hceq, _⟩, _⟩, _⟩
                    subst hceq
                    cases c1 with
                    | q =>
                      cases rv1 with
                      | vInt _ _ => exact False.elim hty1
                      | vBool _ => exact False.elim hty1
                      | vQ v1 u1' =>
                        cases rv2 with
                        | vInt _ _ => exact False.elim hty2
                        | vBool _ => exact False.elim hty2
                        | vQ v2 u2' =>
                          rcases hty1 with ⟨hu1eq, hv1, _⟩
                          rcases hty2 with ⟨hu2eq, hv2, hu2⟩
                          subst hu1eq; subst hu2eq
                          simp only [he1, he2] at hev
                          split at hev
                          · cases hres : rescaleQ u1' u2' v1 with
                            | none => simp [hres] at hev
                            | some v1' =>
                              simp [hres] at hev; subst hev
                              exact ⟨rfl, qValid_add (rescaleQ_valid hv1 hres) hv2, hu2⟩
                          · simp at hev
                    | int =>
                      cases rv1 with
                      | vQ _ _ => exact False.elim hty1
                      | vBool _ => exact False.elim hty1
                      | vInt n1 u1' =>
                        cases rv2 with
                        | vQ _ _ => exact False.elim hty2
                        | vBool _ => exact False.elim hty2
                        | vInt n2 u2' =>
                          rcases hty1 with ⟨hu1eq, _⟩
                          rcases hty2 with ⟨hu2eq, hu2⟩
                          subst hu1eq; subst hu2eq
                          simp only [he1, he2] at hev
                          cases hres : rescaleInt u1' u2' n1 with
                          | none => simp [hres] at hev
                          | some n1' =>
                            simp [hres] at hev; subst hev
                            exact ⟨rfl, hu2⟩
                  · simp at htc
    | sub e1 e2 =>
      simp only [typeCheck] at htc; simp only [evalExpr] at hev
      cases ht1 : typeCheck sigs Γ e1 with
      | none => simp [ht1] at htc
      | some ty1 =>
        cases ht2 : typeCheck sigs Γ e2 with
        | none => simp [ht1, ht2] at htc
        | some ty2 =>
          cases he1 : evalExpr sigs fuel ρ e1 with
          | none => simp [he1] at hev
          | some rv1 =>
            cases he2 : evalExpr sigs fuel ρ e2 with
            | none => simp [he1, he2] at hev
            | some rv2 =>
              have hty1 := evalExpr_preserves_type sigs hsigs fuel Γ ρ e1 ty1 rv1 henv ht1 he1
              have hty2 := evalExpr_preserves_type sigs hsigs fuel Γ ρ e2 ty2 rv2 henv ht2 he2
              cases ty1 with
              | bool => simp [ht1, ht2] at htc
              | num c1 u1 =>
                cases ty2 with
                | bool => simp [ht1, ht2] at htc
                | num c2 u2 =>
                  simp only [ht1, ht2] at htc
                  split at htc
                  · rename_i hcond
                    simp only [Option.some.injEq] at htc; subst htc
                    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
                    rcases hcond with ⟨⟨⟨hceq, _⟩, _⟩, _⟩
                    subst hceq
                    cases c1 with
                    | q =>
                      cases rv1 with
                      | vInt _ _ => exact False.elim hty1
                      | vBool _ => exact False.elim hty1
                      | vQ v1 u1' =>
                        cases rv2 with
                        | vInt _ _ => exact False.elim hty2
                        | vBool _ => exact False.elim hty2
                        | vQ v2 u2' =>
                          rcases hty1 with ⟨hu1eq, hv1, _⟩
                          rcases hty2 with ⟨hu2eq, hv2, hu2⟩
                          subst hu1eq; subst hu2eq
                          simp only [he1, he2] at hev
                          split at hev
                          · cases hres : rescaleQ u1' u2' v1 with
                            | none => simp [hres] at hev
                            | some v1' =>
                              simp [hres] at hev; subst hev
                              exact ⟨rfl, qValid_sub (rescaleQ_valid hv1 hres) hv2, hu2⟩
                          · simp at hev
                    | int =>
                      cases rv1 with
                      | vQ _ _ => exact False.elim hty1
                      | vBool _ => exact False.elim hty1
                      | vInt n1 u1' =>
                        cases rv2 with
                        | vQ _ _ => exact False.elim hty2
                        | vBool _ => exact False.elim hty2
                        | vInt n2 u2' =>
                          rcases hty1 with ⟨hu1eq, _⟩
                          rcases hty2 with ⟨hu2eq, hu2⟩
                          subst hu1eq; subst hu2eq
                          simp only [he1, he2] at hev
                          cases hres : rescaleInt u1' u2' n1 with
                          | none => simp [hres] at hev
                          | some n1' =>
                            simp [hres] at hev; subst hev
                            exact ⟨rfl, hu2⟩
                  · simp at htc
    | mul e1 e2 =>
      simp only [typeCheck] at htc; simp only [evalExpr] at hev
      cases ht1 : typeCheck sigs Γ e1 with
      | none => simp [ht1] at htc
      | some ty1 =>
        cases ht2 : typeCheck sigs Γ e2 with
        | none => simp [ht1, ht2] at htc
        | some ty2 =>
          cases he1 : evalExpr sigs fuel ρ e1 with
          | none => simp [he1] at hev
          | some rv1 =>
            cases he2 : evalExpr sigs fuel ρ e2 with
            | none => simp [he1, he2] at hev
            | some rv2 =>
              have hty1 := evalExpr_preserves_type sigs hsigs fuel Γ ρ e1 ty1 rv1 henv ht1 he1
              have hty2 := evalExpr_preserves_type sigs hsigs fuel Γ ρ e2 ty2 rv2 henv ht2 he2
              cases ty1 with
              | bool => simp [ht1, ht2] at htc
              | num c1 u1 =>
                cases ty2 with
                | bool => simp [ht1, ht2] at htc
                | num c2 u2 =>
                  simp only [ht1, ht2] at htc
                  split at htc
                  · rename_i hcond
                    simp only [Option.some.injEq] at htc; subst htc
                    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
                    rcases hcond with ⟨⟨hceq, hlu1⟩, hlu2⟩
                    subst hceq
                    cases c1 with
                    | q =>
                      cases rv1 with
                      | vInt _ _ => exact False.elim hty1
                      | vBool _ => exact False.elim hty1
                      | vQ v1 u1' =>
                        cases rv2 with
                        | vInt _ _ => exact False.elim hty2
                        | vBool _ => exact False.elim hty2
                        | vQ v2 u2' =>
                          rcases hty1 with ⟨hu1eq, hv1, _⟩
                          rcases hty2 with ⟨hu2eq, hv2, _⟩
                          subst hu1eq; subst hu2eq
                          simp [he1, he2, hlu1, hlu2] at hev; subst hev
                          exact ⟨rfl, qValid_mul hv1 hv2, isSome_of_isLinearUnit (isLinearUnit_mul hlu1 hlu2)⟩
                    | int =>
                      cases rv1 with
                      | vQ _ _ => exact False.elim hty1
                      | vBool _ => exact False.elim hty1
                      | vInt n1 u1' =>
                        cases rv2 with
                        | vQ _ _ => exact False.elim hty2
                        | vBool _ => exact False.elim hty2
                        | vInt n2 u2' =>
                          rcases hty1 with ⟨hu1eq, _⟩
                          rcases hty2 with ⟨hu2eq, _⟩
                          subst hu1eq; subst hu2eq
                          simp [he1, he2, hlu1, hlu2] at hev; subst hev
                          exact ⟨rfl, isLinearUnit_mul hlu1 hlu2⟩
                  · simp at htc
    | div e1 e2 =>
      simp only [typeCheck] at htc; simp only [evalExpr] at hev
      cases ht1 : typeCheck sigs Γ e1 with
      | none => simp [ht1] at htc
      | some ty1 =>
        cases ht2 : typeCheck sigs Γ e2 with
        | none => simp [ht1, ht2] at htc
        | some ty2 =>
          cases he1 : evalExpr sigs fuel ρ e1 with
          | none => simp [he1] at hev
          | some rv1 =>
            cases he2 : evalExpr sigs fuel ρ e2 with
            | none => simp [he1, he2] at hev
            | some rv2 =>
              have hty1 := evalExpr_preserves_type sigs hsigs fuel Γ ρ e1 ty1 rv1 henv ht1 he1
              have hty2 := evalExpr_preserves_type sigs hsigs fuel Γ ρ e2 ty2 rv2 henv ht2 he2
              cases ty1 with
              | bool => simp [ht1, ht2] at htc
              | num c1 u1 =>
                cases ty2 with
                | bool => simp [ht1, ht2] at htc
                | num c2 u2 =>
                  simp only [ht1, ht2] at htc
                  split at htc
                  · rename_i hcond
                    simp only [Option.some.injEq] at htc; subst htc
                    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
                    rcases hcond with ⟨⟨hceq, hlu1⟩, hlu2⟩
                    subst hceq
                    cases c1 with
                    | q =>
                      cases rv1 with
                      | vInt _ _ => exact False.elim hty1
                      | vBool _ => exact False.elim hty1
                      | vQ v1 u1' =>
                        cases rv2 with
                        | vInt _ _ => exact False.elim hty2
                        | vBool _ => exact False.elim hty2
                        | vQ v2 u2' =>
                          rcases hty1 with ⟨hu1eq, hv1, _⟩
                          rcases hty2 with ⟨hu2eq, hv2, _⟩
                          subst hu1eq; subst hu2eq
                          simp only [he1, he2] at hev
                          split at hev
                          · rename_i hpos
                            simp only [Option.some.injEq] at hev; subst hev
                            simp only [Bool.and_eq_true, decide_eq_true_eq] at hpos
                            exact ⟨rfl, qValid_div hv1 ⟨hpos.2, hv2⟩,
                                   isSome_of_isLinearUnit (isLinearUnit_div hlu1 hlu2)⟩
                          · simp at hev
                    | int =>
                      cases rv1 with
                      | vQ _ _ => exact False.elim hty1
                      | vBool _ => exact False.elim hty1
                      | vInt n1 u1' =>
                        cases rv2 with
                        | vQ _ _ => exact False.elim hty2
                        | vBool _ => exact False.elim hty2
                        | vInt n2 u2' =>
                          rcases hty1 with ⟨hu1eq, _⟩
                          rcases hty2 with ⟨hu2eq, _⟩
                          subst hu1eq; subst hu2eq
                          simp only [he1, he2] at hev
                          split at hev
                          · simp only [Option.some.injEq] at hev; subst hev
                            exact ⟨rfl, isLinearUnit_div hlu1 hlu2⟩
                          · simp at hev
                  · simp at htc
    | toUnit e1 target =>
      simp only [typeCheck] at htc; simp only [evalExpr] at hev
      cases ht1 : typeCheck sigs Γ e1 with
      | none => simp [ht1] at htc
      | some ty1 =>
        cases he1 : evalExpr sigs fuel ρ e1 with
        | none => simp [he1] at hev
        | some rv1 =>
          have hty1 := evalExpr_preserves_type sigs hsigs fuel Γ ρ e1 ty1 rv1 henv ht1 he1
          cases ty1 with
          | bool => simp [ht1] at htc
          | num c u =>
            simp only [ht1] at htc
            split at htc
            · simp only [Option.some.injEq] at htc; subst htc
              cases c with
              | q =>
                cases rv1 with
                | vInt _ _ => exact False.elim hty1
                | vBool _ => exact False.elim hty1
                | vQ v1 u' =>
                  rcases hty1 with ⟨hueq, hv1, _⟩
                  subst hueq
                  simp only [he1] at hev
                  cases hres : rescaleQ u' target v1 with
                  | none => simp [hres] at hev
                  | some v' =>
                    simp [hres] at hev; subst hev
                    exact ⟨rfl, rescaleQ_valid hv1 hres, rescaleQ_target_isSome hres⟩
              | int =>
                cases rv1 with
                | vQ _ _ => exact False.elim hty1
                | vBool _ => exact False.elim hty1
                | vInt n1 u' =>
                  rcases hty1 with ⟨hueq, _⟩
                  subst hueq
                  simp only [he1] at hev
                  cases hres : rescaleInt u' target n1 with
                  | none => simp [hres] at hev
                  | some n' =>
                    simp [hres] at hev; subst hev
                    exact ⟨rfl, rescaleInt_target_linear hres⟩
            · simp at htc
    | cmp op e1 e2 =>
      simp only [typeCheck] at htc; simp only [evalExpr] at hev
      cases ht1 : typeCheck sigs Γ e1 with
      | none => simp [ht1] at htc
      | some ty1 =>
        cases ht2 : typeCheck sigs Γ e2 with
        | none => simp [ht1, ht2] at htc
        | some ty2 =>
          cases ty1 with
          | bool => simp [ht1, ht2] at htc
          | num c1 u1 =>
            cases ty2 with
            | bool => simp [ht1, ht2] at htc
            | num c2 u2 =>
              simp only [ht1, ht2] at htc
              split at htc
              · simp only [Option.some.injEq] at htc; subst htc
                cases he1 : evalExpr sigs fuel ρ e1 with
                | none => simp [he1] at hev
                | some rv1 =>
                  cases he2 : evalExpr sigs fuel ρ e2 with
                  | none => simp [he1, he2] at hev
                  | some rv2 =>
                    simp only [he1, he2] at hev
                    cases rv1 with
                    | vBool _ => simp at hev
                    | vQ v1 u1' =>
                      cases rv2 with
                      | vInt _ _ => simp at hev
                      | vBool _ => simp at hev
                      | vQ v2 u2' =>
                        cases hcmp : evalCmpQ op v1 u1' v2 u2' with
                        | none => simp [hcmp] at hev
                        | some b => simp [hcmp] at hev; subst hev; trivial
                    | vInt n1 u1' =>
                      cases rv2 with
                      | vQ _ _ => simp at hev
                      | vBool _ => simp at hev
                      | vInt n2 u2' =>
                        cases hcmp : evalCmpInt op n1 u1' n2 u2' with
                        | none => simp [hcmp] at hev
                        | some b => simp [hcmp] at hev; subst hev; trivial
              · simp at htc
    | call fnId arg =>
      simp only [typeCheck] at htc; simp only [evalExpr] at hev
      cases hsig : sigs fnId with
      | none => simp [hsig] at htc
      | some sig =>
        cases hta : typeCheck sigs Γ arg with
        | none => simp [hsig, hta] at htc
        | some tya =>
          cases tya with
          | bool => simp [hsig, hta] at htc
          | num c au =>
            simp only [hsig, hta] at htc
            split at htc
            · rename_i hcond
              simp only [Option.some.injEq] at htc; subst htc
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
              rcases hcond with ⟨hceq, _⟩
              cases hea : evalExpr sigs fuel ρ arg with
              | none => simp [hsig, hea] at hev
              | some rva =>
                have htya := evalExpr_preserves_type sigs hsigs fuel Γ ρ arg (.num c au) rva henv hta hea
                simp only [hsig, hea] at hev
                cases harg : evalCallArgRescale rva sig.paramUnit with
                | none => simp [harg] at hev
                | some rv' =>
                  simp only [harg] at hev
                  have hrv'_ty : ValHasTy rv' (.num sig.paramCarrier sig.paramUnit) := by
                    cases hpc : sig.paramCarrier with
                    | q =>
                      have hcq : c = .q := hceq.trans hpc
                      subst hcq
                      cases rva with
                      | vInt _ _ => exact False.elim htya
                      | vBool _ => exact False.elim htya
                      | vQ va au' =>
                        rcases htya with ⟨haueq, hva, _⟩
                        subst haueq
                        simp only [evalCallArgRescale] at harg
                        cases hres : rescaleQ au' sig.paramUnit va with
                        | none => simp [hres] at harg
                        | some v' =>
                          simp [hres] at harg; subst harg
                          exact ⟨rfl, rescaleQ_valid hva hres, rescaleQ_target_isSome hres⟩
                    | int =>
                      have hci : c = .int := hceq.trans hpc
                      subst hci
                      cases rva with
                      | vQ _ _ => exact False.elim htya
                      | vBool _ => exact False.elim htya
                      | vInt na au' =>
                        rcases htya with ⟨haueq, _⟩
                        subst haueq
                        simp only [evalCallArgRescale] at harg
                        cases hres : rescaleInt au' sig.paramUnit na with
                        | none => simp [hres] at harg
                        | some n' =>
                          simp [hres] at harg; subst harg
                          exact ⟨rfl, rescaleInt_target_linear hres⟩
                  have henv' :
                      EnvTyped
                        (fun x => if x = 0 then some (.num sig.paramCarrier sig.paramUnit) else none)
                        (fun x => if x = 0 then some rv' else none) := by
                    intro x tx htx
                    rcases Decidable.em (x = 0) with hx | hx
                    · subst hx; simp at htx; subst htx; exact ⟨rv', rfl, hrv'_ty⟩
                    · simp [hx] at htx
                  exact evalExpr_preserves_type sigs hsigs fuel _ _ sig.body sig.retTy rv
                    henv' (hsigs fnId sig hsig) hev
            · simp at htc

-- ============================================================================
-- Section 8: Call-Arg & Comparison Dimensional Invariance Master Theorems
-- ============================================================================

/-- **S10 MASTER THEOREM (CALL-ARG DIMENSIONAL INVARIANCE)**:
    Passing two physically SI-equivalent values `(v1, u1)` and `(v2, u2)` (e.g.,
    `1000 m` vs `1 km`, or `0 degC` vs `273.15 K` vs `32 degF`) to a function
    expecting parameter unit `pu` rescales both arguments to SI-equivalent
    values in `pu`. -/
theorem call_arg_dimensional_invariance
    {u1 u2 pu : UnitExpr} {v1 v2 v1' v2' : QVal}
    (hv1 : v1.valid) (hv2 : v2.valid)
    (h1 : evalCallArgRescale (.vQ v1 u1) pu = some (.vQ v1' pu))
    (h2 : evalCallArgRescale (.vQ v2 u2) pu = some (.vQ v2' pu))
    (hSI : ∀ d1 d2, decomposeUnit u1 = some d1 → decomposeUnit u2 = some d2 →
      qEquiv (toSI d1 v1) (toSI d2 v2)) :
    ∃ dp, decomposeUnit pu = some dp ∧ qEquiv (toSI dp v1') (toSI dp v2') := by
  simp only [evalCallArgRescale] at h1 h2
  cases hr1 : rescaleQ u1 pu v1 with
  | none => simp [hr1] at h1
  | some w1 =>
    simp [hr1] at h1; subst h1
    cases hr2 : rescaleQ u2 pu v2 with
    | none => simp [hr2] at h2
    | some w2 =>
      simp [hr2] at h2; subst h2
      rcases rescaleQ_preserves_SI hv1 hr1 with ⟨d1, dp1, hd1, hdp1, _, hsi1⟩
      rcases rescaleQ_preserves_SI hv2 hr2 with ⟨d2, dp2, hd2, hdp2, _, hsi2⟩
      rw [hdp1] at hdp2; injection hdp2 with hEq; subst hEq
      have hvd1 := decomposeUnit_valid u1 d1 hd1
      have hvd2 := decomposeUnit_valid u2 d2 hd2
      have h12 := hSI d1 d2 hd1 hd2
      have h1_to_2 : qEquiv (toSI dp1 w1) (toSI d2 v2) :=
        qEquiv_trans (qValid_toSI hvd1 hv1) hsi1 h12
      exact ⟨dp1, hdp1, qEquiv_trans (qValid_toSI hvd2 hv2) h1_to_2 (qEquiv_symm hsi2)⟩

private theorem evalCmpOpQ_congr {op : CmpOp} {a1 a2 b1 b2 : QVal}
    (ha1 : a1.valid) (ha2 : a2.valid) (hb1 : b1.valid) (hb2 : b2.valid)
    (ha : qEquiv a1 a2) (hb : qEquiv b1 b2) :
    evalCmpOpQ op a1 b1 = evalCmpOpQ op a2 b2 := by
  cases op with
  | eq =>
    unfold evalCmpOpQ qEqb
    have hiff : a1.num * b1.den = b1.num * a1.den ↔ a2.num * b2.den = b2.num * a2.den := by
      constructor
      · intro h
        exact qEquiv_trans hb1 (qEquiv_trans ha1 (qEquiv_symm ha) h) hb
      · intro h
        exact qEquiv_trans hb2 (qEquiv_trans ha2 ha h) (qEquiv_symm hb)
    rcases Decidable.em (a1.num * b1.den = b1.num * a1.den) with h1 | h1
    · have h2 := hiff.mp h1; simp [h1, h2]
    · have h2 : a2.num * b2.den ≠ b2.num * a2.den := fun hc => h1 (hiff.mpr hc)
      simp [h1, h2]
  | lt =>
    unfold evalCmpOpQ qLtb
    have hiff := qLt_iff_congr ha1 ha2 hb1 hb2 ha hb
    unfold qLt at hiff
    rcases Decidable.em (a1.num * b1.den < b1.num * a1.den) with h1 | h1
    · have h2 := hiff.mp h1; simp [h1, h2]
    · have h2 : ¬ (a2.num * b2.den < b2.num * a2.den) := fun hc => h1 (hiff.mpr hc)
      simp [h1, h2]
  | le =>
    unfold evalCmpOpQ qLeb
    have hiff := qLe_iff_congr ha1 ha2 hb1 hb2 ha hb
    unfold qLe at hiff
    rcases Decidable.em (a1.num * b1.den ≤ b1.num * a1.den) with h1 | h1
    · have h2 := hiff.mp h1; simp [h1, h2]
    · have h2 : ¬ (a2.num * b2.den ≤ b2.num * a2.den) := fun hc => h1 (hiff.mpr hc)
      simp [h1, h2]

/-- Multiplying both sides of a rational comparison by a positive rational `s`
    preserves `==`, `<`, and `<=`. -/
private theorem qMul_pos_preserves_cmp (op : CmpOp) {s : QVal} (hs : s.pos) (a b : QVal) :
    evalCmpOpQ op (QVal.mul a s) (QVal.mul b s) = evalCmpOpQ op a b := by
  rcases hs with ⟨hsn, hsd⟩
  have hspos : 0 < s.num * s.den := int_mul_pos hsn hsd
  have hl : (a.num * s.num) * (b.den * s.den) = (a.num * b.den) * (s.num * s.den) := by
    simp only [Int.mul_assoc]; rw [Int.mul_left_comm s.num b.den s.den]
  have hr : (b.num * s.num) * (a.den * s.den) = (b.num * a.den) * (s.num * s.den) := by
    simp only [Int.mul_assoc]; rw [Int.mul_left_comm s.num a.den s.den]
  cases op with
  | eq =>
    unfold evalCmpOpQ qEqb QVal.mul
    simp only [hl, hr]
    have hiff : (a.num * b.den) * (s.num * s.den) = (b.num * a.den) * (s.num * s.den) ↔
                a.num * b.den = b.num * a.den :=
      ⟨int_mul_right_cancel (by omega), fun h => by rw [h]⟩
    rcases Decidable.em (a.num * b.den = b.num * a.den) with h | h
    · simp [h]
    · have h' : (a.num * b.den) * (s.num * s.den) ≠ (b.num * a.den) * (s.num * s.den) :=
        fun hc => h (hiff.mp hc)
      simp [h, h']
  | lt =>
    unfold evalCmpOpQ qLtb QVal.mul
    simp only [hl, hr]
    have hiff : (a.num * b.den) * (s.num * s.den) < (b.num * a.den) * (s.num * s.den) ↔
                a.num * b.den < b.num * a.den :=
      ⟨fun h => Int.lt_of_mul_lt_mul_right h (Int.le_of_lt hspos),
       fun h => Int.mul_lt_mul_of_pos_right h hspos⟩
    rcases Decidable.em (a.num * b.den < b.num * a.den) with h | h
    · simp [h, hiff.mpr h]
    · have h' : ¬ ((a.num * b.den) * (s.num * s.den) < (b.num * a.den) * (s.num * s.den)) :=
        fun hc => h (hiff.mp hc)
      simp [h, h']
  | le =>
    unfold evalCmpOpQ qLeb QVal.mul
    simp only [hl, hr]
    have hiff : (a.num * b.den) * (s.num * s.den) ≤ (b.num * a.den) * (s.num * s.den) ↔
                a.num * b.den ≤ b.num * a.den :=
      ⟨fun h => Int.le_of_mul_le_mul_right h hspos,
       fun h => Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hspos)⟩
    rcases Decidable.em (a.num * b.den ≤ b.num * a.den) with h | h
    · simp [h, hiff.mpr h]
    · have h' : ¬ ((a.num * b.den) * (s.num * s.den) ≤ (b.num * a.den) * (s.num * s.den)) :=
        fun hc => h (hiff.mp hc)
      simp [h, h']

/-- Adding a constant rational `c` (`0 < c.den`) to both sides preserves `==`, `<`, `<=`. -/
private theorem qAdd_right_preserves_cmp (op : CmpOp) {c : QVal} (hc : c.valid) (a b : QVal) :
    evalCmpOpQ op (QVal.add a c) (QVal.add b c) = evalCmpOpQ op a b := by
  have hc2 : 0 < c.den * c.den := int_mul_pos hc hc
  have hshared : c.num * a.den * (b.den * c.den) = c.num * b.den * (a.den * c.den) := by
    simp only [Int.mul_assoc]; rw [Int.mul_left_comm a.den b.den c.den]
  have hl : (a.num * c.den + c.num * a.den) * (b.den * c.den) =
            (a.num * b.den) * (c.den * c.den) + c.num * a.den * (b.den * c.den) := by
    rw [Int.add_mul]
    congr 1
    simp only [Int.mul_assoc]; rw [Int.mul_left_comm c.den b.den c.den]
  have hr : (b.num * c.den + c.num * b.den) * (a.den * c.den) =
            (b.num * a.den) * (c.den * c.den) + c.num * a.den * (b.den * c.den) := by
    rw [Int.add_mul, ← hshared]
    congr 1
    simp only [Int.mul_assoc]; rw [Int.mul_left_comm c.den a.den c.den]
  cases op with
  | eq =>
    unfold evalCmpOpQ qEqb QVal.add
    simp only [hl, hr]
    have hiff : (a.num * b.den) * (c.den * c.den) + c.num * a.den * (b.den * c.den) =
                (b.num * a.den) * (c.den * c.den) + c.num * a.den * (b.den * c.den) ↔
                a.num * b.den = b.num * a.den := by
      constructor
      · intro h
        have h1 : (a.num * b.den) * (c.den * c.den) = (b.num * a.den) * (c.den * c.den) := by omega
        have hc2ne : c.den * c.den ≠ 0 := by omega
        exact int_mul_right_cancel hc2ne h1
      · intro h; rw [h]
    rcases Decidable.em (a.num * b.den = b.num * a.den) with h | h
    · simp [h]
    · have h' : (a.num * b.den) * (c.den * c.den) + c.num * a.den * (b.den * c.den) ≠
                (b.num * a.den) * (c.den * c.den) + c.num * a.den * (b.den * c.den) :=
        fun hcontra => h (hiff.mp hcontra)
      simp [h, h']
  | lt =>
    unfold evalCmpOpQ qLtb QVal.add
    simp only [hl, hr]
    have hiff : (a.num * b.den) * (c.den * c.den) + c.num * a.den * (b.den * c.den) <
                (b.num * a.den) * (c.den * c.den) + c.num * a.den * (b.den * c.den) ↔
                a.num * b.den < b.num * a.den := by
      constructor
      · intro h
        have h1 : (a.num * b.den) * (c.den * c.den) < (b.num * a.den) * (c.den * c.den) := by omega
        exact Int.lt_of_mul_lt_mul_right h1 (Int.le_of_lt hc2)
      · intro h
        have h1 := Int.mul_lt_mul_of_pos_right h hc2
        omega
    rcases Decidable.em (a.num * b.den < b.num * a.den) with h | h
    · simp [h, hiff.mpr h]
    · have h' : ¬ ((a.num * b.den) * (c.den * c.den) + c.num * a.den * (b.den * c.den) <
                   (b.num * a.den) * (c.den * c.den) + c.num * a.den * (b.den * c.den)) :=
        fun hcontra => h (hiff.mp hcontra)
      simp [h, h']
  | le =>
    unfold evalCmpOpQ qLeb QVal.add
    simp only [hl, hr]
    have hiff : (a.num * b.den) * (c.den * c.den) + c.num * a.den * (b.den * c.den) ≤
                (b.num * a.den) * (c.den * c.den) + c.num * a.den * (b.den * c.den) ↔
                a.num * b.den ≤ b.num * a.den := by
      constructor
      · intro h
        have h1 : (a.num * b.den) * (c.den * c.den) ≤ (b.num * a.den) * (c.den * c.den) := by omega
        exact Int.le_of_mul_le_mul_right h1 hc2
      · intro h
        have h1 := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hc2)
        omega
    rcases Decidable.em (a.num * b.den ≤ b.num * a.den) with h | h
    · simp [h, hiff.mpr h]
    · have h' : ¬ ((a.num * b.den) * (c.den * c.den) + c.num * a.den * (b.den * c.den) ≤
                   (b.num * a.den) * (c.den * c.den) + c.num * a.den * (b.den * c.den)) :=
        fun hcontra => h (hiff.mp hcontra)
      simp [h, h']

/-- Subtracting a constant rational `c` (`0 < c.den`) from both sides preserves `==`, `<`, `<=`. -/
private theorem qSub_right_preserves_cmp (op : CmpOp) {c : QVal} (hc : c.valid) (a b : QVal) :
    evalCmpOpQ op (QVal.sub a c) (QVal.sub b c) = evalCmpOpQ op a b := by
  have hneg : (⟨-c.num, c.den⟩ : QVal).valid := hc
  have heq : ∀ x : QVal, QVal.sub x c = QVal.add x ⟨-c.num, c.den⟩ := by
    intro x; unfold QVal.sub QVal.add; congr 1; simp [Int.sub_eq_add_neg, Int.neg_mul]
  rw [heq a, heq b]
  exact qAdd_right_preserves_cmp op hneg a b

private theorem toSI_preserves_cmp (op : CmpOp) {d : UnitDecomp} (hd : d.valid) (a b : QVal) :
    evalCmpOpQ op (toSI d a) (toSI d b) = evalCmpOpQ op a b := by
  cases hk : d.kind with
  | linear s =>
    simp [UnitDecomp.valid, hk] at hd
    simp only [toSI, hk]
    exact qMul_pos_preserves_cmp op hd a b
  | affineTemp ts =>
    simp only [toSI, hk]
    cases ts with
    | kelvin => rfl
    | celsius =>
      unfold tempToK
      exact qAdd_right_preserves_cmp op qValid_kelvinOffset a b
    | fahrenheit =>
      unfold tempToK
      rw [qAdd_right_preserves_cmp op qValid_kelvinOffset]
      rw [qMul_pos_preserves_cmp op qPos_fiveNinths]
      exact qSub_right_preserves_cmp op qValid_fahrOffset a b

/-- **S10 MASTER THEOREM (EXACT Q-CARRIER COMPARISON DIMENSIONAL INVARIANCE)**:
    Every accepted comparison `evalCmpQ op vl lu vr ru = some b` evaluates to
    the EXACT same boolean as comparing the canonical SI physical values
    `toSI d1 vl` and `toSI d2 vr`! Holds uniformly for linear SI units AND
    affine temperatures (`degC <-> K <-> degF`). -/
theorem cmp_q_matches_SI {op : CmpOp} {vl vr : QVal} {lu ru : UnitExpr} {b : Bool}
    (hvl : vl.valid) (hvr : vr.valid)
    (h : evalCmpQ op vl lu vr ru = some b) :
    ∃ d1 d2, decomposeUnit lu = some d1 ∧ decomposeUnit ru = some d2 ∧
      d1.dims = d2.dims ∧ b = evalCmpOpQ op (toSI d1 vl) (toSI d2 vr) := by
  unfold evalCmpQ at h
  cases hres : rescaleQ lu ru vl with
  | none => simp [hres] at h
  | some vls =>
    simp [hres] at h; subst h
    rcases rescaleQ_preserves_SI hvl hres with ⟨d1, d2, hd1, hd2, hdim, hsi⟩
    have hvls := rescaleQ_valid hvl hres
    have hvd1 := decomposeUnit_valid lu d1 hd1
    have hvd2 := decomposeUnit_valid ru d2 hd2
    refine ⟨d1, d2, hd1, hd2, hdim, ?_⟩
    rw [← toSI_preserves_cmp op hvd2 vls vr]
    exact evalCmpOpQ_congr (qValid_toSI hvd2 hvls) (qValid_toSI hvd1 hvl)
      (qValid_toSI hvd2 hvr) (qValid_toSI hvd2 hvr) hsi (qEquiv_refl _)

/-- **S10 MASTER THEOREM (EXACT CROSS-MULTIPLIED INT COMPARISON SOUNDNESS)**:
    Every accepted integer unit comparison `evalCmpInt op vl lu vr ru = some b`
    (cross-multiplying `vl * ratio.num` vs `vr * ratio.den`) matches the exact
    SI physical comparison with ZERO integer truncation! -/
theorem cmp_int_matches_SI {op : CmpOp} {vl vr : Int} {lu ru : UnitExpr} {b : Bool}
    (h : evalCmpInt op vl lu vr ru = some b) :
    ∃ d1 d2, decomposeUnit lu = some d1 ∧ decomposeUnit ru = some d2 ∧
      d1.dims = d2.dims ∧
      b = evalCmpOpQ op (toSI d1 (QVal.ofInt vl)) (toSI d2 (QVal.ofInt vr)) := by
  unfold evalCmpInt at h
  cases hd1 : decomposeUnit lu with
  | none => simp [hd1] at h
  | some d1 =>
    cases hd2 : decomposeUnit ru with
    | none => simp [hd1, hd2] at h
    | some d2 =>
      simp only [hd1, hd2] at h
      rcases Decidable.em (d1.dims = d2.dims) with hdim | hdim
      · simp only [hdim, ne_eq, not_true_eq_false, ↓reduceIte] at h
        cases hk1 : d1.kind with
        | affineTemp _ => simp [hk1] at h
        | linear s1 =>
          cases hk2 : d2.kind with
          | affineTemp _ => simp [hk1, hk2] at h
          | linear s2 =>
            simp only [hk1, hk2, Option.some.injEq] at h; subst h
            refine ⟨d1, d2, rfl, rfl, hdim, ?_⟩
            have hl : vl * (s1.num * s2.den) = (vl * s1.num) * s2.den := by
              rw [Int.mul_assoc]
            have hr : vr * (s1.den * s2.num) = (vr * s2.num) * s1.den := by
              rw [Int.mul_assoc, Int.mul_comm s1.den s2.num, ← Int.mul_assoc]
            cases op <;> simp [evalCmpOpInt, evalCmpOpQ, qEqb, qLtb, qLeb, toSI, hk1, hk2,
              QVal.ofInt, QVal.mul, QVal.div, Int.one_mul, hl, hr]
      · simp [hdim] at h

-- ============================================================================
-- Section 9: Totality for Well-Typed Acyclic Q-Carrier Unit Expressions
-- ============================================================================

/-- Predicate identifying call-free, division-free `q`-carrier expressions
    (including `litQ`, `var`, `add`, `sub`, `mul`, `toUnit`, `cmp`). -/
def isTotalQExpr : Expr → Prop
  | .litQ _ _ => True
  | .var _ => True
  | .add e1 e2 => isTotalQExpr e1 ∧ isTotalQExpr e2
  | .sub e1 e2 => isTotalQExpr e1 ∧ isTotalQExpr e2
  | .mul e1 e2 => isTotalQExpr e1 ∧ isTotalQExpr e2
  | .toUnit e _ => isTotalQExpr e
  | .cmp _ e1 e2 => isTotalQExpr e1 ∧ isTotalQExpr e2
  | _ => False

/-- Environment contains only `q`-carrier or `bool` variables (no `.int` variables). -/
def EnvNoInt (Γ : TyEnv) : Prop :=
  ∀ x u, Γ x ≠ some (.num .int u)

/-- Expression AST depth for fuel sufficiency. -/
def exprDepth : Expr → Nat
  | .litQ _ _ => 1
  | .litInt _ _ => 1
  | .var _ => 1
  | .add e1 e2 => 1 + max (exprDepth e1) (exprDepth e2)
  | .sub e1 e2 => 1 + max (exprDepth e1) (exprDepth e2)
  | .mul e1 e2 => 1 + max (exprDepth e1) (exprDepth e2)
  | .div e1 e2 => 1 + max (exprDepth e1) (exprDepth e2)
  | .toUnit e _ => 1 + exprDepth e
  | .cmp _ e1 e2 => 1 + max (exprDepth e1) (exprDepth e2)
  | .call _ e => 1 + exprDepth e

theorem rescaleQ_total_of_canRescale {u1 u2 : UnitExpr} (v : QVal)
    (h : canRescaleCarrier .q u1 u2 = true) :
    ∃ v', rescaleQ u1 u2 v = some v' := by
  unfold canRescaleCarrier commensurable at h
  unfold rescaleQ
  cases hd1 : decomposeUnit u1 with
  | none => simp [hd1] at h
  | some d1 =>
    cases hd2 : decomposeUnit u2 with
    | none => simp [hd1, hd2] at h
    | some d2 =>
      simp only [hd1, hd2] at h
      rcases Decidable.em (d1.dims = d2.dims) with hdim | hdim
      · simp only [hdim, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        simp only [hdim, ne_eq, not_true_eq_false, ↓reduceIte]
        cases hk1 : d1.kind with
        | linear s1 =>
          cases hk2 : d2.kind with
          | linear s2 => exact ⟨_, rfl⟩
          | affineTemp ts2 =>
            simp only [hk1, hk2, Bool.and_eq_true] at h
            cases hts1 : asTempScale d1 with
            | none => simp [hts1] at h
            | some ts1 =>
              cases hts2 : asTempScale d2 with
              | none => simp [hts2] at h
              | some ts2' => exact ⟨_, rfl⟩
        | affineTemp ts1 =>
          simp only [hk1, Bool.and_eq_true] at h
          cases hts1 : asTempScale d1 with
          | none => simp [hts1] at h
          | some ts1' =>
            cases hts2 : asTempScale d2 with
            | none => simp [hts2] at h
            | some ts2' => exact ⟨_, rfl⟩
      · simp [hdim] at h

theorem canRescale_q_of_linear_comm {u1 u2 : UnitExpr}
    (hlu1 : isLinearUnit u1 = true) (hlu2 : isLinearUnit u2 = true)
    (hcomm : commensurable u1 u2 = true) :
    canRescaleCarrier .q u1 u2 = true := by
  unfold canRescaleCarrier
  simp only [hcomm, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  unfold isLinearUnit at hlu1 hlu2
  cases hd1 : decomposeUnit u1 with
  | none => simp [hd1] at hlu1
  | some d1 =>
    cases d1 with
    | mk d1_dims d1_kind =>
      cases d1_kind with
      | affineTemp _ => simp [hd1] at hlu1
      | linear s1 =>
        cases hd2 : decomposeUnit u2 with
        | none => simp [hd2] at hlu2
        | some d2 =>
          cases d2 with
          | mk d2_dims d2_kind =>
            cases d2_kind with
            | affineTemp _ => simp [hd2] at hlu2
            | linear s2 => rfl

theorem totalQExpr_no_int_ty (sigs : FnTable) (Γ : TyEnv) (hno : EnvNoInt Γ) :
    ∀ (e : Expr) (u : UnitExpr), isTotalQExpr e → typeCheck sigs Γ e ≠ some (.num .int u)
  | .litQ _ _, _, _, h => by
    simp only [typeCheck] at h
    split at h <;> simp at h
  | .var x, u, _, h => hno x u (by simpa [typeCheck] using h)
  | .add e1 e2, u, ⟨ht1, _⟩, h => by
    simp only [typeCheck] at h
    cases h1 : typeCheck sigs Γ e1 with
    | none => simp [h1] at h
    | some t1 =>
      cases h2 : typeCheck sigs Γ e2 with
      | none => simp [h1, h2] at h
      | some t2 =>
        cases t1 with
        | bool => simp [h1, h2] at h
        | num c1 u1 =>
          cases t2 with
          | bool => simp [h1, h2] at h
          | num c2 u2 =>
            simp only [h1, h2] at h
            split at h
            · simp only [Option.some.injEq, UnitTy.num.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              exact totalQExpr_no_int_ty sigs Γ hno e1 u1 ht1 h1
            · simp at h
  | .sub e1 e2, u, ⟨ht1, _⟩, h => by
    simp only [typeCheck] at h
    cases h1 : typeCheck sigs Γ e1 with
    | none => simp [h1] at h
    | some t1 =>
      cases h2 : typeCheck sigs Γ e2 with
      | none => simp [h1, h2] at h
      | some t2 =>
        cases t1 with
        | bool => simp [h1, h2] at h
        | num c1 u1 =>
          cases t2 with
          | bool => simp [h1, h2] at h
          | num c2 u2 =>
            simp only [h1, h2] at h
            split at h
            · simp only [Option.some.injEq, UnitTy.num.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              exact totalQExpr_no_int_ty sigs Γ hno e1 u1 ht1 h1
            · simp at h
  | .mul e1 e2, u, ⟨ht1, _⟩, h => by
    simp only [typeCheck] at h
    cases h1 : typeCheck sigs Γ e1 with
    | none => simp [h1] at h
    | some t1 =>
      cases h2 : typeCheck sigs Γ e2 with
      | none => simp [h1, h2] at h
      | some t2 =>
        cases t1 with
        | bool => simp [h1, h2] at h
        | num c1 u1 =>
          cases t2 with
          | bool => simp [h1, h2] at h
          | num c2 u2 =>
            simp only [h1, h2] at h
            split at h
            · simp only [Option.some.injEq, UnitTy.num.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              exact totalQExpr_no_int_ty sigs Γ hno e1 u1 ht1 h1
            · simp at h
  | .toUnit e1 _, u, ht1, h => by
    simp only [typeCheck] at h
    cases h1 : typeCheck sigs Γ e1 with
    | none => simp [h1] at h
    | some t1 =>
      cases t1 with
      | bool => simp [h1] at h
      | num c1 u1 =>
        simp only [h1] at h
        split at h
        · simp only [Option.some.injEq, UnitTy.num.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          exact totalQExpr_no_int_ty sigs Γ hno e1 u1 ht1 h1
        · simp at h
  | .cmp _ e1 e2, _, _, h => by
    simp only [typeCheck] at h
    cases h1 : typeCheck sigs Γ e1 with
    | none => simp [h1] at h
    | some t1 =>
      cases t1 with
      | bool => simp [h1] at h
      | num c1 u1 =>
        cases h2 : typeCheck sigs Γ e2 with
        | none => simp [h1, h2] at h
        | some t2 =>
          cases t2 with
          | bool => simp [h1, h2] at h
          | num c2 u2 =>
            simp only [h1, h2] at h
            split at h <;> simp at h

private theorem exprDepth_not_le_zero (e : Expr) (h : exprDepth e ≤ 0) : False := by
  cases e with
  | litQ _ _ => exact Nat.not_succ_le_zero 0 h
  | litInt _ _ => exact Nat.not_succ_le_zero 0 h
  | var _ => exact Nat.not_succ_le_zero 0 h
  | add e1 e2 =>
    simp only [exprDepth] at h
    rw [Nat.add_comm] at h
    exact Nat.not_succ_le_zero _ h
  | sub e1 e2 =>
    simp only [exprDepth] at h
    rw [Nat.add_comm] at h
    exact Nat.not_succ_le_zero _ h
  | mul e1 e2 =>
    simp only [exprDepth] at h
    rw [Nat.add_comm] at h
    exact Nat.not_succ_le_zero _ h
  | div e1 e2 =>
    simp only [exprDepth] at h
    rw [Nat.add_comm] at h
    exact Nat.not_succ_le_zero _ h
  | toUnit e1 _ =>
    simp only [exprDepth] at h
    rw [Nat.add_comm] at h
    exact Nat.not_succ_le_zero _ h
  | cmp _ e1 e2 =>
    simp only [exprDepth] at h
    rw [Nat.add_comm] at h
    exact Nat.not_succ_le_zero _ h
  | call _ e1 =>
    simp only [exprDepth] at h
    rw [Nat.add_comm] at h
    exact Nat.not_succ_le_zero _ h

/-- **S10 TOTALITY THEOREM (`evalExpr_total_q`)**:
    Every well-typed call/div-free `q`-carrier expression (including arbitrary
    linear SI and affine `degC <-> K <-> degF` rescaling and comparisons)
    evaluates to a concrete `some rv` whenever `fuel ≥ exprDepth e`. -/
theorem evalExpr_total_q (sigs : FnTable) (hsigs : SigsWellTyped sigs)
    (Γ : TyEnv) (ρ : ValEnv) (henv : EnvTyped Γ ρ) (hno : EnvNoInt Γ)
    (e : Expr) :
    ∀ (ty : UnitTy) (fuel : Nat),
      isTotalQExpr e →
      typeCheck sigs Γ e = some ty →
      exprDepth e ≤ fuel →
      ∃ rv, evalExpr sigs fuel ρ e = some rv := by
  induction e with
  | litInt _ _ => intro _ _ h; exact False.elim h
  | div _ _ _ _ => intro _ _ h; exact False.elim h
  | call _ _ _ => intro _ _ h; exact False.elim h
  | litQ v u =>
    intro ty fuel _ htc hfuel
    cases fuel with
    | zero => exact False.elim (exprDepth_not_le_zero _ hfuel)
    | succ f =>
      simp [typeCheck] at htc
      rcases htc with ⟨⟨hv, hu⟩, _⟩
      exact ⟨.vQ v u, by simp [evalExpr, hv, hu]⟩
  | var x =>
    intro ty fuel _ htc hfuel
    cases fuel with
    | zero => exact False.elim (exprDepth_not_le_zero _ hfuel)
    | succ f =>
      simp [typeCheck] at htc
      rcases henv x ty htc with ⟨rv, hrx, _⟩
      exact ⟨rv, by simp [evalExpr, hrx]⟩
  | add e1 e2 ih1 ih2 =>
    intro ty fuel ⟨ht1, ht2⟩ htc hfuel
    cases fuel with
    | zero => exact False.elim (exprDepth_not_le_zero _ hfuel)
    | succ f =>
      have hf1 : exprDepth e1 ≤ f := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_of_succ_le_succ (by simpa [exprDepth, Nat.add_comm] using hfuel))
      have hf2 : exprDepth e2 ≤ f := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_of_succ_le_succ (by simpa [exprDepth, Nat.add_comm] using hfuel))
      simp only [typeCheck] at htc
      cases hty1 : typeCheck sigs Γ e1 with
      | none => simp [hty1] at htc
      | some t1 =>
        cases hty2 : typeCheck sigs Γ e2 with
        | none => simp [hty1, hty2] at htc
        | some t2 =>
          cases t1 with
          | bool => simp [hty1, hty2] at htc
          | num c1 u1 =>
            cases t2 with
            | bool => simp [hty1, hty2] at htc
            | num c2 u2 =>
              simp only [hty1, hty2] at htc
              split at htc
              · rename_i hcond
                simp only [Option.some.injEq] at htc; subst htc
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
                rcases hcond with ⟨⟨⟨hceq, hlu1⟩, hlu2⟩, hcomm⟩
                subst hceq
                cases c1 with
                | int => exact False.elim (totalQExpr_no_int_ty sigs Γ hno e1 u1 ht1 hty1)
                | q =>
                  rcases ih1 (.num .q u1) f ht1 hty1 hf1 with ⟨rv1, he1⟩
                  rcases ih2 (.num .q u2) f ht2 hty2 hf2 with ⟨rv2, he2⟩
                  have hp1 := evalExpr_preserves_type sigs hsigs f Γ ρ e1 (.num .q u1) rv1 henv hty1 he1
                  have hp2 := evalExpr_preserves_type sigs hsigs f Γ ρ e2 (.num .q u2) rv2 henv hty2 he2
                  cases rv1 with
                  | vInt _ _ => exact False.elim hp1
                  | vBool _ => exact False.elim hp1
                  | vQ v1 u1' =>
                    cases rv2 with
                    | vInt _ _ => exact False.elim hp2
                    | vBool _ => exact False.elim hp2
                    | vQ v2 u2' =>
                      rcases hp1 with ⟨hu1eq, _, _⟩
                      rcases hp2 with ⟨hu2eq, _, _⟩
                      subst hu1eq; subst hu2eq
                      have hcan := canRescale_q_of_linear_comm hlu1 hlu2 hcomm
                      rcases rescaleQ_total_of_canRescale v1 hcan with ⟨v1', hres⟩
                      exact ⟨_, by simp [evalExpr, he1, he2, hlu1, hlu2, hres]; rfl⟩
              · simp at htc
  | sub e1 e2 ih1 ih2 =>
    intro ty fuel ⟨ht1, ht2⟩ htc hfuel
    cases fuel with
    | zero => exact False.elim (exprDepth_not_le_zero _ hfuel)
    | succ f =>
      have hf1 : exprDepth e1 ≤ f := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_of_succ_le_succ (by simpa [exprDepth, Nat.add_comm] using hfuel))
      have hf2 : exprDepth e2 ≤ f := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_of_succ_le_succ (by simpa [exprDepth, Nat.add_comm] using hfuel))
      simp only [typeCheck] at htc
      cases hty1 : typeCheck sigs Γ e1 with
      | none => simp [hty1] at htc
      | some t1 =>
        cases hty2 : typeCheck sigs Γ e2 with
        | none => simp [hty1, hty2] at htc
        | some t2 =>
          cases t1 with
          | bool => simp [hty1, hty2] at htc
          | num c1 u1 =>
            cases t2 with
            | bool => simp [hty1, hty2] at htc
            | num c2 u2 =>
              simp only [hty1, hty2] at htc
              split at htc
              · rename_i hcond
                simp only [Option.some.injEq] at htc; subst htc
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
                rcases hcond with ⟨⟨⟨hceq, hlu1⟩, hlu2⟩, hcomm⟩
                subst hceq
                cases c1 with
                | int => exact False.elim (totalQExpr_no_int_ty sigs Γ hno e1 u1 ht1 hty1)
                | q =>
                  rcases ih1 (.num .q u1) f ht1 hty1 hf1 with ⟨rv1, he1⟩
                  rcases ih2 (.num .q u2) f ht2 hty2 hf2 with ⟨rv2, he2⟩
                  have hp1 := evalExpr_preserves_type sigs hsigs f Γ ρ e1 (.num .q u1) rv1 henv hty1 he1
                  have hp2 := evalExpr_preserves_type sigs hsigs f Γ ρ e2 (.num .q u2) rv2 henv hty2 he2
                  cases rv1 with
                  | vInt _ _ => exact False.elim hp1
                  | vBool _ => exact False.elim hp1
                  | vQ v1 u1' =>
                    cases rv2 with
                    | vInt _ _ => exact False.elim hp2
                    | vBool _ => exact False.elim hp2
                    | vQ v2 u2' =>
                      rcases hp1 with ⟨hu1eq, _, _⟩
                      rcases hp2 with ⟨hu2eq, _, _⟩
                      subst hu1eq; subst hu2eq
                      have hcan := canRescale_q_of_linear_comm hlu1 hlu2 hcomm
                      rcases rescaleQ_total_of_canRescale v1 hcan with ⟨v1', hres⟩
                      exact ⟨_, by simp [evalExpr, he1, he2, hlu1, hlu2, hres]; rfl⟩
              · simp at htc
  | mul e1 e2 ih1 ih2 =>
    intro ty fuel ⟨ht1, ht2⟩ htc hfuel
    cases fuel with
    | zero => exact False.elim (exprDepth_not_le_zero _ hfuel)
    | succ f =>
      have hf1 : exprDepth e1 ≤ f := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_of_succ_le_succ (by simpa [exprDepth, Nat.add_comm] using hfuel))
      have hf2 : exprDepth e2 ≤ f := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_of_succ_le_succ (by simpa [exprDepth, Nat.add_comm] using hfuel))
      simp only [typeCheck] at htc
      cases hty1 : typeCheck sigs Γ e1 with
      | none => simp [hty1] at htc
      | some t1 =>
        cases hty2 : typeCheck sigs Γ e2 with
        | none => simp [hty1, hty2] at htc
        | some t2 =>
          cases t1 with
          | bool => simp [hty1, hty2] at htc
          | num c1 u1 =>
            cases t2 with
            | bool => simp [hty1, hty2] at htc
            | num c2 u2 =>
              simp only [hty1, hty2] at htc
              split at htc
              · rename_i hcond
                simp only [Option.some.injEq] at htc; subst htc
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
                rcases hcond with ⟨⟨hceq, hlu1⟩, hlu2⟩
                subst hceq
                cases c1 with
                | int => exact False.elim (totalQExpr_no_int_ty sigs Γ hno e1 u1 ht1 hty1)
                | q =>
                  rcases ih1 (.num .q u1) f ht1 hty1 hf1 with ⟨rv1, he1⟩
                  rcases ih2 (.num .q u2) f ht2 hty2 hf2 with ⟨rv2, he2⟩
                  have hp1 := evalExpr_preserves_type sigs hsigs f Γ ρ e1 (.num .q u1) rv1 henv hty1 he1
                  have hp2 := evalExpr_preserves_type sigs hsigs f Γ ρ e2 (.num .q u2) rv2 henv hty2 he2
                  cases rv1 with
                  | vInt _ _ => exact False.elim hp1
                  | vBool _ => exact False.elim hp1
                  | vQ v1 u1' =>
                    cases rv2 with
                    | vInt _ _ => exact False.elim hp2
                    | vBool _ => exact False.elim hp2
                    | vQ v2 u2' =>
                      rcases hp1 with ⟨hu1eq, _, _⟩
                      rcases hp2 with ⟨hu2eq, _, _⟩
                      subst hu1eq; subst hu2eq
                      exact ⟨.vQ (QVal.mul v1 v2) (.mul u1' u2'), by simp [evalExpr, he1, he2, hlu1, hlu2]⟩
              · simp at htc
  | toUnit e1 target ih1 =>
    intro ty fuel ht1 htc hfuel
    cases fuel with
    | zero => exact False.elim (exprDepth_not_le_zero _ hfuel)
    | succ f =>
      have hf1 : exprDepth e1 ≤ f := Nat.le_of_succ_le_succ (by simpa [exprDepth, Nat.add_comm] using hfuel)
      simp only [typeCheck] at htc
      cases hty1 : typeCheck sigs Γ e1 with
      | none => simp [hty1] at htc
      | some t1 =>
        cases t1 with
        | bool => simp [hty1] at htc
        | num c u =>
          simp only [hty1] at htc
          split at htc
          · rename_i hcan
            simp only [Option.some.injEq] at htc; subst htc
            cases c with
            | int => exact False.elim (totalQExpr_no_int_ty sigs Γ hno e1 u ht1 hty1)
            | q =>
              rcases ih1 (.num .q u) f ht1 hty1 hf1 with ⟨rv1, he1⟩
              have hp1 := evalExpr_preserves_type sigs hsigs f Γ ρ e1 (.num .q u) rv1 henv hty1 he1
              cases rv1 with
              | vInt _ _ => exact False.elim hp1
              | vBool _ => exact False.elim hp1
              | vQ v1 u' =>
                rcases hp1 with ⟨hueq, _, _⟩
                subst hueq
                rcases rescaleQ_total_of_canRescale v1 hcan with ⟨v', hres⟩
                exact ⟨.vQ v' target, by simp [evalExpr, he1, hres]⟩
          · simp at htc
  | cmp op e1 e2 ih1 ih2 =>
    intro ty fuel ⟨ht1, ht2⟩ htc hfuel
    cases fuel with
    | zero => exact False.elim (exprDepth_not_le_zero _ hfuel)
    | succ f =>
      have hf1 : exprDepth e1 ≤ f := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_of_succ_le_succ (by simpa [exprDepth, Nat.add_comm] using hfuel))
      have hf2 : exprDepth e2 ≤ f := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_of_succ_le_succ (by simpa [exprDepth, Nat.add_comm] using hfuel))
      simp only [typeCheck] at htc
      cases hty1 : typeCheck sigs Γ e1 with
      | none => simp [hty1] at htc
      | some t1 =>
        cases hty2 : typeCheck sigs Γ e2 with
        | none => simp [hty1, hty2] at htc
        | some t2 =>
          cases t1 with
          | bool => simp [hty1, hty2] at htc
          | num c1 u1 =>
            cases t2 with
            | bool => simp [hty1, hty2] at htc
            | num c2 u2 =>
              simp only [hty1, hty2] at htc
              split at htc
              · rename_i hcond
                simp only [Option.some.injEq] at htc; subst htc
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
                rcases hcond with ⟨hceq, hcan⟩
                subst hceq
                cases c1 with
                | int => exact False.elim (totalQExpr_no_int_ty sigs Γ hno e1 u1 ht1 hty1)
                | q =>
                  rcases ih1 (.num .q u1) f ht1 hty1 hf1 with ⟨rv1, he1⟩
                  rcases ih2 (.num .q u2) f ht2 hty2 hf2 with ⟨rv2, he2⟩
                  have hp1 := evalExpr_preserves_type sigs hsigs f Γ ρ e1 (.num .q u1) rv1 henv hty1 he1
                  have hp2 := evalExpr_preserves_type sigs hsigs f Γ ρ e2 (.num .q u2) rv2 henv hty2 he2
                  cases rv1 with
                  | vInt _ _ => exact False.elim hp1
                  | vBool _ => exact False.elim hp1
                  | vQ v1 u1' =>
                    cases rv2 with
                    | vInt _ _ => exact False.elim hp2
                    | vBool _ => exact False.elim hp2
                    | vQ v2 u2' =>
                      rcases hp1 with ⟨hu1eq, _, _⟩
                      rcases hp2 with ⟨hu2eq, _, _⟩
                      subst hu1eq; subst hu2eq
                      rcases rescaleQ_total_of_canRescale v1 hcan with ⟨vls, hres⟩
                      exact ⟨.vBool (evalCmpOpQ op vls v2), by simp [evalExpr, he1, he2, evalCmpQ, hres]⟩
              · simp at htc

-- ============================================================================
-- Section 10: Executable Positive Witnesses & Negative-Control Refutations (`decide`)
-- ============================================================================

def emptySigs : FnTable := fun _ => none
def emptyTyEnv : TyEnv := fun _ => none
def emptyValEnv : ValEnv := fun _ => none

/-- Function `f0(t : K) -> bool` returning `t < 300 K`;
    `f1(x : m) -> bool` returning `x == 1000 m`. -/
def tempCheckSigs : FnTable
  | 0 => some ⟨.q, .atom .K, .bool, .cmp .lt (.var 0) (.litQ ⟨300, 1⟩ (.atom .K))⟩
  | 1 => some ⟨.q, .atom .m, .bool, .cmp .eq (.var 0) (.litQ ⟨1000, 1⟩ (.atom .m))⟩
  | _ => none

-- Positive Witness 1: `0 degC == 273.15 K` and `100 degC == 373.15 K`
theorem witness_degC_eq_K_freezing :
    evalExpr emptySigs 4 emptyValEnv
      (.cmp .eq (.litQ ⟨0, 1⟩ (.atom .degC)) (.litQ ⟨27315, 100⟩ (.atom .K))) =
    some (.vBool true) := by decide

theorem witness_degC_eq_K_boiling :
    evalExpr emptySigs 4 emptyValEnv
      (.cmp .eq (.litQ ⟨100, 1⟩ (.atom .degC)) (.litQ ⟨37315, 100⟩ (.atom .K))) =
    some (.vBool true) := by decide

-- Positive Witness 2: `32 degF == 0 degC` and `212 degF == 100 degC`
theorem witness_degF_eq_degC_freezing :
    evalExpr emptySigs 4 emptyValEnv
      (.cmp .eq (.litQ ⟨32, 1⟩ (.atom .degF)) (.litQ ⟨0, 1⟩ (.atom .degC))) =
    some (.vBool true) := by decide

theorem witness_degF_eq_degC_boiling :
    evalExpr emptySigs 4 emptyValEnv
      (.cmp .eq (.litQ ⟨212, 1⟩ (.atom .degF)) (.litQ ⟨100, 1⟩ (.atom .degC))) =
    some (.vBool true) := by decide

-- Positive Witness 3: `J / (kg * K)` decomposes cleanly (absolute Kelvin composes!)
theorem witness_specific_heat_capacity_valid :
    decomposeUnit (.div (.atom .J) (.mul (.atom .kg) (.atom .K))) =
    some ⟨{ m := 2, s := -2, K := -1 }, .linear ⟨1, 1⟩⟩ := by decide

-- Positive Witness 4: `kg * m / s^2` is commensurable with `N`
theorem witness_newton_commensurable :
    commensurable (.div (.mul (.atom .kg) (.atom .m)) (.pow (.atom .s) 2)) (.atom .N) = true := by
  decide

-- Positive Witness 5: Call-arg dimensional invariance (`20 degC` vs `293.15 K` -> `f0(t : K)`)
theorem witness_call_arg_temp_invariance :
    evalExpr tempCheckSigs 6 emptyValEnv (.call 0 (.litQ ⟨20, 1⟩ (.atom .degC))) =
    evalExpr tempCheckSigs 6 emptyValEnv (.call 0 (.litQ ⟨29315, 100⟩ (.atom .K))) := by
  decide

-- Positive Witness 6: Call-arg linear invariance (`1 km` -> `f1(x : m)` matches `1000 m`)
theorem witness_call_arg_length_invariance :
    evalExpr tempCheckSigs 6 emptyValEnv (.call 1 (.litQ ⟨1, 1⟩ (.atom .km))) =
    some (.vBool true) := by decide

-- Positive Witness 7: Exact cross-multiplied integer comparison (`1500 m > 1 km` via `!(1500 m <= 1 km)`)
theorem witness_exact_int_cmp_no_truncation :
    evalExpr emptySigs 4 emptyValEnv
      (.cmp .le (.litInt 1500 (.atom .m)) (.litInt 1 (.atom .km))) =
    some (.vBool false) := by decide

-- ============================================================================
-- Negative-Control Counterexamples / Refutation Theorems (`decide`)
-- ============================================================================

/-- **Refutation 1 (Affine Temperature Compound Guard)**:
    `degC * m`, `degC ^ 2`, and `J / degC` are all REJECTED by `decomposeUnit`,
    and naive linear scaling of `0 degC * 2 = 0 degC` violates physical SI
    invariance (`2 * 273.15 K = 546.30 K ≠ 273.15 K`). -/
theorem refutation_affine_temp_compound_rejected :
    decomposeUnit (.mul (.atom .degC) (.atom .m)) = none ∧
    decomposeUnit (.pow (.atom .degC) 2) = none ∧
    decomposeUnit (.div (.atom .J) (.atom .degC)) = none ∧
    qEqb (QVal.mul (tempToK .celsius ⟨0, 1⟩) ⟨2, 1⟩) (tempToK .celsius ⟨0, 1⟩) = false := by
  decide

/-- **Refutation 2 (Incommensurable Comparison & Call-Arg Rejection)**:
    Comparing `10 m` with `10 s` or passing `5 s` to `f1(x : m)` is statically
    AND dynamically rejected. -/
theorem refutation_incommensurable_cmp_and_call_rejected :
    typeCheck tempCheckSigs emptyTyEnv (.cmp .eq (.litQ ⟨10, 1⟩ (.atom .m)) (.litQ ⟨10, 1⟩ (.atom .s))) = none ∧
    evalExpr tempCheckSigs 4 emptyValEnv (.cmp .eq (.litQ ⟨10, 1⟩ (.atom .m)) (.litQ ⟨10, 1⟩ (.atom .s))) = none ∧
    typeCheck tempCheckSigs emptyTyEnv (.call 1 (.litQ ⟨5, 1⟩ (.atom .s))) = none := by
  decide

/-- **Refutation 3 (Mixed `f64`/`int` Carrier Comparison Rejection)**:
    Comparing `litQ 1 m` with `litInt 1 m` is rejected (`E_TYPE_MISMATCH`). -/
theorem refutation_mixed_carrier_cmp_rejected :
    typeCheck emptySigs emptyTyEnv (.cmp .eq (.litQ ⟨1, 1⟩ (.atom .m)) (.litInt 1 (.atom .m))) = none ∧
    evalExpr emptySigs 4 emptyValEnv (.cmp .eq (.litQ ⟨1, 1⟩ (.atom .m)) (.litInt 1 (.atom .m))) = none := by
  decide

/-- **Refutation 4 (Lossy Integer Truncation Guard)**:
    `1500 m -> km` as integer is rejected by `rescaleInt`, whereas naive
    truncating division `(1500 / 1000 : Int) = 1` would falsely equate
    `1500 m == 1 km`. -/
theorem refutation_lossy_int_rescale_rejected :
    rescaleInt (.atom .m) (.atom .km) 1500 = none ∧
    decide (((1500 : Int) / 1000) = 1) = true ∧
    evalCmpInt .eq 1500 (.atom .m) 1 (.atom .km) = some false := by
  decide

/-- **Refutation 5 (Velocity Squared vs. Acceleration Separation)**:
    `(m/s) * (m/s)` is NOT commensurable with `m/s^2`. -/
theorem refutation_vel_sq_incommensurable_with_accel :
    commensurable
      (.mul (.div (.atom .m) (.atom .s)) (.div (.atom .m) (.atom .s)))
      (.div (.atom .m) (.pow (.atom .s) 2)) = false := by
  decide

/-- **Refutation 6 (Omitting Affine Kelvin Offset Corrupts Temperature Order)**:
    Without the `+273.15` offset, `0 < 100` is `true`, whereas physically
    `0 degC` (`273.15 K`) `< 100 K` is `false`. -/
theorem refutation_missing_affine_offset_flips_order :
    decide ((0 : Int) < 100) = true ∧
    evalCmpQ .lt ⟨0, 1⟩ (.atom .degC) ⟨100, 1⟩ (.atom .K) = some false := by
  decide

end ZedVerify.Stage1S10BaseExpUnitsAlgebraSound
