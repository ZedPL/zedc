/-!
# Standard IEEE-754 `f64` Division (No `#divByZero`) vs. `@checked f64` (`#divByZero`) Soundness (S78)

Formally verifies Zed's S78 floating-point division semantics separating:

1. **Standard IEEE-754 `f64` division (`/`)**:
   - Unconditionally total across all 64-bit IEEE-754 binary64 values, including `+0.0`, `-0.0`,
     `+Inf`, `-Inf`, and quiet/signaling `NaN` payloads.
   - Produces signed `±Inf` on `finite / ±0.0` and `±Inf / ±0.0`, and `qNaN` on `±0.0 / ±0.0`,
     `±Inf / ±Inf`, or any `NaN` operand — NEVER emitting or trapping `#divByZero`.
   - Requires zero static `#divByZero` proof obligations and zero `else #divByZero` handlers.
   - Lowers to a single unguarded hardware IEEE-754 division instruction (`divsd` on x64,
     `fdiv.d` on ARM64, `fdiv.d` on RV64, `f64.div` on Wasm32).

2. **`@checked f64` division (`/`)**:
   - Enforces `#divByZero` whenever the divisor is `+0.0` OR `-0.0` (both signed zeros),
     regardless of whether the dividend is finite, `±0.0`, `±Inf`, or `NaN`.
   - Agrees bit-for-bit with IEEE-754 `f64` division whenever the divisor is non-zero
     (including `±Inf`, `qNaN` from `NaN` or `±Inf / ±Inf`, and `±0.0` from `±0.0 / finite`).
   - Mode propagation follows the upper semilattice join (`standardIeee ⊔ checked = checked`):
     if either operand is `@checked f64`, the division enforces `#divByZero`.
   - Static effect/type checking tracks `mayDivByZero`, supports flow-sensitive `if x != 0.0`
     narrowing and `else #divByZero` handler absorption, and permits trap-guard elision
     exclusively when the divisor is statically proven non-zero.

3. **Multi-Target ZIR Lowering & Four-Way Backend Parity**:
   - Proves semantic preservation from surface `evalF64Div` through ZIR (`fdivIeee` / `fdivChecked`)
     to x64, ARM64, RV64, and Wasm32, plus exact four-way target equivalence and zero spurious
     trap emission on standard IEEE `f64`.

4. **Six Negative-Control Counterexample & Refutation Theorems**:
   - Proves that (1) trapping `#divByZero` on standard `1.0 / ±0.0`, (2) trapping `#divByZero` on
     standard `0.0 / 0.0`, (3) omitting the trap on `@checked 1.0 / +0.0`, (4) comparing only raw
     bits `bits == 0` on `@checked` (missing `-0.0 = 0x8000000000000000`), (5) downgrading mixed
     `@checked f64 / f64` to standard IEEE, and (6) eliding a `@checked` guard without a non-zero
     proof are all formally unsound.

Pure Lean 4 core (`Init` only); zero Mathlib, zero external imports, zero `sorry`, zero `axiom`,
zero `admit`, zero `unsafe`, zero `implemented_by`.
Kernel-verified with `lean --trust=0 -DwarningAsError=true`.
-/

namespace ZedVerify.StandardF64DivIeeeNoTrapSound

-- ============================================================================
-- Section 1: Bit-Level IEEE-754 Binary64 Model & Exact Algebraic Classification
-- ============================================================================

/-- 2^52 (mantissa width bound for IEEE-754 binary64). -/
def POW2_52 : Nat := 4503599627370496

/-- 2^63 (sign bit position in IEEE-754 binary64). -/
def POW2_63 : Nat := 9223372036854775808

/-- 2^64 (word bound for 64-bit unsigned bit patterns). -/
def POW2_64 : Nat := 18446744073709551616

/-- All-ones 11-bit biased exponent (`0x7FF = 2047`) denoting `±Inf` or `NaN`. -/
def EXP_INF_NAN : Nat := 2047

/-- Canonical IEEE-754 binary64 bit patterns. -/
def F64_POS_ZERO : Nat := 0x0000000000000000
def F64_NEG_ZERO : Nat := 0x8000000000000000
def F64_POS_INF  : Nat := 0x7FF0000000000000
def F64_NEG_INF  : Nat := 0xFFF0000000000000
def F64_QNAN     : Nat := 0x7FF8000000000000
def F64_NEG_QNAN : Nat := 0xFFF8000000000000
def F64_SNAN     : Nat := 0x7FF0000000000001
def F64_POS_ONE  : Nat := 0x3FF0000000000000
def F64_NEG_ONE  : Nat := 0xBFF0000000000000
def F64_POS_TWO  : Nat := 0x4000000000000000
def F64_MIN_SUB  : Nat := 0x0000000000000001

/-- Extract the IEEE-754 binary64 sign bit (`bit 63`, `true` iff negative). -/
def f64Sign (bits : Nat) : Bool :=
  (bits / POW2_63) % 2 == 1

/-- Extract the 11-bit biased exponent (`bits[62:52]`). -/
def f64Exp (bits : Nat) : Nat :=
  (bits / POW2_52) % 2048

/-- Extract the 52-bit significand / mantissa (`bits[51:0]`). -/
def f64Mant (bits : Nat) : Nat :=
  bits % POW2_52

/-- Magnitude bits (`bits[62:0]`, clearing the sign bit). -/
def f64AbsBits (bits : Nat) : Nat :=
  bits % POW2_63

/-- Bit-level IEEE-754 zero test: `true` iff `bits` encodes `+0.0` or `-0.0`. -/
def f64IsZeroBits (bits : Nat) : Bool :=
  f64AbsBits bits == 0

/-- Bit-level IEEE-754 infinity test: `exp = 2047 ∧ mant = 0`. -/
def f64IsInfBits (bits : Nat) : Bool :=
  f64Exp bits == EXP_INF_NAN && f64Mant bits == 0

/-- Bit-level IEEE-754 NaN test: `exp = 2047 ∧ mant ≠ 0`. -/
def f64IsNaNBits (bits : Nat) : Bool :=
  f64Exp bits == EXP_INF_NAN && f64Mant bits != 0

/-- Bit-level IEEE-754 finite non-zero test. -/
def f64IsFiniteNonZeroBits (bits : Nat) : Bool :=
  f64Exp bits != EXP_INF_NAN && f64AbsBits bits != 0

/-- Algebraic IEEE-754 `f64` value classes.
    `finite neg mag` models a finite non-zero binary64 number with sign `neg` and
    strictly positive encoded magnitude key `mag + 1` (disjoint from `±0.0`). -/
inductive IeeeF64 where
  | posZero
  | negZero
  | posInf
  | negInf
  | qNaN
  | finite (neg : Bool) (mag : Nat)
  deriving DecidableEq, Repr

/-- Exact algebraic decoder from 64-bit IEEE-754 bit patterns into `IeeeF64`. -/
def decodeF64 (bits : Nat) : IeeeF64 :=
  let s := f64Sign bits
  let e := f64Exp bits
  let m := f64Mant bits
  if e == EXP_INF_NAN then
    if m == 0 then
      if s then .negInf else .posInf
    else
      .qNaN
  else if f64AbsBits bits == 0 then
    if s then .negZero else .posZero
  else
    .finite s (f64AbsBits bits - 1)

/-- Whether an algebraic `IeeeF64` value is signed zero (`+0.0` or `-0.0`). -/
def IeeeF64.isZero : IeeeF64 → Bool
  | .posZero | .negZero => true
  | _ => false

/-- Whether an algebraic `IeeeF64` value is signed infinity (`+Inf` or `-Inf`). -/
def IeeeF64.isInf : IeeeF64 → Bool
  | .posInf | .negInf => true
  | _ => false

/-- Whether an algebraic `IeeeF64` value is `qNaN`. -/
def IeeeF64.isNaN : IeeeF64 → Bool
  | .qNaN => true
  | _ => false

/-- Whether an algebraic `IeeeF64` value is finite and non-zero. -/
def IeeeF64.isFiniteNonZero : IeeeF64 → Bool
  | .finite _ _ => true
  | _ => false

/-- Sign bit of an algebraic `IeeeF64` value (`false` for positive / canonical `qNaN`, `true` for negative). -/
def IeeeF64.signBit : IeeeF64 → Bool
  | .negZero | .negInf => true
  | .finite neg _ => neg
  | _ => false

/-- Algebraic `isZero` is characterized by exact equality to `.posZero` or `.negZero`. -/
theorem ieeeF64_isZero_iff (v : IeeeF64) :
    v.isZero = true ↔ v = .posZero ∨ v = .negZero := by
  cases v <;> simp [IeeeF64.isZero]

/-- Bit-level zero test agrees exactly with algebraic `decodeF64` zero test for every 64-bit word. -/
theorem decodeF64_isZero_eq_bits (bits : Nat) :
    (decodeF64 bits).isZero = f64IsZeroBits bits := by
  unfold decodeF64 f64IsZeroBits f64Exp f64AbsBits f64Sign
  by_cases he : (bits / POW2_52) % 2048 == EXP_INF_NAN
  · simp only [he, ↓reduceIte]
    have hnotzero : bits % POW2_63 ≠ 0 := by
      have heq : (bits / POW2_52) % 2048 = EXP_INF_NAN := beq_iff_eq.mp he
      unfold POW2_52 POW2_63 EXP_INF_NAN at *
      omega
    have hbeq : (bits % POW2_63 == 0) = false := beq_false_of_ne hnotzero
    rw [hbeq]
    split
    · split <;> rfl
    · rfl
  · simp only [he, Bool.false_eq_true, ↓reduceIte]
    by_cases hz : bits % POW2_63 == 0
    · simp only [hz, ↓reduceIte]
      split <;> rfl
    · simp only [hz, Bool.false_eq_true, ↓reduceIte]
      rfl

/-- For any 64-bit word `bits < 2^64`, `f64IsZeroBits bits = true` iff `bits = +0.0` or `bits = -0.0`. -/
theorem f64IsZeroBits_iff_pos_or_neg_zero {bits : Nat} (hbound : bits < POW2_64) :
    f64IsZeroBits bits = true ↔ bits = F64_POS_ZERO ∨ bits = F64_NEG_ZERO := by
  unfold f64IsZeroBits f64AbsBits F64_POS_ZERO F64_NEG_ZERO POW2_63 POW2_64 at *
  constructor
  · intro hz
    have hmod : bits % 9223372036854775808 = 0 := beq_iff_eq.mp hz
    omega
  · intro h
    rcases h with rfl | rfl <;> decide

/-- Bit-level NaN test agrees exactly with algebraic `decodeF64` NaN test for all `bits`. -/
theorem decodeF64_isNaN_eq_bits (bits : Nat) :
    (decodeF64 bits).isNaN = f64IsNaNBits bits := by
  unfold decodeF64 f64IsNaNBits
  by_cases he : f64Exp bits == EXP_INF_NAN
  · simp only [he, ↓reduceIte, Bool.true_and]
    by_cases hm : f64Mant bits == 0
    · simp only [hm, ↓reduceIte]
      have hne : (f64Mant bits != 0) = false := by simp [bne, hm]
      rw [hne]
      split <;> rfl
    · simp only [hm, Bool.false_eq_true, ↓reduceIte]
      have hne : (f64Mant bits != 0) = true := by simp [bne, hm]
      rw [hne]
      rfl
  · simp only [he, Bool.false_eq_true, ↓reduceIte, Bool.false_and]
    by_cases hz : f64AbsBits bits == 0
    · simp only [hz, ↓reduceIte]
      split <;> rfl
    · simp only [hz, Bool.false_eq_true, ↓reduceIte]
      rfl

/-- Bit-level Inf test agrees exactly with algebraic `decodeF64` Inf test for all `bits`. -/
theorem decodeF64_isInf_eq_bits (bits : Nat) :
    (decodeF64 bits).isInf = f64IsInfBits bits := by
  unfold decodeF64 f64IsInfBits
  by_cases he : f64Exp bits == EXP_INF_NAN
  · simp only [he, ↓reduceIte, Bool.true_and]
    by_cases hm : f64Mant bits == 0
    · simp only [hm, ↓reduceIte]
      split <;> rfl
    · simp only [hm, Bool.false_eq_true, ↓reduceIte]
      rfl
  · simp only [he, Bool.false_eq_true, ↓reduceIte, Bool.false_and]
    by_cases hz : f64AbsBits bits == 0
    · simp only [hz, ↓reduceIte]
      split <;> rfl
    · simp only [hz, Bool.false_eq_true, ↓reduceIte]
      rfl

/-- Canonical bit constants decode to their exact algebraic IEEE-754 classes. -/
theorem decodeF64_canonical_constants :
    decodeF64 F64_POS_ZERO = .posZero ∧
    decodeF64 F64_NEG_ZERO = .negZero ∧
    decodeF64 F64_POS_INF  = .posInf ∧
    decodeF64 F64_NEG_INF  = .negInf ∧
    decodeF64 F64_QNAN     = .qNaN ∧
    decodeF64 F64_NEG_QNAN = .qNaN ∧
    decodeF64 F64_SNAN     = .qNaN ∧
    (decodeF64 F64_POS_ONE).isFiniteNonZero = true ∧
    (decodeF64 F64_NEG_ONE).isFiniteNonZero = true ∧
    (decodeF64 F64_MIN_SUB).isFiniteNonZero = true := by
  decide

-- ============================================================================
-- Section 2: Standard IEEE-754 `f64` Division vs. `@checked f64` Division (S78)
-- ============================================================================

/-- Floating-point division checking mode:
    - `.standardIeee`: standard IEEE-754 `f64` (total, produces `±Inf`/`qNaN`, never `#divByZero`).
    - `.checked`: `@checked f64` (traps `#divByZero` whenever divisor is `+0.0` or `-0.0`). -/
inductive F64CheckMode where
  | standardIeee
  | checked
  deriving DecidableEq, Repr

/-- Upper-semilattice join on `F64CheckMode`: `.checked` is absorbing.
    Mixing a standard `f64` and a `@checked f64` promotes to `@checked`. -/
def F64CheckMode.join (m1 m2 : F64CheckMode) : F64CheckMode :=
  match m1, m2 with
  | .standardIeee, .standardIeee => .standardIeee
  | _, _ => .checked

/-- Mode ordering: `.standardIeee ≤ .checked`. -/
def F64CheckMode.le (m1 m2 : F64CheckMode) : Prop :=
  m1.join m2 = m2

theorem F64CheckMode.join_comm (m1 m2 : F64CheckMode) :
    m1.join m2 = m2.join m1 := by
  cases m1 <;> cases m2 <;> rfl

theorem F64CheckMode.join_assoc (m1 m2 m3 : F64CheckMode) :
    (m1.join m2).join m3 = m1.join (m2.join m3) := by
  cases m1 <;> cases m2 <;> cases m3 <;> rfl

theorem F64CheckMode.join_idem (m : F64CheckMode) :
    m.join m = m := by
  cases m <;> rfl

theorem F64CheckMode.join_checked_left (m : F64CheckMode) :
    F64CheckMode.checked.join m = .checked := by
  cases m <;> rfl

theorem F64CheckMode.join_checked_right (m : F64CheckMode) :
    m.join .checked = .checked := by
  cases m <;> rfl

theorem F64CheckMode.join_eq_standardIeee_iff (m1 m2 : F64CheckMode) :
    m1.join m2 = .standardIeee ↔ m1 = .standardIeee ∧ m2 = .standardIeee := by
  cases m1 <;> cases m2 <;> simp [F64CheckMode.join]

theorem F64CheckMode.le_refl (m : F64CheckMode) : m.le m :=
  F64CheckMode.join_idem m

theorem F64CheckMode.le_join_left (m1 m2 : F64CheckMode) : m1.le (m1.join m2) := by
  cases m1 <;> cases m2 <;> rfl

theorem F64CheckMode.le_join_right (m1 m2 : F64CheckMode) : m2.le (m1.join m2) := by
  cases m1 <;> cases m2 <;> rfl

theorem F64CheckMode.le_trans {a b c : F64CheckMode} (hab : a.le b) (hbc : b.le c) : a.le c := by
  cases a <;> cases b <;> cases c <;> simp_all [F64CheckMode.le, F64CheckMode.join]

theorem F64CheckMode.join_mono {a b c d : F64CheckMode} (hac : a.le c) (hbd : b.le d) :
    (a.join b).le (c.join d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all [F64CheckMode.le, F64CheckMode.join]

/-- Complete total IEEE-754 `f64` division table (`a / b`).
    Defined for every `(a, b) : IeeeF64 × IeeeF64`, obeying IEEE-754 §7.2/§7.3:
    - Any `NaN` operand → `qNaN`
    - `±0.0 / ±0.0` → `qNaN`
    - `±Inf / ±Inf` → `qNaN`
    - `(±Inf | finite) / ±0.0` → `±Inf` with sign `xor a.signBit b.signBit`
    - `±Inf / finite` → `±Inf` with sign `xor a.signBit b.signBit`
    - `±0.0 / (finite | ±Inf)` → `±0.0` with sign `xor a.signBit b.signBit`
    - `finite / ±Inf` → `±0.0` with sign `xor a.signBit b.signBit`
    - `finite / finite` → `finite` with sign `xor a.signBit b.signBit` -/
def ieeeF64Div (a b : IeeeF64) : IeeeF64 :=
  let s := xor a.signBit b.signBit
  match a, b with
  | .qNaN, _ | _, .qNaN => .qNaN
  | .posZero, .posZero | .posZero, .negZero | .negZero, .posZero | .negZero, .negZero => .qNaN
  | .posInf, .posInf | .posInf, .negInf | .negInf, .posInf | .negInf, .negInf => .qNaN
  | .posInf, _ | .negInf, _ => if s then .negInf else .posInf
  | .finite _ _, .posZero | .finite _ _, .negZero => if s then .negInf else .posInf
  | .posZero, _ | .negZero, _ => if s then .negZero else .posZero
  | .finite _ _, .posInf | .finite _ _, .negInf => if s then .negZero else .posZero
  | .finite _ m1, .finite _ m2 => .finite s (m1 / (m2 + 1))

/-- Outcome of evaluating a Zed `f64` division (`/`). -/
inductive DivOutcome where
  | val (mode : F64CheckMode) (v : IeeeF64)
  | trapDivByZero
  deriving DecidableEq, Repr

/-- S78 operational semantics of Zed's `f64` division (`/`):
    - Standard IEEE-754 (`join m1 m2 = .standardIeee`): total, never traps `.trapDivByZero`,
      returning `.val .standardIeee (ieeeF64Div a b)`.
    - `@checked f64` (`join m1 m2 = .checked`): traps `.trapDivByZero` iff `b.isZero = true`
      (`+0.0` or `-0.0`), else returns `.val .checked (ieeeF64Div a b)`. -/
def evalF64Div (m1 m2 : F64CheckMode) (a b : IeeeF64) : DivOutcome :=
  match m1.join m2 with
  | .standardIeee => .val .standardIeee (ieeeF64Div a b)
  | .checked =>
      if b.isZero then .trapDivByZero
      else .val .checked (ieeeF64Div a b)

/-- Bit-level operational semantics of Zed's `f64` division on raw 64-bit IEEE-754 words. -/
def evalF64DivBits (m1 m2 : F64CheckMode) (aBits bBits : Nat) : DivOutcome :=
  match m1.join m2 with
  | .standardIeee => .val .standardIeee (ieeeF64Div (decodeF64 aBits) (decodeF64 bBits))
  | .checked =>
      if f64IsZeroBits bBits then .trapDivByZero
      else .val .checked (ieeeF64Div (decodeF64 aBits) (decodeF64 bBits))

/-- Exact equivalence between bit-level `evalF64DivBits` and algebraic `evalF64Div`. -/
theorem evalF64DivBits_eq_evalF64Div (m1 m2 : F64CheckMode) (aBits bBits : Nat) :
    evalF64DivBits m1 m2 aBits bBits =
      evalF64Div m1 m2 (decodeF64 aBits) (decodeF64 bBits) := by
  unfold evalF64DivBits evalF64Div
  rw [decodeF64_isZero_eq_bits]

/-- Standard IEEE-754 `f64` division is unconditionally total: it ALWAYS yields `.val`. -/
theorem standard_ieee_f64_div_total (a b : IeeeF64) :
    evalF64Div .standardIeee .standardIeee a b = .val .standardIeee (ieeeF64Div a b) :=
  rfl

/-- Standard IEEE-754 `f64` division NEVER traps `#divByZero` for any operands (including `±0.0`). -/
theorem standard_ieee_f64_div_never_traps (a b : IeeeF64) :
    evalF64Div .standardIeee .standardIeee a b ≠ .trapDivByZero := by
  simp [evalF64Div, F64CheckMode.join]

/-- Standard IEEE-754 `finite / ±0.0` yields signed `±Inf` (XOR sign rule) without `#divByZero`. -/
theorem standard_ieee_finite_div_zero_is_signed_inf
    (negA : Bool) (magA : Nat) (b : IeeeF64) (hb : b.isZero = true) :
    evalF64Div .standardIeee .standardIeee (.finite negA magA) b =
      .val .standardIeee (if xor negA b.signBit then .negInf else .posInf) := by
  rcases (ieeeF64_isZero_iff b).mp hb with rfl | rfl <;>
    simp [evalF64Div, F64CheckMode.join, ieeeF64Div, IeeeF64.signBit]

/-- Standard IEEE-754 `±Inf / ±0.0` yields signed `±Inf` (XOR sign rule) without `#divByZero`. -/
theorem standard_ieee_inf_div_zero_is_signed_inf
    (a b : IeeeF64) (ha : a.isInf = true) (hb : b.isZero = true) :
    evalF64Div .standardIeee .standardIeee a b =
      .val .standardIeee (if xor a.signBit b.signBit then .negInf else .posInf) := by
  cases a <;> cases b <;>
    simp_all [IeeeF64.isInf, IeeeF64.isZero, evalF64Div, F64CheckMode.join, ieeeF64Div, IeeeF64.signBit]

/-- Standard IEEE-754 `±0.0 / ±0.0` yields `qNaN` without `#divByZero`. -/
theorem standard_ieee_zero_div_zero_is_qnan
    (a b : IeeeF64) (ha : a.isZero = true) (hb : b.isZero = true) :
    evalF64Div .standardIeee .standardIeee a b = .val .standardIeee .qNaN := by
  rcases (ieeeF64_isZero_iff a).mp ha with rfl | rfl <;>
    rcases (ieeeF64_isZero_iff b).mp hb with rfl | rfl <;> rfl

/-- Standard IEEE-754 `±Inf / ±Inf` yields `qNaN` without `#divByZero`. -/
theorem standard_ieee_inf_div_inf_is_qnan
    (a b : IeeeF64) (ha : a.isInf = true) (hb : b.isInf = true) :
    evalF64Div .standardIeee .standardIeee a b = .val .standardIeee .qNaN := by
  cases a <;> cases b <;>
    simp_all [IeeeF64.isInf, evalF64Div, F64CheckMode.join, ieeeF64Div]

/-- Standard IEEE-754 division with any `qNaN` operand yields `qNaN` without `#divByZero`. -/
theorem standard_ieee_nan_propagates (a b : IeeeF64) (h : a = .qNaN ∨ b = .qNaN) :
    evalF64Div .standardIeee .standardIeee a b = .val .standardIeee .qNaN := by
  rcases h with rfl | rfl
  · cases b <;> rfl
  · cases a <;> rfl

/-- Exhaustive characterization of standard IEEE-754 division by zero (`±0.0`):
    every division by `±0.0` produces either `±Inf` or `qNaN` — never finite, never zero,
    and never `#divByZero`. -/
theorem standard_ieee_div_by_zero_always_inf_or_nan
    (a b : IeeeF64) (hb : b.isZero = true) :
    ∃ r : IeeeF64,
      evalF64Div .standardIeee .standardIeee a b = .val .standardIeee r ∧
      (r.isInf = true ∨ r.isNaN = true) := by
  rcases (ieeeF64_isZero_iff b).mp hb with rfl | rfl
  · cases a with
    | posZero => exact ⟨.qNaN, rfl, Or.inr rfl⟩
    | negZero => exact ⟨.qNaN, rfl, Or.inr rfl⟩
    | posInf  => exact ⟨.posInf, rfl, Or.inl rfl⟩
    | negInf  => exact ⟨.negInf, rfl, Or.inl rfl⟩
    | qNaN    => exact ⟨.qNaN, rfl, Or.inr rfl⟩
    | finite neg _ =>
        cases neg
        · exact ⟨.posInf, rfl, Or.inl rfl⟩
        · exact ⟨.negInf, rfl, Or.inl rfl⟩
  · cases a with
    | posZero => exact ⟨.qNaN, rfl, Or.inr rfl⟩
    | negZero => exact ⟨.qNaN, rfl, Or.inr rfl⟩
    | posInf  => exact ⟨.negInf, rfl, Or.inl rfl⟩
    | negInf  => exact ⟨.posInf, rfl, Or.inl rfl⟩
    | qNaN    => exact ⟨.qNaN, rfl, Or.inr rfl⟩
    | finite neg _ =>
        cases neg
        · exact ⟨.negInf, rfl, Or.inl rfl⟩
        · exact ⟨.posInf, rfl, Or.inl rfl⟩

/-- `@checked f64` division (when either operand is `.checked`) traps `.trapDivByZero`
    if and only if the divisor is `+0.0` or `-0.0`. -/
theorem checked_f64_div_traps_iff_zero
    (m1 m2 : F64CheckMode) (hm : m1 = .checked ∨ m2 = .checked) (a b : IeeeF64) :
    evalF64Div m1 m2 a b = .trapDivByZero ↔ b = .posZero ∨ b = .negZero := by
  have hjoin : m1.join m2 = .checked := by
    rcases hm with rfl | rfl
    · exact F64CheckMode.join_checked_left m2
    · exact F64CheckMode.join_checked_right m1
  unfold evalF64Div
  rw [hjoin]
  cases b <;> simp [IeeeF64.isZero]

/-- Bit-level `@checked f64` division traps `.trapDivByZero` iff the 64-bit divisor is `+0.0` or `-0.0`. -/
theorem checked_f64_div_bits_traps_iff_signed_zero
    (m1 m2 : F64CheckMode) (hm : m1 = .checked ∨ m2 = .checked)
    (aBits bBits : Nat) (hbound : bBits < POW2_64) :
    evalF64DivBits m1 m2 aBits bBits = .trapDivByZero ↔
      bBits = F64_POS_ZERO ∨ bBits = F64_NEG_ZERO := by
  have hjoin : m1.join m2 = .checked := by
    rcases hm with rfl | rfl
    · exact F64CheckMode.join_checked_left m2
    · exact F64CheckMode.join_checked_right m1
  unfold evalF64DivBits
  rw [hjoin]
  rw [← f64IsZeroBits_iff_pos_or_neg_zero hbound]
  cases f64IsZeroBits bBits <;> simp

/-- When the divisor is non-zero (`b.isZero = false`), `@checked f64` division agrees with
    standard IEEE-754 `f64` on the exact resulting `IeeeF64` value (including `±Inf`, `qNaN`, `±0.0`). -/
theorem checked_f64_div_agrees_with_ieee_when_nonzero
    (m1 m2 : F64CheckMode) (a b : IeeeF64) (hbnz : b.isZero = false) :
    evalF64Div m1 m2 a b = .val (m1.join m2) (ieeeF64Div a b) := by
  unfold evalF64Div
  cases m1.join m2
  · rfl
  · simp [hbnz]

-- ============================================================================
-- Section 3: Surface AST, Static S78 Effect/Type Checker & Soundness
-- ============================================================================

/-- Surface expression language for S78 `f64` / `@checked f64` division checking. -/
inductive Expr where
  | lit (mode : F64CheckMode) (v : IeeeF64)
  | var (x : Nat)
  | div (lhs rhs : Expr)
  | toChecked (e : Expr)
  | toIeee (e : Expr)
  | ifNonZero (x : Nat) (thenBr elseBr : Expr)
  | handleDivByZero (body fallback : Expr)
  | letIn (x : Nat) (bound body : Expr)
  deriving DecidableEq, Repr

/-- Static type of a floating-point expression: its checking mode and whether
    evaluation may raise `#divByZero`. -/
structure F64Ty where
  mode : F64CheckMode
  mayDivByZero : Bool
  deriving DecidableEq, Repr

/-- Static typing & flow-sensitive non-zero refinement environment. -/
structure TyEnv where
  varMode : Nat → Option F64CheckMode
  nonZero : Nat → Bool

def TyEnv.empty : TyEnv :=
  { varMode := fun _ => none, nonZero := fun _ => false }

def TyEnv.bind (env : TyEnv) (x : Nat) (m : F64CheckMode) (nz : Bool) : TyEnv :=
  { varMode := fun y => if y == x then some m else env.varMode y
    nonZero := fun y => if y == x then nz else env.nonZero y }

def TyEnv.refineNonZero (env : TyEnv) (x : Nat) : TyEnv :=
  { env with nonZero := fun y => if y == x then true else env.nonZero y }

/-- Runtime value environment mapping variables to `(F64CheckMode, IeeeF64)`. -/
def ValEnv := Nat → Option (F64CheckMode × IeeeF64)

def ValEnv.empty : ValEnv := fun _ => none

def ValEnv.bind (env : ValEnv) (x : Nat) (m : F64CheckMode) (v : IeeeF64) : ValEnv :=
  fun y => if y == x then some (m, v) else env y

/-- Static proof that an expression cannot evaluate to `±0.0`. -/
def isStaticallyNonZero (env : TyEnv) : Expr → Bool
  | .lit _ v => !v.isZero
  | .var x => env.nonZero x
  | .toChecked e => isStaticallyNonZero env e
  | .toIeee e => isStaticallyNonZero env e
  | _ => false

/-- S78 static type and `#divByZero` effect synthesizer.
    Key S78 rules:
    - Standard IEEE `f64` `/` (`mode = .standardIeee`) NEVER introduces `#divByZero`
      (`mayDivByZero` is purely the propagation of subexpression effects).
    - `@checked f64` `/` (`mode = .checked`) introduces `#divByZero` unless `rhs` is
      statically proven non-zero (`isStaticallyNonZero env rhs = true`).
    - `ifNonZero x thenBr elseBr` refines `env` with `x ≠ ±0.0` inside `thenBr`.
    - `handleDivByZero body fallback` absorbs `#divByZero` raised by `body`. -/
def synthType (env : TyEnv) : Expr → Option F64Ty
  | .lit m _ => some { mode := m, mayDivByZero := false }
  | .var x =>
      match env.varMode x with
      | some m => some { mode := m, mayDivByZero := false }
      | none => none
  | .div lhs rhs =>
      match synthType env lhs, synthType env rhs with
      | some tl, some tr =>
          let resMode := tl.mode.join tr.mode
          let divCanTrap :=
            match resMode with
            | .standardIeee => false
            | .checked => !isStaticallyNonZero env rhs
          some { mode := resMode
                 mayDivByZero := tl.mayDivByZero || tr.mayDivByZero || divCanTrap }
      | _, _ => none
  | .toChecked e =>
      match synthType env e with
      | some te => some { mode := .checked, mayDivByZero := te.mayDivByZero }
      | none => none
  | .toIeee e =>
      match synthType env e with
      | some te => some { mode := .standardIeee, mayDivByZero := te.mayDivByZero }
      | none => none
  | .ifNonZero x thenBr elseBr =>
      match env.varMode x with
      | some _ =>
          match synthType (env.refineNonZero x) thenBr, synthType env elseBr with
          | some tt, some te =>
              some { mode := tt.mode.join te.mode
                     mayDivByZero := tt.mayDivByZero || te.mayDivByZero }
          | _, _ => none
      | none => none
  | .handleDivByZero body fallback =>
      match synthType env body, synthType env fallback with
      | some tb, some tf =>
          some { mode := tb.mode.join tf.mode
                 mayDivByZero := tf.mayDivByZero }
      | _, _ => none
  | .letIn x bound body =>
      match synthType env bound with
      | some tb =>
          let nz := isStaticallyNonZero env bound
          match synthType (env.bind x tb.mode nz) body with
          | some tbody =>
              some { mode := tbody.mode
                     mayDivByZero := tb.mayDivByZero || tbody.mayDivByZero }
          | none => none
      | none => none

/-- Runtime evaluation outcome for surface expressions. -/
inductive EvalRes where
  | ok (mode : F64CheckMode) (v : IeeeF64)
  | divByZero
  | runtimeTypeErr
  deriving DecidableEq, Repr

/-- Big-step operational semantics of `Expr`. -/
def evalExpr (venv : ValEnv) : Expr → EvalRes
  | .lit m v => .ok m v
  | .var x =>
      match venv x with
      | some (m, v) => .ok m v
      | none => .runtimeTypeErr
  | .div lhs rhs =>
      match evalExpr venv lhs with
      | .ok m1 a =>
          match evalExpr venv rhs with
          | .ok m2 b =>
              match evalF64Div m1 m2 a b with
              | .val mRes vRes => .ok mRes vRes
              | .trapDivByZero => .divByZero
          | .divByZero => .divByZero
          | .runtimeTypeErr => .runtimeTypeErr
      | .divByZero => .divByZero
      | .runtimeTypeErr => .runtimeTypeErr
  | .toChecked e =>
      match evalExpr venv e with
      | .ok _ v => .ok .checked v
      | .divByZero => .divByZero
      | .runtimeTypeErr => .runtimeTypeErr
  | .toIeee e =>
      match evalExpr venv e with
      | .ok _ v => .ok .standardIeee v
      | .divByZero => .divByZero
      | .runtimeTypeErr => .runtimeTypeErr
  | .ifNonZero x thenBr elseBr =>
      match venv x with
      | some (_, v) =>
          if !v.isZero then evalExpr venv thenBr else evalExpr venv elseBr
      | none => .runtimeTypeErr
  | .handleDivByZero body fallback =>
      match evalExpr venv body with
      | .ok m v => .ok m v
      | .divByZero => evalExpr venv fallback
      | .runtimeTypeErr => .runtimeTypeErr
  | .letIn x bound body =>
      match evalExpr venv bound with
      | .ok m v => evalExpr (venv.bind x m v) body
      | .divByZero => .divByZero
      | .runtimeTypeErr => .runtimeTypeErr

/-- Consistency invariant relating static `TyEnv` and runtime `ValEnv`:
    - Every statically typed variable exists at runtime with a mode `mv ≤ mt`.
    - Every statically proven non-zero variable holds a non-zero `IeeeF64` at runtime. -/
def EnvRel (tenv : TyEnv) (venv : ValEnv) : Prop :=
  (∀ x mt, tenv.varMode x = some mt → ∃ mv v, venv x = some (mv, v) ∧ mv.le mt) ∧
  (∀ x, tenv.nonZero x = true → ∃ mv v, venv x = some (mv, v) ∧ v.isZero = false)

theorem envRel_empty : EnvRel TyEnv.empty ValEnv.empty := by
  constructor
  · intro x m h; simp [TyEnv.empty] at h
  · intro x h; simp [TyEnv.empty] at h

theorem envRel_refineNonZero {tenv : TyEnv} {venv : ValEnv} {x : Nat} {m : F64CheckMode} {v : IeeeF64}
    (hrel : EnvRel tenv venv) (hvx : venv x = some (m, v)) (hnz : v.isZero = false) :
    EnvRel (tenv.refineNonZero x) venv := by
  constructor
  · intro y my hmy
    exact hrel.1 y my hmy
  · intro y hy
    simp only [TyEnv.refineNonZero] at hy
    by_cases hxy : y == x
    · have hyx : y = x := beq_iff_eq.mp hxy
      subst hyx
      exact ⟨m, v, hvx, hnz⟩
    · simp [hxy] at hy
      exact hrel.2 y hy

theorem envRel_bind {tenv : TyEnv} {venv : ValEnv} {x : Nat} {mv mt : F64CheckMode} {v : IeeeF64} {nz : Bool}
    (hrel : EnvRel tenv venv) (hle : mv.le mt) (hnz : nz = true → v.isZero = false) :
    EnvRel (tenv.bind x mt nz) (venv.bind x mv v) := by
  constructor
  · intro y my hmy
    simp only [TyEnv.bind, ValEnv.bind] at *
    by_cases hxy : y == x
    · simp only [hxy, ↓reduceIte, Option.some.injEq] at hmy
      subst hmy
      exact ⟨mv, v, by simp [hxy], hle⟩
    · simp only [hxy, Bool.false_eq_true, ↓reduceIte] at hmy ⊢
      exact hrel.1 y my hmy
  · intro y hy
    simp only [TyEnv.bind, ValEnv.bind] at *
    by_cases hxy : y == x
    · simp only [hxy, ↓reduceIte] at hy ⊢
      exact ⟨mv, v, rfl, hnz hy⟩
    · simp only [hxy, Bool.false_eq_true, ↓reduceIte] at hy ⊢
      exact hrel.2 y hy

/-- Soundness of `isStaticallyNonZero`: if `isStaticallyNonZero tenv e = true` and `EnvRel tenv venv`,
    then evaluating `e` never returns a zero value. -/
theorem isStaticallyNonZero_sound {tenv : TyEnv} {venv : ValEnv} {e : Expr}
    (hrel : EnvRel tenv venv) (hnz : isStaticallyNonZero tenv e = true) :
    ∀ m v, evalExpr venv e = .ok m v → v.isZero = false := by
  induction e with
  | lit m0 v0 =>
      intro m v heval
      simp only [evalExpr, EvalRes.ok.injEq] at heval
      rcases heval with ⟨_, rfl⟩
      simp only [isStaticallyNonZero, Bool.not_eq_true'] at hnz
      exact hnz
  | var x =>
      intro m v heval
      simp only [isStaticallyNonZero] at hnz
      rcases hrel.2 x hnz with ⟨m0, v0, hvx, hv0nz⟩
      simp only [evalExpr, hvx, EvalRes.ok.injEq] at heval
      rcases heval with ⟨_, rfl⟩
      exact hv0nz
  | toChecked inner ih =>
      intro m v heval
      simp only [isStaticallyNonZero] at hnz
      simp only [evalExpr] at heval
      cases hinner : evalExpr venv inner with
      | ok m0 v0 =>
          rw [hinner] at heval
          simp only [EvalRes.ok.injEq] at heval
          rcases heval with ⟨_, rfl⟩
          exact ih hnz m0 v0 hinner
      | divByZero => rw [hinner] at heval; cases heval
      | runtimeTypeErr => rw [hinner] at heval; cases heval
  | toIeee inner ih =>
      intro m v heval
      simp only [isStaticallyNonZero] at hnz
      simp only [evalExpr] at heval
      cases hinner : evalExpr venv inner with
      | ok m0 v0 =>
          rw [hinner] at heval
          simp only [EvalRes.ok.injEq] at heval
          rcases heval with ⟨_, rfl⟩
          exact ih hnz m0 v0 hinner
      | divByZero => rw [hinner] at heval; cases heval
      | runtimeTypeErr => rw [hinner] at heval; cases heval
  | div _ _ => simp [isStaticallyNonZero] at hnz
  | ifNonZero _ _ _ => simp [isStaticallyNonZero] at hnz
  | handleDivByZero _ _ => simp [isStaticallyNonZero] at hnz
  | letIn _ _ _ => simp [isStaticallyNonZero] at hnz

/-- Master Surface Type & `#divByZero` Effect Soundness Theorem (S78):
    For every well-typed expression `synthType tenv e = some ty` under `EnvRel tenv venv`:
    1. Evaluation NEVER produces `.runtimeTypeErr`.
    2. If evaluation succeeds with `.ok m v`, then `m.le ty.mode`.
    3. If `ty.mayDivByZero = false`, evaluation NEVER traps `.divByZero`! -/
theorem evalExpr_sound (e : Expr) :
    ∀ tenv venv ty,
      EnvRel tenv venv →
      synthType tenv e = some ty →
      evalExpr venv e ≠ .runtimeTypeErr ∧
      (∀ m v, evalExpr venv e = .ok m v → m.le ty.mode) ∧
      (ty.mayDivByZero = false → evalExpr venv e ≠ .divByZero) := by
  induction e with
  | lit m0 v0 =>
      intro tenv venv ty _ hty
      simp only [synthType, Option.some.injEq] at hty
      subst hty
      refine ⟨by simp [evalExpr], ?_, ?_⟩
      · intro m v hev
        simp only [evalExpr, EvalRes.ok.injEq] at hev
        rcases hev with ⟨rfl, _⟩
        exact F64CheckMode.le_refl m0
      · intro _; simp [evalExpr]
  | var x =>
      intro tenv venv ty hrel hty
      simp only [synthType] at hty
      cases hvm : tenv.varMode x with
      | none => rw [hvm] at hty; cases hty
      | some mt =>
          rw [hvm] at hty
          simp only [Option.some.injEq] at hty
          subst hty
          rcases hrel.1 x mt hvm with ⟨mv, v0, hvx, hle⟩
          refine ⟨by simp [evalExpr, hvx], ?_, ?_⟩
          · intro m v hev
            simp only [evalExpr, hvx, EvalRes.ok.injEq] at hev
            rcases hev with ⟨rfl, _⟩
            exact hle
          · intro _; simp [evalExpr, hvx]
  | div lhs rhs ihl ihr =>
      intro tenv venv ty hrel hty
      simp only [synthType] at hty
      cases hl : synthType tenv lhs with
      | none => rw [hl] at hty; cases hty
      | some tl =>
          rw [hl] at hty
          cases hr : synthType tenv rhs with
          | none => rw [hr] at hty; cases hty
          | some tr =>
              rw [hr] at hty
              simp only [Option.some.injEq] at hty
              subst hty
              have ⟨hlNoErr, hlMode, hlNoDiv⟩ := ihl tenv venv tl hrel hl
              have ⟨hrNoErr, hrMode, hrNoDiv⟩ := ihr tenv venv tr hrel hr
              refine ⟨?_, ?_, ?_⟩
              · simp only [evalExpr]
                cases hel : evalExpr venv lhs with
                | runtimeTypeErr => exact False.elim (hlNoErr hel)
                | divByZero => simp
                | ok m1 a =>
                    cases her : evalExpr venv rhs with
                    | runtimeTypeErr => exact False.elim (hrNoErr her)
                    | divByZero => simp
                    | ok m2 b =>
                        dsimp only
                        cases evalF64Div m1 m2 a b <;> simp
              · intro m v hev
                simp only [evalExpr] at hev
                cases hel : evalExpr venv lhs with
                | runtimeTypeErr => rw [hel] at hev; cases hev
                | divByZero => rw [hel] at hev; cases hev
                | ok m1 a =>
                    rw [hel] at hev
                    cases her : evalExpr venv rhs with
                    | runtimeTypeErr => rw [her] at hev; cases hev
                    | divByZero => rw [her] at hev; cases hev
                    | ok m2 b =>
                        simp only [her] at hev
                        have hm1 := hlMode m1 a hel
                        have hm2 := hrMode m2 b her
                        cases hdiv : evalF64Div m1 m2 a b with
                        | trapDivByZero => simp only [hdiv] at hev; cases hev
                        | val mRes vRes =>
                            simp only [hdiv, EvalRes.ok.injEq] at hev
                            rcases hev with ⟨rfl, _⟩
                            have hmRes : mRes = m1.join m2 := by
                              unfold evalF64Div at hdiv
                              cases hjm : m1.join m2 <;> rw [hjm] at hdiv
                              · simp only [DivOutcome.val.injEq] at hdiv; exact hdiv.1.symm
                              · cases hb : b.isZero <;> simp [hb] at hdiv
                                exact hdiv.1.symm
                            rw [hmRes]
                            exact F64CheckMode.join_mono hm1 hm2
              · intro hnoTrap
                simp only [Bool.or_eq_false_iff] at hnoTrap
                rcases hnoTrap with ⟨⟨hln, hrn⟩, hdivNoTrap⟩
                have hlNotDiv := hlNoDiv hln
                have hrNotDiv := hrNoDiv hrn
                simp only [evalExpr]
                cases hel : evalExpr venv lhs with
                | runtimeTypeErr => exact False.elim (hlNoErr hel)
                | divByZero => exact False.elim (hlNotDiv hel)
                | ok m1 a =>
                    cases her : evalExpr venv rhs with
                    | runtimeTypeErr => exact False.elim (hrNoErr her)
                    | divByZero => exact False.elim (hrNotDiv her)
                    | ok m2 b =>
                        have hm1 := hlMode m1 a hel
                        have hm2 := hrMode m2 b her
                        cases hjoinT : tl.mode.join tr.mode with
                        | standardIeee =>
                            have ⟨htl, htr⟩ := (F64CheckMode.join_eq_standardIeee_iff _ _).mp hjoinT
                            have hm1s : m1 = .standardIeee := by
                              rw [htl] at hm1; cases m1 <;> simp_all [F64CheckMode.le, F64CheckMode.join]
                            have hm2s : m2 = .standardIeee := by
                              rw [htr] at hm2; cases m2 <;> simp_all [F64CheckMode.le, F64CheckMode.join]
                            subst hm1s; subst hm2s
                            simp [evalF64Div, F64CheckMode.join]
                        | checked =>
                            rw [hjoinT] at hdivNoTrap
                            simp only [Bool.not_eq_false'] at hdivNoTrap
                            have hbnz : b.isZero = false :=
                              isStaticallyNonZero_sound hrel hdivNoTrap m2 b her
                            dsimp only
                            rw [checked_f64_div_agrees_with_ieee_when_nonzero m1 m2 a b hbnz]
                            simp
  | toChecked inner ih =>
      intro tenv venv ty hrel hty
      simp only [synthType] at hty
      cases hi : synthType tenv inner with
      | none => rw [hi] at hty; cases hty
      | some ti =>
          rw [hi] at hty
          simp only [Option.some.injEq] at hty
          subst hty
          have ⟨hNoErr, _, hNoDiv⟩ := ih tenv venv ti hrel hi
          refine ⟨?_, ?_, ?_⟩
          · simp only [evalExpr]
            cases hei : evalExpr venv inner with
            | runtimeTypeErr => exact False.elim (hNoErr hei)
            | divByZero => simp
            | ok _ _ => simp
          · intro m v hev
            simp only [evalExpr] at hev
            cases hei : evalExpr venv inner with
            | runtimeTypeErr => rw [hei] at hev; cases hev
            | divByZero => rw [hei] at hev; cases hev
            | ok _ _ =>
                rw [hei] at hev
                simp only [EvalRes.ok.injEq] at hev
                rcases hev with ⟨rfl, _⟩
                exact F64CheckMode.le_refl .checked
          · intro hnt
            have hnd := hNoDiv hnt
            simp only [evalExpr]
            cases hei : evalExpr venv inner with
            | runtimeTypeErr => exact False.elim (hNoErr hei)
            | divByZero => exact False.elim (hnd hei)
            | ok _ _ => simp
  | toIeee inner ih =>
      intro tenv venv ty hrel hty
      simp only [synthType] at hty
      cases hi : synthType tenv inner with
      | none => rw [hi] at hty; cases hty
      | some ti =>
          rw [hi] at hty
          simp only [Option.some.injEq] at hty
          subst hty
          have ⟨hNoErr, _, hNoDiv⟩ := ih tenv venv ti hrel hi
          refine ⟨?_, ?_, ?_⟩
          · simp only [evalExpr]
            cases hei : evalExpr venv inner with
            | runtimeTypeErr => exact False.elim (hNoErr hei)
            | divByZero => simp
            | ok _ _ => simp
          · intro m v hev
            simp only [evalExpr] at hev
            cases hei : evalExpr venv inner with
            | runtimeTypeErr => rw [hei] at hev; cases hev
            | divByZero => rw [hei] at hev; cases hev
            | ok _ _ =>
                rw [hei] at hev
                simp only [EvalRes.ok.injEq] at hev
                rcases hev with ⟨rfl, _⟩
                exact F64CheckMode.le_refl .standardIeee
          · intro hnt
            have hnd := hNoDiv hnt
            simp only [evalExpr]
            cases hei : evalExpr venv inner with
            | runtimeTypeErr => exact False.elim (hNoErr hei)
            | divByZero => exact False.elim (hnd hei)
            | ok _ _ => simp
  | ifNonZero x thenBr elseBr iht ihe =>
      intro tenv venv ty hrel hty
      simp only [synthType] at hty
      cases hvm : tenv.varMode x with
      | none => rw [hvm] at hty; cases hty
      | some mx =>
          rw [hvm] at hty
          cases ht : synthType (tenv.refineNonZero x) thenBr with
          | none => rw [ht] at hty; cases hty
          | some tt =>
              rw [ht] at hty
              cases he : synthType tenv elseBr with
              | none => rw [he] at hty; cases hty
              | some te =>
                  rw [he] at hty
                  simp only [Option.some.injEq] at hty
                  subst hty
                  rcases hrel.1 x mx hvm with ⟨mvx, vx, hvx, _⟩
                  cases hzx : vx.isZero with
                  | false =>
                      have hrelT := envRel_refineNonZero hrel hvx hzx
                      have ⟨htNoErr, htMode, htNoDiv⟩ := iht (tenv.refineNonZero x) venv tt hrelT ht
                      simp only [evalExpr, hvx, hzx, Bool.not_false, ↓reduceIte]
                      refine ⟨htNoErr, ?_, ?_⟩
                      · intro m v hev
                        exact F64CheckMode.le_trans (htMode m v hev) (F64CheckMode.le_join_left tt.mode te.mode)
                      · intro hnt
                        simp only [Bool.or_eq_false_iff] at hnt
                        exact htNoDiv hnt.1
                  | true =>
                      have ⟨heNoErr, heMode, heNoDiv⟩ := ihe tenv venv te hrel he
                      simp only [evalExpr, hvx, hzx, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                      refine ⟨heNoErr, ?_, ?_⟩
                      · intro m v hev
                        exact F64CheckMode.le_trans (heMode m v hev) (F64CheckMode.le_join_right tt.mode te.mode)
                      · intro hnt
                        simp only [Bool.or_eq_false_iff] at hnt
                        exact heNoDiv hnt.2
  | handleDivByZero body fallback ihb ihf =>
      intro tenv venv ty hrel hty
      simp only [synthType] at hty
      cases hb : synthType tenv body with
      | none => rw [hb] at hty; cases hty
      | some tb =>
          rw [hb] at hty
          cases hf : synthType tenv fallback with
          | none => rw [hf] at hty; cases hty
          | some tf =>
              rw [hf] at hty
              simp only [Option.some.injEq] at hty
              subst hty
              have ⟨hbNoErr, hbMode, _⟩ := ihb tenv venv tb hrel hb
              have ⟨hfNoErr, hfMode, hfNoDiv⟩ := ihf tenv venv tf hrel hf
              simp only [evalExpr]
              cases heb : evalExpr venv body with
              | runtimeTypeErr => exact False.elim (hbNoErr heb)
              | ok mb vb =>
                  refine ⟨by simp, ?_, ?_⟩
                  · intro m v hev
                    simp only [EvalRes.ok.injEq] at hev
                    rcases hev with ⟨rfl, _⟩
                    exact F64CheckMode.le_trans (hbMode mb vb heb) (F64CheckMode.le_join_left tb.mode tf.mode)
                  · intro _; simp
              | divByZero =>
                  refine ⟨hfNoErr, ?_, ?_⟩
                  · intro m v hev
                    exact F64CheckMode.le_trans (hfMode m v hev) (F64CheckMode.le_join_right tb.mode tf.mode)
                  · intro hnt
                    exact hfNoDiv hnt
  | letIn x bound body ihbnd ihbdy =>
      intro tenv venv ty hrel hty
      simp only [synthType] at hty
      cases hbnd : synthType tenv bound with
      | none => rw [hbnd] at hty; cases hty
      | some tb =>
          simp only [hbnd] at hty
          cases hbdy : synthType (tenv.bind x tb.mode (isStaticallyNonZero tenv bound)) body with
          | none => simp only [hbdy] at hty; cases hty
          | some tbody =>
              simp only [hbdy] at hty
              simp only [Option.some.injEq] at hty
              subst hty
              have ⟨hbndNoErr, hbndMode, hbndNoDiv⟩ := ihbnd tenv venv tb hrel hbnd
              cases heb : evalExpr venv bound with
              | runtimeTypeErr =>
                  exact False.elim (hbndNoErr heb)
              | divByZero =>
                  refine ⟨by simp [evalExpr, heb], ?_, ?_⟩
                  · intro m v hev; simp [evalExpr, heb] at hev
                  · intro hnt
                    simp only [Bool.or_eq_false_iff] at hnt
                    exact False.elim (hbndNoDiv hnt.1 heb)
              | ok mb vb =>
                  have hmb : mb.le tb.mode := hbndMode mb vb heb
                  have hnzBound : isStaticallyNonZero tenv bound = true → vb.isZero = false := by
                    intro hnz
                    exact isStaticallyNonZero_sound hrel hnz mb vb heb
                  have hrel' := envRel_bind (x := x) hrel hmb hnzBound
                  have ⟨hbdyNoErr, hbdyMode, hbdyNoDiv⟩ :=
                    ihbdy (tenv.bind x tb.mode (isStaticallyNonZero tenv bound)) (venv.bind x mb vb) tbody hrel' hbdy
                  simp only [evalExpr, heb]
                  refine ⟨hbdyNoErr, hbdyMode, ?_⟩
                  intro hnt
                  simp only [Bool.or_eq_false_iff] at hnt
                  exact hbdyNoDiv hnt.2

/-- Corollary 1 (S78 Standard IEEE Zero-Obligation):
    Dividing two unguarded standard IEEE `f64` variables has `mayDivByZero = false` without any
    `if x != 0.0` guard or `else #divByZero` handler, and never traps `#divByZero`. -/
theorem standard_ieee_var_div_zero_obligation (a b : IeeeF64) :
    let tenv := (TyEnv.empty.bind 0 .standardIeee false).bind 1 .standardIeee false
    let venv := (ValEnv.empty.bind 0 .standardIeee a).bind 1 .standardIeee b
    let e := Expr.div (.var 0) (.var 1)
    synthType tenv e = some { mode := .standardIeee, mayDivByZero := false } ∧
    evalExpr venv e = .ok .standardIeee (ieeeF64Div a b) := by
  constructor
  · rfl
  · simp [evalExpr, ValEnv.bind, evalF64Div, F64CheckMode.join]

/-- Corollary 2 (S78 `@checked f64` Flow-Sensitive `if x != 0.0` Narrowing):
    Inside `ifNonZero 1 (div (var 0) (var 1)) (lit .checked .posZero)`, dividing `@checked f64`
    by `var 1` synthesizes `mayDivByZero = false` and never traps `#divByZero` for any `a, b`. -/
theorem checked_ifNonZero_guard_eliminates_divByZero (a b : IeeeF64) :
    let tenv := (TyEnv.empty.bind 0 .checked false).bind 1 .checked false
    let venv := (ValEnv.empty.bind 0 .checked a).bind 1 .checked b
    let e := Expr.ifNonZero 1 (.div (.var 0) (.var 1)) (.lit .checked .posZero)
    synthType tenv e = some { mode := .checked, mayDivByZero := false } ∧
    evalExpr venv e ≠ .divByZero := by
  have hty : synthType ((TyEnv.empty.bind 0 .checked false).bind 1 .checked false)
      (Expr.ifNonZero 1 (.div (.var 0) (.var 1)) (.lit .checked .posZero)) =
      some { mode := .checked, mayDivByZero := false } := by
    rfl
  refine ⟨hty, ?_⟩
  have hrel0 : EnvRel (TyEnv.empty.bind 0 .checked false) (ValEnv.empty.bind 0 .checked a) :=
    envRel_bind envRel_empty (F64CheckMode.le_refl .checked) (by intro h; cases h)
  have hrel1 : EnvRel ((TyEnv.empty.bind 0 .checked false).bind 1 .checked false)
      ((ValEnv.empty.bind 0 .checked a).bind 1 .checked b) :=
    envRel_bind hrel0 (F64CheckMode.le_refl .checked) (by intro h; cases h)
  exact (evalExpr_sound _ _ _ _ hrel1 hty).2.2 rfl

/-- Corollary 3 (S78 `@checked f64` Handler Absorption):
    Wrapping an unguarded `@checked f64` division in `else #divByZero -> fallback` synthesizes
    `mayDivByZero = false`, returns `fallback` on `±0.0`, and returns the IEEE quotient otherwise. -/
theorem checked_handler_absorbs_divByZero (a b fb : IeeeF64) :
    let tenv := (TyEnv.empty.bind 0 .checked false).bind 1 .checked false
    let venv := (ValEnv.empty.bind 0 .checked a).bind 1 .checked b
    let e := Expr.handleDivByZero (.div (.var 0) (.var 1)) (.lit .checked fb)
    synthType tenv e = some { mode := .checked, mayDivByZero := false } ∧
    evalExpr venv e = .ok .checked (if b.isZero then fb else ieeeF64Div a b) := by
  constructor
  · rfl
  · cases b <;> simp [evalExpr, ValEnv.bind, evalF64Div, F64CheckMode.join, IeeeF64.isZero]

-- ============================================================================
-- Section 4: ZIR Lowering & Multi-Target Backend Codegen Parity (x64/ARM64/RV64/Wasm32)
-- ============================================================================

/-- ZIR floating-point division opcode emitted by lowering. -/
inductive ZirFDivOp where
  /-- Unguarded IEEE-754 hardware division (never traps `#divByZero`). -/
  | fdivIeee (resultMode : F64CheckMode)
  /-- Guarded `@checked` division: tests `b == ±0.0`, traps `#divByZero`, else IEEE divide. -/
  | fdivChecked
  deriving DecidableEq, Repr

/-- S78 ZIR lowering rule for `f64` division:
    - Standard IEEE (`join m1 m2 = .standardIeee`): ALWAYS lowers to `.fdivIeee .standardIeee`
      (zero trap guard emitted, regardless of `provenNonZero`).
    - `@checked` with `provenNonZero = true`: elides trap guard to `.fdivIeee .checked`.
    - `@checked` with `provenNonZero = false`: emits `.fdivChecked` (mandatory `#divByZero` guard). -/
def lowerF64DivToZir (m1 m2 : F64CheckMode) (provenNonZero : Bool) : ZirFDivOp :=
  match m1.join m2 with
  | .standardIeee => .fdivIeee .standardIeee
  | .checked => if provenNonZero then .fdivIeee .checked else .fdivChecked

/-- Semantics of executing a ZIR `ZirFDivOp`. -/
def evalZirFDiv (op : ZirFDivOp) (a b : IeeeF64) : DivOutcome :=
  match op with
  | .fdivIeee m => .val m (ieeeF64Div a b)
  | .fdivChecked => if b.isZero then .trapDivByZero else .val .checked (ieeeF64Div a b)

/-- Target backend architectures supported by Zed's native/Wasm codegen. -/
inductive TargetArch where
  | x64
  | arm64
  | rv64
  | wasm32
  deriving DecidableEq, Repr

/-- Concrete backend instruction sequence emitted for `ZirFDivOp` on each target. -/
inductive BackendDivSeq where
  | x64Divsd (m : F64CheckMode)
  | x64UcomisdTrapDivsd
  | arm64FdivD (m : F64CheckMode)
  | arm64FcmpZeroTrapFdivD
  | rv64FdivD (m : F64CheckMode)
  | rv64FeqZeroTrapFdivD
  | wasmF64Div (m : F64CheckMode)
  | wasmF64EqZeroTrapF64Div
  deriving DecidableEq, Repr

/-- Codegen lowering from ZIR `ZirFDivOp` to target-specific machine/Wasm instructions. -/
def lowerZirToTarget (arch : TargetArch) (op : ZirFDivOp) : BackendDivSeq :=
  match arch, op with
  | .x64,    .fdivIeee m  => .x64Divsd m
  | .x64,    .fdivChecked => .x64UcomisdTrapDivsd
  | .arm64,  .fdivIeee m  => .arm64FdivD m
  | .arm64,  .fdivChecked => .arm64FcmpZeroTrapFdivD
  | .rv64,   .fdivIeee m  => .rv64FdivD m
  | .rv64,   .fdivChecked => .rv64FeqZeroTrapFdivD
  | .wasm32, .fdivIeee m  => .wasmF64Div m
  | .wasm32, .fdivChecked => .wasmF64EqZeroTrapF64Div

/-- Whether a lowered backend instruction sequence contains a `#divByZero` trap guard. -/
def BackendDivSeq.emitsDivZeroTrap : BackendDivSeq → Bool
  | .x64Divsd _ | .arm64FdivD _ | .rv64FdivD _ | .wasmF64Div _ => false
  | .x64UcomisdTrapDivsd | .arm64FcmpZeroTrapFdivD
  | .rv64FeqZeroTrapFdivD | .wasmF64EqZeroTrapF64Div => true

/-- Target machine execution semantics for each lowered sequence.
    Note: IEEE hardware `ucomisd`/`fcmp #0.0`/`feq.d f0`/`f64.eq 0.0` all compare `+0.0 == -0.0`
    as equal (matching `b.isZero = true`), while unguarded `divsd`/`fdiv.d`/`f64.div` never trap. -/
def execBackendDivSeq (seq : BackendDivSeq) (a b : IeeeF64) : DivOutcome :=
  match seq with
  | .x64Divsd m => .val m (ieeeF64Div a b)
  | .x64UcomisdTrapDivsd => if b.isZero then .trapDivByZero else .val .checked (ieeeF64Div a b)
  | .arm64FdivD m => .val m (ieeeF64Div a b)
  | .arm64FcmpZeroTrapFdivD => if b.isZero then .trapDivByZero else .val .checked (ieeeF64Div a b)
  | .rv64FdivD m => .val m (ieeeF64Div a b)
  | .rv64FeqZeroTrapFdivD => if b.isZero then .trapDivByZero else .val .checked (ieeeF64Div a b)
  | .wasmF64Div m => .val m (ieeeF64Div a b)
  | .wasmF64EqZeroTrapF64Div => if b.isZero then .trapDivByZero else .val .checked (ieeeF64Div a b)

/-- Standard IEEE `f64` division NEVER emits a `#divByZero` trap guard on ANY backend target. -/
theorem standard_ieee_never_emits_trap_guard (arch : TargetArch) (provenNonZero : Bool) :
    (lowerZirToTarget arch (lowerF64DivToZir .standardIeee .standardIeee provenNonZero)).emitsDivZeroTrap =
      false := by
  cases arch <;> rfl

/-- Unproven `@checked f64` division ALWAYS emits a `#divByZero` trap guard on EVERY backend target. -/
theorem checked_unproven_always_emits_trap_guard
    (arch : TargetArch) (m1 m2 : F64CheckMode) (hm : m1 = .checked ∨ m2 = .checked) :
    (lowerZirToTarget arch (lowerF64DivToZir m1 m2 false)).emitsDivZeroTrap = true := by
  have hjoin : m1.join m2 = .checked := by
    rcases hm with rfl | rfl
    · exact F64CheckMode.join_checked_left m2
    · exact F64CheckMode.join_checked_right m1
  unfold lowerF64DivToZir
  rw [hjoin]
  cases arch <;> rfl

/-- End-to-end ZIR-to-Backend semantic preservation theorem:
    for every target `arch`, modes `(m1, m2)`, and operands `(a, b)`, if `provenNonZero` is sound
    (`provenNonZero = true → b.isZero = false`), then executing the lowered machine sequence on
    `arch` produces the EXACT same `DivOutcome` as surface `evalF64Div m1 m2 a b`. -/
theorem lowering_preserves_evalF64Div
    (arch : TargetArch) (m1 m2 : F64CheckMode) (provenNonZero : Bool) (a b : IeeeF64)
    (hproof : provenNonZero = true → b.isZero = false) :
    execBackendDivSeq (lowerZirToTarget arch (lowerF64DivToZir m1 m2 provenNonZero)) a b =
      evalF64Div m1 m2 a b := by
  unfold lowerF64DivToZir evalF64Div
  cases hjm : m1.join m2
  · cases arch <;> rfl
  · cases provenNonZero
    · cases arch <;> rfl
    · have hbnz := hproof rfl
      cases arch <;> simp [lowerZirToTarget, execBackendDivSeq, hbnz]

/-- Four-way target parity theorem: x64, ARM64, RV64, and Wasm32 agree on every `ZirFDivOp` and
    every pair of IEEE-754 `f64` operands. -/
theorem four_way_target_parity (t1 t2 : TargetArch) (op : ZirFDivOp) (a b : IeeeF64) :
    execBackendDivSeq (lowerZirToTarget t1 op) a b =
      execBackendDivSeq (lowerZirToTarget t2 op) a b := by
  cases t1 <;> cases t2 <;> cases op <;> rfl

-- ============================================================================
-- Section 5: Negative-Control Counterexample & Refutation Theorems
-- ============================================================================

/-- Buggy model 1: mistakenly traps `#divByZero` on standard IEEE-754 `f64` division. -/
def buggyIeeeDivWithSpuriousTrap (a b : IeeeF64) : DivOutcome :=
  if b.isZero then .trapDivByZero else .val .standardIeee (ieeeF64Div a b)

/-- Buggy model 2: mistakenly omits `#divByZero` check on `@checked f64` division. -/
def buggyCheckedDivNoTrap (a b : IeeeF64) : DivOutcome :=
  .val .checked (ieeeF64Div a b)

/-- Buggy model 3: checks only raw 64-bit `+0.0` (`bBits == 0`) instead of `±0.0` (`f64IsZeroBits`),
    missing IEEE-754 negative zero `0x8000000000000000`. -/
def buggyCheckedDivOnlyPosZeroBits (aBits bBits : Nat) : DivOutcome :=
  if bBits == F64_POS_ZERO then .trapDivByZero
  else .val .checked (ieeeF64Div (decodeF64 aBits) (decodeF64 bBits))

/-- Buggy model 4: uses mode `meet` instead of `join`, silently downgrading mixed
    `@checked f64 / standard f64` to standard IEEE `f64`. -/
def buggyMixedModeMeet (m1 m2 : F64CheckMode) (a b : IeeeF64) : DivOutcome :=
  match m1, m2 with
  | .checked, .checked => if b.isZero then .trapDivByZero else .val .checked (ieeeF64Div a b)
  | _, _ => .val .standardIeee (ieeeF64Div a b)

/-- Negative Control 1:
    Trapping `#divByZero` on standard IEEE `f64` violates IEEE-754 on `1.0 / +0.0` (`+Inf`)
    and `1.0 / -0.0` (`-Inf`). -/
theorem neg_ctrl_1_spurious_trap_on_ieee_finite_div_zero :
    let posOne := decodeF64 F64_POS_ONE
    let pz := decodeF64 F64_POS_ZERO
    let nz := decodeF64 F64_NEG_ZERO
    buggyIeeeDivWithSpuriousTrap posOne pz = .trapDivByZero ∧
    evalF64Div .standardIeee .standardIeee posOne pz = .val .standardIeee .posInf ∧
    buggyIeeeDivWithSpuriousTrap posOne nz = .trapDivByZero ∧
    evalF64Div .standardIeee .standardIeee posOne nz = .val .standardIeee .negInf ∧
    buggyIeeeDivWithSpuriousTrap posOne pz ≠
      evalF64Div .standardIeee .standardIeee posOne pz := by
  decide

/-- Negative Control 2:
    Trapping `#divByZero` on standard IEEE `f64` violates IEEE-754 on `0.0 / 0.0` (`qNaN`)
    and `-0.0 / +0.0` (`qNaN`). -/
theorem neg_ctrl_2_spurious_trap_on_ieee_zero_div_zero :
    buggyIeeeDivWithSpuriousTrap .posZero .posZero = .trapDivByZero ∧
    evalF64Div .standardIeee .standardIeee .posZero .posZero = .val .standardIeee .qNaN ∧
    buggyIeeeDivWithSpuriousTrap .negZero .posZero = .trapDivByZero ∧
    evalF64Div .standardIeee .standardIeee .negZero .posZero = .val .standardIeee .qNaN ∧
    buggyIeeeDivWithSpuriousTrap .posZero .posZero ≠
      evalF64Div .standardIeee .standardIeee .posZero .posZero := by
  decide

/-- Negative Control 3:
    Omitting the `#divByZero` check on `@checked f64` violates S78 on `1.0 / +0.0` by returning
    `+Inf` instead of `.trapDivByZero`. -/
theorem neg_ctrl_3_missing_trap_on_checked_pos_zero :
    let posOne := decodeF64 F64_POS_ONE
    buggyCheckedDivNoTrap posOne .posZero = .val .checked .posInf ∧
    evalF64Div .checked .checked posOne .posZero = .trapDivByZero ∧
    buggyCheckedDivNoTrap posOne .posZero ≠ evalF64Div .checked .checked posOne .posZero := by
  decide

/-- Negative Control 4:
    A bit-level `@checked f64` guard that only checks `bBits == 0x0000000000000000` (`+0.0`)
    fails to trap `#divByZero` on negative zero `0x8000000000000000` (`-0.0`), returning `-Inf`
    instead of `.trapDivByZero`. -/
theorem neg_ctrl_4_signed_neg_zero_bypass_on_checked :
    buggyCheckedDivOnlyPosZeroBits F64_POS_ONE F64_NEG_ZERO = .val .checked .negInf ∧
    evalF64DivBits .checked .checked F64_POS_ONE F64_NEG_ZERO = .trapDivByZero ∧
    buggyCheckedDivOnlyPosZeroBits F64_POS_ONE F64_NEG_ZERO ≠
      evalF64DivBits .checked .checked F64_POS_ONE F64_NEG_ZERO := by
  decide

/-- Negative Control 5:
    Downgrading mixed `@checked f64 / standard f64` via `meet` instead of `join` silently drops
    the `#divByZero` trap on `@checked 1.0 / 0.0`. -/
theorem neg_ctrl_5_mixed_checked_mode_downgrade_unsound :
    let posOne := decodeF64 F64_POS_ONE
    buggyMixedModeMeet .checked .standardIeee posOne .posZero = .val .standardIeee .posInf ∧
    evalF64Div .checked .standardIeee posOne .posZero = .trapDivByZero ∧
    buggyMixedModeMeet .checked .standardIeee posOne .posZero ≠
      evalF64Div .checked .standardIeee posOne .posZero := by
  decide

/-- Negative Control 6:
    Eliding the `#divByZero` trap guard on `@checked f64` (`provenNonZero = true`) without a valid
    `b.isZero = false` proof is unsound on every backend target for `1.0 / -0.0`. -/
theorem neg_ctrl_6_unsound_trap_elision_without_nonzero_proof (arch : TargetArch) :
    let posOne := decodeF64 F64_POS_ONE
    execBackendDivSeq (lowerZirToTarget arch (lowerF64DivToZir .checked .checked true)) posOne .negZero =
      .val .checked .negInf ∧
    evalF64Div .checked .checked posOne .negZero = .trapDivByZero ∧
    execBackendDivSeq (lowerZirToTarget arch (lowerF64DivToZir .checked .checked true)) posOne .negZero ≠
      evalF64Div .checked .checked posOne .negZero := by
  cases arch <;> decide

-- ============================================================================
-- Section 6: Master Soundness Theorem & Zero-Trust Axiom Audit
-- ============================================================================

/-- Master S78 Soundness Theorem unifying:
    1. Exact bit-level to algebraic IEEE-754 binary64 equivalence (`±0.0`, `±Inf`, `NaN`).
    2. Standard IEEE-754 `f64` division totality (never traps `#divByZero`, yields `±Inf` or `qNaN`
       on `±0.0` divisors with exact XOR sign rules).
    3. `@checked f64` `#divByZero` enforcement iff divisor is `+0.0` or `-0.0` (including mixed
       `@checked`/standard operands), and exact value agreement with IEEE-754 when divisor ≠ `±0.0`.
    4. Full surface expression type & `#divByZero` effect soundness (including flow-sensitive
       `ifNonZero` narrowing and `else #divByZero` handler absorption).
    5. End-to-end ZIR-to-Backend lowering preservation, zero spurious trap guards on standard
       `f64`, and four-way target parity across x64, ARM64, RV64, and Wasm32.
    6. All 6 negative-control refutation theorems proving every precondition is necessary. -/
theorem standard_f64_div_ieee_no_trap_master_sound :
    -- (1) Bit-level ↔ algebraic zero/div equivalence
    (∀ bits, (decodeF64 bits).isZero = f64IsZeroBits bits) ∧
    (∀ m1 m2 aBits bBits, evalF64DivBits m1 m2 aBits bBits =
      evalF64Div m1 m2 (decodeF64 aBits) (decodeF64 bBits)) ∧
    -- (2) Standard IEEE-754 `f64` division: total, never traps `#divByZero`, yields `±Inf`/`qNaN` on `±0.0`
    (∀ a b, evalF64Div .standardIeee .standardIeee a b ≠ .trapDivByZero) ∧
    (∀ a b, b.isZero = true → ∃ r, evalF64Div .standardIeee .standardIeee a b = .val .standardIeee r ∧
      (r.isInf = true ∨ r.isNaN = true)) ∧
    (∀ a b, a.isZero = true → b.isZero = true →
      evalF64Div .standardIeee .standardIeee a b = .val .standardIeee .qNaN) ∧
    -- (3) `@checked f64` enforces `#divByZero` iff divisor is `±0.0`, agrees with IEEE when non-zero
    (∀ m1 m2, (m1 = .checked ∨ m2 = .checked) → ∀ a b,
      evalF64Div m1 m2 a b = .trapDivByZero ↔ b = .posZero ∨ b = .negZero) ∧
    (∀ m1 m2 a b, b.isZero = false →
      evalF64Div m1 m2 a b = .val (m1.join m2) (ieeeF64Div a b)) ∧
    -- (4) Surface type & `#divByZero` effect soundness
    (∀ e tenv venv ty, EnvRel tenv venv → synthType tenv e = some ty →
      evalExpr venv e ≠ .runtimeTypeErr ∧
      (∀ m v, evalExpr venv e = .ok m v → m.le ty.mode) ∧
      (ty.mayDivByZero = false → evalExpr venv e ≠ .divByZero)) ∧
    -- (5) ZIR-to-Backend lowering preservation, zero spurious traps on IEEE, and 4-way target parity
    (∀ arch p, (lowerZirToTarget arch (lowerF64DivToZir .standardIeee .standardIeee p)).emitsDivZeroTrap = false) ∧
    (∀ arch m1 m2 p a b, (p = true → b.isZero = false) →
      execBackendDivSeq (lowerZirToTarget arch (lowerF64DivToZir m1 m2 p)) a b = evalF64Div m1 m2 a b) ∧
    (∀ t1 t2 op a b,
      execBackendDivSeq (lowerZirToTarget t1 op) a b = execBackendDivSeq (lowerZirToTarget t2 op) a b) ∧
    -- (6) All 6 negative-control refutations
    ((buggyIeeeDivWithSpuriousTrap (decodeF64 F64_POS_ONE) (decodeF64 F64_POS_ZERO) ≠
        evalF64Div .standardIeee .standardIeee (decodeF64 F64_POS_ONE) (decodeF64 F64_POS_ZERO)) ∧
     (buggyIeeeDivWithSpuriousTrap .posZero .posZero ≠
        evalF64Div .standardIeee .standardIeee .posZero .posZero) ∧
     (buggyCheckedDivNoTrap (decodeF64 F64_POS_ONE) .posZero ≠
        evalF64Div .checked .checked (decodeF64 F64_POS_ONE) .posZero) ∧
     (buggyCheckedDivOnlyPosZeroBits F64_POS_ONE F64_NEG_ZERO ≠
        evalF64DivBits .checked .checked F64_POS_ONE F64_NEG_ZERO) ∧
     (buggyMixedModeMeet .checked .standardIeee (decodeF64 F64_POS_ONE) .posZero ≠
        evalF64Div .checked .standardIeee (decodeF64 F64_POS_ONE) .posZero) ∧
     (∀ arch, execBackendDivSeq (lowerZirToTarget arch (lowerF64DivToZir .checked .checked true))
        (decodeF64 F64_POS_ONE) .negZero ≠
        evalF64Div .checked .checked (decodeF64 F64_POS_ONE) .negZero)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact decodeF64_isZero_eq_bits
  · exact evalF64DivBits_eq_evalF64Div
  · exact standard_ieee_f64_div_never_traps
  · intro a b hb; exact standard_ieee_div_by_zero_always_inf_or_nan a b hb
  · intro a b ha hb; exact standard_ieee_zero_div_zero_is_qnan a b ha hb
  · intro m1 m2 hm a b; exact checked_f64_div_traps_iff_zero m1 m2 hm a b
  · intro m1 m2 a b hbnz; exact checked_f64_div_agrees_with_ieee_when_nonzero m1 m2 a b hbnz
  · intro e tenv venv ty hrel hty; exact evalExpr_sound e tenv venv ty hrel hty
  · exact standard_ieee_never_emits_trap_guard
  · intro arch m1 m2 p a b hp; exact lowering_preserves_evalF64Div arch m1 m2 p a b hp
  · exact four_way_target_parity
  · exact ⟨neg_ctrl_1_spurious_trap_on_ieee_finite_div_zero.2.2.2.2,
      neg_ctrl_2_spurious_trap_on_ieee_zero_div_zero.2.2.2.2,
      neg_ctrl_3_missing_trap_on_checked_pos_zero.2.2,
      neg_ctrl_4_signed_neg_zero_bypass_on_checked.2.2,
      neg_ctrl_5_mixed_checked_mode_downgrade_unsound.2.2,
      fun arch => (neg_ctrl_6_unsound_trap_elision_without_nonzero_proof arch).2.2⟩

#print axioms ZedVerify.StandardF64DivIeeeNoTrapSound.standard_f64_div_ieee_no_trap_master_sound

end ZedVerify.StandardF64DivIeeeNoTrapSound
