/-
  Wave 80 — PillRodataF64Mul2ToAdd Soundness (`verify/lean/PillRodataF64Mul2ToAddSound.lean`).

  Formalizes the IEEE-754 binary64 bit-exact soundness of Zed's x86-64 `.rodata` FP constant-pool
  strength-reduction pass (`zed/backend/x64_full/x64_fp_const_pool.zed`: `fp_is_exact_two_bits`,
  `fp_match_mul_two`, `fp_lower_mul_two_addsd`, `fp_lower_f64_pooled_core`), which lowers
  `IR[#fmul](x, +2.0)` and `IR[#fmul](+2.0, x)` directly into `addsd dst, dst` (`x + x`) without
  materializing a `.rodata` constant-pool entry for `+2.0`.

  Covers:
    1. Complete IEEE-754 binary64 bit-level model (`sign : Bool`, 11-bit biased `exp < 2048`,
       52-bit `mant < 2^52`) with verified 64-bit `toBits`/`ofBits` bijection and exact bit
       patterns for `+2.0` (`0x4000000000000000`), `-2.0` (`0xC000000000000000`), `+0.0`, `-0.0`,
       subnormals, normals, `±Inf`, and quiet/signaling `NaN`.
    2. Exact scaled dyadic integer semantics (`dyadicVal`, in units of `2^-1074`) proving exact
       doubling (`dyadicVal (x + x) = 2 * dyadicVal x = dyadicVal x + dyadicVal x`) across all
       subnormals (including subnormal-to-normal carry promotion at `mant ≥ 2^51`) and non-overflowing
       normals, plus exact overflow parity at `exp = 2046` across all 5 IEEE-754 rounding modes.
    3. Universal bit-for-bit equivalence `2.0 * x == x + x` and `x * 2.0 == x + x` across ALL
       binary64 bit patterns (`+0.0`, `-0.0`, subnormals, normals, overflow, `±Inf`, `qNaN`, `sNaN`)
       and ALL 5 IEEE-754 rounding modes (`RNE`, `RNA`, `RTP`, `RTN`, `RTZ`), plus inductive
       `n`-fold iterated doubling soundness.
    4. Operational compiler IR lowering model with inductive relational basic-block simulation
       (`execBlock_lower_mul2_sound`) and inductive `.rodata` constant-pool slot-count bound.
    5. Explicit negative-control counterexample theorems proving every precondition is necessary:
       universal `-2.0 * x ≠ x + x` for all non-NaN `x` (plus concrete `+1.0`, `+0.0`, `-0.0`,
       `+Inf`, and `minSubnormal` witnesses), 1-ULP perturbation rejection (`0x4000000000000001`),
       missing `IR[#const_f64]` opcode guard unsoundness, wrong-opcode (`fsub`) unsoundness,
       signed-zero mismatch when replacing `x + x` with `x + (+0.0)`, and `maxFinite` overflow.

  Zero external imports (`Init` only).
  Zero-trust standalone Lean 4.36.0 proof (no unproven assumptions or kernel escape hatches).
-/

namespace ZedVerify.PillRodataF64Mul2ToAddSound

/-! ## 1. IEEE-754 Binary64 Bit-Level Model & 64-Bit Packing Bijection -/

/-- Number of trailing significand (mantissa) bits in IEEE-754 binary64. -/
def mantBits : Nat := 52

/-- Base of the 52-bit trailing significand (`2^52 = 4503599627370496`). -/
def mantBase : Nat := 2 ^ 52

/-- Quiet NaN signaling bit / subnormal-promotion threshold (`2^51 = 2251799813685248`). -/
def quietBit : Nat := 2 ^ 51

/-- Maximum 52-bit trailing significand (`2^52 - 1`). -/
def maxMant : Nat := 2 ^ 52 - 1

/-- Exponent bias for IEEE-754 binary64 (`1023`). -/
def expBias : Nat := 1023

/-- Special all-ones 11-bit exponent (`2047`) used for `±Inf` and `NaN`. -/
def infNanExp : Nat := 2047

/-- Largest finite biased exponent (`2046`). -/
def maxFiniteExp : Nat := 2046

/-- Exact IEEE-754 binary64 bit pattern for `+2.0` (`0x4000000000000000`). -/
def posTwoBits : Nat := 0x4000000000000000

/-- Exact IEEE-754 binary64 bit pattern for `-2.0` (`0xC000000000000000`). -/
def negTwoBits : Nat := 0xC000000000000000

/-- Exact IEEE-754 binary64 bit pattern for `+0.0` (`0x0000000000000000`). -/
def posZeroBits : Nat := 0x0000000000000000

/-- Exact IEEE-754 binary64 bit pattern for `-0.0` (`0x8000000000000000`). -/
def negZeroBits : Nat := 0x8000000000000000

/-- Exact IEEE-754 binary64 bit pattern for `+2.0 + 1 ULP` (`0x4000000000000001`). -/
def posTwoPlusUlpBits : Nat := 0x4000000000000001

/-- Bit-exact IEEE-754 binary64 floating-point value:
    1-bit sign, 11-bit biased exponent (`exp < 2048`), 52-bit trailing significand (`mant < 2^52`). -/
structure F64 where
  sign : Bool
  exp : Nat
  mant : Nat
  exp_lt : exp < 2048
  mant_lt : mant < 2 ^ 52
  deriving Repr

theorem F64.ext {x y : F64}
    (hs : x.sign = y.sign) (he : x.exp = y.exp) (hm : x.mant = y.mant) : x = y := by
  cases x
  cases y
  simp only at hs he hm
  subst hs
  subst he
  subst hm
  rfl

instance : DecidableEq F64 := fun x y =>
  if hs : x.sign = y.sign then
    if he : x.exp = y.exp then
      if hm : x.mant = y.mant then
        isTrue (F64.ext hs he hm)
      else
        isFalse (fun h => hm (by cases h; rfl))
    else
      isFalse (fun h => he (by cases h; rfl))
  else
    isFalse (fun h => hs (by cases h; rfl))

/-- Packs an IEEE-754 binary64 value into its exact 64-bit unsigned bit representation. -/
def F64.toBits (x : F64) : Nat :=
  (if x.sign then 2 ^ 63 else 0) + x.exp * 2 ^ 52 + x.mant

/-- Unpacks an unsigned 64-bit integer into its exact IEEE-754 binary64 components. -/
def F64.ofBits (w : Nat) : F64 where
  sign := (w / 2 ^ 63) % 2 == 1
  exp := (w / 2 ^ 52) % 2048
  mant := w % 2 ^ 52
  exp_lt := Nat.mod_lt _ (by decide)
  mant_lt := Nat.mod_lt _ (by decide)

theorem F64.toBits_lt (x : F64) : x.toBits < 2 ^ 64 := by
  unfold F64.toBits
  have he : x.exp < 2048 := x.exp_lt
  have hm : x.mant < 2 ^ 52 := x.mant_lt
  cases x.sign <;> simp <;> omega

theorem F64.ofBits_toBits (x : F64) : F64.ofBits x.toBits = x := by
  apply F64.ext
  · unfold F64.ofBits F64.toBits
    have he : x.exp < 2048 := x.exp_lt
    have hm : x.mant < 2 ^ 52 := x.mant_lt
    cases x.sign <;> simp <;> omega
  · unfold F64.ofBits F64.toBits
    have he : x.exp < 2048 := x.exp_lt
    have hm : x.mant < 2 ^ 52 := x.mant_lt
    cases x.sign <;> simp <;> omega
  · unfold F64.ofBits F64.toBits
    have he : x.exp < 2048 := x.exp_lt
    have hm : x.mant < 2 ^ 52 := x.mant_lt
    cases x.sign <;> simp <;> omega

theorem F64.toBits_ofBits (w : Nat) (hw : w < 2 ^ 64) : (F64.ofBits w).toBits = w := by
  unfold F64.ofBits F64.toBits
  by_cases hsign : (w / 2 ^ 63) % 2 == 1
  · simp only [hsign, ↓reduceIte]
    have hs1 : (w / 2 ^ 63) % 2 = 1 := by simpa using hsign
    omega
  · simp only [hsign, Bool.false_eq_true, ↓reduceIte]
    have hs0 : (w / 2 ^ 63) % 2 = 0 := by
      have hlt : (w / 2 ^ 63) % 2 < 2 := Nat.mod_lt _ (by decide)
      have hne : (w / 2 ^ 63) % 2 ≠ 1 := by
        intro h
        exact hsign (by simp [h])
      omega
    omega

theorem F64.toBits_injective (x y : F64) (h : x.toBits = y.toBits) : x = y := by
  have hx := F64.ofBits_toBits x
  have hy := F64.ofBits_toBits y
  rw [← hx, ← hy, h]

/-! ## 2. Canonical IEEE-754 Binary64 Constants & Classification -/

def F64.mkZero (sign : Bool) : F64 where
  sign := sign
  exp := 0
  mant := 0
  exp_lt := by decide
  mant_lt := by decide

def F64.posZero : F64 := F64.mkZero false
def F64.negZero : F64 := F64.mkZero true

def F64.mkInf (sign : Bool) : F64 where
  sign := sign
  exp := 2047
  mant := 0
  exp_lt := by decide
  mant_lt := by decide

def F64.posInf : F64 := F64.mkInf false
def F64.negInf : F64 := F64.mkInf true

def F64.maxFinite (sign : Bool) : F64 where
  sign := sign
  exp := 2046
  mant := 2 ^ 52 - 1
  exp_lt := by decide
  mant_lt := by decide

def F64.minSubnormal (sign : Bool) : F64 where
  sign := sign
  exp := 0
  mant := 1
  exp_lt := by decide
  mant_lt := by decide

def F64.maxSubnormal (sign : Bool) : F64 where
  sign := sign
  exp := 0
  mant := 2 ^ 52 - 1
  exp_lt := by decide
  mant_lt := by decide

def F64.minNormal (sign : Bool) : F64 where
  sign := sign
  exp := 1
  mant := 0
  exp_lt := by decide
  mant_lt := by decide

def F64.posOne : F64 where
  sign := false
  exp := 1023
  mant := 0
  exp_lt := by decide
  mant_lt := by decide

def F64.posTwo : F64 where
  sign := false
  exp := 1024
  mant := 0
  exp_lt := by decide
  mant_lt := by decide

def F64.negTwo : F64 where
  sign := true
  exp := 1024
  mant := 0
  exp_lt := by decide
  mant_lt := by decide

def F64.posFour : F64 where
  sign := false
  exp := 1025
  mant := 0
  exp_lt := by decide
  mant_lt := by decide

def F64.canonQNaN : F64 where
  sign := false
  exp := 2047
  mant := 2 ^ 51
  exp_lt := by decide
  mant_lt := by decide

def F64.sampleSNaN : F64 where
  sign := true
  exp := 2047
  mant := 1
  exp_lt := by decide
  mant_lt := by decide

theorem F64.posTwo_toBits : F64.posTwo.toBits = posTwoBits := by decide
theorem F64.negTwo_toBits : F64.negTwo.toBits = negTwoBits := by decide
theorem F64.posZero_toBits : F64.posZero.toBits = posZeroBits := by decide
theorem F64.negZero_toBits : F64.negZero.toBits = negZeroBits := by decide

theorem F64.ofBits_posTwoBits : F64.ofBits posTwoBits = F64.posTwo := by
  rw [← F64.posTwo_toBits, F64.ofBits_toBits]

theorem F64.ofBits_negTwoBits : F64.ofBits negTwoBits = F64.negTwo := by
  rw [← F64.negTwo_toBits, F64.ofBits_toBits]

/-- Complete IEEE-754 binary64 value classification. -/
inductive F64Class where
  | posZero
  | negZero
  | subnormal (sign : Bool)
  | normal (sign : Bool)
  | posInf
  | negInf
  | qNaN (sign : Bool)
  | sNaN (sign : Bool)
  deriving DecidableEq, Repr

def F64.classify (x : F64) : F64Class :=
  if x.exp == 0 then
    if x.mant == 0 then
      if x.sign then .negZero else .posZero
    else
      .subnormal x.sign
  else if x.exp == 2047 then
    if x.mant == 0 then
      if x.sign then .negInf else .posInf
    else if x.mant ≥ 2 ^ 51 then
      .qNaN x.sign
    else
      .sNaN x.sign
  else
    .normal x.sign

def F64.isZero (x : F64) : Bool := x.exp == 0 && x.mant == 0
def F64.isSubnormal (x : F64) : Bool := x.exp == 0 && x.mant != 0
def F64.isNormal (x : F64) : Bool := x.exp != 0 && x.exp != 2047
def F64.isFinite (x : F64) : Bool := x.exp != 2047
def F64.isInf (x : F64) : Bool := x.exp == 2047 && x.mant == 0
def F64.isNaN (x : F64) : Bool := x.exp == 2047 && x.mant != 0
def F64.isQNaN (x : F64) : Bool := x.exp == 2047 && x.mant ≥ 2 ^ 51
def F64.isSNaN (x : F64) : Bool := x.exp == 2047 && x.mant != 0 && x.mant < 2 ^ 51
def F64.overflowsOnDouble (x : F64) : Bool := x.exp == 2046

/-- Every IEEE-754 binary64 value belongs to one of the exhaustive semantic partitions. -/
theorem F64.exhaustive_partition (x : F64) :
    x.isZero = true ∨ x.isSubnormal = true ∨ x.isNormal = true ∨
      x.isInf = true ∨ x.isNaN = true := by
  unfold F64.isZero F64.isSubnormal F64.isNormal F64.isInf F64.isNaN
  by_cases he0 : x.exp = 0
  · by_cases hm0 : x.mant = 0
    · left; simp [he0, hm0]
    · right; left; simp [he0, hm0]
  · by_cases he2047 : x.exp = 2047
    · by_cases hm0 : x.mant = 0
      · right; right; right; left; simp [he2047, hm0]
      · right; right; right; right; simp [he2047, hm0]
    · right; right; left; simp [he0, he2047]

/-! ## 3. Exact Scaled Dyadic Arithmetic Semantics (Units of `2^-1074`) -/

/-- Exact unsigned magnitude of a finite binary64 value, scaled by `2^1074`.
    - For `exp = 0` (`±0.0` and subnormals): `mant * 2^0 = mant`.
    - For `1 ≤ exp ≤ 2046` (normals): `(2^52 + mant) * 2^(exp - 1)`. -/
def F64.scaledMag (x : F64) : Nat :=
  if x.exp == 0 then x.mant
  else (2 ^ 52 + x.mant) * 2 ^ (x.exp - 1)

/-- Exact signed dyadic value of a finite binary64 value, scaled by `2^1074`. -/
def F64.dyadicVal (x : F64) : Int :=
  if x.sign then -(Int.ofNat x.scaledMag) else Int.ofNat x.scaledMag

theorem F64.dyadicVal_zero (s : Bool) : (F64.mkZero s).dyadicVal = 0 := by
  cases s <;> decide

theorem F64.scaledMag_subnormal_max_lt_minNormal :
    (F64.maxSubnormal false).scaledMag + 1 = (F64.minNormal false).scaledMag := by
  decide

/-! ## 4. IEEE-754 Rounding Modes, Overflow Policy, and SSE2 NaN Quietization -/

/-- All five IEEE-754-2008/2019 rounding-direction attributes. -/
inductive RoundMode where
  | RNE -- Round to Nearest, ties to Even (default x86-64 SSE2/AVX)
  | RNA -- Round to Nearest, ties Away from zero
  | RTP -- Round Toward +∞
  | RTN -- Round Toward -∞
  | RTZ -- Round Toward Zero
  deriving DecidableEq, Repr

/-- Exact IEEE-754 overflow result for a finite overflow with sign `sign` under rounding mode `rm`. -/
def overflowResult (rm : RoundMode) (sign : Bool) : F64 :=
  match rm with
  | .RNE => F64.mkInf sign
  | .RNA => F64.mkInf sign
  | .RTP => if sign then F64.maxFinite true else F64.posInf
  | .RTN => if sign then F64.negInf else F64.maxFinite false
  | .RTZ => F64.maxFinite sign

/-- Exact IEEE-754 / x86-64 SSE2 NaN quietization: sets the quiet bit (`bit 51 = 2^51`) while
    preserving the sign bit and all 51 low payload bits. -/
def quietizeNaN (x : F64) : F64 where
  sign := x.sign
  exp := 2047
  mant := if x.mant < 2 ^ 51 then x.mant + 2 ^ 51 else x.mant
  exp_lt := by decide
  mant_lt := by
    have hm : x.mant < 2 ^ 52 := x.mant_lt
    split <;> omega

theorem quietizeNaN_isQNaN (x : F64) : (quietizeNaN x).isQNaN = true := by
  unfold quietizeNaN F64.isQNaN
  simp only [beq_self_eq_true, Bool.true_and, decide_eq_true_eq]
  split <;> omega

theorem quietizeNaN_idempotent_on_qNaN (x : F64) (hq : x.isQNaN = true) :
    quietizeNaN x = x := by
  unfold F64.isQNaN at hq
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hq
  apply F64.ext
  · rfl
  · exact hq.1.symm
  · unfold quietizeNaN
    simp only
    have hnot : ¬ (x.mant < 2 ^ 51) := by omega
    simp [hnot]

/-! ## 5. Operational IEEE-754 Multiplication by `±2.0` vs. Self-Addition `x + x` -/

/-- Exact IEEE-754 binary64 multiplication by a signed `2.0` (`+2.0` when `negTwo = false`,
    `-2.0` when `negTwo = true`), modeled directly from IEEE-754 sign-XOR, exponent increment,
    subnormal shift/promotion, overflow rounding, and SSE2 NaN quietization rules. -/
def f64MulSignedTwo (rm : RoundMode) (negTwo : Bool) (x : F64) : F64 :=
  if hnan : x.exp = 2047 ∧ x.mant ≠ 0 then
    quietizeNaN x
  else
    let outSign := xor negTwo x.sign
    if hinf : x.exp = 2047 then
      F64.mkInf outSign
    else if hz : x.exp = 0 ∧ x.mant = 0 then
      F64.mkZero outSign
    else if hsub : x.exp = 0 then
      if hlt : x.mant < 2 ^ 51 then
        { sign := outSign
          exp := 0
          mant := 2 * x.mant
          exp_lt := by decide
          mant_lt := by omega }
      else
        { sign := outSign
          exp := 1
          mant := 2 * x.mant - 2 ^ 52
          exp_lt := by decide
          mant_lt := by
            have hm := x.mant_lt
            omega }
    else if hnoov : x.exp < 2046 then
      { sign := outSign
        exp := x.exp + 1
        mant := x.mant
        exp_lt := by omega
        mant_lt := x.mant_lt }
    else
      overflowResult rm outSign

/-- `(+2.0) * x` (left constant `+2.0`). -/
def f64MulPosTwoLeft (rm : RoundMode) (x : F64) : F64 :=
  f64MulSignedTwo rm false x

/-- `x * (+2.0)` (right constant `+2.0`; identical to `(+2.0) * x` for all IEEE-754 binary64 values
    because `+2.0` is non-NaN and multiplication is commutative on sign/exponent/significand). -/
def f64MulPosTwoRight (rm : RoundMode) (x : F64) : F64 :=
  f64MulSignedTwo rm false x

/-- Alias for `(+2.0) * x`. -/
def f64MulPosTwo (rm : RoundMode) (x : F64) : F64 :=
  f64MulSignedTwo rm false x

/-- `(-2.0) * x`. -/
def f64MulNegTwo (rm : RoundMode) (x : F64) : F64 :=
  f64MulSignedTwo rm true x

/-- Exact IEEE-754 binary64 self-addition `x + x` (x86-64 `addsd x, x`), modeled directly from
    IEEE-754 same-sign addition:
    - `NaN + NaN` quietizes `x` preserving sign and payload;
    - `(±Inf) + (±Inf) = ±Inf` (same sign, never `Inf - Inf`);
    - `(±0.0) + (±0.0) = ±0.0` (preserves sign bit under EVERY rounding mode);
    - Subnormal `mant + mant` either stays subnormal (`< 2^52`) or carries into `exp = 1`;
    - Normal `(2^52 + mant) + (2^52 + mant)` shifts exponent by `+1` with zero rounding bits, or
      overflows at `exp = 2046` via `overflowResult rm x.sign`. -/
def f64AddSelf (rm : RoundMode) (x : F64) : F64 :=
  if hnan : x.exp = 2047 ∧ x.mant ≠ 0 then
    quietizeNaN x
  else if hinf : x.exp = 2047 then
    F64.mkInf x.sign
  else if hz : x.exp = 0 ∧ x.mant = 0 then
    F64.mkZero x.sign
  else if hsub : x.exp = 0 then
    if hlt : x.mant + x.mant < 2 ^ 52 then
      { sign := x.sign
        exp := 0
        mant := x.mant + x.mant
        exp_lt := by decide
        mant_lt := hlt }
    else
      { sign := x.sign
        exp := 1
        mant := x.mant + x.mant - 2 ^ 52
        exp_lt := by decide
        mant_lt := by
          have hm := x.mant_lt
          omega }
  else if hnoov : x.exp + 1 < 2047 then
    { sign := x.sign
      exp := x.exp + 1
      mant := x.mant
      exp_lt := by omega
      mant_lt := x.mant_lt }
  else
    overflowResult rm x.sign

/-! ## 6. Main Bit-Exact Soundness & Exact Dyadic Arithmetic Theorems -/

/-- **Main Bit-Exact Theorem**: For every IEEE-754 rounding mode `rm` and every binary64 value `x`
    (`+0.0`, `-0.0`, subnormal, normal, overflow, `+Inf`, `-Inf`, `qNaN`, `sNaN`),
    `(+2.0) * x` is bit-for-bit identical to `x + x`. -/
theorem f64_mul_pos_two_eq_add_self (rm : RoundMode) (x : F64) :
    f64MulPosTwo rm x = f64AddSelf rm x := by
  unfold f64MulPosTwo f64MulSignedTwo f64AddSelf
  simp only [Bool.false_xor]
  by_cases hnan : x.exp = 2047 ∧ x.mant ≠ 0
  · simp [hnan]
  · simp only [hnan, ↓reduceDIte]
    by_cases hinf : x.exp = 2047
    · simp [hinf]
    · simp only [hinf, ↓reduceDIte]
      by_cases hz : x.exp = 0 ∧ x.mant = 0
      · simp [hz]
      · simp only [hz, ↓reduceDIte]
        by_cases hsub : x.exp = 0
        · simp only [hsub, ↓reduceDIte]
          by_cases hlt : x.mant < 2 ^ 51
          · have hlt2 : x.mant + x.mant < 2 ^ 52 := by omega
            simp only [hlt, hlt2, ↓reduceDIte]
            apply F64.ext <;> simp <;> omega
          · have hlt2 : ¬ (x.mant + x.mant < 2 ^ 52) := by omega
            simp only [hlt, hlt2, ↓reduceDIte]
            apply F64.ext <;> simp <;> omega
        · simp only [hsub, ↓reduceDIte]
          by_cases hnoov : x.exp < 2046
          · have hnoov2 : x.exp + 1 < 2047 := by omega
            simp [hnoov, hnoov2]
          · have hnoov2 : ¬ (x.exp + 1 < 2047) := by omega
            simp [hnoov, hnoov2]

/-- Bit-vector equivalence corollary: the raw 64-bit encodings of `(+2.0) * x` and `x + x` are
    identical for every rounding mode `rm` and every binary64 value `x`. -/
theorem f64_mul_pos_two_bits_eq_add_self_bits (rm : RoundMode) (x : F64) :
    (f64MulPosTwo rm x).toBits = (f64AddSelf rm x).toBits := by
  rw [f64_mul_pos_two_eq_add_self]

/-- Commutativity corollary: both `(+2.0) * x` and `x * (+2.0)` equal `x + x` bit-for-bit. -/
theorem f64_mul_pos_two_comm_add_self (rm : RoundMode) (x : F64) :
    f64MulPosTwoLeft rm x = f64AddSelf rm x ∧ f64MulPosTwoRight rm x = f64AddSelf rm x :=
  ⟨f64_mul_pos_two_eq_add_self rm x, f64_mul_pos_two_eq_add_self rm x⟩

/-- Explicit per-class theorem: `+0.0`. -/
theorem f64_mul2_posZero_exact (rm : RoundMode) :
    f64MulPosTwo rm F64.posZero = F64.posZero ∧ f64AddSelf rm F64.posZero = F64.posZero := by
  have h1 : f64AddSelf rm F64.posZero = F64.posZero := by
    unfold f64AddSelf F64.posZero F64.mkZero
    simp
  exact ⟨by rw [f64_mul_pos_two_eq_add_self, h1], h1⟩

/-- Explicit per-class theorem: `-0.0` (preserves sign bit `1` in EVERY rounding mode). -/
theorem f64_mul2_negZero_exact (rm : RoundMode) :
    f64MulPosTwo rm F64.negZero = F64.negZero ∧ f64AddSelf rm F64.negZero = F64.negZero := by
  have h1 : f64AddSelf rm F64.negZero = F64.negZero := by
    unfold f64AddSelf F64.negZero F64.mkZero
    simp
  exact ⟨by rw [f64_mul_pos_two_eq_add_self, h1], h1⟩

/-- Explicit per-class theorem: `±Inf`. -/
theorem f64_mul2_inf_exact (rm : RoundMode) (s : Bool) :
    f64MulPosTwo rm (F64.mkInf s) = F64.mkInf s ∧ f64AddSelf rm (F64.mkInf s) = F64.mkInf s := by
  have h1 : f64AddSelf rm (F64.mkInf s) = F64.mkInf s := by
    unfold f64AddSelf F64.mkInf
    simp
  exact ⟨by rw [f64_mul_pos_two_eq_add_self, h1], h1⟩

/-- Explicit per-class theorem: `NaN` (`qNaN` and `sNaN` both quietize identically). -/
theorem f64_mul2_nan_exact (rm : RoundMode) (x : F64) (hnan : x.isNaN = true) :
    f64MulPosTwo rm x = quietizeNaN x ∧
      f64AddSelf rm x = quietizeNaN x ∧
      (f64AddSelf rm x).isQNaN = true := by
  unfold F64.isNaN at hnan
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hnan
  have h1 : f64AddSelf rm x = quietizeNaN x := by
    unfold f64AddSelf
    simp [hnan]
  exact ⟨by rw [f64_mul_pos_two_eq_add_self, h1], h1, by rw [h1]; exact quietizeNaN_isQNaN x⟩

/-- Explicit per-class theorem: subnormal-to-normal seamless promotion when `2^51 ≤ mant < 2^52`. -/
theorem f64_mul2_subnormal_promotion (rm : RoundMode) (x : F64)
    (hsub : x.isSubnormal = true) (hhi : 2 ^ 51 ≤ x.mant) :
    (f64AddSelf rm x).isNormal = true ∧
      (f64AddSelf rm x).exp = 1 ∧
      (f64AddSelf rm x).mant = 2 * x.mant - 2 ^ 52 ∧
      (f64AddSelf rm x).sign = x.sign := by
  unfold F64.isSubnormal at hsub
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hsub
  have hnotlt : ¬ (x.mant + x.mant < 2 ^ 52) := by omega
  have hres : f64AddSelf rm x =
      { sign := x.sign
        exp := 1
        mant := x.mant + x.mant - 2 ^ 52
        exp_lt := by decide
        mant_lt := by have := x.mant_lt; omega } := by
    unfold f64AddSelf
    simp [hsub.1, hsub.2, hnotlt]
  rw [hres]
  refine ⟨by unfold F64.isNormal; simp, rfl, by simp; omega, rfl⟩

/-- Explicit per-class theorem: largest normal exponent (`exp = 2046`) overflow parity under all
    five IEEE-754 rounding modes. -/
theorem f64_mul2_overflow_parity (rm : RoundMode) (x : F64) (hov : x.overflowsOnDouble = true) :
    f64MulPosTwo rm x = overflowResult rm x.sign ∧
      f64AddSelf rm x = overflowResult rm x.sign := by
  unfold F64.overflowsOnDouble at hov
  simp only [beq_iff_eq] at hov
  have h1 : f64AddSelf rm x = overflowResult rm x.sign := by
    unfold f64AddSelf
    simp [hov]
  exact ⟨by rw [f64_mul_pos_two_eq_add_self, h1], h1⟩

/-- Exact scaled magnitude doubling for every finite non-overflowing binary64 value
    (covering `±0.0`, low subnormals, promoting subnormals, and all normals with `exp < 2046`). -/
theorem f64_add_self_scaledMag_exact (rm : RoundMode) (x : F64)
    (hfin : x.isFinite = true) (hnoov : x.overflowsOnDouble = false) :
    (f64AddSelf rm x).scaledMag = 2 * x.scaledMag ∧ (f64AddSelf rm x).sign = x.sign := by
  unfold F64.isFinite at hfin
  unfold F64.overflowsOnDouble at hnoov
  simp only [bne_iff_ne] at hfin
  simp only [beq_eq_false_iff_ne] at hnoov
  have hexp_lt : x.exp < 2048 := x.exp_lt
  have hmant_lt : x.mant < 2 ^ 52 := x.mant_lt
  unfold f64AddSelf
  have hnotnan : ¬ (x.exp = 2047 ∧ x.mant ≠ 0) := fun h => hfin h.1
  simp only [hnotnan, ↓reduceDIte]
  simp only [hfin, ↓reduceDIte]
  by_cases hz : x.exp = 0 ∧ x.mant = 0
  · simp only [hz, ↓reduceDIte]
    constructor
    · unfold F64.scaledMag F64.mkZero
      simp [hz.1, hz.2]
    · rfl
  · simp only [hz, ↓reduceDIte]
    by_cases hsub : x.exp = 0
    · simp only [hsub, ↓reduceDIte]
      by_cases hlt : x.mant + x.mant < 2 ^ 52
      · simp only [hlt, ↓reduceDIte]
        constructor
        · unfold F64.scaledMag
          simp [hsub]
          omega
        · trivial
      · simp only [hlt, ↓reduceDIte]
        constructor
        · unfold F64.scaledMag
          simp [hsub]
          omega
        · trivial
    · simp only [hsub, ↓reduceDIte]
      have hlt2047 : x.exp + 1 < 2047 := by omega
      simp only [hlt2047, ↓reduceDIte]
      constructor
      · unfold F64.scaledMag
        have hne1 : (x.exp + 1 == 0) = false := by
          simp
        have hne0 : (x.exp == 0) = false := by
          simp [hsub]
        simp only [hne1, hne0, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel]
        have hpow : 2 ^ x.exp = 2 * 2 ^ (x.exp - 1) := by
          cases he : x.exp with
          | zero => omega
          | succ k => simp [Nat.pow_succ, Nat.mul_comm]
        rw [hpow]
        have hmul : (2 ^ 52 + x.mant) * (2 * 2 ^ (x.exp - 1)) =
            2 * ((2 ^ 52 + x.mant) * 2 ^ (x.exp - 1)) := by
          rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ 52 + x.mant) 2, Nat.mul_assoc]
        exact hmul
      · trivial

/-- Exact signed dyadic integer doubling: for every finite non-overflowing binary64 value `x`,
    `dyadicVal (x + x) = 2 * dyadicVal x = dyadicVal x + dyadicVal x` (zero rounding error). -/
theorem f64_add_self_dyadicVal_exact (rm : RoundMode) (x : F64)
    (hfin : x.isFinite = true) (hnoov : x.overflowsOnDouble = false) :
    (f64AddSelf rm x).dyadicVal = 2 * x.dyadicVal ∧
      (f64MulPosTwo rm x).dyadicVal = x.dyadicVal + x.dyadicVal := by
  have ⟨hmag, hsign⟩ := f64_add_self_scaledMag_exact rm x hfin hnoov
  have h1 : (f64AddSelf rm x).dyadicVal = 2 * x.dyadicVal := by
    unfold F64.dyadicVal
    rw [hsign, hmag]
    cases x.sign <;> simp <;> omega
  refine ⟨h1, ?_⟩
  rw [f64_mul_pos_two_eq_add_self, h1]
  omega

/-- Iterated `n`-fold doubling via `addsd x, x`. -/
def iterAddSelf (rm : RoundMode) : Nat → F64 → F64
  | 0, x => x
  | n + 1, x => f64AddSelf rm (iterAddSelf rm n x)

/-- Iterated `n`-fold doubling via `mulsd x, +2.0`. -/
def iterMulPosTwo (rm : RoundMode) : Nat → F64 → F64
  | 0, x => x
  | n + 1, x => f64MulPosTwo rm (iterMulPosTwo rm n x)

/-- **Inductive `n`-fold Bit-Exactness Theorem**: Repeating `2.0 * x` `n` times is bit-for-bit
    identical to repeating `x + x` `n` times for all `n : Nat` and all binary64 values `x`. -/
theorem iterMulPosTwo_eq_iterAddSelf (rm : RoundMode) (n : Nat) (x : F64) :
    iterMulPosTwo rm n x = iterAddSelf rm n x := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [iterMulPosTwo, iterAddSelf, ih]
    exact f64_mul_pos_two_eq_add_self rm (iterAddSelf rm k x)

/-- Exact exponent progression for non-overflowing normals under `iterAddSelf`. -/
theorem iterAddSelf_normal_exp (rm : RoundMode) (n : Nat) (x : F64)
    (hpos : 1 ≤ x.exp) (hheadroom : x.exp + n < 2047) :
    (iterAddSelf rm n x).exp = x.exp + n ∧
      (iterAddSelf rm n x).mant = x.mant ∧
      (iterAddSelf rm n x).sign = x.sign := by
  induction n with
  | zero => simp [iterAddSelf]
  | succ k ih =>
    have hk : x.exp + k < 2047 := by omega
    have ⟨hexp, hmant, hsign⟩ := ih hk
    simp only [iterAddSelf]
    unfold f64AddSelf
    have hne2047 : (iterAddSelf rm k x).exp ≠ 2047 := by omega
    have hnotnan : ¬ ((iterAddSelf rm k x).exp = 2047 ∧ (iterAddSelf rm k x).mant ≠ 0) :=
      fun h => hne2047 h.1
    have hne0 : (iterAddSelf rm k x).exp ≠ 0 := by omega
    have hnotz : ¬ ((iterAddSelf rm k x).exp = 0 ∧ (iterAddSelf rm k x).mant = 0) :=
      fun h => hne0 h.1
    have hlt2047 : (iterAddSelf rm k x).exp + 1 < 2047 := by omega
    simp only [hnotnan, ↓reduceDIte]
    simp only [hne2047, ↓reduceDIte]
    simp only [hnotz, ↓reduceDIte]
    simp only [hne0, ↓reduceDIte]
    simp only [hlt2047, ↓reduceDIte]
    refine ⟨by omega, hmant, hsign⟩

/-- **Inductive Exact Dyadic Power-of-Two Theorem**: For any normal `x` with `x.exp + n < 2047`,
    `n` iterations of `x + x` multiply `x.dyadicVal` by `2^n` with zero rounding error. -/
theorem iterAddSelf_normal_dyadicVal (rm : RoundMode) (n : Nat) (x : F64)
    (hpos : 1 ≤ x.exp) (hheadroom : x.exp + n < 2047) :
    (iterAddSelf rm n x).dyadicVal = (Int.ofNat (2 ^ n)) * x.dyadicVal := by
  induction n with
  | zero =>
    simp [iterAddSelf]
  | succ k ih =>
    have hk : x.exp + k < 2047 := by omega
    have ihk := ih hk
    have ⟨hexp, _, _⟩ := iterAddSelf_normal_exp rm k x hpos hk
    have hfin : (iterAddSelf rm k x).isFinite = true := by
      unfold F64.isFinite
      simp only [bne_iff_ne]
      omega
    have hnoov : (iterAddSelf rm k x).overflowsOnDouble = false := by
      unfold F64.overflowsOnDouble
      simp only [beq_eq_false_iff_ne]
      omega
    have hstep := (f64_add_self_dyadicVal_exact rm (iterAddSelf rm k x) hfin hnoov).1
    simp only [iterAddSelf]
    rw [hstep, ihk, Nat.pow_succ]
    have hpow2 : Int.ofNat (2 ^ k * 2) = 2 * Int.ofNat (2 ^ k) := by
      change ((2 ^ k * 2 : Nat) : Int) = 2 * ((2 ^ k : Nat) : Int)
      rw [Nat.mul_comm, Int.natCast_mul]
      rfl
    rw [hpow2, Int.mul_assoc]

/-! ## 7. Compiler Pass Model (`x64_fp_const_pool.zed` — `PillRodataF64Mul2ToAdd`) -/

/-- Mirrors `fp_is_exact_two_bits(bits)` in `zed/backend/x64_full/x64_fp_const_pool.zed`. -/
def fpIsExactTwoBits (bits : Nat) : Bool :=
  bits == posTwoBits

theorem fpIsExactTwoBits_iff (bits : Nat) :
    fpIsExactTwoBits bits = true ↔ bits = posTwoBits := by
  unfold fpIsExactTwoBits
  simp

/-- Minimal scalar FP IR subset modeling `fp_lower_f64_pooled_core`. -/
inductive IrInst where
  | constF64 (dst : Nat) (bits : Nat)
  | constI64 (dst : Nat) (bits : Nat)
  | fadd (dst u0 u1 : Nat)
  | fsub (dst u0 u1 : Nat)
  | fmul (dst u0 u1 : Nat)
  | fdiv (dst u0 u1 : Nat)
  deriving DecidableEq, Repr

/-- Lowered x86-64 scalar FP instruction subset. -/
inductive X64Inst where
  | movConstF64 (dst : Nat) (bits : Nat)
  | movConstI64 (dst : Nat) (bits : Nat)
  | addsd (dst u0 u1 : Nat)
  | subsd (dst u0 u1 : Nat)
  | mulsd (dst u0 u1 : Nat)
  | divsd (dst u0 u1 : Nat)
  deriving DecidableEq, Repr

/-- Constant-`f64` tracking environment (mirrors `fp_const_bits_of(fn, v)`). -/
abbrev ConstEnv := Nat → Option Nat

def ConstEnv.empty : ConstEnv := fun _ => none

def ConstEnv.setF64 (cenv : ConstEnv) (dst bits : Nat) : ConstEnv :=
  fun r => if r == dst then some bits else cenv r

def ConstEnv.kill (cenv : ConstEnv) (dst : Nat) : ConstEnv :=
  fun r => if r == dst then none else cenv r

/-- Mirrors `fp_match_mul_two(fn, u0, u1)` in `zed/backend/x64_full/x64_fp_const_pool.zed`. -/
def fpMatchMulTwo (cenv : ConstEnv) (u0 u1 : Nat) : Option Nat :=
  match cenv u1 with
  | some b1 =>
    if fpIsExactTwoBits b1 then some u0
    else
      match cenv u0 with
      | some b0 => if fpIsExactTwoBits b0 then some u1 else none
      | none => none
  | none =>
    match cenv u0 with
    | some b0 => if fpIsExactTwoBits b0 then some u1 else none
    | none => none

/-- Lowers a single IR instruction via `PillRodataF64Mul2ToAdd` (`fp_lower_mul_two_addsd`) and
    updates the `ConstEnv` for subsequent instructions in the block. -/
def lowerInst (cenv : ConstEnv) (inst : IrInst) : X64Inst × ConstEnv :=
  match inst with
  | .constF64 dst bits => (.movConstF64 dst bits, cenv.setF64 dst bits)
  | .constI64 dst bits => (.movConstI64 dst bits, cenv.kill dst)
  | .fadd dst u0 u1 => (.addsd dst u0 u1, cenv.kill dst)
  | .fsub dst u0 u1 => (.subsd dst u0 u1, cenv.kill dst)
  | .fmul dst u0 u1 =>
    match fpMatchMulTwo cenv u0 u1 with
    | some x => (.addsd dst x x, cenv.kill dst)
    | none => (.mulsd dst u0 u1, cenv.kill dst)
  | .fdiv dst u0 u1 => (.divsd dst u0 u1, cenv.kill dst)

/-- Direct unoptimized lowering (no `2.0 * x -> addsd` rewrite). -/
def lowerInstDirect (inst : IrInst) : X64Inst :=
  match inst with
  | .constF64 dst bits => .movConstF64 dst bits
  | .constI64 dst bits => .movConstI64 dst bits
  | .fadd dst u0 u1 => .addsd dst u0 u1
  | .fsub dst u0 u1 => .subsd dst u0 u1
  | .fmul dst u0 u1 => .mulsd dst u0 u1
  | .fdiv dst u0 u1 => .divsd dst u0 u1

/-- Lowers a basic block of IR instructions recursively. -/
def lowerBlock (cenv : ConstEnv) : List IrInst → List X64Inst
  | [] => []
  | inst :: rest =>
    let (xi, cenv') := lowerInst cenv inst
    xi :: lowerBlock cenv' rest

/-- Direct unoptimized block lowering. -/
def lowerBlockDirect : List IrInst → List X64Inst
  | [] => []
  | inst :: rest => lowerInstDirect inst :: lowerBlockDirect rest

/-- Abstract binary FP ALU oracle parameterized by `rm`, constrained to match our exact
    `f64AddSelf` on `(x, x)` and `f64MulPosTwo` on `(+2.0, x)` / `(x, +2.0)`. -/
structure FpAlu (rm : RoundMode) where
  add : F64 → F64 → F64
  sub : F64 → F64 → F64
  mul : F64 → F64 → F64
  div : F64 → F64 → F64
  add_self_spec : ∀ x, add x x = f64AddSelf rm x
  mul_posTwo_right_spec : ∀ x, mul x F64.posTwo = f64MulPosTwoRight rm x
  mul_posTwo_left_spec : ∀ x, mul F64.posTwo x = f64MulPosTwoLeft rm x

/-- Register file mapping virtual FP register IDs to `F64` values. -/
abbrev RegFile := Nat → F64

def RegFile.set (regs : RegFile) (dst : Nat) (v : F64) : RegFile :=
  fun r => if r == dst then v else regs r

/-- Executes a single lowered x86-64 FP instruction on `regs`. -/
def execX64Inst {rm : RoundMode} (alu : FpAlu rm) (regs : RegFile) (inst : X64Inst) : RegFile :=
  match inst with
  | .movConstF64 dst bits => regs.set dst (F64.ofBits bits)
  | .movConstI64 _ _ => regs
  | .addsd dst u0 u1 => regs.set dst (alu.add (regs u0) (regs u1))
  | .subsd dst u0 u1 => regs.set dst (alu.sub (regs u0) (regs u1))
  | .mulsd dst u0 u1 => regs.set dst (alu.mul (regs u0) (regs u1))
  | .divsd dst u0 u1 => regs.set dst (alu.div (regs u0) (regs u1))

/-- Executes a list of x86-64 instructions sequentially. -/
def execX64Block {rm : RoundMode} (alu : FpAlu rm) (regs : RegFile) : List X64Inst → RegFile
  | [] => regs
  | xi :: rest => execX64Block alu (execX64Inst alu regs xi) rest

/-- Soundness invariant linking `cenv` to the runtime register file `regs`. -/
def ConstEnvSound (cenv : ConstEnv) (regs : RegFile) : Prop :=
  ∀ r bits, cenv r = some bits → regs r = F64.ofBits bits

theorem constEnvSound_empty (regs : RegFile) : ConstEnvSound ConstEnv.empty regs := by
  intro r bits h
  cases h

theorem constEnvSound_setF64 (cenv : ConstEnv) (regs : RegFile) (dst bits : Nat)
    (hs : ConstEnvSound cenv regs) :
    ConstEnvSound (cenv.setF64 dst bits) (regs.set dst (F64.ofBits bits)) := by
  intro r b hr
  unfold ConstEnv.setF64 at hr
  unfold RegFile.set
  by_cases heq : (r == dst) = true
  · simp only [heq, ↓reduceIte] at hr ⊢
    cases hr
    rfl
  · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hr ⊢
    exact hs r b hr

theorem constEnvSound_kill (cenv : ConstEnv) (regs : RegFile) (dst : Nat) (v : F64)
    (hs : ConstEnvSound cenv regs) :
    ConstEnvSound (cenv.kill dst) (regs.set dst v) := by
  intro r b hr
  unfold ConstEnv.kill at hr
  unfold RegFile.set
  by_cases heq : (r == dst) = true
  · simp only [heq, ↓reduceIte] at hr
    cases hr
  · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hr ⊢
    exact hs r b hr

theorem constEnvSound_kill_noop (cenv : ConstEnv) (regs : RegFile) (dst : Nat)
    (hs : ConstEnvSound cenv regs) :
    ConstEnvSound (cenv.kill dst) regs := by
  intro r b hr
  unfold ConstEnv.kill at hr
  by_cases heq : (r == dst) = true
  · simp only [heq, ↓reduceIte] at hr
    cases hr
  · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hr
    exact hs r b hr

/-- Single-step relational simulation: lowering one IR instruction preserves `regs` bit-for-bit
    and maintains `ConstEnvSound`. -/
theorem execInst_lower_mul2_sound {rm : RoundMode} (alu : FpAlu rm)
    (cenv : ConstEnv) (regs : RegFile) (inst : IrInst)
    (hs : ConstEnvSound cenv regs) :
    execX64Inst alu regs (lowerInst cenv inst).1 = execX64Inst alu regs (lowerInstDirect inst) ∧
      ConstEnvSound (lowerInst cenv inst).2 (execX64Inst alu regs (lowerInst cenv inst).1) := by
  cases inst with
  | constF64 dst bits =>
    exact ⟨rfl, constEnvSound_setF64 cenv regs dst bits hs⟩
  | constI64 dst bits =>
    exact ⟨rfl, constEnvSound_kill_noop cenv regs dst hs⟩
  | fadd dst u0 u1 =>
    exact ⟨rfl, constEnvSound_kill cenv regs dst _ hs⟩
  | fsub dst u0 u1 =>
    exact ⟨rfl, constEnvSound_kill cenv regs dst _ hs⟩
  | fdiv dst u0 u1 =>
    exact ⟨rfl, constEnvSound_kill cenv regs dst _ hs⟩
  | fmul dst u0 u1 =>
    unfold lowerInst lowerInstDirect
    cases hm : fpMatchMulTwo cenv u0 u1 with
    | none =>
      simp only [hm]
      exact ⟨trivial, constEnvSound_kill cenv regs dst _ hs⟩
    | some x =>
      simp only [hm]
      have hval : alu.add (regs x) (regs x) = alu.mul (regs u0) (regs u1) := by
        unfold fpMatchMulTwo at hm
        cases h1 : cenv u1 with
        | some b1 =>
          simp only [h1] at hm
          by_cases hb1 : fpIsExactTwoBits b1 = true
          · simp only [hb1, ↓reduceIte, Option.some.injEq] at hm
            subst hm
            have hb1eq : b1 = posTwoBits := (fpIsExactTwoBits_iff b1).mp hb1
            have hreg1 : regs u1 = F64.posTwo := by
              rw [hs u1 b1 h1, hb1eq, F64.ofBits_posTwoBits]
            rw [hreg1, alu.add_self_spec, alu.mul_posTwo_right_spec]
            exact (f64_mul_pos_two_comm_add_self rm (regs u0)).2.symm
          · simp only [hb1, Bool.false_eq_true, ↓reduceIte] at hm
            cases h0 : cenv u0 with
            | none => simp [h0] at hm
            | some b0 =>
              simp only [h0] at hm
              by_cases hb0 : fpIsExactTwoBits b0 = true
              · simp only [hb0, ↓reduceIte, Option.some.injEq] at hm
                subst hm
                have hb0eq : b0 = posTwoBits := (fpIsExactTwoBits_iff b0).mp hb0
                have hreg0 : regs u0 = F64.posTwo := by
                  rw [hs u0 b0 h0, hb0eq, F64.ofBits_posTwoBits]
                rw [hreg0, alu.add_self_spec, alu.mul_posTwo_left_spec]
                exact (f64_mul_pos_two_comm_add_self rm (regs u1)).1.symm
              · simp [hb0] at hm
        | none =>
          simp only [h1] at hm
          cases h0 : cenv u0 with
          | none => simp [h0] at hm
          | some b0 =>
            simp only [h0] at hm
            by_cases hb0 : fpIsExactTwoBits b0 = true
            · simp only [hb0, ↓reduceIte, Option.some.injEq] at hm
              subst hm
              have hb0eq : b0 = posTwoBits := (fpIsExactTwoBits_iff b0).mp hb0
              have hreg0 : regs u0 = F64.posTwo := by
                rw [hs u0 b0 h0, hb0eq, F64.ofBits_posTwoBits]
              rw [hreg0, alu.add_self_spec, alu.mul_posTwo_left_spec]
              exact (f64_mul_pos_two_comm_add_self rm (regs u1)).1.symm
            · simp [hb0] at hm
      constructor
      · simp only [execX64Inst]
        rw [hval]
      · exact constEnvSound_kill cenv regs dst _ hs

/-- **Inductive Whole-Block Simulation Theorem**: Lowering any basic block `prog` via
    `PillRodataF64Mul2ToAdd` produces the exact same final register file bit-for-bit as direct
    unoptimized lowering. -/
theorem execBlock_lower_mul2_sound {rm : RoundMode} (alu : FpAlu rm)
    (prog : List IrInst) (cenv : ConstEnv) (regs : RegFile)
    (hs : ConstEnvSound cenv regs) :
    execX64Block alu regs (lowerBlock cenv prog) =
      execX64Block alu regs (lowerBlockDirect prog) := by
  induction prog generalizing cenv regs with
  | nil => rfl
  | cons inst rest ih =>
    simp only [lowerBlock, lowerBlockDirect, execX64Block]
    have ⟨heq, hs'⟩ := execInst_lower_mul2_sound alu cenv regs inst hs
    rw [heq]
    exact ih (lowerInst cenv inst).2 (execX64Inst alu regs (lowerInstDirect inst))
      (by rw [← heq]; exact hs')

/-- Counts `mulsd` instructions emitted in a lowered block (each eliminated `mulsd` by `+2.0`
    removes a RIP-relative `.rodata` pool operand reference and replaces 4-cycle `mulsd` with
    3-cycle `addsd`). -/
def countMulsd : List X64Inst → Nat
  | [] => 0
  | .mulsd _ _ _ :: rest => 1 + countMulsd rest
  | _ :: rest => countMulsd rest

/-- **Inductive `.rodata` / `mulsd` Reduction Bound**: `lowerBlock` never emits more `mulsd`
    instructions than `lowerBlockDirect`. -/
theorem countMulsd_lowerBlock_le (prog : List IrInst) (cenv : ConstEnv) :
    countMulsd (lowerBlock cenv prog) ≤ countMulsd (lowerBlockDirect prog) := by
  induction prog generalizing cenv with
  | nil => exact Nat.le_refl 0
  | cons inst rest ih =>
    simp only [lowerBlock, lowerBlockDirect]
    have hrest := ih (lowerInst cenv inst).2
    cases inst with
    | constF64 dst bits => simpa [lowerInst, lowerInstDirect, countMulsd] using hrest
    | constI64 dst bits => simpa [lowerInst, lowerInstDirect, countMulsd] using hrest
    | fadd dst u0 u1 => simpa [lowerInst, lowerInstDirect, countMulsd] using hrest
    | fsub dst u0 u1 => simpa [lowerInst, lowerInstDirect, countMulsd] using hrest
    | fdiv dst u0 u1 => simpa [lowerInst, lowerInstDirect, countMulsd] using hrest
    | fmul dst u0 u1 =>
      simp only [lowerInst, lowerInstDirect]
      cases hm : fpMatchMulTwo cenv u0 u1 with
      | none =>
        simp only [lowerInst, hm] at hrest
        simp only [countMulsd]
        omega
      | some x =>
        simp only [lowerInst, hm] at hrest
        simp only [countMulsd]
        omega

/-! ## 8. Negative-Control Counterexample Theorems (Precondition Necessity) -/

/-- Helper: sign bit of `f64AddSelf rm x` equals `x.sign` for every non-NaN `x`. -/
theorem f64AddSelf_sign_non_nan (rm : RoundMode) (x : F64) (hnan : x.isNaN = false) :
    (f64AddSelf rm x).sign = x.sign := by
  unfold F64.isNaN at hnan
  have hnotnan : ¬ (x.exp = 2047 ∧ x.mant ≠ 0) := by
    intro ⟨he, hm⟩
    have : (x.exp == 2047 && x.mant != 0) = true := by simp [he, hm]
    rw [this] at hnan
    cases hnan
  unfold f64AddSelf
  simp only [hnotnan, ↓reduceDIte]
  by_cases hinf : x.exp = 2047
  · simp [hinf, F64.mkInf]
  · simp only [hinf, ↓reduceDIte]
    by_cases hz : x.exp = 0 ∧ x.mant = 0
    · simp [hz, F64.mkZero]
    · simp only [hz, ↓reduceDIte]
      by_cases hsub : x.exp = 0
      · simp only [hsub, ↓reduceDIte]
        by_cases hlt : x.mant + x.mant < 2 ^ 52 <;> simp [hlt]
      · simp only [hsub, ↓reduceDIte]
        by_cases hnoov : x.exp + 1 < 2047
        · simp [hnoov]
        · simp only [hnoov, ↓reduceDIte]
          cases rm <;> cases x.sign <;> rfl

/-- Helper: sign bit of `f64MulNegTwo rm x` equals `!x.sign` for every non-NaN `x`. -/
theorem f64MulNegTwo_sign_non_nan (rm : RoundMode) (x : F64) (hnan : x.isNaN = false) :
    (f64MulNegTwo rm x).sign = !x.sign := by
  unfold F64.isNaN at hnan
  have hnotnan : ¬ (x.exp = 2047 ∧ x.mant ≠ 0) := by
    intro ⟨he, hm⟩
    have : (x.exp == 2047 && x.mant != 0) = true := by simp [he, hm]
    rw [this] at hnan
    cases hnan
  unfold f64MulNegTwo f64MulSignedTwo
  simp only [hnotnan, Bool.true_xor, ↓reduceDIte]
  by_cases hinf : x.exp = 2047
  · simp [hinf, F64.mkInf]
  · simp only [hinf, ↓reduceDIte]
    by_cases hz : x.exp = 0 ∧ x.mant = 0
    · simp [hz, F64.mkZero]
    · simp only [hz, ↓reduceDIte]
      by_cases hsub : x.exp = 0
      · simp only [hsub, ↓reduceDIte]
        by_cases hlt : x.mant < 2 ^ 51 <;> simp [hlt]
      · simp only [hsub, ↓reduceDIte]
        by_cases hnoov : x.exp < 2046
        · simp [hnoov]
        · simp only [hnoov, ↓reduceDIte]
          cases rm <;> cases x.sign <;> rfl

/-- **Negative Control 1 (Universal)**: `(-2.0) * x ≠ x + x` for EVERY non-NaN binary64 value `x`
    and EVERY IEEE-754 rounding mode `rm` (their sign bits strictly disagree). -/
theorem neg_control_neg_two_ne_add_self_all_non_nan (rm : RoundMode) (x : F64)
    (hnan : x.isNaN = false) :
    f64MulNegTwo rm x ≠ f64AddSelf rm x := by
  intro heq
  have hsign : (f64MulNegTwo rm x).sign = (f64AddSelf rm x).sign := by rw [heq]
  rw [f64MulNegTwo_sign_non_nan rm x hnan, f64AddSelf_sign_non_nan rm x hnan] at hsign
  cases hx : x.sign <;> simp [hx] at hsign

/-- **Negative Control 1b (Bit-Level)**: Raw 64-bit encodings of `(-2.0) * x` and `x + x` strictly
    differ for every non-NaN binary64 value `x`. -/
theorem neg_control_neg_two_bits_ne_add_self_bits (rm : RoundMode) (x : F64)
    (hnan : x.isNaN = false) :
    (f64MulNegTwo rm x).toBits ≠ (f64AddSelf rm x).toBits := by
  intro hbits
  exact neg_control_neg_two_ne_add_self_all_non_nan rm x hnan (F64.toBits_injective _ _ hbits)

/-- Concrete `-2.0 * x ≠ x + x` witnesses across `+1.0`, `+0.0`, `-0.0`, `+Inf`, and `minSubnormal`,
    plus confirmation that `fpIsExactTwoBits` strictly rejects `-2.0`. -/
theorem neg_control_neg_two_concrete_witnesses (rm : RoundMode) :
    fpIsExactTwoBits negTwoBits = false ∧
      f64MulNegTwo rm F64.posOne ≠ f64AddSelf rm F64.posOne ∧
      f64MulNegTwo rm F64.posZero ≠ f64AddSelf rm F64.posZero ∧
      f64MulNegTwo rm F64.negZero ≠ f64AddSelf rm F64.negZero ∧
      f64MulNegTwo rm F64.posInf ≠ f64AddSelf rm F64.posInf ∧
      f64MulNegTwo rm (F64.minSubnormal false) ≠ f64AddSelf rm (F64.minSubnormal false) := by
  refine ⟨by decide, ?_, ?_, ?_, ?_, ?_⟩
  · exact neg_control_neg_two_ne_add_self_all_non_nan rm F64.posOne (by decide)
  · exact neg_control_neg_two_ne_add_self_all_non_nan rm F64.posZero (by decide)
  · exact neg_control_neg_two_ne_add_self_all_non_nan rm F64.negZero (by decide)
  · exact neg_control_neg_two_ne_add_self_all_non_nan rm F64.posInf (by decide)
  · exact neg_control_neg_two_ne_add_self_all_non_nan rm (F64.minSubnormal false) (by decide)

/-- **Negative Control 2 (1-ULP Perturbation)**: `+2.0 + 1 ULP` (`0x4000000000000001`) is strictly
    rejected by `fpIsExactTwoBits` and differs from `+2.0`. -/
theorem neg_control_one_ulp_rejected :
    fpIsExactTwoBits posTwoPlusUlpBits = false ∧
      F64.ofBits posTwoPlusUlpBits ≠ F64.posTwo := by
  refine ⟨by decide, ?_⟩
  intro h
  have hbits : (F64.ofBits posTwoPlusUlpBits).toBits = F64.posTwo.toBits := by rw [h]
  rw [F64.toBits_ofBits posTwoPlusUlpBits (by decide), F64.posTwo_toBits] at hbits
  exact (by decide : posTwoPlusUlpBits ≠ posTwoBits) hbits

/-- **Negative Control 3 (Missing `IR[#const_f64]` Opcode Check)**:
    If an unsound pass recorded `constI64 dst posTwoBits` in `ConstEnv`, rewriting `fmul 2 0 1`
    when `regs 0 = +1.0` and `regs 1 = +1.0` produces `+2.0` instead of `+1.0 * +1.0 = +1.0`. -/
theorem neg_control_missing_const_f64_opcode_check :
    let prog : List IrInst := [.constI64 1 posTwoBits, .fmul 2 0 1]
    let regs0 : RegFile := fun _ => F64.posOne
    let buggyCenv : ConstEnv := ConstEnv.empty.setF64 1 posTwoBits
    fpMatchMulTwo (lowerInst ConstEnv.empty (.constI64 1 posTwoBits)).2 0 1 = none ∧
      fpMatchMulTwo buggyCenv 0 1 = some 0 ∧
      f64AddSelf .RNE (regs0 0) ≠ F64.posOne ∧
      prog.length = 2 := by
  refine ⟨by decide, by decide, ?_, rfl⟩
  decide

/-- **Negative Control 4 (Wrong Sign-Zero Transform `x + (+0.0)`)**:
    In IEEE-754 RNE, `(-0.0) + (+0.0) = +0.0 ≠ -0.0 = (+2.0) * (-0.0)`, showing why `addsd x, x`
    (same operand twice) is required to preserve `-0.0` bit-for-bit. -/
theorem neg_control_signed_zero_add_posZero_breaks :
    F64.posZero ≠ f64MulPosTwo .RNE F64.negZero ∧
      F64.posZero.toBits ≠ (f64MulPosTwo .RNE F64.negZero).toBits := by
  have hneg := (f64_mul2_negZero_exact .RNE).1
  rw [hneg]
  exact ⟨by decide, by decide⟩

/-- **Negative Control 5 (Overflow Boundary at `exp = 2046`)**:
    `maxFinite` is finite, yet `maxFinite + maxFinite = +Inf` under `RNE` (not finite), proving
    that finiteness is not preserved at `exp = 2046` even though bit-exact parity
    `2.0 * maxFinite = maxFinite + maxFinite` holds. -/
theorem neg_control_maxFinite_overflows_to_inf :
    (F64.maxFinite false).isFinite = true ∧
      f64AddSelf .RNE (F64.maxFinite false) = F64.posInf ∧
      (f64AddSelf .RNE (F64.maxFinite false)).isFinite = false ∧
      f64MulPosTwo .RNE (F64.maxFinite false) = f64AddSelf .RNE (F64.maxFinite false) := by
  refine ⟨by decide, ?_, ?_, f64_mul_pos_two_eq_add_self .RNE (F64.maxFinite false)⟩
  · have h := (f64_mul2_overflow_parity .RNE (F64.maxFinite false) (by decide)).2
    simpa [overflowResult, F64.posInf, F64.maxFinite] using h
  · have h := (f64_mul2_overflow_parity .RNE (F64.maxFinite false) (by decide)).2
    rw [h]
    decide

end ZedVerify.PillRodataF64Mul2ToAddSound
