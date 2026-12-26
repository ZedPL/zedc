/-
  Wave 97 — Zero-Trust Lean 4.36 Formal Proof (`w97_lean_07_f64_minmax_order`)
  Repository: ZedPL/zedc — Module: verify/lean/zed_f64_minmax_total_order.lean
  Proves algebraic properties (commutativity, associativity, idempotence,
  absorption, distributivity, De Morgan negation duality, bounded lattice laws,
  and chunked parallel fold equivalence) of ordered `f64` min/max (`ZED-016`,
  matching `zed/selfhost/check/elab/lower_ad_fin.zed::emit_float_min_max_gamma`)
  over all finite non-NaN IEEE-754 binary64 values, plus bit-level valuation
  monotonicity and negative-control counterexamples for naive `<=` and NaNs.
  Verify: lean --trust=0 -DwarningAsError=true verify/lean/zed_f64_minmax_total_order.lean
-/

namespace ZedVerify.F64MinMaxTotalOrder

/-! ## Section 1: IEEE-754 Binary64 Bit-Level Model -/
abbrev F64Bits := UInt64
def POS_ZERO : F64Bits := 0x0000000000000000
def NEG_ZERO : F64Bits := 0x8000000000000000
def MIN_FINITE : F64Bits := 0xFFEFFFFFFFFFFFFF
def MAX_FINITE : F64Bits := 0x7FEFFFFFFFFFFFFF
def QNAN_1 : F64Bits := 0x7FF8000000000001
def QNAN_2 : F64Bits := 0x7FF8000000000002
def SIGN_SHIFT : Nat := 2 ^ 63
def MANT_POW : Nat := 2 ^ 52
def EXP_MASK : Nat := 2047
def signBit (b : F64Bits) : Nat := b.toNat / SIGN_SHIFT
def magBits (b : F64Bits) : Nat := b.toNat % SIGN_SHIFT
def expBits (b : F64Bits) : Nat := magBits b / MANT_POW
def mantBits (b : F64Bits) : Nat := magBits b % MANT_POW
def isFinite (b : F64Bits) : Bool := decide (expBits b < EXP_MASK)
def isInf (b : F64Bits) : Bool := decide (expBits b = EXP_MASK ∧ mantBits b = 0)
def isNaN (b : F64Bits) : Bool := decide (expBits b = EXP_MASK ∧ mantBits b ≠ 0)
def isZero (b : F64Bits) : Bool := decide (magBits b = 0)
def f64Neg (b : F64Bits) : F64Bits := b ^^^ 0x8000000000000000
theorem toNat_lt_two_pow_64 (b : F64Bits) : b.toNat < 2 ^ 64 := b.toBitVec.isLt
theorem signBit_lt_two (b : F64Bits) : signBit b < 2 := by
  have h := toNat_lt_two_pow_64 b; unfold signBit SIGN_SHIFT; omega
theorem magBits_lt_sign_shift (b : F64Bits) : magBits b < SIGN_SHIFT := Nat.mod_lt _ (by decide)
theorem expBits_le_mask (b : F64Bits) : expBits b ≤ EXP_MASK := by
  have h := magBits_lt_sign_shift b; unfold expBits SIGN_SHIFT MANT_POW EXP_MASK at *; omega
theorem mantBits_lt_mant_pow (b : F64Bits) : mantBits b < MANT_POW := Nat.mod_lt _ (by decide)
theorem toNat_decomp (b : F64Bits) : b.toNat = signBit b * SIGN_SHIFT + magBits b := by unfold signBit magBits; rw [Nat.mul_comm]; exact (Nat.div_add_mod b.toNat SIGN_SHIFT).symm
theorem magBits_decomp (b : F64Bits) : magBits b = expBits b * MANT_POW + mantBits b := by unfold expBits mantBits; rw [Nat.mul_comm]; exact (Nat.div_add_mod (magBits b) MANT_POW).symm
theorem f64Bits_ext {a b : F64Bits} (hs : signBit a = signBit b) (hm : magBits a = magBits b) :
    a = b := by
  apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  change a.toNat = b.toNat; rw [toNat_decomp a, toNat_decomp b, hs, hm]
theorem finite_not_nan {b : F64Bits} (hf : isFinite b = true) : isNaN b = false := by unfold isFinite isNaN at *; simp only [decide_eq_true_eq, decide_eq_false_iff_not] at *; omega
theorem ieee754_class_partition (b : F64Bits) :
    (isFinite b = true ∧ isInf b = false ∧ isNaN b = false) ∨
    (isFinite b = false ∧ isInf b = true ∧ isNaN b = false) ∨
    (isFinite b = false ∧ isInf b = false ∧ isNaN b = true) := by
  have he := expBits_le_mask b; unfold isFinite isInf isNaN
  by_cases hlt : expBits b < EXP_MASK
  · left; simp [hlt]; omega
  · have heq : expBits b = EXP_MASK := by omega
    by_cases hm : mantBits b = 0
    · right; left; simp [heq, hm]
    · right; right; simp [heq, hm]
private theorem xor_two_pow_lt (k x : Nat) (h : x < 2 ^ k) : x ^^^ 2 ^ k = x + 2 ^ k := by
  induction k generalizing x with
  | zero => have : x = 0 := by omega
            subst this; rfl
  | succ k ih =>
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    have hd : (x ^^^ 2 ^ (k + 1)) / 2 = x / 2 + 2 ^ k := by
      rw [Nat.xor_div_two, hpow, Nat.mul_div_cancel_left _ (by decide), ih (x / 2) (by omega)]
    have hm : (x ^^^ 2 ^ (k + 1)) % 2 = x % 2 := by
      have h2 : 2 ^ (k + 1) % 2 = 0 := by rw [hpow]; omega
      have h1 := Nat.xor_mod_two_eq_one (a := x) (b := 2 ^ (k + 1))
      omega
    omega
private theorem f64Neg_toNat (b : F64Bits) :
    (f64Neg b).toNat = if b.toNat < SIGN_SHIFT then b.toNat + SIGN_SHIFT else b.toNat - SIGN_SHIFT := by
  have h : (f64Neg b).toNat = b.toNat ^^^ SIGN_SHIFT := rfl
  have hlt := toNat_lt_two_pow_64 b
  rw [h]
  by_cases h1 : b.toNat < SIGN_SHIFT
  · simp [h1]; exact xor_two_pow_lt 63 b.toNat h1
  · simp [h1]
    have hsub : b.toNat - SIGN_SHIFT < 2 ^ 63 := by unfold SIGN_SHIFT at *; omega
    have hadd : (b.toNat - SIGN_SHIFT) ^^^ SIGN_SHIFT = b.toNat := by
      have hx := xor_two_pow_lt 63 (b.toNat - SIGN_SHIFT) hsub
      unfold SIGN_SHIFT at *; omega
    calc b.toNat ^^^ SIGN_SHIFT
        = ((b.toNat - SIGN_SHIFT) ^^^ SIGN_SHIFT) ^^^ SIGN_SHIFT := by rw [hadd]
      _ = b.toNat - SIGN_SHIFT := by rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
theorem signBit_f64Neg (b : F64Bits) : signBit (f64Neg b) = 1 - signBit b := by
  have hlt := toNat_lt_two_pow_64 b
  unfold signBit; rw [f64Neg_toNat]; unfold SIGN_SHIFT at *; split <;> omega
theorem magBits_f64Neg (b : F64Bits) : magBits (f64Neg b) = magBits b := by
  have hlt := toNat_lt_two_pow_64 b
  unfold magBits; rw [f64Neg_toNat]; unfold SIGN_SHIFT at *; split <;> omega
theorem isFinite_f64Neg (b : F64Bits) : isFinite (f64Neg b) = isFinite b := by unfold isFinite expBits; rw [magBits_f64Neg]
theorem f64Neg_involutive (b : F64Bits) : f64Neg (f64Neg b) = b := by
  apply f64Bits_ext
  · rw [signBit_f64Neg, signBit_f64Neg]; have := signBit_lt_two b; omega
  · rw [magBits_f64Neg, magBits_f64Neg]

/-! ## Section 2: Exact IEEE-754 Scaled Valuation & Bit-Order Monotonicity -/

/-- Exact non-negative magnitude scaled by `2^1074` (subnormal `exp = 0` vs normal `exp ≥ 1`). -/
def magVal (b : F64Bits) : Nat :=
  if expBits b = 0 then mantBits b else (MANT_POW + mantBits b) * 2 ^ (expBits b - 1)

/-- Exact signed mathematical value of a finite IEEE-754 `f64`, scaled by `2^1074`. -/
def scaledVal (b : F64Bits) : Int :=
  if signBit b = 0 then (magVal b : Int) else -(magVal b : Int)
private theorem magVal_bounds_pos {b : F64Bits} (he : expBits b ≠ 0) :
    MANT_POW * 2 ^ (expBits b - 1) ≤ magVal b ∧ magVal b < MANT_POW * 2 ^ expBits b := by
  unfold magVal; simp [he]; have hm := mantBits_lt_mant_pow b
  have hpow : 2 ^ expBits b = 2 * 2 ^ (expBits b - 1) := by
    cases h : expBits b with
    | zero => exact absurd h he
    | succ k => simp [Nat.pow_succ, Nat.mul_comm]
  constructor
  · exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  · rw [hpow]
    calc (MANT_POW + mantBits b) * 2 ^ (expBits b - 1)
        < (MANT_POW * 2) * 2 ^ (expBits b - 1) :=
          Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos _)
      _ = MANT_POW * (2 * 2 ^ (expBits b - 1)) := Nat.mul_assoc _ _ _
private theorem magVal_lt_of_exp_lt {a b : F64Bits} (hlt : expBits a < expBits b) :
    magVal a < magVal b := by
  have hb_lo := (magVal_bounds_pos (b := b) (by omega)).1
  by_cases ha0 : expBits a = 0
  · have ha_lt : magVal a < MANT_POW := by
      unfold magVal; simp [ha0]; exact mantBits_lt_mant_pow a
    have hmul : MANT_POW ≤ MANT_POW * 2 ^ (expBits b - 1) :=
      Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
    omega
  · have ha_hi := (magVal_bounds_pos ha0).2
    have hmul : MANT_POW * 2 ^ expBits a ≤ MANT_POW * 2 ^ (expBits b - 1) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
    omega
private theorem magVal_lt_of_magBits_lt {a b : F64Bits} (hlt : magBits a < magBits b) :
    magVal a < magVal b := by
  have hda := magBits_decomp a; have hdb := magBits_decomp b
  have hma := mantBits_lt_mant_pow a; have hmb := mantBits_lt_mant_pow b
  by_cases he : expBits a < expBits b
  · exact magVal_lt_of_exp_lt he
  · have heq : expBits a = expBits b := by
      by_cases hgt : expBits b < expBits a
      · have h1 : (expBits b + 1) * MANT_POW ≤ expBits a * MANT_POW :=
          Nat.mul_le_mul_right _ hgt
        rw [Nat.add_mul, Nat.one_mul] at h1; omega
      · omega
    have hmlt : mantBits a < mantBits b := by rw [heq] at hda; omega
    unfold magVal; rw [heq]
    by_cases hb0 : expBits b = 0
    · simp [hb0]; exact hmlt
    · simp [hb0]; exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos _)

/-- Fundamental IEEE-754 representation theorem: unsigned 63-bit magnitude order
    is strictly equivalent to exact mathematical magnitude order. -/
theorem magBits_lt_iff_magVal_lt (a b : F64Bits) :
    magBits a < magBits b ↔ magVal a < magVal b := by
  constructor
  · exact magVal_lt_of_magBits_lt
  · intro hlt
    by_cases h1 : magBits a < magBits b
    · exact h1
    · by_cases h2 : magBits a = magBits b
      · have heq : magVal a = magVal b := by unfold magVal expBits mantBits; rw [h2]
        omega
      · have hvgt := magVal_lt_of_magBits_lt (a := b) (b := a) (by omega); omega
theorem magVal_eq_zero_iff (b : F64Bits) : magVal b = 0 ↔ magBits b = 0 := by
  have hda := magBits_decomp b; unfold magVal
  by_cases he : expBits b = 0
  · simp [he]; rw [he, Nat.zero_mul, Nat.zero_add] at hda; omega
  · simp [he]
    have hpos : 0 < (MANT_POW + mantBits b) * 2 ^ (expBits b - 1) :=
      Nat.mul_pos (by unfold MANT_POW; omega) (Nat.two_pow_pos _)
    have hmpos : 0 < magBits b := by
      have : 1 * MANT_POW ≤ expBits b * MANT_POW := Nat.mul_le_mul_right _ (by omega)
      unfold MANT_POW at *; omega
    omega

/-! ## Section 3: Total Order Key & Exact `ZED-016` Lowering Equivalence -/

/-- Order-preserving injective key `F64Bits → Int` placing `-0.0` (`-1`) strictly below `+0.0` (`0`). -/
def f64OrderKey (b : F64Bits) : Int :=
  if signBit b = 0 then (magBits b : Int) else -((magBits b : Int)) - 1

/-- Bit-exact IEEE-754-2019 total order on `F64Bits` (linear on finite non-NaN values). -/
def f64TotalLe (a b : F64Bits) : Bool := decide (f64OrderKey a ≤ f64OrderKey b)
theorem f64OrderKey_injective {a b : F64Bits} (h : f64OrderKey a = f64OrderKey b) : a = b := by
  have hsa := signBit_lt_two a; have hsb := signBit_lt_two b
  unfold f64OrderKey at h
  split at h <;> split at h
  · apply f64Bits_ext <;> omega
  · omega
  · omega
  · apply f64Bits_ext <;> omega
theorem f64OrderKey_neg (b : F64Bits) : f64OrderKey (f64Neg b) = -f64OrderKey b - 1 := by
  have hs := signBit_lt_two b; unfold f64OrderKey
  rw [signBit_f64Neg, magBits_f64Neg]; split <;> split <;> omega

/-- IEEE-754 round-to-nearest-even addition on signed zeros: `-0.0 + -0.0 = -0.0`, else `+0.0`. -/
def f64AddZero (a b : F64Bits) : F64Bits :=
  if signBit a = 1 ∧ signBit b = 1 then NEG_ZERO else POS_ZERO

/-- Exact model of `zed/selfhost/check/elab/lower_ad_fin.zed::emit_float_min_max_gamma` (`min`). -/
def zedF64Min (a b : F64Bits) : F64Bits :=
  if isNaN a then a else if isNaN b then b
  else if scaledVal a < scaledVal b then a else if scaledVal b < scaledVal a then b
  else if isZero a then f64Neg (f64AddZero (f64Neg a) (f64Neg b)) else a

/-- Exact model of `zed/selfhost/check/elab/lower_ad_fin.zed::emit_float_min_max_gamma` (`max`). -/
def zedF64Max (a b : F64Bits) : F64Bits :=
  if isNaN a then a else if isNaN b then b
  else if scaledVal b < scaledVal a then a else if scaledVal a < scaledVal b then b
  else if isZero a then f64AddZero a b else a
private theorem scaledVal_lt_implies_key_lt {a b : F64Bits}
    (hlt : scaledVal a < scaledVal b) : f64OrderKey a < f64OrderKey b := by
  have hsa := signBit_lt_two a; have hsb := signBit_lt_two b
  unfold scaledVal at hlt; unfold f64OrderKey
  split at hlt <;> split at hlt
  · rename_i ha hb; simp [ha, hb]
    have hmb := (magBits_lt_iff_magVal_lt a b).mpr (by omega); omega
  · omega
  · rename_i ha hb; simp [ha, hb]; omega
  · rename_i ha hb; simp [ha, hb]
    have hmb := (magBits_lt_iff_magVal_lt b a).mpr (by omega); omega
private theorem scaledVal_eq_cases {a b : F64Bits} (heq : scaledVal a = scaledVal b) :
    (magBits a = 0 ∧ magBits b = 0) ∨ a = b := by
  have hsa := signBit_lt_two a; have hsb := signBit_lt_two b
  unfold scaledVal at heq
  split at heq <;> split at heq
  · have h1 := magBits_lt_iff_magVal_lt a b; have h2 := magBits_lt_iff_magVal_lt b a
    right; exact f64Bits_ext (by omega) (by omega)
  · left; exact ⟨(magVal_eq_zero_iff a).mp (by omega), (magVal_eq_zero_iff b).mp (by omega)⟩
  · left; exact ⟨(magVal_eq_zero_iff a).mp (by omega), (magVal_eq_zero_iff b).mp (by omega)⟩
  · have h1 := magBits_lt_iff_magVal_lt a b; have h2 := magBits_lt_iff_magVal_lt b a
    right; exact f64Bits_ext (by omega) (by omega)
private theorem zero_eq_pos_or_neg {x : F64Bits} (hz : magBits x = 0) :
    x = POS_ZERO ∨ x = NEG_ZERO := by
  have hs := signBit_lt_two x
  have hsp : signBit POS_ZERO = 0 := by decide
  have hsn : signBit NEG_ZERO = 1 := by decide
  have hmp : magBits POS_ZERO = 0 := by decide
  have hmn : magBits NEG_ZERO = 0 := by decide
  by_cases h0 : signBit x = 0
  · left; exact f64Bits_ext (by omega) (by omega)
  · right; exact f64Bits_ext (by omega) (by omega)

/-- Key Lowering Equivalence (`ZED-016`): `emit_float_min_max_gamma` (`min`) = total-order select. -/
theorem zedF64Min_eq_total (a b : F64Bits) (ha : isFinite a = true) (hb : isFinite b = true) :
    zedF64Min a b = if f64TotalLe a b then a else b := by
  unfold zedF64Min f64TotalLe
  rw [finite_not_nan ha, finite_not_nan hb]; simp only [Bool.false_eq_true, ↓reduceIte]
  by_cases h1 : scaledVal a < scaledVal b
  · have hk := scaledVal_lt_implies_key_lt h1
    have hle : f64OrderKey a ≤ f64OrderKey b := by omega
    simp [h1, hle]
  · by_cases h2 : scaledVal b < scaledVal a
    · have hk := scaledVal_lt_implies_key_lt h2
      have hnot : ¬ (f64OrderKey a ≤ f64OrderKey b) := by omega
      simp [h1, h2, hnot]
    · rcases scaledVal_eq_cases (a := a) (b := b) (by omega) with ⟨hza, hzb⟩ | hab
      · rcases zero_eq_pos_or_neg hza with rfl | rfl <;>
        rcases zero_eq_pos_or_neg hzb with rfl | rfl <;> decide
      · subst hab; simp [h1]
        by_cases hz : isZero a = true
        · have hza : magBits a = 0 := by unfold isZero at hz; simpa using hz
          rcases zero_eq_pos_or_neg hza with rfl | rfl <;> decide
        · simp [hz]

/-- Key Lowering Equivalence (`ZED-016`): `emit_float_min_max_gamma` (`max`) = total-order select. -/
theorem zedF64Max_eq_total (a b : F64Bits) (ha : isFinite a = true) (hb : isFinite b = true) :
    zedF64Max a b = if f64TotalLe a b then b else a := by
  unfold zedF64Max f64TotalLe
  rw [finite_not_nan ha, finite_not_nan hb]; simp only [Bool.false_eq_true, ↓reduceIte]
  by_cases h1 : scaledVal b < scaledVal a
  · have hk := scaledVal_lt_implies_key_lt h1
    have hnot : ¬ (f64OrderKey a ≤ f64OrderKey b) := by omega
    simp [h1, hnot]
  · by_cases h2 : scaledVal a < scaledVal b
    · have hk := scaledVal_lt_implies_key_lt h2
      have hle : f64OrderKey a ≤ f64OrderKey b := by omega
      simp [h1, h2, hle]
    · rcases scaledVal_eq_cases (a := a) (b := b) (by omega) with ⟨hza, hzb⟩ | hab
      · rcases zero_eq_pos_or_neg hza with rfl | rfl <;>
        rcases zero_eq_pos_or_neg hzb with rfl | rfl <;> decide
      · subst hab; simp [h1]
        by_cases hz : isZero a = true
        · have hza : magBits a = 0 := by unfold isZero at hz; simpa using hz
          rcases zero_eq_pos_or_neg hza with rfl | rfl <;> decide
        · simp [hz]

/-! ## Section 4: Total Order, Finite Closure & Order-Key Homomorphism -/
theorem f64TotalLe_refl (a : F64Bits) : f64TotalLe a a = true := by unfold f64TotalLe; simp
theorem f64TotalLe_antisymm {a b : F64Bits}
    (h1 : f64TotalLe a b = true) (h2 : f64TotalLe b a = true) : a = b := by
  unfold f64TotalLe at h1 h2; simp only [decide_eq_true_eq] at h1 h2
  exact f64OrderKey_injective (by omega)
theorem f64TotalLe_trans {a b c : F64Bits}
    (h1 : f64TotalLe a b = true) (h2 : f64TotalLe b c = true) : f64TotalLe a c = true := by
  unfold f64TotalLe at *; simp only [decide_eq_true_eq] at *; omega
theorem f64TotalLe_total (a b : F64Bits) : f64TotalLe a b = true ∨ f64TotalLe b a = true := by
  unfold f64TotalLe; simp only [decide_eq_true_eq]; omega
theorem isFinite_zedF64Min {a b : F64Bits} (ha : isFinite a = true) (hb : isFinite b = true) :
    isFinite (zedF64Min a b) = true := by rw [zedF64Min_eq_total a b ha hb]; split <;> assumption
theorem isFinite_zedF64Max {a b : F64Bits} (ha : isFinite a = true) (hb : isFinite b = true) :
    isFinite (zedF64Max a b) = true := by rw [zedF64Max_eq_total a b ha hb]; split <;> assumption
theorem f64OrderKey_zedF64Min {a b : F64Bits} (ha : isFinite a = true) (hb : isFinite b = true) :
    f64OrderKey (zedF64Min a b) = min (f64OrderKey a) (f64OrderKey b) := by
  rw [zedF64Min_eq_total a b ha hb]; unfold f64TotalLe
  by_cases h : f64OrderKey a ≤ f64OrderKey b <;> simp [h] <;> omega
theorem f64OrderKey_zedF64Max {a b : F64Bits} (ha : isFinite a = true) (hb : isFinite b = true) :
    f64OrderKey (zedF64Max a b) = max (f64OrderKey a) (f64OrderKey b) := by
  rw [zedF64Max_eq_total a b ha hb]; unfold f64TotalLe
  by_cases h : f64OrderKey a ≤ f64OrderKey b <;> simp [h] <;> omega

/-! ## Section 5: Core Algebraic Laws of `ZED-016` `f64` Min/Max -/
theorem zedF64Min_comm {a b : F64Bits} (ha : isFinite a = true) (hb : isFinite b = true) :
    zedF64Min a b = zedF64Min b a := by
  apply f64OrderKey_injective; rw [f64OrderKey_zedF64Min ha hb, f64OrderKey_zedF64Min hb ha]; omega
theorem zedF64Max_comm {a b : F64Bits} (ha : isFinite a = true) (hb : isFinite b = true) :
    zedF64Max a b = zedF64Max b a := by
  apply f64OrderKey_injective; rw [f64OrderKey_zedF64Max ha hb, f64OrderKey_zedF64Max hb ha]; omega
theorem zedF64Min_assoc {a b c : F64Bits}
    (ha : isFinite a = true) (hb : isFinite b = true) (hc : isFinite c = true) :
    zedF64Min (zedF64Min a b) c = zedF64Min a (zedF64Min b c) := by
  apply f64OrderKey_injective
  rw [f64OrderKey_zedF64Min (isFinite_zedF64Min ha hb) hc, f64OrderKey_zedF64Min ha hb,
      f64OrderKey_zedF64Min ha (isFinite_zedF64Min hb hc), f64OrderKey_zedF64Min hb hc]; omega
theorem zedF64Max_assoc {a b c : F64Bits}
    (ha : isFinite a = true) (hb : isFinite b = true) (hc : isFinite c = true) :
    zedF64Max (zedF64Max a b) c = zedF64Max a (zedF64Max b c) := by
  apply f64OrderKey_injective
  rw [f64OrderKey_zedF64Max (isFinite_zedF64Max ha hb) hc, f64OrderKey_zedF64Max ha hb,
      f64OrderKey_zedF64Max ha (isFinite_zedF64Max hb hc), f64OrderKey_zedF64Max hb hc]; omega
theorem zedF64Min_idem {a : F64Bits} (ha : isFinite a = true) : zedF64Min a a = a := by
  apply f64OrderKey_injective; rw [f64OrderKey_zedF64Min ha ha]; omega
theorem zedF64Max_idem {a : F64Bits} (ha : isFinite a = true) : zedF64Max a a = a := by
  apply f64OrderKey_injective; rw [f64OrderKey_zedF64Max ha ha]; omega
theorem zedF64Min_max_absorb {a b : F64Bits} (ha : isFinite a = true) (hb : isFinite b = true) :
    zedF64Min a (zedF64Max a b) = a := by
  apply f64OrderKey_injective; rw [f64OrderKey_zedF64Min ha (isFinite_zedF64Max ha hb), f64OrderKey_zedF64Max ha hb]; omega
theorem zedF64Max_min_absorb {a b : F64Bits} (ha : isFinite a = true) (hb : isFinite b = true) :
    zedF64Max a (zedF64Min a b) = a := by
  apply f64OrderKey_injective; rw [f64OrderKey_zedF64Max ha (isFinite_zedF64Min ha hb), f64OrderKey_zedF64Min ha hb]; omega
theorem zedF64Min_max_distrib {a b c : F64Bits}
    (ha : isFinite a = true) (hb : isFinite b = true) (hc : isFinite c = true) :
    zedF64Min a (zedF64Max b c) = zedF64Max (zedF64Min a b) (zedF64Min a c) := by
  apply f64OrderKey_injective
  rw [f64OrderKey_zedF64Min ha (isFinite_zedF64Max hb hc), f64OrderKey_zedF64Max hb hc,
      f64OrderKey_zedF64Max (isFinite_zedF64Min ha hb) (isFinite_zedF64Min ha hc),
      f64OrderKey_zedF64Min ha hb, f64OrderKey_zedF64Min ha hc]; omega
theorem zedF64Max_min_distrib {a b c : F64Bits}
    (ha : isFinite a = true) (hb : isFinite b = true) (hc : isFinite c = true) :
    zedF64Max a (zedF64Min b c) = zedF64Min (zedF64Max a b) (zedF64Max a c) := by
  apply f64OrderKey_injective
  rw [f64OrderKey_zedF64Max ha (isFinite_zedF64Min hb hc), f64OrderKey_zedF64Min hb hc,
      f64OrderKey_zedF64Min (isFinite_zedF64Max ha hb) (isFinite_zedF64Max ha hc),
      f64OrderKey_zedF64Max ha hb, f64OrderKey_zedF64Max ha hc]; omega

/-! ## Section 6: Negation Duality, Finite Bounds & Parallel Fold Equivalence -/
theorem f64Neg_zedF64Min {a b : F64Bits} (ha : isFinite a = true) (hb : isFinite b = true) :
    f64Neg (zedF64Min a b) = zedF64Max (f64Neg a) (f64Neg b) := by
  apply f64OrderKey_injective
  rw [f64OrderKey_neg, f64OrderKey_zedF64Min ha hb,
      f64OrderKey_zedF64Max (by rwa [isFinite_f64Neg]) (by rwa [isFinite_f64Neg]),
      f64OrderKey_neg, f64OrderKey_neg]; omega
theorem f64Neg_zedF64Max {a b : F64Bits} (ha : isFinite a = true) (hb : isFinite b = true) :
    f64Neg (zedF64Max a b) = zedF64Min (f64Neg a) (f64Neg b) := by
  apply f64OrderKey_injective
  rw [f64OrderKey_neg, f64OrderKey_zedF64Max ha hb,
      f64OrderKey_zedF64Min (by rwa [isFinite_f64Neg]) (by rwa [isFinite_f64Neg]),
      f64OrderKey_neg, f64OrderKey_neg]; omega
theorem isFinite_bounds_key {a : F64Bits} (ha : isFinite a = true) :
    f64OrderKey MIN_FINITE ≤ f64OrderKey a ∧ f64OrderKey a ≤ f64OrderKey MAX_FINITE := by
  have he : expBits a < EXP_MASK := by unfold isFinite at ha; simpa using ha
  have hm := mantBits_lt_mant_pow a; have hda := magBits_decomp a
  have hmag : magBits a ≤ magBits MAX_FINITE := by
    have hmax : magBits MAX_FINITE = 2046 * MANT_POW + (MANT_POW - 1) := by decide
    have hmul : expBits a * MANT_POW ≤ 2046 * MANT_POW :=
      Nat.mul_le_mul_right _ (by unfold EXP_MASK at he; omega)
    omega
  have hmin : f64OrderKey MIN_FINITE = -(magBits MAX_FINITE : Int) - 1 := by decide
  have hmaxk : f64OrderKey MAX_FINITE = (magBits MAX_FINITE : Int) := by decide
  rw [hmin, hmaxk]; unfold f64OrderKey; split <;> omega
theorem zedF64Min_max_finite_id {a : F64Bits} (ha : isFinite a = true) :
    zedF64Min a MAX_FINITE = a := by
  have hmax : isFinite MAX_FINITE = true := by decide
  have hb := (isFinite_bounds_key ha).2
  apply f64OrderKey_injective; rw [f64OrderKey_zedF64Min ha hmax]; omega
theorem zedF64Max_min_finite_id {a : F64Bits} (ha : isFinite a = true) :
    zedF64Max a MIN_FINITE = a := by
  have hmin : isFinite MIN_FINITE = true := by decide
  have hb := (isFinite_bounds_key ha).1
  apply f64OrderKey_injective; rw [f64OrderKey_zedF64Max ha hmin]; omega

structure FiniteF64 where
  bits : F64Bits
  finite : isFinite bits = true
def FiniteF64.min (a b : FiniteF64) : FiniteF64 :=
  ⟨zedF64Min a.bits b.bits, isFinite_zedF64Min a.finite b.finite⟩
def FiniteF64.max (a b : FiniteF64) : FiniteF64 :=
  ⟨zedF64Max a.bits b.bits, isFinite_zedF64Max a.finite b.finite⟩
def FiniteF64.maxFinite : FiniteF64 := ⟨MAX_FINITE, by decide⟩
theorem FiniteF64.ext {a b : FiniteF64} (h : a.bits = b.bits) : a = b := by
  cases a; cases b; cases h; rfl
theorem FiniteF64.min_assoc (a b c : FiniteF64) : (a.min b).min c = a.min (b.min c) :=
  FiniteF64.ext (zedF64Min_assoc a.finite b.finite c.finite)
theorem FiniteF64.max_assoc (a b c : FiniteF64) : (a.max b).max c = a.max (b.max c) :=
  FiniteF64.ext (zedF64Max_assoc a.finite b.finite c.finite)

/-- Parallel chunked fold equivalence for `zedF64Min` (`reduce_par_lower.zed` soundness). -/
theorem foldl_min_append (xs ys : List FiniteF64) (init : FiniteF64) :
    (xs ++ ys).foldl FiniteF64.min init =
      (xs.foldl FiniteF64.min init).min (ys.foldl FiniteF64.min FiniteF64.maxFinite) := by
  have hshift : ∀ (zs : List FiniteF64) (a b : FiniteF64),
      zs.foldl FiniteF64.min (a.min b) = a.min (zs.foldl FiniteF64.min b) := by
    intro zs; induction zs with
    | nil => intro a b; rfl
    | cons z zs ihz =>
      intro a b; simp only [List.foldl_cons, FiniteF64.min_assoc]; exact ihz a (b.min z)
  cases ys with
  | nil =>
    simp only [List.append_nil, List.foldl_nil]
    exact (FiniteF64.ext (zedF64Min_max_finite_id (xs.foldl FiniteF64.min init).finite)).symm
  | cons y ys =>
    simp only [List.foldl_append, List.foldl_cons]
    rw [hshift ys (xs.foldl FiniteF64.min init) y]
    have hmaxy : FiniteF64.maxFinite.min y = y :=
      FiniteF64.ext (by
        change zedF64Min MAX_FINITE y.bits = y.bits
        rw [zedF64Min_comm (by decide) y.finite]; exact zedF64Min_max_finite_id y.finite)
    rw [hmaxy]

/-! ## Section 7: Negative-Control Counterexamples -/
def naiveF64Min (a b : F64Bits) : F64Bits := if scaledVal a ≤ scaledVal b then a else b
theorem counterexample_naive_signed_zero_not_comm :
    naiveF64Min POS_ZERO NEG_ZERO ≠ naiveF64Min NEG_ZERO POS_ZERO := by decide
theorem zedF64_signed_zero_comm_verified :
    zedF64Min POS_ZERO NEG_ZERO = NEG_ZERO ∧ zedF64Min NEG_ZERO POS_ZERO = NEG_ZERO ∧
    zedF64Max POS_ZERO NEG_ZERO = POS_ZERO ∧ zedF64Max NEG_ZERO POS_ZERO = POS_ZERO := by decide
theorem counterexample_nan_breaks_comm_and_absorb :
    zedF64Min QNAN_1 QNAN_2 ≠ zedF64Min QNAN_2 QNAN_1 ∧
    zedF64Min POS_ZERO (zedF64Max POS_ZERO QNAN_1) ≠ POS_ZERO := by decide

end ZedVerify.F64MinMaxTotalOrder
