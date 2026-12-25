/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proof:
  IEEE-754 `f64` Canonical NaN Normalization (`+0x7ff8000000000000`, Audit S19),
  `copysign` Sign-Bit Safety, and Cross-ISA (`x86-64` / `ARM64`) `totalOrder` Soundness

  Mirrors:
    - `zed/selfhost/num/float.zed` (`CANON_F64_NAN_BITS`, `canon_f64_from_bits`, `canon_f64_total_order_key`, `canon_f64_cmp`)
    - `zed/backend/x64_full/tests/audit_s17_s18_s19_spill_crypto_nan_rtg_tests.zed` (Audit S19)
    - `zed/selfhost/check/approx/oracle.zed` (`total_order_key_f64`)
  Scope: Formalizes IEEE-754 binary64 bit patterns, canonical NaN normalization to
  `+0x7ff8000000000000`, `copysign(1.0, canonicalizeNaN x)` non-negativity for all NaNs,
  and total-order soundness (reflexive, antisymmetric, transitive, total, `+Inf < canonNaN`,
  and x86-64 / ARM64 cross-ISA equivalence).
  Standalone (zero imports beyond Lean 4 `Init`), zero-trust checked with:
    lean --trust=0 -DwarningAsError=true verify/lean/CanonicalNanTotalOrderSound.lean
-/

namespace ZedVerify.CanonicalNanTotalOrderSound

/-! ## Part 1: IEEE-754 `f64` Bit-Pattern Model & Constants -/

/-- Canonical positive quiet NaN bit pattern for IEEE-754 `f64` (`+0x7ff8000000000000`). -/
def CANON_F64_NAN_BITS : UInt64 := 0x7ff8000000000000

/-- IEEE-754 `f64` positive infinity (`+Inf`, `0x7ff0000000000000`). -/
def F64_POS_INF_BITS : UInt64 := 0x7ff0000000000000

/-- IEEE-754 `f64` negative infinity (`-Inf`, `0xfff0000000000000`). -/
def F64_NEG_INF_BITS : UInt64 := 0xfff0000000000000

/-- IEEE-754 `f64` positive zero (`+0.0`, `0x0000000000000000`). -/
def F64_POS_ZERO_BITS : UInt64 := 0x0000000000000000

/-- IEEE-754 `f64` negative zero (`-0.0`, `0x8000000000000000`). -/
def F64_NEG_ZERO_BITS : UInt64 := 0x8000000000000000

/-- IEEE-754 `f64` `+1.0` (`0x3ff0000000000000`). -/
def F64_POS_ONE_BITS : UInt64 := 0x3ff0000000000000

/-- IEEE-754 `f64` `-1.0` (`0xbff0000000000000`). -/
def F64_NEG_ONE_BITS : UInt64 := 0xbff0000000000000

/-- x86-64 default indefinite quiet NaN (`-qNaN`, `0xfff8000000000000`, sign bit = 1). -/
def X86_64_DEFAULT_NAN_BITS : UInt64 := 0xfff8000000000000

/-- ARM64 default quiet NaN (`+qNaN`, `0x7ff8000000000000`, sign bit = 0). -/
def ARM64_DEFAULT_NAN_BITS : UInt64 := 0x7ff8000000000000

/-- Sign bit mask (`2^63`, `0x8000000000000000`). -/
def F64_SIGN_MASK : UInt64 := 0x8000000000000000

/-- Magnitude mask (`2^63 - 1`, `0x7fffffffffffffff`). -/
def F64_ABS_MASK : UInt64 := 0x7fffffffffffffff

/-- Full 64-bit mask (`2^64 - 1`, `0xffffffffffffffff`). -/
def F64_ALL_MASK : UInt64 := 0xffffffffffffffff

/-- 11-bit exponent mask (`0x7ff = 2047`). -/
def F64_EXP_MAX : Nat := 0x7ff

/-- 2^52 (fraction field modulus). -/
def F64_FRAC_MOD : Nat := 4503599627370496

/-- 2^63 (sign bit position). -/
def F64_SIGN_POW : Nat := 9223372036854775808

/-- 2^64 (total 64-bit modulus). -/
def F64_BITS_MOD : Nat := 18446744073709551616

/-- Sign bit of an IEEE-754 `f64` bit pattern (`false` = 0 / non-negative, `true` = 1 / negative). -/
def signBit (x : UInt64) : Bool :=
  decide (x.toNat ≥ F64_SIGN_POW)

/-- Lower 63-bit magnitude field (`bits & 0x7fffffffffffffff`). -/
def absBits (x : UInt64) : Nat :=
  x.toNat % F64_SIGN_POW

/-- 11-bit biased exponent field (`(bits >> 52) & 0x7ff`). -/
def expBits (x : UInt64) : Nat :=
  (x.toNat / F64_FRAC_MOD) % 2048

/-- 52-bit fraction / NaN payload field (`bits & 0xfffffffffffff`). -/
def fracBits (x : UInt64) : Nat :=
  x.toNat % F64_FRAC_MOD

/-- Constructs an IEEE-754 `f64` bit pattern from `(sign, exp, frac)`. -/
def mkF64Bits (sign : Bool) (exp : Nat) (frac : Nat) : UInt64 :=
  UInt64.ofNat ((if sign then F64_SIGN_POW else 0) + (exp % 2048) * F64_FRAC_MOD + (frac % F64_FRAC_MOD))

/-- IEEE-754 `f64` NaN predicate: exponent is all-ones (`0x7ff`) and payload is non-zero.
    Equivalently (as proven below), `absBits x > F64_POS_INF_BITS.toNat`. -/
def isNaN (x : UInt64) : Bool :=
  decide (absBits x > F64_POS_INF_BITS.toNat)

/-- Structural IEEE-754 NaN predicate directly in terms of exponent and fraction fields. -/
def isNaNFields (x : UInt64) : Bool :=
  decide (expBits x = F64_EXP_MAX ∧ fracBits x ≠ 0)

theorem uint64_toNat_lt (x : UInt64) : x.toNat < F64_BITS_MOD := by
  simpa [F64_BITS_MOD] using x.toBitVec.isLt

/-- Exact decomposition of any 64-bit IEEE-754 pattern into `signBit`, `expBits`, and `fracBits`. -/
theorem f64_bits_decomp (x : UInt64) :
    x.toNat = (if signBit x then F64_SIGN_POW else 0) + expBits x * F64_FRAC_MOD + fracBits x := by
  have hlt := uint64_toNat_lt x
  simp only [signBit, expBits, fracBits, F64_SIGN_POW, F64_FRAC_MOD, F64_BITS_MOD] at hlt ⊢
  by_cases h : x.toNat ≥ 9223372036854775808 <;> simp [h] <;> omega

/-- Exact decomposition of `x.toNat` into `signBit` and `absBits`. -/
theorem f64_sign_abs_decomp (x : UInt64) :
    x.toNat = (if signBit x then F64_SIGN_POW else 0) + absBits x := by
  have hlt := uint64_toNat_lt x
  simp only [signBit, absBits, F64_SIGN_POW, F64_BITS_MOD] at hlt ⊢
  by_cases h : x.toNat ≥ 9223372036854775808 <;> simp [h] <;> omega

/-- `absBits x` equals `expBits x * 2^52 + fracBits x`. -/
theorem absBits_eq_exp_frac (x : UInt64) :
    absBits x = expBits x * F64_FRAC_MOD + fracBits x := by
  have hlt := uint64_toNat_lt x
  simp only [absBits, expBits, fracBits, F64_SIGN_POW, F64_FRAC_MOD, F64_BITS_MOD] at hlt ⊢
  omega

/-- The fast magnitude comparison `absBits x > 0x7ff0000000000000` (used in `canon_f64_from_bits`)
    is exact and equivalent to `expBits x = 0x7ff ∧ fracBits x ≠ 0`. -/
theorem isNaN_iff_fields (x : UInt64) :
    isNaN x = true ↔ expBits x = F64_EXP_MAX ∧ fracBits x ≠ 0 := by
  have hlt := uint64_toNat_lt x
  have hpos : F64_POS_INF_BITS.toNat = 9218868437227405312 := by decide
  simp only [isNaN, absBits, expBits, fracBits, F64_EXP_MAX, F64_SIGN_POW, F64_FRAC_MOD,
    F64_BITS_MOD, hpos, decide_eq_true_eq] at hlt ⊢
  omega

theorem isNaN_eq_isNaNFields (x : UInt64) : isNaN x = isNaNFields x := by
  cases h : isNaN x with
  | true =>
    have hf := (isNaN_iff_fields x).mp h
    simp [isNaNFields, hf]
  | false =>
    have hf : ¬(expBits x = F64_EXP_MAX ∧ fracBits x ≠ 0) := by
      intro hcontra
      have ht := (isNaN_iff_fields x).mpr hcontra
      rw [h] at ht
      cases ht
    simp [isNaNFields, hf]

/-- Field extraction round-trips for `mkF64Bits`. -/
theorem mkF64Bits_fields (s : Bool) (e f : Nat) (he : e < 2048) (hf : f < F64_FRAC_MOD) :
    signBit (mkF64Bits s e f) = s ∧
    expBits (mkF64Bits s e f) = e ∧
    fracBits (mkF64Bits s e f) = f := by
  have hval : (mkF64Bits s e f).toNat = (if s then F64_SIGN_POW else 0) + e * F64_FRAC_MOD + f := by
    simp only [mkF64Bits, F64_SIGN_POW, F64_FRAC_MOD] at he hf ⊢
    rw [Nat.mod_eq_of_lt he, Nat.mod_eq_of_lt hf]
    cases s <;> simp <;> omega
  refine ⟨?_, ?_, ?_⟩
  · simp only [signBit, hval, F64_SIGN_POW, F64_FRAC_MOD] at he hf ⊢
    cases s <;> simp <;> omega
  · simp only [expBits, hval, F64_SIGN_POW, F64_FRAC_MOD] at he hf ⊢
    cases s <;> simp <;> omega
  · simp only [fracBits, hval, F64_SIGN_POW, F64_FRAC_MOD] at he hf ⊢
    cases s <;> simp <;> omega

/-! ## Part 2: Canonical NaN Normalization (`canonicalizeNaN`, Audit S19) -/

/-- Canonical NaN normalization: maps every IEEE-754 `f64` NaN bit pattern (either sign bit,
    any non-zero 52-bit payload) to `+0x7ff8000000000000`, leaving all non-NaN patterns unchanged. -/
def canonicalizeNaN (x : UInt64) : UInt64 :=
  if isNaN x then CANON_F64_NAN_BITS else x

/-- Canonical predicate: a bit pattern is canonical iff whenever it is NaN, it equals
    `CANON_F64_NAN_BITS` (`+0x7ff8000000000000`). -/
def isCanonical (x : UInt64) : Prop :=
  isNaN x = true → x = CANON_F64_NAN_BITS

/-- Subtype of canonicalized IEEE-754 `f64` bit patterns (mirroring `CanonF64` in `float.zed`). -/
abbrev CanonF64 := { x : UInt64 // isCanonical x }

theorem canon_nan_is_nan : isNaN CANON_F64_NAN_BITS = true := by decide

theorem canon_nan_sign_zero : signBit CANON_F64_NAN_BITS = false := by decide

theorem canon_nan_exp : expBits CANON_F64_NAN_BITS = F64_EXP_MAX := by decide

theorem canon_nan_frac : fracBits CANON_F64_NAN_BITS = 0x8000000000000 := by decide

/-- Theorem 1 (Audit S19 — Universal NaN Collapse & Sign Bit 0):
    Every IEEE-754 `f64` NaN bit pattern — whether `sign = false` (0) or `sign = true` (1),
    and for any non-zero 52-bit payload `1 ≤ payload < 2^52` — maps under `canonicalizeNaN`
    to the single canonical bit pattern `+0x7ff8000000000000` with sign bit 0. -/
theorem canonicalizeNaN_all_nans (s : Bool) (payload : Nat)
    (hpos : payload ≠ 0) (hlt : payload < F64_FRAC_MOD) :
    let x := mkF64Bits s F64_EXP_MAX payload
    isNaN x = true ∧
    canonicalizeNaN x = CANON_F64_NAN_BITS ∧
    signBit (canonicalizeNaN x) = false ∧
    expBits (canonicalizeNaN x) = F64_EXP_MAX ∧
    fracBits (canonicalizeNaN x) = 0x8000000000000 := by
  intro x
  have hfields := mkF64Bits_fields s F64_EXP_MAX payload (by decide) hlt
  have hnan : isNaN x = true := (isNaN_iff_fields x).mpr ⟨hfields.2.1, by rw [hfields.2.2]; exact hpos⟩
  have hcan : canonicalizeNaN x = CANON_F64_NAN_BITS := by simp [canonicalizeNaN, hnan]
  refine ⟨hnan, hcan, ?_, ?_, ?_⟩
  · rw [hcan]; exact canon_nan_sign_zero
  · rw [hcan]; exact canon_nan_exp
  · rw [hcan]; exact canon_nan_frac

/-- Any two NaN bit patterns normalize to the exact same canonical bit pattern with sign bit 0. -/
theorem canonicalizeNaN_unique_for_nans (x y : UInt64)
    (hx : isNaN x = true) (hy : isNaN y = true) :
    canonicalizeNaN x = CANON_F64_NAN_BITS ∧
    canonicalizeNaN x = canonicalizeNaN y ∧
    signBit (canonicalizeNaN x) = false := by
  simp [canonicalizeNaN, hx, hy, canon_nan_sign_zero]

/-- Non-NaN IEEE-754 `f64` bit patterns (`±Inf`, `±0.0`, subnormals, normals) are preserved bit-for-bit. -/
theorem canonicalizeNaN_preserves_non_nan (x : UInt64) (h : isNaN x = false) :
    canonicalizeNaN x = x := by
  simp [canonicalizeNaN, h]

/-- `canonicalizeNaN` always produces a canonical bit pattern and is idempotent. -/
theorem canonicalizeNaN_isCanonical_and_idempotent (x : UInt64) :
    isCanonical (canonicalizeNaN x) ∧
    canonicalizeNaN (canonicalizeNaN x) = canonicalizeNaN x := by
  cases h : isNaN x with
  | true =>
    refine ⟨?_, ?_⟩
    · intro _; simp [canonicalizeNaN, h]
    · simp [canonicalizeNaN, h, canon_nan_is_nan]
  | false =>
    refine ⟨?_, ?_⟩
    · intro hnan
      simp [canonicalizeNaN, h] at hnan
    · simp [canonicalizeNaN, h]

/-- Lift any raw `UInt64` bit pattern into `CanonF64`. -/
def toCanonF64 (x : UInt64) : CanonF64 :=
  ⟨canonicalizeNaN x, (canonicalizeNaN_isCanonical_and_idempotent x).1⟩

/-! ## Part 3: `copysign` Sign-Bit Safety for Canonical NaN (Audit S19) -/

/-- IEEE-754 bit-level `copysign(mag, sgn)`: combines magnitude bits of `mag` with sign bit of `sgn`. -/
def copysignRaw (mag sgn : UInt64) : UInt64 :=
  UInt64.ofNat ((if signBit sgn then F64_SIGN_POW else 0) + absBits mag)

/-- Canonicalized `copysign`: normalizes NaNs on inputs and output per Audit S19. -/
def copysignCanon (mag sgn : UInt64) : UInt64 :=
  canonicalizeNaN (copysignRaw (canonicalizeNaN mag) (canonicalizeNaN sgn))

/-- Predicate: `x` has negative sign bit (`signBit x = true`). -/
def isNegativeBits (x : UInt64) : Bool :=
  signBit x

theorem copysignRaw_sign_and_abs (mag sgn : UInt64) :
    signBit (copysignRaw mag sgn) = signBit sgn ∧
    absBits (copysignRaw mag sgn) = absBits mag := by
  have hlt_m := uint64_toNat_lt mag
  have hval : (copysignRaw mag sgn).toNat = (if signBit sgn then F64_SIGN_POW else 0) + absBits mag := by
    simp only [copysignRaw, absBits, F64_SIGN_POW, F64_BITS_MOD] at hlt_m ⊢
    cases signBit sgn <;> simp <;> omega
  refine ⟨?_, ?_⟩
  · cases hs : signBit sgn
    · simp only [signBit]
      rw [hval, hs]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, absBits, F64_SIGN_POW,
        decide_eq_false_iff_not, Nat.not_le]
      omega
    · simp only [signBit]
      rw [hval, hs]
      simp only [↓reduceIte, absBits, F64_SIGN_POW, decide_eq_true_eq]
      omega
  · cases hs : signBit sgn
    · simp only [absBits, hval, hs, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, F64_SIGN_POW]
      omega
    · simp only [absBits, hval, hs, ↓reduceIte, F64_SIGN_POW]
      omega

/-- Theorem 2 (Audit S19 — `copysign(1.0, canonicalizeNaN x)` is never negative for NaN):
    For every NaN `x` (including negative NaNs like x86-64 `0xfff8000000000000`),
    `copysignRaw(1.0, canonicalizeNaN x)` equals `+1.0` (`0x3ff0000000000000`), has sign bit `false`
    (never negative), and `copysignCanon(1.0, x)` likewise equals `+1.0` with sign bit `false`. -/
theorem copysign_one_canonical_nan_never_negative (x : UInt64) (hx : isNaN x = true) :
    copysignRaw F64_POS_ONE_BITS (canonicalizeNaN x) = F64_POS_ONE_BITS ∧
    isNegativeBits (copysignRaw F64_POS_ONE_BITS (canonicalizeNaN x)) = false ∧
    copysignCanon F64_POS_ONE_BITS x = F64_POS_ONE_BITS ∧
    isNegativeBits (copysignCanon F64_POS_ONE_BITS x) = false := by
  have hcan : canonicalizeNaN x = CANON_F64_NAN_BITS := by simp [canonicalizeNaN, hx]
  have hraw : copysignRaw F64_POS_ONE_BITS CANON_F64_NAN_BITS = F64_POS_ONE_BITS := by decide
  have hone_not_nan : isNaN F64_POS_ONE_BITS = false := by decide
  have hone_nonneg : isNegativeBits F64_POS_ONE_BITS = false := by decide
  have hcc : copysignCanon F64_POS_ONE_BITS x = F64_POS_ONE_BITS := by
    unfold copysignCanon
    rw [hcan, canonicalizeNaN_preserves_non_nan _ hone_not_nan, hraw,
      canonicalizeNaN_preserves_non_nan _ hone_not_nan]
  refine ⟨?_, ?_, hcc, ?_⟩
  · rw [hcan]; exact hraw
  · rw [hcan, hraw]; exact hone_nonneg
  · rw [hcc]; exact hone_nonneg

/-- General `copysign` non-negativity: for ANY magnitude `mag` and ANY NaN `x`,
    `copysignRaw mag (canonicalizeNaN x)` has sign bit 0 (never negative). -/
theorem copysign_any_canonical_nan_sign_zero (mag x : UInt64) (hx : isNaN x = true) :
    isNegativeBits (copysignRaw mag (canonicalizeNaN x)) = false ∧
    absBits (copysignRaw mag (canonicalizeNaN x)) = absBits mag := by
  have hcan : canonicalizeNaN x = CANON_F64_NAN_BITS := by simp [canonicalizeNaN, hx]
  have hpair := copysignRaw_sign_and_abs mag (canonicalizeNaN x)
  refine ⟨?_, hpair.2⟩
  unfold isNegativeBits
  rw [hpair.1, hcan, canon_nan_sign_zero]

/-- `copysignCanon` still preserves the negative sign of `-0.0` (`copysign(1.0, -0.0) = -1.0`)
    and canonicalizes a NaN magnitude (`copysign(NaN, -1.0) = +0x7ff8000000000000`). -/
theorem copysign_neg_zero_and_nan_mag :
    copysignCanon F64_POS_ONE_BITS F64_NEG_ZERO_BITS = F64_NEG_ONE_BITS ∧
    isNegativeBits (copysignCanon F64_POS_ONE_BITS F64_NEG_ZERO_BITS) = true ∧
    copysignCanon X86_64_DEFAULT_NAN_BITS F64_NEG_ONE_BITS = CANON_F64_NAN_BITS := by
  decide

/-- Negative control (Audit S19 root cause): WITHOUT `canonicalizeNaN`, x86-64's default
    indefinite NaN (`0xfff8000000000000`) makes `copysignRaw(1.0, x)` equal `-1.0` (negative),
    diverging from ARM64's default NaN (`0x7ff8000000000000`) which yields `+1.0`. -/
theorem neg_control_uncanonical_x86_nan_diverges_from_arm64 :
    copysignRaw F64_POS_ONE_BITS X86_64_DEFAULT_NAN_BITS = F64_NEG_ONE_BITS ∧
    copysignRaw F64_POS_ONE_BITS ARM64_DEFAULT_NAN_BITS = F64_POS_ONE_BITS ∧
    copysignRaw F64_POS_ONE_BITS X86_64_DEFAULT_NAN_BITS ≠
      copysignRaw F64_POS_ONE_BITS ARM64_DEFAULT_NAN_BITS := by
  decide

/-! ## Part 4: IEEE-754 `totalOrder` over Canonicalized `f64` & Cross-ISA Soundness -/

/-- Monotonic 64-bit unsigned IEEE-754 `totalOrder` key, mirroring `canon_f64_total_order_key`
    in `zed/selfhost/num/float.zed`:
    - Negative patterns (`signBit = true`, `2^63 ≤ bits < 2^64`): `(2^64 - 1) - bits` (in `[0, 2^63 - 1]`)
    - Non-negative patterns (`signBit = false`, `0 ≤ bits < 2^63`): `bits + 2^63` (in `[2^63, 2^64 - 1]`). -/
def totalOrderKey (x : UInt64) : Nat :=
  if signBit x then (F64_BITS_MOD - 1) - x.toNat else x.toNat + F64_SIGN_POW

/-- Exact `totalOrder` weak relation (`≤`) on canonicalized `f64` values. -/
def totalOrderLE (a b : CanonF64) : Prop :=
  totalOrderKey a.val ≤ totalOrderKey b.val

/-- Exact `totalOrder` strict relation (`<`) on canonicalized `f64` values. -/
def totalOrderLT (a b : CanonF64) : Prop :=
  totalOrderKey a.val < totalOrderKey b.val

/-- Three-way `Ordering` comparator induced by `totalOrderKey` (mirroring `canon_f64_cmp`). -/
def totalOrderCmp (a b : CanonF64) : Ordering :=
  compare (totalOrderKey a.val) (totalOrderKey b.val)

/-- Canonical `f64` landmarks. -/
def canonNegInf  : CanonF64 := toCanonF64 F64_NEG_INF_BITS
def canonNegOne  : CanonF64 := toCanonF64 F64_NEG_ONE_BITS
def canonNegZero : CanonF64 := toCanonF64 F64_NEG_ZERO_BITS
def canonPosZero : CanonF64 := toCanonF64 F64_POS_ZERO_BITS
def canonPosOne  : CanonF64 := toCanonF64 F64_POS_ONE_BITS
def canonPosInf  : CanonF64 := toCanonF64 F64_POS_INF_BITS
def canonNaN     : CanonF64 := toCanonF64 CANON_F64_NAN_BITS

/-- `totalOrderKey` is strictly within `[0, 2^64)` and partitions negatives below `2^63`
    and non-negatives at or above `2^63`. -/
theorem totalOrderKey_bounds (x : UInt64) :
    (signBit x = true → totalOrderKey x < F64_SIGN_POW) ∧
    (signBit x = false → F64_SIGN_POW ≤ totalOrderKey x ∧ totalOrderKey x < F64_BITS_MOD) := by
  have hlt := uint64_toNat_lt x
  refine ⟨?_, ?_⟩
  · intro hs
    simp only [totalOrderKey, hs, ↓reduceIte]
    simp only [signBit, decide_eq_true_eq] at hs
    simp only [F64_SIGN_POW, F64_BITS_MOD] at hlt hs ⊢
    omega
  · intro hs
    simp only [totalOrderKey, hs, Bool.false_eq_true, ↓reduceIte]
    simp only [signBit, decide_eq_false_iff_not, Nat.not_le] at hs
    simp only [F64_SIGN_POW, F64_BITS_MOD] at hlt hs ⊢
    omega

/-- `totalOrderKey` is injective on all `UInt64` bit patterns. -/
theorem totalOrderKey_injective (x y : UInt64) (h : totalOrderKey x = totalOrderKey y) :
    x = y := by
  have hxlt := uint64_toNat_lt x
  have hylt := uint64_toNat_lt y
  have hnat : x.toNat = y.toNat := by
    cases hsx : signBit x <;> cases hsy : signBit y
    · simp only [totalOrderKey, hsx, hsy, Bool.false_eq_true, ↓reduceIte] at h
      omega
    · have h1 := (totalOrderKey_bounds x).2 hsx
      have h2 := (totalOrderKey_bounds y).1 hsy
      omega
    · have h1 := (totalOrderKey_bounds x).1 hsx
      have h2 := (totalOrderKey_bounds y).2 hsy
      omega
    · simp only [totalOrderKey, hsx, hsy, ↓reduceIte] at h
      simp only [F64_BITS_MOD] at hxlt hylt h
      omega
  cases x
  cases y
  congr
  exact BitVec.eq_of_toNat_eq hnat

/-- Theorem 3a (`totalOrder` Reflexivity): `∀ a, totalOrderLE a a`. -/
theorem totalOrder_refl (a : CanonF64) : totalOrderLE a a :=
  Nat.le_refl _

/-- Theorem 3b (`totalOrder` Antisymmetry): `totalOrderLE a b → totalOrderLE b a → a = b`. -/
theorem totalOrder_antisymm (a b : CanonF64)
    (hab : totalOrderLE a b) (hba : totalOrderLE b a) : a = b := by
  have hkey : totalOrderKey a.val = totalOrderKey b.val := Nat.le_antisymm hab hba
  exact Subtype.ext (totalOrderKey_injective a.val b.val hkey)

/-- Theorem 3c (`totalOrder` Transitivity): `totalOrderLE a b → totalOrderLE b c → totalOrderLE a c`. -/
theorem totalOrder_trans (a b c : CanonF64)
    (hab : totalOrderLE a b) (hbc : totalOrderLE b c) : totalOrderLE a c :=
  Nat.le_trans hab hbc

/-- Theorem 3d (`totalOrder` Totality): `∀ a b, totalOrderLE a b ∨ totalOrderLE b a`. -/
theorem totalOrder_total (a b : CanonF64) : totalOrderLE a b ∨ totalOrderLE b a :=
  Nat.le_total (totalOrderKey a.val) (totalOrderKey b.val)

/-- Strict trichotomy of `totalOrder` over `CanonF64`. -/
theorem totalOrder_trichotomy (a b : CanonF64) :
    totalOrderLT a b ∨ a = b ∨ totalOrderLT b a := by
  rcases Nat.lt_trichotomy (totalOrderKey a.val) (totalOrderKey b.val) with hlt | heq | hgt
  · exact Or.inl hlt
  · exact Or.inr (Or.inl (Subtype.ext (totalOrderKey_injective a.val b.val heq)))
  · exact Or.inr (Or.inr hgt)

/-- Theorem 3e (`+Inf < canonical NaN` and canonical NaN is the unique strict maximum of `CanonF64`):
    Canonical NaN (`+0x7ff8000000000000`) is strictly greater than `+Inf` (`0x7ff0000000000000`),
    and in fact strictly greater than every non-NaN canonical `f64` value. -/
theorem totalOrder_posInf_lt_canonNaN :
    totalOrderLT canonPosInf canonNaN := by
  unfold totalOrderLT
  decide

theorem totalOrder_all_nonNaN_lt_canonNaN (a : CanonF64) (h : isNaN a.val = false) :
    totalOrderLT a canonNaN := by
  have hcanon : canonNaN.val = CANON_F64_NAN_BITS := by decide
  have hnanKey : totalOrderKey CANON_F64_NAN_BITS = 18444492273895866368 := by decide
  have hposInf : F64_POS_INF_BITS.toNat = 9218868437227405312 := by decide
  have hlt := uint64_toNat_lt a.val
  have habs : absBits a.val ≤ F64_POS_INF_BITS.toNat := by
    simp only [isNaN, decide_eq_false_iff_not, Nat.not_lt] at h
    exact h
  unfold totalOrderLT
  rw [hcanon, hnanKey]
  cases hs : signBit a.val with
  | true =>
    have hb := (totalOrderKey_bounds a.val).1 hs
    simp only [F64_SIGN_POW] at hb
    omega
  | false =>
    have hdecomp := f64_sign_abs_decomp a.val
    simp only [hs, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hdecomp
    simp only [totalOrderKey, hs, Bool.false_eq_true, ↓reduceIte, F64_SIGN_POW]
    omega

/-- Full IEEE-754 landmark chain: `-Inf < -1.0 < -0.0 < +0.0 < +1.0 < +Inf < canonNaN`. -/
theorem totalOrder_landmark_chain :
    totalOrderLT canonNegInf canonNegOne ∧
    totalOrderLT canonNegOne canonNegZero ∧
    totalOrderLT canonNegZero canonPosZero ∧
    totalOrderLT canonPosZero canonPosOne ∧
    totalOrderLT canonPosOne canonPosInf ∧
    totalOrderLT canonPosInf canonNaN := by
  unfold totalOrderLT
  decide

/-! ## Part 5: Cross-ISA Equivalence (`x86-64` vs `ARM64`) -/

/-- Target CPU architecture for cross-ISA determinism verification. -/
inductive TargetArch where
  | x86_64
  | arm64
  deriving Repr, DecidableEq

/-- Hardware-produced default NaN bit pattern before canonicalization:
    - `x86-64`: `0xfff8000000000000` (negative indefinite quiet NaN, sign bit 1)
    - `ARM64`:  `0x7ff8000000000000` (positive default quiet NaN, sign bit 0). -/
def hwDefaultNaN : TargetArch → UInt64
  | .x86_64 => X86_64_DEFAULT_NAN_BITS
  | .arm64  => ARM64_DEFAULT_NAN_BITS

/-- Semantic equivalence of two raw IEEE-754 bit patterns across architectures:
    either both are NaNs (possibly with different signs/payloads) or they are bit-identical non-NaNs. -/
def ieeeBitEquiv (x y : UInt64) : Prop :=
  (isNaN x = true ∧ isNaN y = true) ∨ (isNaN x = false ∧ x = y)

/-- Theorem 4 (Cross-ISA Determinism — Identical on x86-64 and ARM64):
    1. Hardware default NaNs on `x86_64` and `arm64` normalize to the exact same `CanonF64`,
       yield identical `copysign(1.0, canonicalizeNaN _) = +1.0`, and have identical `totalOrderKey`
       strictly above `+Inf`.
    2. For ANY pair of semantically equivalent inputs `(x1, x2)` and `(y1, y2)` across architectures
       (e.g., arbitrary x86-64 vs ARM64 NaN payloads/signs), `toCanonF64`, `totalOrderKey`, and
       `totalOrderCmp` are bit-for-bit identical. -/
theorem cross_isa_default_nan_identical :
    toCanonF64 (hwDefaultNaN .x86_64) = toCanonF64 (hwDefaultNaN .arm64) ∧
    copysignRaw F64_POS_ONE_BITS (canonicalizeNaN (hwDefaultNaN .x86_64)) =
      copysignRaw F64_POS_ONE_BITS (canonicalizeNaN (hwDefaultNaN .arm64)) ∧
    totalOrderKey (canonicalizeNaN (hwDefaultNaN .x86_64)) =
      totalOrderKey (canonicalizeNaN (hwDefaultNaN .arm64)) ∧
    totalOrderLT canonPosInf (toCanonF64 (hwDefaultNaN .x86_64)) ∧
    totalOrderLT canonPosInf (toCanonF64 (hwDefaultNaN .arm64)) := by
  refine ⟨Subtype.ext (by decide), by decide, by decide, ?_, ?_⟩
  · unfold totalOrderLT; decide
  · unfold totalOrderLT; decide

theorem cross_isa_totalOrder_invariant (x1 x2 y1 y2 : UInt64)
    (hx : ieeeBitEquiv x1 x2) (hy : ieeeBitEquiv y1 y2) :
    toCanonF64 x1 = toCanonF64 x2 ∧
    toCanonF64 y1 = toCanonF64 y2 ∧
    totalOrderCmp (toCanonF64 x1) (toCanonF64 y1) =
      totalOrderCmp (toCanonF64 x2) (toCanonF64 y2) ∧
    (totalOrderLE (toCanonF64 x1) (toCanonF64 y1) ↔
      totalOrderLE (toCanonF64 x2) (toCanonF64 y2)) := by
  have heqx : toCanonF64 x1 = toCanonF64 x2 := by
    apply Subtype.ext
    rcases hx with ⟨h1, h2⟩ | ⟨_, hEq⟩
    · exact (canonicalizeNaN_unique_for_nans x1 x2 h1 h2).2.1
    · rw [hEq]
  have heqy : toCanonF64 y1 = toCanonF64 y2 := by
    apply Subtype.ext
    rcases hy with ⟨h1, h2⟩ | ⟨_, hEq⟩
    · exact (canonicalizeNaN_unique_for_nans y1 y2 h1 h2).2.1
    · rw [hEq]
  refine ⟨heqx, heqy, ?_, ?_⟩
  · rw [heqx, heqy]
  · rw [heqx, heqy]

/-- Master Soundness Theorem combining all Audit S19 & `totalOrder` obligations:
    (1) Universal NaN collapse to `+0x7ff8000000000000` with sign bit 0,
    (2) `copysign(1.0, canonicalizeNaN x)` never negative for NaN,
    (3) `totalOrder` over `CanonF64` is reflexive, antisymmetric, transitive, total,
        places canonical NaN strictly greater than `+Inf` (and every non-NaN),
        and is identical on x86-64 and ARM64. -/
theorem canonical_nan_total_order_master_sound :
    (∀ (s : Bool) (payload : Nat), payload ≠ 0 → payload < F64_FRAC_MOD →
      canonicalizeNaN (mkF64Bits s F64_EXP_MAX payload) = CANON_F64_NAN_BITS ∧
      signBit (canonicalizeNaN (mkF64Bits s F64_EXP_MAX payload)) = false) ∧
    (∀ (x : UInt64), isNaN x = true →
      copysignRaw F64_POS_ONE_BITS (canonicalizeNaN x) = F64_POS_ONE_BITS ∧
      isNegativeBits (copysignRaw F64_POS_ONE_BITS (canonicalizeNaN x)) = false) ∧
    (∀ a : CanonF64, totalOrderLE a a) ∧
    (∀ a b : CanonF64, totalOrderLE a b → totalOrderLE b a → a = b) ∧
    (∀ a b c : CanonF64, totalOrderLE a b → totalOrderLE b c → totalOrderLE a c) ∧
    (∀ a b : CanonF64, totalOrderLE a b ∨ totalOrderLE b a) ∧
    totalOrderLT canonPosInf canonNaN ∧
    (toCanonF64 (hwDefaultNaN .x86_64) = toCanonF64 (hwDefaultNaN .arm64)) := by
  refine ⟨?_, ?_, totalOrder_refl, totalOrder_antisymm, totalOrder_trans, totalOrder_total,
    totalOrder_posInf_lt_canonNaN, cross_isa_default_nan_identical.1⟩
  · intro s payload hpos hlt
    have h := canonicalizeNaN_all_nans s payload hpos hlt
    exact ⟨h.2.1, h.2.2.1⟩
  · intro x hx
    have h := copysign_one_canonical_nan_never_negative x hx
    exact ⟨h.1, h.2.1⟩

end ZedVerify.CanonicalNanTotalOrderSound

#print axioms ZedVerify.CanonicalNanTotalOrderSound.isNaN_iff_fields
#print axioms ZedVerify.CanonicalNanTotalOrderSound.canonicalizeNaN_all_nans
#print axioms ZedVerify.CanonicalNanTotalOrderSound.canonicalizeNaN_unique_for_nans
#print axioms ZedVerify.CanonicalNanTotalOrderSound.canonicalizeNaN_preserves_non_nan
#print axioms ZedVerify.CanonicalNanTotalOrderSound.canonicalizeNaN_isCanonical_and_idempotent
#print axioms ZedVerify.CanonicalNanTotalOrderSound.copysign_one_canonical_nan_never_negative
#print axioms ZedVerify.CanonicalNanTotalOrderSound.copysign_any_canonical_nan_sign_zero
#print axioms ZedVerify.CanonicalNanTotalOrderSound.copysign_neg_zero_and_nan_mag
#print axioms ZedVerify.CanonicalNanTotalOrderSound.neg_control_uncanonical_x86_nan_diverges_from_arm64
#print axioms ZedVerify.CanonicalNanTotalOrderSound.totalOrderKey_injective
#print axioms ZedVerify.CanonicalNanTotalOrderSound.totalOrder_refl
#print axioms ZedVerify.CanonicalNanTotalOrderSound.totalOrder_antisymm
#print axioms ZedVerify.CanonicalNanTotalOrderSound.totalOrder_trans
#print axioms ZedVerify.CanonicalNanTotalOrderSound.totalOrder_total
#print axioms ZedVerify.CanonicalNanTotalOrderSound.totalOrder_trichotomy
#print axioms ZedVerify.CanonicalNanTotalOrderSound.totalOrder_posInf_lt_canonNaN
#print axioms ZedVerify.CanonicalNanTotalOrderSound.totalOrder_all_nonNaN_lt_canonNaN
#print axioms ZedVerify.CanonicalNanTotalOrderSound.totalOrder_landmark_chain
#print axioms ZedVerify.CanonicalNanTotalOrderSound.cross_isa_default_nan_identical
#print axioms ZedVerify.CanonicalNanTotalOrderSound.cross_isa_totalOrder_invariant
#print axioms ZedVerify.CanonicalNanTotalOrderSound.canonical_nan_total_order_master_sound
