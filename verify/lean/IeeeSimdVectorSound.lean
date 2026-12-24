/-
  Zero-Trust Lean 4 Proofs: IEEE-754 Bit-Exact FP Rewrites, 4-Wide SIMD Vectorization
  Epilogue & Strict-IEEE FMA Gating (`w7_lean_ieee_simd`)
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/IeeeSimdVectorSound.lean

  Complete zero-trust formal proofs covering four IEEE-754 / SIMD optimization pillars
  plus four explicit fail-closed negative-control counterexample theorems (19 theorems):

    Part 1 — Exact IEEE-754 binary64 Model & Power-of-2 Division Rewrite (`x / 2^k == x * 2^-k`)
      - Positive:
          * `f64_bits_roundtrip`
          * `f64_classify_exhaustive`
          * `roundRatRNE_invariant`
          * `pow2_div_eq_mul_recip_all_classes`
          * `pow2_div_preserves_class_and_sign`
      - Negative Control:
          * `neg_non_pow2_div3_mul_recip3_diverges`

    Part 2 — Non-sNaN Identity `x * 1.0 == x` & `x / 1.0 == x` + sNaN Negative Control
      - Positive:
          * `fmul_one_non_snan_exact`
          * `fmul_one_comm_non_snan_exact`
          * `fdiv_one_non_snan_exact`
      - Negative Control:
          * `neg_snan_mul_one_quietens`

    Part 3 — 4-Wide SIMD / AVX2 Lane Reduction, Scalar Epilogue (`n = 4*q + r`) & Signed Guard
      - Positive:
          * `simd4_trip_decomp`
          * `simd4_reduce_epilogue_exact`
          * `simd4_lane_map_epilogue_exact`
          * `simd4_assoc_lanes_epilogue_exact`
          * `signed_vec4_guard_safe`
      - Negative Control:
          * `neg_unsigned_trip_breaks_signed_jle_guard`

    Part 4 — Strict-IEEE FMA Gating (`!strict_ieee`)
      - Positive:
          * `strict_ieee_mul_add_preserves_two_roundings`
          * `strict_ieee_fma_gating_sound`
      - Negative Control:
          * `neg_fma_differs_from_fadd_fmul`

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/IeeeSimdVectorSound.lean
-/

namespace ZedVerify.IeeeSimdVectorSound

/-! ============================================================================
    Part 1: Exact IEEE-754 binary64 Model & Power-of-2 Division Rewrite
    ============================================================================ -/

/-- Exact IEEE-754 binary64 bit-field representation:
    1-bit sign, 11-bit biased exponent (`0..2047`), 52-bit trailing significand (`0..2^52-1`). -/
structure F64 where
  sign : Bool
  exp  : BitVec 11
  mant : BitVec 52
  deriving DecidableEq, Repr

/-- Exact 64-bit IEEE-754 binary64 encoding (`sign ++ exp ++ mant`). -/
def F64.toBits (x : F64) : BitVec 64 :=
  BitVec.ofNat 64 ((if x.sign then 2 ^ 63 else 0) + x.exp.toNat * 2 ^ 52 + x.mant.toNat)

/-- Exact 64-bit IEEE-754 binary64 decoding from raw `BitVec 64`. -/
def F64.ofBits (w : BitVec 64) : F64 :=
  { sign := w.toNat / 2 ^ 63 == 1
    exp  := BitVec.ofNat 11 ((w.toNat / 2 ^ 52) % 2048)
    mant := BitVec.ofNat 52 (w.toNat % 2 ^ 52) }

/-- Exhaustive 8-way IEEE-754 binary64 value classification. -/
inductive F64Class where
  | posZero
  | negZero
  | subnormal
  | normal
  | posInf
  | negInf
  | qNaN
  | sNaN
  deriving DecidableEq, Repr

/-- Quiet NaN payload bit (bit 51 of the 52-bit significand: `0x8000000000000`). -/
def QNAN_BIT : Nat := 2 ^ 51

/-- Canonical quiet NaN produced by invalid operations (`0 / 0`, `Inf / Inf`, `0 * Inf`, `Inf - Inf`). -/
def F64.canonQNaN : F64 :=
  { sign := false, exp := BitVec.ofNat 11 2047, mant := BitVec.ofNat 52 QNAN_BIT }

/-- Signed zero (`+0.0` when `s = false`, `-0.0` when `s = true`). -/
def F64.zero (s : Bool) : F64 :=
  { sign := s, exp := 0#11, mant := 0#52 }

/-- Signed infinity (`+Inf` when `s = false`, `-Inf` when `s = true`). -/
def F64.inf (s : Bool) : F64 :=
  { sign := s, exp := BitVec.ofNat 11 2047, mant := 0#52 }

/-- Exact binary64 `+1.0` (`0x3ff0000000000000`). -/
def F64.one : F64 :=
  { sign := false, exp := BitVec.ofNat 11 1023, mant := 0#52 }

/-- Exact binary64 `+3.0` (`0x4008000000000000`). -/
def F64.three : F64 :=
  { sign := false, exp := BitVec.ofNat 11 1024, mant := BitVec.ofNat 52 (2 ^ 51) }

/-- Exact binary64 `+5.0` (`0x4014000000000000`). -/
def F64.five : F64 :=
  { sign := false, exp := BitVec.ofNat 11 1025, mant := BitVec.ofNat 52 (2 ^ 50) }

/-- Classify any binary64 value into one of the 8 IEEE-754 classes. -/
def F64.classify (x : F64) : F64Class :=
  if x.exp.toNat == 0 then
    if x.mant.toNat == 0 then
      if x.sign then .negZero else .posZero
    else
      .subnormal
  else if x.exp.toNat == 2047 then
    if x.mant.toNat == 0 then
      if x.sign then .negInf else .posInf
    else if x.mant.toNat >= QNAN_BIT then
      .qNaN
    else
      .sNaN
  else
    .normal

/-- Returns `true` iff `x` is either a quiet NaN or signaling NaN. -/
def F64.isNaN (x : F64) : Bool :=
  x.exp.toNat == 2047 && x.mant.toNat != 0

/-- Returns `true` iff `x` is `+Inf` or `-Inf`. -/
def F64.isInf (x : F64) : Bool :=
  x.exp.toNat == 2047 && x.mant.toNat == 0

/-- Returns `true` iff `x` is `+0.0` or `-0.0`. -/
def F64.isZero (x : F64) : Bool :=
  x.exp.toNat == 0 && x.mant.toNat == 0

/-- Quietens a NaN by setting bit 51 (`QNAN_BIT`), preserving sign and payload. -/
def F64.quietenNaN (x : F64) : F64 :=
  { sign := x.sign, exp := x.exp, mant := x.mant ||| BitVec.ofNat 52 QNAN_BIT }

/-- Exact significand `M` for finite non-zero `x` such that `|x| = M * 2^(finiteExp x)`. -/
def F64.finiteSig (x : F64) : Nat :=
  if x.exp.toNat == 0 then x.mant.toNat else 2 ^ 52 + x.mant.toNat

/-- Exact base-2 exponent `E` for finite non-zero `x` such that `|x| = finiteSig x * 2^E`. -/
def F64.finiteExp (x : F64) : Int :=
  if x.exp.toNat == 0 then (-1074 : Int) else (x.exp.toNat : Int) - 1075

/-- Exact binary64 representation of `2^k` for normal exponents `-1022 ≤ k ≤ 1023`. -/
def pow2F64 (k : Int) : F64 :=
  { sign := false, exp := BitVec.ofNat 11 (1023 + k).toNat, mant := 0#52 }

/-- Compiler rewrite exponent allowlist for `x / 2^k → x * 2^-k`:
    `k ∈ {-4, -3, -2, -1, 1, 2, 3, 4, 5, 6, 7, 8}`. -/
def isAllowedPow2DivExp (k : Int) : Bool :=
  (-4 ≤ k && k ≤ -1) || (1 ≤ k && k ≤ 8)

/-! ### Exact Closed-Form IEEE-754 Round-to-Nearest-Ties-to-Even (`roundRatRNE`) -/

/-- Exact floor of `log2 ((num / den) * 2^exp2)` for `num > 0, den > 0`. -/
def ratFloorLog2 (num den : Nat) (exp2 : Int) : Int :=
  let ln := Nat.log2 num
  let ld := Nat.log2 den
  let base : Int :=
    if ln >= ld then
      if num >= den * (2 ^ (ln - ld)) then ((ln - ld : Nat) : Int)
      else ((ln - ld : Nat) : Int) - 1
    else
      if num * (2 ^ (ld - ln)) >= den then -((ld - ln : Nat) : Int)
      else -((ld - ln : Nat) : Int) - 1
  base + exp2

/-- Predicate asserting `2^k ≤ (num / den) * 2^exp2 < 2^(k + 1)` in exact integer arithmetic. -/
def inPow2Bracket (num den : Nat) (exp2 k : Int) : Prop :=
  let d := exp2 - k
  if 0 ≤ d then
    den ≤ num * 2 ^ d.toNat ∧ num * 2 ^ d.toNat < 2 * den
  else
    den * 2 ^ (-d).toNat ≤ num ∧ num < 2 * (den * 2 ^ (-d).toNat)

/-- Packs a rounded significand `q` and RNE `roundUp` decision at unbiased exponent `k`
    into an exact `F64`, handling normal/subnormal carry-out and overflow to `±Inf`. -/
def packRNE (sign : Bool) (k : Int) (q : Nat) (roundUp : Bool) : F64 :=
  let q' : Nat := if roundUp then q + 1 else q
  if k >= -1022 then
    if q' >= 2 ^ 53 then
      if k == 1023 then F64.inf sign
      else { sign := sign, exp := BitVec.ofNat 11 (k + 1024).toNat, mant := 0#52 }
    else
      { sign := sign
        exp  := BitVec.ofNat 11 (k + 1023).toNat
        mant := BitVec.ofNat 52 (q' - 2 ^ 52) }
  else
    if q' >= 2 ^ 52 then
      { sign := sign, exp := BitVec.ofNat 11 1, mant := 0#52 }
    else
      { sign := sign, exp := 0#11, mant := BitVec.ofNat 52 q' }

/-- Exact IEEE-754 binary64 Round-to-Nearest-Ties-to-Even of `(-1)^sign * (num / den) * 2^exp2`
    for `num > 0, den > 0`. Handles normals, subnormals, carry-outs, overflow to `±Inf`,
    and underflow to `±0`. -/
def roundRatRNE (sign : Bool) (num den : Nat) (exp2 : Int) : F64 :=
  if num == 0 || den == 0 then
    F64.zero sign
  else
    let k := ratFloorLog2 num den exp2
    if k > 1023 then
      F64.inf sign
    else if k < -1075 then
      F64.zero sign
    else
      let ulpExp : Int := if k >= -1022 then k - 52 else -1074
      let shift : Int := exp2 - ulpExp
      let N : Nat := if shift >= 0 then num * 2 ^ shift.toNat else num
      let D : Nat := if shift >= 0 then den else den * 2 ^ (-shift).toNat
      let q : Nat := N / D
      let r : Nat := N % D
      let roundUp : Bool := (2 * r > D) || (2 * r == D && q % 2 == 1)
      packRNE sign k q roundUp

/-- Exact IEEE-754 binary64 multiplication (`fmul`). -/
def ieeeFmul (x y : F64) : F64 :=
  if x.isNaN then x.quietenNaN
  else if y.isNaN then y.quietenNaN
  else if (x.isInf && y.isZero) || (x.isZero && y.isInf) then F64.canonQNaN
  else if x.isInf || y.isInf then F64.inf (x.sign != y.sign)
  else if x.isZero || y.isZero then F64.zero (x.sign != y.sign)
  else roundRatRNE (x.sign != y.sign) (x.finiteSig * y.finiteSig) 1 (x.finiteExp + y.finiteExp)

/-- Exact IEEE-754 binary64 division (`fdiv`). -/
def ieeeFdiv (x y : F64) : F64 :=
  if x.isNaN then x.quietenNaN
  else if y.isNaN then y.quietenNaN
  else if (x.isInf && y.isInf) || (x.isZero && y.isZero) then F64.canonQNaN
  else if x.isInf || y.isZero then F64.inf (x.sign != y.sign)
  else if x.isZero || y.isInf then F64.zero (x.sign != y.sign)
  else roundRatRNE (x.sign != y.sign) x.finiteSig y.finiteSig (x.finiteExp - y.finiteExp)

/-- Exact IEEE-754 binary64 addition (`fadd`). -/
def ieeeFadd (x y : F64) : F64 :=
  if x.isNaN then x.quietenNaN
  else if y.isNaN then y.quietenNaN
  else if x.isInf && y.isInf then
    if x.sign == y.sign then x else F64.canonQNaN
  else if x.isInf then x
  else if y.isInf then y
  else if x.isZero && y.isZero then F64.zero (x.sign && y.sign)
  else if x.isZero then y
  else if y.isZero then x
  else
    let ex := x.finiteExp
    let ey := y.finiteExp
    let emin := if ex <= ey then ex else ey
    let sx : Int := (if x.sign then -1 else 1) * (x.finiteSig : Int) * (2 ^ (ex - emin).toNat : Nat)
    let sy : Int := (if y.sign then -1 else 1) * (y.finiteSig : Int) * (2 ^ (ey - emin).toNat : Nat)
    let sum := sx + sy
    if sum == 0 then
      F64.zero (x.sign && y.sign)
    else
      roundRatRNE (sum < 0) sum.natAbs 1 emin

/-- Exact IEEE-754 binary64 fused multiply-add (`fma(a, b, c)`) with single final rounding. -/
def ieeeFma (a b c : F64) : F64 :=
  if a.isNaN then a.quietenNaN
  else if b.isNaN then b.quietenNaN
  else if c.isNaN then c.quietenNaN
  else if (a.isInf && b.isZero) || (a.isZero && b.isInf) then F64.canonQNaN
  else if a.isInf || b.isInf then
    let pSign := a.sign != b.sign
    if c.isInf then
      if pSign == c.sign then F64.inf pSign else F64.canonQNaN
    else F64.inf pSign
  else if c.isInf then c
  else if a.isZero || b.isZero then
    let pSign := a.sign != b.sign
    if c.isZero then F64.zero (pSign && c.sign) else c
  else if c.isZero then
    roundRatRNE (a.sign != b.sign) (a.finiteSig * b.finiteSig) 1 (a.finiteExp + b.finiteExp)
  else
    let ep := a.finiteExp + b.finiteExp
    let ec := c.finiteExp
    let emin := if ep <= ec then ep else ec
    let pSign := a.sign != b.sign
    let sp : Int :=
      (if pSign then -1 else 1) * ((a.finiteSig * b.finiteSig : Nat) : Int) *
      (2 ^ (ep - emin).toNat : Nat)
    let sc : Int :=
      (if c.sign then -1 else 1) * (c.finiteSig : Int) * (2 ^ (ec - emin).toNat : Nat)
    let sum := sp + sc
    if sum == 0 then
      F64.zero (pSign && c.sign)
    else
      roundRatRNE (sum < 0) sum.natAbs 1 emin

/-! ### Helper Lemmas for Bit-Exact `F64` Encoding & `roundRatRNE` Invariance -/

/-- **Theorem 1 (`f64_bits_roundtrip`)**:
    `F64.toBits` and `F64.ofBits` form an exact bijection between `F64` and `BitVec 64`. -/
theorem f64_bits_roundtrip :
    (∀ x : F64, F64.ofBits (F64.toBits x) = x) ∧
    (∀ w : BitVec 64, F64.toBits (F64.ofBits w) = w) := by
  constructor
  · intro ⟨s, e, m⟩
    have he : e.toNat < 2048 := e.isLt
    have hm : m.toNat < 2 ^ 52 := m.isLt
    have hBound : (if s then 2 ^ 63 else 0) + e.toNat * 2 ^ 52 + m.toNat < 2 ^ 64 := by
      cases s <;> simp <;> omega
    have hVal : (F64.toBits ⟨s, e, m⟩).toNat =
        (if s then 2 ^ 63 else 0) + e.toNat * 2 ^ 52 + m.toNat := by
      simp only [F64.toBits, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt hBound
    simp only [F64.ofBits, hVal, F64.mk.injEq]
    refine ⟨?_, ?_, ?_⟩
    · cases s <;> simp <;> omega
    · apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat]
      cases s <;> simp <;> omega
    · apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat]
      cases s <;> simp <;> omega
  · intro w
    have hw : w.toNat < 2 ^ 64 := w.isLt
    apply BitVec.eq_of_toNat_eq
    simp only [F64.toBits, F64.ofBits, BitVec.toNat_ofNat]
    have hModE : (w.toNat / 2 ^ 52) % 2048 % 2048 = (w.toNat / 2 ^ 52) % 2048 :=
      Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))
    have hModM : w.toNat % 2 ^ 52 % 2 ^ 52 = w.toNat % 2 ^ 52 :=
      Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))
    rw [hModE, hModM]
    by_cases hS : w.toNat / 2 ^ 63 = 1
    · simp only [hS, beq_self_eq_true, ↓reduceIte]
      have hEq : 2 ^ 63 + (w.toNat / 2 ^ 52) % 2048 * 2 ^ 52 + w.toNat % 2 ^ 52 = w.toNat := by
        omega
      rw [hEq]
      exact Nat.mod_eq_of_lt hw
    · have hS0 : (w.toNat / 2 ^ 63 == 1) = false := beq_false_of_ne hS
      simp only [hS0, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      have hEq : (w.toNat / 2 ^ 52) % 2048 * 2 ^ 52 + w.toNat % 2 ^ 52 = w.toNat := by
        omega
      rw [hEq]
      exact Nat.mod_eq_of_lt hw

/-- **Theorem 2 (`f64_classify_exhaustive`)**:
    Every `F64` belongs to one of the 8 IEEE-754 classes, and `isNaN`/`isInf`/`isZero`
    match `classify` exactly. -/
theorem f64_classify_exhaustive (x : F64) :
    (x.isZero = true ↔ x.classify = .posZero ∨ x.classify = .negZero) ∧
    (x.isInf = true ↔ x.classify = .posInf ∨ x.classify = .negInf) ∧
    (x.isNaN = true ↔ x.classify = .qNaN ∨ x.classify = .sNaN) := by
  unfold F64.classify F64.isZero F64.isInf F64.isNaN
  cases hSign : x.sign <;>
  by_cases hE0 : x.exp.toNat = 0 <;>
  by_cases hEmax : x.exp.toNat = 2047 <;>
  by_cases hM0 : x.mant.toNat = 0 <;>
  by_cases hQ : x.mant.toNat ≥ QNAN_BIT <;>
  (simp_all [QNAN_BIT]; try (split <;> simp_all <;> omega))

private theorem nat_log2_bounds {n : Nat} (hn : n > 0) :
    2 ^ Nat.log2 n ≤ n ∧ n < 2 ^ (Nat.log2 n + 1) := by
  exact ⟨Nat.log2_self_le (Nat.ne_of_gt hn), Nat.lt_log2_self⟩

private theorem ratFloorLog2_spec {num den : Nat} (hNum : num > 0) (hDen : den > 0) (e : Int) :
    inPow2Bracket num den e (ratFloorLog2 num den e) := by
  have ⟨hNlo, hNhi⟩ := nat_log2_bounds hNum
  have ⟨hDlo, hDhi⟩ := nat_log2_bounds hDen
  unfold ratFloorLog2 inPow2Bracket
  generalize hln : Nat.log2 num = ln at hNlo hNhi ⊢
  generalize hld : Nat.log2 den = ld at hDlo hDhi ⊢
  dsimp only
  by_cases hge : ln ≥ ld
  · simp only [hge, ↓reduceIte]
    by_cases hcmp : num ≥ den * 2 ^ (ln - ld)
    · simp only [hcmp, ↓reduceIte]
      have hSub : e - (((ln - ld : Nat) : Int) + e) = -((ln - ld : Nat) : Int) := by omega
      rw [hSub]
      by_cases hEq : ln = ld
      · subst hEq
        have hZ : -((ln - ln : Nat) : Int) = 0 := by omega
        rw [hZ]
        simp only [Nat.sub_self, Nat.pow_zero, Nat.mul_one] at hcmp
        simp only [Int.le_refl, ↓reduceIte, Int.toNat_zero, Nat.pow_zero, Nat.mul_one]
        refine ⟨hcmp, ?_⟩
        calc num < 2 ^ (ln + 1) := hNhi
          _ = 2 * 2 ^ ln := by rw [Nat.pow_succ, Nat.mul_comm]
          _ ≤ 2 * den := Nat.mul_le_mul_left 2 hDlo
      · have hNeg : ¬ (0 ≤ -((ln - ld : Nat) : Int)) := by omega
        have hNegToNat : (- -((ln - ld : Nat) : Int)).toNat = ln - ld := by omega
        simp only [hNeg, ↓reduceIte, hNegToNat]
        refine ⟨hcmp, ?_⟩
        have hExp : ln + 1 = ld + (ln - ld) + 1 := by omega
        calc num < 2 ^ (ln + 1) := hNhi
          _ = 2 * (2 ^ ld * 2 ^ (ln - ld)) := by
              rw [hExp, Nat.pow_succ, Nat.pow_add]; omega
          _ ≤ 2 * (den * 2 ^ (ln - ld)) :=
              Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hDlo)
    · simp only [hcmp, ↓reduceIte]
      have hSub : e - ((((ln - ld : Nat) : Int) - 1) + e) = 1 - ((ln - ld : Nat) : Int) := by omega
      rw [hSub]
      by_cases hEq : ln = ld
      · subst hEq
        have hOne : (1 : Int) - ((ln - ln : Nat) : Int) = 1 := by omega
        rw [hOne]
        simp only [Nat.sub_self, Nat.pow_zero, Nat.mul_one] at hcmp
        have h01 : (0 : Int) ≤ 1 := by omega
        simp only [h01, ↓reduceIte, Int.toNat_one, Nat.pow_one]
        refine ⟨?_, by omega⟩
        exact Nat.le_of_lt (calc den < 2 ^ (ln + 1) := hDhi
          _ = 2 * 2 ^ ln := by rw [Nat.pow_succ, Nat.mul_comm]
          _ ≤ 2 * num := Nat.mul_le_mul_left 2 hNlo
          _ = num * 2 := Nat.mul_comm _ _)
      · by_cases h1 : ln - ld = 1
        · have hZero : (1 : Int) - ((ln - ld : Nat) : Int) = 0 := by omega
          rw [hZero]
          simp only [Int.le_refl, ↓reduceIte, Int.toNat_zero, Nat.pow_zero, Nat.mul_one]
          have hExp : ln = ld + 1 := by omega
          refine ⟨?_, ?_⟩
          · exact Nat.le_of_lt (calc den < 2 ^ (ld + 1) := hDhi
              _ = 2 ^ ln := by rw [hExp]
              _ ≤ num := hNlo)
          · rw [h1, Nat.pow_one] at hcmp; omega
        · have hNeg : ¬ (0 ≤ (1 : Int) - ((ln - ld : Nat) : Int)) := by omega
          have hToNat : (-((1 : Int) - ((ln - ld : Nat) : Int))).toNat = ln - ld - 1 := by omega
          simp only [hNeg, ↓reduceIte, hToNat]
          have hExp : ln = (ld + 1) + (ln - ld - 1) := by omega
          refine ⟨?_, ?_⟩
          · calc den * 2 ^ (ln - ld - 1)
                ≤ 2 ^ (ld + 1) * 2 ^ (ln - ld - 1) := Nat.mul_le_mul_right _ (Nat.le_of_lt hDhi)
              _ = 2 ^ ln := by rw [← Nat.pow_add, ← hExp]
              _ ≤ num := hNlo
          · have h2 : den * 2 ^ (ln - ld) = 2 * (den * 2 ^ (ln - ld - 1)) := by
              have hGe1 : 1 ≤ ln - ld := by omega
              calc den * 2 ^ (ln - ld)
                  = den * 2 ^ (ln - ld - 1 + 1) := by rw [Nat.sub_add_cancel hGe1]
                _ = den * (2 ^ (ln - ld - 1) * 2) := by rw [Nat.pow_succ]
                _ = 2 * (den * 2 ^ (ln - ld - 1)) := by
                    rw [Nat.mul_comm (2 ^ (ln - ld - 1)) 2, ← Nat.mul_assoc,
                        Nat.mul_comm den 2, Nat.mul_assoc]
            omega
  · simp only [hge, ↓reduceIte]
    by_cases hcmp : num * 2 ^ (ld - ln) ≥ den
    · simp only [hcmp, ↓reduceIte]
      have hSub : e - (-((ld - ln : Nat) : Int) + e) = ((ld - ln : Nat) : Int) := by omega
      rw [hSub]
      have hNonNeg : (0 : Int) ≤ ((ld - ln : Nat) : Int) := by omega
      have hToNat : ((ld - ln : Nat) : Int).toNat = ld - ln := by omega
      simp only [hNonNeg, ↓reduceIte, hToNat]
      refine ⟨hcmp, ?_⟩
      have hExp : (ln + 1) + (ld - ln) = ld + 1 := by omega
      calc num * 2 ^ (ld - ln)
          < 2 ^ (ln + 1) * 2 ^ (ld - ln) :=
            Nat.mul_lt_mul_of_pos_right hNhi (Nat.two_pow_pos _)
        _ = 2 ^ (ld + 1) := by rw [← Nat.pow_add, hExp]
        _ = 2 * 2 ^ ld := by rw [Nat.pow_succ, Nat.mul_comm]
        _ ≤ 2 * den := Nat.mul_le_mul_left 2 hDlo
    · simp only [hcmp, ↓reduceIte]
      have hSub : e - ((-((ld - ln : Nat) : Int) - 1) + e) = ((ld - ln : Nat) : Int) + 1 := by omega
      rw [hSub]
      have hNonNeg : (0 : Int) ≤ ((ld - ln : Nat) : Int) + 1 := by omega
      have hToNat : (((ld - ln : Nat) : Int) + 1).toNat = (ld - ln) + 1 := by omega
      simp only [hNonNeg, ↓reduceIte, hToNat]
      refine ⟨?_, ?_⟩
      · have hExp : ln + ((ld - ln) + 1) = ld + 1 := by omega
        calc den ≤ 2 ^ (ld + 1) := Nat.le_of_lt hDhi
          _ = 2 ^ ln * 2 ^ ((ld - ln) + 1) := by rw [← Nat.pow_add, hExp]
          _ ≤ num * 2 ^ ((ld - ln) + 1) := Nat.mul_le_mul_right _ hNlo
      · rw [Nat.pow_succ]
        have hM : num * (2 ^ (ld - ln) * 2) = 2 * (num * 2 ^ (ld - ln)) := by
          rw [Nat.mul_comm (2 ^ (ld - ln)) 2, ← Nat.mul_assoc, Nat.mul_comm num 2, Nat.mul_assoc]
        rw [hM]; omega

private theorem inPow2Bracket_unique {num den : Nat} {e k1 k2 : Int}
    (h1 : inPow2Bracket num den e k1) (h2 : inPow2Bracket num den e k2) : k1 = k2 := by
  suffices hLe : ∀ a b : Int, inPow2Bracket num den e a → inPow2Bracket num den e b → a ≤ b by
    exact Int.le_antisymm (hLe k1 k2 h1 h2) (hLe k2 k1 h2 h1)
  intro a b ha hb
  apply Classical.byContradiction
  intro hGt
  unfold inPow2Bracket at ha hb
  dsimp only at ha hb
  by_cases ha0 : 0 ≤ e - a <;> by_cases hb0 : 0 ≤ e - b
  · simp only [ha0, ↓reduceIte] at ha
    simp only [hb0, ↓reduceIte] at hb
    have hDiff : (e - b).toNat = (e - a).toNat + (a - b).toNat := by omega
    have hPowGe : 2 ≤ 2 ^ (a - b).toNat := by
      have h1' : 1 ≤ (a - b).toNat := by omega
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ (a - b).toNat := Nat.pow_le_pow_right (by decide) h1'
    have hStep : 2 * den ≤ num * 2 ^ (e - b).toNat := by
      rw [hDiff, Nat.pow_add, ← Nat.mul_assoc]
      calc 2 * den ≤ (num * 2 ^ (e - a).toNat) * 2 := by omega
        _ ≤ (num * 2 ^ (e - a).toNat) * 2 ^ (a - b).toNat :=
            Nat.mul_le_mul_left _ hPowGe
    omega
  · omega
  · simp only [ha0, ↓reduceIte] at ha
    simp only [hb0, ↓reduceIte] at hb
    have hSum : (e - b).toNat + (-(e - a)).toNat = (a - b).toNat := by omega
    have hPowGe : 2 ≤ 2 ^ (a - b).toNat := by
      have h1' : 1 ≤ (a - b).toNat := by omega
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ (a - b).toNat := Nat.pow_le_pow_right (by decide) h1'
    have hStep : 2 * den ≤ num * 2 ^ (e - b).toNat := by
      calc 2 * den ≤ den * 2 ^ (a - b).toNat := by
              rw [Nat.mul_comm 2 den]; exact Nat.mul_le_mul_left den hPowGe
        _ = den * 2 ^ (-(e - a)).toNat * 2 ^ (e - b).toNat := by
              rw [← hSum, Nat.pow_add, Nat.mul_comm (2 ^ (e - b).toNat), ← Nat.mul_assoc]
        _ ≤ num * 2 ^ (e - b).toNat := Nat.mul_le_mul_right _ ha.1
    omega
  · simp only [ha0, ↓reduceIte] at ha
    simp only [hb0, ↓reduceIte] at hb
    have hDiff : (-(e - a)).toNat = (-(e - b)).toNat + (a - b).toNat := by omega
    have hPowGe : 2 ≤ 2 ^ (a - b).toNat := by
      have h1' : 1 ≤ (a - b).toNat := by omega
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ (a - b).toNat := Nat.pow_le_pow_right (by decide) h1'
    have hStep : 2 * (den * 2 ^ (-(e - b)).toNat) ≤ num := by
      calc 2 * (den * 2 ^ (-(e - b)).toNat)
          = den * 2 ^ (-(e - b)).toNat * 2 := by omega
        _ ≤ den * 2 ^ (-(e - b)).toNat * 2 ^ (a - b).toNat := Nat.mul_le_mul_left _ hPowGe
        _ = den * 2 ^ (-(e - a)).toNat := by rw [Nat.mul_assoc, ← Nat.pow_add, ← hDiff]
        _ ≤ num := ha.1
    omega

private theorem div_mod_cross_eq {N1 D1 N2 D2 : Nat} (hD1 : D1 > 0) (hD2 : D2 > 0)
    (hEq : N1 * D2 = N2 * D1) :
    N1 / D1 = N2 / D2 ∧ (N1 % D1) * D2 = (N2 % D2) * D1 := by
  have h1 := Nat.div_add_mod N1 D1
  have h2 := Nat.div_add_mod N2 D2
  have hr1 : N1 % D1 < D1 := Nat.mod_lt N1 hD1
  have hr2 : N2 % D2 < D2 := Nat.mod_lt N2 hD2
  have hBig : (N1 / D1) * (D1 * D2) + (N1 % D1) * D2 =
              (N2 / D2) * (D1 * D2) + (N2 % D2) * D1 := by
    calc (N1 / D1) * (D1 * D2) + (N1 % D1) * D2
        = (D1 * (N1 / D1) + N1 % D1) * D2 := by
            rw [Nat.add_mul, Nat.mul_comm D1 (N1 / D1), Nat.mul_assoc]
      _ = N1 * D2 := by rw [h1]
      _ = N2 * D1 := hEq
      _ = (D2 * (N2 / D2) + N2 % D2) * D1 := by rw [h2]
      _ = (N2 / D2) * (D1 * D2) + (N2 % D2) * D1 := by
            rw [Nat.add_mul, Nat.mul_comm D2 (N2 / D2), Nat.mul_assoc, Nat.mul_comm D2 D1]
  have hRem1 : (N1 % D1) * D2 < D1 * D2 := Nat.mul_lt_mul_of_pos_right hr1 hD2
  have hRem2 : (N2 % D2) * D1 < D1 * D2 := by
    rw [Nat.mul_comm D1 D2]; exact Nat.mul_lt_mul_of_pos_right hr2 hD1
  have hQ : N1 / D1 = N2 / D2 := by
    apply Classical.byContradiction
    intro hNe
    rcases Nat.lt_or_gt_of_ne hNe with hLt | hGt
    · have hS : (N1 / D1 + 1) * (D1 * D2) ≤ (N2 / D2) * (D1 * D2) :=
        Nat.mul_le_mul_right _ hLt
      rw [Nat.add_mul, Nat.one_mul] at hS
      omega
    · have hS : (N2 / D2 + 1) * (D1 * D2) ≤ (N1 / D1) * (D1 * D2) :=
        Nat.mul_le_mul_right _ hGt
      rw [Nat.add_mul, Nat.one_mul] at hS
      omega
  refine ⟨hQ, ?_⟩
  rw [hQ] at hBig
  exact Nat.add_left_cancel hBig

/-- Exact rational equality predicate: `(num1 / den1) * 2^e1 = (num2 / den2) * 2^e2`. -/
def dyadicRatEq (num1 den1 : Nat) (e1 : Int) (num2 den2 : Nat) (e2 : Int) : Prop :=
  if e1 ≥ e2 then
    num1 * 2 ^ (e1 - e2).toNat * den2 = num2 * den1
  else
    num1 * den2 = num2 * 2 ^ (e2 - e1).toNat * den1

private theorem cross_mul_shift_eq {num1 den1 num2 den2 : Nat} {e1 e2 u : Int}
    (hEq : dyadicRatEq num1 den1 e1 num2 den2 e2) :
    (if e1 - u ≥ 0 then num1 * 2 ^ (e1 - u).toNat else num1) *
      (if e2 - u ≥ 0 then den2 else den2 * 2 ^ (-(e2 - u)).toNat) =
    (if e2 - u ≥ 0 then num2 * 2 ^ (e2 - u).toNat else num2) *
      (if e1 - u ≥ 0 then den1 else den1 * 2 ^ (-(e1 - u)).toNat) := by
  unfold dyadicRatEq at hEq
  by_cases hs1 : e1 - u ≥ 0 <;> by_cases hs2 : e2 - u ≥ 0 <;> by_cases h12 : e1 ≥ e2
  · simp only [hs1, hs2, ↓reduceIte]
    simp only [h12, ↓reduceIte] at hEq
    have hExp : (e1 - u).toNat = (e1 - e2).toNat + (e2 - u).toNat := by omega
    rw [hExp, Nat.pow_add, ← Nat.mul_assoc]
    calc num1 * 2 ^ (e1 - e2).toNat * 2 ^ (e2 - u).toNat * den2
        = (num1 * 2 ^ (e1 - e2).toNat * den2) * 2 ^ (e2 - u).toNat := by
            rw [Nat.mul_assoc (num1 * _), Nat.mul_comm (2 ^ (e2 - u).toNat) den2, ← Nat.mul_assoc]
      _ = (num2 * den1) * 2 ^ (e2 - u).toNat := by rw [hEq]
      _ = num2 * 2 ^ (e2 - u).toNat * den1 := by
            rw [Nat.mul_assoc num2, Nat.mul_comm den1, ← Nat.mul_assoc]
  · simp only [hs1, hs2, ↓reduceIte]
    simp only [h12, ↓reduceIte] at hEq
    have hExp : (e2 - u).toNat = (e2 - e1).toNat + (e1 - u).toNat := by omega
    rw [hExp, Nat.pow_add, ← Nat.mul_assoc]
    calc num1 * 2 ^ (e1 - u).toNat * den2
        = (num1 * den2) * 2 ^ (e1 - u).toNat := by
            rw [Nat.mul_assoc num1, Nat.mul_comm (2 ^ (e1 - u).toNat) den2, ← Nat.mul_assoc]
      _ = (num2 * 2 ^ (e2 - e1).toNat * den1) * 2 ^ (e1 - u).toNat := by rw [hEq]
      _ = num2 * 2 ^ (e2 - e1).toNat * 2 ^ (e1 - u).toNat * den1 := by
            rw [Nat.mul_assoc (num2 * _), Nat.mul_comm den1, ← Nat.mul_assoc]
  · simp only [hs1, hs2, ↓reduceIte]
    simp only [h12, ↓reduceIte] at hEq
    have hExp : (e1 - e2).toNat = (e1 - u).toNat + (-(e2 - u)).toNat := by omega
    calc num1 * 2 ^ (e1 - u).toNat * (den2 * 2 ^ (-(e2 - u)).toNat)
        = num1 * (2 ^ (e1 - u).toNat * 2 ^ (-(e2 - u)).toNat) * den2 := by
            ac_rfl
      _ = num1 * 2 ^ (e1 - e2).toNat * den2 := by rw [← Nat.pow_add, ← hExp]
      _ = num2 * den1 := hEq
  · omega
  · omega
  · simp only [hs1, hs2, ↓reduceIte]
    simp only [h12, ↓reduceIte] at hEq
    have hExp : (e2 - e1).toNat = (-(e1 - u)).toNat + (e2 - u).toNat := by omega
    calc num1 * den2
        = num2 * 2 ^ (e2 - e1).toNat * den1 := hEq
      _ = num2 * (2 ^ (-(e1 - u)).toNat * 2 ^ (e2 - u).toNat) * den1 := by rw [hExp, Nat.pow_add]
      _ = num2 * 2 ^ (e2 - u).toNat * (den1 * 2 ^ (-(e1 - u)).toNat) := by
            rw [Nat.mul_comm (2 ^ (-(e1 - u)).toNat), ← Nat.mul_assoc,
                Nat.mul_assoc (num2 * 2 ^ (e2 - u).toNat),
                Nat.mul_comm (2 ^ (-(e1 - u)).toNat) den1]
  · simp only [hs1, hs2, ↓reduceIte]
    simp only [h12, ↓reduceIte] at hEq
    have hExp : (-(e2 - u)).toNat = (-(e1 - u)).toNat + (e1 - e2).toNat := by omega
    rw [hExp, Nat.pow_add]
    calc num1 * (den2 * (2 ^ (-(e1 - u)).toNat * 2 ^ (e1 - e2).toNat))
        = (num1 * 2 ^ (e1 - e2).toNat * den2) * 2 ^ (-(e1 - u)).toNat := by
            rw [Nat.mul_comm (2 ^ (-(e1 - u)).toNat), ← Nat.mul_assoc, ← Nat.mul_assoc,
                Nat.mul_assoc num1, Nat.mul_comm den2 (2 ^ (e1 - e2).toNat), ← Nat.mul_assoc]
      _ = (num2 * den1) * 2 ^ (-(e1 - u)).toNat := by rw [hEq]
      _ = num2 * (den1 * 2 ^ (-(e1 - u)).toNat) := by rw [Nat.mul_assoc]
  · simp only [hs1, hs2, ↓reduceIte]
    simp only [h12, ↓reduceIte] at hEq
    have hExp : (-(e1 - u)).toNat = (-(e2 - u)).toNat + (e2 - e1).toNat := by omega
    rw [hExp, Nat.pow_add]
    calc num1 * (den2 * 2 ^ (-(e2 - u)).toNat)
        = (num1 * den2) * 2 ^ (-(e2 - u)).toNat := by rw [← Nat.mul_assoc]
      _ = (num2 * 2 ^ (e2 - e1).toNat * den1) * 2 ^ (-(e2 - u)).toNat := by rw [hEq]
      _ = num2 * (den1 * (2 ^ (-(e2 - u)).toNat * 2 ^ (e2 - e1).toNat)) := by
            rw [Nat.mul_assoc (num2 * 2 ^ (e2 - e1).toNat),
                Nat.mul_comm den1 (2 ^ (-(e2 - u)).toNat),
                Nat.mul_assoc num2,
                Nat.mul_comm (2 ^ (e2 - e1).toNat) (2 ^ (-(e2 - u)).toNat * den1),
                Nat.mul_assoc (2 ^ (-(e2 - u)).toNat),
                Nat.mul_comm den1 (2 ^ (e2 - e1).toNat),
                ← Nat.mul_assoc (2 ^ (-(e2 - u)).toNat),
                Nat.mul_comm (2 ^ (-(e2 - u)).toNat * 2 ^ (e2 - e1).toNat) den1]

private theorem inPow2Bracket_of_ratEq {num1 den1 num2 den2 : Nat} {e1 e2 k : Int}
    (hD1 : den1 > 0) (hD2 : den2 > 0)
    (hEq : dyadicRatEq num1 den1 e1 num2 den2 e2)
    (h1 : inPow2Bracket num1 den1 e1 k) :
    inPow2Bracket num2 den2 e2 k := by
  have hCross := cross_mul_shift_eq (u := k) hEq
  have hScale : ∀ (a b c d : Nat), c > 0 → d > 0 → a * d = b * c →
      (c ≤ a ∧ a < 2 * c → d ≤ b ∧ b < 2 * d) := by
    intro a b c d hc hd h ⟨hlo, hhi⟩
    have h1' : d * c ≤ b * c := by
      rw [← h, Nat.mul_comm d c]; exact Nat.mul_le_mul_right d hlo
    have h2' : b * c < 2 * d * c := by
      calc b * c = a * d := h.symm
        _ < 2 * c * d := Nat.mul_lt_mul_of_pos_right hhi hd
        _ = 2 * d * c := by rw [Nat.mul_assoc, Nat.mul_comm c d, ← Nat.mul_assoc]
    exact ⟨Nat.le_of_mul_le_mul_right h1' hc, Nat.lt_of_mul_lt_mul_right h2'⟩
  unfold inPow2Bracket at h1 ⊢
  dsimp only at h1 ⊢
  by_cases h10 : 0 ≤ e1 - k <;> by_cases h20 : 0 ≤ e2 - k
  · simp only [h10, h20, ↓reduceIte] at h1 hCross ⊢
    exact hScale _ _ _ _ hD1 hD2 hCross h1
  · simp only [h10, h20, ↓reduceIte] at h1 hCross ⊢
    exact hScale _ _ _ _ hD1 (Nat.mul_pos hD2 (Nat.two_pow_pos _)) hCross h1
  · simp only [h10, h20, ↓reduceIte] at h1 hCross ⊢
    exact hScale _ _ _ _ (Nat.mul_pos hD1 (Nat.two_pow_pos _)) hD2 hCross h1
  · simp only [h10, h20, ↓reduceIte] at h1 hCross ⊢
    exact hScale _ _ _ _ (Nat.mul_pos hD1 (Nat.two_pow_pos _))
      (Nat.mul_pos hD2 (Nat.two_pow_pos _)) hCross h1

/-- **Theorem 3 (`roundRatRNE_invariant`)**:
    IEEE-754 binary64 Round-to-Nearest-Ties-to-Even depends ONLY on the exact mathematical
    rational value `(num / den) * 2^exp2`, never on its unreduced representation. -/
theorem roundRatRNE_invariant (sign : Bool) {num1 den1 num2 den2 : Nat} {e1 e2 : Int}
    (hN1 : num1 > 0) (hD1 : den1 > 0) (hN2 : num2 > 0) (hD2 : den2 > 0)
    (hEq : dyadicRatEq num1 den1 e1 num2 den2 e2) :
    roundRatRNE sign num1 den1 e1 = roundRatRNE sign num2 den2 e2 := by
  have hk : ratFloorLog2 num1 den1 e1 = ratFloorLog2 num2 den2 e2 := by
    have hB1 := ratFloorLog2_spec hN1 hD1 e1
    have hB2 := ratFloorLog2_spec hN2 hD2 e2
    have hB1' := inPow2Bracket_of_ratEq hD1 hD2 hEq hB1
    exact inPow2Bracket_unique hB1' hB2
  have hNe1 : (num1 == 0 || den1 == 0) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]; exact ⟨by omega, by omega⟩
  have hNe2 : (num2 == 0 || den2 == 0) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]; exact ⟨by omega, by omega⟩
  unfold roundRatRNE
  simp only [hNe1, hNe2, Bool.false_eq_true, ↓reduceIte, hk]
  generalize ratFloorLog2 num2 den2 e2 = k
  by_cases hOv : k > 1023
  · simp only [hOv, ↓reduceIte]
  · simp only [hOv, ↓reduceIte]
    by_cases hUn : k < -1075
    · simp only [hUn, ↓reduceIte]
    · simp only [hUn, ↓reduceIte]
      generalize (if k ≥ -1022 then k - 52 else (-1074 : Int)) = ulpExp
      have hCross := cross_mul_shift_eq (u := ulpExp) hEq
      generalize hN1' : (if e1 - ulpExp ≥ 0 then num1 * 2 ^ (e1 - ulpExp).toNat else num1) = N1
      generalize hD1' : (if e1 - ulpExp ≥ 0 then den1 else den1 * 2 ^ (-(e1 - ulpExp)).toNat) = D1
      generalize hN2' : (if e2 - ulpExp ≥ 0 then num2 * 2 ^ (e2 - ulpExp).toNat else num2) = N2
      generalize hD2' : (if e2 - ulpExp ≥ 0 then den2 else den2 * 2 ^ (-(e2 - ulpExp)).toNat) = D2
      rw [hN1', hD1', hN2', hD2'] at hCross
      have hD1Pos : D1 > 0 := by
        rw [← hD1']
        split
        · exact hD1
        · exact Nat.mul_pos hD1 (Nat.two_pow_pos _)
      have hD2Pos : D2 > 0 := by
        rw [← hD2']
        split
        · exact hD2
        · exact Nat.mul_pos hD2 (Nat.two_pow_pos _)
      have ⟨hQ, hR⟩ := div_mod_cross_eq hD1Pos hD2Pos hCross
      have hGt : (2 * (N1 % D1) > D1) ↔ (2 * (N2 % D2) > D2) := by
        constructor <;> intro h
        · have h' : 2 * (N1 % D1) * D2 > D1 * D2 := Nat.mul_lt_mul_of_pos_right h hD2Pos
          have h'' : 2 * (N2 % D2) * D1 > D2 * D1 := by
            rw [Nat.mul_assoc, ← hR, ← Nat.mul_assoc, Nat.mul_comm D2 D1]; exact h'
          exact Nat.lt_of_mul_lt_mul_right h''
        · have h' : 2 * (N2 % D2) * D1 > D2 * D1 := Nat.mul_lt_mul_of_pos_right h hD1Pos
          have h'' : 2 * (N1 % D1) * D2 > D1 * D2 := by
            rw [Nat.mul_assoc, hR, ← Nat.mul_assoc, Nat.mul_comm D1 D2]; exact h'
          exact Nat.lt_of_mul_lt_mul_right h''
      have hTie : (2 * (N1 % D1) = D1) ↔ (2 * (N2 % D2) = D2) := by
        constructor <;> intro h
        · have h' : 2 * (N2 % D2) * D1 = D2 * D1 := by
            rw [Nat.mul_assoc, ← hR, ← Nat.mul_assoc, h, Nat.mul_comm]
          exact Nat.eq_of_mul_eq_mul_right hD1Pos h'
        · have h' : 2 * (N1 % D1) * D2 = D1 * D2 := by
            rw [Nat.mul_assoc, hR, ← Nat.mul_assoc, h, Nat.mul_comm]
          exact Nat.eq_of_mul_eq_mul_right hD2Pos h'
      have hRoundEq :
          (decide (2 * (N1 % D1) > D1) || (2 * (N1 % D1) == D1 && N1 / D1 % 2 == 1)) =
          (decide (2 * (N2 % D2) > D2) || (2 * (N2 % D2) == D2 && N2 / D2 % 2 == 1)) := by
        rw [hQ]
        have h1 : decide (2 * (N1 % D1) > D1) = decide (2 * (N2 % D2) > D2) :=
          decide_eq_decide.mpr hGt
        have h2 : (2 * (N1 % D1) == D1) = (2 * (N2 % D2) == D2) := by
          by_cases hEq1 : 2 * (N1 % D1) = D1
          · have hEq2 := hTie.mp hEq1
            simp [hEq1, hEq2]
          · have hNe2 : 2 * (N2 % D2) ≠ D2 := fun h => hEq1 (hTie.mpr h)
            simp [beq_false_of_ne hEq1, beq_false_of_ne hNe2]
        rw [h1, h2]
      rw [hRoundEq, hQ]

private theorem pow2F64_props {k : Int} (hLo : -1022 ≤ k) (hHi : k ≤ 1023) :
    (pow2F64 k).sign = false ∧
    (pow2F64 k).isNaN = false ∧
    (pow2F64 k).isInf = false ∧
    (pow2F64 k).isZero = false ∧
    (pow2F64 k).finiteSig = 2 ^ 52 ∧
    (pow2F64 k).finiteExp = k - 52 := by
  have hExpToNat : (BitVec.ofNat 11 (1023 + k).toNat).toNat = (1023 + k).toNat := by
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have hPos : (1023 + k).toNat ≠ 0 := by omega
  have hNotMax : (1023 + k).toNat ≠ 2047 := by omega
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · simp [pow2F64, F64.isNaN]
  · simp [pow2F64, F64.isInf, hExpToNat, hNotMax]
  · simp [pow2F64, F64.isZero, hExpToNat, hPos]
  · simp [pow2F64, F64.finiteSig, hExpToNat, hPos]
  · simp [pow2F64, F64.finiteExp, hExpToNat, hPos]; omega

/-- **Theorem 4 (`pow2_div_eq_mul_recip_all_classes`)**:
    For EVERY IEEE-754 binary64 value `x` across all 8 bit classes (`+0`, `-0`, subnormal,
    normal, `+Inf`, `-Inf`, `qNaN`, `sNaN`) and every allowed power-of-2 exponent
    `k ∈ {-4..-1, 1..8}`, `x / 2^k` and `x * 2^-k` are bit-for-bit identical. -/
theorem pow2_div_eq_mul_recip_all_classes (x : F64) (k : Int)
    (hk : isAllowedPow2DivExp k = true) :
    ieeeFdiv x (pow2F64 k) = ieeeFmul x (pow2F64 (-k)) := by
  have hBounds : -1022 ≤ k ∧ k ≤ 1022 := by
    unfold isAllowedPow2DivExp at hk
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hk
    omega
  have ⟨hS1, hNaN1, hInf1, hZ1, hSig1, hExp1⟩ := pow2F64_props hBounds.1 (by omega)
  have ⟨hS2, hNaN2, hInf2, hZ2, hSig2, hExp2⟩ := pow2F64_props (k := -k) (by omega) (by omega)
  unfold ieeeFdiv ieeeFmul
  simp only [hS1, hNaN1, hInf1, hZ1, hS2, hNaN2, hInf2, hZ2,
             Bool.and_false, Bool.or_false,
             Bool.false_eq_true, ↓reduceIte]
  by_cases hXNaN : x.isNaN = true
  · simp only [hXNaN, ↓reduceIte]
  · simp only [hXNaN, Bool.false_eq_true, ↓reduceIte]
    by_cases hXInf : x.isInf = true
    · simp only [hXInf, ↓reduceIte]
    · simp only [hXInf, Bool.false_eq_true, ↓reduceIte]
      by_cases hXZ : x.isZero = true
      · simp only [hXZ, ↓reduceIte]
      · simp only [hXZ, Bool.false_eq_true, ↓reduceIte, hSig1, hExp1, hSig2, hExp2]
        have hXSigPos : x.finiteSig > 0 := by
          unfold F64.finiteSig
          by_cases hE0 : x.exp.toNat = 0
          · simp only [hE0, beq_self_eq_true, ↓reduceIte]
            unfold F64.isZero at hXZ
            simp only [hE0, beq_self_eq_true, Bool.true_and, beq_eq_false_iff_ne, ne_eq,
                       Bool.not_eq_true] at hXZ
            omega
          · have hNe : (x.exp.toNat == 0) = false := beq_false_of_ne hE0
            simp only [hNe, Bool.false_eq_true, ↓reduceIte]
            exact Nat.add_pos_left (Nat.two_pow_pos 52) _
        exact roundRatRNE_invariant (x.sign != false) hXSigPos (Nat.two_pow_pos 52)
          (Nat.mul_pos hXSigPos (Nat.two_pow_pos 52)) Nat.zero_lt_one (by
            unfold dyadicRatEq
            have hGe : x.finiteExp - (k - 52) ≥ x.finiteExp + (-k - 52) := by omega
            have hDiff : (x.finiteExp - (k - 52) - (x.finiteExp + (-k - 52))).toNat = 52 + 52 := by omega
            simp only [hGe, ↓reduceIte, hDiff, Nat.mul_one, Nat.pow_add, Nat.mul_assoc])

/-- **Theorem 5 (`pow2_div_preserves_class_and_sign`)**:
    For every `x : F64` and `k ∈ {-4..-1, 1..8}`, `x / 2^k` and `x * 2^-k` have identical
    IEEE-754 class, sign bit, and 64-bit encoding. -/
theorem pow2_div_preserves_class_and_sign (x : F64) (k : Int)
    (hk : isAllowedPow2DivExp k = true) :
    (ieeeFdiv x (pow2F64 k)).classify = (ieeeFmul x (pow2F64 (-k))).classify ∧
    (ieeeFdiv x (pow2F64 k)).sign = (ieeeFmul x (pow2F64 (-k))).sign ∧
    (ieeeFdiv x (pow2F64 k)).toBits = (ieeeFmul x (pow2F64 (-k))).toBits := by
  have h := pow2_div_eq_mul_recip_all_classes x k hk
  rw [h]
  exact ⟨rfl, rfl, rfl⟩

/-- **Negative Control 1 (`neg_non_pow2_div3_mul_recip3_diverges`)**:
    Non-power-of-2 division by `3.0` is NOT bit-exact with reciprocal multiplication:
    1. `recip3 = ieeeFdiv 1.0 3.0 = 0x3fd5555555555555`, whose exact dyadic value satisfies
       `3 * recip3.finiteSig ≠ 2^54` (so `1.0 * recip3 ≠ 1/3` mathematically).
    2. In IEEE-754 binary64, `5.0 / 3.0 = 0x3ffaaaaaaaaaaaab` while
       `5.0 * recip3 = 0x3ffaaaaaaaaaaaaa` (1-ULP divergence!). -/
theorem neg_non_pow2_div3_mul_recip3_diverges :
    let recip3 := ieeeFdiv F64.one F64.three
    recip3.toBits = 0x3fd5555555555555#64 ∧
    3 * (ieeeFmul F64.one recip3).finiteSig ≠ 2 ^ 54 ∧
    (ieeeFdiv F64.five F64.three).toBits = 0x3ffaaaaaaaaaaaab#64 ∧
    (ieeeFmul F64.five recip3).toBits = 0x3ffaaaaaaaaaaaaa#64 ∧
    ieeeFdiv F64.five F64.three ≠ ieeeFmul F64.five recip3 := by
  decide

/-! ============================================================================
    Part 2: Non-sNaN Identity `x * 1.0 == x` & `x / 1.0 == x` + sNaN Negative Control
    ============================================================================ -/

private theorem roundRatRNE_self_finite (x : F64)
    (hNotNaN : x.isNaN = false) (hNotInf : x.isInf = false) (hNotZero : x.isZero = false) :
    roundRatRNE x.sign x.finiteSig 1 x.finiteExp = x := by
  have hExpLt : x.exp.toNat < 2047 := by
    have hLt := x.exp.isLt
    unfold F64.isNaN at hNotNaN
    unfold F64.isInf at hNotInf
    by_cases hE : x.exp.toNat = 2047
    · by_cases hM : x.mant.toNat = 0
      · simp [hE, hM] at hNotInf
      · simp [hE, hM] at hNotNaN
    · omega
  by_cases hSub : x.exp.toNat = 0
  · have hMantPos : x.mant.toNat > 0 := by
      unfold F64.isZero at hNotZero
      simp only [hSub, beq_self_eq_true, Bool.true_and, beq_eq_false_iff_ne] at hNotZero
      omega
    have hMantLt : x.mant.toNat < 2 ^ 52 := x.mant.isLt
    have hSig : x.finiteSig = x.mant.toNat := by simp [F64.finiteSig, hSub]
    have hExp : x.finiteExp = -1074 := by simp [F64.finiteExp, hSub]
    rw [hSig, hExp]
    have hLogLt : Nat.log2 x.mant.toNat < 52 := by
      have hB := nat_log2_bounds hMantPos
      apply Classical.byContradiction
      intro hGe
      have hPow : 2 ^ 52 ≤ 2 ^ Nat.log2 x.mant.toNat :=
        Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hK : ratFloorLog2 x.mant.toNat 1 (-1074) = (Nat.log2 x.mant.toNat : Int) - 1074 := by
      unfold ratFloorLog2
      have hL1 : Nat.log2 1 = 0 := by decide
      simp only [hL1, Nat.sub_zero, Nat.one_mul, Nat.zero_le, ↓reduceIte]
      have hGe : x.mant.toNat ≥ 2 ^ Nat.log2 x.mant.toNat := (nat_log2_bounds hMantPos).1
      simp only [hGe, ↓reduceIte]
      omega
    have hNe : (x.mant.toNat == 0 || (1 : Nat) == 0) = false := by
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]; exact ⟨by omega, by decide⟩
    unfold roundRatRNE packRNE
    simp only [hNe, Bool.false_eq_true, ↓reduceIte, hK]
    have hNotOv : ¬ ((Nat.log2 x.mant.toNat : Int) - 1074 > 1023) := by omega
    have hNotUn : ¬ ((Nat.log2 x.mant.toNat : Int) - 1074 < -1075) := by omega
    have hNotNorm : ¬ ((Nat.log2 x.mant.toNat : Int) - 1074 ≥ -1022) := by omega
    simp only [hNotOv, hNotUn, hNotNorm, ↓reduceIte, Int.sub_self, Int.le_refl, Int.toNat_zero,
               Nat.pow_zero, Nat.mul_one, Nat.div_one, Nat.mod_one, Nat.mul_zero,
               Nat.not_lt_zero, decide_false, Bool.false_or]
    have hZNe : ((0 : Nat) == 1) = false := by decide
    have hLt52 : ¬ (x.mant.toNat ≥ 2 ^ 52) := by omega
    simp only [hZNe, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hLt52]
    cases x with
    | mk s e m =>
      simp only [F64.mk.injEq, true_and] at hSub ⊢
      refine ⟨?_, ?_⟩
      · exact BitVec.eq_of_toNat_eq (by simp [hSub])
      · exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt m.isLt)
  · have hSig : x.finiteSig = 2 ^ 52 + x.mant.toNat := by
      have hNe : (x.exp.toNat == 0) = false := beq_false_of_ne hSub
      simp [F64.finiteSig, hNe]
    have hExp : x.finiteExp = (x.exp.toNat : Int) - 1075 := by
      have hNe : (x.exp.toNat == 0) = false := beq_false_of_ne hSub
      simp [F64.finiteExp, hNe]
    have hLogEq : Nat.log2 (2 ^ 52 + x.mant.toNat) = 52 := by
      have hB := nat_log2_bounds (n := 2 ^ 52 + x.mant.toNat) (by have := Nat.two_pow_pos 52; omega)
      have hLt : 2 ^ 52 + x.mant.toNat < 2 ^ 53 := by
        have hM := x.mant.isLt
        have h53 : 2 ^ 53 = 2 ^ 52 + 2 ^ 52 := by decide
        omega
      apply Classical.byContradiction
      intro hNe
      rcases Nat.lt_or_gt_of_ne hNe with hL | hG
      · have h1 : Nat.log2 (2 ^ 52 + x.mant.toNat) + 1 ≤ 52 := by omega
        have hP : 2 ^ (Nat.log2 (2 ^ 52 + x.mant.toNat) + 1) ≤ 2 ^ 52 :=
          Nat.pow_le_pow_right (by decide) h1
        omega
      · have h1 : 53 ≤ Nat.log2 (2 ^ 52 + x.mant.toNat) := by omega
        have hP : 2 ^ 53 ≤ 2 ^ Nat.log2 (2 ^ 52 + x.mant.toNat) :=
          Nat.pow_le_pow_right (by decide) h1
        omega
    rw [hSig, hExp]
    have hK : ratFloorLog2 (2 ^ 52 + x.mant.toNat) 1 ((x.exp.toNat : Int) - 1075) =
              (x.exp.toNat : Int) - 1023 := by
      unfold ratFloorLog2
      have hL1 : Nat.log2 1 = 0 := by decide
      simp only [hL1, hLogEq, Nat.sub_zero, Nat.one_mul, Nat.zero_le, ↓reduceIte]
      have hGe : 2 ^ 52 + x.mant.toNat ≥ 2 ^ 52 := by omega
      simp only [hGe, ↓reduceIte]
      omega
    have hNe : (2 ^ 52 + x.mant.toNat == 0 || (1 : Nat) == 0) = false := by
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
      exact ⟨by have := Nat.two_pow_pos 52; omega, by decide⟩
    unfold roundRatRNE packRNE
    simp only [hNe, Bool.false_eq_true, ↓reduceIte, hK]
    have hNotOv : ¬ ((x.exp.toNat : Int) - 1023 > 1023) := by omega
    have hNotUn : ¬ ((x.exp.toNat : Int) - 1023 < -1075) := by omega
    have hNorm : (x.exp.toNat : Int) - 1023 ≥ -1022 := by omega
    have hShift : (x.exp.toNat : Int) - 1075 - ((x.exp.toNat : Int) - 1023 - 52) = 0 := by omega
    simp only [hNotOv, hNotUn, hNorm, ↓reduceIte, hShift, Int.le_refl, Int.toNat_zero,
               Nat.pow_zero, Nat.mul_one, Nat.div_one, Nat.mod_one, Nat.mul_zero,
               Nat.not_lt_zero, decide_false, Bool.false_or]
    have hZNe : ((0 : Nat) == 1) = false := by decide
    have hLt53 : ¬ (2 ^ 52 + x.mant.toNat ≥ 2 ^ 53) := by
      have hM := x.mant.isLt
      have h53 : 2 ^ 53 = 2 ^ 52 + 2 ^ 52 := by decide
      omega
    have hExpBack : ((x.exp.toNat : Int) - 1023 + 1023).toNat = x.exp.toNat := by omega
    simp only [hZNe, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hLt53, hExpBack,
               Nat.add_sub_cancel_left]
    cases x with
    | mk s e m =>
      simp only [F64.mk.injEq, true_and]
      refine ⟨?_, ?_⟩
      · exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt e.isLt)
      · exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt m.isLt)

private theorem quietenNaN_of_qNaN {x : F64} (hNaN : x.isNaN = true)
    (hNotS : x.classify ≠ .sNaN) : x.quietenNaN = x := by
  have hQ : x.mant.toNat ≥ QNAN_BIT := by
    unfold F64.isNaN at hNaN
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hNaN
    unfold F64.classify at hNotS
    have hM0 : (x.mant.toNat == 0) = false := beq_false_of_ne hNaN.2
    simp only [Bool.false_eq_true, hNaN.1, beq_self_eq_true, hM0, ↓reduceIte] at hNotS
    apply Classical.byContradiction
    intro hLt
    simp only [hLt, ↓reduceIte] at hNotS
    exact hNotS rfl
  cases x with
  | mk s e m =>
    simp only [F64.quietenNaN, F64.mk.injEq, true_and]
    have hBit51 : m[51] = true := by
      have hLt := m.isLt
      simp only [QNAN_BIT] at hQ
      have hDiv : m.toNat / 2 ^ 51 = 1 := by omega
      simp [BitVec.getElem_eq_testBit_toNat, Nat.testBit, Nat.shiftRight_eq_div_pow, hDiv]
    ext i hi
    simp only [BitVec.getElem_or]
    by_cases h51 : i = 51
    · subst h51
      simp [hBit51]
    · have hZero : (BitVec.ofNat 52 QNAN_BIT)[i] = false := by
        rw [BitVec.getElem_eq_testBit_toNat, BitVec.toNat_ofNat]
        have hMod : QNAN_BIT % 2 ^ 52 = 2 ^ 51 := by decide
        rw [hMod, Nat.testBit_two_pow]
        simp [Ne.symm h51]
      simp [hZero]

private theorem bool_bne_false (b : Bool) : (b != false) = b := by
  cases b <;> rfl

private theorem bool_false_bne (b : Bool) : (false != b) = b := by
  cases b <;> rfl

/-- **Theorem 6 (`fmul_one_non_snan_exact`)**:
    For every non-sNaN binary64 value `x` (`±0`, subnormals, normals, `±Inf`, `qNaN`),
    `ieeeFmul x 1.0 = x` bit-for-bit. -/
theorem fmul_one_non_snan_exact (x : F64) (hNotS : x.classify ≠ .sNaN) :
    ieeeFmul x F64.one = x := by
  have h1 : F64.one = pow2F64 0 := by decide
  have ⟨hS, hNaN, hInf, hZ, hSig, hExp⟩ := pow2F64_props (k := 0) (by omega) (by omega)
  rw [h1]
  unfold ieeeFmul
  simp only [hS, hNaN, hInf, hZ, Bool.and_false, Bool.or_false,
             bool_bne_false, Bool.false_eq_true, ↓reduceIte]
  by_cases hXNaN : x.isNaN = true
  · simp only [hXNaN, ↓reduceIte]
    exact quietenNaN_of_qNaN hXNaN hNotS
  · simp only [hXNaN, Bool.false_eq_true, ↓reduceIte]
    by_cases hXInf : x.isInf = true
    · simp only [hXInf, ↓reduceIte]
      unfold F64.isInf at hXInf
      simp only [Bool.and_eq_true, beq_iff_eq] at hXInf
      cases x with | mk s e m =>
        simp only [F64.inf, F64.mk.injEq, true_and]
        exact ⟨BitVec.eq_of_toNat_eq (by simp [hXInf.1]),
               BitVec.eq_of_toNat_eq (by simp [hXInf.2])⟩
    · simp only [hXInf, Bool.false_eq_true, ↓reduceIte]
      by_cases hXZ : x.isZero = true
      · simp only [hXZ, ↓reduceIte]
        unfold F64.isZero at hXZ
        simp only [Bool.and_eq_true, beq_iff_eq] at hXZ
        cases x with | mk s e m =>
          simp only [F64.zero, F64.mk.injEq, true_and]
          exact ⟨BitVec.eq_of_toNat_eq (by simp [hXZ.1]),
                 BitVec.eq_of_toNat_eq (by simp [hXZ.2])⟩
      · simp only [hXZ, Bool.false_eq_true, ↓reduceIte, hSig, hExp]
        have hXSigPos : x.finiteSig > 0 := by
          unfold F64.finiteSig
          by_cases hE0 : x.exp.toNat = 0
          · simp only [hE0, beq_self_eq_true, ↓reduceIte]
            unfold F64.isZero at hXZ
            simp only [hE0, beq_self_eq_true, Bool.true_and, beq_eq_false_iff_ne,
                       Bool.not_eq_true] at hXZ
            omega
          · have hNe : (x.exp.toNat == 0) = false := beq_false_of_ne hE0
            simp only [hNe, Bool.false_eq_true, ↓reduceIte]; exact Nat.add_pos_left (Nat.two_pow_pos 52) _
        have hInv : roundRatRNE x.sign (x.finiteSig * 2 ^ 52) 1 (x.finiteExp + (0 - 52)) =
                    roundRatRNE x.sign x.finiteSig 1 x.finiteExp := by
          apply roundRatRNE_invariant x.sign (Nat.mul_pos hXSigPos (Nat.two_pow_pos 52))
            (by decide) hXSigPos (by decide)
          unfold dyadicRatEq
          have hLt : ¬ (x.finiteExp + (0 - 52) ≥ x.finiteExp) := by omega
          have hDiff : (x.finiteExp - (x.finiteExp + (0 - 52))).toNat = 52 := by omega
          simp only [hLt, ↓reduceIte, hDiff, Nat.mul_one]
        rw [hInv]
        exact roundRatRNE_self_finite x
          (Bool.eq_false_iff.mpr hXNaN) (Bool.eq_false_iff.mpr hXInf) (Bool.eq_false_iff.mpr hXZ)

/-- **Theorem 7 (`fmul_one_comm_non_snan_exact`)**:
    Commutative counterpart: for every non-sNaN `x`, `ieeeFmul 1.0 x = x` bit-for-bit. -/
theorem fmul_one_comm_non_snan_exact (x : F64) (hNotS : x.classify ≠ .sNaN) :
    ieeeFmul F64.one x = x := by
  have hComm : ieeeFmul F64.one x = ieeeFmul x F64.one := by
    have h1 : F64.one = pow2F64 0 := by decide
    have ⟨hS, hNaN, hInf, hZ, hSig, hExp⟩ := pow2F64_props (k := 0) (by omega) (by omega)
    rw [h1]
    unfold ieeeFmul
    simp only [hS, hNaN, hInf, hZ, Bool.and_false, Bool.false_and, Bool.or_false,
               Bool.false_or, bool_bne_false, bool_false_bne, Bool.false_eq_true, ↓reduceIte]
    by_cases hXNaN : x.isNaN = true
    · simp only [hXNaN, ↓reduceIte]
    · simp only [hXNaN, Bool.false_eq_true, ↓reduceIte]
      by_cases hXInf : x.isInf = true
      · simp only [hXInf, ↓reduceIte]
      · simp only [hXInf, Bool.false_eq_true, ↓reduceIte]
        by_cases hXZ : x.isZero = true
        · simp only [hXZ, ↓reduceIte]
        · simp only [hXZ, Bool.false_eq_true, ↓reduceIte]
          rw [Nat.mul_comm, Int.add_comm]
  rw [hComm]
  exact fmul_one_non_snan_exact x hNotS

/-- **Theorem 8 (`fdiv_one_non_snan_exact`)**:
    Division identity: for every non-sNaN `x`, `ieeeFdiv x 1.0 = x` bit-for-bit. -/
theorem fdiv_one_non_snan_exact (x : F64) (hNotS : x.classify ≠ .sNaN) :
    ieeeFdiv x F64.one = x := by
  have h1 : F64.one = pow2F64 0 := by decide
  have ⟨hS, hNaN, hInf, hZ, hSig, hExp⟩ := pow2F64_props (k := 0) (by omega) (by omega)
  rw [h1]
  unfold ieeeFdiv
  simp only [hS, hNaN, hInf, hZ, Bool.and_false, Bool.or_false,
             bool_bne_false, Bool.false_eq_true, ↓reduceIte]
  by_cases hXNaN : x.isNaN = true
  · simp only [hXNaN, ↓reduceIte]
    exact quietenNaN_of_qNaN hXNaN hNotS
  · simp only [hXNaN, Bool.false_eq_true, ↓reduceIte]
    by_cases hXInf : x.isInf = true
    · simp only [hXInf, ↓reduceIte]
      unfold F64.isInf at hXInf
      simp only [Bool.and_eq_true, beq_iff_eq] at hXInf
      cases x with | mk s e m =>
        simp only [F64.inf, F64.mk.injEq, true_and]
        exact ⟨BitVec.eq_of_toNat_eq (by simp [hXInf.1]),
               BitVec.eq_of_toNat_eq (by simp [hXInf.2])⟩
    · simp only [hXInf, Bool.false_eq_true, ↓reduceIte]
      by_cases hXZ : x.isZero = true
      · simp only [hXZ, ↓reduceIte]
        unfold F64.isZero at hXZ
        simp only [Bool.and_eq_true, beq_iff_eq] at hXZ
        cases x with | mk s e m =>
          simp only [F64.zero, F64.mk.injEq, true_and]
          exact ⟨BitVec.eq_of_toNat_eq (by simp [hXZ.1]),
                 BitVec.eq_of_toNat_eq (by simp [hXZ.2])⟩
      · simp only [hXZ, Bool.false_eq_true, ↓reduceIte, hSig, hExp]
        have hXSigPos : x.finiteSig > 0 := by
          unfold F64.finiteSig
          by_cases hE0 : x.exp.toNat = 0
          · simp only [hE0, beq_self_eq_true, ↓reduceIte]
            unfold F64.isZero at hXZ
            simp only [hE0, beq_self_eq_true, Bool.true_and, beq_eq_false_iff_ne,
                       Bool.not_eq_true] at hXZ
            omega
          · have hNe : (x.exp.toNat == 0) = false := beq_false_of_ne hE0
            simp only [hNe, Bool.false_eq_true, ↓reduceIte]; exact Nat.add_pos_left (Nat.two_pow_pos 52) _
        have hInv : roundRatRNE x.sign x.finiteSig (2 ^ 52) (x.finiteExp - (0 - 52)) =
                    roundRatRNE x.sign x.finiteSig 1 x.finiteExp := by
          apply roundRatRNE_invariant x.sign hXSigPos (Nat.two_pow_pos 52) hXSigPos (by decide)
          unfold dyadicRatEq
          have hGe : x.finiteExp - (0 - 52) ≥ x.finiteExp := by omega
          have hDiff : (x.finiteExp - (0 - 52) - x.finiteExp).toNat = 52 := by omega
          simp only [hGe, ↓reduceIte, hDiff, Nat.mul_one]
        rw [hInv]
        exact roundRatRNE_self_finite x
          (Bool.eq_false_iff.mpr hXNaN) (Bool.eq_false_iff.mpr hXInf) (Bool.eq_false_iff.mpr hXZ)

/-- **Negative Control 2 (`neg_snan_mul_one_quietens`)**:
    For signaling NaN `sNaN = 0x7ff0000000000001`, `sNaN * 1.0` quietens bit 51 to
    `qNaN = 0x7ff8000000000001 ≠ sNaN`, proving that `x * 1.0 → x` is unsound on sNaN! -/
theorem neg_snan_mul_one_quietens :
    let snan : F64 := { sign := false, exp := BitVec.ofNat 11 2047, mant := BitVec.ofNat 52 1 }
    let res := ieeeFmul snan F64.one
    snan.classify = .sNaN ∧
    res.classify = .qNaN ∧
    snan.toBits = 0x7ff0000000000001#64 ∧
    res.toBits = 0x7ff8000000000001#64 ∧
    res ≠ snan := by
  decide

/-! ============================================================================
    Part 3: 4-Wide SIMD / AVX2 Lane Reduction, Scalar Epilogue & Signed Guard
    ============================================================================ -/

/-- 4-wide AVX2 (`ymm` / `f64x4`) vector register. -/
structure Vec4 (α : Type) where
  l0 : α
  l1 : α
  l2 : α
  l3 : α
  deriving DecidableEq, Repr

/-- Scalar reference left-to-right reduction preserving exact non-associative order. -/
def scalarReduce (op : α → α → α) (acc : α) (xs : List α) : α :=
  xs.foldl op acc

/-- 4-wide AVX2 chunked reduction with scalar epilogue (`n = 4*q + r`, `0 ≤ r < 4`),
    preserving exact non-associative lane order `(((acc ⊕ l0) ⊕ l1) ⊕ l2) ⊕ l3`. -/
def simd4ReduceWithEpilogue (op : α → α → α) (acc : α) : List α → α
  | a :: b :: c :: d :: rest =>
      let v : Vec4 α := { l0 := a, l1 := b, l2 := c, l3 := d }
      let acc' := op (op (op (op acc v.l0) v.l1) v.l2) v.l3
      simd4ReduceWithEpilogue op acc' rest
  | epilogue =>
      epilogue.foldl op acc

/-- 4-wide AVX2 lane-wise binary map (`Vec4`) with scalar epilogue (`0 ≤ r < 4`). -/
def simd4ZipWithEpilogue (op : α → β → γ) : List α → List β → List γ
  | a0 :: a1 :: a2 :: a3 :: as, b0 :: b1 :: b2 :: b3 :: bs =>
      let va : Vec4 α := { l0 := a0, l1 := a1, l2 := a2, l3 := a3 }
      let vb : Vec4 β := { l0 := b0, l1 := b1, l2 := b2, l3 := b3 }
      let vr : Vec4 γ :=
        { l0 := op va.l0 vb.l0, l1 := op va.l1 vb.l1
          l2 := op va.l2 vb.l2, l3 := op va.l3 vb.l3 }
      vr.l0 :: vr.l1 :: vr.l2 :: vr.l3 :: simd4ZipWithEpilogue op as bs
  | as, bs => List.zipWith op as bs

/-- 4-lane parallel AVX2 accumulator reduction for associative + commutative ops
    (e.g., integer / `@approx` horizontal reduction), followed by scalar epilogue. -/
def simd4AssocLanes (op : α → α → α) (v : Vec4 α) : List α → α
  | a :: b :: c :: d :: rest =>
      let v' : Vec4 α :=
        { l0 := op v.l0 a, l1 := op v.l1 b, l2 := op v.l2 c, l3 := op v.l3 d }
      simd4AssocLanes op v' rest
  | epilogue =>
      let h := op (op (op v.l0 v.l1) v.l2) v.l3
      epilogue.foldl op h

/-- Signed x86-64 vector loop entry guard (`cmp i+4, n; jle`):
    checks `0 ≤ i` and `i + 4 ≤ n` in signed 64-bit arithmetic without overflow. -/
def signedVec4Guard (n i : BitVec 64) : Bool :=
  decide (0 ≤ i.toInt) && decide (i.toInt + 4 ≤ n.toInt)

/-- Buggy unsigned x86-64 vector loop entry guard (`cmp i+4, n; jbe`):
    treats `n` as unsigned `u64`, misinterpreting negative signed trip counts as huge! -/
def unsignedVec4Guard (n i : BitVec 64) : Bool :=
  decide (i.toNat + 4 ≤ n.toNat)

/-- **Theorem 9 (`simd4_trip_decomp`)**:
    Every trip count `n : Nat` decomposes uniquely into `q = n / 4` full 4-wide vector
    iterations plus a scalar epilogue of `r = n % 4` iterations with `0 ≤ r < 4`. -/
theorem simd4_trip_decomp (n : Nat) :
    n = 4 * (n / 4) + n % 4 ∧ n % 4 < 4 := by
  exact ⟨(Nat.div_add_mod n 4).symm, Nat.mod_lt n (by decide)⟩

/-- **Theorem 10 (`simd4_reduce_epilogue_exact`)**:
    For ANY binary operation `op` (requiring ZERO associativity or commutativity — holds
    verbatim for strict IEEE-754 `ieeeFadd`), 4-wide SIMD lane reduction + scalar epilogue
    is bit-identical to scalar left-to-right reduction. -/
theorem simd4_reduce_epilogue_exact (op : α → α → α) (acc : α) (xs : List α) :
    simd4ReduceWithEpilogue op acc xs = scalarReduce op acc xs := by
  match xs with
  | a :: b :: c :: d :: rest =>
      simp only [simd4ReduceWithEpilogue, scalarReduce, List.foldl]
      exact simd4_reduce_epilogue_exact op (op (op (op (op acc a) b) c) d) rest
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl
  | [_, _, _] => rfl

/-- **Theorem 11 (`simd4_lane_map_epilogue_exact`)**:
    4-wide AVX2 lane-wise binary map + scalar epilogue produces the exact same output list
    as scalar `List.zipWith` for all input lengths `n = 4*q + r` (`0 ≤ r < 4`). -/
theorem simd4_lane_map_epilogue_exact (op : α → β → γ) (xs : List α) (ys : List β) :
    simd4ZipWithEpilogue op xs ys = List.zipWith op xs ys := by
  match xs, ys with
  | a0 :: a1 :: a2 :: a3 :: as, b0 :: b1 :: b2 :: b3 :: bs =>
      simp only [simd4ZipWithEpilogue, List.zipWith]
      rw [simd4_lane_map_epilogue_exact op as bs]
  | [], _ => rfl
  | [_], _ => rfl
  | [_, _], _ => rfl
  | [_, _, _], _ => rfl
  | _ :: _ :: _ :: _ :: _, [] => rfl
  | _ :: _ :: _ :: _ :: _, [_] => rfl
  | _ :: _ :: _ :: _ :: _, [_, _] => rfl
  | _ :: _ :: _ :: _ :: _, [_, _, _] => rfl

/-- **Theorem 12 (`simd4_assoc_lanes_epilogue_exact`)**:
    When `op` is associative and commutative (e.g., integer reduction or `@approx` reduction),
    4-lane parallel AVX2 accumulation + horizontal lane reduction + scalar epilogue equals
    `scalarReduce` initialized with `(((v.l0 ⊕ v.l1) ⊕ v.l2) ⊕ v.l3)`. -/
theorem simd4_assoc_lanes_epilogue_exact (op : α → α → α)
    (hAssoc : ∀ x y z, op (op x y) z = op x (op y z))
    (hComm : ∀ x y, op x y = op y x)
    (v : Vec4 α) (xs : List α) :
    simd4AssocLanes op v xs =
      scalarReduce op (op (op (op v.l0 v.l1) v.l2) v.l3) xs := by
  match xs with
  | a :: b :: c :: d :: rest =>
      simp only [simd4AssocLanes, scalarReduce, List.foldl]
      rw [simd4_assoc_lanes_epilogue_exact op hAssoc hComm]
      congr 1
      simp only [hAssoc]
      have hPull : ∀ x y z, op x (op y z) = op y (op x z) := by
        intro x y z; rw [← hAssoc, hComm x y, hAssoc]
      calc op v.l0 (op a (op v.l1 (op b (op v.l2 (op c (op v.l3 d))))))
          = op v.l0 (op v.l1 (op a (op b (op v.l2 (op c (op v.l3 d)))))) := by rw [hPull a v.l1]
        _ = op v.l0 (op v.l1 (op a (op v.l2 (op b (op c (op v.l3 d)))))) := by rw [hPull b v.l2]
        _ = op v.l0 (op v.l1 (op v.l2 (op a (op b (op c (op v.l3 d)))))) := by rw [hPull a v.l2]
        _ = op v.l0 (op v.l1 (op v.l2 (op a (op b (op v.l3 (op c d)))))) := by rw [hPull c v.l3]
        _ = op v.l0 (op v.l1 (op v.l2 (op a (op v.l3 (op b (op c d)))))) := by rw [hPull b v.l3]
        _ = op v.l0 (op v.l1 (op v.l2 (op v.l3 (op a (op b (op c d)))))) := by rw [hPull a v.l3]
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl
  | [_, _, _] => rfl

/-- **Theorem 13 (`signed_vec4_guard_safe`)**:
    Whenever the signed `jle` vector guard holds at index `i`, all 4 accessed lanes
    `i, i+1, i+2, i+3` lie strictly within `[0, n.toInt)`. -/
theorem signed_vec4_guard_safe (n i : BitVec 64) (h : signedVec4Guard n i = true) :
    ∀ lane : Nat, lane < 4 → 0 ≤ i.toInt + lane ∧ i.toInt + lane < n.toInt := by
  unfold signedVec4Guard at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  intro lane hLane
  omega

/-- **Negative Control 3 (`neg_unsigned_trip_breaks_signed_jle_guard`)**:
    For signed negative trip count `n = -1` (`0xFFFFFFFFFFFFFFFF#64`) and `i = 0`,
    the signed `jle` guard safely returns `false`, whereas an unsigned `jbe` comparison
    falsely returns `true` (entering the 4-wide vector body on a negative trip count!). -/
theorem neg_unsigned_trip_breaks_signed_jle_guard :
    let n := BitVec.ofInt 64 (-1)
    let i := 0#64
    n.toInt = -1 ∧
    signedVec4Guard n i = false ∧
    unsignedVec4Guard n i = true ∧
    signedVec4Guard n i ≠ unsignedVec4Guard n i := by
  decide

/-! ============================================================================
    Part 4: Strict-IEEE FMA Gating (`!strict_ieee`)
    ============================================================================ -/

/-- Compiler FMA fusion gate: FMA contraction is authorized ONLY when `strictIeee = false`. -/
def canFuseFma (strictIeee : Bool) : Bool :=
  !strictIeee

/-- Multiply-add lowering under `strictIeee`:
    - `strictIeee = true`: emits separate `fmul` + `fadd` (two IEEE-754 roundings).
    - `strictIeee = false`: emits fused `fma(a, b, c)` (single IEEE-754 rounding). -/
def lowerMulAdd (strictIeee : Bool) (a b c : F64) : F64 :=
  if canFuseFma strictIeee then ieeeFma a b c else ieeeFadd (ieeeFmul a b) c

/-- **Theorem 14 (`strict_ieee_mul_add_preserves_two_roundings`)**:
    Under `strictIeee = true`, `lowerMulAdd` is bit-for-bit identical to separate
    `ieeeFadd (ieeeFmul a b) c` for all `a, b, c : F64`. -/
theorem strict_ieee_mul_add_preserves_two_roundings (a b c : F64) :
    lowerMulAdd true a b c = ieeeFadd (ieeeFmul a b) c := rfl

/-- **Theorem 15 (`strict_ieee_fma_gating_sound`)**:
    FMA contraction is emitted if and only if `strictIeee = false`. -/
theorem strict_ieee_fma_gating_sound (strictIeee : Bool) :
    (canFuseFma strictIeee = true ↔ strictIeee = false) ∧
    (strictIeee = true → ∀ a b c, lowerMulAdd strictIeee a b c = ieeeFadd (ieeeFmul a b) c) := by
  cases strictIeee <;> simp [canFuseFma, lowerMulAdd]

/-- **Negative Control 4 (`neg_fma_differs_from_fadd_fmul`)**:
    Concrete bit-exact IEEE-754 binary64 rounding counterexample proving why FMA fusion
    MUST be gated by `!strict_ieee`:
    - `a = b = 1 + 2^-52` (`0x3ff0000000000001`), `c = -(1 + 2^-51)` (`0xbff0000000000002`)
    - Exact product `a * b = 1 + 2^-51 + 2^-104`
    - Separate `fmul(a, b)` rounds away `2^-104` to `1 + 2^-51`, so `fadd(fmul(a, b), c) = +0.0`
    - Fused `fma(a, b, c)` retains `2^-104` (`0x3970000000000000`)! -/
theorem neg_fma_differs_from_fadd_fmul :
    let a := F64.ofBits 0x3ff0000000000001#64
    let b := F64.ofBits 0x3ff0000000000001#64
    let c := F64.ofBits 0xbff0000000000002#64
    (ieeeFmul a b).toBits = 0x3ff0000000000002#64 ∧
    (ieeeFadd (ieeeFmul a b) c).toBits = 0x0000000000000000#64 ∧
    (ieeeFma a b c).toBits = 0x3970000000000000#64 ∧
    ieeeFma a b c ≠ ieeeFadd (ieeeFmul a b) c ∧
    lowerMulAdd false a b c ≠ lowerMulAdd true a b c := by
  decide

/-! ============================================================================
    Zero-Trust Axiom Guards (`#guard_msgs in #print axioms`)
    ============================================================================ -/

/--
info: 'ZedVerify.IeeeSimdVectorSound.f64_bits_roundtrip' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.IeeeSimdVectorSound.f64_bits_roundtrip

/--
info: 'ZedVerify.IeeeSimdVectorSound.f64_classify_exhaustive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.IeeeSimdVectorSound.f64_classify_exhaustive

/--
info: 'ZedVerify.IeeeSimdVectorSound.roundRatRNE_invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.IeeeSimdVectorSound.roundRatRNE_invariant

/--
info: 'ZedVerify.IeeeSimdVectorSound.pow2_div_eq_mul_recip_all_classes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.IeeeSimdVectorSound.pow2_div_eq_mul_recip_all_classes

/--
info: 'ZedVerify.IeeeSimdVectorSound.pow2_div_preserves_class_and_sign' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.IeeeSimdVectorSound.pow2_div_preserves_class_and_sign

/--
info: 'ZedVerify.IeeeSimdVectorSound.neg_non_pow2_div3_mul_recip3_diverges' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.IeeeSimdVectorSound.neg_non_pow2_div3_mul_recip3_diverges

/--
info: 'ZedVerify.IeeeSimdVectorSound.fmul_one_non_snan_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.IeeeSimdVectorSound.fmul_one_non_snan_exact

/--
info: 'ZedVerify.IeeeSimdVectorSound.fmul_one_comm_non_snan_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.IeeeSimdVectorSound.fmul_one_comm_non_snan_exact

/--
info: 'ZedVerify.IeeeSimdVectorSound.fdiv_one_non_snan_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.IeeeSimdVectorSound.fdiv_one_non_snan_exact

/--
info: 'ZedVerify.IeeeSimdVectorSound.neg_snan_mul_one_quietens' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.IeeeSimdVectorSound.neg_snan_mul_one_quietens

/--
info: 'ZedVerify.IeeeSimdVectorSound.simd4_trip_decomp' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.IeeeSimdVectorSound.simd4_trip_decomp

/--
info: 'ZedVerify.IeeeSimdVectorSound.simd4_reduce_epilogue_exact' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.IeeeSimdVectorSound.simd4_reduce_epilogue_exact

/--
info: 'ZedVerify.IeeeSimdVectorSound.simd4_lane_map_epilogue_exact' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.IeeeSimdVectorSound.simd4_lane_map_epilogue_exact

/--
info: 'ZedVerify.IeeeSimdVectorSound.simd4_assoc_lanes_epilogue_exact' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.IeeeSimdVectorSound.simd4_assoc_lanes_epilogue_exact

/--
info: 'ZedVerify.IeeeSimdVectorSound.signed_vec4_guard_safe' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.IeeeSimdVectorSound.signed_vec4_guard_safe

/--
info: 'ZedVerify.IeeeSimdVectorSound.neg_unsigned_trip_breaks_signed_jle_guard' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.IeeeSimdVectorSound.neg_unsigned_trip_breaks_signed_jle_guard

/--
info: 'ZedVerify.IeeeSimdVectorSound.strict_ieee_mul_add_preserves_two_roundings' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.IeeeSimdVectorSound.strict_ieee_mul_add_preserves_two_roundings

/--
info: 'ZedVerify.IeeeSimdVectorSound.strict_ieee_fma_gating_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.IeeeSimdVectorSound.strict_ieee_fma_gating_sound

/--
info: 'ZedVerify.IeeeSimdVectorSound.neg_fma_differs_from_fadd_fmul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.IeeeSimdVectorSound.neg_fma_differs_from_fadd_fmul

end ZedVerify.IeeeSimdVectorSound
