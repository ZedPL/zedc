/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Lemire / Granlund-Montgomery Constant Division & Single-Compare Bounds Check Soundness
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/FastRemLemireSound.lean

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (zero `sorry`, zero custom `axiom`, zero `admit`,
  zero `native_decide`, zero `unsafe`, zero `implemented_by`, zero `opaque`,
  zero `partial`) covering:

    Part 1 — Single-Comparison Unsigned Bounds Check Folding (64-bit `Int64`/`UInt64` & `Int`)
      - `int64_nonneg_iff_toUInt64_lt_half`, `int64_neg_iff_half_le_toUInt64`
      - `int64_neg_toUInt64_wraps_above` (negative `i` wraps above every non-negative `len`)
      - `bounds_fold_iff_int64` (`0 ≤ i ∧ i < len ↔ i.toUInt64 < len.toUInt64` for all `Int64`)
      - `bounds_fold_le_iff_int64` (inclusive `0 ≤ i ∧ i ≤ hi ↔ i.toUInt64 ≤ hi.toUInt64`)
      - `bounds_fold_bool_eq` (executable `Bool` decision equivalence)
      - `width_bounds_fold_iff_int64` (`0 ≤ ea ∧ ea ≤ len - width` width-adjusted guard)
      - `range_bounds_fold_iff_int64` (shifted `[lo, hi)` single-compare folding)
      - `bounds_fold_iff_alg_int` (algebraic 64-bit two's-complement `Int` equivalence)

    Part 2 — Granlund-Montgomery Unsigned Constant Division & Remainder (`u64` & General `W`)
      - `mulhi_shift_eq_div_pow2`
      - `gm_udiv_exact`, `gm_udiv_exact_all_lt`, `gm_urem_exact`, `gm_urem_lt`, `gm_udiv_mul_add_rem`
      - `gm_add_shift_eq_mul_shift`, `gm_add_shift_udiv_exact` (overflow-free 65-bit magic add-shift)
      - Exact `u64` proofs for all `n < 2^64` across divisors `{3, 5, 7, 10, 12, 100}`
        (both mathematical `(n * m) / 2^(64 + s)` and hardware `mulhi` / add-shift forms)

    Part 3 — Lemire Direct `fastmod` & `fastdiv` (2019)
      - `lemire_fastmod_exact`, `lemire_fastdiv_exact`, `lemire_is_divisible_iff`
      - `lemire_fastmod_u32_exact` (general `u32` theorem for all `1 ≤ d ≤ 2^32`)
      - Exact `u32` proofs for all `n < 2^32` across divisors `{3, 5, 7, 10, 12, 100}`

    Part 4 — Signed Constant Division (`Int.tdiv` / `Int.tmod`) via Granlund-Montgomery `(m, s)`
      - `gm_sdiv_exact`, `gm_srem_exact`, `gm_sdiv_mul_add_rem`
      - `gm_sdiv_add_n_eq`, `gm_sdiv_add_n_exact` (signed add-`n` form for `2^63 ≤ m < 2^64`)
      - `gm_sdiv_neg_divisor_exact` (negative constant divisor `-d`)
      - Exact `i64` proofs for all `-2^63 ≤ n < 2^63` across divisors `{3, 5, 7, 10, 12, 100}`

    Part 5 — Explicit Fail-Closed Negative-Control Counterexamples
      - `neg_ctrl_bounds_fold_fails_when_len_neg` (`i = 0, len = -1`)
      - `neg_ctrl_bounds_fold_any_neg_len` (every `len < 0` is broken by `i = 0`)
      - `neg_ctrl_bounds_fold_neg_i_neg_len` (`i = -2, len = -1`)
      - `neg_ctrl_gm_underestimated_magic_fails` (floor instead of ceil fails for `d = 3`)
      - `neg_ctrl_gm_insufficient_shift_div7_fails` (`s = 2` fails at `2^64 - 3` for `d = 7`)
      - `neg_ctrl_sdiv_missing_sign_fixup_fails` (omitting negative sign fixup fails at `n = -1`)

    Part 6 — Executable Kernel-Checked Witnesses (`decide`) & Zero-Trust Axiom Audits

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/FastRemLemireSound.lean
-/

namespace ZedVerify.FastRemLemireSound

/-! ============================================================================
    Part 1: Single-Comparison Unsigned Bounds Check Folding (64-bit)
    ============================================================================ -/

/-- Executable two-comparison signed bounds check `0 ≤ i && i < len`. -/
def twoCompareBoundsOk (i len : Int64) : Bool :=
  decide ((0 : Int64) ≤ i) && decide (i < len)

/-- Executable single-comparison unsigned bounds check `i.toUInt64 < len.toUInt64`. -/
def singleCompareBoundsOk (i len : Int64) : Bool :=
  decide (i.toUInt64 < len.toUInt64)

theorem int64_toInt_eq_bitVec (x : Int64) : x.toInt = x.toBitVec.toInt := rfl

theorem int64_toUInt64_toNat_eq_bitVec (x : Int64) : x.toUInt64.toNat = x.toBitVec.toNat := rfl

theorem int64_nonneg_iff_toUInt64_lt_half (x : Int64) :
    (0 : Int64) ≤ x ↔ x.toUInt64.toNat < 2 ^ 63 := by
  rw [Int64.le_iff_toInt_le]
  have h0 : (0 : Int64).toInt = 0 := rfl
  rw [h0, int64_toInt_eq_bitVec, int64_toUInt64_toNat_eq_bitVec, BitVec.toInt_eq_toNat_cond]
  have hlt := x.toBitVec.isLt
  split <;> omega

theorem int64_neg_iff_half_le_toUInt64 (x : Int64) :
    x < (0 : Int64) ↔ 2 ^ 63 ≤ x.toUInt64.toNat := by
  rw [Int64.lt_iff_toInt_lt]
  have h0 : (0 : Int64).toInt = 0 := rfl
  rw [h0, int64_toInt_eq_bitVec, int64_toUInt64_toNat_eq_bitVec, BitVec.toInt_eq_toNat_cond]
  have hlt := x.toBitVec.isLt
  split <;> omega

/-- Every negative signed 64-bit integer wraps into `[2^63, 2^64 - 1]`, strictly above
    every non-negative `len : Int64` (which lies in `[0, 2^63 - 1]`). -/
theorem int64_neg_toUInt64_wraps_above (i len : Int64)
    (hi : i < (0 : Int64)) (hlen : (0 : Int64) ≤ len) :
    len.toUInt64 < i.toUInt64 := by
  rw [UInt64.lt_iff_toNat_lt]
  have h1 := (int64_neg_iff_half_le_toUInt64 i).mp hi
  have h2 := (int64_nonneg_iff_toUInt64_lt_half len).mp hlen
  omega

/-- Main Bounds-Folding Theorem (64-bit `Int64`/`UInt64`):
    For all `i len : Int64` with `0 ≤ len`, the two-branch signed check `0 ≤ i ∧ i < len`
    is algebraically equivalent to the single unsigned comparison `i.toUInt64 < len.toUInt64`. -/
theorem bounds_fold_iff_int64 (i len : Int64) (hlen : (0 : Int64) ≤ len) :
    ((0 : Int64) ≤ i ∧ i < len) ↔ (i.toUInt64 < len.toUInt64) := by
  rw [Int64.le_iff_toInt_le, Int64.lt_iff_toInt_lt, UInt64.lt_iff_toNat_lt]
  rw [Int64.le_iff_toInt_le] at hlen
  have h0 : (0 : Int64).toInt = 0 := rfl
  rw [h0] at hlen ⊢
  simp only [int64_toInt_eq_bitVec, int64_toUInt64_toNat_eq_bitVec,
             BitVec.toInt_eq_toNat_cond] at hlen ⊢
  have hi_lt := i.toBitVec.isLt
  have hl_lt := len.toBitVec.isLt
  split at hlen <;> split <;> omega

/-- Inclusive single-comparison unsigned bounds check `0 ≤ i ∧ i ≤ hi ↔ i.toUInt64 ≤ hi.toUInt64`. -/
theorem bounds_fold_le_iff_int64 (i hi : Int64) (hhi : (0 : Int64) ≤ hi) :
    ((0 : Int64) ≤ i ∧ i ≤ hi) ↔ (i.toUInt64 ≤ hi.toUInt64) := by
  rw [Int64.le_iff_toInt_le, Int64.le_iff_toInt_le, UInt64.le_iff_toNat_le]
  rw [Int64.le_iff_toInt_le] at hhi
  have h0 : (0 : Int64).toInt = 0 := rfl
  rw [h0] at hhi ⊢
  simp only [int64_toInt_eq_bitVec, int64_toUInt64_toNat_eq_bitVec,
             BitVec.toInt_eq_toNat_cond] at hhi ⊢
  have hi_lt := i.toBitVec.isLt
  have hh_lt := hi.toBitVec.isLt
  split at hhi <;> split <;> omega

/-- Executable `Bool` equivalence between single-compare and two-compare bounds checks. -/
theorem bounds_fold_bool_eq (i len : Int64) (hlen : (0 : Int64) ≤ len) :
    singleCompareBoundsOk i len = twoCompareBoundsOk i len := by
  unfold singleCompareBoundsOk twoCompareBoundsOk
  have h := bounds_fold_iff_int64 i len hlen
  by_cases h1 : (0 : Int64) ≤ i ∧ i < len
  · have h2 : i.toUInt64 < len.toUInt64 := h.mp h1
    simp [h1.1, h1.2, h2]
  · have h2 : ¬ (i.toUInt64 < len.toUInt64) := fun hc => h1 (h.mpr hc)
    by_cases ha : (0 : Int64) ≤ i
    · have hb : ¬ (i < len) := fun hc => h1 ⟨ha, hc⟩
      simp [ha, hb, h2]
    · simp [ha, h2]

/-- Width-adjusted single-compare bounds guard (`0 ≤ ea ∧ ea ≤ len - width ↔ ea.toUInt64 ≤ (len - width).toUInt64`),
    matching `zed/backend/arm64_full/fast_rem_bounds.zed` for `0 ≤ width ≤ len`. -/
theorem width_bounds_fold_iff_int64 (ea len width : Int64)
    (hw : (0 : Int64) ≤ width) (hle : width ≤ len) :
    ((0 : Int64) ≤ ea ∧ ea ≤ len - width) ↔ (ea.toUInt64 ≤ (len - width).toUInt64) := by
  have hnonneg : (0 : Int64) ≤ len - width := by
    rw [Int64.le_iff_toInt_le] at hw hle ⊢
    have h0 : (0 : Int64).toInt = 0 := rfl
    rw [h0] at hw ⊢
    have hsub : (len - width).toInt = (len.toInt - width.toInt).bmod (2 ^ 64) := by
      simp [Int64.toInt_sub]
    have hl_le : len.toInt ≤ 2 ^ 63 - 1 := by
      rw [int64_toInt_eq_bitVec, BitVec.toInt_eq_toNat_cond]
      have := len.toBitVec.isLt
      split <;> omega
    have hw_le : width.toInt ≤ 2 ^ 63 - 1 := by
      rw [int64_toInt_eq_bitVec, BitVec.toInt_eq_toNat_cond]
      have := width.toBitVec.isLt
      split <;> omega
    rw [hsub, Int.bmod_eq_of_le (by omega) (by omega)]
    omega
  exact bounds_fold_le_iff_int64 ea (len - width) hnonneg

/-- Shifted range `[lo, hi)` single-compare folding for non-negative `0 ≤ lo ≤ hi`. -/
theorem range_bounds_fold_iff_int64 (i lo hi : Int64)
    (hlo : (0 : Int64) ≤ lo) (hhi : lo ≤ hi) :
    (lo ≤ i ∧ i < hi) ↔ ((i - lo).toUInt64 < (hi - lo).toUInt64) := by
  rw [Int64.le_iff_toInt_le, Int64.lt_iff_toInt_lt, UInt64.lt_iff_toNat_lt]
  rw [Int64.le_iff_toInt_le] at hlo hhi
  have h0 : (0 : Int64).toInt = 0 := rfl
  rw [h0] at hlo
  have hsub_u (a b : Int64) :
      (a - b).toUInt64.toNat = (a.toBitVec.toNat + 2 ^ 64 - b.toBitVec.toNat) % 2 ^ 64 := by
    rw [int64_toUInt64_toNat_eq_bitVec]
    have : (a - b).toBitVec = a.toBitVec - b.toBitVec := rfl
    rw [this, BitVec.toNat_sub]
    have ha := a.toBitVec.isLt
    have hb := b.toBitVec.isLt
    omega
  rw [hsub_u i lo, hsub_u hi lo]
  simp only [int64_toInt_eq_bitVec, BitVec.toInt_eq_toNat_cond] at hlo hhi ⊢
  have hi_lt := i.toBitVec.isLt
  have hlo_lt := lo.toBitVec.isLt
  have hhi_lt := hi.toBitVec.isLt
  split at hlo <;> split at hhi <;> split <;> omega

/-- Algebraic 64-bit signed range predicate `[-2^63, 2^63 - 1]`. -/
def fitsI64 (x : Int) : Prop :=
  -(2 ^ 63 : Int) ≤ x ∧ x < (2 ^ 63 : Int)

/-- Algebraic two's-complement cast from 64-bit signed `Int` to unsigned `Nat` in `[0, 2^64)`. -/
def toU64 (x : Int) : Nat :=
  if 0 ≤ x then x.toNat else (x + 2 ^ 64).toNat

/-- Algebraic `Int` formulation of single-compare bounds folding across all 64-bit signed ints. -/
theorem bounds_fold_iff_alg_int (i len : Int)
    (hi : fitsI64 i) (hl : fitsI64 len) (hlen : 0 ≤ len) :
    (0 ≤ i ∧ i < len) ↔ (toU64 i < toU64 len) := by
  unfold fitsI64 toU64 at *
  by_cases hi0 : 0 ≤ i
  · simp [hi0, hlen]
    omega
  · simp [hi0, hlen]
    omega

/-! ============================================================================
    Part 2: Granlund-Montgomery Unsigned Constant Division & Remainder
    ============================================================================ -/

/-- Granlund-Montgomery multiply-and-shift unsigned quotient `(n * m) / 2^(W + s)`. -/
def gmMulShiftQuot (n m W s : Nat) : Nat :=
  (n * m) / 2 ^ (W + s)

/-- High `W`-bit product `mulhi_W(n, m) = (n * m) / 2^W`. -/
def gmMulHi (W n m : Nat) : Nat :=
  (n * m) / 2 ^ W

/-- Granlund-Montgomery overflow-free add-shift quotient for `(W + 1)`-bit magic multipliers
    `m = 2^W + mLo` (`mLo < 2^W`, `s ≥ 1`):
      `t = mulhi_W(n, mLo)`
      `q = (((n - t) / 2) + t) / 2^(s - 1)`. -/
def gmAddShiftQuot (n mLo W s : Nat) : Nat :=
  let t := gmMulHi W n mLo
  (((n - t) / 2) + t) / 2 ^ (s - 1)

/-- Remainder from quotient `n - q * d`. -/
def gmRem (n q d : Nat) : Nat :=
  n - q * d

theorem mulhi_shift_eq_div_pow2 (n m W s : Nat) :
    gmMulHi W n m / 2 ^ s = gmMulShiftQuot n m W s := by
  unfold gmMulHi gmMulShiftQuot
  rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]

/-- Core Granlund-Montgomery unsigned division soundness theorem:
    if `B = 2^(W + s) ≤ m * d` and `n * (m * d - B) < B`, then `(n * m) / B = n / d`. -/
theorem gm_udiv_exact (n m W s d : Nat) (hd : 0 < d)
    (hge : 2 ^ (W + s) ≤ m * d)
    (herr : n * (m * d - 2 ^ (W + s)) < 2 ^ (W + s)) :
    gmMulShiftQuot n m W s = n / d := by
  unfold gmMulShiftQuot
  let B := 2 ^ (W + s)
  have hB : 0 < B := Nat.two_pow_pos (W + s)
  have hmul : n * m * d = n * B + n * (m * d - B) := by
    have h1 : m * d = B + (m * d - B) := (Nat.add_sub_of_le hge).symm
    calc n * m * d = n * (m * d) := Nat.mul_assoc n m d
      _ = n * (B + (m * d - B)) := congrArg (n * ·) h1
      _ = n * B + n * (m * d - B) := Nat.mul_add n B (m * d - B)
  have hlo : (n / d) * B ≤ n * m := by
    have h1 : (n / d) * d ≤ n := Nat.div_mul_le_self n d
    have h2 : (n / d) * d * m ≤ n * m := Nat.mul_le_mul_right m h1
    have h3 : (n / d) * B ≤ (n / d) * (m * d) := Nat.mul_le_mul_left (n / d) hge
    have h4 : (n / d) * (m * d) = (n / d) * d * m := by
      rw [Nat.mul_comm m d, ← Nat.mul_assoc]
    exact Nat.le_trans h3 (h4 ▸ h2)
  have hhi : n * m < (n / d + 1) * B := by
    have hlt : n < (n / d + 1) * d := by
      have := Nat.div_add_mod n d
      have := Nat.mod_lt n hd
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (n / d) d]
      omega
    have h1 : n * m * d < (n / d + 1) * B * d := by
      rw [hmul]
      have h2 : n * B + n * (m * d - B) < (n + 1) * B := by
        rw [Nat.add_mul, Nat.one_mul]
        exact Nat.add_lt_add_left herr (n * B)
      have h3 : n + 1 ≤ (n / d + 1) * d := hlt
      have h4 : (n + 1) * B ≤ (n / d + 1) * d * B := Nat.mul_le_mul_right B h3
      have h5 : (n / d + 1) * d * B = (n / d + 1) * B * d := by
        rw [Nat.mul_assoc, Nat.mul_comm d B, ← Nat.mul_assoc]
      exact Nat.lt_of_lt_of_le h2 (h5 ▸ h4)
    exact Nat.lt_of_mul_lt_mul_right h1
  have hge_div : n / d ≤ (n * m) / B := (Nat.le_div_iff_mul_le hB).mpr hlo
  have hlt_div : (n * m) / B < n / d + 1 := (Nat.div_lt_iff_lt_mul hB).mpr hhi
  exact Nat.le_antisymm (Nat.le_of_lt_succ hlt_div) hge_div

/-- Uniform Granlund-Montgomery exactness for ALL `W`-bit unsigned integers `n < 2^W`. -/
theorem gm_udiv_exact_all_lt (m W s d : Nat) (hd : 0 < d)
    (hge : 2 ^ (W + s) ≤ m * d)
    (hmax : (2 ^ W - 1) * (m * d - 2 ^ (W + s)) < 2 ^ (W + s)) :
    ∀ n : Nat, n < 2 ^ W → gmMulShiftQuot n m W s = n / d := by
  intro n hn
  have hn_le : n ≤ 2 ^ W - 1 := by
    have := Nat.two_pow_pos W
    omega
  have herr : n * (m * d - 2 ^ (W + s)) < 2 ^ (W + s) :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hn_le) hmax
  exact gm_udiv_exact n m W s d hd hge herr

/-- Exact unsigned remainder from Granlund-Montgomery quotient. -/
theorem gm_urem_exact (n m W s d : Nat) (hd : 0 < d)
    (hge : 2 ^ (W + s) ≤ m * d)
    (herr : n * (m * d - 2 ^ (W + s)) < 2 ^ (W + s)) :
    gmRem n (gmMulShiftQuot n m W s) d = n % d := by
  unfold gmRem
  rw [gm_udiv_exact n m W s d hd hge herr]
  have h := Nat.div_add_mod n d
  rw [Nat.mul_comm] at h
  omega

theorem gm_urem_lt (n m W s d : Nat) (hd : 0 < d)
    (hge : 2 ^ (W + s) ≤ m * d)
    (herr : n * (m * d - 2 ^ (W + s)) < 2 ^ (W + s)) :
    gmRem n (gmMulShiftQuot n m W s) d < d := by
  rw [gm_urem_exact n m W s d hd hge herr]
  exact Nat.mod_lt n hd

theorem gm_udiv_mul_add_rem (n m W s d : Nat) (hd : 0 < d)
    (hge : 2 ^ (W + s) ≤ m * d)
    (herr : n * (m * d - 2 ^ (W + s)) < 2 ^ (W + s)) :
    gmMulShiftQuot n m W s * d + gmRem n (gmMulShiftQuot n m W s) d = n := by
  have hq := gm_udiv_exact n m W s d hd hge herr
  have hr := gm_urem_exact n m W s d hd hge herr
  rw [hr, hq, Nat.mul_comm]
  exact Nat.div_add_mod n d

/-- Hardware equivalence for the Granlund-Montgomery overflow-free add-shift sequence:
    when `m = 2^W + mLo` with `mLo < 2^W` and `s ≥ 1`,
      `(((n - mulhi(n, mLo)) / 2) + mulhi(n, mLo)) / 2^(s - 1) = (n * (2^W + mLo)) / 2^(W + s)`. -/
theorem gm_add_shift_eq_mul_shift (n mLo W s : Nat) (hm : mLo < 2 ^ W) (hs : 1 ≤ s) :
    gmAddShiftQuot n mLo W s = gmMulShiftQuot n (2 ^ W + mLo) W s := by
  unfold gmAddShiftQuot gmMulShiftQuot gmMulHi
  dsimp only
  have h2W : 0 < 2 ^ W := Nat.two_pow_pos W
  have ht_le : (n * mLo) / 2 ^ W ≤ n := by
    have h1 : n * mLo ≤ n * 2 ^ W := Nat.mul_le_mul_left n (Nat.le_of_lt hm)
    have h2 : n * 2 ^ W = 2 ^ W * n := Nat.mul_comm n (2 ^ W)
    exact (Nat.div_le_iff_le_mul_add_pred h2W).mpr (by omega)
  have havg : (n - (n * mLo) / 2 ^ W) / 2 + (n * mLo) / 2 ^ W =
      (n + (n * mLo) / 2 ^ W) / 2 := by
    omega
  rw [havg, Nat.div_div_eq_div_mul]
  have hpow : 2 * 2 ^ (s - 1) = 2 ^ s := by
    cases s with
    | zero => omega
    | succ k => simp [Nat.pow_succ, Nat.mul_comm]
  rw [hpow]
  have hadd : n + (n * mLo) / 2 ^ W = (n * (2 ^ W + mLo)) / 2 ^ W := by
    rw [Nat.mul_add, Nat.add_comm (n * 2 ^ W), Nat.add_mul_div_right _ _ h2W, Nat.add_comm]
  rw [hadd, Nat.div_div_eq_div_mul, ← Nat.pow_add]

theorem gm_add_shift_udiv_exact (mLo W s d : Nat) (hd : 0 < d) (hm : mLo < 2 ^ W) (hs : 1 ≤ s)
    (hge : 2 ^ (W + s) ≤ (2 ^ W + mLo) * d)
    (hmax : (2 ^ W - 1) * ((2 ^ W + mLo) * d - 2 ^ (W + s)) < 2 ^ (W + s)) :
    ∀ n : Nat, n < 2 ^ W → gmAddShiftQuot n mLo W s = n / d := by
  intro n hn
  rw [gm_add_shift_eq_mul_shift n mLo W s hm hs]
  exact gm_udiv_exact_all_lt (2 ^ W + mLo) W s d hd hge hmax n hn

/-! ### Representative `u64` Divisors (`3, 5, 7, 10, 12, 100`) — Exact for ALL `n < 2^64` -/

/-- `u64 / 3`: `m = 0xaaaaaaaaaaaaaaab`, `s = 1` (exact for all `n < 2^64`). -/
theorem gm_u64_div_3_exact :
    ∀ n : Nat, n < 2 ^ 64 →
      gmMulShiftQuot n 0xaaaaaaaaaaaaaaab 64 1 = n / 3 :=
  gm_udiv_exact_all_lt 0xaaaaaaaaaaaaaaab 64 1 3 (by decide) (by decide) (by decide)

theorem gm_u64_rem_3_exact (n : Nat) (hn : n < 2 ^ 64) :
    gmRem n (gmMulShiftQuot n 0xaaaaaaaaaaaaaaab 64 1) 3 = n % 3 := by
  unfold gmRem
  rw [gm_u64_div_3_exact n hn]
  have h := Nat.div_add_mod n 3
  rw [Nat.mul_comm] at h
  omega

/-- `u64 / 5`: `m = 0xcccccccccccccccd`, `s = 2` (exact for all `n < 2^64`). -/
theorem gm_u64_div_5_exact :
    ∀ n : Nat, n < 2 ^ 64 →
      gmMulShiftQuot n 0xcccccccccccccccd 64 2 = n / 5 :=
  gm_udiv_exact_all_lt 0xcccccccccccccccd 64 2 5 (by decide) (by decide) (by decide)

theorem gm_u64_rem_5_exact (n : Nat) (hn : n < 2 ^ 64) :
    gmRem n (gmMulShiftQuot n 0xcccccccccccccccd 64 2) 5 = n % 5 := by
  unfold gmRem
  rw [gm_u64_div_5_exact n hn]
  have h := Nat.div_add_mod n 5
  rw [Nat.mul_comm] at h
  omega

/-- `u64 / 7`: 65-bit magic `m = 2^64 + 0x2492492492492493`, `s = 3` (exact for all `n < 2^64`). -/
theorem gm_u64_div_7_exact :
    ∀ n : Nat, n < 2 ^ 64 →
      gmMulShiftQuot n (2 ^ 64 + 0x2492492492492493) 64 3 = n / 7 :=
  gm_udiv_exact_all_lt (2 ^ 64 + 0x2492492492492493) 64 3 7 (by decide) (by decide) (by decide)

/-- `u64 / 7` overflow-free hardware add-shift (`mLo = 0x2492492492492493`, `s = 3`). -/
theorem gm_u64_add_shift_div_7_exact :
    ∀ n : Nat, n < 2 ^ 64 →
      gmAddShiftQuot n 0x2492492492492493 64 3 = n / 7 :=
  gm_add_shift_udiv_exact 0x2492492492492493 64 3 7
    (by decide) (by decide) (by decide) (by decide) (by decide)

theorem gm_u64_rem_7_exact (n : Nat) (hn : n < 2 ^ 64) :
    gmRem n (gmAddShiftQuot n 0x2492492492492493 64 3) 7 = n % 7 := by
  unfold gmRem
  rw [gm_u64_add_shift_div_7_exact n hn]
  have h := Nat.div_add_mod n 7
  rw [Nat.mul_comm] at h
  omega

/-- `u64 / 10`: `m = 0xcccccccccccccccd`, `s = 3` (exact for all `n < 2^64`). -/
theorem gm_u64_div_10_exact :
    ∀ n : Nat, n < 2 ^ 64 →
      gmMulShiftQuot n 0xcccccccccccccccd 64 3 = n / 10 :=
  gm_udiv_exact_all_lt 0xcccccccccccccccd 64 3 10 (by decide) (by decide) (by decide)

theorem gm_u64_rem_10_exact (n : Nat) (hn : n < 2 ^ 64) :
    gmRem n (gmMulShiftQuot n 0xcccccccccccccccd 64 3) 10 = n % 10 := by
  unfold gmRem
  rw [gm_u64_div_10_exact n hn]
  have h := Nat.div_add_mod n 10
  rw [Nat.mul_comm] at h
  omega

/-- `u64 / 12`: `m = 0xaaaaaaaaaaaaaaab`, `s = 3` (exact for all `n < 2^64`). -/
theorem gm_u64_div_12_exact :
    ∀ n : Nat, n < 2 ^ 64 →
      gmMulShiftQuot n 0xaaaaaaaaaaaaaaab 64 3 = n / 12 :=
  gm_udiv_exact_all_lt 0xaaaaaaaaaaaaaaab 64 3 12 (by decide) (by decide) (by decide)

theorem gm_u64_rem_12_exact (n : Nat) (hn : n < 2 ^ 64) :
    gmRem n (gmMulShiftQuot n 0xaaaaaaaaaaaaaaab 64 3) 12 = n % 12 := by
  unfold gmRem
  rw [gm_u64_div_12_exact n hn]
  have h := Nat.div_add_mod n 12
  rw [Nat.mul_comm] at h
  omega

/-- `u64 / 100`: 65-bit magic `m = 2^64 + 0x47ae147ae147ae15`, `s = 7` (exact for all `n < 2^64`). -/
theorem gm_u64_div_100_exact :
    ∀ n : Nat, n < 2 ^ 64 →
      gmMulShiftQuot n (2 ^ 64 + 0x47ae147ae147ae15) 64 7 = n / 100 :=
  gm_udiv_exact_all_lt (2 ^ 64 + 0x47ae147ae147ae15) 64 7 100 (by decide) (by decide) (by decide)

/-- `u64 / 100` overflow-free hardware add-shift (`mLo = 0x47ae147ae147ae15`, `s = 7`). -/
theorem gm_u64_add_shift_div_100_exact :
    ∀ n : Nat, n < 2 ^ 64 →
      gmAddShiftQuot n 0x47ae147ae147ae15 64 7 = n / 100 :=
  gm_add_shift_udiv_exact 0x47ae147ae147ae15 64 7 100
    (by decide) (by decide) (by decide) (by decide) (by decide)

theorem gm_u64_rem_100_exact (n : Nat) (hn : n < 2 ^ 64) :
    gmRem n (gmAddShiftQuot n 0x47ae147ae147ae15 64 7) 100 = n % 100 := by
  unfold gmRem
  rw [gm_u64_add_shift_div_100_exact n hn]
  have h := Nat.div_add_mod n 100
  rw [Nat.mul_comm] at h
  omega

/-- Native `UInt64` packaging: exact `mulhi` + shift for `{3, 5, 10, 12}` and add-shift for `{7, 100}`. -/
theorem uint64_gm_div_all_representatives (n : UInt64) :
    gmMulHi 64 n.toNat 0xaaaaaaaaaaaaaaab / 2 ^ 1 = (n / 3).toNat ∧
    gmMulHi 64 n.toNat 0xcccccccccccccccd / 2 ^ 2 = (n / 5).toNat ∧
    gmAddShiftQuot n.toNat 0x2492492492492493 64 3 = (n / 7).toNat ∧
    gmMulHi 64 n.toNat 0xcccccccccccccccd / 2 ^ 3 = (n / 10).toNat ∧
    gmMulHi 64 n.toNat 0xaaaaaaaaaaaaaaab / 2 ^ 3 = (n / 12).toNat ∧
    gmAddShiftQuot n.toNat 0x47ae147ae147ae15 64 7 = (n / 100).toNat := by
  have hn : n.toNat < 2 ^ 64 := n.toBitVec.isLt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mulhi_shift_eq_div_pow2, gm_u64_div_3_exact n.toNat hn]; rfl
  · rw [mulhi_shift_eq_div_pow2, gm_u64_div_5_exact n.toNat hn]; rfl
  · rw [gm_u64_add_shift_div_7_exact n.toNat hn]; rfl
  · rw [mulhi_shift_eq_div_pow2, gm_u64_div_10_exact n.toNat hn]; rfl
  · rw [mulhi_shift_eq_div_pow2, gm_u64_div_12_exact n.toNat hn]; rfl
  · rw [gm_u64_add_shift_div_100_exact n.toNat hn]; rfl

/-! ============================================================================
    Part 3: Lemire Direct `fastmod` & `fastdiv` (2019)
    ============================================================================ -/

/-- Lemire `fastdiv(n, c, B) = (n * c) / B`. -/
def lemireFastDiv (n c B : Nat) : Nat :=
  (n * c) / B

/-- Lemire direct `fastmod(n, c, B, d) = (((n * c) % B) * d) / B`. -/
def lemireFastMod (n c B d : Nat) : Nat :=
  (((n * c) % B) * d) / B

/-- Lemire fast divisibility test `(n * c) % B < c`. -/
def lemireIsDivisible (n c B : Nat) : Bool :=
  decide ((n * c) % B < c)

/-- General Lemire `fastdiv` exactness. -/
theorem lemire_fastdiv_exact (n c B d : Nat) (hB : 0 < B) (hd : 0 < d)
    (hge : B ≤ c * d) (herr : n * (c * d - B) < B) :
    lemireFastDiv n c B = n / d := by
  unfold lemireFastDiv
  have hmul : n * c * d = n * B + n * (c * d - B) := by
    have h1 : c * d = B + (c * d - B) := (Nat.add_sub_of_le hge).symm
    calc n * c * d = n * (c * d) := Nat.mul_assoc n c d
      _ = n * (B + (c * d - B)) := congrArg (n * ·) h1
      _ = n * B + n * (c * d - B) := Nat.mul_add n B (c * d - B)
  have hlo : (n / d) * B ≤ n * c := by
    have h1 : (n / d) * d ≤ n := Nat.div_mul_le_self n d
    have h2 : (n / d) * d * c ≤ n * c := Nat.mul_le_mul_right c h1
    have h3 : (n / d) * B ≤ (n / d) * (c * d) := Nat.mul_le_mul_left (n / d) hge
    have h4 : (n / d) * (c * d) = (n / d) * d * c := by
      rw [Nat.mul_comm c d, ← Nat.mul_assoc]
    exact Nat.le_trans h3 (h4 ▸ h2)
  have hhi : n * c < (n / d + 1) * B := by
    have hlt : n < (n / d + 1) * d := by
      have := Nat.div_add_mod n d
      have := Nat.mod_lt n hd
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (n / d) d]
      omega
    have h1 : n * c * d < (n / d + 1) * B * d := by
      rw [hmul]
      have h2 : n * B + n * (c * d - B) < (n + 1) * B := by
        rw [Nat.add_mul, Nat.one_mul]
        exact Nat.add_lt_add_left herr (n * B)
      have h3 : n + 1 ≤ (n / d + 1) * d := hlt
      have h4 : (n + 1) * B ≤ (n / d + 1) * d * B := Nat.mul_le_mul_right B h3
      have h5 : (n / d + 1) * d * B = (n / d + 1) * B * d := by
        rw [Nat.mul_assoc, Nat.mul_comm d B, ← Nat.mul_assoc]
      exact Nat.lt_of_lt_of_le h2 (h5 ▸ h4)
    exact Nat.lt_of_mul_lt_mul_right h1
  have hge_div : n / d ≤ (n * c) / B := (Nat.le_div_iff_mul_le hB).mpr hlo
  have hlt_div : (n * c) / B < n / d + 1 := (Nat.div_lt_iff_lt_mul hB).mpr hhi
  omega

/-- General Lemire direct `fastmod` exactness: `(((n * c) % B) * d) / B = n % d`. -/
theorem lemire_fastmod_exact (n c B d : Nat) (hB : 0 < B) (hd : 0 < d)
    (hge : B ≤ c * d) (herr : n * (c * d - B) < B) :
    lemireFastMod n c B d = n % d := by
  unfold lemireFastMod
  have hq : (n * c) / B = n / d := lemire_fastdiv_exact n c B d hB hd hge herr
  have hlow : ((n * c) % B) * d = (n % d) * B + n * (c * d - B) := by
    have hdm : B * ((n * c) / B) + (n * c) % B = n * c := Nat.div_add_mod (n * c) B
    rw [hq] at hdm
    have h1 : B * (n / d) * d + ((n * c) % B) * d = n * c * d := by
      rw [← Nat.add_mul, hdm]
    have h2 : n * c * d = n * B + n * (c * d - B) := by
      have hcd : c * d = B + (c * d - B) := (Nat.add_sub_of_le hge).symm
      calc n * c * d = n * (c * d) := Nat.mul_assoc n c d
        _ = n * (B + (c * d - B)) := congrArg (n * ·) hcd
        _ = n * B + n * (c * d - B) := Nat.mul_add n B (c * d - B)
    have h3 : n * B = B * (n / d) * d + (n % d) * B := by
      have hnd : d * (n / d) + n % d = n := Nat.div_add_mod n d
      calc n * B = (d * (n / d) + n % d) * B := congrArg (· * B) hnd.symm
        _ = d * (n / d) * B + (n % d) * B := Nat.add_mul _ _ _
        _ = B * (n / d) * d + (n % d) * B := by
          have : d * (n / d) * B = B * (n / d) * d := by
            rw [Nat.mul_comm d (n / d), Nat.mul_assoc, Nat.mul_comm d B, ← Nat.mul_assoc,
                Nat.mul_comm (n / d) B]
          rw [this]
    omega
  rw [hlow, Nat.add_comm, Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt herr, Nat.zero_add]

/-- Lemire fast divisibility test `(n * c) % B < c ↔ n % d = 0`. -/
theorem lemire_is_divisible_iff (n c B d : Nat) (hB : 0 < B) (hd : 0 < d)
    (hge : B ≤ c * d) (herr : n * (c * d - B) < B) :
    (n * c) % B < c ↔ n % d = 0 := by
  constructor
  · intro hlt
    have h1 : ((n * c) % B) * d < c * d := Nat.mul_lt_mul_of_pos_right hlt hd
    have hlow : ((n * c) % B) * d = (n % d) * B + n * (c * d - B) := by
      have hq : (n * c) / B = n / d := lemire_fastdiv_exact n c B d hB hd hge herr
      have hdm : B * ((n * c) / B) + (n * c) % B = n * c := Nat.div_add_mod (n * c) B
      rw [hq] at hdm
      have ha : B * (n / d) * d + ((n * c) % B) * d = n * c * d := by
        rw [← Nat.add_mul, hdm]
      have hb : n * c * d = n * B + n * (c * d - B) := by
        have hcd : c * d = B + (c * d - B) := (Nat.add_sub_of_le hge).symm
        calc n * c * d = n * (c * d) := Nat.mul_assoc n c d
          _ = n * (B + (c * d - B)) := congrArg (n * ·) hcd
          _ = n * B + n * (c * d - B) := Nat.mul_add n B (c * d - B)
      have hc : n * B = B * (n / d) * d + (n % d) * B := by
        have hnd : d * (n / d) + n % d = n := Nat.div_add_mod n d
        calc n * B = (d * (n / d) + n % d) * B := congrArg (· * B) hnd.symm
          _ = d * (n / d) * B + (n % d) * B := Nat.add_mul _ _ _
          _ = B * (n / d) * d + (n % d) * B := by
            have : d * (n / d) * B = B * (n / d) * d := by
              rw [Nat.mul_comm d (n / d), Nat.mul_assoc, Nat.mul_comm d B, ← Nat.mul_assoc,
                  Nat.mul_comm (n / d) B]
            rw [this]
      omega
    have hcd_le : c * d ≤ B + (c * d - B) := by omega
    by_cases hzero : n % d = 0
    · exact hzero
    · exfalso
      have hge1 : 1 ≤ n % d := Nat.pos_of_ne_zero hzero
      have hB_le : B ≤ (n % d) * B := by
        simpa [Nat.one_mul] using Nat.mul_le_mul_right B hge1
      have hne : n ≠ 0 := by
        intro hz
        subst hz
        simp at hzero
      have hge_err : c * d - B ≤ n * (c * d - B) := by
        simpa [Nat.one_mul] using Nat.mul_le_mul_right (c * d - B) (Nat.pos_of_ne_zero hne)
      omega
  · intro hzero
    have hlow : ((n * c) % B) * d = n * (c * d - B) := by
      have hq : (n * c) / B = n / d := lemire_fastdiv_exact n c B d hB hd hge herr
      have hdm : B * ((n * c) / B) + (n * c) % B = n * c := Nat.div_add_mod (n * c) B
      rw [hq] at hdm
      have ha : B * (n / d) * d + ((n * c) % B) * d = n * c * d := by
        rw [← Nat.add_mul, hdm]
      have hb : n * c * d = n * B + n * (c * d - B) := by
        have hcd : c * d = B + (c * d - B) := (Nat.add_sub_of_le hge).symm
        calc n * c * d = n * (c * d) := Nat.mul_assoc n c d
          _ = n * (B + (c * d - B)) := congrArg (n * ·) hcd
          _ = n * B + n * (c * d - B) := Nat.mul_add n B (c * d - B)
      have hc : n * B = B * (n / d) * d := by
        have hnd : d * (n / d) = n := by
          have := Nat.div_add_mod n d
          omega
        calc n * B = d * (n / d) * B := congrArg (· * B) hnd.symm
          _ = B * (n / d) * d := by
            rw [Nat.mul_comm d (n / d), Nat.mul_assoc, Nat.mul_comm d B, ← Nat.mul_assoc,
                Nat.mul_comm (n / d) B]
      omega
    have hlt_cd : ((n * c) % B) * d < c * d := by
      rw [hlow]
      exact Nat.lt_of_lt_of_le herr hge
    exact Nat.lt_of_mul_lt_mul_right hlt_cd

/-- General 32-bit Lemire `fastmod` & `fastdiv` theorem with `B = 2^64` and `c = ceil(2^64 / d)`. -/
theorem lemire_fastmod_u32_exact (n d : Nat) (hn : n < 2 ^ 32) (hd1 : 0 < d) (hd2 : d ≤ 2 ^ 32) :
    let c := (2 ^ 64 + d - 1) / d
    lemireFastMod n c (2 ^ 64) d = n % d ∧ lemireFastDiv n c (2 ^ 64) = n / d := by
  intro c
  have hB : 0 < 2 ^ 64 := Nat.two_pow_pos 64
  have hge : 2 ^ 64 ≤ c * d := by
    have hdm := Nat.div_add_mod (2 ^ 64 + d - 1) d
    have hml := Nat.mod_lt (2 ^ 64 + d - 1) hd1
    have : c * d = d * ((2 ^ 64 + d - 1) / d) := Nat.mul_comm _ _
    omega
  have hle_err : c * d - 2 ^ 64 < d := by
    have hdm := Nat.div_add_mod (2 ^ 64 + d - 1) d
    have : c * d = d * ((2 ^ 64 + d - 1) / d) := Nat.mul_comm _ _
    omega
  have herr : n * (c * d - 2 ^ 64) < 2 ^ 64 := by
    have h1 : n * (c * d - 2 ^ 64) ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    exact Nat.lt_of_le_of_lt h1 (by decide)
  exact ⟨lemire_fastmod_exact n c (2 ^ 64) d hB hd1 hge herr,
         lemire_fastdiv_exact n c (2 ^ 64) d hB hd1 hge herr⟩

/-! ### Representative `u32` Lemire Direct `fastmod` & `fastdiv` (`3, 5, 7, 10, 12, 100`) -/

theorem lemire_u32_3_exact (n : Nat) (hn : n < 2 ^ 32) :
    lemireFastMod n 0x5555555555555556 (2 ^ 64) 3 = n % 3 ∧
    lemireFastDiv n 0x5555555555555556 (2 ^ 64) = n / 3 :=
  lemire_fastmod_u32_exact n 3 hn (by decide) (by decide)

theorem lemire_u32_5_exact (n : Nat) (hn : n < 2 ^ 32) :
    lemireFastMod n 0x3333333333333334 (2 ^ 64) 5 = n % 5 ∧
    lemireFastDiv n 0x3333333333333334 (2 ^ 64) = n / 5 :=
  lemire_fastmod_u32_exact n 5 hn (by decide) (by decide)

theorem lemire_u32_7_exact (n : Nat) (hn : n < 2 ^ 32) :
    lemireFastMod n 0x2492492492492493 (2 ^ 64) 7 = n % 7 ∧
    lemireFastDiv n 0x2492492492492493 (2 ^ 64) = n / 7 :=
  lemire_fastmod_u32_exact n 7 hn (by decide) (by decide)

theorem lemire_u32_10_exact (n : Nat) (hn : n < 2 ^ 32) :
    lemireFastMod n 0x199999999999999a (2 ^ 64) 10 = n % 10 ∧
    lemireFastDiv n 0x199999999999999a (2 ^ 64) = n / 10 :=
  lemire_fastmod_u32_exact n 10 hn (by decide) (by decide)

theorem lemire_u32_12_exact (n : Nat) (hn : n < 2 ^ 32) :
    lemireFastMod n 0x1555555555555556 (2 ^ 64) 12 = n % 12 ∧
    lemireFastDiv n 0x1555555555555556 (2 ^ 64) = n / 12 :=
  lemire_fastmod_u32_exact n 12 hn (by decide) (by decide)

theorem lemire_u32_100_exact (n : Nat) (hn : n < 2 ^ 32) :
    lemireFastMod n 0x028f5c28f5c28f5d (2 ^ 64) 100 = n % 100 ∧
    lemireFastDiv n 0x028f5c28f5c28f5d (2 ^ 64) = n / 100 :=
  lemire_fastmod_u32_exact n 100 hn (by decide) (by decide)

/-! ============================================================================
    Part 4: Signed Constant Division (`Int.tdiv` / `Int.tmod`) via Magic `(m, s)`
    ============================================================================ -/

/-- Granlund-Montgomery signed constant division (truncation toward zero):
      `q = floor((n * m) / 2^(W + s)) + (if n < 0 then 1 else 0)`.
    In hardware, `floor((n * m) / 2^(W + s))` is `smulh(n, m) >>>s s` and
    `(if n < 0 then 1 else 0)` is `n >>>u (W - 1)`. -/
def gmSignedQuot (n m : Int) (W s : Nat) : Int :=
  (n * m) / (2 ^ (W + s) : Int) + (if n < 0 then 1 else 0)

/-- Signed add-`n` hardware form for magic multipliers `2^(W-1) ≤ m < 2^W`
    where `mS = m - 2^W < 0` fits in signed `W`-bit two's complement:
      `q = ((smulh(n, mS) + n) >>>s s) + (if n < 0 then 1 else 0)`. -/
def gmSignedAddNQuot (n mS : Int) (W s : Nat) : Int :=
  (((n * mS) / (2 ^ W : Int) + n) / (2 ^ s : Int)) + (if n < 0 then 1 else 0)

/-- Signed remainder `n - q * d`. -/
def gmSignedRem (n q d : Int) : Int :=
  n - q * d

private theorem int_pow2_pos (k : Nat) : (0 : Int) < (2 ^ k : Int) := by
  have h : (0 : Nat) < 2 ^ k := Nat.two_pow_pos k
  exact_mod_cast h

private theorem int_ediv_eq_of_bounds {a B q : Int} (hB : 0 < B)
    (hlo : q * B ≤ a) (hhi : a < (q + 1) * B) :
    a / B = q := by
  have h1 : B * (a / B) + a % B = a := Int.mul_ediv_add_emod a B
  have h2 : 0 ≤ a % B := Int.emod_nonneg a (Int.ne_of_gt hB)
  have h3 : a % B < B := Int.emod_lt_of_pos a hB
  have hlo' : q * B < (a / B + 1) * B := by
    have : B * (a / B) = (a / B) * B := Int.mul_comm _ _
    have : (a / B + 1) * B = (a / B) * B + B := by rw [Int.add_mul, Int.one_mul]
    omega
  have hhi' : (a / B) * B < (q + 1) * B := by
    have : B * (a / B) = (a / B) * B := Int.mul_comm _ _
    omega
  have hq1 : q < a / B + 1 := Int.lt_of_mul_lt_mul_right hlo' (Int.le_of_lt hB)
  have hq2 : a / B < q + 1 := Int.lt_of_mul_lt_mul_right hhi' (Int.le_of_lt hB)
  omega

/-- Core Granlund-Montgomery signed constant division soundness theorem (truncation toward zero):
    For any `W ≥ 1`, positive divisor `d > 0`, magic multiplier `m > 0`, shift `s`, and `B = 2^(W + s)`:
    if `1 ≤ m * d - B` and `2^(W - 1) * (m * d - B) ≤ B`, then for ALL signed `W`-bit integers
    `-2^(W - 1) ≤ n < 2^(W - 1)`, `gmSignedQuot n m W s = n.tdiv d`. -/
theorem gm_sdiv_exact (W s : Nat) (d m : Int)
    (_hW : 1 ≤ W) (hd : 0 < d)
    (he_pos : 1 ≤ m * d - (2 ^ (W + s) : Int))
    (hmax : (2 ^ (W - 1) : Int) * (m * d - (2 ^ (W + s) : Int)) ≤ (2 ^ (W + s) : Int)) :
    ∀ n : Int, -(2 ^ (W - 1) : Int) ≤ n → n < (2 ^ (W - 1) : Int) →
      gmSignedQuot n m W s = n.tdiv d := by
  intro n hlo_n hhi_n
  unfold gmSignedQuot
  let B : Int := (2 ^ (W + s) : Int)
  have hB : 0 < B := int_pow2_pos (W + s)
  have hge : B ≤ m * d := by omega
  by_cases hn : 0 ≤ n
  · -- Non-negative branch: `n ≥ 0`, `if n < 0 then 1 else 0 = 0`, `n.tdiv d = n / d`
    have hnot : ¬ (n < 0) := by omega
    simp only [hnot, ↓reduceIte, Int.add_zero]
    have htdiv : n.tdiv d = n / d := Int.tdiv_eq_ediv_of_nonneg hn
    rw [htdiv]
    let q := n / d
    let r := n % d
    have hdm : d * q + r = n := Int.mul_ediv_add_emod n d
    have hr0 : 0 ≤ r := Int.emod_nonneg n (Int.ne_of_gt hd)
    have hr_lt : r < d := Int.emod_lt_of_pos n hd
    have hmul : n * m * d = n * B + n * (m * d - B) := by
      calc n * m * d = n * (m * d) := Int.mul_assoc n m d
        _ = n * (B + (m * d - B)) := by congr 1; omega
        _ = n * B + n * (m * d - B) := Int.mul_add n B (m * d - B)
    have herr : n * (m * d - B) < B := by
      have h1 : n * (m * d - B) < (2 ^ (W - 1) : Int) * (m * d - B) :=
        Int.mul_lt_mul_of_pos_right hhi_n (by omega)
      exact Int.lt_of_lt_of_le h1 hmax
    have hlo : q * B ≤ n * m := by
      have h1 : q * B * d ≤ n * m * d := by
        have hqd : q * d ≤ n := by
          have : q * d = d * q := Int.mul_comm q d
          omega
        have hqBd : q * B * d = (q * d) * B := by
          rw [Int.mul_assoc, Int.mul_comm B d, ← Int.mul_assoc]
        have hnd : (q * d) * B ≤ n * B := Int.mul_le_mul_of_nonneg_right hqd (Int.le_of_lt hB)
        have hne : 0 ≤ n * (m * d - B) := Int.mul_nonneg hn (by omega)
        rw [hmul, hqBd]
        omega
      exact Int.le_of_mul_le_mul_right h1 hd
    have hhi : n * m < (q + 1) * B := by
      have h1 : n * m * d < (q + 1) * B * d := by
        rw [hmul]
        have hq1 : (q + 1) * B * d = (d * q + d) * B := by
          rw [Int.add_mul, Int.one_mul, Int.add_mul, Int.add_mul, Int.mul_assoc,
              Int.mul_comm B d, ← Int.mul_assoc, Int.mul_comm q d]
        have hlt_n : n + 1 ≤ d * q + d := by omega
        have hnb : (n + 1) * B ≤ (d * q + d) * B :=
          Int.mul_le_mul_of_nonneg_right hlt_n (Int.le_of_lt hB)
        have hnb2 : n * B + n * (m * d - B) < (n + 1) * B := by
          rw [Int.add_mul, Int.one_mul]
          omega
        rw [hq1]
        omega
      exact Int.lt_of_mul_lt_mul_right h1 (Int.le_of_lt hd)
    exact int_ediv_eq_of_bounds hB hlo hhi
  · -- Negative branch: `n < 0`, let `k = -n ∈ [1, 2^(W - 1)]`
    have hn_neg : n < 0 := by omega
    simp only [hn_neg, ↓reduceIte]
    let k : Int := -n
    have hk_pos : 0 < k := by omega
    have hk_le : k ≤ (2 ^ (W - 1) : Int) := by omega
    have hn_eq : n = -k := by omega
    have htdiv_neg : n.tdiv d = -(k / d) := by
      rw [hn_eq, Int.neg_tdiv, Int.tdiv_eq_ediv_of_nonneg (Int.le_of_lt hk_pos)]
    rw [htdiv_neg]
    let q := k / d
    let r := k % d
    have hdm : d * q + r = k := Int.mul_ediv_add_emod k d
    have hr0 : 0 ≤ r := Int.emod_nonneg k (Int.ne_of_gt hd)
    have hr_lt : r < d := Int.emod_lt_of_pos k hd
    have hmul : k * m * d = k * B + k * (m * d - B) := by
      calc k * m * d = k * (m * d) := Int.mul_assoc k m d
        _ = k * (B + (m * d - B)) := by congr 1; omega
        _ = k * B + k * (m * d - B) := Int.mul_add k B (m * d - B)
    have herr_pos : 0 < k * (m * d - B) := Int.mul_pos hk_pos (by omega)
    have herr_le : k * (m * d - B) ≤ B := by
      have h1 : k * (m * d - B) ≤ (2 ^ (W - 1) : Int) * (m * d - B) :=
        Int.mul_le_mul_of_nonneg_right hk_le (by omega)
      exact Int.le_trans h1 hmax
    -- Show `(-q - 1) * B ≤ n * m < (-q) * B`, i.e., `q * B < k * m ≤ (q + 1) * B`.
    have hkm_gt : q * B < k * m := by
      have h1 : q * B * d < k * m * d := by
        rw [hmul]
        have hqBd : q * B * d = (d * q) * B := by
          rw [Int.mul_assoc, Int.mul_comm B d, ← Int.mul_assoc, Int.mul_comm q d]
        have hdq_le : d * q ≤ k := by omega
        have h2 : (d * q) * B ≤ k * B := Int.mul_le_mul_of_nonneg_right hdq_le (Int.le_of_lt hB)
        rw [hqBd]
        omega
      exact Int.lt_of_mul_lt_mul_right h1 (Int.le_of_lt hd)
    have hkm_le : k * m ≤ (q + 1) * B := by
      have h1 : k * m * d ≤ (q + 1) * B * d := by
        rw [hmul]
        have hq1 : (q + 1) * B * d = (d * q + d) * B := by
          rw [Int.add_mul, Int.one_mul, Int.add_mul, Int.add_mul, Int.mul_assoc,
              Int.mul_comm B d, ← Int.mul_assoc, Int.mul_comm q d]
        have hk_le' : k + 1 ≤ d * q + d := by omega
        have h2 : (k + 1) * B ≤ (d * q + d) * B :=
          Int.mul_le_mul_of_nonneg_right hk_le' (Int.le_of_lt hB)
        have h3 : k * B + k * (m * d - B) ≤ (k + 1) * B := by
          rw [Int.add_mul, Int.one_mul]
          omega
        rw [hq1]
        omega
      exact Int.le_of_mul_le_mul_right h1 hd
    have hnm_eq : n * m = -(k * m) := by rw [hn_eq, Int.neg_mul]
    have hed : (n * m) / B = -q - 1 := by
      apply int_ediv_eq_of_bounds hB
      · rw [hnm_eq]
        have : (-q - 1) * B = -((q + 1) * B) := by
          rw [Int.sub_mul, Int.neg_mul, Int.one_mul, Int.add_mul, Int.one_mul]
          omega
        omega
      · rw [hnm_eq]
        have : (-q - 1 + 1) * B = -(q * B) := by
          have : -q - 1 + 1 = -q := by omega
          rw [this, Int.neg_mul]
        omega
    rw [hed]
    omega

/-- Exact signed remainder `n - gmSignedQuot(n, m, W, s) * d = n.tmod d`. -/
theorem gm_srem_exact (W s : Nat) (d m : Int)
    (hW : 1 ≤ W) (hd : 0 < d)
    (he_pos : 1 ≤ m * d - (2 ^ (W + s) : Int))
    (hmax : (2 ^ (W - 1) : Int) * (m * d - (2 ^ (W + s) : Int)) ≤ (2 ^ (W + s) : Int)) :
    ∀ n : Int, -(2 ^ (W - 1) : Int) ≤ n → n < (2 ^ (W - 1) : Int) →
      gmSignedRem n (gmSignedQuot n m W s) d = n.tmod d := by
  intro n hlo hhi
  unfold gmSignedRem
  rw [gm_sdiv_exact W s d m hW hd he_pos hmax n hlo hhi]
  have h := Int.mul_tdiv_add_tmod n d
  rw [Int.mul_comm] at h
  omega

/-- Signed reconstruction identity `q * d + gmSignedRem(n, q, d) = n`. -/
theorem gm_sdiv_mul_add_rem (n q d : Int) :
    q * d + gmSignedRem n q d = n := by
  unfold gmSignedRem
  omega

/-- Hardware equivalence for the signed add-`n` form (`mS = m - 2^W < 0`):
    `(((n * (m - 2^W)) / 2^W + n) / 2^s) + (if n < 0 then 1 else 0) = gmSignedQuot n m W s`. -/
theorem gm_sdiv_add_n_eq (n m : Int) (W s : Nat) :
    gmSignedAddNQuot n (m - (2 ^ W : Int)) W s = gmSignedQuot n m W s := by
  unfold gmSignedAddNQuot gmSignedQuot
  have hW : (0 : Int) < (2 ^ W : Int) := int_pow2_pos W
  have hinner : (n * (m - (2 ^ W : Int))) / (2 ^ W : Int) + n = (n * m) / (2 ^ W : Int) := by
    have hmul : n * m = n * (m - (2 ^ W : Int)) + n * (2 ^ W : Int) := by
      rw [Int.mul_sub]
      omega
    rw [hmul, Int.add_mul_ediv_right _ _ (Int.ne_of_gt hW)]
  rw [hinner]
  have hcomp : ((n * m) / (2 ^ W : Int)) / (2 ^ s : Int) = (n * m) / (2 ^ (W + s) : Int) := by
    rw [Int.ediv_ediv_of_nonneg (Int.le_of_lt hW)]
    have hpow : ((2 ^ W : Int) * (2 ^ s : Int)) = (2 ^ (W + s) : Int) := by
      exact_mod_cast (Nat.pow_add 2 W s).symm
    rw [hpow]
  rw [hcomp]

theorem gm_sdiv_add_n_exact (W s : Nat) (d m : Int)
    (hW : 1 ≤ W) (hd : 0 < d)
    (he_pos : 1 ≤ m * d - (2 ^ (W + s) : Int))
    (hmax : (2 ^ (W - 1) : Int) * (m * d - (2 ^ (W + s) : Int)) ≤ (2 ^ (W + s) : Int)) :
    ∀ n : Int, -(2 ^ (W - 1) : Int) ≤ n → n < (2 ^ (W - 1) : Int) →
      gmSignedAddNQuot n (m - (2 ^ W : Int)) W s = n.tdiv d := by
  intro n hlo hhi
  rw [gm_sdiv_add_n_eq]
  exact gm_sdiv_exact W s d m hW hd he_pos hmax n hlo hhi

/-- Negative constant divisor `-d` (`d > 0`): negating the positive-divisor quotient gives `n.tdiv (-d)`. -/
theorem gm_sdiv_neg_divisor_exact (W s : Nat) (d m : Int)
    (hW : 1 ≤ W) (hd : 0 < d)
    (he_pos : 1 ≤ m * d - (2 ^ (W + s) : Int))
    (hmax : (2 ^ (W - 1) : Int) * (m * d - (2 ^ (W + s) : Int)) ≤ (2 ^ (W + s) : Int)) :
    ∀ n : Int, -(2 ^ (W - 1) : Int) ≤ n → n < (2 ^ (W - 1) : Int) →
      -(gmSignedQuot n m W s) = n.tdiv (-d) := by
  intro n hlo hhi
  rw [gm_sdiv_exact W s d m hW hd he_pos hmax n hlo hhi, Int.tdiv_neg]

/-! ### Representative `i64` Signed Divisors (`3, 5, 7, 10, 12, 100`) — Exact for ALL `i64` -/

/-- `i64 / 3`: `m = 0x5555555555555556`, `s = 0` (exact for all `-2^63 ≤ n < 2^63`). -/
theorem gm_i64_sdiv_3_exact :
    ∀ n : Int, fitsI64 n →
      gmSignedQuot n 0x5555555555555556 64 0 = n.tdiv 3 := fun n ⟨hlo, hhi⟩ =>
  gm_sdiv_exact 64 0 3 0x5555555555555556 (by decide) (by decide) (by decide) (by decide) n hlo hhi

theorem gm_i64_srem_3_exact (n : Int) (hn : fitsI64 n) :
    gmSignedRem n (gmSignedQuot n 0x5555555555555556 64 0) 3 = n.tmod 3 :=
  gm_srem_exact 64 0 3 0x5555555555555556 (by decide) (by decide) (by decide) (by decide) n hn.1 hn.2

/-- `i64 / 5`: `m = 0x6666666666666667`, `s = 1` (exact for all `-2^63 ≤ n < 2^63`). -/
theorem gm_i64_sdiv_5_exact :
    ∀ n : Int, fitsI64 n →
      gmSignedQuot n 0x6666666666666667 64 1 = n.tdiv 5 := fun n ⟨hlo, hhi⟩ =>
  gm_sdiv_exact 64 1 5 0x6666666666666667 (by decide) (by decide) (by decide) (by decide) n hlo hhi

theorem gm_i64_srem_5_exact (n : Int) (hn : fitsI64 n) :
    gmSignedRem n (gmSignedQuot n 0x6666666666666667 64 1) 5 = n.tmod 5 :=
  gm_srem_exact 64 1 5 0x6666666666666667 (by decide) (by decide) (by decide) (by decide) n hn.1 hn.2

/-- `i64 / 7`: `m = 0x4924924924924925`, `s = 1` (exact for all `-2^63 ≤ n < 2^63`). -/
theorem gm_i64_sdiv_7_exact :
    ∀ n : Int, fitsI64 n →
      gmSignedQuot n 0x4924924924924925 64 1 = n.tdiv 7 := fun n ⟨hlo, hhi⟩ =>
  gm_sdiv_exact 64 1 7 0x4924924924924925 (by decide) (by decide) (by decide) (by decide) n hlo hhi

theorem gm_i64_srem_7_exact (n : Int) (hn : fitsI64 n) :
    gmSignedRem n (gmSignedQuot n 0x4924924924924925 64 1) 7 = n.tmod 7 :=
  gm_srem_exact 64 1 7 0x4924924924924925 (by decide) (by decide) (by decide) (by decide) n hn.1 hn.2

/-- `i64 / 10`: `m = 0x6666666666666667`, `s = 2` (exact for all `-2^63 ≤ n < 2^63`). -/
theorem gm_i64_sdiv_10_exact :
    ∀ n : Int, fitsI64 n →
      gmSignedQuot n 0x6666666666666667 64 2 = n.tdiv 10 := fun n ⟨hlo, hhi⟩ =>
  gm_sdiv_exact 64 2 10 0x6666666666666667 (by decide) (by decide) (by decide) (by decide) n hlo hhi

theorem gm_i64_srem_10_exact (n : Int) (hn : fitsI64 n) :
    gmSignedRem n (gmSignedQuot n 0x6666666666666667 64 2) 10 = n.tmod 10 :=
  gm_srem_exact 64 2 10 0x6666666666666667 (by decide) (by decide) (by decide) (by decide) n hn.1 hn.2

/-- `i64 / 12`: `m = 0x2aaaaaaaaaaaaaab`, `s = 1` (exact for all `-2^63 ≤ n < 2^63`). -/
theorem gm_i64_sdiv_12_exact :
    ∀ n : Int, fitsI64 n →
      gmSignedQuot n 0x2aaaaaaaaaaaaaab 64 1 = n.tdiv 12 := fun n ⟨hlo, hhi⟩ =>
  gm_sdiv_exact 64 1 12 0x2aaaaaaaaaaaaaab (by decide) (by decide) (by decide) (by decide) n hlo hhi

theorem gm_i64_srem_12_exact (n : Int) (hn : fitsI64 n) :
    gmSignedRem n (gmSignedQuot n 0x2aaaaaaaaaaaaaab 64 1) 12 = n.tmod 12 :=
  gm_srem_exact 64 1 12 0x2aaaaaaaaaaaaaab (by decide) (by decide) (by decide) (by decide) n hn.1 hn.2

/-- `i64 / 100`: `m = 0xa3d70a3d70a3d70b`, `s = 6` (exact for all `-2^63 ≤ n < 2^63`). -/
theorem gm_i64_sdiv_100_exact :
    ∀ n : Int, fitsI64 n →
      gmSignedQuot n 0xa3d70a3d70a3d70b 64 6 = n.tdiv 100 := fun n ⟨hlo, hhi⟩ =>
  gm_sdiv_exact 64 6 100 0xa3d70a3d70a3d70b (by decide) (by decide) (by decide) (by decide) n hlo hhi

/-- `i64 / 100` hardware signed add-`n` form (`mS = -6640827866535438581`, `s = 6`). -/
theorem gm_i64_add_n_sdiv_100_exact :
    ∀ n : Int, fitsI64 n →
      gmSignedAddNQuot n (-6640827866535438581) 64 6 = n.tdiv 100 := by
  intro n ⟨hlo, hhi⟩
  have hm : (-6640827866535438581 : Int) = 0xa3d70a3d70a3d70b - (2 ^ 64 : Int) := by decide
  rw [hm]
  exact gm_sdiv_add_n_exact 64 6 100 0xa3d70a3d70a3d70b
    (by decide) (by decide) (by decide) (by decide) n hlo hhi

theorem gm_i64_srem_100_exact (n : Int) (hn : fitsI64 n) :
    gmSignedRem n (gmSignedAddNQuot n (-6640827866535438581) 64 6) 100 = n.tmod 100 := by
  unfold gmSignedRem
  rw [gm_i64_add_n_sdiv_100_exact n hn]
  have h := Int.mul_tdiv_add_tmod n 100
  rw [Int.mul_comm] at h
  omega

/-! ============================================================================
    Part 5: Explicit Fail-Closed Negative-Control Counterexamples
    ============================================================================ -/

/-- Negative Control 1 (Required): When `len < 0` (`len = -1`, `i = 0`), single-compare
    unsigned bounds folding is UNSOUND: `0 ≤ i ∧ i < len` is FALSE, yet
    `i.toUInt64 < len.toUInt64` is TRUE (`0 < 2^64 - 1`). -/
theorem neg_ctrl_bounds_fold_fails_when_len_neg :
    ((-1 : Int64) < (0 : Int64)) ∧
    ¬ ((0 : Int64) ≤ (0 : Int64) ∧ (0 : Int64) < (-1 : Int64)) ∧
    ((0 : Int64).toUInt64 < (-1 : Int64).toUInt64) ∧
    singleCompareBoundsOk 0 (-1) ≠ twoCompareBoundsOk 0 (-1) := by
  decide

/-- Negative Control 2 (Universal `len < 0`): For EVERY negative `len : Int64`,
    `i = 0` witnesses failure of single-compare unsigned folding. -/
theorem neg_ctrl_bounds_fold_any_neg_len (len : Int64) (hlen : len < (0 : Int64)) :
    ¬ ((0 : Int64) ≤ (0 : Int64) ∧ (0 : Int64) < len) ∧
    ((0 : Int64).toUInt64 < len.toUInt64) := by
  constructor
  · intro ⟨_, hlt⟩
    rw [Int64.lt_iff_toInt_lt] at hlen hlt
    omega
  · rw [UInt64.lt_iff_toNat_lt]
    have h0 : (0 : Int64).toUInt64.toNat = 0 := rfl
    have h1 := (int64_neg_iff_half_le_toUInt64 len).mp hlen
    omega

/-- Negative Control 3: With `i = -2, len = -1`, `i.toUInt64 < len.toUInt64` is TRUE
    (`2^64 - 2 < 2^64 - 1`) even though `i < 0` and `len < 0`. -/
theorem neg_ctrl_bounds_fold_neg_i_neg_len :
    ¬ ((0 : Int64) ≤ (-2 : Int64) ∧ (-2 : Int64) < (-1 : Int64)) ∧
    ((-2 : Int64).toUInt64 < (-1 : Int64).toUInt64) := by
  decide

/-- Negative Control 4: Underestimating magic multiplier by 1 (floor instead of ceil)
    breaks exactness for `d = 3` at `n = 3`. -/
theorem neg_ctrl_gm_underestimated_magic_fails :
    gmMulShiftQuot 3 (0xaaaaaaaaaaaaaaab - 1) 64 1 ≠ 3 / 3 := by
  decide

/-- Negative Control 5: Insufficient shift `s = 2` for `u64 / 7` (`m = ceil(2^66 / 7)`)
    fails at `n = 2^64 - 3` (where `n % 7 = 6`) because `(2^64 - 3) * 6 ≥ 2^66`. -/
theorem neg_ctrl_gm_insufficient_shift_div7_fails :
    let m_bad := (2 ^ 66 + 6) / 7
    gmMulShiftQuot (2 ^ 64 - 3) m_bad 64 2 ≠ (2 ^ 64 - 3) / 7 := by
  decide

/-- Negative Control 6: Omitting the negative sign fixup (`+ 1` for `n < 0`) in signed
    division gives `-1` instead of `0` for `(-1).tdiv 3`. -/
theorem neg_ctrl_sdiv_missing_sign_fixup_fails :
    ((-1 : Int) * 0x5555555555555556) / (2 ^ 64 : Int) ≠ (-1 : Int).tdiv 3 := by
  decide

/-! ============================================================================
    Part 6: Executable Kernel-Checked Witnesses (`decide`) & Axiom Audits
    ============================================================================ -/

theorem witness_bounds_fold_boundaries :
    singleCompareBoundsOk Int64.minValue 10 = false ∧
    singleCompareBoundsOk (-1) 10 = false ∧
    singleCompareBoundsOk 0 10 = true ∧
    singleCompareBoundsOk 9 10 = true ∧
    singleCompareBoundsOk 10 10 = false ∧
    singleCompareBoundsOk Int64.maxValue 10 = false ∧
    singleCompareBoundsOk 0 0 = false ∧
    singleCompareBoundsOk Int64.maxValue Int64.maxValue = false ∧
    singleCompareBoundsOk (Int64.maxValue - 1) Int64.maxValue = true := by
  decide

theorem witness_u64_div_boundaries :
    gmMulShiftQuot (2 ^ 64 - 1) 0xaaaaaaaaaaaaaaab 64 1 = (2 ^ 64 - 1) / 3 ∧
    gmMulShiftQuot (2 ^ 64 - 1) 0xcccccccccccccccd 64 2 = (2 ^ 64 - 1) / 5 ∧
    gmAddShiftQuot (2 ^ 64 - 1) 0x2492492492492493 64 3 = (2 ^ 64 - 1) / 7 ∧
    gmMulShiftQuot (2 ^ 64 - 1) 0xcccccccccccccccd 64 3 = (2 ^ 64 - 1) / 10 ∧
    gmMulShiftQuot (2 ^ 64 - 1) 0xaaaaaaaaaaaaaaab 64 3 = (2 ^ 64 - 1) / 12 ∧
    gmAddShiftQuot (2 ^ 64 - 1) 0x47ae147ae147ae15 64 7 = (2 ^ 64 - 1) / 100 := by
  decide

theorem witness_i64_sdiv_boundaries :
    gmSignedQuot (-(2 ^ 63)) 0x5555555555555556 64 0 = (-(2 ^ 63) : Int).tdiv 3 ∧
    gmSignedQuot (-(2 ^ 63)) 0x6666666666666667 64 1 = (-(2 ^ 63) : Int).tdiv 5 ∧
    gmSignedQuot (-(2 ^ 63)) 0x4924924924924925 64 1 = (-(2 ^ 63) : Int).tdiv 7 ∧
    gmSignedQuot (-(2 ^ 63)) 0x6666666666666667 64 2 = (-(2 ^ 63) : Int).tdiv 10 ∧
    gmSignedQuot (-(2 ^ 63)) 0x2aaaaaaaaaaaaaab 64 1 = (-(2 ^ 63) : Int).tdiv 12 ∧
    gmSignedAddNQuot (-(2 ^ 63)) (-6640827866535438581) 64 6 = (-(2 ^ 63) : Int).tdiv 100 ∧
    gmSignedQuot (2 ^ 63 - 1) 0x5555555555555556 64 0 = (2 ^ 63 - 1 : Int).tdiv 3 ∧
    gmSignedAddNQuot (2 ^ 63 - 1) (-6640827866535438581) 64 6 = (2 ^ 63 - 1 : Int).tdiv 100 ∧
    gmSignedQuot (-1) 0x4924924924924925 64 1 = (-1 : Int).tdiv 7 ∧
    gmSignedQuot (-7) 0x4924924924924925 64 1 = (-7 : Int).tdiv 7 ∧
    gmSignedQuot (-8) 0x4924924924924925 64 1 = (-8 : Int).tdiv 7 := by
  decide

theorem witness_lemire_u32_boundaries :
    lemireFastMod (2 ^ 32 - 1) 0x5555555555555556 (2 ^ 64) 3 = (2 ^ 32 - 1) % 3 ∧
    lemireFastMod (2 ^ 32 - 1) 0x3333333333333334 (2 ^ 64) 5 = (2 ^ 32 - 1) % 5 ∧
    lemireFastMod (2 ^ 32 - 1) 0x2492492492492493 (2 ^ 64) 7 = (2 ^ 32 - 1) % 7 ∧
    lemireFastMod (2 ^ 32 - 1) 0x199999999999999a (2 ^ 64) 10 = (2 ^ 32 - 1) % 10 ∧
    lemireFastMod (2 ^ 32 - 1) 0x1555555555555556 (2 ^ 64) 12 = (2 ^ 32 - 1) % 12 ∧
    lemireFastMod (2 ^ 32 - 1) 0x028f5c28f5c28f5d (2 ^ 64) 100 = (2 ^ 32 - 1) % 100 := by
  decide

end ZedVerify.FastRemLemireSound
