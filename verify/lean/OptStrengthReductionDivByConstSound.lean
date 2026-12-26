/-
  Wave 69 — Formal Zero-Trust Lean 4.36 Soundness Proof
  Repository: ZedPL/zedc
  Module: verify/lean/OptStrengthReductionDivByConstSound.lean

  Strength Reduction of Division by Compile-Time Constant (Granlund-Montgomery):
  Formalizes unsigned and signed 64-bit integer division and remainder by a
  nonzero compile-time constant via fixed-point magic multiplier + shift,
  proving bit-exact equality to Euclidean (`Nat.div` / `Nat.mod`) and
  truncating (`Int.tdiv` / `Int.tmod`) division across the full 64-bit domain:
    1. 64-bit unsigned (`u64`) and signed (`i64`) domain bounds & `mulhi` models
    2. General Granlund-Montgomery unsigned theorem for arbitrary width/bound
    3. Full 64-bit unsigned lowering:
       - Power-of-two shift (`d = 2^k`)
       - Standard 64-bit multiply-high + shift (`m < 2^64`)
       - Overflowing 65-bit add-shift lowering (`2^64 ≤ m < 2^65`, e.g. `d = 7`)
         with proven overflow-free / underflow-free `u64` intermediates
    4. Constructive existence of valid `(m, s)` for every `d ∈ [1, 2^64 - 1]`
    5. Full 64-bit signed truncating division (`Int.tdiv`) lowering:
       - Power-of-two signed bias + arithmetic right shift (`d = 2^k`)
       - Positive non-power-of-two (`d ≥ 2`): `mulhiI64` (standard & add-`n`)
         + arithmetic right shift + sign-bit correction, with `i64` range safety
         and the exact optimal bound `(m * d - 2^s) * 2^63 ≤ 2^s`
       - Negative non-power-of-two (`d ≤ -2`): negated multiplier + shift + sign fix
         with the strictly tighter bound `(m * d - 2^s) * 2^63 < 2^s` required at `I64_MIN`
    6. Remainder lowering (`n - q * d`) soundness for both `u64` and `i64`
    7. Concrete lowering pass (`DivPlan` / `evalUPlan` / `evalSPlan`), certified
       constants (`3, 7, 10, -5, 8`), and 7 negative-control counterexample theorems

  Verify: lean --trust=0 -DwarningAsError=true verify/lean/OptStrengthReductionDivByConstSound.lean
-/

namespace ZedVerify.OptStrengthReductionDivByConstSound

/-! ## Section 1: 64-bit Domains, Bit-Width Constants, and Hardware Helpers -/

def W64 : Nat := 64
def U64_MOD : Nat := 2 ^ 64
def U64_MAX : Nat := U64_MOD - 1
def I64_HALF : Int := (2 ^ 63 : Nat)
def I64_MIN : Int := -I64_HALF
def I64_MAX : Int := I64_HALF - 1
def I64_MOD : Int := (2 ^ 64 : Nat)

def fitsU64 (n : Nat) : Prop := n ≤ U64_MAX
def fitsI64 (n : Int) : Prop := I64_MIN ≤ n ∧ n ≤ I64_MAX

/-- Unsigned 64×64 -> upper 64 bits (`mulhu` / `umulh`). -/
def mulhiU64 (n m : Nat) : Nat := (n * m) / U64_MOD

/-- Signed 64×64 -> upper 64 bits (exact floor division by 2^64, matching `imul` high). -/
def mulhiI64 (n m : Int) : Int := (n * m) / I64_MOD

/-- Arithmetic right shift of a signed integer by `k` bits (floor division by 2^k). -/
def ashr (x : Int) (k : Nat) : Int := x / ((2 ^ k : Nat) : Int)

/-- Unsigned sign-bit extraction: `1` if `n < 0`, `0` otherwise. -/
def negSignBit (n : Int) : Int := if n < 0 then 1 else 0

/-- Positive sign-bit extraction: `1` if `n > 0`, `0` otherwise. -/
def posSignBit (n : Int) : Int := if 0 < n then 1 else 0

theorem u64_mod_pos : 0 < U64_MOD := by decide
theorem i64_mod_pos : (0 : Int) < I64_MOD := by decide
theorem pow2_pos_nat (k : Nat) : 0 < 2 ^ k := Nat.two_pow_pos k
theorem pow2_pos_int (k : Nat) : (0 : Int) < ((2 ^ k : Nat) : Int) :=
  Int.natCast_pos.mpr (Nat.two_pow_pos k)

/-- Chained Euclidean floor division for positive first divisor. -/
theorem int_ediv_ediv_pos (a : Int) {b : Int} (c : Int) (hb : 0 < b) :
    (a / b) / c = a / (b * c) := by
  rw [Int.ediv_ediv]
  have hnot : ¬ (b < 0 ∧ ¬ c ∣ a / b) := by intro h; omega
  simp [hnot]

/-- Floor division characterization: `q * B ≤ x < (q + 1) * B → x / B = q`. -/
theorem int_ediv_eq_of_bounds {x q B : Int} (hB : 0 < B)
    (hlo : q * B ≤ x) (hhi : x < (q + 1) * B) : x / B = q := by
  have hx : x = B * q + (x - B * q) := by omega
  have hcomm : B * q = q * B := Int.mul_comm B q
  have hdist : (q + 1) * B = q * B + B := by rw [Int.add_mul, Int.one_mul]
  have hr0 : 0 ≤ x - B * q := by omega
  have hr1 : x - B * q < B := by omega
  rw [hx, Int.mul_add_ediv_left _ _ (by omega), Int.ediv_eq_zero_of_lt hr0 hr1]
  omega

/-! ## Section 2: General Granlund-Montgomery Unsigned Division Theorem -/

/-- Precondition certifying that unsigned `(m, s)` is exact for divisor `d` on `[0, nMax]`. -/
structure UMagicSpec (d m s nMax : Nat) : Prop where
  d_pos : 0 < d
  lower : 2 ^ s ≤ m * d
  error_bound : (m * d - 2 ^ s) * nMax < 2 ^ s

/-- Core Granlund-Montgomery unsigned soundness theorem (arbitrary width and bound). -/
theorem granlund_montgomery_unsigned_exact {d m s nMax n : Nat}
    (hspec : UMagicSpec d m s nMax) (hn : n ≤ nMax) :
    (m * n) / 2 ^ s = n / d := by
  have hpow : 0 < 2 ^ s := pow2_pos_nat s
  let q := n / d
  let r := n % d
  let e := m * d - 2 ^ s
  have hmd : m * d = 2 ^ s + e := by have := hspec.lower; omega
  have hdiv : d * q + r = n := Nat.div_add_mod n d
  have hr : r < d := Nat.mod_lt n hspec.d_pos
  have hlo : q * 2 ^ s ≤ m * n := by
    have h1 : q * 2 ^ s ≤ q * (m * d) := Nat.mul_le_mul_left q hspec.lower
    have h2 : q * (m * d) = m * (d * q) := by
      rw [Nat.mul_comm q (m * d), Nat.mul_assoc, Nat.mul_comm d q]
    have h3 : m * (d * q) ≤ m * n := Nat.mul_le_mul_left m (by omega)
    omega
  have hhi : m * n < (q + 1) * 2 ^ s := by
    have hen : e * n < 2 ^ s :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_left e hn) hspec.error_bound
    have hexpand : d * (m * n) = 2 ^ s * n + e * n := by
      rw [← Nat.mul_assoc, Nat.mul_comm d m, hmd, Nat.add_mul]
    have hn_le : n + 1 ≤ (q + 1) * d := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm q d]; omega
    have hstep1 : 2 ^ s * n + e * n < 2 ^ s * (n + 1) := by
      rw [Nat.mul_add, Nat.mul_one]; omega
    have hstep2 : 2 ^ s * (n + 1) ≤ 2 ^ s * ((q + 1) * d) :=
      Nat.mul_le_mul_left (2 ^ s) hn_le
    have hcomm : 2 ^ s * ((q + 1) * d) = d * ((q + 1) * 2 ^ s) := by
      rw [Nat.mul_comm (q + 1) d, ← Nat.mul_assoc, Nat.mul_comm (2 ^ s) d, Nat.mul_assoc,
          Nat.mul_comm (2 ^ s) (q + 1)]
    exact Nat.lt_of_mul_lt_mul_left (by omega : d * (m * n) < d * ((q + 1) * 2 ^ s))
  have hq_le : q ≤ (m * n) / 2 ^ s := (Nat.le_div_iff_mul_le hpow).mpr hlo
  have hq_lt : (m * n) / 2 ^ s < q + 1 := (Nat.div_lt_iff_lt_mul hpow).mpr hhi
  omega

/-! ## Section 3: Full 64-bit Unsigned Lowerings (Power-of-Two, Standard, Add-Shift) -/

/-- Power-of-two unsigned division reduces to a single logical right shift. -/
theorem udiv_pow2_sound (n k : Nat) : n >>> k = n / 2 ^ k :=
  Nat.shiftRight_eq_div_pow n k

/-- Standard 64-bit unsigned lowering (`m < 2^64`): `(mulhiU64 n m) >>> l = n / d`. -/
theorem udiv_mulhi_shift_sound {d m l n : Nat}
    (hspec : UMagicSpec d m (W64 + l) U64_MAX) (hn : fitsU64 n) :
    (mulhiU64 n m) >>> l = n / d := by
  rw [Nat.shiftRight_eq_div_pow, mulhiU64, Nat.div_div_eq_div_mul]
  have hpow : U64_MOD * 2 ^ l = 2 ^ (W64 + l) := by unfold U64_MOD W64; rw [Nat.pow_add]
  rw [hpow, Nat.mul_comm n m]
  exact granlund_montgomery_unsigned_exact hspec hn

/-- Overflowing 65-bit multiplier add-shift lowering (`m = 2^64 + mLo`, `mLo < 2^64`, `l ≥ 1`):
    `t = mulhiU64 n mLo`; `(((n - t) >>> 1) + t) >>> (l - 1) = n / d`. -/
def udivAddShiftEval (n mLo l : Nat) : Nat :=
  let t := mulhiU64 n mLo
  (((n - t) >>> 1) + t) >>> (l - 1)

/-- Intermediate no-underflow and no-overflow invariants for 65-bit unsigned add-shift. -/
theorem udivAddShift_no_overflow {n mLo : Nat} (hn : fitsU64 n) (hm : mLo < U64_MOD) :
    mulhiU64 n mLo ≤ n ∧ ((n - mulhiU64 n mLo) >>> 1) + mulhiU64 n mLo ≤ U64_MAX := by
  have ht : mulhiU64 n mLo ≤ n := by
    unfold mulhiU64
    have h1 : n * mLo ≤ n * U64_MOD := Nat.mul_le_mul_left n (Nat.le_of_lt hm)
    have h2 : (n * mLo) / U64_MOD ≤ (n * U64_MOD) / U64_MOD := Nat.div_le_div_right h1
    rw [Nat.mul_div_cancel n u64_mod_pos] at h2; exact h2
  refine ⟨ht, ?_⟩
  rw [Nat.shiftRight_eq_div_pow]
  unfold fitsU64 at hn; omega

/-- Exact soundness of the 65-bit overflowing unsigned add-shift lowering across all `u64`. -/
theorem udiv_add_shift_sound {d mLo l n : Nat}
    (hl : 1 ≤ l) (hm : mLo < U64_MOD)
    (hspec : UMagicSpec d (U64_MOD + mLo) (W64 + l) U64_MAX)
    (hn : fitsU64 n) :
    udivAddShiftEval n mLo l = n / d := by
  have ht_le : mulhiU64 n mLo ≤ n := (udivAddShift_no_overflow hn hm).1
  unfold udivAddShiftEval; dsimp only
  let t := mulhiU64 n mLo
  change (((n - t) >>> 1) + t) >>> (l - 1) = n / d
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  have havg : (n - t) / 2 ^ 1 + t = (n + t) / 2 := by
    have h1 : (n - t) + 2 * t = n + t := by omega
    have h2 : ((n - t) + 2 * t) / 2 = (n - t) / 2 + t := by
      rw [Nat.mul_comm 2 t, Nat.add_mul_div_right _ _ (by decide)]
    simpa [h1] using h2.symm
  rw [havg, Nat.div_div_eq_div_mul]
  have hlpow : 2 * 2 ^ (l - 1) = 2 ^ l := by
    have h1 : 1 + (l - 1) = l := by omega
    calc 2 * 2 ^ (l - 1) = 2 ^ 1 * 2 ^ (l - 1) := by simp
      _ = 2 ^ (1 + (l - 1)) := (Nat.pow_add 2 1 (l - 1)).symm
      _ = 2 ^ l := by rw [h1]
  rw [hlpow]
  have hnt : n + t = (n * (U64_MOD + mLo)) / U64_MOD := by
    change n + (n * mLo) / U64_MOD = (n * (U64_MOD + mLo)) / U64_MOD
    rw [Nat.mul_add, Nat.add_comm (n * U64_MOD) (n * mLo),
        Nat.add_mul_div_right _ _ u64_mod_pos, Nat.add_comm]
  rw [hnt, Nat.div_div_eq_div_mul]
  have hpow : U64_MOD * 2 ^ l = 2 ^ (W64 + l) := by unfold U64_MOD W64; rw [Nat.pow_add]
  rw [hpow, Nat.mul_comm n (U64_MOD + mLo)]
  exact granlund_montgomery_unsigned_exact hspec hn

/-- Constructive existence: for every `d ∈ [1, 2^64 - 1]` and shift `l` with `d ≤ 2^l`,
    `m = ceil(2^(64 + l) / d)` satisfies `UMagicSpec d m (64 + l) U64_MAX`. -/
theorem udiv_magic_exists {d l : Nat} (hd : 0 < d) (hl : d ≤ 2 ^ l) :
    UMagicSpec d ((2 ^ (W64 + l) + d - 1) / d) (W64 + l) U64_MAX := by
  let B := 2 ^ (W64 + l)
  let m := (B + d - 1) / d
  have hdiv : d * m + (B + d - 1) % d = B + d - 1 := Nat.div_add_mod (B + d - 1) d
  have hrem : (B + d - 1) % d < d := Nat.mod_lt (B + d - 1) hd
  have hcomm : m * d = d * m := Nat.mul_comm m d
  have hlo : B ≤ m * d := by rw [hcomm]; omega
  have hdm_lt : d * m < B + d := by
    have hB : 0 < B := pow2_pos_nat (W64 + l)
    have h1 : d * m ≤ B + d - 1 := by omega
    omega
  have herr_lt_d : m * d - B < d := by
    rw [hcomm]
    exact Nat.sub_lt_left_of_lt_add (by rw [← hcomm]; exact hlo) hdm_lt
  have herr_bound : (m * d - B) * U64_MAX < B := by
    have h1 : (m * d - B) * U64_MAX ≤ (d - 1) * U64_MAX :=
      Nat.mul_le_mul_right U64_MAX (by omega)
    have h2 : (d - 1) * U64_MAX < d * U64_MOD := by
      have hU : U64_MAX < U64_MOD := by decide
      calc (d - 1) * U64_MAX ≤ d * U64_MAX := Nat.mul_le_mul_right U64_MAX (by omega)
        _ < d * U64_MOD := Nat.mul_lt_mul_of_pos_left hU hd
    have h3 : d * U64_MOD ≤ 2 ^ l * U64_MOD := Nat.mul_le_mul_right U64_MOD hl
    have h4 : 2 ^ l * U64_MOD = B := by
      change 2 ^ l * 2 ^ 64 = 2 ^ (64 + l); rw [Nat.pow_add, Nat.mul_comm]
    omega
  exact ⟨hd, hlo, herr_bound⟩

/-! ## Section 4: Signed 64-bit Truncating Division (`Int.tdiv`) Soundness -/

/-- Optimal precondition certifying signed Granlund-Montgomery `(m, s)` for positive
    non-power-of-two `d ≥ 2`. The non-strict `error_bound : (m * d - 2^s) * 2^63 ≤ 2^s`
    is exact (e.g. `d = 3, s = 64` achieves equality at `n = I64_MIN`). -/
structure SMagicPosSpec (d m s : Nat) : Prop where
  d_ge2 : 2 ≤ d
  m_pos : 0 < m
  strict_excess : 2 ^ s < m * d
  error_bound : (m * d - 2 ^ s) * (2 ^ 63) ≤ 2 ^ s

/-- Tighter precondition for negative non-power-of-two divisors `-(d : Int)` (`d ≥ 2`),
    requiring strict `<` so `n = I64_MIN` does not round up by 1. -/
structure SMagicNegSpec (d m s : Nat) : Prop where
  d_ge2 : 2 ≤ d
  m_pos : 0 < m
  strict_excess : 2 ^ s < m * d
  error_bound_strict : (m * d - 2 ^ s) * (2 ^ 63) < 2 ^ s

/-- Core signed Granlund-Montgomery theorem for positive non-power-of-two `d ≥ 2` across all `i64`. -/
theorem granlund_montgomery_signed_pos_exact {d m s : Nat} {n : Int}
    (hspec : SMagicPosSpec d m s) (hn : fitsI64 n) :
    ashr ((m : Int) * n) s + negSignBit n = Int.tdiv n (d : Int) := by
  have hB : (0 : Int) < ((2 ^ s : Nat) : Int) := pow2_pos_int s
  have hd_pos : 0 < d := by have := hspec.d_ge2; omega
  by_cases hnonneg : 0 ≤ n
  · have hneg_bit : negSignBit n = 0 := by unfold negSignBit; split <;> omega
    rw [hneg_bit, Int.add_zero]
    let k : Nat := n.toNat
    have hn_eq : n = (k : Int) := (Int.toNat_of_nonneg hnonneg).symm
    have hk : k ≤ 2 ^ 63 - 1 := by unfold fitsI64 I64_MAX I64_HALF at hn; omega
    have herr_lt : (m * d - 2 ^ s) * (2 ^ 63 - 1) < 2 ^ s := by
      have he_pos : 0 < m * d - 2 ^ s := by have := hspec.strict_excess; omega
      have hsub : (m * d - 2 ^ s) * (2 ^ 63 - 1) + (m * d - 2 ^ s) =
                  (m * d - 2 ^ s) * (2 ^ 63) := by
        have h1 : (2 ^ 63 - 1) + 1 = 2 ^ 63 := by decide
        calc (m * d - 2 ^ s) * (2 ^ 63 - 1) + (m * d - 2 ^ s)
            = (m * d - 2 ^ s) * ((2 ^ 63 - 1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
          _ = (m * d - 2 ^ s) * (2 ^ 63) := by rw [h1]
      have := hspec.error_bound; omega
    have huspec : UMagicSpec d m s (2 ^ 63 - 1) :=
      ⟨hd_pos, Nat.le_of_lt hspec.strict_excess, herr_lt⟩
    have hu := granlund_montgomery_unsigned_exact huspec hk
    unfold ashr; rw [hn_eq]
    have hmul : (m : Int) * (k : Int) = ((m * k : Nat) : Int) := rfl
    rw [hmul, Int.ofNat_ediv_ofNat, ← Int.ofNat_tdiv, hu]
  · have hlt0 : n < 0 := by omega
    have hneg_bit : negSignBit n = 1 := by unfold negSignBit; split <;> omega
    rw [hneg_bit]
    let k : Nat := (-n).toNat
    have hn_eq : n = -(k : Int) := by
      have := Int.toNat_of_nonneg (by omega : 0 ≤ -n); omega
    have hk_pos : 0 < k := by omega
    have hk_le : k ≤ 2 ^ 63 := by unfold fitsI64 I64_MIN I64_HALF at hn; omega
    let q : Nat := k / d
    let r : Nat := k % d
    let e : Nat := m * d - 2 ^ s
    have hmd : m * d = 2 ^ s + e := by have := hspec.strict_excess; omega
    have hdiv_k : d * q + r = k := Nat.div_add_mod k d
    have hr_lt : r < d := Nat.mod_lt k hd_pos
    have hmk_gt : q * 2 ^ s < m * k := by
      by_cases hq0 : q = 0
      · rw [hq0, Nat.zero_mul]; exact Nat.mul_pos hspec.m_pos hk_pos
      · have h1 : q * 2 ^ s < q * (m * d) :=
          Nat.mul_lt_mul_of_pos_left hspec.strict_excess (Nat.pos_of_ne_zero hq0)
        have h2 : q * (m * d) = m * (d * q) := by
          rw [Nat.mul_comm q (m * d), Nat.mul_assoc, Nat.mul_comm d q]
        have h3 : m * (d * q) ≤ m * k := Nat.mul_le_mul_left m (by omega)
        omega
    have hmk_le : m * k ≤ (q + 1) * 2 ^ s := by
      have hek : e * k ≤ 2 ^ s :=
        Nat.le_trans (Nat.mul_le_mul_left e hk_le) hspec.error_bound
      have hmul_d : d * (m * k) = 2 ^ s * k + e * k := by
        rw [← Nat.mul_assoc, Nat.mul_comm d m, hmd, Nat.add_mul]
      have hk_bound : k + 1 ≤ (q + 1) * d := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm q d]; omega
      have hstep1 : 2 ^ s * k + e * k ≤ 2 ^ s * (k + 1) := by
        rw [Nat.mul_add, Nat.mul_one]; omega
      have hstep2 : 2 ^ s * (k + 1) ≤ 2 ^ s * ((q + 1) * d) :=
        Nat.mul_le_mul_left (2 ^ s) hk_bound
      have hcomm : 2 ^ s * ((q + 1) * d) = d * ((q + 1) * 2 ^ s) := by
        rw [Nat.mul_comm (q + 1) d, ← Nat.mul_assoc, Nat.mul_comm (2 ^ s) d, Nat.mul_assoc,
            Nat.mul_comm (2 ^ s) (q + 1)]
      exact Nat.le_of_mul_le_mul_left (by omega : d * (m * k) ≤ d * ((q + 1) * 2 ^ s)) hd_pos
    have hed_neg : ashr ((m : Int) * n) s = -(q : Int) - 1 := by
      unfold ashr
      apply int_ediv_eq_of_bounds hB
      · have hcast : ((m * k : Nat) : Int) ≤ (((q + 1) * 2 ^ s : Nat) : Int) :=
          Int.ofNat_le.mpr hmk_le
        rw [hn_eq, Int.mul_neg]
        have h1 : (-(q : Int) - 1) * ((2 ^ s : Nat) : Int) = -((((q + 1) * 2 ^ s : Nat) : Int)) := by
          have : (-(q : Int) - 1) = -((q + 1 : Nat) : Int) := by omega
          rw [this, Int.neg_mul]; rfl
        have h2 : (m : Int) * (k : Int) = ((m * k : Nat) : Int) := rfl
        rw [h1, h2]; omega
      · have hcast : ((q * 2 ^ s : Nat) : Int) < ((m * k : Nat) : Int) :=
          Int.ofNat_lt.mpr hmk_gt
        rw [hn_eq, Int.mul_neg]
        have h1 : (-(q : Int) - 1 + 1) * ((2 ^ s : Nat) : Int) = -(((q * 2 ^ s : Nat) : Int)) := by
          have : (-(q : Int) - 1 + 1) = -((q : Nat) : Int) := by omega
          rw [this, Int.neg_mul]; rfl
        have h2 : (m : Int) * (k : Int) = ((m * k : Nat) : Int) := rfl
        rw [h1, h2]; omega
    rw [hed_neg, hn_eq, Int.neg_tdiv, ← Int.ofNat_tdiv]
    omega

/-- Signed positive lowering (standard `m < 2^63`): `ashr (mulhiI64 n m) l + negSignBit n`. -/
theorem sdiv_pos_mulhi_shift_sound {d m l : Nat} {n : Int}
    (hspec : SMagicPosSpec d m (W64 + l)) (hn : fitsI64 n) :
    ashr (mulhiI64 n (m : Int)) l + negSignBit n = Int.tdiv n (d : Int) := by
  unfold ashr mulhiI64
  rw [int_ediv_ediv_pos _ _ i64_mod_pos]
  have hpow : I64_MOD * ((2 ^ l : Nat) : Int) = ((2 ^ (W64 + l) : Nat) : Int) := by
    unfold I64_MOD W64; rw [← Int.natCast_mul, ← Nat.pow_add]
  rw [hpow, Int.mul_comm n (m : Int)]
  exact granlund_montgomery_signed_pos_exact hspec hn

/-- Signed positive lowering with add-`n` (`2^63 ≤ m < 2^64`, stored as signed `mSigned = m - 2^64`). -/
def sdivPosAddEval (n mSigned : Int) (l : Nat) : Int :=
  ashr (mulhiI64 n mSigned + n) l + negSignBit n

private theorem mulhiI64_add_self (n : Int) (m : Nat) :
    mulhiI64 n ((m : Int) - I64_MOD) + n = (n * (m : Int)) / I64_MOD := by
  unfold mulhiI64
  have hne : I64_MOD ≠ 0 := by decide
  have hrew : I64_MOD * n + n * ((m : Int) - I64_MOD) = n * (m : Int) := by
    rw [Int.mul_sub, Int.mul_comm I64_MOD n]; omega
  rw [← hrew, Int.mul_add_ediv_left _ _ hne, Int.add_comm]

/-- Intermediate `mulhiI64 n mSigned + n` never overflows signed `i64` for `m < 2^64`. -/
theorem sdivPosAdd_no_overflow {n : Int} {m : Nat} (hn : fitsI64 n) (hm : m < U64_MOD) :
    fitsI64 (mulhiI64 n ((m : Int) - I64_MOD) + n) := by
  rw [mulhiI64_add_self]
  unfold fitsI64 I64_MIN I64_MAX I64_HALF I64_MOD U64_MOD at *
  have hm_lo : (0 : Int) ≤ (m : Int) := Int.natCast_nonneg m
  have hm_le : (m : Int) ≤ ((2 ^ 64 : Nat) : Int) := by omega
  have hmod_pos : (0 : Int) < ((2 ^ 64 : Nat) : Int) := by decide
  constructor
  · apply (Int.le_ediv_iff_mul_le hmod_pos).mpr
    by_cases h0 : 0 ≤ n
    · have hnm : 0 ≤ n * (m : Int) := Int.mul_nonneg h0 hm_lo
      have hneg : (-((2 ^ 63 : Nat) : Int)) * ((2 ^ 64 : Nat) : Int) ≤ 0 := by decide
      omega
    · have h1a : (-((2 ^ 63 : Nat) : Int)) * (m : Int) ≤ n * (m : Int) :=
        Int.mul_le_mul_of_nonneg_right hn.1 hm_lo
      have h1b : (-((2 ^ 63 : Nat) : Int)) * ((2 ^ 64 : Nat) : Int) ≤
                 (-((2 ^ 63 : Nat) : Int)) * (m : Int) :=
        Int.mul_le_mul_of_nonpos_left (by decide) hm_le
      omega
  · have hlt : n * (m : Int) < ((2 ^ 63 : Nat) : Int) * ((2 ^ 64 : Nat) : Int) := by
      by_cases h0 : 0 ≤ n
      · have ha : n * (m : Int) ≤ (((2 ^ 63 : Nat) : Int) - 1) * (m : Int) :=
          Int.mul_le_mul_of_nonneg_right hn.2 hm_lo
        have hb : (((2 ^ 63 : Nat) : Int) - 1) * (m : Int) ≤
                  (((2 ^ 63 : Nat) : Int) - 1) * ((2 ^ 64 : Nat) : Int) :=
          Int.mul_le_mul_of_nonneg_left hm_le (by decide)
        have hc : (((2 ^ 63 : Nat) : Int) - 1) * ((2 ^ 64 : Nat) : Int) <
                  ((2 ^ 63 : Nat) : Int) * ((2 ^ 64 : Nat) : Int) := by decide
        omega
      · have hnm : n * (m : Int) ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) hm_lo
        have hpos : (0 : Int) < ((2 ^ 63 : Nat) : Int) * ((2 ^ 64 : Nat) : Int) := by decide
        omega
    have hdiv_lt : (n * (m : Int)) / ((2 ^ 64 : Nat) : Int) < ((2 ^ 63 : Nat) : Int) :=
      (Int.ediv_lt_iff_lt_mul hmod_pos).mpr hlt
    omega

/-- Exact soundness of the signed add-`n` lowering across all `i64`. -/
theorem sdiv_pos_add_shift_sound {d m l : Nat} {n : Int}
    (hspec : SMagicPosSpec d m (W64 + l)) (hn : fitsI64 n) :
    sdivPosAddEval n ((m : Int) - I64_MOD) l = Int.tdiv n (d : Int) := by
  unfold sdivPosAddEval ashr
  rw [mulhiI64_add_self, int_ediv_ediv_pos _ _ i64_mod_pos]
  have hpow : I64_MOD * ((2 ^ l : Nat) : Int) = ((2 ^ (W64 + l) : Nat) : Int) := by
    unfold I64_MOD W64; rw [← Int.natCast_mul, ← Nat.pow_add]
  rw [hpow, Int.mul_comm n (m : Int)]
  exact granlund_montgomery_signed_pos_exact hspec hn

/-- Signed division by negative non-power-of-two `-(d : Int)` (`d ≥ 2`):
    `ashr (mulhiI64 n (-(m : Int))) l + posSignBit n = Int.tdiv n (-(d : Int))`. -/
theorem granlund_montgomery_signed_neg_exact {d m s : Nat} {n : Int}
    (hspec : SMagicNegSpec d m s) (hn : fitsI64 n) :
    ashr ((-(m : Int)) * n) s + posSignBit n = Int.tdiv n (-(d : Int)) := by
  have hpos_spec : SMagicPosSpec d m s :=
    ⟨hspec.d_ge2, hspec.m_pos, hspec.strict_excess, Nat.le_of_lt hspec.error_bound_strict⟩
  have h1 : (-(m : Int)) * n = (m : Int) * (-n) := by rw [Int.neg_mul, Int.mul_neg]
  by_cases hmin : n = I64_MIN
  · rw [hmin]
    have hpos_bit : posSignBit I64_MIN = 0 := by decide
    rw [hpos_bit, Int.add_zero]
    have hmul : (-(m : Int)) * I64_MIN = ((m * 2 ^ 63 : Nat) : Int) := by
      unfold I64_MIN I64_HALF; rw [Int.neg_mul_neg]; rfl
    have huspec : UMagicSpec d m s (2 ^ 63) :=
      ⟨by have := hspec.d_ge2; omega, Nat.le_of_lt hspec.strict_excess, hspec.error_bound_strict⟩
    have hu := granlund_montgomery_unsigned_exact huspec (Nat.le_refl (2 ^ 63))
    unfold ashr
    rw [hmul, Int.ofNat_ediv_ofNat, hu]
    unfold I64_MIN I64_HALF
    rw [Int.neg_tdiv, Int.tdiv_neg, Int.neg_neg, ← Int.ofNat_tdiv]
  · have hneg_fits : fitsI64 (-n) := by unfold fitsI64 I64_MIN I64_MAX I64_HALF at *; omega
    have hbit : posSignBit n = negSignBit (-n) := by
      unfold posSignBit negSignBit; split <;> split <;> omega
    rw [h1, hbit, granlund_montgomery_signed_pos_exact hpos_spec hneg_fits,
        Int.neg_tdiv, Int.tdiv_neg]

theorem sdiv_neg_mulhi_shift_sound {d m l : Nat} {n : Int}
    (hspec : SMagicNegSpec d m (W64 + l)) (hn : fitsI64 n) :
    ashr (mulhiI64 n (-(m : Int))) l + posSignBit n = Int.tdiv n (-(d : Int)) := by
  unfold ashr mulhiI64
  rw [int_ediv_ediv_pos _ _ i64_mod_pos]
  have hpow : I64_MOD * ((2 ^ l : Nat) : Int) = ((2 ^ (W64 + l) : Nat) : Int) := by
    unfold I64_MOD W64; rw [← Int.natCast_mul, ← Nat.pow_add]
  rw [hpow, Int.mul_comm n (-(m : Int))]
  exact granlund_montgomery_signed_neg_exact hspec hn

/-- Signed division by positive power-of-two `2^k` using bias `(n < 0 ? 2^k - 1 : 0)`. -/
def sdivPow2Eval (n : Int) (k : Nat) : Int :=
  let bias : Int := if n < 0 then ((2 ^ k : Nat) : Int) - 1 else 0
  ashr (n + bias) k

theorem sdiv_pow2_sound (n : Int) (k : Nat) :
    sdivPow2Eval n k = Int.tdiv n ((2 ^ k : Nat) : Int) := by
  unfold sdivPow2Eval ashr; dsimp only
  have hB : (0 : Int) < ((2 ^ k : Nat) : Int) := pow2_pos_int k
  by_cases h0 : n < 0
  · simp only [h0, ↓reduceIte]
    let m : Nat := (-n).toNat
    have hn_eq : n = -(m : Int) := by
      have := Int.toNat_of_nonneg (by omega : 0 ≤ -n); omega
    let q : Nat := m / 2 ^ k
    let r : Nat := m % 2 ^ k
    have hdiv : 2 ^ k * q + r = m := Nat.div_add_mod m (2 ^ k)
    have hr_lt : r < 2 ^ k := Nat.mod_lt m (pow2_pos_nat k)
    rw [hn_eq, Int.neg_tdiv, ← Int.ofNat_tdiv]
    apply int_ediv_eq_of_bounds hB
    · have h1 : (-(q : Int)) * ((2 ^ k : Nat) : Int) = -(((2 ^ k * q : Nat) : Int)) := by
        rw [Int.neg_mul, Nat.mul_comm]; rfl
      rw [h1]; omega
    · have h1 : (-(q : Int) + 1) * ((2 ^ k : Nat) : Int) =
                ((2 ^ k : Nat) : Int) - (((2 ^ k * q : Nat) : Int)) := by
        rw [Int.add_mul, Int.one_mul, Int.neg_mul, Nat.mul_comm]; omega
      rw [h1]; omega
  · simp only [h0, ↓reduceIte, Int.add_zero]
    let m : Nat := n.toNat
    have hn_eq : n = (m : Int) := (Int.toNat_of_nonneg (by omega : 0 ≤ n)).symm
    rw [hn_eq, Int.ofNat_ediv_ofNat, ← Int.ofNat_tdiv]

/-! ## Section 5: Remainder Lowering Soundness (`u64` and `i64`) -/

theorem umod_from_quot_sound {n d q : Nat} (hq : q = n / d) :
    n - q * d = n % d := by
  rw [hq]; have h := Nat.div_add_mod n d; rw [Nat.mul_comm] at h; omega

theorem smod_from_quot_sound {n d q : Int} (hq : q = Int.tdiv n d) :
    n - q * d = Int.tmod n d := by
  rw [hq]; have h := Int.mul_tdiv_add_tmod n d; rw [Int.mul_comm] at h; omega

/-! ## Section 6: Concrete Lowering Plan IR and Certified Compile-Time Divisors -/

/-- Lowered hardware plan emitted by the division strength-reduction pass. -/
inductive DivPlan where
  | uShift (k : Nat)
  | uMulShift (m l : Nat)
  | uMulAddShift (mLo l : Nat)
  | sIdentity
  | sPow2Bias (k : Nat)
  | sMulShiftPos (m l : Nat)
  | sMulAddShiftPos (mSigned : Int) (l : Nat)
  | sMulShiftNeg (m l : Nat)
  deriving Repr, DecidableEq

/-- Execute a lowered unsigned division plan on `u64` dividend `n`. -/
def evalUPlan (n : Nat) : DivPlan → Nat
  | .uShift k => n >>> k
  | .uMulShift m l => (mulhiU64 n m) >>> l
  | .uMulAddShift mLo l => udivAddShiftEval n mLo l
  | _ => 0

/-- Execute a lowered signed division plan on `i64` dividend `n`. -/
def evalSPlan (n : Int) : DivPlan → Int
  | .sIdentity => n
  | .sPow2Bias k => sdivPow2Eval n k
  | .sMulShiftPos m l => ashr (mulhiI64 n (m : Int)) l + negSignBit n
  | .sMulAddShiftPos mSigned l => sdivPosAddEval n mSigned l
  | .sMulShiftNeg m l => ashr (mulhiI64 n (-(m : Int))) l + posSignBit n
  | _ => 0

/-- Certified unsigned division by 3 (`m = 0xaaaaaaaaaaaaaaab`, `l = 1`): exact for all `u64`. -/
theorem cert_udiv3_exact (n : Nat) (hn : fitsU64 n) :
    evalUPlan n (.uMulShift 12297829382473034411 1) = n / 3 := by
  have hspec : UMagicSpec 3 12297829382473034411 (W64 + 1) U64_MAX := ⟨by decide, by decide, by decide⟩
  exact udiv_mulhi_shift_sound hspec hn

/-- Certified unsigned division by 7 (65-bit overflowing multiplier `m = 2^64 + 2635249153387078803`,
    `l = 3`): exact across all `u64` with zero overflow/underflow. -/
theorem cert_udiv7_add_shift_exact (n : Nat) (hn : fitsU64 n) :
    evalUPlan n (.uMulAddShift 2635249153387078803 3) = n / 7 := by
  have hspec : UMagicSpec 7 (U64_MOD + 2635249153387078803) (W64 + 3) U64_MAX :=
    ⟨by decide, by decide, by decide⟩
  exact udiv_add_shift_sound (by decide) (by decide) hspec hn

/-- Certified unsigned division by 10 (`m = 0xcccccccccccccccd`, `l = 3`): exact for all `u64`. -/
theorem cert_udiv10_exact (n : Nat) (hn : fitsU64 n) :
    evalUPlan n (.uMulShift 14757395258967641293 3) = n / 10 := by
  have hspec : UMagicSpec 10 14757395258967641293 (W64 + 3) U64_MAX := ⟨by decide, by decide, by decide⟩
  exact udiv_mulhi_shift_sound hspec hn

/-- Certified signed division by 8 (`k = 3`): exact for all `i64`. -/
theorem cert_sdiv8_exact (n : Int) :
    evalSPlan n (.sPow2Bias 3) = Int.tdiv n 8 :=
  sdiv_pow2_sound n 3

/-- Certified signed division by 3 (`m = 0x5555555555555556`, `l = 0`): exact for all `i64`. -/
theorem cert_sdiv3_exact (n : Int) (hn : fitsI64 n) :
    evalSPlan n (.sMulShiftPos 6148914691236517206 0) = Int.tdiv n 3 := by
  have hspec : SMagicPosSpec 3 6148914691236517206 (W64 + 0) :=
    ⟨by decide, by decide, by decide, by decide⟩
  exact sdiv_pos_mulhi_shift_sound hspec hn

/-- Certified signed division by 7 using signed add-`n` (`m = 0x924924924924924a`,
    `mSigned = m - 2^64`, `l = 2`): exact for all `i64`. -/
theorem cert_sdiv7_add_exact (n : Int) (hn : fitsI64 n) :
    evalSPlan n (.sMulAddShiftPos ((10540996613548315210 : Int) - I64_MOD) 2) = Int.tdiv n 7 := by
  have hspec : SMagicPosSpec 7 10540996613548315210 (W64 + 2) :=
    ⟨by decide, by decide, by decide, by decide⟩
  exact sdiv_pos_add_shift_sound hspec hn

/-- Certified signed division by -5 (`m = 7378697629483820647`, `l = 1`): exact for all `i64`. -/
theorem cert_sdiv_neg5_exact (n : Int) (hn : fitsI64 n) :
    evalSPlan n (.sMulShiftNeg 7378697629483820647 1) = Int.tdiv n (-5) := by
  have hspec : SMagicNegSpec 5 7378697629483820647 (W64 + 1) :=
    ⟨by decide, by decide, by decide, by decide⟩
  exact sdiv_neg_mulhi_shift_sound hspec hn

/-! ## Section 7: Negative-Control Counterexample Theorems (Precondition Necessity) -/

/-- NC1: Divisor `d = 0` can never satisfy the Granlund-Montgomery precondition. -/
theorem nc1_div_by_zero_impossible (m s nMax : Nat) : ¬ UMagicSpec 0 m s nMax := by
  intro h; exact Nat.lt_irrefl 0 h.d_pos

/-- NC2: Under-approximated multiplier (`floor(2^64 / 3)` instead of `ceil(2^64 / 3)`)
    violates `2^s ≤ m * d` and fails at `n = 3`. -/
theorem nc2_floor_multiplier_fails :
    ∃ n : Nat, fitsU64 n ∧ mulhiU64 n (U64_MOD / 3) ≠ n / 3 := by
  refine ⟨3, by unfold fitsU64 U64_MAX U64_MOD; decide, ?_⟩; decide

/-- NC3: Insufficient error margin (`s = 64` for `d = 7`, where `e = 3` and `3 * U64_MAX ≥ 2^64`)
    fails at `n = 2^64 - 3` even though `2^64 ≤ m * 7`. -/
theorem nc3_insufficient_shift_margin_fails :
    let m := (U64_MOD + 6) / 7
    U64_MOD ≤ m * 7 ∧ ∃ n : Nat, fitsU64 n ∧ mulhiU64 n m ≠ n / 7 := by
  refine ⟨by decide, U64_MAX - 2, by unfold fitsU64 U64_MAX U64_MOD; decide, ?_⟩; decide

/-- NC4: Signed `I64_MIN / (-1) = +2^63` overflows signed 64-bit range (cannot be lowered
    to wrapping negation without overflow check). -/
theorem nc4_signed_min_div_neg1_overflows :
    ¬ fitsI64 (Int.tdiv I64_MIN (-1)) := by
  unfold fitsI64 I64_MIN I64_MAX I64_HALF; decide

/-- NC5: Omitting `negSignBit n` on signed negative dividend `n = -3` with `d = 3` is off by 1. -/
theorem nc5_missing_sign_correction_fails :
    ∃ n : Int, fitsI64 n ∧ ashr (mulhiI64 n (6148914691236517206 : Int)) 0 ≠ Int.tdiv n 3 := by
  refine ⟨-3, by unfold fitsI64 I64_MIN I64_MAX I64_HALF; decide, ?_⟩; decide

/-- NC6: Applying the non-power-of-two `+ negSignBit n` formula to power-of-two `d = 4`
    (where `e = 0` violates `strict_excess`) fails on negative multiples like `n = -4`. -/
theorem nc6_pow2_with_nonpow2_signbit_fails :
    ∃ n : Int, fitsI64 n ∧ ashr n 2 + negSignBit n ≠ Int.tdiv n 4 := by
  refine ⟨-4, by unfold fitsI64 I64_MIN I64_MAX I64_HALF; decide, ?_⟩; decide

/-- NC7: Reusing `sdiv +3`'s non-strict `(m = 0x5555555555555556, s = 64)` for `sdiv -3`
    violates `SMagicNegSpec.error_bound_strict` and fails at `n = I64_MIN`. -/
theorem nc7_signed_neg_nonstrict_fails_at_i64_min :
    ∃ n : Int, fitsI64 n ∧
      ashr (mulhiI64 n (-(6148914691236517206 : Int))) 0 + posSignBit n ≠ Int.tdiv n (-3) := by
  refine ⟨I64_MIN, by unfold fitsI64 I64_MIN I64_MAX I64_HALF; decide, ?_⟩; decide

end ZedVerify.OptStrengthReductionDivByConstSound
