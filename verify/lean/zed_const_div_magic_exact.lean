/-
  Granlund-Montgomery Unsigned Constant Division Exactness (w97_lean_12_const_div_magic)
  =====================================================================================
  Standalone Lean 4 (Init-only, zero Mathlib, complete kernel-checked proofs)
  formal verification of exact unsigned constant division by magic multiplier:

      (n * M) >>> (64 + s) = n / d

  for divisors d in {3, 5, 7, 10} over bounded 32-bit (n < 2^32) and 64-bit (n < 2^64)
  domains, including:
    1. General parametric Granlund-Montgomery sufficiency and exact iff-characterization.
    2. Hardware two-step `umulh` (`(n * M) >>> 64 >>> s`) and overflow-free 65-bit
       add-shift lowering (`(((n - t) >>> 1) + t) >>> s`) equivalence proofs.
    3. Exact quotient and remainder (`n - q * d = n % d`) theorems for d in {3, 5, 7, 10}
       over 64-bit (`2^64`), 63-bit (`2^63`), and 32-bit (`2^32`) domains.
    4. Uniform `MagicDivPlan` dispatch soundness for {3, 5, 7, 10}.
    5. Negative-control counterexample theorems proving sharpness of ceiling rounding,
       shift selection, 64-bit vs 65-bit multiplier for d = 7, and domain bounds.
-/

namespace ZedConstDivMagic

/-- Bit-width domain constants. -/
def U32_BOUND : Nat := 2 ^ 32
def U63_BOUND : Nat := 2 ^ 63
def U64_BOUND : Nat := 2 ^ 64

/-- 64-bit Granlund-Montgomery magic constants for d in {3, 5, 7, 10}. -/
def M3_64  : Nat := 0xAAAAAAAAAAAAAAAA + 1           -- ceil(2^65 / 3)
def M5_64  : Nat := 0xCCCCCCCCCCCCCCCC + 1           -- ceil(2^66 / 5)
def M7_64  : Nat := 0x9249249249249249 + 1           -- ceil(2^66 / 7), exact for n < 2^63
def M7_LO  : Nat := 0x2492492492492492 + 1           -- ceil(2^67 / 7) - 2^64
def M7_65  : Nat := U64_BOUND + M7_LO                -- ceil(2^67 / 7), exact for all n < 2^64
def M10_64 : Nat := M5_64                            -- ceil(2^67 / 10) = ceil(2^66 / 5)

/-- 32-bit Granlund-Montgomery magic constants for d in {3, 5, 7, 10}. -/
def M3_32    : Nat := 0xAAAAAAAB                     -- ceil(2^33 / 3)
def M5_32    : Nat := 0xCCCCCCCD                     -- ceil(2^34 / 5)
def M7_32_LO : Nat := 0x24924925                     -- ceil(2^35 / 7) - 2^32
def M7_33    : Nat := U32_BOUND + M7_32_LO           -- ceil(2^35 / 7), exact for all n < 2^32
def M10_32   : Nat := M5_32                          -- ceil(2^35 / 10) = ceil(2^34 / 5)

/-- Hardware 64x64 -> high-64 unsigned multiply (`umulh` / `mul r64` high half). -/
def umulh64 (n m : Nat) : Nat := (n * m) >>> 64

/-- Overflow-free 64-bit add-shift sequence for 65-bit multipliers `2^64 + mLo`. -/
def addShiftDiv64 (n mLo s : Nat) : Nat :=
  let t := umulh64 n mLo
  (((n - t) >>> 1) + t) >>> s

/-- Descriptor for a 64-bit Granlund-Montgomery constant division plan. -/
structure MagicDivPlan where
  divisor : Nat
  magic   : Nat
  shift   : Nat
  deriving DecidableEq, Repr

/-- Evaluates a magic-multiplier division plan: `(n * M) >>> (64 + s)`. -/
def evalPlan64 (p : MagicDivPlan) (n : Nat) : Nat :=
  (n * p.magic) >>> (64 + p.shift)

/-- Lookup table of verified 64-bit magic plans for d in {3, 5, 7, 10}. -/
def planFor64? : Nat → Option MagicDivPlan
  | 3  => some { divisor := 3,  magic := M3_64,  shift := 1 }
  | 5  => some { divisor := 5,  magic := M5_64,  shift := 2 }
  | 7  => some { divisor := 7,  magic := M7_65,  shift := 3 }
  | 10 => some { divisor := 10, magic := M10_64, shift := 3 }
  | _  => none

/-! ## Section 1: Core Arithmetic & Shift-Right Lemmas -/

theorem shiftRight_add (a k s : Nat) :
    (a >>> k) >>> s = a >>> (k + s) := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]

theorem umulh64_shr_eq (n m s : Nat) :
    (umulh64 n m) >>> s = (n * m) >>> (64 + s) := by
  unfold umulh64
  exact shiftRight_add (n * m) 64 s

theorem div_eq_iff_bounds {a b q : Nat} (hb : 0 < b) :
    a / b = q ↔ q * b ≤ a ∧ a < (q + 1) * b := by
  constructor
  · intro h
    subst h
    have hmod := Nat.div_add_mod a b
    have hlt := Nat.mod_lt a hb
    have h1 : a / b * b ≤ a := by
      have : b * (a / b) ≤ a := by omega
      rwa [Nat.mul_comm] at this
    have h2 : a < (a / b + 1) * b := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (a / b) b]
      omega
    exact ⟨h1, h2⟩
  · intro ⟨hle, hlt⟩
    exact Nat.div_eq_of_lt_le hle hlt

/-- Necessary and sufficient condition for `(n * M) >>> k = n / d`. -/
theorem granlund_montgomery_iff (n d M k : Nat) :
    (n * M) >>> k = n / d ↔
      (n / d) * (2 ^ k) ≤ n * M ∧ n * M < (n / d + 1) * (2 ^ k) := by
  rw [Nat.shiftRight_eq_div_pow]
  exact div_eq_iff_bounds (Nat.two_pow_pos k)

/-- Tight Granlund-Montgomery sufficiency theorem using exact remainder `n % d`. -/
theorem granlund_montgomery_exact_tight
    {n d M k : Nat} (hd : 0 < d)
    (hlo : 2 ^ k ≤ M * d)
    (hhi : n * (M * d - 2 ^ k) < (d - n % d) * 2 ^ k) :
    (n * M) >>> k = n / d := by
  rw [granlund_montgomery_iff]
  have hdm : d * (n / d) + n % d = n := Nat.div_add_mod n d
  have hmod_lt : n % d < d := Nat.mod_lt n hd
  have hlower : (n / d) * (2 ^ k) ≤ n * M := by
    have h1 : (n / d) * (2 ^ k) ≤ (n / d) * (M * d) := Nat.mul_le_mul_left (n / d) hlo
    have h2 : (n / d) * (M * d) = (d * (n / d)) * M := by
      rw [Nat.mul_comm M d, ← Nat.mul_assoc, Nat.mul_comm (n / d) d]
    have h3 : d * (n / d) ≤ n := by omega
    have h4 : (d * (n / d)) * M ≤ n * M := Nat.mul_le_mul_right M h3
    omega
  have hupper : n * M < (n / d + 1) * (2 ^ k) := by
    have hmul_lt : d * (n * M) < d * ((n / d + 1) * (2 ^ k)) := by
      have hlhs : d * (n * M) = n * (2 ^ k) + n * (M * d - 2 ^ k) := by
        have h1 : d * (n * M) = n * (M * d) := by
          rw [← Nat.mul_assoc, Nat.mul_comm d n, Nat.mul_assoc, Nat.mul_comm M d]
        have h2 : M * d = 2 ^ k + (M * d - 2 ^ k) := (Nat.add_sub_of_le hlo).symm
        calc d * (n * M) = n * (M * d) := h1
          _ = n * (2 ^ k + (M * d - 2 ^ k)) := congrArg (n * ·) h2
          _ = n * (2 ^ k) + n * (M * d - 2 ^ k) := Nat.mul_add n _ _
      have hrhs : d * ((n / d + 1) * (2 ^ k)) = n * (2 ^ k) + (d - n % d) * (2 ^ k) := by
        have h1 : d * (n / d + 1) = n + (d - n % d) := by
          rw [Nat.mul_add, Nat.mul_one]
          omega
        rw [← Nat.mul_assoc, h1, Nat.add_mul]
      rw [hlhs, hrhs]
      exact Nat.add_lt_add_left hhi (n * 2 ^ k)
    exact Nat.lt_of_mul_lt_mul_left hmul_lt
  exact ⟨hlower, hupper⟩

/-- Standard Granlund-Montgomery sufficiency theorem:
    if `2^k <= M * d` and `n * (M * d - 2^k) < 2^k`, then `(n * M) >>> k = n / d`. -/
theorem granlund_montgomery_exact
    {n d M k : Nat} (hd : 0 < d)
    (hlo : 2 ^ k ≤ M * d)
    (hhi : n * (M * d - 2 ^ k) < 2 ^ k) :
    (n * M) >>> k = n / d := by
  have hmod_lt : n % d < d := Nat.mod_lt n hd
  have hge1 : 1 ≤ d - n % d := by omega
  have hpow : 2 ^ k ≤ (d - n % d) * 2 ^ k := by
    calc 2 ^ k = 1 * 2 ^ k := (Nat.one_mul _).symm
    _ ≤ (d - n % d) * 2 ^ k := Nat.mul_le_mul_right (2 ^ k) hge1
  exact granlund_montgomery_exact_tight hd hlo (Nat.lt_of_lt_of_le hhi hpow)

/-- Exact remainder recovery from an exact magic quotient. -/
theorem magic_rem_exact {n d q : Nat} (hq : q = n / d) :
    n - q * d = n % d := by
  subst hq
  have h := Nat.div_add_mod n d
  rw [Nat.mul_comm (n / d) d]
  omega

/-- Overflow-free 64-bit add-shift lowering equals 65-bit magic multiply-shift:
    when `mLo < 2^64`, `addShiftDiv64 n mLo s = (n * (2^64 + mLo)) >>> (64 + (s + 1))`. -/
theorem addShiftDiv64_eq_mul65 {n mLo s : Nat} (hm : mLo < U64_BOUND) :
    addShiftDiv64 n mLo s = (n * (U64_BOUND + mLo)) >>> (64 + (s + 1)) := by
  unfold addShiftDiv64 umulh64 U64_BOUND at *
  dsimp only
  have h2p64 : 0 < 2 ^ 64 := Nat.two_pow_pos 64
  have ht_eq : (n * mLo) >>> 64 = (n * mLo) / 2 ^ 64 :=
    Nat.shiftRight_eq_div_pow (n * mLo) 64
  have ht_le_n : (n * mLo) >>> 64 ≤ n := by
    rw [ht_eq]
    have hlt : n * mLo ≤ n * 2 ^ 64 := Nat.mul_le_mul_left n (Nat.le_of_lt hm)
    have hdiv : (n * mLo) / 2 ^ 64 ≤ (n * 2 ^ 64) / 2 ^ 64 := Nat.div_le_div_right hlt
    rwa [Nat.mul_div_cancel n h2p64] at hdiv
  have hstep1 : ((n - (n * mLo) >>> 64) >>> 1) + (n * mLo) >>> 64 =
      (n + (n * mLo) >>> 64) / 2 := by
    rw [Nat.shiftRight_eq_div_pow]
    have h2 : 2 ^ 1 = 2 := rfl
    rw [h2]
    omega
  have hstep2 : n + (n * mLo) >>> 64 = (n * (2 ^ 64 + mLo)) / 2 ^ 64 := by
    rw [Nat.mul_add, ht_eq]
    have hcomm : n * 2 ^ 64 + n * mLo = n * mLo + 2 ^ 64 * n := by
      rw [Nat.add_comm, Nat.mul_comm n (2 ^ 64)]
    rw [hcomm, Nat.add_mul_div_left (n * mLo) n h2p64, Nat.add_comm]
  rw [hstep1, hstep2]
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
  have hexp : 2 ^ 64 * (2 * 2 ^ s) = 2 ^ (64 + (s + 1)) := by
    calc 2 ^ 64 * (2 * 2 ^ s)
        = 2 ^ 64 * (2 ^ 1 * 2 ^ s) := by rw [Nat.pow_one]
      _ = 2 ^ 64 * 2 ^ (s + 1) := by rw [← Nat.pow_add, Nat.add_comm 1 s]
      _ = 2 ^ (64 + (s + 1)) := by rw [← Nat.pow_add]
  rw [hexp]

/-! ## Section 2: Arithmetic Verification Identities for d in {3, 5, 7, 10} -/

theorem id_M3_64  : M3_64  * 3  = 2 ^ 65 + 1 := by decide
theorem id_M5_64  : M5_64  * 5  = 2 ^ 66 + 1 := by decide
theorem id_M7_64  : M7_64  * 7  = 2 ^ 66 + 6 := by decide
theorem id_M7_65  : M7_65  * 7  = 2 ^ 67 + 5 := by decide
theorem id_M10_64 : M10_64 * 10 = 2 ^ 67 + 2 := by decide

theorem id_M3_32  : M3_32  * 3  = 2 ^ 33 + 1 := by decide
theorem id_M5_32  : M5_32  * 5  = 2 ^ 34 + 1 := by decide
theorem id_M7_33  : M7_33  * 7  = 2 ^ 35 + 3 := by decide
theorem id_M10_32 : M10_32 * 10 = 2 ^ 35 + 2 := by decide

theorem M3_64_lt_u64  : M3_64  < U64_BOUND := by decide
theorem M5_64_lt_u64  : M5_64  < U64_BOUND := by decide
theorem M7_64_lt_u64  : M7_64  < U64_BOUND := by decide
theorem M7_LO_lt_u64  : M7_LO  < U64_BOUND := by decide
theorem M10_64_lt_u64 : M10_64 < U64_BOUND := by decide

/-! ## Section 3: Exact 64-Bit Constant Division Theorems (d in {3, 5, 7, 10}) -/

/-- Exact 64-bit unsigned division by 3: `(n * M3_64) >>> (64 + 1) = n / 3`. -/
theorem div3_u64_exact (n : Nat) (hn : n < U64_BOUND) :
    (n * M3_64) >>> (64 + 1) = n / 3 := by
  apply granlund_montgomery_exact (by decide : 0 < 3)
  · rw [show 64 + 1 = 65 from rfl, id_M3_64]; omega
  · rw [show 64 + 1 = 65 from rfl, id_M3_64]
    have hsub : 2 ^ 65 + 1 - 2 ^ 65 = 1 := by omega
    rw [hsub, Nat.mul_one]
    have hpow : U64_BOUND < 2 ^ 65 := by decide
    omega

/-- Hardware two-step `umulh64` lowering for division by 3. -/
theorem div3_u64_umulh_exact (n : Nat) (hn : n < U64_BOUND) :
    (umulh64 n M3_64) >>> 1 = n / 3 := by
  rw [umulh64_shr_eq]; exact div3_u64_exact n hn

/-- Exact 64-bit unsigned remainder mod 3. -/
theorem mod3_u64_exact (n : Nat) (hn : n < U64_BOUND) :
    n - ((n * M3_64) >>> (64 + 1)) * 3 = n % 3 :=
  magic_rem_exact (div3_u64_exact n hn)

/-- Exact 64-bit unsigned division by 5: `(n * M5_64) >>> (64 + 2) = n / 5`. -/
theorem div5_u64_exact (n : Nat) (hn : n < U64_BOUND) :
    (n * M5_64) >>> (64 + 2) = n / 5 := by
  apply granlund_montgomery_exact (by decide : 0 < 5)
  · rw [show 64 + 2 = 66 from rfl, id_M5_64]; omega
  · rw [show 64 + 2 = 66 from rfl, id_M5_64]
    have hsub : 2 ^ 66 + 1 - 2 ^ 66 = 1 := by omega
    rw [hsub, Nat.mul_one]
    have hpow : U64_BOUND < 2 ^ 66 := by decide
    omega

/-- Hardware two-step `umulh64` lowering for division by 5. -/
theorem div5_u64_umulh_exact (n : Nat) (hn : n < U64_BOUND) :
    (umulh64 n M5_64) >>> 2 = n / 5 := by
  rw [umulh64_shr_eq]; exact div5_u64_exact n hn

/-- Exact 64-bit unsigned remainder mod 5. -/
theorem mod5_u64_exact (n : Nat) (hn : n < U64_BOUND) :
    n - ((n * M5_64) >>> (64 + 2)) * 5 = n % 5 :=
  magic_rem_exact (div5_u64_exact n hn)

/-- Exact 63-bit (all non-negative `i64` and all `u32`) division by 7 with single 64-bit multiplier. -/
theorem div7_u63_exact (n : Nat) (hn : n < U63_BOUND) :
    (n * M7_64) >>> (64 + 2) = n / 7 := by
  apply granlund_montgomery_exact (by decide : 0 < 7)
  · rw [show 64 + 2 = 66 from rfl, id_M7_64]; omega
  · rw [show 64 + 2 = 66 from rfl, id_M7_64]
    have hsub : 2 ^ 66 + 6 - 2 ^ 66 = 6 := by omega
    rw [hsub]
    have hbound : U63_BOUND * 6 ≤ 2 ^ 66 := by decide
    have hlt : n * 6 < U63_BOUND * 6 := Nat.mul_lt_mul_of_pos_right hn (by decide)
    omega

/-- Exact full 64-bit unsigned division by 7: `(n * M7_65) >>> (64 + 3) = n / 7`. -/
theorem div7_u64_exact (n : Nat) (hn : n < U64_BOUND) :
    (n * M7_65) >>> (64 + 3) = n / 7 := by
  apply granlund_montgomery_exact (by decide : 0 < 7)
  · rw [show 64 + 3 = 67 from rfl, id_M7_65]; omega
  · rw [show 64 + 3 = 67 from rfl, id_M7_65]
    have hsub : 2 ^ 67 + 5 - 2 ^ 67 = 5 := by omega
    rw [hsub]
    have hbound : U64_BOUND * 5 ≤ 2 ^ 67 := by decide
    have hlt : n * 5 < U64_BOUND * 5 := Nat.mul_lt_mul_of_pos_right hn (by decide)
    omega

/-- Overflow-free 64-bit hardware `umulh + sub + lsr 1 + add + lsr 2` lowering for division by 7. -/
theorem div7_u64_add_shift_exact (n : Nat) (hn : n < U64_BOUND) :
    addShiftDiv64 n M7_LO 2 = n / 7 := by
  rw [addShiftDiv64_eq_mul65 M7_LO_lt_u64]
  exact div7_u64_exact n hn

/-- Exact 64-bit unsigned remainder mod 7. -/
theorem mod7_u64_exact (n : Nat) (hn : n < U64_BOUND) :
    n - ((n * M7_65) >>> (64 + 3)) * 7 = n % 7 :=
  magic_rem_exact (div7_u64_exact n hn)

/-- Exact 64-bit unsigned division by 10: `(n * M10_64) >>> (64 + 3) = n / 10`. -/
theorem div10_u64_exact (n : Nat) (hn : n < U64_BOUND) :
    (n * M10_64) >>> (64 + 3) = n / 10 := by
  apply granlund_montgomery_exact (by decide : 0 < 10)
  · rw [show 64 + 3 = 67 from rfl, id_M10_64]; omega
  · rw [show 64 + 3 = 67 from rfl, id_M10_64]
    have hsub : 2 ^ 67 + 2 - 2 ^ 67 = 2 := by omega
    rw [hsub]
    have hbound : U64_BOUND * 2 ≤ 2 ^ 67 := by decide
    have hlt : n * 2 < U64_BOUND * 2 := Nat.mul_lt_mul_of_pos_right hn (by decide)
    omega

/-- Hardware two-step `umulh64` lowering for division by 10. -/
theorem div10_u64_umulh_exact (n : Nat) (hn : n < U64_BOUND) :
    (umulh64 n M10_64) >>> 3 = n / 10 := by
  rw [umulh64_shr_eq]; exact div10_u64_exact n hn

/-- Exact 64-bit unsigned remainder mod 10. -/
theorem mod10_u64_exact (n : Nat) (hn : n < U64_BOUND) :
    n - ((n * M10_64) >>> (64 + 3)) * 10 = n % 10 :=
  magic_rem_exact (div10_u64_exact n hn)

/-! ## Section 4: Bounded 32-Bit Domain Corollaries (64-bit & Native 32-bit Multipliers) -/

theorem u32_lt_u63 {n : Nat} (hn : n < U32_BOUND) : n < U63_BOUND := by
  have h : U32_BOUND < U63_BOUND := by decide
  omega

theorem u32_lt_u64 {n : Nat} (hn : n < U32_BOUND) : n < U64_BOUND := by
  have h : U32_BOUND < U64_BOUND := by decide
  omega

theorem div3_u32_via64_exact (n : Nat) (hn : n < U32_BOUND) :
    (n * M3_64) >>> (64 + 1) = n / 3 :=
  div3_u64_exact n (u32_lt_u64 hn)

theorem div5_u32_via64_exact (n : Nat) (hn : n < U32_BOUND) :
    (n * M5_64) >>> (64 + 2) = n / 5 :=
  div5_u64_exact n (u32_lt_u64 hn)

theorem div7_u32_via64_exact (n : Nat) (hn : n < U32_BOUND) :
    (n * M7_64) >>> (64 + 2) = n / 7 :=
  div7_u63_exact n (u32_lt_u63 hn)

theorem div10_u32_via64_exact (n : Nat) (hn : n < U32_BOUND) :
    (n * M10_64) >>> (64 + 3) = n / 10 :=
  div10_u64_exact n (u32_lt_u64 hn)

/-- Native 32-bit `(n * M) >>> (32 + s) = n / d` for d in {3, 5, 7, 10}. -/
theorem div3_u32_native_exact (n : Nat) (hn : n < U32_BOUND) :
    (n * M3_32) >>> (32 + 1) = n / 3 := by
  apply granlund_montgomery_exact (by decide : 0 < 3)
  · rw [show 32 + 1 = 33 from rfl, id_M3_32]; omega
  · rw [show 32 + 1 = 33 from rfl, id_M3_32]
    have hsub : 2 ^ 33 + 1 - 2 ^ 33 = 1 := by omega
    rw [hsub, Nat.mul_one]
    have hpow : U32_BOUND < 2 ^ 33 := by decide
    omega

theorem div5_u32_native_exact (n : Nat) (hn : n < U32_BOUND) :
    (n * M5_32) >>> (32 + 2) = n / 5 := by
  apply granlund_montgomery_exact (by decide : 0 < 5)
  · rw [show 32 + 2 = 34 from rfl, id_M5_32]; omega
  · rw [show 32 + 2 = 34 from rfl, id_M5_32]
    have hsub : 2 ^ 34 + 1 - 2 ^ 34 = 1 := by omega
    rw [hsub, Nat.mul_one]
    have hpow : U32_BOUND < 2 ^ 34 := by decide
    omega

theorem div7_u32_native_exact (n : Nat) (hn : n < U32_BOUND) :
    (n * M7_33) >>> (32 + 3) = n / 7 := by
  apply granlund_montgomery_exact (by decide : 0 < 7)
  · rw [show 32 + 3 = 35 from rfl, id_M7_33]; omega
  · rw [show 32 + 3 = 35 from rfl, id_M7_33]
    have hsub : 2 ^ 35 + 3 - 2 ^ 35 = 3 := by omega
    rw [hsub]
    have hbound : U32_BOUND * 3 ≤ 2 ^ 35 := by decide
    have hlt : n * 3 < U32_BOUND * 3 := Nat.mul_lt_mul_of_pos_right hn (by decide)
    omega

theorem div10_u32_native_exact (n : Nat) (hn : n < U32_BOUND) :
    (n * M10_32) >>> (32 + 3) = n / 10 := by
  apply granlund_montgomery_exact (by decide : 0 < 10)
  · rw [show 32 + 3 = 35 from rfl, id_M10_32]; omega
  · rw [show 32 + 3 = 35 from rfl, id_M10_32]
    have hsub : 2 ^ 35 + 2 - 2 ^ 35 = 2 := by omega
    rw [hsub]
    have hbound : U32_BOUND * 2 ≤ 2 ^ 35 := by decide
    have hlt : n * 2 < U32_BOUND * 2 := Nat.mul_lt_mul_of_pos_right hn (by decide)
    omega

/-! ## Section 5: Uniform Dispatch Soundness for d in {3, 5, 7, 10} -/

/-- Every plan returned by `planFor64?` computes exact 64-bit unsigned quotient and remainder. -/
theorem planFor64_sound {d : Nat} {p : MagicDivPlan} (hp : planFor64? d = some p) :
    p.divisor = d ∧
    ∀ n : Nat, n < U64_BOUND →
      evalPlan64 p n = n / d ∧ n - evalPlan64 p n * d = n % d := by
  unfold planFor64? at hp
  split at hp
  · cases hp
    exact ⟨rfl, fun n hn => ⟨div3_u64_exact n hn, mod3_u64_exact n hn⟩⟩
  · cases hp
    exact ⟨rfl, fun n hn => ⟨div5_u64_exact n hn, mod5_u64_exact n hn⟩⟩
  · cases hp
    exact ⟨rfl, fun n hn => ⟨div7_u64_exact n hn, mod7_u64_exact n hn⟩⟩
  · cases hp
    exact ⟨rfl, fun n hn => ⟨div10_u64_exact n hn, mod10_u64_exact n hn⟩⟩
  · cases hp

/-- Completeness of `planFor64?` over the target divisor set `{3, 5, 7, 10}`. -/
theorem planFor64_complete_set (d : Nat) (hd : d = 3 ∨ d = 5 ∨ d = 7 ∨ d = 10) :
    ∃ p : MagicDivPlan, planFor64? d = some p ∧
      ∀ n : Nat, n < U64_BOUND → evalPlan64 p n = n / d := by
  rcases hd with rfl | rfl | rfl | rfl
  · exact ⟨_, rfl, div3_u64_exact⟩
  · exact ⟨_, rfl, div5_u64_exact⟩
  · exact ⟨_, rfl, div7_u64_exact⟩
  · exact ⟨_, rfl, div10_u64_exact⟩

/-! ## Section 6: Negative-Control Counterexamples (Sharpness Verification) -/

/-- Negative control 1: Using floor(2^65 / 3) instead of ceil(2^65 / 3) under-approximates at n = 3. -/
theorem neg_ctrl_div3_floor_fails :
    (3 * (M3_64 - 1)) >>> (64 + 1) ≠ 3 / 3 := by
  decide

/-- Negative control 2: Single 64-bit multiplier `M7_64` with shift 66 fails on full `u64` at `2^64 - 3`. -/
theorem neg_ctrl_div7_single_mul_u64_fails :
    ((U64_BOUND - 3) * M7_64) >>> (64 + 2) ≠ (U64_BOUND - 3) / 7 := by
  decide

/-- Negative control 3: Wrong shift (`s = 2` instead of `s = 3`) for `d = 10` fails at `n = 10`. -/
theorem neg_ctrl_div10_wrong_shift_fails :
    (10 * M10_64) >>> (64 + 2) ≠ 10 / 10 := by
  decide

/-- Negative control 4: Exceeding the proven domain for `d = 5` (`n = 2^66`) breaks exactness. -/
theorem neg_ctrl_div5_out_of_domain_fails :
    ((2 ^ 66) * M5_64) >>> (64 + 2) ≠ (2 ^ 66) / 5 := by
  decide

end ZedConstDivMagic
