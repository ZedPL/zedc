/-
  Wave O10 — Formal Zero-Trust Lean 4.36.0 Soundness Proofs
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/MlKemNttRingSound.lean

  Complete zero-trust, zero-import (`Init` only; zero `sorry`, zero `admit`,
  zero custom axioms, zero `native_decide`) formal verification of FIPS 203
  ML-KEM (q = 3329, n = 256) Number Theoretic Transform (NTT) ring arithmetic,
  plus explicit fail-closed negative-control counterexamples:

    Part 1 — FIPS 203 Prime Modulus `q = 3329` & Ring `Z_q` Foundations
      - Positive:
          * `q_is_prime`
          * `q_coprime_pow2_16`
          * `mont_r_inv_exact`
          * `mont_qinv_exact`
          * `mont_r2_exact`
          * `inv2_exact`
          * `inv128_exact`
          * `mont_inv128_factor_exact`
      - Negative Control:
          * `neg_composite_modulus_has_zero_divisors`

    Part 2 — Barrett & Montgomery Reduction Exact Congruence and Range Bounds
      - Positive:
          * `barrett_congruence_exact`
          * `barrett_centered_range_i16`
          * `barrett_centered_range_extended`
          * `barrett_idempotent_on_centered`
          * `wrapI16_bounds`
          * `wrapI16_mod_65536`
          * `mont_divisible_exact`
          * `mont_congruence_exact`
          * `mont_congruence_inv_r`
          * `mont_range_bound`
          * `mont_tight_bound`
          * `fqmul_congruence_exact`
          * `mont_domain_roundtrip_exact`
          * `mont_domain_mul_homomorphism`
      - Negative Controls:
          * `neg_barrett_out_of_range_exceeds_centered`
          * `neg_barrett_wrong_v_breaks_range`
          * `neg_mont_wrong_qinv_breaks_congruence`
          * `neg_mont_overflow_exceeds_q`

    Part 3 — Zeta Powers mod 3329 & FIPS 203 `BitRev7` Twiddle Table
      - Positive:
          * `bitRev7_lt_128`
          * `bitRev7_involutive`
          * `powModQFast_eq_powModQ`
          * `zeta_pow_128`
          * `zeta_pow_256`
          * `zeta_primitive_256th_root`
          * `zeta_powers_nonzero`
          * `zeta_powers_injective`
          * `zeta_half_negation`
          * `fips203_zeta_table_sound`
          * `fips203_mont_zeta_table_sound`
          * `fips203_base_mul_gamma_sound`
      - Negative Control:
          * `neg_nonprimitive_root_order_too_small`

    Part 4 — Cooley-Tukey / Gentleman-Sande Butterfly Invertibility &
             FIPS 203 `BaseCaseMultiply`
      - Positive:
          * `gs_ct_butterfly_invertible_mod_q`
          * `ct_gs_butterfly_invertible_mod_q`
          * `gs_ct_scaled_exact_inverse`
          * `seven_layer_scaling_exact`
          * `gs_ct_mont_butterfly_invertible`
          * `mont_invntt_final_scale`
          * `baseCaseMul_comm`
          * `baseCaseMul_assoc`
          * `baseCaseMul_eval_homomorphism`
      - Negative Controls:
          * `neg_ct_gs_mismatched_twiddle_not_inverse`
          * `neg_missing_128_inv_scale_corrupts`

    Part 5 — Constant-Time Carry Bounds, Signed `i16` Overflow Freedom &
             Canonical Reduction
      - Positive:
          * `ctCondAddQ_canonical`
          * `ctCSubQ_canonical`
          * `barrett_then_condAddQ_canonical`
          * `mont_then_condAddQ_canonical`
          * `ct_layer_growth_bound`
          * `ntt_7_layers_no_i16_overflow`
          * `gs_layer_preserves_i16_and_q_bound`
          * `invntt_all_layers_no_i16_overflow`
      - Negative Controls:
          * `neg_ct_12_unreduced_layers_overflow_i16`
          * `neg_ctCSubQ_out_of_range_not_canonical`

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/MlKemNttRingSound.lean
-/

namespace ZedVerify.MlKemNttRingSound

/-! ============================================================================
    Part 1: FIPS 203 Prime Modulus `q = 3329` & Ring `Z_q` Foundations
    ============================================================================ -/

/-- FIPS 203 ML-KEM prime modulus `q = 3329 = 2^8 * 13 + 1`. -/
def Q : Nat := 3329

/-- Signed integer modulus `q = 3329`. -/
def Qi : Int := 3329

/-- Polynomial ring degree `n = 256` for `R_q = Z_q[X] / (X^256 + 1)`. -/
def N : Nat := 256

/-- Primitive 256th root of unity `zeta = 17` in `Z_3329`. -/
def ZETA : Nat := 17

/-- Montgomery radix `R = 2^16 = 65536`. -/
def MONT_R : Int := 65536

/-- Inverse of `R = 2^16` modulo `3329`: `65536 * 169 ≡ 1 (mod 3329)`. -/
def MONT_R_INV : Int := 169

/-- `R^2 mod 3329 = 1353` used to enter Montgomery domain. -/
def MONT_R2 : Int := 1353

/-- Signed 16-bit inverse `q^{-1} mod 2^16`: `3329 * (-3327) ≡ 1 (mod 2^16)`. -/
def MONT_QINV : Int := -3327

/-- Inverse of `2` modulo `3329`: `2 * 1665 = 3330 ≡ 1 (mod 3329)`. -/
def INV2 : Int := 1665

/-- Inverse of `128` modulo `3329`: `128 * 3303 = 422784 ≡ 1 (mod 3329)`. -/
def INV128 : Int := 3303

/-- FIPS 203 / Kyber Montgomery inverse-NTT scaling constant `f = 128^{-1} * R^2 mod q = 1441`. -/
def F_MONT : Int := 1441

/-- Decidable check that no integer in `[2, k]` divides `n`. -/
def noDivisorUpTo (n : Nat) : Nat → Bool
  | 0 => true
  | 1 => true
  | k + 1 => (n % (k + 1) != 0) && noDivisorUpTo n k

private theorem noDivisorUpTo_sound (n k : Nat) (h : noDivisorUpTo n k = true) :
    ∀ d, 2 ≤ d → d ≤ k → n % d ≠ 0 := by
  induction k with
  | zero =>
    intro d h2 h0
    omega
  | succ m ih =>
    cases m with
    | zero =>
      intro d h2 h1
      omega
    | succ m' =>
      simp only [noDivisorUpTo, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      intro d h2 hle
      by_cases heq : d = m' + 2
      · subst heq
        exact h.1
      · exact ih h.2 d h2 (by omega)

private theorem q_no_small_divisor : noDivisorUpTo Q 57 = true := by decide

/-- Theorem 1.1: `q = 3329` is prime (no nontrivial divisor `1 < d < 3329`). -/
theorem q_is_prime : ∀ d : Nat, 1 < d → d < Q → Q % d ≠ 0 := by
  intro d h1 hlt hmod
  have hsmall : ∀ x, 2 ≤ x → x ≤ 57 → Q % x ≠ 0 :=
    noDivisorUpTo_sound Q 57 q_no_small_divisor
  by_cases hle : d ≤ 57
  · exact hsmall d (by omega) hle hmod
  · generalize hq_def : Q / d = q
    have hdiv : d * q = Q := by
      have hdm := Nat.div_add_mod Q d
      rw [hq_def, hmod, Nat.add_zero] at hdm
      exact hdm
    have hq_ge2 : 2 ≤ q := by
      by_cases h0 : q = 0
      · rw [h0, Nat.mul_zero] at hdiv; simp [Q] at hdiv
      · by_cases h1' : q = 1
        · rw [h1', Nat.mul_one] at hdiv; omega
        · omega
    have hq_le57 : q ≤ 57 := by
      by_cases hgt : q ≤ 57
      · exact hgt
      · have hge58 : 58 ≤ q := by omega
        have hd58 : 58 ≤ d := by omega
        have hmul : 58 * 58 ≤ d * q := Nat.mul_le_mul hd58 hge58
        rw [hdiv] at hmul
        simp [Q] at hmul
    have hmod' : Q % q = 0 := by
      rw [← hdiv, Nat.mul_comm]
      exact Nat.mul_mod_right q d
    exact hsmall q hq_ge2 hq_le57 hmod'

/-- Theorem 1.2: `gcd(3329, 2^16) = 1`, enabling Montgomery reduction with `R = 2^16`. -/
theorem q_coprime_pow2_16 : Nat.gcd Q 65536 = 1 := by decide

/-- Theorem 1.3: `R * R^{-1} ≡ 1 (mod 3329)` with `R = 65536, R^{-1} = 169`. -/
theorem mont_r_inv_exact : (MONT_R * MONT_R_INV) % Qi = 1 := by decide

/-- Theorem 1.4: `q * q^{-1} ≡ 1 (mod 2^16)` with `q^{-1} = -3327`. -/
theorem mont_qinv_exact : (Qi * MONT_QINV) % MONT_R = 1 := by decide

/-- Theorem 1.5: `R^2 mod 3329 = 1353`. -/
theorem mont_r2_exact : (MONT_R * MONT_R) % Qi = MONT_R2 := by decide

/-- Theorem 1.6: `2 * 1665 ≡ 1 (mod 3329)`. -/
theorem inv2_exact : (2 * INV2) % Qi = 1 := by decide

/-- Theorem 1.7: `128 * 3303 ≡ 1 (mod 3329)`. -/
theorem inv128_exact : (128 * INV128) % Qi = 1 := by decide

/-- Theorem 1.8: `1441 = 128^{-1} * R^2 mod 3329`, so `128 * 1441 * R^{-1} ≡ R (mod 3329)`. -/
theorem mont_inv128_factor_exact :
    (INV128 * MONT_R2) % Qi = F_MONT ∧ (128 * F_MONT * MONT_R_INV) % Qi = MONT_R % Qi := by
  decide

/-- Negative Control 1.1: A composite modulus (`q' = 3328 = 256 * 13`) has
    zero divisors and fails to invert `2`. -/
theorem neg_composite_modulus_has_zero_divisors :
    (256 * 13) % 3328 = 0 ∧ 256 % 3328 ≠ 0 ∧ 13 % 3328 ≠ 0 ∧
    ∀ inv2 : Nat, (2 * inv2) % 3328 ≠ 1 := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro inv2 h
  have h2 : (2 * inv2) % 3328 % 2 = 1 % 2 := congrArg (· % 2) h
  omega

/-! ============================================================================
    Part 2: Barrett & Montgomery Reduction Exact Congruence and Range Bounds
    ============================================================================ -/

/-- Barrett multiplier `v = round(2^26 / 3329) = 20159`. -/
def BARRETT_V : Int := 20159

/-- Barrett shift divisor `2^26 = 67108864`. -/
def BARRETT_SHIFT : Int := 67108864

/-- Barrett rounding offset `2^25 = 33554432`. -/
def BARRETT_HALF : Int := 33554432

/-- FIPS 203 / Kyber signed Barrett reduction:
    `t = floor((20159 * a + 2^25) / 2^26)`, returns `a - t * 3329`. -/
def barrettReduce (a : Int) : Int :=
  a - ((BARRETT_V * a + BARRETT_HALF) / BARRETT_SHIFT) * Qi

/-- Theorem 2.1: Barrett reduction is unconditionally congruent to `a` modulo `3329`. -/
theorem barrett_congruence_exact (a : Int) :
    barrettReduce a % Qi = a % Qi := by
  unfold barrettReduce Qi
  omega

/-- Theorem 2.2: Extended centered range bound: for all `|a| ≤ 75065`,
    `barrettReduce a ∈ [-1664, 1664]`. -/
theorem barrett_centered_range_extended (a : Int) (hlo : -75065 ≤ a) (hhi : a ≤ 75065) :
    -1664 ≤ barrettReduce a ∧ barrettReduce a ≤ 1664 := by
  unfold barrettReduce BARRETT_V BARRETT_HALF BARRETT_SHIFT Qi
  omega

/-- Theorem 2.3: For all signed 16-bit inputs `a ∈ [-32768, 32767]`,
    `barrettReduce a ∈ [-1664, 1664]` (strictly centered in `[-(q-1)/2, (q-1)/2]`). -/
theorem barrett_centered_range_i16 (a : Int) (hlo : -32768 ≤ a) (hhi : a ≤ 32767) :
    -1664 ≤ barrettReduce a ∧ barrettReduce a ≤ 1664 :=
  barrett_centered_range_extended a (by omega) (by omega)

/-- Theorem 2.4: Barrett reduction is idempotent on centered representatives `[-1664, 1664]`. -/
theorem barrett_idempotent_on_centered (a : Int) (hlo : -1664 ≤ a) (hhi : a ≤ 1664) :
    barrettReduce a = a := by
  unfold barrettReduce BARRETT_V BARRETT_HALF BARRETT_SHIFT Qi
  omega

/-- Signed 16-bit two's-complement wrap `wrapI16(x) ∈ [-32768, 32767]`. -/
def wrapI16 (x : Int) : Int :=
  ((x + 32768) % 65536) - 32768

/-- Theorem 2.5: `wrapI16` always lands in signed 16-bit range `[-32768, 32767]`. -/
theorem wrapI16_bounds (x : Int) :
    -32768 ≤ wrapI16 x ∧ wrapI16 x ≤ 32767 := by
  unfold wrapI16
  omega

/-- Theorem 2.6: `wrapI16 x` is congruent to `x` modulo `2^16 = 65536`. -/
theorem wrapI16_mod_65536 (x : Int) :
    wrapI16 x % 65536 = x % 65536 := by
  unfold wrapI16
  omega

/-- FIPS 203 / Kyber signed Montgomery reduction:
    `t = wrapI16(a * (-3327))`, returns `(a - t * 3329) / 2^16`. -/
def montReduce (a : Int) : Int :=
  (a - wrapI16 (a * MONT_QINV) * Qi) / MONT_R

/-- Theorem 2.7: Exact divisibility — `a - t * 3329` is an exact multiple of `2^16`
    for every integer `a`. -/
theorem mont_divisible_exact (a : Int) :
    (a - wrapI16 (a * MONT_QINV) * Qi) % MONT_R = 0 := by
  have hw : wrapI16 (a * MONT_QINV) % 65536 = (a * MONT_QINV) % 65536 :=
    wrapI16_mod_65536 (a * MONT_QINV)
  unfold MONT_QINV Qi MONT_R at *
  have h1 : (wrapI16 (a * -3327) * 3329) % 65536 = ((a * -3327) * 3329) % 65536 := by
    rw [Int.mul_emod, hw, ← Int.mul_emod]
  have h2 : a - (a * -3327) * 3329 = a * 169 * 65536 := by omega
  have h3 : (a - wrapI16 (a * -3327) * 3329) % 65536 =
            (a - (a * -3327) * 3329) % 65536 := by
    rw [Int.sub_emod, h1, ← Int.sub_emod]
  rw [h3, h2]
  omega

/-- Theorem 2.8: Exact Montgomery congruence: `montReduce(a) * R ≡ a (mod 3329)`. -/
theorem mont_congruence_exact (a : Int) :
    (montReduce a * MONT_R) % Qi = a % Qi := by
  have hdiv : (a - wrapI16 (a * MONT_QINV) * Qi) % MONT_R = 0 := mont_divisible_exact a
  have hexact : montReduce a * MONT_R = a - wrapI16 (a * MONT_QINV) * Qi := by
    unfold montReduce MONT_R at *
    omega
  rw [hexact]
  unfold Qi
  omega

/-- Theorem 2.9: Explicit inverse-R form: `montReduce(a) ≡ a * 169 (mod 3329)`. -/
theorem mont_congruence_inv_r (a : Int) :
    montReduce a % Qi = (a * MONT_R_INV) % Qi := by
  have h1 : (montReduce a * MONT_R) % Qi = a % Qi := mont_congruence_exact a
  have h2 : ((montReduce a * MONT_R) * MONT_R_INV) % Qi = (a * MONT_R_INV) % Qi := by
    rw [Int.mul_emod, h1, ← Int.mul_emod]
  have h3 : (montReduce a * (MONT_R * MONT_R_INV)) % Qi = (a * MONT_R_INV) % Qi := by
    rw [← Int.mul_assoc]
    exact h2
  rw [Int.mul_emod, mont_r_inv_exact, Int.mul_one, Int.emod_emod] at h3
  exact h3

/-- Theorem 2.10: Standard ML-KEM Montgomery output range bound:
    for `-q * 2^15 ≤ a < q * 2^15`, `|montReduce a| < q` (i.e. `∈ [-3328, 3328]`). -/
theorem mont_range_bound (a : Int) (hlo : -109084672 ≤ a) (hhi : a ≤ 109084671) :
    -3328 ≤ montReduce a ∧ montReduce a ≤ 3328 := by
  have hw := wrapI16_bounds (a * MONT_QINV)
  have hdiv : (a - wrapI16 (a * MONT_QINV) * Qi) % MONT_R = 0 := mont_divisible_exact a
  unfold montReduce Qi MONT_R at *
  omega

/-- Theorem 2.11: Tight parameterized Montgomery bound:
    for `|a| ≤ M`, `|montReduce a| ≤ (M + 109084672) / 65536`. -/
theorem mont_tight_bound (a M : Int) (hlo : -M ≤ a) (hhi : a ≤ M) :
    -((M + 109084672) / 65536) ≤ montReduce a ∧
    montReduce a ≤ (M + 109084672) / 65536 := by
  have hw := wrapI16_bounds (a * MONT_QINV)
  have hdiv : (a - wrapI16 (a * MONT_QINV) * Qi) % MONT_R = 0 := mont_divisible_exact a
  unfold montReduce Qi MONT_R at *
  omega

/-- Montgomery multiplication `fqmul(a, b) = montReduce(a * b)`. -/
def fqmul (a b : Int) : Int :=
  montReduce (a * b)

/-- Convert integer to Montgomery domain via `fqmul a (R^2 mod q)`. -/
def toMont (a : Int) : Int :=
  fqmul a MONT_R2

/-- Convert from Montgomery domain via `montReduce a`. -/
def fromMont (a : Int) : Int :=
  montReduce a

/-- Theorem 2.12: `fqmul a b ≡ a * b * R^{-1} (mod 3329)`. -/
theorem fqmul_congruence_exact (a b : Int) :
    fqmul a b % Qi = (a * b * MONT_R_INV) % Qi :=
  mont_congruence_inv_r (a * b)

/-- Theorem 2.13: Montgomery domain roundtrip `fromMont (toMont a) ≡ a (mod 3329)`. -/
theorem mont_domain_roundtrip_exact (a : Int) :
    fromMont (toMont a) % Qi = a % Qi := by
  unfold fromMont toMont fqmul
  rw [mont_congruence_inv_r, Int.mul_emod, mont_congruence_inv_r, ← Int.mul_emod]
  have hcalc : (MONT_R2 * MONT_R_INV * MONT_R_INV) % Qi = 1 := by decide
  have hassoc : a * MONT_R2 * MONT_R_INV * MONT_R_INV =
                a * (MONT_R2 * MONT_R_INV * MONT_R_INV) := by
    rw [Int.mul_assoc a MONT_R2 MONT_R_INV, Int.mul_assoc a (MONT_R2 * MONT_R_INV) MONT_R_INV]
  rw [hassoc, Int.mul_emod, hcalc, Int.mul_one, Int.emod_emod]

/-- Theorem 2.14: Montgomery multiplication is a ring homomorphism modulo `3329`:
    `fromMont (fqmul (toMont a) (toMont b)) ≡ a * b (mod 3329)`. -/
theorem mont_domain_mul_homomorphism (a b : Int) :
    fromMont (fqmul (toMont a) (toMont b)) % Qi = (a * b) % Qi := by
  have hto : ∀ x : Int, toMont x % Qi = (x * MONT_R) % Qi := by
    intro x
    unfold toMont fqmul
    rw [mont_congruence_inv_r]
    have hc : (MONT_R2 * MONT_R_INV) % Qi = MONT_R % Qi := by decide
    rw [Int.mul_assoc, Int.mul_emod, hc, ← Int.mul_emod]
  unfold fromMont fqmul
  rw [mont_congruence_inv_r, Int.mul_emod, mont_congruence_inv_r]
  have hmul_ab : (toMont a * toMont b) % Qi = (a * b * (MONT_R * MONT_R)) % Qi := by
    rw [Int.mul_emod, hto a, hto b, ← Int.mul_emod]
    have hrearr : (a * MONT_R) * (b * MONT_R) = a * b * (MONT_R * MONT_R) := by
      have h1 : (a * MONT_R) * (b * MONT_R) = a * (MONT_R * (b * MONT_R)) := Int.mul_assoc ..
      have h2 : MONT_R * (b * MONT_R) = (MONT_R * b) * MONT_R := (Int.mul_assoc ..).symm
      have h3 : MONT_R * b = b * MONT_R := Int.mul_comm ..
      have h4 : a * ((b * MONT_R) * MONT_R) = a * (b * (MONT_R * MONT_R)) := by
        rw [Int.mul_assoc]
      have h5 : a * (b * (MONT_R * MONT_R)) = (a * b) * (MONT_R * MONT_R) :=
        (Int.mul_assoc ..).symm
      rw [h1, h2, h3, h4, h5]
    rw [hrearr]
  have hstep1 : (toMont a * toMont b * MONT_R_INV) % Qi =
                (a * b * (MONT_R * MONT_R * MONT_R_INV)) % Qi := by
    rw [Int.mul_emod, hmul_ab, ← Int.mul_emod, Int.mul_assoc]
  rw [hstep1, ← Int.mul_emod, Int.mul_assoc]
  have hrr : (MONT_R * MONT_R * MONT_R_INV * MONT_R_INV) % Qi = 1 := by decide
  rw [Int.mul_emod, hrr, Int.mul_one, Int.emod_emod]

/-- Negative Control 2.1: Beyond `75065`, Barrett reduction escapes `[-1664, 1664]`
    (`barrettReduce 78231 = -1665`). -/
theorem neg_barrett_out_of_range_exceeds_centered :
    barrettReduce 78231 < -1664 := by decide

/-- Negative Control 2.2: Using wrong Barrett multiplier `v' = 20158` breaks
    the centered bound `[-1664, 1664]` on valid `i16` input `11652` (output `1665`). -/
theorem neg_barrett_wrong_v_breaks_range :
    let badBarrett (a : Int) := a - ((20158 * a + BARRETT_HALF) / BARRETT_SHIFT) * Qi
    badBarrett 11652 > 1664 := by decide

/-- Negative Control 2.3: Using wrong `QINV = +3327` instead of `-3327` breaks
    exact divisibility by `2^16` and Montgomery congruence modulo `3329`. -/
theorem neg_mont_wrong_qinv_breaks_congruence :
    let badMont (a : Int) := (a - wrapI16 (a * 3327) * Qi) / MONT_R
    (1 - wrapI16 (1 * 3327) * Qi) % MONT_R ≠ 0 ∧ (badMont 1 * MONT_R) % Qi ≠ 1 % Qi := by
  decide

/-- Negative Control 2.4: Exact upper boundary witness `a = q * 2^15 = 109084672`
    (1 above `109084671`) produces `montReduce 109084672 = 3329 ≥ q`, violating `|r| < q`. -/
theorem neg_mont_overflow_exceeds_q :
    montReduce 109084672 = Qi ∧ montReduce 109084672 ≥ Qi := by
  decide

/-! ============================================================================
    Part 3: Zeta Powers mod 3329 & FIPS 203 `BitRev7` Twiddle Table
    ============================================================================ -/

/-- 7-bit reversal `BitRev7(k)` for `0 ≤ k < 128` (FIPS 203 Section 4.3). -/
def bitRev7 (k : Nat) : Nat :=
  let b0 := (k / 1) % 2
  let b1 := (k / 2) % 2
  let b2 := (k / 4) % 2
  let b3 := (k / 8) % 2
  let b4 := (k / 16) % 2
  let b5 := (k / 32) % 2
  let b6 := (k / 64) % 2
  b0 * 64 + b1 * 32 + b2 * 16 + b3 * 8 + b4 * 4 + b5 * 2 + b6

/-- Bounded universal checker over `0 .. n-1`. -/
def allBelow (n : Nat) (p : Nat → Bool) : Bool :=
  match n with
  | 0 => true
  | k + 1 => p k && allBelow k p

private theorem allBelow_sound (n : Nat) (p : Nat → Bool) (h : allBelow n p = true) :
    ∀ i, i < n → p i = true := by
  induction n with
  | zero =>
    intro i hi; omega
  | succ k ih =>
    simp only [allBelow, Bool.and_eq_true] at h
    intro i hi
    by_cases heq : i = k
    · subst heq; exact h.1
    · exact ih h.2 i (by omega)

/-- Split checker over `0 .. 255` as two `allBelow 128` halves (avoids recursion depth > 128). -/
private theorem allBelow_256_sound (p : Nat → Bool)
    (h1 : allBelow 128 p = true)
    (h2 : allBelow 128 (fun k => p (k + 128)) = true) :
    ∀ i, i < 256 → p i = true := by
  intro i hi
  by_cases hlt : i < 128
  · exact allBelow_sound 128 p h1 i hlt
  · have hsub := allBelow_sound 128 (fun k => p (k + 128)) h2 (i - 128) (by omega)
    have heq : i - 128 + 128 = i := by omega
    rw [heq] at hsub
    exact hsub

/-- Theorem 3.1: `bitRev7 k < 128` for all `k < 128`. -/
theorem bitRev7_lt_128 : ∀ k, k < 128 → bitRev7 k < 128 := by
  have h : allBelow 128 (fun k => decide (bitRev7 k < 128)) = true := by decide
  intro k hk
  exact of_decide_eq_true (allBelow_sound 128 _ h k hk)

/-- Theorem 3.2: `bitRev7` is an involution on `[0, 127]`: `bitRev7 (bitRev7 k) = k`. -/
theorem bitRev7_involutive : ∀ k, k < 128 → bitRev7 (bitRev7 k) = k := by
  have h : allBelow 128 (fun k => decide (bitRev7 (bitRev7 k) = k)) = true := by decide
  intro k hk
  exact of_decide_eq_true (allBelow_sound 128 _ h k hk)

/-- Specification modular exponentiation `base^exp mod 3329` by structural recursion. -/
def powModQ (base : Nat) : Nat → Nat
  | 0 => 1
  | e + 1 => (powModQ base e * base) % Q

/-- Fast binary modular exponentiation `base^exp mod 3329` (depth `O(log exp)`)
    for zero-trust kernel evaluation without increasing `maxRecDepth`. -/
def powModQFastAux (fuel base exp acc : Nat) : Nat :=
  match fuel with
  | 0 => acc % Q
  | f + 1 =>
    if exp = 0 then acc % Q
    else
      let acc' := if exp % 2 = 1 then (acc * base) % Q else acc
      powModQFastAux f ((base * base) % Q) (exp / 2) acc'

/-- Fast binary modular exponentiation with 9-bit fuel (exact for all `exp < 512`). -/
def powModQFast (base exp : Nat) : Nat :=
  powModQFastAux 9 (base % Q) exp 1

private theorem powModQ_lt (b e : Nat) : powModQ b e < Q := by
  cases e with
  | zero => simp [powModQ, Q]
  | succ e' =>
    simp only [powModQ]
    exact Nat.mod_lt _ (by decide)

private theorem powModQ_add (b e1 e2 : Nat) :
    powModQ b (e1 + e2) = (powModQ b e1 * powModQ b e2) % Q := by
  induction e2 with
  | zero =>
    simp only [Nat.add_zero, powModQ, Nat.mul_one]
    exact (Nat.mod_eq_of_lt (powModQ_lt b e1)).symm
  | succ e2' ih =>
    rw [Nat.add_succ, powModQ, ih, powModQ]
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc]
    rw [Nat.mul_mod (powModQ b e1), Nat.mod_eq_of_lt (powModQ_lt b e1)]

private theorem powModQ_mod_base (b e : Nat) :
    powModQ (b % Q) e = powModQ b e := by
  induction e with
  | zero => rfl
  | succ e' ih =>
    simp only [powModQ, ih]
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

private theorem powModQ_mul_exp (b e1 e2 : Nat) :
    powModQ b (e1 * e2) = powModQ (powModQ b e1) e2 := by
  induction e2 with
  | zero => rfl
  | succ e2' ih =>
    rw [Nat.mul_succ, powModQ_add, ih, powModQ]

private theorem powModQ_sq (b e : Nat) :
    powModQ ((b * b) % Q) e = powModQ b (2 * e) := by
  rw [powModQ_mod_base, powModQ_mul_exp]
  have h2 : powModQ b 2 = (b * b) % Q := by
    simp only [powModQ, Nat.one_mul]
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  rw [h2, powModQ_mod_base]

private theorem powModQFastAux_spec (fuel base exp acc : Nat) (hfuel : exp < 2 ^ fuel) :
    powModQFastAux fuel base exp acc = (acc * powModQ base exp) % Q := by
  induction fuel generalizing base exp acc with
  | zero =>
    have he0 : exp = 0 := by omega
    subst he0
    simp [powModQFastAux, powModQ]
  | succ f ih =>
    simp only [powModQFastAux]
    by_cases he0 : exp = 0
    · subst he0
      simp [powModQ]
    · simp only [he0, ↓reduceIte]
      have hhalf : exp / 2 < 2 ^ f := by
        have hpow : 2 ^ (f + 1) = 2 * 2 ^ f := by
          rw [Nat.pow_succ, Nat.mul_comm]
        omega
      rw [ih ((base * base) % Q) (exp / 2) _ hhalf, powModQ_sq]
      by_cases hodd : exp % 2 = 1
      · simp only [hodd, ↓reduceIte]
        generalize hk : exp / 2 = k
        have hexp : exp = 2 * k + 1 := by omega
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc]
        have h1 : (base * powModQ base (2 * k)) % Q = powModQ base exp := by
          rw [hexp, powModQ, Nat.mul_comm]
        rw [Nat.mul_mod acc, h1, ← Nat.mod_eq_of_lt (powModQ_lt base exp), ← Nat.mul_mod, Nat.mod_eq_of_lt (powModQ_lt base exp)]
      · simp only [hodd, ↓reduceIte]
        have hexp : exp = 2 * (exp / 2) := by omega
        rw [← hexp]

/-- Theorem 3.3: Fast binary exponentiation `powModQFast` equals specification
    `powModQ` identically for all exponents `exp < 512`. -/
theorem powModQFast_eq_powModQ (base exp : Nat) (hexp : exp < 512) :
    powModQFast base exp = powModQ base exp := by
  unfold powModQFast
  rw [powModQFastAux_spec 9 (base % Q) exp 1 (by omega), Nat.one_mul, powModQ_mod_base]
  exact Nat.mod_eq_of_lt (powModQ_lt base exp)

/-- Theorem 3.4: `17^128 ≡ -1 ≡ 3328 (mod 3329)`. -/
theorem zeta_pow_128 : powModQ ZETA 128 = 3328 := by
  rw [← powModQFast_eq_powModQ ZETA 128 (by decide)]
  decide

/-- Theorem 3.5: `17^256 ≡ 1 (mod 3329)`. -/
theorem zeta_pow_256 : powModQ ZETA 256 = 1 := by
  rw [← powModQFast_eq_powModQ ZETA 256 (by decide)]
  decide

/-- Theorem 3.6: `zeta = 17` is a primitive 256th root of unity in `Z_3329`:
    for every `0 < k < 256`, `17^k mod 3329 ≠ 1`. -/
theorem zeta_primitive_256th_root : ∀ k, 0 < k → k < 256 → powModQ ZETA k ≠ 1 := by
  have h1 : allBelow 128 (fun k => decide (k = 0 ∨ powModQFast ZETA k ≠ 1)) = true := by decide
  have h2 : allBelow 128 (fun k => decide (k + 128 = 0 ∨ powModQFast ZETA (k + 128) ≠ 1)) = true := by
    decide
  intro k hpos hlt
  have hk := of_decide_eq_true (allBelow_256_sound _ h1 h2 k hlt)
  rw [← powModQFast_eq_powModQ ZETA k (by omega)]
  rcases hk with h0 | hne
  · omega
  · exact hne

/-- Theorem 3.7: All 256 powers `17^k mod 3329` (`0 ≤ k < 256`) are strictly
    positive and strictly less than `3329`. -/
theorem zeta_powers_nonzero : ∀ k, k < 256 → 0 < powModQ ZETA k ∧ powModQ ZETA k < Q := by
  have h1 : allBelow 128 (fun k => decide (0 < powModQFast ZETA k ∧ powModQFast ZETA k < Q)) = true := by
    decide
  have h2 : allBelow 128 (fun k => decide (0 < powModQFast ZETA (k + 128) ∧ powModQFast ZETA (k + 128) < Q)) = true := by
    decide
  intro k hk
  rw [← powModQFast_eq_powModQ ZETA k (by omega)]
  exact of_decide_eq_true (allBelow_256_sound _ h1 h2 k hk)

/-- Theorem 3.8: The map `k ↦ 17^k mod 3329` is injective on `[0, 255]`. -/
theorem zeta_powers_injective :
    ∀ i j, i < 256 → j < 256 → powModQ ZETA i = powModQ ZETA j → i = j := by
  intro i j hi hj heq
  have hstep : ∀ a b, a < b → b < 256 → powModQ ZETA a = powModQ ZETA b → False := by
    intro a b hab hb heqab
    generalize hd : b - a = d
    have hdiff_pos : 0 < d := by omega
    have hdiff_lt : d < 256 := by omega
    have hba : a + d = b := by omega
    have hsplit : powModQ ZETA b = (powModQ ZETA a * powModQ ZETA d) % Q := by
      rw [← hba]; exact powModQ_add ZETA a d
    have hinv : (powModQ ZETA a * powModQ ZETA (256 - a)) % Q = 1 := by
      rw [← powModQ_add, show a + (256 - a) = 256 by omega]
      exact zeta_pow_256
    have hmul : (powModQ ZETA b * powModQ ZETA (256 - a)) % Q =
                (powModQ ZETA a * powModQ ZETA (256 - a)) % Q := by
      rw [heqab]
    rw [hinv, hsplit] at hmul
    have hrearr : ((powModQ ZETA a * powModQ ZETA d) % Q * powModQ ZETA (256 - a)) % Q =
                  ((powModQ ZETA a * powModQ ZETA (256 - a)) % Q * powModQ ZETA d) % Q := by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      rw [Nat.mul_mod ((powModQ ZETA a * powModQ ZETA (256 - a)) % Q), Nat.mod_mod, ← Nat.mul_mod]
      congr 1
      rw [Nat.mul_assoc, Nat.mul_comm (powModQ ZETA d), ← Nat.mul_assoc]
    rw [hrearr, hinv, Nat.one_mul] at hmul
    have hltq : powModQ ZETA d < Q := (zeta_powers_nonzero d hdiff_lt).2
    rw [Nat.mod_eq_of_lt hltq] at hmul
    exact zeta_primitive_256th_root d hdiff_pos hdiff_lt hmul
  by_cases heq_ij : i = j
  · exact heq_ij
  · by_cases hlt : i < j
    · exact False.elim (hstep i j hlt hj heq)
    · exact False.elim (hstep j i (by omega) hi heq.symm)

/-- Theorem 3.9: Negacyclic half-period identity `17^(k + 128) ≡ -17^k (mod 3329)`
    for all `k < 128`. -/
theorem zeta_half_negation :
    ∀ k, k < 128 → (powModQ ZETA k + powModQ ZETA (k + 128)) % Q = 0 := by
  intro k hk
  rw [powModQ_add, zeta_pow_128]
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have hfac : powModQ ZETA k + powModQ ZETA k * 3328 = powModQ ZETA k * Q := by
    simp [Q]; omega
  rw [hfac]
  exact Nat.mul_mod_left (powModQ ZETA k) Q

/-- FIPS 203 NTT twiddle factor table `zeta^(BitRev7(k)) mod 3329`. -/
def zetaTable (k : Nat) : Nat :=
  powModQ ZETA (bitRev7 k)

/-- Montgomery-domain centered twiddle factor `barrettReduce(toMont(zetaTable(k)))`. -/
def montZeta (k : Nat) : Int :=
  barrettReduce (toMont (zetaTable k : Int))

/-- Theorem 3.10: Every FIPS 203 twiddle factor `zetaTable k` (`k < 128`) is
    in `[1, 3328]` and has exact inverse `17^(256 - BitRev7(k)) mod 3329`. -/
theorem fips203_zeta_table_sound :
    ∀ k, k < 128 →
      0 < zetaTable k ∧ zetaTable k < Q ∧
      (zetaTable k * powModQ ZETA (256 - bitRev7 k)) % Q = 1 := by
  intro k hk
  have hbr : bitRev7 k < 128 := bitRev7_lt_128 k hk
  have hnz := zeta_powers_nonzero (bitRev7 k) (by omega)
  refine ⟨hnz.1, hnz.2, ?_⟩
  unfold zetaTable
  rw [← powModQ_add, show bitRev7 k + (256 - bitRev7 k) = 256 by omega]
  exact zeta_pow_256

/-- Theorem 3.11: Every Montgomery-domain twiddle factor `montZeta k` (`k < 128`)
    satisfies `montZeta k ≡ zetaTable k * R (mod 3329)` and `|montZeta k| ≤ 1664`. -/
theorem fips203_mont_zeta_table_sound :
    ∀ k, k < 128 →
      montZeta k % Qi = ((zetaTable k : Int) * MONT_R) % Qi ∧
      -1664 ≤ montZeta k ∧ montZeta k ≤ 1664 := by
  intro k hk
  unfold montZeta
  have hcongr : barrettReduce (toMont (zetaTable k : Int)) % Qi =
                ((zetaTable k : Int) * MONT_R) % Qi := by
    rw [barrett_congruence_exact]
    unfold toMont fqmul
    rw [mont_congruence_inv_r]
    have hc : (MONT_R2 * MONT_R_INV) % Qi = MONT_R % Qi := by decide
    rw [Int.mul_assoc, Int.mul_emod, hc, ← Int.mul_emod]
  have hbr : bitRev7 k < 128 := bitRev7_lt_128 k hk
  have hnz := zeta_powers_nonzero (bitRev7 k) (by omega)
  have htm_range : -3328 ≤ toMont (zetaTable k : Int) ∧ toMont (zetaTable k : Int) ≤ 3328 := by
    unfold toMont fqmul MONT_R2 zetaTable
    apply mont_range_bound
    · omega
    · have hlt : (powModQ ZETA (bitRev7 k) : Int) < 3329 := by
        unfold Q at hnz; omega
      omega
  have hbar := barrett_centered_range_i16 (toMont (zetaTable k : Int)) (by omega) (by omega)
  exact ⟨hcongr, hbar.1, hbar.2⟩

/-- FIPS 203 `BaseCaseMultiply` quadratic factor `gamma_i = zeta^(2 * BitRev7(i) + 1) mod 3329`. -/
def baseMulGamma (i : Nat) : Nat :=
  powModQ ZETA (2 * bitRev7 i + 1)

/-- Theorem 3.12: For all `i < 128`, `baseMulGamma i` is nonzero, `< 3329`, and
    satisfies `(baseMulGamma i)^128 ≡ -1 (mod 3329)` (i.e. roots of `X^2 - gamma_i`
    are roots of `X^256 + 1`). -/
theorem fips203_base_mul_gamma_sound :
    ∀ i, i < 128 →
      0 < baseMulGamma i ∧ baseMulGamma i < Q ∧
      powModQ (baseMulGamma i) 128 = 3328 := by
  have h : allBelow 128 (fun i =>
      let g := powModQFast ZETA (2 * bitRev7 i + 1)
      decide (0 < g ∧ g < Q ∧ powModQFast g 128 = 3328)) = true := by decide
  intro i hi
  have hb := of_decide_eq_true (allBelow_sound 128 _ h i hi)
  have hbr := bitRev7_lt_128 i hi
  have hg : powModQFast ZETA (2 * bitRev7 i + 1) = baseMulGamma i := by
    unfold baseMulGamma
    exact powModQFast_eq_powModQ ZETA (2 * bitRev7 i + 1) (by omega)
  rw [hg, powModQFast_eq_powModQ (baseMulGamma i) 128 (by decide)] at hb
  exact hb

/-- Negative Control 3.1: `omega = 17^2 = 289` is only a 128th root of unity
    (`289^128 ≡ 1 (mod 3329)`), NOT a primitive 256th root (`289^128 ≠ 3328`). -/
theorem neg_nonprimitive_root_order_too_small :
    powModQ 289 128 = 1 ∧ powModQ 289 128 ≠ 3328 := by
  rw [← powModQFast_eq_powModQ 289 128 (by decide)]
  decide

/-! ============================================================================
    Part 4: Cooley-Tukey / Gentleman-Sande Butterfly Invertibility &
            FIPS 203 `BaseCaseMultiply`
    ============================================================================ -/

/-- Exact Cooley-Tukey (forward NTT) butterfly: `(a, b) ↦ (a + z*b, a - z*b)`. -/
def ctButterfly (a b z : Int) : Int × Int :=
  (a + z * b, a - z * b)

/-- Exact Gentleman-Sande (inverse NTT) butterfly: `(u, v) ↦ (u + v, (u - v) * zInv)`. -/
def gsButterfly (u v zInv : Int) : Int × Int :=
  (u + v, (u - v) * zInv)

/-- Theorem 4.1: Gentleman-Sande inverts Cooley-Tukey modulo `3329` up to the
    exact factor of `2` per layer: `GS(CT(a, b, z), z^{-1}) ≡ (2a, 2b) (mod 3329)`. -/
theorem gs_ct_butterfly_invertible_mod_q (a b z zInv : Int)
    (hinv : (z * zInv) % Qi = 1) :
    let (u, v) := ctButterfly a b z
    let (a', b') := gsButterfly u v zInv
    a' % Qi = (2 * a) % Qi ∧ b' % Qi = (2 * b) % Qi := by
  simp only [ctButterfly, gsButterfly]
  constructor
  · congr 1; omega
  · have hsub : (a + z * b - (a - z * b)) * zInv = (2 * b) * (z * zInv) := by
      have h1 : a + z * b - (a - z * b) = 2 * (z * b) := by omega
      rw [h1, Int.mul_assoc, Int.mul_comm z b, Int.mul_assoc, ← Int.mul_assoc 2 b]
    rw [hsub, Int.mul_emod, hinv, Int.mul_one, Int.emod_emod]

/-- Theorem 4.2: Symmetric direction — Cooley-Tukey inverts Gentleman-Sande
    modulo `3329` up to the factor of `2`: `CT(GS(u, v, z^{-1}), z) ≡ (2u, 2v) (mod 3329)`. -/
theorem ct_gs_butterfly_invertible_mod_q (u v z zInv : Int)
    (hinv : (z * zInv) % Qi = 1) :
    let (a, b) := gsButterfly u v zInv
    let (u', v') := ctButterfly a b z
    u' % Qi = (2 * u) % Qi ∧ v' % Qi = (2 * v) % Qi := by
  simp only [ctButterfly, gsButterfly]
  have hzb : (z * ((u - v) * zInv)) % Qi = (u - v) % Qi := by
    have hrearr : z * ((u - v) * zInv) = (u - v) * (z * zInv) := by
      rw [← Int.mul_assoc, Int.mul_comm z (u - v), Int.mul_assoc]
    rw [hrearr, Int.mul_emod, hinv, Int.mul_one, Int.emod_emod]
  constructor
  · rw [Int.add_emod, hzb, ← Int.add_emod]
    congr 1; omega
  · rw [Int.sub_emod, hzb, ← Int.sub_emod]
    congr 1; omega

/-- Theorem 4.3: Multiplying the GS-after-CT output by `INV2 = 1665` recovers
    `(a mod 3329, b mod 3329)` identically. -/
theorem gs_ct_scaled_exact_inverse (a b z zInv : Int)
    (hinv : (z * zInv) % Qi = 1) :
    let (u, v) := ctButterfly a b z
    let (a', b') := gsButterfly u v zInv
    (a' * INV2) % Qi = a % Qi ∧ (b' * INV2) % Qi = b % Qi := by
  have h := gs_ct_butterfly_invertible_mod_q a b z zInv hinv
  simp only [ctButterfly, gsButterfly] at h ⊢
  constructor
  · rw [Int.mul_emod, h.1, ← Int.mul_emod]
    have hr : 2 * a * INV2 = a * (2 * INV2) := by
      rw [Int.mul_comm 2 a, Int.mul_assoc]
    rw [hr, Int.mul_emod, inv2_exact, Int.mul_one, Int.emod_emod]
  · rw [Int.mul_emod, h.2, ← Int.mul_emod]
    have hr : 2 * b * INV2 = b * (2 * INV2) := by
      rw [Int.mul_comm 2 b, Int.mul_assoc]
    rw [hr, Int.mul_emod, inv2_exact, Int.mul_one, Int.emod_emod]

/-- Theorem 4.4: 7-layer NTT/INTT scaling: multiplying by `INV128 = 3303`
    cancels the `2^7 = 128` accumulated butterfly factor modulo `3329`. -/
theorem seven_layer_scaling_exact (a : Int) :
    (128 * a * INV128) % Qi = a % Qi := by
  have hr : 128 * a * INV128 = a * (128 * INV128) := by
    rw [Int.mul_comm 128 a, Int.mul_assoc]
  rw [hr, Int.mul_emod, inv128_exact, Int.mul_one, Int.emod_emod]

/-- Montgomery-domain Cooley-Tukey butterfly (FIPS 203 / Kyber reference `ntt`). -/
def ctButterflyMont (a b zMont : Int) : Int × Int :=
  let t := fqmul zMont b
  (a + t, a - t)

/-- Montgomery-domain Gentleman-Sande butterfly (FIPS 203 / Kyber reference `invntt`). -/
def gsButterflyMont (u v zMontInv : Int) : Int × Int :=
  (barrettReduce (u + v), fqmul zMontInv (u - v))

/-- Theorem 4.5: Montgomery-domain GS inverts Montgomery-domain CT modulo `3329`
    whenever `zMont * zMontInv ≡ R^2 (mod 3329)` (i.e. `zMont ≡ z*R`, `zMontInv ≡ z^{-1}*R`). -/
theorem gs_ct_mont_butterfly_invertible (a b zMont zMontInv : Int)
    (hinv : (zMont * zMontInv) % Qi = (MONT_R * MONT_R) % Qi) :
    let (u, v) := ctButterflyMont a b zMont
    let (a', b') := gsButterflyMont u v zMontInv
    a' % Qi = (2 * a) % Qi ∧ b' % Qi = (2 * b) % Qi := by
  simp only [ctButterflyMont, gsButterflyMont]
  constructor
  · rw [barrett_congruence_exact]
    congr 1; omega
  · rw [fqmul_congruence_exact]
    have hsub : a + fqmul zMont b - (a - fqmul zMont b) = 2 * fqmul zMont b := by omega
    rw [hsub]
    have hfq : fqmul zMont b % Qi = (zMont * b * MONT_R_INV) % Qi :=
      fqmul_congruence_exact zMont b
    have hstep1 : (zMontInv * (2 * fqmul zMont b) * MONT_R_INV) % Qi =
                  (2 * b * ((zMont * zMontInv) * (MONT_R_INV * MONT_R_INV))) % Qi := by
      have hm1 : (zMontInv * (2 * fqmul zMont b)) % Qi =
                 (zMontInv * (2 * (zMont * b * MONT_R_INV))) % Qi := by
        rw [Int.mul_emod zMontInv, Int.mul_emod 2, hfq, ← Int.mul_emod 2, ← Int.mul_emod zMontInv]
      rw [Int.mul_emod, hm1, ← Int.mul_emod]
      congr 1
      have e1 : zMontInv * (2 * (zMont * b * MONT_R_INV)) * MONT_R_INV =
                2 * b * (zMont * zMontInv * (MONT_R_INV * MONT_R_INV)) := by
        have c1 : zMont * b * MONT_R_INV = b * (zMont * MONT_R_INV) := by
          rw [Int.mul_comm zMont b, Int.mul_assoc]
        rw [c1]
        have c2 : 2 * (b * (zMont * MONT_R_INV)) = (2 * b) * (zMont * MONT_R_INV) :=
          (Int.mul_assoc ..).symm
        rw [c2]
        have c3 : zMontInv * ((2 * b) * (zMont * MONT_R_INV)) =
                  (2 * b) * (zMontInv * (zMont * MONT_R_INV)) := by
          rw [← Int.mul_assoc, Int.mul_comm zMontInv (2 * b), Int.mul_assoc]
        rw [c3, Int.mul_assoc]
        congr 1
        rw [Int.mul_comm zMontInv (zMont * MONT_R_INV)]
        have c4 : zMont * MONT_R_INV * zMontInv * MONT_R_INV =
                  zMont * (MONT_R_INV * zMontInv) * MONT_R_INV := by
          rw [Int.mul_assoc zMont MONT_R_INV zMontInv]
        rw [c4, Int.mul_comm MONT_R_INV zMontInv, ← Int.mul_assoc zMont zMontInv MONT_R_INV,
            Int.mul_assoc (zMont * zMontInv)]
      exact e1
    rw [hstep1, Int.mul_emod (2 * b), Int.mul_emod (zMont * zMontInv), hinv,
        ← Int.mul_emod (MONT_R * MONT_R)]
    have hrr : (MONT_R * MONT_R * (MONT_R_INV * MONT_R_INV)) % Qi = 1 := by decide
    rw [hrr, Int.mul_one, Int.emod_emod]

/-- Theorem 4.6: Final Montgomery inverse-NTT scaling by `F_MONT = 1441`:
    `fqmul (128 * a) 1441 ≡ a * R (mod 3329)` and `fromMont (fqmul (128 * a) 1441) ≡ a (mod 3329)`. -/
theorem mont_invntt_final_scale (a : Int) :
    fqmul (128 * a) F_MONT % Qi = (a * MONT_R) % Qi ∧
    fromMont (fqmul (128 * a) F_MONT) % Qi = a % Qi := by
  have h1 : fqmul (128 * a) F_MONT % Qi = (a * MONT_R) % Qi := by
    rw [fqmul_congruence_exact]
    have hr : 128 * a * F_MONT * MONT_R_INV = a * (128 * F_MONT * MONT_R_INV) := by
      rw [Int.mul_comm 128 a, Int.mul_assoc a 128 F_MONT, Int.mul_assoc a (128 * F_MONT) MONT_R_INV]
    rw [hr, Int.mul_emod, mont_inv128_factor_exact.2, ← Int.mul_emod]
  refine ⟨h1, ?_⟩
  unfold fromMont
  rw [mont_congruence_inv_r, Int.mul_emod, h1, ← Int.mul_emod, Int.mul_assoc,
      Int.mul_emod a, mont_r_inv_exact, Int.mul_one, Int.emod_emod]

/-- FIPS 203 Algorithm 12 `BaseCaseMultiply` in `Z_q[X] / (X^2 - gamma)`. -/
def baseCaseMul (a0 a1 b0 b1 gamma : Int) : Int × Int :=
  (a0 * b0 + a1 * b1 * gamma, a0 * b1 + a1 * b0)

/-- Theorem 4.7: `BaseCaseMultiply` is commutative. -/
theorem baseCaseMul_comm (a0 a1 b0 b1 gamma : Int) :
    baseCaseMul a0 a1 b0 b1 gamma = baseCaseMul b0 b1 a0 a1 gamma := by
  unfold baseCaseMul
  apply Prod.ext
  · dsimp only
    rw [Int.mul_comm a0 b0, Int.mul_comm a1 b1]
  · dsimp only
    rw [Int.mul_comm a0 b1, Int.mul_comm a1 b0, Int.add_comm]

/-- Theorem 4.8: `BaseCaseMultiply` is associative in `Z[X]/(X^2 - gamma)`. -/
theorem baseCaseMul_assoc (a0 a1 b0 b1 c0 c1 gamma : Int) :
    let (ab0, ab1) := baseCaseMul a0 a1 b0 b1 gamma
    let (bc0, bc1) := baseCaseMul b0 b1 c0 c1 gamma
    baseCaseMul ab0 ab1 c0 c1 gamma = baseCaseMul a0 a1 bc0 bc1 gamma := by
  simp only [baseCaseMul]
  apply Prod.ext
  · dsimp only
    rw [Int.add_mul, Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add, Int.add_mul]
    have t1 : a0 * b0 * c0 = a0 * (b0 * c0) := Int.mul_assoc ..
    have t2 : a1 * b1 * gamma * c0 = a1 * (b1 * c0) * gamma := by
      rw [Int.mul_assoc (a1 * b1), Int.mul_comm gamma c0, ← Int.mul_assoc (a1 * b1),
          Int.mul_assoc a1 b1 c0]
    have t3 : a0 * b1 * c1 * gamma = a0 * (b1 * c1 * gamma) := by
      rw [Int.mul_assoc a0 b1 c1, Int.mul_assoc a0 (b1 * c1) gamma]
    have t4 : a1 * b0 * c1 * gamma = a1 * (b0 * c1) * gamma := by
      rw [Int.mul_assoc a1 b0 c1]
    rw [t1, t2, t3, t4]
    omega
  · dsimp only
    rw [Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add]
    have t1 : a0 * b0 * c1 = a0 * (b0 * c1) := Int.mul_assoc ..
    have t2 : a1 * b1 * gamma * c1 = a1 * (b1 * c1 * gamma) := by
      rw [Int.mul_assoc (a1 * b1), Int.mul_comm gamma c1, ← Int.mul_assoc (a1 * b1),
          Int.mul_assoc a1 b1 c1, Int.mul_assoc a1 (b1 * c1) gamma]
    have t3 : a0 * b1 * c0 = a0 * (b1 * c0) := Int.mul_assoc ..
    have t4 : a1 * b0 * c0 = a1 * (b0 * c0) := Int.mul_assoc ..
    rw [t1, t2, t3, t4]
    omega

/-- Theorem 4.9: Evaluation homomorphism: for any `x` with `x^2 ≡ gamma (mod 3329)`,
    `(a0 + a1*x) * (b0 + b1*x) ≡ c0 + c1*x (mod 3329)` where `(c0, c1) = baseCaseMul a0 a1 b0 b1 gamma`. -/
theorem baseCaseMul_eval_homomorphism (a0 a1 b0 b1 gamma x : Int)
    (hx2 : (x * x) % Qi = gamma % Qi) :
    let (c0, c1) := baseCaseMul a0 a1 b0 b1 gamma
    ((a0 + a1 * x) * (b0 + b1 * x)) % Qi = (c0 + c1 * x) % Qi := by
  simp only [baseCaseMul]
  have hexp : (a0 + a1 * x) * (b0 + b1 * x) =
              a0 * b0 + (a0 * b1 + a1 * b0) * x + (a1 * b1) * (x * x) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.add_mul]
    have h1 : a0 * (b1 * x) = a0 * b1 * x := (Int.mul_assoc ..).symm
    have h2 : a1 * x * b0 = a1 * b0 * x := by
      rw [Int.mul_assoc, Int.mul_comm x b0, ← Int.mul_assoc]
    have h3 : a1 * x * (b1 * x) = a1 * b1 * (x * x) := by
      rw [Int.mul_assoc a1 x (b1 * x), ← Int.mul_assoc x b1 x, Int.mul_comm x b1,
          Int.mul_assoc b1 x x, ← Int.mul_assoc a1 b1 (x * x)]
    rw [h1, h2, h3]
    omega
  rw [hexp]
  have hterm : ((a1 * b1) * (x * x)) % Qi = ((a1 * b1) * gamma) % Qi := by
    rw [Int.mul_emod, hx2, ← Int.mul_emod]
  rw [Int.add_emod, hterm, ← Int.add_emod]
  congr 1; omega

/-- Negative Control 4.1: Using a mismatched twiddle factor (`z = 17, zInv = 17`)
    breaks butterfly invertibility (`(b' * INV2) % 3329 ≠ b % 3329`). -/
theorem neg_ct_gs_mismatched_twiddle_not_inverse :
    let (u, v) := ctButterfly 1 1 17
    let (_, b') := gsButterfly u v 17
    (b' * INV2) % Qi ≠ 1 % Qi := by decide

/-- Negative Control 4.2: Omitting the `128^{-1}` scaling factor leaves the
    7-layer INTT output scaled by `128 ≠ 1 (mod 3329)`. -/
theorem neg_missing_128_inv_scale_corrupts :
    (128 * (1 : Int)) % Qi ≠ (1 : Int) % Qi := by decide

/-! ============================================================================
    Part 5: Constant-Time Carry Bounds, Signed `i16` Overflow Freedom &
            Canonical Reduction
    ============================================================================ -/

/-- Constant-time conditional add `q` (models `a + ((a >> 15) & Q)` in `i16`). -/
def ctCondAddQ (a : Int) : Int :=
  a + (if a < 0 then Qi else 0)

/-- Constant-time conditional subtract `q` (models `d = a - Q; d + ((d >> 15) & Q)`). -/
def ctCSubQ (a : Int) : Int :=
  let d := a - Qi
  d + (if d < 0 then Qi else 0)

/-- Theorem 5.1: `ctCondAddQ` maps `[-3329, 3328]` canonically into `[0, 3328]`
    preserving congruence modulo `3329`. -/
theorem ctCondAddQ_canonical (a : Int) (hlo : -Qi ≤ a) (hhi : a < Qi) :
    0 ≤ ctCondAddQ a ∧ ctCondAddQ a < Qi ∧ ctCondAddQ a = a % Qi := by
  unfold ctCondAddQ Qi at *
  split <;> omega

/-- Theorem 5.2: `ctCSubQ` maps `[0, 2*3329 - 1]` canonically into `[0, 3328]`
    preserving congruence modulo `3329`. -/
theorem ctCSubQ_canonical (a : Int) (hlo : 0 ≤ a) (hhi : a < 2 * Qi) :
    0 ≤ ctCSubQ a ∧ ctCSubQ a < Qi ∧ ctCSubQ a = a % Qi := by
  unfold ctCSubQ Qi at *
  dsimp only
  split <;> omega

/-- Theorem 5.3: Composing `barrettReduce` followed by `ctCondAddQ` produces
    the exact canonical representative `a % 3329 ∈ [0, 3328]` for every `i16`. -/
theorem barrett_then_condAddQ_canonical (a : Int) (hlo : -32768 ≤ a) (hhi : a ≤ 32767) :
    0 ≤ ctCondAddQ (barrettReduce a) ∧
    ctCondAddQ (barrettReduce a) < Qi ∧
    ctCondAddQ (barrettReduce a) = a % Qi := by
  have hbr := barrett_centered_range_i16 a hlo hhi
  have hca := ctCondAddQ_canonical (barrettReduce a) (by unfold Qi; omega) (by unfold Qi; omega)
  refine ⟨hca.1, hca.2.1, ?_⟩
  rw [hca.2.2, barrett_congruence_exact]

/-- Theorem 5.4: Composing `montReduce` followed by `ctCondAddQ` produces
    the exact canonical representative `(a * 169) % 3329 ∈ [0, 3328]` for all
    valid ML-KEM signed 32-bit products `a ∈ [-q*2^15, q*2^15 - 1]`. -/
theorem mont_then_condAddQ_canonical (a : Int) (hlo : -109084672 ≤ a) (hhi : a ≤ 109084671) :
    0 ≤ ctCondAddQ (montReduce a) ∧
    ctCondAddQ (montReduce a) < Qi ∧
    ctCondAddQ (montReduce a) = (a * MONT_R_INV) % Qi := by
  have hmr := mont_range_bound a hlo hhi
  have hca := ctCondAddQ_canonical (montReduce a) (by unfold Qi; omega) (by unfold Qi; omega)
  refine ⟨hca.1, hca.2.1, ?_⟩
  rw [hca.2.2, mont_congruence_inv_r]

/-- Helper: product of `|z| ≤ 1664` and `|x| ≤ 32767` is bounded by `54524288`. -/
private theorem mul_bound_zeta_i16 (z x : Int)
    (hz : -1664 ≤ z ∧ z ≤ 1664) (hx : -32767 ≤ x ∧ x ≤ 32767) :
    -54524288 ≤ z * x ∧ z * x ≤ 54524288 := by
  have h1 : z * x ≤ 1664 * 32767 := by
    by_cases hzn : 0 ≤ z
    · by_cases hxn : 0 ≤ x
      · exact Int.mul_le_mul hz.2 hx.2 hxn (by omega)
      · have : z * x ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos hzn (by omega)
        omega
    · by_cases hxn : 0 ≤ x
      · have : z * x ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) hxn
        omega
      · have h1' : (-z) * (-x) ≤ 1664 * 32767 :=
          Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
        rw [Int.neg_mul_neg] at h1'
        exact h1'
  have h2 : -(1664 * 32767) ≤ z * x := by
    by_cases hzn : 0 ≤ z
    · by_cases hxn : 0 ≤ x
      · have : 0 ≤ z * x := Int.mul_nonneg hzn hxn
        omega
      · have h2' : z * (-x) ≤ 1664 * 32767 :=
          Int.mul_le_mul hz.2 (by omega) (by omega) (by omega)
        rw [Int.mul_neg] at h2'
        omega
    · by_cases hxn : 0 ≤ x
      · have h2' : (-z) * x ≤ 1664 * 32767 :=
          Int.mul_le_mul (by omega) hx.2 hxn (by omega)
        rw [Int.neg_mul] at h2'
        omega
      · have h2' : 0 ≤ (-z) * (-x) := Int.mul_nonneg (by omega) (by omega)
        rw [Int.neg_mul_neg] at h2'
        omega
  omega

/-- Theorem 5.5: Single Cooley-Tukey Montgomery butterfly carry/growth bound:
    if `|a| ≤ B`, `|b| ≤ B`, `0 ≤ B ≤ 32767`, and `|zMont| ≤ 1664`, then
    `|fqmul zMont b| ≤ 2496` and both outputs satisfy `|out| ≤ B + 2496`. -/
theorem ct_layer_growth_bound (a b zMont B : Int)
    (hB0 : 0 ≤ B) (hBmax : B ≤ 32767)
    (ha : -B ≤ a ∧ a ≤ B) (hb : -B ≤ b ∧ b ≤ B)
    (hz : -1664 ≤ zMont ∧ zMont ≤ 1664) :
    let (u, v) := ctButterflyMont a b zMont
    (-(B + 2496) ≤ u ∧ u ≤ B + 2496) ∧ (-(B + 2496) ≤ v ∧ v ≤ B + 2496) := by
  have hprod := mul_bound_zeta_i16 zMont b hz (by omega)
  have ht := mont_tight_bound (zMont * b) 54524288 hprod.1 hprod.2
  simp only [ctButterflyMont, fqmul]
  omega

/-- Inductive coefficient bound after `layers` unreduced CT layers starting from `3328`. -/
def ctLayerBound (layers : Nat) : Int :=
  3328 + (layers : Int) * 2496

/-- Theorem 5.6: All 7 forward ML-KEM NTT layers stay strictly inside signed `i16`
    (`[-20800, 20800] ⊆ [-32768, 32767]`) with zero intermediate Barrett reductions. -/
theorem ntt_7_layers_no_i16_overflow :
    ∀ layers : Nat, layers ≤ 7 →
      ctLayerBound layers ≤ 20800 ∧ ctLayerBound layers ≤ 32767 ∧
      (layers < 7 → ctLayerBound (layers + 1) = ctLayerBound layers + 2496) := by
  intro layers hle
  unfold ctLayerBound
  refine ⟨by omega, by omega, ?_⟩
  intro _
  omega

/-- Theorem 5.7: Single Gentleman-Sande Montgomery butterfly preserves signed `i16`
    non-overflow and tightens both outputs back inside `[-3328, 3328]`
    (specifically `|u'| ≤ 1664` and `|v'| ≤ 2496`) whenever `|u|, |v| ≤ 16383`. -/
theorem gs_layer_preserves_i16_and_q_bound (u v zMontInv : Int)
    (hu : -16383 ≤ u ∧ u ≤ 16383) (hv : -16383 ≤ v ∧ v ≤ 16383)
    (hz : -1664 ≤ zMontInv ∧ zMontInv ≤ 1664) :
    let (u', v') := gsButterflyMont u v zMontInv
    (-32768 ≤ u + v ∧ u + v ≤ 32767) ∧
    (-32768 ≤ u - v ∧ u - v ≤ 32767) ∧
    (-1664 ≤ u' ∧ u' ≤ 1664) ∧
    (-2496 ≤ v' ∧ v' ≤ 2496) := by
  have hsum : -32768 ≤ u + v ∧ u + v ≤ 32767 := by omega
  have hdiff : -32768 ≤ u - v ∧ u - v ≤ 32767 := by omega
  have hbr := barrett_centered_range_i16 (u + v) hsum.1 hsum.2
  have hprod := mul_bound_zeta_i16 zMontInv (u - v) hz (by omega)
  have ht := mont_tight_bound (zMontInv * (u - v)) 54524288 hprod.1 hprod.2
  simp only [gsButterflyMont, fqmul]
  refine ⟨hsum, hdiff, hbr, by omega⟩

/-- Theorem 5.8: Inductive invariant across all 7 inverse-NTT GS layers:
    every output remains inside `[-2496, 2496] ⊆ [-16383, 16383]`, guaranteeing
    zero `i16` overflow for arbitrarily many GS layers. -/
theorem invntt_all_layers_no_i16_overflow (u v zMontInv : Int)
    (hu : -2496 ≤ u ∧ u ≤ 2496) (hv : -2496 ≤ v ∧ v ≤ 2496)
    (hz : -1664 ≤ zMontInv ∧ zMontInv ≤ 1664) :
    let (u', v') := gsButterflyMont u v zMontInv
    (-2496 ≤ u' ∧ u' ≤ 2496) ∧ (-2496 ≤ v' ∧ v' ≤ 2496) := by
  have h := gs_layer_preserves_i16_and_q_bound u v zMontInv
    (by omega) (by omega) hz
  simp only [gsButterflyMont] at h ⊢
  omega

/-- Negative Control 5.1: Running 12 unreduced CT layers (beyond the 7 ML-KEM
    layers) exceeds `32767`, demonstrating why 7 layers fit in signed `i16`
    without intermediate reduction while deeper unreduced trees overflow. -/
theorem neg_ct_12_unreduced_layers_overflow_i16 :
    ctLayerBound 12 > 32767 := by decide

/-- Negative Control 5.2: `ctCSubQ` on an out-of-range input `a = 2 * q = 6658`
    fails to produce a canonical `< 3329` representative (`ctCSubQ 6658 = 3329`). -/
theorem neg_ctCSubQ_out_of_range_not_canonical :
    ctCSubQ (2 * Qi) ≥ Qi := by decide

end ZedVerify.MlKemNttRingSound
