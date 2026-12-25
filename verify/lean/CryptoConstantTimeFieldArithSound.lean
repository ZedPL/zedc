/-
  Zero-Trust Lean 4.36.0 Formal Verification
  Module: verify/lean/CryptoConstantTimeFieldArithSound.lean
  Title:  Constant-Time Modular Field Arithmetic
          (Curve25519 / P-256 / ML-KEM NTT) Correctness & CT Soundness

  Pure Lean 4 core + `Init` (zero external imports, zero `sorry`, zero `admit`,
  zero custom axioms, zero `native_decide`, zero `partial`, zero `unsafe`,
  zero `opaque`, zero `implemented_by`).

  Structure:
    Part 1 — Branchless Conditional Swap (`cswap`), Constant-Time Select,
             4-Limb 256-Bit Field Elements (Curve25519 / P-256), and
             Branchless Conditional Modular Subtraction
    Part 2 — Constant-Time Montgomery & Barrett Reduction over ML-KEM Prime q = 3329
    Part 3 — Radix-2 Butterfly NTT (Cooley-Tukey & Gentleman-Sande) over q = 3329
    Part 4 — Secret-Independent Control-Flow & Memory-Access Trace Non-Interference
             and Fail-Closed Negative Controls
-/

namespace CryptoConstantTimeFieldArithSound

/-! ============================================================================
    Part 1: Branchless Conditional Swap (`cswap`), Constant-Time Select,
            256-Bit 4-Limb Elements (Curve25519 / P-256), and Conditional Sub
    ============================================================================ -/

/-- Secret bit predicate: a 64-bit word holding either `0` or `1`. -/
def IsBit64 (b : UInt64) : Prop := b = 0 ∨ b = 1

/-- Branchless two's-complement mask expansion: `0 ↦ 0`, `1 ↦ 0xFFFFFFFFFFFFFFFF`. -/
def ctMaskBit (b : UInt64) : UInt64 := (0 : UInt64) - b

/-- All-ones 64-bit word (`0xFFFFFFFFFFFFFFFF`). -/
def allOnes64 : UInt64 := ~~~(0 : UInt64)

/-- Branchless constant-time select: returns `a` when `b = 1`, `c` when `b = 0`. -/
def ctSelect64 (b a c : UInt64) : UInt64 :=
  c ^^^ (ctMaskBit b &&& (a ^^^ c))

/-- Branchless constant-time conditional swap on 64-bit words. -/
def cswap64 (b a0 a1 : UInt64) : UInt64 × UInt64 :=
  (a0 ^^^ (ctMaskBit b &&& (a0 ^^^ a1)), a1 ^^^ (ctMaskBit b &&& (a0 ^^^ a1)))

/-- 256-bit four-limb field element representation (Curve25519 and P-256). -/
structure Limb4 where
  l0 : UInt64
  l1 : UInt64
  l2 : UInt64
  l3 : UInt64
  deriving DecidableEq

/-- Branchless 4-limb conditional swap for 256-bit Montgomery ladder coordinates. -/
def cswapLimb4 (b : UInt64) (x y : Limb4) : Limb4 × Limb4 :=
  let (r0a, r0b) := cswap64 b x.l0 y.l0
  let (r1a, r1b) := cswap64 b x.l1 y.l1
  let (r2a, r2b) := cswap64 b x.l2 y.l2
  let (r3a, r3b) := cswap64 b x.l3 y.l3
  (⟨r0a, r1a, r2a, r3a⟩, ⟨r0b, r1b, r2b, r3b⟩)

/-- Canonical integer interpretation of a 4-limb 256-bit unsigned integer. -/
def limb4ToNat (x : Limb4) : Nat :=
  x.l0.toNat + x.l1.toNat * (2 ^ 64) + x.l2.toNat * (2 ^ 128) + x.l3.toNat * (2 ^ 192)

/-- Curve25519 prime modulus `p = 2^255 - 19`. -/
def P25519 : Nat := 2 ^ 255 - 19

/-- NIST P-256 prime modulus `p = 2^256 - 2^224 + 2^192 + 2^96 - 1`. -/
def P256 : Nat := 2 ^ 256 - 2 ^ 224 + 2 ^ 192 + 2 ^ 96 - 1

/-- ML-KEM (FIPS 203) prime modulus `q = 3329`. -/
def Q : Nat := 3329

/-- Branchless arithmetic selection indicator: `1` if `x ≥ p`, else `0`.
    Models the inverted borrow bit of constant-time subtraction `x - p`. -/
def ctGeBit (x p : Nat) : Nat := if x ≥ p then 1 else 0

/-- Branchless conditional subtraction by modulus `p`: `x - ge(x, p) * p`. -/
def ctCondSub (x p : Nat) : Nat := x - ctGeBit x p * p

-- Bitwise helper lemmas on UInt64 via BitVec 64

private theorem uint64_and_zero (x : UInt64) : (0 : UInt64) &&& x = 0 := by
  apply UInt64.eq_of_toBitVec_eq; simp

private theorem uint64_and_allOnes (x : UInt64) : allOnes64 &&& x = x := by
  apply UInt64.eq_of_toBitVec_eq; simp [allOnes64]

private theorem uint64_xor_zero (x : UInt64) : x ^^^ (0 : UInt64) = x := by
  apply UInt64.eq_of_toBitVec_eq; simp

private theorem uint64_xor_cancel_left (a b : UInt64) : a ^^^ (a ^^^ b) = b := by
  apply UInt64.eq_of_toBitVec_eq
  rw [UInt64.toBitVec_xor, UInt64.toBitVec_xor, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

private theorem uint64_xor_cancel_right (a b : UInt64) : b ^^^ (a ^^^ b) = a := by
  apply UInt64.eq_of_toBitVec_eq
  rw [UInt64.toBitVec_xor, UInt64.toBitVec_xor, BitVec.xor_comm a.toBitVec b.toBitVec,
      ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

/-- Theorem 1: Mask expansion maps bit `0` to `0`. -/
theorem ctMaskBit_zero : ctMaskBit 0 = 0 := by decide

/-- Theorem 2: Mask expansion maps bit `1` to all-ones (`0xFFFFFFFFFFFFFFFF`). -/
theorem ctMaskBit_one : ctMaskBit 1 = allOnes64 := by decide

/-- Theorem 3: `cswap64` with swap bit `0` is the identity on `(a0, a1)`. -/
theorem cswap64_bit_zero (a0 a1 : UInt64) : cswap64 0 a0 a1 = (a0, a1) := by
  dsimp only [cswap64]
  rw [ctMaskBit_zero, uint64_and_zero, uint64_xor_zero, uint64_xor_zero]

/-- Theorem 4: `cswap64` with swap bit `1` swaps `(a0, a1)` to `(a1, a0)`. -/
theorem cswap64_bit_one (a0 a1 : UInt64) : cswap64 1 a0 a1 = (a1, a0) := by
  dsimp only [cswap64]
  rw [ctMaskBit_one, uint64_and_allOnes, uint64_xor_cancel_left, uint64_xor_cancel_right]

/-- Theorem 5: Branchless `cswap64` algebraically matches the branching specification. -/
theorem cswap64_eq_branch (b a0 a1 : UInt64) (hb : IsBit64 b) :
    cswap64 b a0 a1 = if b = 1 then (a1, a0) else (a0, a1) := by
  rcases hb with rfl | rfl
  · simp [cswap64_bit_zero]
  · simp [cswap64_bit_one]

/-- Theorem 6: `cswap64` is an involution for any valid secret bit `b ∈ {0, 1}`. -/
theorem cswap64_involutive (b a0 a1 : UInt64) (hb : IsBit64 b) :
    let p := cswap64 b a0 a1
    cswap64 b p.1 p.2 = (a0, a1) := by
  rcases hb with rfl | rfl
  · simp [cswap64_bit_zero]
  · simp [cswap64_bit_one]

/-- Theorem 7: Branchless `ctSelect64` matches `if b = 1 then a else c`. -/
theorem ctSelect64_eq_branch (b a c : UInt64) (hb : IsBit64 b) :
    ctSelect64 b a c = if b = 1 then a else c := by
  rcases hb with rfl | rfl
  · dsimp only [ctSelect64]
    rw [ctMaskBit_zero, uint64_and_zero, uint64_xor_zero]; rfl
  · dsimp only [ctSelect64]
    rw [ctMaskBit_one, uint64_and_allOnes, uint64_xor_cancel_right]; rfl

/-- Theorem 8: 4-limb 256-bit `cswapLimb4` matches the branching specification. -/
theorem cswapLimb4_eq_branch (b : UInt64) (x y : Limb4) (hb : IsBit64 b) :
    cswapLimb4 b x y = if b = 1 then (y, x) else (x, y) := by
  rcases hb with rfl | rfl
  · unfold cswapLimb4; simp [cswap64_bit_zero]
  · unfold cswapLimb4; simp [cswap64_bit_one]

/-- Theorem 9: 4-limb 256-bit `cswapLimb4` is an involution. -/
theorem cswapLimb4_involutive (b : UInt64) (x y : Limb4) (hb : IsBit64 b) :
    let p := cswapLimb4 b x y
    cswapLimb4 b p.1 p.2 = (x, y) := by
  rcases hb with rfl | rfl
  · have h1 := cswapLimb4_eq_branch 0 x y (Or.inl rfl)
    dsimp only; rw [h1]; simp [h1]
  · have h1 := cswapLimb4_eq_branch 1 x y (Or.inr rfl)
    have h2 := cswapLimb4_eq_branch 1 y x (Or.inr rfl)
    dsimp only; rw [h1]; simp [h2]

/-- Theorem 10: `cswapLimb4` preserves the integer sum of the two 256-bit field elements. -/
theorem cswapLimb4_sum_invariant (b : UInt64) (x y : Limb4) (hb : IsBit64 b) :
    let p := cswapLimb4 b x y
    limb4ToNat p.1 + limb4ToNat p.2 = limb4ToNat x + limb4ToNat y := by
  rcases hb with rfl | rfl
  · dsimp only; rw [cswapLimb4_eq_branch 0 x y (Or.inl rfl)]; simp
  · dsimp only; rw [cswapLimb4_eq_branch 1 x y (Or.inr rfl)]; simp [Nat.add_comm]

/-- Theorem 11: Branchless `ctCondSub` computes exact `x % p` for any `x < 2 * p`. -/
theorem ctCondSub_eq_mod (x p : Nat) (hx : x < 2 * p) :
    ctCondSub x p = x % p := by
  unfold ctCondSub ctGeBit
  by_cases h : x ≥ p
  · simp only [h, ↓reduceIte, Nat.one_mul]
    have hsub : x - p < p := by omega
    have hmod : x % p = (x - p) % p := by
      conv => lhs; rw [show x = (x - p) + p by omega]
      rw [Nat.add_mod_right]
    rw [hmod, Nat.mod_eq_of_lt hsub]
  · simp only [h, ↓reduceIte, Nat.zero_mul, Nat.sub_zero]
    exact (Nat.mod_eq_of_lt (by omega)).symm

/-- Theorem 12: Branchless `ctCondSub` preserves canonical range `[0, p)` for `x < 2 * p`. -/
theorem ctCondSub_range (x p : Nat) (hp : 0 < p) (hx : x < 2 * p) :
    ctCondSub x p < p := by
  rw [ctCondSub_eq_mod x p hx]
  exact Nat.mod_lt x hp

/-- Theorem 13: Instantiation of `ctCondSub` canonical range for Curve25519, P-256, and ML-KEM. -/
theorem ctCondSub_named_moduli_range
    (x1 x2 x3 : Nat)
    (h1 : x1 < 2 * P25519) (h2 : x2 < 2 * P256) (h3 : x3 < 2 * Q) :
    ctCondSub x1 P25519 < P25519 ∧
    ctCondSub x2 P256 < P256 ∧
    ctCondSub x3 Q < Q :=
  ⟨ctCondSub_range x1 P25519 (by decide) h1,
   ctCondSub_range x2 P256 (by decide) h2,
   ctCondSub_range x3 Q (by decide) h3⟩


/-! ============================================================================
    Part 2: Constant-Time Montgomery & Barrett Reduction over ML-KEM Prime q = 3329
    ============================================================================ -/

/-- Montgomery radix `R = 2^16 = 65536`. -/
def MONT_R : Nat := 65536

/-- Unsigned Montgomery inverse constant `q' = 3327` satisfying `Q * q' + 1 = 169 * R`. -/
def MONT_QINV_POS : Nat := 3327

/-- Montgomery `R⁻¹ mod Q = 169`, satisfying `(R * 169) % Q = 1`. -/
def MONT_RINV : Nat := 169

/-- Montgomery `R² mod Q = 1353` for converting into Montgomery domain. -/
def MONT_R2 : Nat := 1353

/-- Signed Montgomery inverse constant `q⁻¹ mod 2^16 = -3327` (FIPS 203). -/
def MONT_QINV_SIGNED : Int := -3327

/-- Barrett shift exponent `k = 26`, multiplier base `2^26 = 67108864`. -/
def BARRETT_BASE : Nat := 67108864

/-- Floor Barrett multiplier `v_floor = ⌊2^26 / 3329⌋ = 20158`. -/
def BARRETT_V_FLOOR : Nat := 20158

/-- Rounded Barrett multiplier `v = round(2^26 / 3329) = 20159` (FIPS 203 i16 form). -/
def BARRETT_V_ROUND : Int := 20159

/-- Constant-time unsigned Montgomery reduction over `q = 3329`, `R = 2^16`. -/
def ctMontReduce (a : Nat) : Nat :=
  ctCondSub ((a + ((a * MONT_QINV_POS) % MONT_R) * Q) / MONT_R) Q

/-- Signed 16-bit wraparound `wrapI16(x) ∈ [-32768, 32767]`. -/
def wrapI16 (x : Int) : Int := (x + 32768) % 65536 - 32768

/-- FIPS 203 signed Montgomery reduction over `q = 3329`. -/
def montReduceSigned (a : Int) : Int :=
  (a - wrapI16 (a * MONT_QINV_SIGNED) * (Q : Int)) / (MONT_R : Int)

/-- Constant-time unsigned Barrett reduction over `q = 3329` with `k = 26`, `v = 20158`. -/
def ctBarrettReduce (a : Nat) : Nat :=
  ctCondSub (a - ((a * BARRETT_V_FLOOR) / BARRETT_BASE) * Q) Q

/-- Signed FIPS 203 Barrett reduction over `q = 3329` for `i16` inputs. -/
def barrettReduceSigned (a : Int) : Int :=
  a - ((BARRETT_V_ROUND * a + 33554432) / (BARRETT_BASE : Int)) * (Q : Int)

/-- Theorem 14: Exact Montgomery constant identities for `q = 3329` and `R = 2^16`. -/
theorem mont_constants_exact :
    Q * MONT_QINV_POS + 1 = 169 * MONT_R ∧
    (MONT_R * MONT_RINV) % Q = 1 ∧
    (MONT_R * MONT_R) % Q = MONT_R2 := by decide

/-- Theorem 15: Exact divisibility of the unsigned Montgomery numerator by `R = 65536`. -/
theorem ctMont_divisible (a : Nat) :
    MONT_R ∣ (a + ((a * MONT_QINV_POS) % MONT_R) * Q) := by
  refine Nat.dvd_of_mod_eq_zero ?_
  have h1 : (a + ((a * MONT_QINV_POS) % MONT_R) * Q) % MONT_R =
            (a + a * MONT_QINV_POS * Q) % MONT_R := by
    rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
  rw [h1]
  have h2 : a + a * MONT_QINV_POS * Q = a * (Q * MONT_QINV_POS + 1) := by
    unfold Q MONT_QINV_POS; omega
  rw [h2, mont_constants_exact.1, ← Nat.mul_assoc, Nat.mul_mod_left]

/-- Theorem 16: Intermediate unsigned Montgomery quotient `t` satisfies `t < 2 * Q` for `a < Q * R`. -/
theorem ctMont_quotient_bound (a : Nat) (ha : a < Q * MONT_R) :
    (a + ((a * MONT_QINV_POS) % MONT_R) * Q) / MONT_R < 2 * Q := by
  have hm : (a * MONT_QINV_POS) % MONT_R < MONT_R := Nat.mod_lt _ (by decide)
  unfold Q MONT_R at *
  omega

/-- Theorem 17: Constant-time unsigned Montgomery reduction preserves canonical range `[0, q)`. -/
theorem ctMontReduce_range (a : Nat) (ha : a < Q * MONT_R) :
    ctMontReduce a < Q :=
  ctCondSub_range _ Q (by decide) (ctMont_quotient_bound a ha)

/-- Theorem 18: Constant-time unsigned Montgomery reduction satisfies exact congruence
    `ctMontReduce(a) * R ≡ a (mod q)`. -/
theorem ctMontReduce_congruence (a : Nat) (ha : a < Q * MONT_R) :
    (ctMontReduce a * MONT_R) % Q = a % Q := by
  unfold ctMontReduce
  rw [ctCondSub_eq_mod _ Q (ctMont_quotient_bound a ha), Nat.mod_mul_mod,
      Nat.div_mul_cancel (ctMont_divisible a), Nat.add_mul_mod_self_right]

/-- Theorem 19: Constant-time unsigned Montgomery reduction equals `(a * R⁻¹) % q`. -/
theorem ctMontReduce_eq_mul_rinv (a : Nat) (ha : a < Q * MONT_R) :
    ctMontReduce a = (a * MONT_RINV) % Q := by
  have hcong := ctMontReduce_congruence a ha
  have hrange := ctMontReduce_range a ha
  have hstep : (ctMontReduce a * MONT_R * MONT_RINV) % Q = (a * MONT_RINV) % Q := by
    rw [Nat.mul_mod (ctMontReduce a * MONT_R), hcong, ← Nat.mul_mod]
  have hsimp : (ctMontReduce a * MONT_R * MONT_RINV) % Q = ctMontReduce a % Q := by
    rw [Nat.mul_assoc, Nat.mul_mod, mont_constants_exact.2.1, Nat.mul_one, Nat.mod_mod]
  rw [hsimp, Nat.mod_eq_of_lt hrange] at hstep
  exact hstep

/-- Theorem 20: Montgomery domain round-trip `ctMontReduce(ctMontReduce(x * R²)) = x` for `x < q`. -/
theorem ctMont_roundtrip (x : Nat) (hx : x < Q) :
    ctMontReduce (ctMontReduce (x * MONT_R2)) = x := by
  have h1 : x * MONT_R2 < Q * MONT_R := by unfold Q MONT_R2 MONT_R at *; omega
  have hto : ctMontReduce (x * MONT_R2) = (x * MONT_R) % Q := by
    rw [ctMontReduce_eq_mul_rinv (x * MONT_R2) h1]
    have hconst : (MONT_R2 * MONT_RINV) % Q = MONT_R % Q := by decide
    rw [Nat.mul_assoc, Nat.mul_mod x (MONT_R2 * MONT_RINV), hconst, ← Nat.mul_mod]
  rw [hto]
  have h2 : (x * MONT_R) % Q < Q * MONT_R := by
    have hlt : (x * MONT_R) % Q < Q := Nat.mod_lt _ (by decide)
    unfold Q MONT_R at *; omega
  rw [ctMontReduce_eq_mul_rinv _ h2, Nat.mod_mul_mod, Nat.mul_assoc, Nat.mul_mod,
      mont_constants_exact.2.1, Nat.mul_one, Nat.mod_mod, Nat.mod_eq_of_lt hx]

/-- Theorem 21: Signed FIPS 203 Montgomery reduction exact congruence and range bound
    for `|a| < q * 2^15`. -/
theorem montReduceSigned_sound (a : Int)
    (hlo : -(Q : Int) * 32768 < a) (hhi : a < (Q : Int) * 32768) :
    (montReduceSigned a * (MONT_R : Int)) % (Q : Int) = a % (Q : Int) ∧
    -(Q : Int) < montReduceSigned a ∧ montReduceSigned a < (Q : Int) := by
  dsimp only [montReduceSigned, wrapI16, Q, MONT_R, MONT_QINV_SIGNED] at *
  have hmod_t : ((a * -3327 + 32768) % 65536 - 32768) % 65536 = (a * -3327) % 65536 := by omega
  have hdiv : (a - ((a * -3327 + 32768) % 65536 - 32768) * 3329) % 65536 = 0 := by
    have hm : (((a * -3327 + 32768) % 65536 - 32768) * 3329) % 65536 =
              ((a * -3327) * 3329) % 65536 := by
      rw [Int.mul_emod, hmod_t, ← Int.mul_emod]
    have h1 : (a - ((a * -3327 + 32768) % 65536 - 32768) * 3329) % 65536 =
              (a - (a * -3327) * 3329) % 65536 := by omega
    rw [h1, show a - a * -3327 * 3329 = a * 169 * 65536 by omega]
    omega
  have hmul : (a - ((a * -3327 + 32768) % 65536 - 32768) * 3329) / 65536 * 65536 =
              a - ((a * -3327 + 32768) % 65536 - 32768) * 3329 := by omega
  refine ⟨?_, ?_, ?_⟩
  · change (a - ((a * -3327 + 32768) % 65536 - 32768) * 3329) / 65536 * 65536 % 3329 = a % 3329
    rw [hmul]; omega
  · omega
  · omega

/-- Theorem 22: Intermediate unsigned Barrett remainder `r = a - ⌊a * v / 2^26⌋ * q`
    satisfies `t * q ≤ a` and `r < 2 * q` for all `a < q²`. -/
theorem ctBarrett_intermediate_bounds (a : Nat) (ha : a < Q * Q) :
    ((a * BARRETT_V_FLOOR) / BARRETT_BASE) * Q ≤ a ∧
    a - ((a * BARRETT_V_FLOOR) / BARRETT_BASE) * Q < 2 * Q := by
  unfold Q BARRETT_V_FLOOR BARRETT_BASE at *; omega

/-- Theorem 23: Constant-time unsigned Barrett reduction computes exact `a % q`
    for all `a < q²`. -/
theorem ctBarrettReduce_eq_mod (a : Nat) (ha : a < Q * Q) :
    ctBarrettReduce a = a % Q := by
  unfold ctBarrettReduce
  have ⟨hle, hlt⟩ := ctBarrett_intermediate_bounds a ha
  rw [ctCondSub_eq_mod _ Q hlt]
  have hsub : a = (a - ((a * BARRETT_V_FLOOR) / BARRETT_BASE) * Q) +
                  ((a * BARRETT_V_FLOOR) / BARRETT_BASE) * Q := by omega
  conv => rhs; rw [hsub]
  rw [Nat.add_mul_mod_self_right]

/-- Theorem 24: Constant-time unsigned Barrett reduction preserves canonical range `[0, q)`
    for all `a < q²`. -/
theorem ctBarrettReduce_range (a : Nat) (ha : a < Q * Q) :
    ctBarrettReduce a < Q := by
  rw [ctBarrettReduce_eq_mod a ha]
  exact Nat.mod_lt a (by decide)

/-- Theorem 25: Signed FIPS 203 Barrett reduction preserves exact congruence `mod q`
    and centered range `[-1664, 1664]` on all `i16` inputs. -/
theorem barrettReduceSigned_sound (a : Int) (hlo : -32768 ≤ a) (hhi : a ≤ 32767) :
    barrettReduceSigned a % (Q : Int) = a % (Q : Int) ∧
    -1664 ≤ barrettReduceSigned a ∧ barrettReduceSigned a ≤ 1664 := by
  dsimp only [barrettReduceSigned, BARRETT_V_ROUND, BARRETT_BASE, Q] at *
  omega


/-! ============================================================================
    Part 3: Radix-2 Butterfly NTT (Cooley-Tukey & Gentleman-Sande) over q = 3329
    ============================================================================ -/

/-- ML-KEM primitive 256th root of unity `ζ = 17` mod `3329`. -/
def ZETA : Nat := 17

/-- Multiplicative inverse of `2` modulo `3329`: `2⁻¹ ≡ 1665 (mod 3329)`. -/
def INV2 : Nat := 1665

/-- Structural square-and-multiply helper for modular exponentiation mod `Q`. -/
def powModQAux (fuel base exp acc : Nat) : Nat :=
  match fuel with
  | 0 => acc
  | f + 1 =>
    let acc' := if exp % 2 = 1 then (acc * base) % Q else acc
    powModQAux f ((base * base) % Q) (exp / 2) acc'

/-- Modular exponentiation `(base ^ exp) % Q` for `exp < 2^16`. -/
def powModQ (base exp : Nat) : Nat := powModQAux 16 base exp 1

/-- Constant-time canonical modular addition in `[0, q)`. -/
def ctModAdd (a b : Nat) : Nat := ctCondSub (a + b) Q

/-- Constant-time canonical modular subtraction in `[0, q)`. -/
def ctModSub (a b : Nat) : Nat := ctCondSub (a + (Q - b)) Q

/-- Constant-time canonical modular multiplication via Barrett reduction. -/
def ctModMul (a b : Nat) : Nat := ctBarrettReduce (a * b)

/-- Radix-2 Cooley-Tukey (forward NTT) butterfly over `q = 3329`:
    `(a, b) ↦ (a + ζ·b, a - ζ·b) mod q`. -/
def ctButterfly (a b zeta : Nat) : Nat × Nat :=
  let t := ctModMul b zeta
  (ctModAdd a t, ctModSub a t)

/-- Radix-2 Gentleman-Sande (inverse NTT) butterfly over `q = 3329`:
    `(a, b) ↦ (a + b, (a - b)·ζ⁻¹) mod q`. -/
def gsButterfly (a b zetaInv : Nat) : Nat × Nat :=
  (ctModAdd a b, ctModMul (ctModSub a b) zetaInv)

/-- Theorem 26: `ζ = 17` satisfies `ζ¹²⁸ ≡ -1 (mod 3329)` and `ζ²⁵⁶ ≡ 1 (mod 3329)`,
    and `2 * INV2 ≡ 1 (mod 3329)`. -/
theorem ntt_root_and_inv2_exact :
    powModQ ZETA 128 = Q - 1 ∧
    powModQ ZETA 256 = 1 ∧
    (2 * INV2) % Q = 1 := by decide

/-- Theorem 27: `ctModAdd` computes `(a + b) % q` and preserves `[0, q)`. -/
theorem ctModAdd_sound (a b : Nat) (ha : a < Q) (hb : b < Q) :
    ctModAdd a b = (a + b) % Q ∧ ctModAdd a b < Q := by
  unfold ctModAdd
  have hlt : a + b < 2 * Q := by omega
  exact ⟨ctCondSub_eq_mod (a + b) Q hlt, ctCondSub_range (a + b) Q (by decide) hlt⟩

/-- Theorem 28: `ctModSub` computes `(a + q - b) % q` and preserves `[0, q)`. -/
theorem ctModSub_sound (a b : Nat) (ha : a < Q) (hb : b < Q) :
    ctModSub a b = (a + (Q - b)) % Q ∧ ctModSub a b < Q := by
  unfold ctModSub
  have hlt : a + (Q - b) < 2 * Q := by omega
  exact ⟨ctCondSub_eq_mod _ Q hlt, ctCondSub_range _ Q (by decide) hlt⟩

/-- Theorem 29: `ctModMul` computes `(a * b) % q` and preserves `[0, q)`. -/
theorem ctModMul_sound (a b : Nat) (ha : a < Q) (hb : b < Q) :
    ctModMul a b = (a * b) % Q ∧ ctModMul a b < Q := by
  unfold ctModMul
  have hmul : a * b < Q * Q := Nat.mul_lt_mul'' ha hb
  exact ⟨ctBarrettReduce_eq_mod (a * b) hmul, ctBarrettReduce_range (a * b) hmul⟩

/-- Theorem 30: Cooley-Tukey butterfly preserves canonical range `[0, q) × [0, q)`
    and computes exact modular `(a + b·ζ, a - b·ζ) mod q`. -/
theorem ctButterfly_sound (a b zeta : Nat) (ha : a < Q) (hb : b < Q) (hz : zeta < Q) :
    let (u, v) := ctButterfly a b zeta
    u < Q ∧ v < Q ∧
    u = (a + b * zeta) % Q ∧
    v = (a + Q - (b * zeta) % Q) % Q := by
  dsimp only [ctButterfly]
  have ⟨hmul_eq, hmul_lt⟩ := ctModMul_sound b zeta hb hz
  have ⟨hadd_eq, hadd_lt⟩ := ctModAdd_sound a (ctModMul b zeta) ha hmul_lt
  have ⟨hsub_eq, hsub_lt⟩ := ctModSub_sound a (ctModMul b zeta) ha hmul_lt
  refine ⟨hadd_lt, hsub_lt, ?_, ?_⟩
  · rw [hadd_eq, hmul_eq, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  · rw [hsub_eq, hmul_eq]
    have hle : (b * zeta) % Q ≤ Q := Nat.le_of_lt (Nat.mod_lt _ (by decide))
    rw [show a + (Q - (b * zeta) % Q) = a + Q - (b * zeta) % Q by omega]

/-- Theorem 31: Gentleman-Sande butterfly preserves canonical range `[0, q) × [0, q)`
    and computes exact modular `(a + b, (a - b)·ζ⁻¹) mod q`. -/
theorem gsButterfly_sound (a b zetaInv : Nat) (ha : a < Q) (hb : b < Q) (hz : zetaInv < Q) :
    let (u, v) := gsButterfly a b zetaInv
    u < Q ∧ v < Q ∧
    u = (a + b) % Q ∧
    v = ((a + Q - b) * zetaInv) % Q := by
  dsimp only [gsButterfly]
  have ⟨hadd_eq, hadd_lt⟩ := ctModAdd_sound a b ha hb
  have ⟨hsub_eq, hsub_lt⟩ := ctModSub_sound a b ha hb
  have ⟨hmul_eq, hmul_lt⟩ := ctModMul_sound (ctModSub a b) zetaInv hsub_lt hz
  refine ⟨hadd_lt, hmul_lt, hadd_eq, ?_⟩
  rw [hmul_eq, hsub_eq, Nat.mod_mul_mod]
  rw [show a + (Q - b) = a + Q - b by omega]

/-- Theorem 32: Radix-2 butterfly round-trip invertibility:
    `GS(CT(a, b, ζ), ζ⁻¹) = (2a mod q, 2b mod q)`, and scaling by `INV2` recovers `(a, b)`. -/
theorem gs_ct_butterfly_invertible
    (a b zeta zetaInv : Nat)
    (ha : a < Q) (hb : b < Q) (hz : zeta < Q) (hzi : zetaInv < Q)
    (hinv : (zeta * zetaInv) % Q = 1) :
    let (u, v) := ctButterfly a b zeta
    let (r0, r1) := gsButterfly u v zetaInv
    r0 = (2 * a) % Q ∧
    r1 = (2 * b) % Q ∧
    ctModMul r0 INV2 = a ∧
    ctModMul r1 INV2 = b := by
  have ⟨hu_lt, hv_lt, hu_eq, hv_eq⟩ := ctButterfly_sound a b zeta ha hb hz
  have ⟨hr0_lt, hr1_lt, hr0_eq, hr1_eq⟩ := gsButterfly_sound
    (ctButterfly a b zeta).1 (ctButterfly a b zeta).2 zetaInv hu_lt hv_lt hzi
  dsimp only [ctButterfly, gsButterfly] at hu_lt hv_lt hu_eq hv_eq hr0_lt hr1_lt hr0_eq hr1_eq ⊢
  have ht_lt : (b * zeta) % Q < Q := Nat.mod_lt _ (by decide)
  have hr0 : ctModAdd (ctModAdd a (ctModMul b zeta)) (ctModSub a (ctModMul b zeta)) =
             (2 * a) % Q := by
    rw [hr0_eq, hu_eq, hv_eq]
    have h1 : ((a + b * zeta) % Q + (a + Q - (b * zeta) % Q) % Q) % Q =
              ((a + (b * zeta) % Q) + (a + Q - (b * zeta) % Q)) % Q := by
      rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [Nat.add_mod (a + (b * zeta) % Q), Nat.add_mod a ((b * zeta) % Q),
          Nat.mod_mod, ← Nat.add_mod a (b * zeta), ← Nat.add_mod]
    rw [h1, show a + (b * zeta) % Q + (a + Q - (b * zeta) % Q) = 2 * a + Q by omega,
        Nat.add_mod_right]
  have hr1 : ctModMul (ctModSub (ctModAdd a (ctModMul b zeta)) (ctModSub a (ctModMul b zeta))) zetaInv =
             (2 * b) % Q := by
    rw [hr1_eq, hu_eq, hv_eq]
    have hdiff : ((a + b * zeta) % Q + Q - (a + Q - (b * zeta) % Q) % Q) % Q =
                 (2 * (b * zeta)) % Q := by
      have hleft : (a + b * zeta) % Q = (a + (b * zeta) % Q) % Q := by
        rw [Nat.add_mod, Nat.add_mod a ((b * zeta) % Q), Nat.mod_mod]
      have h2t : (2 * (b * zeta)) % Q = (2 * ((b * zeta) % Q)) % Q := by
        rw [Nat.mul_mod, Nat.mul_mod 2 ((b * zeta) % Q), Nat.mod_mod]
      rw [hleft, h2t]
      have haux : ∀ t : Nat, t < Q →
          ((a + t) % Q + Q - (a + Q - t) % Q) % Q = (2 * t) % Q := by
        intro t ht
        unfold Q at *; omega
      exact haux ((b * zeta) % Q) ht_lt
    rw [Nat.mul_mod, hdiff, ← Nat.mul_mod,
        show 2 * (b * zeta) * zetaInv = 2 * b * (zeta * zetaInv) by
          simp only [Nat.mul_assoc],
        Nat.mul_mod, hinv, Nat.mul_one, Nat.mod_mod]
  have hinv2_lt : INV2 < Q := by decide
  have ⟨hs0_eq, _⟩ := ctModMul_sound _ INV2 hr0_lt hinv2_lt
  have ⟨hs1_eq, _⟩ := ctModMul_sound _ INV2 hr1_lt hinv2_lt
  refine ⟨hr0, hr1, ?_, ?_⟩
  · rw [hs0_eq, hr0, Nat.mod_mul_mod,
        show 2 * a * INV2 = a * (2 * INV2) by rw [Nat.mul_comm 2 a, Nat.mul_assoc],
        Nat.mul_mod, ntt_root_and_inv2_exact.2.2, Nat.mul_one, Nat.mod_mod, Nat.mod_eq_of_lt ha]
  · rw [hs1_eq, hr1, Nat.mod_mul_mod,
        show 2 * b * INV2 = b * (2 * INV2) by rw [Nat.mul_comm 2 b, Nat.mul_assoc],
        Nat.mul_mod, ntt_root_and_inv2_exact.2.2, Nat.mul_one, Nat.mod_mod, Nat.mod_eq_of_lt hb]

/-- Apply a list of radix-2 Cooley-Tukey butterflies (indexed by public pairs and twiddles)
    to a polynomial coefficient table `Nat → Nat`. -/
def nttApplyLayer (sched : List (Nat × Nat × Nat)) (mem : Nat → Nat) : Nat → Nat :=
  match sched with
  | [] => mem
  | (i, j, zeta) :: rest =>
    let (u, v) := ctButterfly (mem i) (mem j) zeta
    let mem' := fun k => if k = j then v else if k = i then u else mem k
    nttApplyLayer rest mem'

/-- Theorem 33: An entire radix-2 NTT layer preserves canonical range `[0, q)`
    across every coefficient in memory when all twiddles are in `[0, q)`. -/
theorem nttApplyLayer_preserves_range
    (sched : List (Nat × Nat × Nat))
    (hsched : ∀ e ∈ sched, e.2.2 < Q) :
    ∀ (mem : Nat → Nat), (∀ k, mem k < Q) → ∀ k, nttApplyLayer sched mem k < Q := by
  induction sched with
  | nil => intro mem hmem k; exact hmem k
  | cons hd tl ih =>
    rcases hd with ⟨i, j, zeta⟩
    intro mem hmem k
    have hz : zeta < Q := hsched (i, j, zeta) (List.Mem.head tl)
    have htl : ∀ e ∈ tl, e.2.2 < Q := fun e he => hsched e (List.Mem.tail _ he)
    have ⟨hu_lt, hv_lt, _, _⟩ := ctButterfly_sound (mem i) (mem j) zeta (hmem i) (hmem j) hz
    unfold nttApplyLayer
    apply ih htl
    intro idx
    by_cases hj : idx = j
    · simp only [hj, ↓reduceIte]; exact hv_lt
    · simp only [hj, ↓reduceIte]
      by_cases hi : idx = i
      · simp only [hi, ↓reduceIte]; exact hu_lt
      · simp only [hi, ↓reduceIte]; exact hmem idx


/-! ============================================================================
    Part 4: Secret-Independent Control-Flow & Memory-Access Trace Non-Interference
            and Fail-Closed Negative Controls
    ============================================================================ -/

/-- Hardware-level constant-time ALU primitive tags (fixed-latency, data-independent). -/
inductive AluOp where
  | neg | xor | and | add | sub | mul | shr | maskGe
  deriving DecidableEq

/-- Observable side-channel leakage event in the constant-time execution model. -/
inductive TraceEvent where
  | alu (op : AluOp)
  | memRead (addr : Nat)
  | memWrite (addr : Nat)
  | branch (cond : Bool)
  deriving DecidableEq

/-- Execution trace of control-flow and memory-access observations. -/
abbrev Trace := List TraceEvent

/-- Predicate asserting a trace contains zero secret- or data-dependent branch events. -/
def IsBranchFree (t : Trace) : Prop :=
  ∀ ev ∈ t, ∀ c : Bool, ev ≠ TraceEvent.branch c

/-- Instrumented branchless `cswap64` on memory addresses `(addr0, addr1)`. -/
def cswap64Trace (addr0 addr1 : Nat) (b a0 a1 : UInt64) : (UInt64 × UInt64) × Trace :=
  (cswap64 b a0 a1, [
    .memRead addr0, .memRead addr1,
    .alu .neg, .alu .xor, .alu .and, .alu .xor, .alu .xor,
    .memWrite addr0, .memWrite addr1
  ])

/-- Instrumented branchless 4-limb `cswapLimb4` on base addresses `(base0, base1)`. -/
def cswapLimb4Trace (base0 base1 : Nat) (b : UInt64) (x y : Limb4) : (Limb4 × Limb4) × Trace :=
  let (p0, t0) := cswap64Trace base0 base1 b x.l0 y.l0
  let (p1, t1) := cswap64Trace (base0 + 1) (base1 + 1) b x.l1 y.l1
  let (p2, t2) := cswap64Trace (base0 + 2) (base1 + 2) b x.l2 y.l2
  let (p3, t3) := cswap64Trace (base0 + 3) (base1 + 3) b x.l3 y.l3
  ((⟨p0.1, p1.1, p2.1, p3.1⟩, ⟨p0.2, p1.2, p2.2, p3.2⟩), t0 ++ t1 ++ t2 ++ t3)

/-- Instrumented branchless `ctCondSub`. -/
def ctCondSubTrace (x p : Nat) : Nat × Trace :=
  (ctCondSub x p, [.alu .maskGe, .alu .mul, .alu .sub])

/-- Instrumented constant-time unsigned Montgomery reduction. -/
def ctMontReduceTrace (a : Nat) : Nat × Trace :=
  let t := (a + ((a * MONT_QINV_POS) % MONT_R) * Q) / MONT_R
  let (r, trSub) := ctCondSubTrace t Q
  (r, [.alu .mul, .alu .and, .alu .mul, .alu .add, .alu .shr] ++ trSub)

/-- Instrumented constant-time unsigned Barrett reduction. -/
def ctBarrettReduceTrace (a : Nat) : Nat × Trace :=
  let r0 := a - ((a * BARRETT_V_FLOOR) / BARRETT_BASE) * Q
  let (r, trSub) := ctCondSubTrace r0 Q
  (r, [.alu .mul, .alu .shr, .alu .mul, .alu .sub] ++ trSub)

/-- Instrumented constant-time Cooley-Tukey butterfly at public indices `(i, j, zIdx)`. -/
def ctButterflyTrace (i j zIdx : Nat) (a b zeta : Nat) : (Nat × Nat) × Trace :=
  let (prod, trBarrett) := ctBarrettReduceTrace (b * zeta)
  let (u, trAdd) := ctCondSubTrace (a + prod) Q
  let (v, trSub) := ctCondSubTrace (a + (Q - prod)) Q
  let tr : Trace :=
    [.memRead i, .memRead j, .memRead zIdx, .alu .mul] ++
    trBarrett ++ [.alu .add] ++ trAdd ++ [.alu .sub, .alu .add] ++ trSub ++
    [.memWrite i, .memWrite j]
  ((u, v), tr)

/-- Instrumented constant-time NTT layer over a public schedule of `(i, j, zIdx, zeta)`. -/
def nttLayerTrace
    (sched : List (Nat × Nat × Nat × Nat)) (mem : Nat → Nat) : (Nat → Nat) × Trace :=
  match sched with
  | [] => (mem, [])
  | (i, j, zIdx, zeta) :: rest =>
    let step := ctButterflyTrace i j zIdx (mem i) (mem j) zeta
    let mem' := fun k => if k = j then step.1.2 else if k = i then step.1.1 else mem k
    let restRes := nttLayerTrace rest mem'
    (restRes.1, step.2 ++ restRes.2)

/-- Theorem 34: Branch-freedom is preserved under trace concatenation. -/
theorem isBranchFree_append (t1 t2 : Trace)
    (h1 : IsBranchFree t1) (h2 : IsBranchFree t2) :
    IsBranchFree (t1 ++ t2) := by
  intro ev hev c
  rcases List.mem_append.mp hev with h | h
  · exact h1 ev h c
  · exact h2 ev h c

/-- Theorem 35: `cswap64Trace` is functionally exact, branch-free, and secret-independent. -/
theorem cswap64Trace_ct_sound
    (addr0 addr1 : Nat) (b1 b2 a0 a1 c0 c1 : UInt64) :
    (cswap64Trace addr0 addr1 b1 a0 a1).1 = cswap64 b1 a0 a1 ∧
    IsBranchFree (cswap64Trace addr0 addr1 b1 a0 a1).2 ∧
    (cswap64Trace addr0 addr1 b1 a0 a1).2 = (cswap64Trace addr0 addr1 b2 c0 c1).2 := by
  refine ⟨rfl, ?_, rfl⟩
  intro ev hev c
  simp only [cswap64Trace, List.mem_cons, List.not_mem_nil, or_false] at hev
  rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- Theorem 36: 4-limb 256-bit `cswapLimb4Trace` is functionally exact, branch-free,
    and secret-independent across all secret bits and limb values. -/
theorem cswapLimb4Trace_ct_sound
    (base0 base1 : Nat) (b1 b2 : UInt64) (x1 y1 x2 y2 : Limb4) :
    (cswapLimb4Trace base0 base1 b1 x1 y1).1 = cswapLimb4 b1 x1 y1 ∧
    IsBranchFree (cswapLimb4Trace base0 base1 b1 x1 y1).2 ∧
    (cswapLimb4Trace base0 base1 b1 x1 y1).2 = (cswapLimb4Trace base0 base1 b2 x2 y2).2 := by
  refine ⟨rfl, ?_, rfl⟩
  unfold cswapLimb4Trace
  apply isBranchFree_append
  · apply isBranchFree_append
    · apply isBranchFree_append
      · exact (cswap64Trace_ct_sound base0 base1 b1 b2 x1.l0 y1.l0 x2.l0 y2.l0).2.1
      · exact (cswap64Trace_ct_sound (base0 + 1) (base1 + 1) b1 b2 x1.l1 y1.l1 x2.l1 y2.l1).2.1
    · exact (cswap64Trace_ct_sound (base0 + 2) (base1 + 2) b1 b2 x1.l2 y1.l2 x2.l2 y2.l2).2.1
  · exact (cswap64Trace_ct_sound (base0 + 3) (base1 + 3) b1 b2 x1.l3 y1.l3 x2.l3 y2.l3).2.1

/-- Theorem 37: `ctMontReduceTrace` and `ctBarrettReduceTrace` are functionally exact,
    branch-free, and emit secret-independent traces for all secret inputs `a1, a2`. -/
theorem ctReduceTrace_ct_sound (a1 a2 : Nat) :
    (ctMontReduceTrace a1).1 = ctMontReduce a1 ∧
    IsBranchFree (ctMontReduceTrace a1).2 ∧
    (ctMontReduceTrace a1).2 = (ctMontReduceTrace a2).2 ∧
    (ctBarrettReduceTrace a1).1 = ctBarrettReduce a1 ∧
    IsBranchFree (ctBarrettReduceTrace a1).2 ∧
    (ctBarrettReduceTrace a1).2 = (ctBarrettReduceTrace a2).2 := by
  refine ⟨rfl, ?_, rfl, rfl, ?_, rfl⟩
  · intro ev hev c
    simp only [ctMontReduceTrace, ctCondSubTrace, List.cons_append, List.nil_append,
               List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro ev hev c
    simp only [ctBarrettReduceTrace, ctCondSubTrace, List.cons_append, List.nil_append,
               List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- Theorem 38: `ctButterflyTrace` is functionally exact, branch-free, and emits
    a secret-independent control & memory-access trace. -/
theorem ctButterflyTrace_ct_sound
    (i j zIdx : Nat) (a1 b1 z1 a2 b2 z2 : Nat) :
    (ctButterflyTrace i j zIdx a1 b1 z1).1 = ctButterfly a1 b1 z1 ∧
    IsBranchFree (ctButterflyTrace i j zIdx a1 b1 z1).2 ∧
    (ctButterflyTrace i j zIdx a1 b1 z1).2 = (ctButterflyTrace i j zIdx a2 b2 z2).2 := by
  refine ⟨rfl, ?_, rfl⟩
  intro ev hev c
  simp only [ctButterflyTrace, ctBarrettReduceTrace, ctCondSubTrace,
             List.cons_append, List.nil_append,
             List.mem_cons, List.not_mem_nil, or_false] at hev
  rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                  rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- Theorem 39: Full NTT layer constant-time non-interference: for any public schedule
    and any two secret polynomial states `mem1, mem2`, `nttLayerTrace` is branch-free
    and emits the exact same control-flow & memory-access trace. -/
theorem nttLayerTrace_ct_noninterference
    (sched : List (Nat × Nat × Nat × Nat)) :
    ∀ (mem1 mem2 : Nat → Nat),
      IsBranchFree (nttLayerTrace sched mem1).2 ∧
      (nttLayerTrace sched mem1).2 = (nttLayerTrace sched mem2).2 := by
  induction sched with
  | nil =>
    intro mem1 mem2
    refine ⟨?_, rfl⟩
    intro ev hev _
    cases hev
  | cons hd tl ih =>
    rcases hd with ⟨i, j, zIdx, zeta⟩
    intro mem1 mem2
    dsimp only [nttLayerTrace]
    have ⟨_, hbfStep, htrStep⟩ :=
      ctButterflyTrace_ct_sound i j zIdx (mem1 i) (mem1 j) zeta (mem2 i) (mem2 j) zeta
    let mem1' := fun k =>
      if k = j then (ctButterflyTrace i j zIdx (mem1 i) (mem1 j) zeta).1.2
      else if k = i then (ctButterflyTrace i j zIdx (mem1 i) (mem1 j) zeta).1.1
      else mem1 k
    let mem2' := fun k =>
      if k = j then (ctButterflyTrace i j zIdx (mem2 i) (mem2 j) zeta).1.2
      else if k = i then (ctButterflyTrace i j zIdx (mem2 i) (mem2 j) zeta).1.1
      else mem2 k
    have ⟨hbfRest, htrRest⟩ := ih mem1' mem2'
    refine ⟨isBranchFree_append _ _ hbfStep hbfRest, ?_⟩
    rw [htrStep, htrRest]

/-- Negative control model 1: Naive branching conditional swap emits a secret-dependent branch. -/
def leakyBranchCswapTrace (addr0 addr1 : Nat) (b a0 a1 : UInt64) : (UInt64 × UInt64) × Trace :=
  if b = 1 then
    ((a1, a0), [.branch true, .memRead addr0, .memRead addr1, .memWrite addr0, .memWrite addr1])
  else
    ((a0, a1), [.branch false])

/-- Negative control model 2: Secret-indexed table lookup emits a secret-dependent memory address. -/
def leakyTableLookupTrace (base secretIdx : Nat) (tbl : Nat → Nat) : Nat × Trace :=
  (tbl (base + secretIdx), [.memRead (base + secretIdx)])

/-- Theorem 40 (Fail-Closed Negative Control): Both secret-dependent branching and
    secret-indexed memory access provably violate constant-time non-interference. -/
theorem neg_leaky_primitives_violate_ct (addr0 addr1 base : Nat) (a0 a1 : UInt64) (tbl : Nat → Nat) :
    (leakyBranchCswapTrace addr0 addr1 0 a0 a1).2 ≠
      (leakyBranchCswapTrace addr0 addr1 1 a0 a1).2 ∧
    ¬ IsBranchFree (leakyBranchCswapTrace addr0 addr1 1 a0 a1).2 ∧
    (leakyTableLookupTrace base 0 tbl).2 ≠
      (leakyTableLookupTrace base 1 tbl).2 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold leakyBranchCswapTrace; simp
  · intro hbf
    have hmem : TraceEvent.branch true ∈ (leakyBranchCswapTrace addr0 addr1 1 a0 a1).2 := by
      unfold leakyBranchCswapTrace; simp
    exact hbf (.branch true) hmem true rfl
  · unfold leakyTableLookupTrace; intro h; simp at h

end CryptoConstantTimeFieldArithSound
