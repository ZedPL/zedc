/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proof (Audit Z6):
  Constant-Time Canright Tower-Field Bitsliced AES S-box & Karatsuba GF(2^128) GHASH
  Polynomial Multiplication Soundness

  Mirrors:
    - `zed/lib/crypto/aes_gcm_fast.zed`
    - `zed/lib/crypto/aes_gcm.zed`
  Scope:
    1. Direct `GF(2^8)` arithmetic (`x^8 + x^4 + x^3 + x + 1`, `0x1B`): multiplication
       ring laws (commutativity, associativity, distributivity, identities), characteristic-2
       squaring laws (Frobenius linearity, multiplicativity, `F^8 = id`), multiplicative inverse
       (`a^254`), uniqueness of inverses, and FIPS 197 affine / inverse-affine bijections.
    2. Constant-time Canright tower-field bitsliced AES S-box and InvS-box: exact algebraic
       equivalence of single-lane and arbitrary-width parallel SIMD bit-plane operations with
       direct `GF(2^8)` affine-inverse evaluation, plus constant-time memory-trace invariance
       (zero secret-dependent indexing) and a negative table-lookup leakage counterexample.
    3. Exact `GF(2)[X]` Karatsuba polynomial split identity
       `(A1*X + A0)*(B1*X + B0) = A1*B1*X^2 + ((A1+A0)*(B1+B0) + A1*B1 + A0*B0)*X + A0*B0`,
       generalized to arbitrary split width `m` (including 2-level 64/32-bit `gf128_mul_rev` /
       `clmul64`), NIST SP 800-38D `GF(2^128)` GHASH reduction congruence, and a negative
       counterexample for missing cross-term cancellation.

  Standalone (zero imports beyond Lean 4 `Init`), zero-trust checked with:
    lean --trust=0 -DwarningAsError=true verify/lean/AesBitsliceGhashConstantTimeSound.lean
-/

namespace ZedVerify.AesBitsliceGhashConstantTimeSound

/-! ## Part 1: Direct `GF(2^8)` Field Arithmetic (`x^8 + x^4 + x^3 + x + 1`) -/

/-- Pack 8 bits (`b7` = MSB .. `b0` = LSB) into a `BitVec 8`. -/
def byteOfBits (b7 b6 b5 b4 b3 b2 b1 b0 : Bool) : BitVec 8 :=
  (if b7 then 0x80#8 else 0#8) |||
  (if b6 then 0x40#8 else 0#8) |||
  (if b5 then 0x20#8 else 0#8) |||
  (if b4 then 0x10#8 else 0#8) |||
  (if b3 then 0x08#8 else 0#8) |||
  (if b2 then 0x04#8 else 0#8) |||
  (if b1 then 0x02#8 else 0#8) |||
  (if b0 then 0x01#8 else 0#8)

private theorem byteOfBits_getLsbD (x : BitVec 8) :
    byteOfBits (x.getLsbD 7) (x.getLsbD 6) (x.getLsbD 5) (x.getLsbD 4)
               (x.getLsbD 3) (x.getLsbD 2) (x.getLsbD 1) (x.getLsbD 0) = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hlt : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases hlt with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · unfold byteOfBits
    simp only [BitVec.getLsbD_or]
    cases x.getLsbD 7 <;> cases x.getLsbD 6 <;> cases x.getLsbD 5 <;> cases x.getLsbD 4 <;>
    cases x.getLsbD 3 <;> cases x.getLsbD 2 <;> cases x.getLsbD 1 <;> cases x.getLsbD 0 <;> rfl

/-- Depth-8 binary-tree universal quantifier elimination over `BitVec 8` (256 cases). -/
private theorem forall_bv8 (P : BitVec 8 → Prop)
    (h : ∀ b7 b6 b5 b4 b3 b2 b1 b0 : Bool, P (byteOfBits b7 b6 b5 b4 b3 b2 b1 b0)) :
    ∀ x : BitVec 8, P x := by
  intro x
  rw [← byteOfBits_getLsbD x]
  exact h _ _ _ _ _ _ _ _

/-- Multiplication by `x` in `GF(2^8) = GF(2)[x] / (x^8 + x^4 + x^3 + x + 1)`. -/
def xtime (a : BitVec 8) : BitVec 8 :=
  (a <<< 1) ^^^ (if a.getLsbD 7 then 0x1B#8 else 0x00#8)

/-- Iterated `xtime^n(a)`. -/
def xtimePow : Nat → BitVec 8 → BitVec 8
  | 0, a => a
  | n + 1, a => xtime (xtimePow n a)

/-- Addition in `GF(2^8)` is bitwise XOR. -/
def gf256Add (a b : BitVec 8) : BitVec 8 := a ^^^ b

private theorem xor_eq_gf256Add (a b : BitVec 8) : a ^^^ b = gf256Add a b := rfl

/-- Direct polynomial multiplication in `GF(2^8)` reduced modulo `x^8 + x^4 + x^3 + x + 1`. -/
def gf256Mul (a b : BitVec 8) : BitVec 8 :=
  (if b.getLsbD 0 then xtimePow 0 a else 0#8) ^^^
  (if b.getLsbD 1 then xtimePow 1 a else 0#8) ^^^
  (if b.getLsbD 2 then xtimePow 2 a else 0#8) ^^^
  (if b.getLsbD 3 then xtimePow 3 a else 0#8) ^^^
  (if b.getLsbD 4 then xtimePow 4 a else 0#8) ^^^
  (if b.getLsbD 5 then xtimePow 5 a else 0#8) ^^^
  (if b.getLsbD 6 then xtimePow 6 a else 0#8) ^^^
  (if b.getLsbD 7 then xtimePow 7 a else 0#8)

/-- Squaring in `GF(2^8)`. -/
def gf256Sq (a : BitVec 8) : BitVec 8 := gf256Mul a a

/-- Explicit `GF(2)`-linear form of squaring in `GF(2^8)` mod `x^8 + x^4 + x^3 + x + 1`. -/
def gf256SqLinear (a : BitVec 8) : BitVec 8 :=
  let b0 := a.getLsbD 0; let b1 := a.getLsbD 1; let b2 := a.getLsbD 2; let b3 := a.getLsbD 3
  let b4 := a.getLsbD 4; let b5 := a.getLsbD 5; let b6 := a.getLsbD 6; let b7 := a.getLsbD 7
  byteOfBits (b6 ^^ b7) (b3 ^^ b5) (b5 ^^ b6) (b2 ^^ b4 ^^ b7)
             (b4 ^^ b5 ^^ b6 ^^ b7) (b1 ^^ b5) (b4 ^^ b6 ^^ b7) (b0 ^^ b4 ^^ b6)

/-- Direct multiplicative inverse in `GF(2^8)` via Frobenius product `a^254 = ∏_{k=1}^{7} a^(2^k)`. -/
def gf256Inv (a : BitVec 8) : BitVec 8 :=
  let s1 := gf256Sq a
  let s2 := gf256Sq s1
  let s3 := gf256Sq s2
  let s4 := gf256Sq s3
  let s5 := gf256Sq s4
  let s6 := gf256Sq s5
  let s7 := gf256Sq s6
  gf256Mul s1 (gf256Mul s2 (gf256Mul s3 (gf256Mul s4 (gf256Mul s5 (gf256Mul s6 s7)))))

/-- FIPS 197 §5.1.1 forward affine transformation over `GF(2)^8`. -/
def aesAffine (b : BitVec 8) : BitVec 8 :=
  b ^^^ b.rotateLeft 1 ^^^ b.rotateLeft 2 ^^^ b.rotateLeft 3 ^^^ b.rotateLeft 4 ^^^ 0x63#8

/-- FIPS 197 §5.3.2 inverse affine transformation over `GF(2)^8`. -/
def aesInvAffine (b : BitVec 8) : BitVec 8 :=
  b.rotateLeft 1 ^^^ b.rotateLeft 3 ^^^ b.rotateLeft 6 ^^^ 0x05#8

/-- Direct FIPS 197 AES S-box: `S(x) = Aff(x⁻¹)`. -/
def directSbox (x : BitVec 8) : BitVec 8 := aesAffine (gf256Inv x)

/-- Direct FIPS 197 AES InvS-box: `S⁻¹(x) = (InvAff(x))⁻¹`. -/
def directInvSbox (x : BitVec 8) : BitVec 8 := gf256Inv (aesInvAffine x)

theorem xtime_zero : xtime 0#8 = 0#8 := by decide

theorem xtime_xor (a b : BitVec 8) : xtime (a ^^^ b) = xtime a ^^^ xtime b := by
  unfold xtime
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft]
  cases a.getLsbD 7 <;> cases b.getLsbD 7 <;>
  cases (decide (i < 8) && !decide (i < 1)) <;>
  cases a.getLsbD (i - 1) <;> cases b.getLsbD (i - 1) <;> simp

theorem xtimePow_zero (n : Nat) : xtimePow n 0#8 = 0#8 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [xtimePow, ih, xtime_zero]

theorem xtimePow_xor (n : Nat) (a b : BitVec 8) :
    xtimePow n (a ^^^ b) = xtimePow n a ^^^ xtimePow n b := by
  induction n with
  | zero => rfl
  | succ k ih => simp [xtimePow, ih, xtime_xor]

theorem gf256Add_comm (a b : BitVec 8) : gf256Add a b = gf256Add b a :=
  BitVec.xor_comm a b

theorem gf256Add_assoc (a b c : BitVec 8) :
    gf256Add (gf256Add a b) c = gf256Add a (gf256Add b c) :=
  BitVec.xor_assoc a b c

theorem gf256Add_self (a : BitVec 8) : gf256Add a a = 0#8 :=
  BitVec.xor_self

theorem gf256Add_zero_right (a : BitVec 8) : gf256Add a 0#8 = a :=
  BitVec.xor_zero

private theorem ite_xor_distr (c : Bool) (x y : BitVec 8) :
    (if c then x ^^^ y else 0#8) = (if c then x else 0#8) ^^^ (if c then y else 0#8) := by
  cases c <;> simp

private theorem ite_bool_xor (c1 c2 : Bool) (x : BitVec 8) :
    (if (c1 ^^ c2) then x else 0#8) = (if c1 then x else 0#8) ^^^ (if c2 then x else 0#8) := by
  cases c1 <;> cases c2 <;> simp

private theorem xor2_interleave (a b c d : BitVec 8) :
    (a ^^^ b) ^^^ (c ^^^ d) = (a ^^^ c) ^^^ (b ^^^ d) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [BitVec.getLsbD_xor]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.getLsbD i <;> cases d.getLsbD i <;> rfl

private theorem xor8_interleave (a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    (a0 ^^^ b0) ^^^ (a1 ^^^ b1) ^^^ (a2 ^^^ b2) ^^^ (a3 ^^^ b3) ^^^
    (a4 ^^^ b4) ^^^ (a5 ^^^ b5) ^^^ (a6 ^^^ b6) ^^^ (a7 ^^^ b7) =
    (a0 ^^^ a1 ^^^ a2 ^^^ a3 ^^^ a4 ^^^ a5 ^^^ a6 ^^^ a7) ^^^
    (b0 ^^^ b1 ^^^ b2 ^^^ b3 ^^^ b4 ^^^ b5 ^^^ b6 ^^^ b7) := by
  rw [xor2_interleave a0 b0 a1 b1, xor2_interleave _ _ a2 b2, xor2_interleave _ _ a3 b3,
      xor2_interleave _ _ a4 b4, xor2_interleave _ _ a5 b5, xor2_interleave _ _ a6 b6,
      xor2_interleave _ _ a7 b7]

theorem gf256Mul_zero_left (b : BitVec 8) : gf256Mul 0#8 b = 0#8 := by
  unfold gf256Mul
  simp [xtimePow_zero]

theorem gf256Mul_zero_right (a : BitVec 8) : gf256Mul a 0#8 = 0#8 := by
  unfold gf256Mul
  simp

theorem gf256Mul_one_right (a : BitVec 8) : gf256Mul a 1#8 = a := by
  unfold gf256Mul
  simp [xtimePow]

theorem gf256Mul_add_left (a b c : BitVec 8) :
    gf256Mul (gf256Add a b) c = gf256Add (gf256Mul a c) (gf256Mul b c) := by
  unfold gf256Mul gf256Add
  simp only [xtimePow_xor, ite_xor_distr]
  exact xor8_interleave _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

theorem gf256Mul_add_right (a b c : BitVec 8) :
    gf256Mul a (gf256Add b c) = gf256Add (gf256Mul a b) (gf256Mul a c) := by
  unfold gf256Mul gf256Add
  simp only [BitVec.getLsbD_xor, ite_bool_xor]
  exact xor8_interleave _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

/-- Standard `GF(2)` basis vectors `e_i = 1 <<< i` for `i : Fin 8`. -/
private def basisVec (i : Fin 8) : BitVec 8 := 1#8 <<< i.val

private theorem bv8_basis_decomp :
    ∀ a : BitVec 8,
    a = (if a.getLsbD 0 then basisVec ⟨0, by omega⟩ else 0#8) ^^^
        (if a.getLsbD 1 then basisVec ⟨1, by omega⟩ else 0#8) ^^^
        (if a.getLsbD 2 then basisVec ⟨2, by omega⟩ else 0#8) ^^^
        (if a.getLsbD 3 then basisVec ⟨3, by omega⟩ else 0#8) ^^^
        (if a.getLsbD 4 then basisVec ⟨4, by omega⟩ else 0#8) ^^^
        (if a.getLsbD 5 then basisVec ⟨5, by omega⟩ else 0#8) ^^^
        (if a.getLsbD 6 then basisVec ⟨6, by omega⟩ else 0#8) ^^^
        (if a.getLsbD 7 then basisVec ⟨7, by omega⟩ else 0#8) :=
  forall_bv8 _ (by decide)

private theorem gf256Mul_basis_comm :
    ∀ i j : Fin 8, gf256Mul (basisVec i) (basisVec j) = gf256Mul (basisVec j) (basisVec i) := by
  decide

private theorem gf256Mul_basis_assoc :
    ∀ i j k : Fin 8,
      gf256Mul (gf256Mul (basisVec i) (basisVec j)) (basisVec k) =
      gf256Mul (basisVec i) (gf256Mul (basisVec j) (basisVec k)) := by
  decide

private theorem gf256Mul_comm_ite (ca cb : Bool) (i j : Fin 8) :
    gf256Mul (if ca then basisVec i else 0#8) (if cb then basisVec j else 0#8) =
    gf256Mul (if cb then basisVec j else 0#8) (if ca then basisVec i else 0#8) := by
  cases ca <;> cases cb
  · rfl
  · simp [gf256Mul_zero_left, gf256Mul_zero_right]
  · simp [gf256Mul_zero_left, gf256Mul_zero_right]
  · exact gf256Mul_basis_comm i j

private theorem gf256Mul_comm_left_basis (ca : Bool) (i : Fin 8) (b : BitVec 8) :
    gf256Mul (if ca then basisVec i else 0#8) b = gf256Mul b (if ca then basisVec i else 0#8) := by
  rw [bv8_basis_decomp b]
  simp only [xor_eq_gf256Add, gf256Mul_add_right, gf256Mul_add_left]
  rw [gf256Mul_comm_ite ca (b.getLsbD 0) i ⟨0, by omega⟩,
      gf256Mul_comm_ite ca (b.getLsbD 1) i ⟨1, by omega⟩,
      gf256Mul_comm_ite ca (b.getLsbD 2) i ⟨2, by omega⟩,
      gf256Mul_comm_ite ca (b.getLsbD 3) i ⟨3, by omega⟩,
      gf256Mul_comm_ite ca (b.getLsbD 4) i ⟨4, by omega⟩,
      gf256Mul_comm_ite ca (b.getLsbD 5) i ⟨5, by omega⟩,
      gf256Mul_comm_ite ca (b.getLsbD 6) i ⟨6, by omega⟩,
      gf256Mul_comm_ite ca (b.getLsbD 7) i ⟨7, by omega⟩]

/-- **(1a) `GF(2^8)` Multiplication Commutativity** (proved algebraically via 8-basis bilinearity). -/
theorem gf256Mul_comm (a b : BitVec 8) : gf256Mul a b = gf256Mul b a := by
  rw [bv8_basis_decomp a]
  simp only [xor_eq_gf256Add, gf256Mul_add_left, gf256Mul_add_right]
  rw [gf256Mul_comm_left_basis (a.getLsbD 0) ⟨0, by omega⟩ b,
      gf256Mul_comm_left_basis (a.getLsbD 1) ⟨1, by omega⟩ b,
      gf256Mul_comm_left_basis (a.getLsbD 2) ⟨2, by omega⟩ b,
      gf256Mul_comm_left_basis (a.getLsbD 3) ⟨3, by omega⟩ b,
      gf256Mul_comm_left_basis (a.getLsbD 4) ⟨4, by omega⟩ b,
      gf256Mul_comm_left_basis (a.getLsbD 5) ⟨5, by omega⟩ b,
      gf256Mul_comm_left_basis (a.getLsbD 6) ⟨6, by omega⟩ b,
      gf256Mul_comm_left_basis (a.getLsbD 7) ⟨7, by omega⟩ b]

theorem gf256Mul_one_left (a : BitVec 8) : gf256Mul 1#8 a = a := by
  rw [gf256Mul_comm, gf256Mul_one_right]

private theorem gf256Mul_assoc_ite (ca cb cc : Bool) (i j k : Fin 8) :
    gf256Mul (gf256Mul (if ca then basisVec i else 0#8) (if cb then basisVec j else 0#8))
             (if cc then basisVec k else 0#8) =
    gf256Mul (if ca then basisVec i else 0#8)
             (gf256Mul (if cb then basisVec j else 0#8) (if cc then basisVec k else 0#8)) := by
  cases ca <;> cases cb <;> cases cc <;>
    simp [gf256Mul_zero_left, gf256Mul_zero_right]
  exact gf256Mul_basis_assoc i j k

private theorem gf256Mul_assoc_basis2 (ca cb : Bool) (i j : Fin 8) (c : BitVec 8) :
    gf256Mul (gf256Mul (if ca then basisVec i else 0#8) (if cb then basisVec j else 0#8)) c =
    gf256Mul (if ca then basisVec i else 0#8) (gf256Mul (if cb then basisVec j else 0#8) c) := by
  rw [bv8_basis_decomp c]
  simp only [xor_eq_gf256Add, gf256Mul_add_right]
  rw [gf256Mul_assoc_ite ca cb (c.getLsbD 0) i j ⟨0, by omega⟩,
      gf256Mul_assoc_ite ca cb (c.getLsbD 1) i j ⟨1, by omega⟩,
      gf256Mul_assoc_ite ca cb (c.getLsbD 2) i j ⟨2, by omega⟩,
      gf256Mul_assoc_ite ca cb (c.getLsbD 3) i j ⟨3, by omega⟩,
      gf256Mul_assoc_ite ca cb (c.getLsbD 4) i j ⟨4, by omega⟩,
      gf256Mul_assoc_ite ca cb (c.getLsbD 5) i j ⟨5, by omega⟩,
      gf256Mul_assoc_ite ca cb (c.getLsbD 6) i j ⟨6, by omega⟩,
      gf256Mul_assoc_ite ca cb (c.getLsbD 7) i j ⟨7, by omega⟩]

private theorem gf256Mul_assoc_basis1 (ca : Bool) (i : Fin 8) (b c : BitVec 8) :
    gf256Mul (gf256Mul (if ca then basisVec i else 0#8) b) c =
    gf256Mul (if ca then basisVec i else 0#8) (gf256Mul b c) := by
  rw [bv8_basis_decomp b]
  simp only [xor_eq_gf256Add, gf256Mul_add_left, gf256Mul_add_right]
  rw [gf256Mul_assoc_basis2 ca (b.getLsbD 0) i ⟨0, by omega⟩ c,
      gf256Mul_assoc_basis2 ca (b.getLsbD 1) i ⟨1, by omega⟩ c,
      gf256Mul_assoc_basis2 ca (b.getLsbD 2) i ⟨2, by omega⟩ c,
      gf256Mul_assoc_basis2 ca (b.getLsbD 3) i ⟨3, by omega⟩ c,
      gf256Mul_assoc_basis2 ca (b.getLsbD 4) i ⟨4, by omega⟩ c,
      gf256Mul_assoc_basis2 ca (b.getLsbD 5) i ⟨5, by omega⟩ c,
      gf256Mul_assoc_basis2 ca (b.getLsbD 6) i ⟨6, by omega⟩ c,
      gf256Mul_assoc_basis2 ca (b.getLsbD 7) i ⟨7, by omega⟩ c]

/-- **(1b) `GF(2^8)` Multiplication Associativity** (proved algebraically via 8-basis trilinearity). -/
theorem gf256Mul_assoc (a b c : BitVec 8) :
    gf256Mul (gf256Mul a b) c = gf256Mul a (gf256Mul b c) := by
  rw [bv8_basis_decomp a]
  simp only [xor_eq_gf256Add, gf256Mul_add_left]
  rw [gf256Mul_assoc_basis1 (a.getLsbD 0) ⟨0, by omega⟩ b c,
      gf256Mul_assoc_basis1 (a.getLsbD 1) ⟨1, by omega⟩ b c,
      gf256Mul_assoc_basis1 (a.getLsbD 2) ⟨2, by omega⟩ b c,
      gf256Mul_assoc_basis1 (a.getLsbD 3) ⟨3, by omega⟩ b c,
      gf256Mul_assoc_basis1 (a.getLsbD 4) ⟨4, by omega⟩ b c,
      gf256Mul_assoc_basis1 (a.getLsbD 5) ⟨5, by omega⟩ b c,
      gf256Mul_assoc_basis1 (a.getLsbD 6) ⟨6, by omega⟩ b c,
      gf256Mul_assoc_basis1 (a.getLsbD 7) ⟨7, by omega⟩ b c]

/-- Uniqueness of multiplicative inverses in the commutative associative ring `GF(2^8)`. -/
theorem gf256Mul_inv_unique (a x y : BitVec 8)
    (hx : gf256Mul a x = 1#8) (hy : gf256Mul a y = 1#8) : x = y := by
  calc x = gf256Mul 1#8 x := (gf256Mul_one_left x).symm
       _ = gf256Mul (gf256Mul a y) x := by rw [hy]
       _ = gf256Mul y (gf256Mul a x) := by rw [gf256Mul_comm a y, gf256Mul_assoc]
       _ = gf256Mul y 1#8 := by rw [hx]
       _ = y := gf256Mul_one_right y

/-- **(1c) `GF(2^8)` Squaring Linearity (Frobenius Endomorphism / Characteristic-2 Freshman's Dream)**:
    `(a + b)^2 = a^2 + b^2`. -/
theorem gf256Sq_add (a b : BitVec 8) :
    gf256Sq (gf256Add a b) = gf256Add (gf256Sq a) (gf256Sq b) := by
  unfold gf256Sq
  rw [gf256Mul_add_left, gf256Mul_add_right, gf256Mul_add_right]
  rw [gf256Mul_comm b a]
  unfold gf256Add
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [BitVec.getLsbD_xor]
  cases (gf256Mul a a).getLsbD i <;> cases (gf256Mul a b).getLsbD i <;>
    cases (gf256Mul b b).getLsbD i <;> rfl

/-- **(1d) `GF(2^8)` Squaring Multiplicativity**: `(a * b)^2 = a^2 * b^2`. -/
theorem gf256Sq_mul (a b : BitVec 8) :
    gf256Sq (gf256Mul a b) = gf256Mul (gf256Sq a) (gf256Sq b) := by
  unfold gf256Sq
  rw [gf256Mul_assoc, ← gf256Mul_assoc b a b, gf256Mul_comm b a, gf256Mul_assoc a b b, ← gf256Mul_assoc]

/-- `gf256Sq` equals its explicit `GF(2)`-linear bit matrix `gf256SqLinear`. -/
theorem gf256Sq_eq_linear : ∀ a : BitVec 8, gf256Sq a = gf256SqLinear a :=
  forall_bv8 _ (by decide)

private def frob8 (a : BitVec 8) : BitVec 8 :=
  gf256Sq (gf256Sq (gf256Sq (gf256Sq (gf256Sq (gf256Sq (gf256Sq (gf256Sq a)))))))

private theorem frob8_zero : frob8 0#8 = 0#8 := by
  simp [frob8, gf256Sq, gf256Mul_zero_left]

private theorem frob8_add (a b : BitVec 8) :
    frob8 (gf256Add a b) = gf256Add (frob8 a) (frob8 b) := by
  unfold frob8
  simp only [gf256Sq_add]

private theorem frob8_basis : ∀ i : Fin 8, frob8 (basisVec i) = basisVec i := by
  intro ⟨v, hv⟩
  have hcases : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> unfold frob8 basisVec
  · -- basis vector 2^0 = 0x01
    change gf256Sq (gf256Sq (gf256Sq (gf256Sq (gf256Sq (gf256Sq (gf256Sq (gf256Sq 0x01#8))))))) = 0x01#8
    rw [show gf256Sq 0x01#8 = 0x01#8 from by decide]
    rw [show gf256Sq 0x01#8 = 0x01#8 from by decide]
    rw [show gf256Sq 0x01#8 = 0x01#8 from by decide]
    rw [show gf256Sq 0x01#8 = 0x01#8 from by decide]
    rw [show gf256Sq 0x01#8 = 0x01#8 from by decide]
    rw [show gf256Sq 0x01#8 = 0x01#8 from by decide]
    rw [show gf256Sq 0x01#8 = 0x01#8 from by decide]
    rw [show gf256Sq 0x01#8 = 0x01#8 from by decide]
  · -- basis vector 2^1 = 0x02
    change gf256Sq (gf256Sq (gf256Sq (gf256Sq (gf256Sq (gf256Sq (gf256Sq (gf256Sq 0x02#8))))))) = 0x02#8
    rw [show gf256Sq 0x02#8 = 0x04#8 from by decide]
    rw [show gf256Sq 0x04#8 = 0x10#8 from by decide]
    rw [show gf256Sq 0x10#8 = 0x1B#8 from by decide]
    rw [show gf256Sq 0x1B#8 = 0x5E#8 from by decide]
    rw [show gf256Sq 0x5E#8 = 0xE4#8 from by decide]
    rw [show gf256Sq 0xE4#8 = 0x4D#8 from by decide]
    rw [show gf256Sq 0x4D#8 = 0xFA#8 from by decide]
    rw [show gf256Sq 0xFA#8 = 0x02#8 from by decide]
  · -- basis vector 2^2 = 0x04
    change gf256Sq (gf256Sq (gf256Sq (gf256Sq (gf256Sq (gf256Sq (gf256Sq (gf256Sq 0x04#8))))))) = 0x04#8
    rw [show gf256Sq 0x04#8 = 0x10#8 from by decide]
    rw [show gf256Sq 0x10#8 = 0x1B#8 from by decide]
    rw [show gf256Sq 0x1B#8 = 0x5E#8 from by decide]
    rw [show gf256Sq 0x5E#8 = 0xE4#8 from by decide]
    rw [show gf256Sq 0xE4#8 = 0x4D#8 from by decide]
    rw [show gf256Sq 0x4D#8 = 0xFA#8 from by decide]
    rw [show gf256Sq 0xFA#8 = 0x02#8 from by decide]
    rw [show gf256Sq 0x02#8 = 0x04#8 from by decide]
  · -- basis vector 2^3 = 0x08
    change gf256Sq (gf256Sq (gf256Sq (gf256Sq (gf256Sq (gf256Sq (gf256Sq (gf256Sq 0x08#8))))))) = 0x08#8
    rw [show gf256Sq 0x08#8 = 0x40#8 from by decide]
    rw [show gf256Sq 0x40#8 = 0xAB#8 from by decide]
    rw [show gf256Sq 0xAB#8 = 0xB3#8 from by decide]
    rw [show gf256Sq 0xB3#8 = 0xE8#8 from by decide]
    rw [show gf256Sq 0xE8#8 = 0x1D#8 from by decide]
    rw [show gf256Sq 0x1D#8 = 0x4A#8 from by decide]
    rw [show gf256Sq 0x4A#8 = 0xEF#8 from by decide]
    rw [show gf256Sq 0xEF#8 = 0x08#8 from by decide]
  · -- basis vector 2^4 = 0x10
    change gf256Sq (gf256Sq (gf256Sq (gf256Sq (gf256Sq (gf256Sq (gf256Sq (gf256Sq 0x10#8))))))) = 0x10#8
    rw [show gf256Sq 0x10#8 = 0x1B#8 from by decide]
    rw [show gf256Sq 0x1B#8 = 0x5E#8 from by decide]
    rw [show gf256Sq 0x5E#8 = 0xE4#8 from by decide]
    rw [show gf256Sq 0xE4#8 = 0x4D#8 from by decide]
    rw [show gf256Sq 0x4D#8 = 0xFA#8 from by decide]
    rw [show gf256Sq 0xFA#8 = 0x02#8 from by decide]
    rw [show gf256Sq 0x02#8 = 0x04#8 from by decide]
    rw [show gf256Sq 0x04#8 = 0x10#8 from by decide]
  · -- basis vector 2^5 = 0x20
    change gf256Sq (gf256Sq (gf256Sq (gf256Sq (gf256Sq (gf256Sq (gf256Sq (gf256Sq 0x20#8))))))) = 0x20#8
    rw [show gf256Sq 0x20#8 = 0x6C#8 from by decide]
    rw [show gf256Sq 0x6C#8 = 0x97#8 from by decide]
    rw [show gf256Sq 0x97#8 = 0x94#8 from by decide]
    rw [show gf256Sq 0x94#8 = 0x91#8 from by decide]
    rw [show gf256Sq 0x91#8 = 0x80#8 from by decide]
    rw [show gf256Sq 0x80#8 = 0x9A#8 from by decide]
    rw [show gf256Sq 0x9A#8 = 0xC5#8 from by decide]
    rw [show gf256Sq 0xC5#8 = 0x20#8 from by decide]
  · -- basis vector 2^6 = 0x40
    change gf256Sq (gf256Sq (gf256Sq (gf256Sq (gf256Sq (gf256Sq (gf256Sq (gf256Sq 0x40#8))))))) = 0x40#8
    rw [show gf256Sq 0x40#8 = 0xAB#8 from by decide]
    rw [show gf256Sq 0xAB#8 = 0xB3#8 from by decide]
    rw [show gf256Sq 0xB3#8 = 0xE8#8 from by decide]
    rw [show gf256Sq 0xE8#8 = 0x1D#8 from by decide]
    rw [show gf256Sq 0x1D#8 = 0x4A#8 from by decide]
    rw [show gf256Sq 0x4A#8 = 0xEF#8 from by decide]
    rw [show gf256Sq 0xEF#8 = 0x08#8 from by decide]
    rw [show gf256Sq 0x08#8 = 0x40#8 from by decide]
  · -- basis vector 2^7 = 0x80
    change gf256Sq (gf256Sq (gf256Sq (gf256Sq (gf256Sq (gf256Sq (gf256Sq (gf256Sq 0x80#8))))))) = 0x80#8
    rw [show gf256Sq 0x80#8 = 0x9A#8 from by decide]
    rw [show gf256Sq 0x9A#8 = 0xC5#8 from by decide]
    rw [show gf256Sq 0xC5#8 = 0x20#8 from by decide]
    rw [show gf256Sq 0x20#8 = 0x6C#8 from by decide]
    rw [show gf256Sq 0x6C#8 = 0x97#8 from by decide]
    rw [show gf256Sq 0x97#8 = 0x94#8 from by decide]
    rw [show gf256Sq 0x94#8 = 0x91#8 from by decide]
    rw [show gf256Sq 0x91#8 = 0x80#8 from by decide]

private theorem frob8_ite (c : Bool) (i : Fin 8) :
    frob8 (if c then basisVec i else 0#8) = (if c then basisVec i else 0#8) := by
  cases c
  · exact frob8_zero
  · exact frob8_basis i

/-- Frobenius 8th-power identity on `GF(2^8)`: `F^8(a) = a^(2^8) = a` (proved algebraically via
    Frobenius linearity + 8 basis vectors). -/
theorem frobenius8_id :
    ∀ a : BitVec 8,
      gf256Sq (gf256Sq (gf256Sq (gf256Sq (gf256Sq (gf256Sq (gf256Sq (gf256Sq a))))))) = a := by
  intro a
  change frob8 a = a
  calc frob8 a
      = frob8 ((if a.getLsbD 0 then basisVec ⟨0, by omega⟩ else 0#8) ^^^
               (if a.getLsbD 1 then basisVec ⟨1, by omega⟩ else 0#8) ^^^
               (if a.getLsbD 2 then basisVec ⟨2, by omega⟩ else 0#8) ^^^
               (if a.getLsbD 3 then basisVec ⟨3, by omega⟩ else 0#8) ^^^
               (if a.getLsbD 4 then basisVec ⟨4, by omega⟩ else 0#8) ^^^
               (if a.getLsbD 5 then basisVec ⟨5, by omega⟩ else 0#8) ^^^
               (if a.getLsbD 6 then basisVec ⟨6, by omega⟩ else 0#8) ^^^
               (if a.getLsbD 7 then basisVec ⟨7, by omega⟩ else 0#8)) := by
          rw [← bv8_basis_decomp a]
    _ = (if a.getLsbD 0 then basisVec ⟨0, by omega⟩ else 0#8) ^^^
        (if a.getLsbD 1 then basisVec ⟨1, by omega⟩ else 0#8) ^^^
        (if a.getLsbD 2 then basisVec ⟨2, by omega⟩ else 0#8) ^^^
        (if a.getLsbD 3 then basisVec ⟨3, by omega⟩ else 0#8) ^^^
        (if a.getLsbD 4 then basisVec ⟨4, by omega⟩ else 0#8) ^^^
        (if a.getLsbD 5 then basisVec ⟨5, by omega⟩ else 0#8) ^^^
        (if a.getLsbD 6 then basisVec ⟨6, by omega⟩ else 0#8) ^^^
        (if a.getLsbD 7 then basisVec ⟨7, by omega⟩ else 0#8) := by
          simp only [xor_eq_gf256Add, frob8_add, frob8_ite]
    _ = a := (bv8_basis_decomp a).symm

/-- Telescoping Frobenius identity: `a^2 * a^254 = a^256 = a` for all `a ∈ GF(2^8)`. -/
theorem gf256Mul_sq_inv (a : BitVec 8) : gf256Mul (gf256Sq a) (gf256Inv a) = a := by
  unfold gf256Inv
  dsimp only
  rw [← gf256Mul_assoc, show gf256Mul (gf256Sq a) (gf256Sq a) = gf256Sq (gf256Sq a) from rfl]
  rw [← gf256Mul_assoc, show gf256Mul (gf256Sq (gf256Sq a)) (gf256Sq (gf256Sq a)) =
      gf256Sq (gf256Sq (gf256Sq a)) from rfl]
  rw [← gf256Mul_assoc, show gf256Mul (gf256Sq (gf256Sq (gf256Sq a))) (gf256Sq (gf256Sq (gf256Sq a))) =
      gf256Sq (gf256Sq (gf256Sq (gf256Sq a))) from rfl]
  rw [← gf256Mul_assoc, show gf256Mul (gf256Sq (gf256Sq (gf256Sq (gf256Sq a))))
      (gf256Sq (gf256Sq (gf256Sq (gf256Sq a)))) =
      gf256Sq (gf256Sq (gf256Sq (gf256Sq (gf256Sq a)))) from rfl]
  rw [← gf256Mul_assoc, show gf256Mul (gf256Sq (gf256Sq (gf256Sq (gf256Sq (gf256Sq a)))))
      (gf256Sq (gf256Sq (gf256Sq (gf256Sq (gf256Sq a))))) =
      gf256Sq (gf256Sq (gf256Sq (gf256Sq (gf256Sq (gf256Sq a))))) from rfl]
  rw [← gf256Mul_assoc, show gf256Mul (gf256Sq (gf256Sq (gf256Sq (gf256Sq (gf256Sq (gf256Sq a))))))
      (gf256Sq (gf256Sq (gf256Sq (gf256Sq (gf256Sq (gf256Sq a)))))) =
      gf256Sq (gf256Sq (gf256Sq (gf256Sq (gf256Sq (gf256Sq (gf256Sq a)))))) from rfl]
  exact frobenius8_id a

/-! ## Part 2: Constant-Time Canright Tower-Field Bitsliced AES S-box (`aes_gcm_fast.zed`) -/

/-- Single-lane bitsliced byte (`b0` = MSB bit 7 .. `b7` = LSB bit 0, matching `Bs8` in `aes_gcm_fast.zed`). -/
structure Bs8Bool where
  b0 : Bool
  b1 : Bool
  b2 : Bool
  b3 : Bool
  b4 : Bool
  b5 : Bool
  b6 : Bool
  b7 : Bool
  deriving Repr, DecidableEq

structure Gf2Bool where
  h : Bool
  l : Bool
  deriving Repr, DecidableEq

structure Gf4Bool where
  b3 : Bool
  b2 : Bool
  b1 : Bool
  b0 : Bool
  deriving Repr, DecidableEq

def gf2MulBool (a1 a0 b1 b0 : Bool) : Gf2Bool :=
  let t := (a1 ^^ a0) && (b1 ^^ b0)
  ⟨(a1 && b1) ^^ t, (a0 && b0) ^^ t⟩

def gf4MulBool (a b : Gf4Bool) : Gf4Bool :=
  let t := gf2MulBool (a.b3 ^^ a.b1) (a.b2 ^^ a.b0) (b.b3 ^^ b.b1) (b.b2 ^^ b.b0)
  let sw1 := t.l
  let sw0 := t.h ^^ t.l
  let hi := gf2MulBool a.b3 a.b2 b.b3 b.b2
  let lo := gf2MulBool a.b1 a.b0 b.b1 b.b0
  ⟨hi.h ^^ sw1, hi.l ^^ sw0, lo.h ^^ sw1, lo.l ^^ sw0⟩

def gf4InvBool (a : Gf4Bool) : Gf4Bool :=
  let s1 := a.b3 ^^ a.b1
  let s0 := a.b2 ^^ a.b0
  let p := gf2MulBool a.b3 a.b2 a.b1 a.b0
  let n1 := p.h ^^ s1
  let n0 := (p.l ^^ s0) ^^ s1
  let hi := gf2MulBool a.b1 a.b0 n0 n1
  let lo := gf2MulBool a.b3 a.b2 n0 n1
  ⟨hi.h, hi.l, lo.h, lo.l⟩

def gf8TowerInvBool (a : Bs8Bool) : Bs8Bool :=
  let s3 := a.b0 ^^ a.b4
  let s2 := a.b1 ^^ a.b5
  let s1 := a.b2 ^^ a.b6
  let s0 := a.b3 ^^ a.b7
  let sn3 := s3
  let sn2 := s3 ^^ s2
  let sn1 := sn2 ^^ (s1 ^^ s0)
  let sn0 := s2 ^^ s0
  let ah : Gf4Bool := ⟨a.b0, a.b1, a.b2, a.b3⟩
  let al : Gf4Bool := ⟨a.b4, a.b5, a.b6, a.b7⟩
  let p := gf4MulBool ah al
  let n : Gf4Bool := ⟨p.b3 ^^ sn3, p.b2 ^^ sn2, p.b1 ^^ sn1, p.b0 ^^ sn0⟩
  let ni := gf4InvBool n
  let ih := gf4MulBool al ni
  let il := gf4MulBool ah ni
  ⟨ih.b3, ih.b2, ih.b1, ih.b0, il.b3, il.b2, il.b1, il.b0⟩

def toTowerBool (x : Bs8Bool) : Bs8Bool :=
  let x07 := x.b0 ^^ x.b7
  let x17 := x.b1 ^^ x.b7
  let x34 := x.b3 ^^ x.b4
  let x56 := x.b5 ^^ x.b6
  let t0 := x07 ^^ (x.b2 ^^ x34)
  let t1 := x07 ^^ (x.b2 ^^ x.b5)
  let t2 := x17 ^^ x34
  let t3 := t2 ^^ x.b5
  let t4 := x17 ^^ (x.b2 ^^ x.b4)
  let t5 := x56 ^^ x.b7
  let t6 := x17 ^^ (x.b3 ^^ x56)
  ⟨t0, t1, t2, t3, t4, t5, t6, x07⟩

def fromTowerAffBool (x : Bs8Bool) : Bs8Bool :=
  let x01 := x.b0 ^^ x.b1
  let x26 := x.b2 ^^ x.b6
  let x35 := x.b3 ^^ x.b5
  let s0 := x.b1 ^^ x.b3
  let s1 := (x01 ^^ x26) ^^ (x.b4 ^^ x.b5)
  let s2 := x.b4 ^^ x.b6
  let s3 := (x01 ^^ x.b2) ^^ x35
  let s4 := x26 ^^ x.b7
  let s5 := (x01 ^^ x35) ^^ x.b7
  let s6 := x.b0 ^^ x35
  let s7 := (x.b1 ^^ x26) ^^ x35
  ⟨s0, s1 ^^ true, s2 ^^ true, s3, s4, s5, s6 ^^ true, s7 ^^ true⟩

def fromTowerRawBool (x : Bs8Bool) : Bs8Bool :=
  let x45 := x.b4 ^^ x.b5
  let x67 := x.b6 ^^ x.b7
  let x23 := x.b2 ^^ x.b3
  let s0 := x.b0 ^^ (x45 ^^ x.b6)
  let s1 := (x.b1 ^^ x.b3) ^^ (x45 ^^ x67)
  let s2 := (x.b1 ^^ x23) ^^ x.b7
  let s3 := (x.b1 ^^ x.b3) ^^ (x.b4 ^^ x.b7)
  let s4 := (x.b0 ^^ x.b2) ^^ (x.b4 ^^ x.b7)
  let s5 := x23
  let s6 := (x.b0 ^^ x23) ^^ (x.b4 ^^ x67)
  let s7 := s0 ^^ x.b7
  ⟨s0, s1, s2, s3, s4, s5, s6, s7⟩

def invAffBsBool (x : Bs8Bool) : Bs8Bool :=
  ⟨(x.b1 ^^ x.b3) ^^ x.b6,
   (x.b2 ^^ x.b4) ^^ x.b7,
   (x.b3 ^^ x.b5) ^^ x.b0,
   (x.b4 ^^ x.b6) ^^ x.b1,
   (x.b5 ^^ x.b7) ^^ x.b2,
   ((x.b6 ^^ x.b0) ^^ x.b3) ^^ true,
   (x.b7 ^^ x.b1) ^^ x.b4,
   ((x.b0 ^^ x.b2) ^^ x.b5) ^^ true⟩

def packByte (x : BitVec 8) : Bs8Bool :=
  ⟨x.getLsbD 7, x.getLsbD 6, x.getLsbD 5, x.getLsbD 4,
   x.getLsbD 3, x.getLsbD 2, x.getLsbD 1, x.getLsbD 0⟩

def unpackByte (bs : Bs8Bool) : BitVec 8 :=
  byteOfBits bs.b0 bs.b1 bs.b2 bs.b3 bs.b4 bs.b5 bs.b6 bs.b7

def towerInvByte (x : BitVec 8) : BitVec 8 :=
  unpackByte (fromTowerRawBool (gf8TowerInvBool (toTowerBool (packByte x))))

def bs8BoolSbox (x : Bs8Bool) : Bs8Bool :=
  fromTowerAffBool (gf8TowerInvBool (toTowerBool x))

def bs8BoolInvSbox (x : Bs8Bool) : Bs8Bool :=
  fromTowerRawBool (gf8TowerInvBool (toTowerBool (invAffBsBool x)))

/-- Canright tower-field inversion satisfies the exact `GF(2^8)` multiplicative inverse law. -/
theorem towerInvByte_spec :
    towerInvByte 0#8 = 0#8 ∧
    (∀ a : BitVec 8, a ≠ 0#8 → gf256Mul a (towerInvByte a) = 1#8) :=
  ⟨by decide, forall_bv8 _ (by decide)⟩

/-- **(1e) `GF(2^8)` Multiplicative Inverse Laws (`0⁻¹ = 0`, `a * a⁻¹ = 1` for `a ≠ 0`, involutive,
    and exact equality `gf256Inv a = towerInvByte a`)** proved algebraically via `F^8 = id` and
    inverse uniqueness! -/
theorem gf256Inv_laws :
    gf256Inv 0#8 = 0#8 ∧
    (∀ a : BitVec 8, a ≠ 0#8 → gf256Mul a (gf256Inv a) = 1#8) ∧
    (∀ a : BitVec 8, gf256Inv a = towerInvByte a) ∧
    (∀ a : BitVec 8, gf256Inv (gf256Inv a) = a) := by
  have h0 : gf256Inv 0#8 = 0#8 := by
    simp [gf256Inv, gf256Sq, gf256Mul_zero_left]
  have hmul : ∀ a : BitVec 8, a ≠ 0#8 → gf256Mul a (gf256Inv a) = 1#8 := by
    intro a ha
    have ht : gf256Mul a (towerInvByte a) = 1#8 := towerInvByte_spec.2 a ha
    have hsq : gf256Mul (gf256Mul a a) (gf256Inv a) = a := gf256Mul_sq_inv a
    calc gf256Mul a (gf256Inv a)
        = gf256Mul 1#8 (gf256Mul a (gf256Inv a)) := (gf256Mul_one_left _).symm
      _ = gf256Mul (gf256Mul (towerInvByte a) a) (gf256Mul a (gf256Inv a)) := by
            rw [gf256Mul_comm (towerInvByte a) a, ht]
      _ = gf256Mul (towerInvByte a) (gf256Mul (gf256Mul a a) (gf256Inv a)) := by
            rw [gf256Mul_assoc, ← gf256Mul_assoc a a (gf256Inv a)]
      _ = gf256Mul (towerInvByte a) a := by rw [hsq]
      _ = 1#8 := by rw [gf256Mul_comm, ht]
  have heq : ∀ a : BitVec 8, gf256Inv a = towerInvByte a := by
    intro a
    by_cases ha : a = 0#8
    · rw [ha, h0, towerInvByte_spec.1]
    · exact gf256Mul_inv_unique a (gf256Inv a) (towerInvByte a) (hmul a ha) (towerInvByte_spec.2 a ha)
  have hinv : ∀ a : BitVec 8, gf256Inv (gf256Inv a) = a := by
    intro a
    by_cases ha : a = 0#8
    · rw [ha, h0, h0]
    · have hne : gf256Inv a ≠ 0#8 := by
        intro hzero
        have h1 := hmul a ha
        rw [hzero, gf256Mul_zero_right] at h1
        exact absurd h1 (by decide)
      exact gf256Mul_inv_unique (gf256Inv a) (gf256Inv (gf256Inv a)) a
        (hmul (gf256Inv a) hne) (by rw [gf256Mul_comm, hmul a ha])
  exact ⟨h0, hmul, heq, hinv⟩

/-- **(1f) FIPS 197 Affine & Direct S-box Bijection Laws**. -/
theorem directSbox_bijection :
    (∀ b : BitVec 8, aesInvAffine (aesAffine b) = b) ∧
    (∀ b : BitVec 8, aesAffine (aesInvAffine b) = b) ∧
    (∀ x : BitVec 8, directInvSbox (directSbox x) = x) ∧
    (∀ x : BitVec 8, directSbox (directInvSbox x) = x) := by
  have h1 : ∀ b : BitVec 8, aesInvAffine (aesAffine b) = b := forall_bv8 _ (by decide)
  have h2 : ∀ b : BitVec 8, aesAffine (aesInvAffine b) = b := forall_bv8 _ (by decide)
  refine ⟨h1, h2, ?_, ?_⟩
  · intro x; unfold directInvSbox directSbox; rw [h1, gf256Inv_laws.2.2.2]
  · intro x; unfold directSbox directInvSbox; rw [gf256Inv_laws.2.2.2, h2]

private theorem fromTowerAff_eq_aesAffine_fromTowerRaw :
    ∀ x : Bs8Bool, unpackByte (fromTowerAffBool x) = aesAffine (unpackByte (fromTowerRawBool x)) := by
  intro x
  cases x with
  | mk b0 b1 b2 b3 b4 b5 b6 b7 =>
    revert b0 b1 b2 b3 b4 b5 b6 b7
    decide

private theorem invAffBs_eq_aesInvAffine :
    ∀ x : BitVec 8, unpackByte (invAffBsBool (packByte x)) = aesInvAffine x :=
  forall_bv8 _ (by decide)

private theorem packByte_unpackByte (bs : Bs8Bool) : packByte (unpackByte bs) = bs := by
  cases bs with
  | mk b0 b1 b2 b3 b4 b5 b6 b7 =>
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
    cases b4 <;> cases b5 <;> cases b6 <;> cases b7 <;> decide

/-- **(2a) Exact Algebraic Equivalence: Canright Bitsliced S-box = Direct `GF(2^8)` Affine-Inverse**:
    For ALL 256 byte values `x : BitVec 8`, both the forward bitsliced S-box and inverse
    bitsliced S-box equal the direct FIPS 197 `GF(2^8)` affine-inverse evaluation. -/
theorem bitsliced_sbox_eq_direct :
    (∀ x : BitVec 8, unpackByte (bs8BoolSbox (packByte x)) = directSbox x) ∧
    (∀ x : BitVec 8, unpackByte (bs8BoolInvSbox (packByte x)) = directInvSbox x) := by
  constructor
  · intro x
    unfold bs8BoolSbox directSbox
    rw [fromTowerAff_eq_aesAffine_fromTowerRaw]
    show aesAffine (towerInvByte x) = aesAffine (gf256Inv x)
    rw [gf256Inv_laws.2.2.1 x]
  · intro x
    unfold bs8BoolInvSbox directInvSbox
    have hpack : invAffBsBool (packByte x) = packByte (aesInvAffine x) := by
      rw [← invAffBs_eq_aesInvAffine x, packByte_unpackByte]
    rw [hpack]
    show towerInvByte (aesInvAffine x) = gf256Inv (aesInvAffine x)
    rw [gf256Inv_laws.2.2.1]

/-- FIPS 197 S-box spot-check vectors (`0x00 ↦ 0x63`, `0x01 ↦ 0x7C`, `0x53 ↦ 0xED`, `0xFF ↦ 0x16`). -/
theorem fips197_sbox_known_vectors :
    unpackByte (bs8BoolSbox (packByte 0x00#8)) = 0x63#8 ∧
    unpackByte (bs8BoolSbox (packByte 0x01#8)) = 0x7C#8 ∧
    unpackByte (bs8BoolSbox (packByte 0x53#8)) = 0xED#8 ∧
    unpackByte (bs8BoolSbox (packByte 0xFF#8)) = 0x16#8 := by
  decide

/-! ### Parallel `n`-Lane SIMD Bitsliced S-box (e.g. `n = 16` for 16-byte AES state) -/

/-- Parallel `n`-lane bitsliced representation (`8` bit-planes of width `n`, matching `Bs8` in `aes_gcm_fast.zed`). -/
structure Bs8Vec (n : Nat) where
  b0 : BitVec n
  b1 : BitVec n
  b2 : BitVec n
  b3 : BitVec n
  b4 : BitVec n
  b5 : BitVec n
  b6 : BitVec n
  b7 : BitVec n
  deriving Repr, DecidableEq

structure Gf2Vec (n : Nat) where
  h : BitVec n
  l : BitVec n

structure Gf4Vec (n : Nat) where
  b3 : BitVec n
  b2 : BitVec n
  b1 : BitVec n
  b0 : BitVec n

def gf2MulVec {n : Nat} (a1 a0 b1 b0 : BitVec n) : Gf2Vec n :=
  let t := (a1 ^^^ a0) &&& (b1 ^^^ b0)
  ⟨(a1 &&& b1) ^^^ t, (a0 &&& b0) ^^^ t⟩

def gf4MulVec {n : Nat} (a b : Gf4Vec n) : Gf4Vec n :=
  let t := gf2MulVec (a.b3 ^^^ a.b1) (a.b2 ^^^ a.b0) (b.b3 ^^^ b.b1) (b.b2 ^^^ b.b0)
  let sw1 := t.l
  let sw0 := t.h ^^^ t.l
  let hi := gf2MulVec a.b3 a.b2 b.b3 b.b2
  let lo := gf2MulVec a.b1 a.b0 b.b1 b.b0
  ⟨hi.h ^^^ sw1, hi.l ^^^ sw0, lo.h ^^^ sw1, lo.l ^^^ sw0⟩

def gf4InvVec {n : Nat} (a : Gf4Vec n) : Gf4Vec n :=
  let s1 := a.b3 ^^^ a.b1
  let s0 := a.b2 ^^^ a.b0
  let p := gf2MulVec a.b3 a.b2 a.b1 a.b0
  let n1 := p.h ^^^ s1
  let n0 := (p.l ^^^ s0) ^^^ s1
  let hi := gf2MulVec a.b1 a.b0 n0 n1
  let lo := gf2MulVec a.b3 a.b2 n0 n1
  ⟨hi.h, hi.l, lo.h, lo.l⟩

def gf8TowerInvVec {n : Nat} (a : Bs8Vec n) : Bs8Vec n :=
  let s3 := a.b0 ^^^ a.b4
  let s2 := a.b1 ^^^ a.b5
  let s1 := a.b2 ^^^ a.b6
  let s0 := a.b3 ^^^ a.b7
  let sn3 := s3
  let sn2 := s3 ^^^ s2
  let sn1 := sn2 ^^^ (s1 ^^^ s0)
  let sn0 := s2 ^^^ s0
  let ah : Gf4Vec n := ⟨a.b0, a.b1, a.b2, a.b3⟩
  let al : Gf4Vec n := ⟨a.b4, a.b5, a.b6, a.b7⟩
  let p := gf4MulVec ah al
  let nm : Gf4Vec n := ⟨p.b3 ^^^ sn3, p.b2 ^^^ sn2, p.b1 ^^^ sn1, p.b0 ^^^ sn0⟩
  let ni := gf4InvVec nm
  let ih := gf4MulVec al ni
  let il := gf4MulVec ah ni
  ⟨ih.b3, ih.b2, ih.b1, ih.b0, il.b3, il.b2, il.b1, il.b0⟩

def toTowerVec {n : Nat} (x : Bs8Vec n) : Bs8Vec n :=
  let x07 := x.b0 ^^^ x.b7
  let x17 := x.b1 ^^^ x.b7
  let x34 := x.b3 ^^^ x.b4
  let x56 := x.b5 ^^^ x.b6
  let t0 := x07 ^^^ (x.b2 ^^^ x34)
  let t1 := x07 ^^^ (x.b2 ^^^ x.b5)
  let t2 := x17 ^^^ x34
  let t3 := t2 ^^^ x.b5
  let t4 := x17 ^^^ (x.b2 ^^^ x.b4)
  let t5 := x56 ^^^ x.b7
  let t6 := x17 ^^^ (x.b3 ^^^ x56)
  ⟨t0, t1, t2, t3, t4, t5, t6, x07⟩

def fromTowerAffVec {n : Nat} (x : Bs8Vec n) : Bs8Vec n :=
  let allOnes : BitVec n := BitVec.allOnes n
  let x01 := x.b0 ^^^ x.b1
  let x26 := x.b2 ^^^ x.b6
  let x35 := x.b3 ^^^ x.b5
  let s0 := x.b1 ^^^ x.b3
  let s1 := (x01 ^^^ x26) ^^^ (x.b4 ^^^ x.b5)
  let s2 := x.b4 ^^^ x.b6
  let s3 := (x01 ^^^ x.b2) ^^^ x35
  let s4 := x26 ^^^ x.b7
  let s5 := (x01 ^^^ x35) ^^^ x.b7
  let s6 := x.b0 ^^^ x35
  let s7 := (x.b1 ^^^ x26) ^^^ x35
  ⟨s0, s1 ^^^ allOnes, s2 ^^^ allOnes, s3, s4, s5, s6 ^^^ allOnes, s7 ^^^ allOnes⟩

def fromTowerRawVec {n : Nat} (x : Bs8Vec n) : Bs8Vec n :=
  let x45 := x.b4 ^^^ x.b5
  let x67 := x.b6 ^^^ x.b7
  let x23 := x.b2 ^^^ x.b3
  let s0 := x.b0 ^^^ (x45 ^^^ x.b6)
  let s1 := (x.b1 ^^^ x.b3) ^^^ (x45 ^^^ x67)
  let s2 := (x.b1 ^^^ x23) ^^^ x.b7
  let s3 := (x.b1 ^^^ x.b3) ^^^ (x.b4 ^^^ x.b7)
  let s4 := (x.b0 ^^^ x.b2) ^^^ (x.b4 ^^^ x.b7)
  let s5 := x23
  let s6 := (x.b0 ^^^ x23) ^^^ (x.b4 ^^^ x67)
  let s7 := s0 ^^^ x.b7
  ⟨s0, s1, s2, s3, s4, s5, s6, s7⟩

def invAffBsVec {n : Nat} (x : Bs8Vec n) : Bs8Vec n :=
  let allOnes : BitVec n := BitVec.allOnes n
  ⟨(x.b1 ^^^ x.b3) ^^^ x.b6,
   (x.b2 ^^^ x.b4) ^^^ x.b7,
   (x.b3 ^^^ x.b5) ^^^ x.b0,
   (x.b4 ^^^ x.b6) ^^^ x.b1,
   (x.b5 ^^^ x.b7) ^^^ x.b2,
   ((x.b6 ^^^ x.b0) ^^^ x.b3) ^^^ allOnes,
   (x.b7 ^^^ x.b1) ^^^ x.b4,
   ((x.b0 ^^^ x.b2) ^^^ x.b5) ^^^ allOnes⟩

def bs8VecSbox {n : Nat} (st : Bs8Vec n) : Bs8Vec n :=
  fromTowerAffVec (gf8TowerInvVec (toTowerVec st))

def bs8VecInvSbox {n : Nat} (st : Bs8Vec n) : Bs8Vec n :=
  fromTowerRawVec (gf8TowerInvVec (toTowerVec (invAffBsVec st)))

/-- Extract lane `k` as a single-lane `Bs8Bool`. -/
def laneBool {n : Nat} (st : Bs8Vec n) (k : Nat) : Bs8Bool :=
  ⟨st.b0.getLsbD k, st.b1.getLsbD k, st.b2.getLsbD k, st.b3.getLsbD k,
   st.b4.getLsbD k, st.b5.getLsbD k, st.b6.getLsbD k, st.b7.getLsbD k⟩

/-- Extract lane `k` as an 8-bit `BitVec 8` byte. -/
def extractLane {n : Nat} (st : Bs8Vec n) (k : Nat) : BitVec 8 :=
  unpackByte (laneBool st k)

private theorem gf8TowerInvVec_lane {n : Nat} (a : Bs8Vec n) (k : Nat) :
    laneBool (gf8TowerInvVec a) k = gf8TowerInvBool (laneBool a k) := by
  simp [laneBool, gf8TowerInvVec, gf8TowerInvBool, gf4MulVec, gf4MulBool,
        gf4InvVec, gf4InvBool, gf2MulVec, gf2MulBool]

private theorem toTowerVec_lane {n : Nat} (x : Bs8Vec n) (k : Nat) :
    laneBool (toTowerVec x) k = toTowerBool (laneBool x k) := by
  simp [laneBool, toTowerVec, toTowerBool]

private theorem fromTowerAffVec_lane {n : Nat} (x : Bs8Vec n) (k : Nat) (hk : k < n) :
    laneBool (fromTowerAffVec x) k = fromTowerAffBool (laneBool x k) := by
  simp [laneBool, fromTowerAffVec, fromTowerAffBool, hk]

private theorem fromTowerRawVec_lane {n : Nat} (x : Bs8Vec n) (k : Nat) :
    laneBool (fromTowerRawVec x) k = fromTowerRawBool (laneBool x k) := by
  simp [laneBool, fromTowerRawVec, fromTowerRawBool]

private theorem invAffBsVec_lane {n : Nat} (x : Bs8Vec n) (k : Nat) (hk : k < n) :
    laneBool (invAffBsVec x) k = invAffBsBool (laneBool x k) := by
  simp [laneBool, invAffBsVec, invAffBsBool, hk]

/-- **(2b) Parallel `n`-Lane Bitsliced S-box & InvS-box Exact Equivalence**:
    For ANY lane width `n` (including 16-byte AES state `n = 16`), ANY bitsliced state `st`,
    and ANY lane `k < n`, the parallel bitsliced Canright S-box (resp. InvS-box) computes the
    exact FIPS 197 direct `GF(2^8)` affine-inverse S-box (resp. InvS-box) on lane `k`. -/
theorem bs8Vec_sbox_lane_equiv (n : Nat) (st : Bs8Vec n) (k : Nat) (hk : k < n) :
    extractLane (bs8VecSbox st) k = directSbox (extractLane st k) ∧
    extractLane (bs8VecInvSbox st) k = directInvSbox (extractLane st k) := by
  constructor
  · unfold extractLane bs8VecSbox
    rw [fromTowerAffVec_lane _ k hk, gf8TowerInvVec_lane, toTowerVec_lane]
    have hpack := packByte_unpackByte (laneBool st k)
    have hdir := bitsliced_sbox_eq_direct.1 (unpackByte (laneBool st k))
    rw [hpack] at hdir
    exact hdir
  · unfold extractLane bs8VecInvSbox
    rw [fromTowerRawVec_lane, gf8TowerInvVec_lane, toTowerVec_lane, invAffBsVec_lane _ k hk]
    have hpack := packByte_unpackByte (laneBool st k)
    have hdir := bitsliced_sbox_eq_direct.2 (unpackByte (laneBool st k))
    rw [hpack] at hdir
    exact hdir

/-! ## Part 3: Constant-Time Execution Model (Zero Secret-Dependent Indexing) -/

/-- Abstract micro-operation model distinguishing pure bitwise ops from secret-indexed table loads. -/
inductive CtOp where
  | opXor (dst src1 src2 : Nat)
  | opAnd (dst src1 src2 : Nat)
  | opConstXor (dst src : Nat) (mask : BitVec 8)
  | opTableLookup (dst src : Nat)
  deriving Repr, DecidableEq

/-- Predicate certifying a program contains strictly straight-line bitwise ops (zero table lookups). -/
def isStraightLineBitwise : List CtOp → Bool
  | [] => true
  | .opTableLookup _ _ :: _ => false
  | _ :: rest => isStraightLineBitwise rest

/-- Memory-access address trace emitted when executing a program on secret byte `s`.
    Pure register bitwise operations emit zero memory accesses; `opTableLookup` leaks `s.toNat`. -/
def memTrace (prog : List CtOp) (s : BitVec 8) : List Nat :=
  match prog with
  | [] => []
  | .opXor _ _ _ :: rest => memTrace rest s
  | .opAnd _ _ _ :: rest => memTrace rest s
  | .opConstXor _ _ _ :: rest => memTrace rest s
  | .opTableLookup _ _ :: rest => s.toNat :: memTrace rest s

/-- **(3a) Zero Secret-Dependent Indexing & Constant-Time Memory-Trace Invariance**:
    Any straight-line bitwise circuit (such as the Canright bitsliced AES S-box) emits an
    empty memory-access trace on every secret input, so its trace is strictly secret-independent. -/
theorem straightLineBitwise_zero_memTrace (prog : List CtOp)
    (hct : isStraightLineBitwise prog = true) (s1 s2 : BitVec 8) :
    memTrace prog s1 = [] ∧ memTrace prog s1 = memTrace prog s2 := by
  induction prog with
  | nil => exact ⟨rfl, rfl⟩
  | cons op rest ih =>
    cases op with
    | opXor d a b =>
      simp only [isStraightLineBitwise] at hct
      simpa [memTrace] using ih hct
    | opAnd d a b =>
      simp only [isStraightLineBitwise] at hct
      simpa [memTrace] using ih hct
    | opConstXor d a m =>
      simp only [isStraightLineBitwise] at hct
      simpa [memTrace] using ih hct
    | opTableLookup d a =>
      simp [isStraightLineBitwise] at hct

/-- **(3b) Negative Counterexample**: A table-driven S-box (`opTableLookup`) leaks secret bytes
    via distinct memory-access traces (`[0] ≠ [83]`) and is rejected by `isStraightLineBitwise`. -/
theorem counterexample_table_sbox_leaks_secret :
    let tableSboxProg : List CtOp := [.opTableLookup 1 0]
    isStraightLineBitwise tableSboxProg = false ∧
    memTrace tableSboxProg 0x00#8 ≠ memTrace tableSboxProg 0x53#8 := by
  decide

/-! ## Part 4: `GF(2)[X]` Polynomial Ring & Exact Karatsuba Split Identity (Audit Z6) -/

/-- Formal polynomials (and power series) over `GF(2)`, represented by their coefficient stream
    `p k : Bool` of `X^k`. Equality is extensional coefficient equality. -/
abbrev GF2Poly := Nat → Bool

def polyZero : GF2Poly := fun _ => false
def polyOne : GF2Poly := fun k => decide (k = 0)
def polyAdd (p q : GF2Poly) : GF2Poly := fun k => xor (p k) (q k)
def polyShift (m : Nat) (p : GF2Poly) : GF2Poly := fun k => if k < m then false else p (k - m)
def polyX : GF2Poly := polyShift 1 polyOne

/-- Finite XOR sum `⨁_{i=0}^{n-1} f(i)` over `GF(2)`. -/
def xorSum : Nat → (Nat → Bool) → Bool
  | 0, _ => false
  | n + 1, f => xor (xorSum n f) (f n)

/-- Carry-less polynomial multiplication over `GF(2)[X]`:
    `(p * q)[k] = ⨁_{i=0}^{k} (p[i] ∧ q[k - i])`. -/
def polyMul (p q : GF2Poly) : GF2Poly :=
  fun k => xorSum (k + 1) (fun i => p i && q (k - i))

theorem polyAdd_comm (p q : GF2Poly) : polyAdd p q = polyAdd q p := by
  funext k; exact Bool.xor_comm (p k) (q k)

theorem polyAdd_assoc (p q r : GF2Poly) :
    polyAdd (polyAdd p q) r = polyAdd p (polyAdd q r) := by
  funext k; exact Bool.xor_assoc (p k) (q k) (r k)

theorem polyAdd_self (p : GF2Poly) : polyAdd p p = polyZero := by
  funext k; simp [polyAdd, polyZero]

theorem polyAdd_zero_right (p : GF2Poly) : polyAdd p polyZero = p := by
  funext k; simp [polyAdd, polyZero]

theorem polyAdd_zero_left (p : GF2Poly) : polyAdd polyZero p = p := by
  funext k; simp [polyAdd, polyZero]

theorem polyShift_zero (p : GF2Poly) : polyShift 0 p = p := by
  funext k; simp [polyShift]

theorem polyShift_add (m : Nat) (p q : GF2Poly) :
    polyShift m (polyAdd p q) = polyAdd (polyShift m p) (polyShift m q) := by
  funext k
  unfold polyShift polyAdd
  by_cases hk : k < m <;> simp [hk]

theorem polyShift_shift (m n : Nat) (p : GF2Poly) :
    polyShift m (polyShift n p) = polyShift (m + n) p := by
  funext k
  unfold polyShift
  by_cases h1 : k < m
  · have h2 : k < m + n := by omega
    simp [h1, h2]
  · by_cases h2 : k - m < n
    · have h3 : k < m + n := by omega
      simp [h1, h2, h3]
    · have h3 : ¬ (k < m + n) := by omega
      have h4 : k - m - n = k - (m + n) := by omega
      simp [h1, h2, h3, h4]

private theorem xorSum_congr (n : Nat) (f g : Nat → Bool)
    (h : ∀ i, i < n → f i = g i) : xorSum n f = xorSum n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [xorSum]
    rw [ih (fun i hi => h i (by omega)), h k (by omega)]

private theorem xorSum_zero (n : Nat) (f : Nat → Bool)
    (h : ∀ i, i < n → f i = false) : xorSum n f = false := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [xorSum, ih (fun i hi => h i (by omega)), h k (by omega), Bool.false_xor]

private theorem xorSum_xor (n : Nat) (f g : Nat → Bool) :
    xorSum n (fun i => xor (f i) (g i)) = xor (xorSum n f) (xorSum n g) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [xorSum, ih]
    cases xorSum k f <;> cases xorSum k g <;> cases f k <;> cases g k <;> rfl

private theorem xorSum_add (m n : Nat) (f : Nat → Bool) :
    xorSum (m + n) f = xor (xorSum m f) (xorSum n (fun i => f (m + i))) := by
  induction n with
  | zero => simp [xorSum]
  | succ k ih =>
    rw [show m + (k + 1) = (m + k) + 1 by omega]
    simp only [xorSum, ih, Bool.xor_assoc]

private theorem xorSum_succ_front (n : Nat) (f : Nat → Bool) :
    xorSum (n + 1) f = xor (f 0) (xorSum n (fun i => f (i + 1))) := by
  induction n with
  | zero => simp [xorSum]
  | succ k ih =>
    rw [xorSum, ih, xorSum, Bool.xor_assoc]

private theorem xorSum_rev (n : Nat) (f : Nat → Bool) :
    xorSum n f = xorSum n (fun i => f (n - 1 - i)) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [xorSum_succ_front k (fun i => f (k + 1 - 1 - i))]
    simp only [xorSum]
    have h0 : k + 1 - 1 - 0 = k := by omega
    rw [h0, Bool.xor_comm]
    congr 1
    rw [ih]
    apply xorSum_congr
    intro i hi
    have hidx : k - 1 - i = k + 1 - 1 - (i + 1) := by omega
    rw [hidx]

theorem polyMul_add_left (p q r : GF2Poly) :
    polyMul (polyAdd p q) r = polyAdd (polyMul p r) (polyMul q r) := by
  funext k
  unfold polyMul polyAdd
  rw [← xorSum_xor]
  apply xorSum_congr
  intro i _
  cases p i <;> cases q i <;> cases r (k - i) <;> rfl

theorem polyMul_add_right (p q r : GF2Poly) :
    polyMul p (polyAdd q r) = polyAdd (polyMul p q) (polyMul p r) := by
  funext k
  unfold polyMul polyAdd
  rw [← xorSum_xor]
  apply xorSum_congr
  intro i _
  cases p i <;> cases q (k - i) <;> cases r (k - i) <;> rfl

theorem polyMul_comm (p q : GF2Poly) : polyMul p q = polyMul q p := by
  funext k
  unfold polyMul
  rw [xorSum_rev (k + 1) (fun i => p i && q (k - i))]
  apply xorSum_congr
  intro i hi
  have h1 : k + 1 - 1 - i = k - i := by omega
  have h2 : k - (k - i) = i := by omega
  rw [h1, h2, Bool.and_comm]

theorem polyMul_one_left (p : GF2Poly) : polyMul polyOne p = p := by
  funext k
  unfold polyMul polyOne
  rw [xorSum_succ_front]
  have hrest : xorSum k (fun i => decide (i + 1 = 0) && p (k - (i + 1))) = false := by
    apply xorSum_zero
    intro i _
    simp
  rw [hrest]
  simp

theorem polyMul_one_right (p : GF2Poly) : polyMul p polyOne = p := by
  rw [polyMul_comm, polyMul_one_left]

theorem polyMul_shift_left (m : Nat) (p q : GF2Poly) :
    polyMul (polyShift m p) q = polyShift m (polyMul p q) := by
  funext k
  unfold polyMul polyShift
  by_cases hk : k < m
  · simp only [hk, ↓reduceIte]
    apply xorSum_zero
    intro i hi
    have him : i < m := by omega
    simp [him]
  · simp only [hk, ↓reduceIte]
    have hsplit : k + 1 = m + (k - m + 1) := by omega
    rw [hsplit, xorSum_add]
    have hlo : xorSum m (fun i => (if i < m then false else p (i - m)) && q (k - i)) = false := by
      apply xorSum_zero
      intro i hi
      simp [hi]
    rw [hlo, Bool.false_xor]
    apply xorSum_congr
    intro i hi
    have hnot : ¬ (m + i < m) := by omega
    have hsub1 : m + i - m = i := by omega
    have hsub2 : k - (m + i) = k - m - i := by omega
    simp [hnot, hsub1, hsub2]

theorem polyMul_shift_right (m : Nat) (p q : GF2Poly) :
    polyMul p (polyShift m q) = polyShift m (polyMul p q) := by
  rw [polyMul_comm, polyMul_shift_left, polyMul_comm]

/-- **(4a) General Karatsuba Polynomial Split Identity over `GF(2)[X]` (Arbitrary Split Width `m`)**:
    For any `m : Nat` and polynomials `A1, A0, B1, B0 : GF2Poly`:
    `(A1 * X^m + A0) * (B1 * X^m + B0) =
       A1*B1 * X^(2m) + ((A1 + A0)*(B1 + B0) + A1*B1 + A0*B0) * X^m + A0*B0`. -/
theorem karatsuba_split_identity_general (m : Nat) (A1 A0 B1 B0 : GF2Poly) :
    polyMul (polyAdd (polyShift m A1) A0) (polyAdd (polyShift m B1) B0) =
    polyAdd
      (polyShift (2 * m) (polyMul A1 B1))
      (polyAdd
        (polyShift m
          (polyAdd (polyAdd (polyMul (polyAdd A1 A0) (polyAdd B1 B0)) (polyMul A1 B1))
                   (polyMul A0 B0)))
        (polyMul A0 B0)) := by
  have hmid :
      polyAdd (polyAdd (polyMul (polyAdd A1 A0) (polyAdd B1 B0)) (polyMul A1 B1)) (polyMul A0 B0) =
      polyAdd (polyMul A1 B0) (polyMul A0 B1) := by
    rw [polyMul_add_left, polyMul_add_right, polyMul_add_right]
    funext k
    unfold polyAdd
    cases (polyMul A1 B1) k <;> cases (polyMul A1 B0) k <;>
    cases (polyMul A0 B1) k <;> cases (polyMul A0 B0) k <;> rfl
  rw [hmid]
  rw [polyMul_add_left, polyMul_add_right, polyMul_add_right]
  rw [polyMul_shift_left, polyMul_shift_right, polyShift_shift]
  rw [polyMul_shift_left, polyMul_shift_right]
  rw [show m + m = 2 * m by omega]
  rw [polyAdd_assoc, ← polyAdd_assoc (polyShift m (polyMul A1 B0)), ← polyShift_add]

/-- **(4b) Exact Karatsuba Polynomial Split Identity in `X` (`m = 1`)**:
    `(A1*X + A0)*(B1*X + B0) = A1*B1*X^2 + ((A1+A0)*(B1+B0) + A1*B1 + A0*B0)*X + A0*B0`
    over `GF(2)[X]`, stated directly using `polyMul _ polyX` and `polyMul _ (polyMul polyX polyX)`. -/
theorem karatsuba_split_identity_X (A1 A0 B1 B0 : GF2Poly) :
    polyMul (polyAdd (polyMul A1 polyX) A0) (polyAdd (polyMul B1 polyX) B0) =
    polyAdd
      (polyMul (polyMul A1 B1) (polyMul polyX polyX))
      (polyAdd
        (polyMul
          (polyAdd (polyAdd (polyMul (polyAdd A1 A0) (polyAdd B1 B0)) (polyMul A1 B1))
                   (polyMul A0 B0))
          polyX)
        (polyMul A0 B0)) := by
  have hx : ∀ p : GF2Poly, polyMul p polyX = polyShift 1 p := by
    intro p
    unfold polyX
    rw [polyMul_shift_right, polyMul_one_right]
  have hxsq : polyMul polyX polyX = polyShift 2 polyOne := by
    unfold polyX
    rw [polyMul_shift_left, polyMul_one_left, polyShift_shift]
  have hx2 : ∀ p : GF2Poly, polyMul p (polyMul polyX polyX) = polyShift 2 p := by
    intro p
    rw [hxsq, polyMul_shift_right, polyMul_one_right]
  rw [hx A1, hx B1, hx2 (polyMul A1 B1), hx]
  exact karatsuba_split_identity_general 1 A1 A0 B1 B0

/-- Split a polynomial `P` at degree `m` into `(hi, lo)` such that `P = hi * X^m + lo`. -/
def polySplit (m : Nat) (P : GF2Poly) : GF2Poly × GF2Poly :=
  (fun k => P (k + m), fun k => if k < m then P k else false)

theorem polySplit_recompose (m : Nat) (P : GF2Poly) :
    polyAdd (polyShift m (polySplit m P).1) (polySplit m P).2 = P := by
  funext k
  unfold polyAdd polyShift polySplit
  by_cases hk : k < m
  · simp [hk]
  · have hsub : k - m + m = k := by omega
    simp [hk, hsub]

/-- Single-level Karatsuba multiplication at split width `m` (models `clmul64` at `m = 32`
    and `gf128_mul_rev` at `m = 64` in `zed/lib/crypto/aes_gcm_fast.zed`). -/
def karatsubaMul (m : Nat) (P Q : GF2Poly) : GF2Poly :=
  let a1 := (polySplit m P).1
  let a0 := (polySplit m P).2
  let b1 := (polySplit m Q).1
  let b0 := (polySplit m Q).2
  let p0 := polyMul a0 b0
  let p2 := polyMul a1 b1
  let pm := polyMul (polyAdd a1 a0) (polyAdd b1 b0)
  let p1 := polyAdd (polyAdd pm p2) p0
  polyAdd (polyShift (2 * m) p2) (polyAdd (polyShift m p1) p0)

/-- **(4c) Karatsuba Multiplication Soundness**: `karatsubaMul m P Q = polyMul P Q` for all `m, P, Q`. -/
theorem karatsubaMul_eq_polyMul (m : Nat) (P Q : GF2Poly) :
    karatsubaMul m P Q = polyMul P Q := by
  unfold karatsubaMul
  dsimp only
  rw [← karatsuba_split_identity_general m (polySplit m P).1 (polySplit m P).2
        (polySplit m Q).1 (polySplit m Q).2]
  rw [polySplit_recompose m P, polySplit_recompose m Q]

/-- Two-level nested Karatsuba multiplication (64-bit split over 32-bit `clmul64` Karatsuba,
    mirroring `gf128_mul_rev` in `zed/lib/crypto/aes_gcm_fast.zed`). -/
def nestedKaratsuba128 (P Q : GF2Poly) : GF2Poly :=
  let a1 := (polySplit 64 P).1
  let a0 := (polySplit 64 P).2
  let b1 := (polySplit 64 Q).1
  let b0 := (polySplit 64 Q).2
  let p0 := karatsubaMul 32 a0 b0
  let p2 := karatsubaMul 32 a1 b1
  let pm := karatsubaMul 32 (polyAdd a1 a0) (polyAdd b1 b0)
  let p1 := polyAdd (polyAdd pm p2) p0
  polyAdd (polyShift 128 p2) (polyAdd (polyShift 64 p1) p0)

/-- **(4d) 2-Level Nested Karatsuba (`gf128_mul_rev` + `clmul64`) Exact Equivalence**. -/
theorem nestedKaratsuba128_eq_polyMul (P Q : GF2Poly) :
    nestedKaratsuba128 P Q = polyMul P Q := by
  unfold nestedKaratsuba128
  dsimp only
  simp only [karatsubaMul_eq_polyMul]
  exact karatsubaMul_eq_polyMul 64 P Q

/-- NIST SP 800-38D GHASH reduction polynomial low part: `R(X) = X^7 + X^2 + X + 1`
    (bit-reversed `fold32(w) = w ⊕ (w << 1) ⊕ (w << 2) ⊕ (w << 7)` in `aes_gcm_fast.zed`). -/
def ghashLowPoly : GF2Poly :=
  polyAdd (polyShift 7 polyOne)
    (polyAdd (polyShift 2 polyOne) (polyAdd (polyShift 1 polyOne) polyOne))

/-- NIST SP 800-38D GHASH irreducible polynomial: `G(X) = X^128 + X^7 + X^2 + X + 1`. -/
def ghashPoly : GF2Poly := polyAdd (polyShift 128 polyOne) ghashLowPoly

/-- **(4e) GHASH `fold32` Modular Reduction Congruence**:
    Replacing `X^128 * W` with `ghashLowPoly * W` preserves congruence modulo `ghashPoly`:
    `X^128 * W + ghashLowPoly * W = ghashPoly * W`. -/
theorem ghash_fold_congruence (W : GF2Poly) :
    polyAdd (polyShift 128 W) (polyMul ghashLowPoly W) = polyMul ghashPoly W := by
  unfold ghashPoly
  rw [polyMul_add_left, polyMul_shift_left, polyMul_one_left]

/-- **(4f) Negative Counterexample**: Omitting the Karatsuba cross-term cancellation
    `+ A1*B1 + A0*B0` breaks polynomial equality on `A1 = 1, A0 = 0, B1 = 1, B0 = 0` at degree 1. -/
theorem counterexample_missing_karatsuba_cancel_fails :
    let A1 := polyOne
    let A0 := polyZero
    let B1 := polyOne
    let B0 := polyZero
    let lhs := polyMul (polyAdd (polyShift 1 A1) A0) (polyAdd (polyShift 1 B1) B0)
    let brokenRhs :=
      polyAdd (polyShift 2 (polyMul A1 B1))
        (polyAdd (polyShift 1 (polyMul (polyAdd A1 A0) (polyAdd B1 B0))) (polyMul A0 B0))
    lhs 1 ≠ brokenRhs 1 := by
  decide

end ZedVerify.AesBitsliceGhashConstantTimeSound

#print axioms ZedVerify.AesBitsliceGhashConstantTimeSound.xtime_xor
#print axioms ZedVerify.AesBitsliceGhashConstantTimeSound.gf256Mul_add_left
#print axioms ZedVerify.AesBitsliceGhashConstantTimeSound.gf256Mul_add_right
#print axioms ZedVerify.AesBitsliceGhashConstantTimeSound.gf256Mul_comm
#print axioms ZedVerify.AesBitsliceGhashConstantTimeSound.gf256Mul_assoc
#print axioms ZedVerify.AesBitsliceGhashConstantTimeSound.gf256Mul_inv_unique
#print axioms ZedVerify.AesBitsliceGhashConstantTimeSound.gf256Sq_add
#print axioms ZedVerify.AesBitsliceGhashConstantTimeSound.gf256Sq_mul
#print axioms ZedVerify.AesBitsliceGhashConstantTimeSound.frobenius8_id
#print axioms ZedVerify.AesBitsliceGhashConstantTimeSound.gf256Mul_sq_inv
#print axioms ZedVerify.AesBitsliceGhashConstantTimeSound.towerInvByte_spec
#print axioms ZedVerify.AesBitsliceGhashConstantTimeSound.gf256Inv_laws
#print axioms ZedVerify.AesBitsliceGhashConstantTimeSound.directSbox_bijection
#print axioms ZedVerify.AesBitsliceGhashConstantTimeSound.bitsliced_sbox_eq_direct
#print axioms ZedVerify.AesBitsliceGhashConstantTimeSound.fips197_sbox_known_vectors
#print axioms ZedVerify.AesBitsliceGhashConstantTimeSound.bs8Vec_sbox_lane_equiv
#print axioms ZedVerify.AesBitsliceGhashConstantTimeSound.straightLineBitwise_zero_memTrace
#print axioms ZedVerify.AesBitsliceGhashConstantTimeSound.counterexample_table_sbox_leaks_secret
#print axioms ZedVerify.AesBitsliceGhashConstantTimeSound.karatsuba_split_identity_general
#print axioms ZedVerify.AesBitsliceGhashConstantTimeSound.karatsuba_split_identity_X
#print axioms ZedVerify.AesBitsliceGhashConstantTimeSound.karatsubaMul_eq_polyMul
#print axioms ZedVerify.AesBitsliceGhashConstantTimeSound.nestedKaratsuba128_eq_polyMul
#print axioms ZedVerify.AesBitsliceGhashConstantTimeSound.ghash_fold_congruence
#print axioms ZedVerify.AesBitsliceGhashConstantTimeSound.counterexample_missing_karatsuba_cancel_fails
