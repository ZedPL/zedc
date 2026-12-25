/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Exact Barrett & Montgomery Modular Reduction for ML-DSA/Dilithium Prime q = 8380417
  and Arbitrary Odd Moduli Without Overflow
  (`zed/backend/x64_full/fast_rem_bounds.zed`,
   `zed/backend/mop_verify/cryptosafe_doit.zed`,
   `zed/backend/wasm_full/corpus_fft.zed`)
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/DilithiumMontgomeryFastRemSound.lean

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  pure kernel-checked formal proofs covering:

    Part 1 — Machine Arithmetic (`Word32`/`Word64`/`Word128`), Overflow-Free Bounds,
             Modular Congruence Algebra, Centered Representatives & Branchless Fixups
    Part 2 — General Arbitrary-Odd-Modulus Montgomery Reduction (Unsigned & Signed, Width `W`),
             Montgomery Domain Homomorphism & Constructive Hensel-Lifting Inverse
    Part 3 — General Arbitrary-Modulus Barrett Reduction (Unsigned, Centered Signed & `umulhi64`)
    Part 4 — ML-DSA / FIPS 204 / Dilithium Concrete Prime `q = 8380417 = 2^23 - 2^13 + 1`:
             `montgomery_reduce`, `reduce32`, `caddq`, `freeze`, Single-Mul & `umulhi64` Barrett
    Part 5 — Bit-Exact `BitVec 32` / `BitVec 64` Hardware Lowering & Branchless Constant-Time Ops
    Part 6 — ML-DSA / Dilithium NTT Butterflies (Cooley-Tukey & Gentleman-Sande) and
             8-Layer Overflow-Free Coefficient Growth Invariant
    Part 7 — Compiler IR Operational Semantics & `@cryptosafe` / DOIT Constant-Time Lowering Pass
    Part 8 — Constructive Negative-Control Counterexample Theorems (`¬ ...`)
    Part 9 — Concrete Odd-Modulus Instantiations (`q = 8380417`, `3329`, `998244353`, `1000000007`)
             & Kernel-Checked Executable Witnesses (`decide`)
    Part 10 — Zero-Trust Kernel Verification Audit (`#guard_msgs` + `#print axioms`)

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/DilithiumMontgomeryFastRemSound.lean
-/

namespace ZedVerify.DilithiumMontgomeryFastRemSound

/-! ============================================================================
    Part 1: Machine Arithmetic (`Word32`/`Word64`/`Word128`), Overflow-Free Bounds,
            Modular Congruence Algebra, Centered Representatives & Branchless Fixups
    ============================================================================ -/

/-- Exact 32-bit two's-complement machine word. -/
abbrev Word32 := BitVec 32

/-- Exact 64-bit two's-complement machine word. -/
abbrev Word64 := BitVec 64

/-- Exact 128-bit two's-complement machine word (intermediate wide products). -/
abbrev Word128 := BitVec 128

/-- Signed and unsigned machine-width constants. -/
def U32_MOD_NAT : Nat := 4294967296                  -- 2^32
def I32_HALF_NAT : Nat := 2147483648                 -- 2^31
def I32_MAX_NAT : Nat := 2147483647                  -- 2^31 - 1
def U64_MOD_NAT : Nat := 18446744073709551616        -- 2^64
def I64_HALF_NAT : Nat := 9223372036854775808        -- 2^63
def I64_MAX_NAT : Nat := 9223372036854775807         -- 2^63 - 1

def I32_MIN_INT : Int := -2147483648                 -- -2^31
def I32_MAX_INT : Int := 2147483647                  -- 2^31 - 1
def U32_MOD_INT : Int := 4294967296                  -- 2^32
def I64_MIN_INT : Int := -9223372036854775808        -- -2^63
def I64_MAX_INT : Int := 9223372036854775807         -- 2^63 - 1
def U64_MOD_INT : Int := 18446744073709551616        -- 2^64

/-- Predicate: integer `x` fits in signed 32-bit two's complement `[-2^31, 2^31 - 1]`. -/
def FitsI32 (x : Int) : Prop := I32_MIN_INT ≤ x ∧ x ≤ I32_MAX_INT

/-- Predicate: integer `x` fits in signed 64-bit two's complement `[-2^63, 2^63 - 1]`. -/
def FitsI64 (x : Int) : Prop := I64_MIN_INT ≤ x ∧ x ≤ I64_MAX_INT

/-- Predicate: natural number `n` fits in unsigned 32-bit word `[0, 2^32 - 1]`. -/
def FitsU32 (n : Nat) : Prop := n < U32_MOD_NAT

/-- Predicate: natural number `n` fits in unsigned 64-bit word `[0, 2^64 - 1]`. -/
def FitsU64 (n : Nat) : Prop := n < U64_MOD_NAT

/-- Sign-extend a 32-bit machine word to 64 bits. -/
def sext32to64 (x : Word32) : Word64 := BitVec.signExtend 64 x

/-- Zero-extend a 32-bit machine word to 64 bits. -/
def zext32to64 (x : Word32) : Word64 := BitVec.zeroExtend 64 x

/-- Truncate a 64-bit machine word to its low 32 bits. -/
def trunc64to32 (x : Word64) : Word32 := BitVec.truncate 32 x

/-- Unsigned 64x64 -> high 64 bits (`mul` / `umulhi64`). -/
def umulhi64 (a b : Word64) : Word64 :=
  BitVec.ofNat 64 ((a.toNat * b.toNat) / U64_MOD_NAT)

/-- Signed 64x64 -> high 64 bits (`imul` / `smulhi64`). -/
def smulhi64 (a b : Word64) : Word64 :=
  BitVec.ofInt 64 ((a.toInt * b.toInt) / U64_MOD_INT)

/-- Signed arithmetic right shift on 32-bit words. -/
def sar32 (x : Word32) (k : Nat) : Word32 := x.sshiftRight k

/-- Signed arithmetic right shift on 64-bit words. -/
def sar64 (x : Word64) (k : Nat) : Word64 := x.sshiftRight k

/-- Signed modular wrap into `[-2^(W-1), 2^(W-1))` for any width `W ≥ 1`. -/
def swrap (W : Nat) (x : Int) : Int :=
  let R : Int := (2 ^ W : Nat)
  let H : Int := (2 ^ (W - 1) : Nat)
  let r := x % R
  if r < H then r else r - R

/-- Signed 32-bit wrap into `[-2^31, 2^31)`. -/
def swrap32 (x : Int) : Int := swrap 32 x

/-- Signed 64-bit wrap into `[-2^63, 2^63)`. -/
def swrap64 (x : Int) : Int := swrap 64 x

/-- Signed 32-bit `BitVec.ofInt` exactness when `FitsI32 x`. -/
theorem bv32_toInt_ofInt_exact {x : Int} (hx : FitsI32 x) :
    (BitVec.ofInt 32 x).toInt = x := by
  rw [BitVec.toInt_ofInt]
  unfold FitsI32 I32_MIN_INT I32_MAX_INT at hx
  rw [Int.bmod_eq_of_le] <;> omega

/-- Signed 64-bit `BitVec.ofInt` exactness when `FitsI64 x`. -/
theorem bv64_toInt_ofInt_exact {x : Int} (hx : FitsI64 x) :
    (BitVec.ofInt 64 x).toInt = x := by
  rw [BitVec.toInt_ofInt]
  unfold FitsI64 I64_MIN_INT I64_MAX_INT at hx
  rw [Int.bmod_eq_of_le] <;> omega

/-- Unsigned 32-bit `BitVec.ofNat` exactness when `FitsU32 n`. -/
theorem bv32_toNat_ofNat_exact {n : Nat} (hn : FitsU32 n) :
    (BitVec.ofNat 32 n).toNat = n := by
  unfold FitsU32 U32_MOD_NAT at hn
  simp [BitVec.toNat_ofNat]
  exact hn

/-- Unsigned 64-bit `BitVec.ofNat` exactness when `FitsU64 n`. -/
theorem bv64_toNat_ofNat_exact {n : Nat} (hn : FitsU64 n) :
    (BitVec.ofNat 64 n).toNat = n := by
  unfold FitsU64 U64_MOD_NAT at hn
  simp [BitVec.toNat_ofNat]
  exact hn

/-- Every `Word32.toInt` satisfies `FitsI32`. -/
theorem word32_toInt_fits (x : Word32) : FitsI32 x.toInt := by
  have h1 := x.le_toInt
  have h2 := x.toInt_lt
  unfold FitsI32 I32_MIN_INT I32_MAX_INT
  omega

/-- Every `Word64.toInt` satisfies `FitsI64`. -/
theorem word64_toInt_fits (x : Word64) : FitsI64 x.toInt := by
  have h1 := x.le_toInt
  have h2 := x.toInt_lt
  unfold FitsI64 I64_MIN_INT I64_MAX_INT
  omega

/-- `sext32to64` preserves exact signed integer value. -/
theorem sext32to64_toInt (x : Word32) : (sext32to64 x).toInt = x.toInt := by
  unfold sext32to64
  rw [BitVec.toInt_signExtend]
  have hmin : min 64 32 = 32 := by decide
  rw [hmin]
  have h1 := x.le_toInt
  have h2 := x.toInt_lt
  rw [Int.bmod_eq_of_le] <;> omega

/-- `zext32to64` preserves exact unsigned natural value. -/
theorem zext32to64_toNat (x : Word32) : (zext32to64 x).toNat = x.toNat := by
  unfold zext32to64
  rw [BitVec.zeroExtend, BitVec.toNat_setWidth]
  have hlt : x.toNat < 2 ^ 64 := Nat.lt_trans x.isLt (by decide)
  exact Nat.mod_eq_of_lt hlt

/-- `swrap W x` lies in `[-2^(W-1), 2^(W-1))` for all `W ≥ 1`. -/
theorem swrap_bounds {W : Nat} (hW : 1 ≤ W) (x : Int) :
    -((2 ^ (W - 1) : Nat) : Int) ≤ swrap W x ∧ swrap W x < ((2 ^ (W - 1) : Nat) : Int) := by
  unfold swrap
  have hpow : (2 ^ W : Nat) = 2 * (2 ^ (W - 1) : Nat) := by
    cases W with
    | zero => omega
    | succ k => simp [Nat.pow_succ, Nat.mul_comm]
  have hRposN : 0 < 2 ^ W := Nat.two_pow_pos W
  have hRpos : (0 : Int) < ((2 ^ W : Nat) : Int) := by omega
  have hmod_nonneg : 0 ≤ x % ((2 ^ W : Nat) : Int) := Int.emod_nonneg x (by omega)
  have hmod_lt : x % ((2 ^ W : Nat) : Int) < ((2 ^ W : Nat) : Int) := Int.emod_lt_of_pos x hRpos
  dsimp only
  split <;> omega

/-- `swrap W x` is congruent to `x` modulo `2^W`. -/
theorem swrap_mod_eq {W : Nat} (x : Int) :
    swrap W x % ((2 ^ W : Nat) : Int) = x % ((2 ^ W : Nat) : Int) := by
  unfold swrap
  dsimp only
  split
  · exact Int.emod_emod _ _
  · rw [Int.sub_emod, Int.emod_self, Int.sub_zero, Int.emod_emod, Int.emod_emod]

/-- `swrap W x = x` whenever `x` is already in `[-2^(W-1), 2^(W-1))`. -/
theorem swrap_eq_self {W : Nat} (hW : 1 ≤ W) {x : Int}
    (hlo : -((2 ^ (W - 1) : Nat) : Int) ≤ x) (hhi : x < ((2 ^ (W - 1) : Nat) : Int)) :
    swrap W x = x := by
  unfold swrap
  have hpow : (2 ^ W : Nat) = 2 * (2 ^ (W - 1) : Nat) := by
    cases W with
    | zero => omega
    | succ k => simp [Nat.pow_succ, Nat.mul_comm]
  dsimp only
  by_cases hx : 0 ≤ x
  · have hmod : x % ((2 ^ W : Nat) : Int) = x := Int.emod_eq_of_lt hx (by omega)
    rw [hmod]
    split <;> omega
  · have hmod : x % ((2 ^ W : Nat) : Int) = x + ((2 ^ W : Nat) : Int) := by
      have h1 : (x + ((2 ^ W : Nat) : Int)) % ((2 ^ W : Nat) : Int) = x % ((2 ^ W : Nat) : Int) := by
        rw [Int.add_emod, Int.emod_self, Int.add_zero, Int.emod_emod]
      rw [← h1]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    rw [hmod]
    split <;> omega

/-- `trunc64to32 (BitVec.ofInt 64 x)` has signed value equal to `swrap32 x`. -/
theorem trunc64to32_ofInt_toInt (x : Int) :
    (trunc64to32 (BitVec.ofInt 64 x)).toInt = swrap32 x := by
  unfold trunc64to32 swrap32 swrap
  rw [BitVec.truncate, BitVec.toInt_setWidth]
  have hnat : ((BitVec.ofInt 64 x).toNat : Int) = x % ((2 ^ 64 : Nat) : Int) := by
    rw [BitVec.toNat_ofInt]
    exact Int.toNat_of_nonneg (Int.emod_nonneg x (by decide))
  rw [hnat, Int.bmod_def]
  have hdiv : ((2 ^ 32 : Nat) : Int) ∣ ((2 ^ 64 : Nat) : Int) := ⟨(2 ^ 32 : Nat), by decide⟩
  have hmod_eq : (x % ((2 ^ 64 : Nat) : Int)) % ((2 ^ 32 : Nat) : Int) = x % ((2 ^ 32 : Nat) : Int) :=
    Int.emod_emod_of_dvd x hdiv
  rw [hmod_eq]
  dsimp only
  have h1 : ((2 ^ 32 : Nat) : Int) = 4294967296 := by decide
  have h2 : ((2 ^ (32 - 1) : Nat) : Int) = 2147483648 := by decide
  have h3 : (((2 ^ 32 : Nat) + 1) / 2 : Nat) = 2147483648 := by decide
  omega

/-- Signed arithmetic right shift by `k` on 32-bit word equals Euclidean floor division by `2^k`. -/
theorem sar32_toInt_eq_ediv (x : Word32) (k : Nat) :
    (sar32 x k).toInt = x.toInt / ((2 ^ k : Nat) : Int) := by
  unfold sar32
  rw [BitVec.toInt_sshiftRight]
  rw [Int.shiftRight_eq_div_pow]

/-- Signed arithmetic right shift by `k` on 64-bit word equals Euclidean floor division by `2^k`. -/
theorem sar64_toInt_eq_ediv (x : Word64) (k : Nat) :
    (sar64 x k).toInt = x.toInt / ((2 ^ k : Nat) : Int) := by
  unfold sar64
  rw [BitVec.toInt_sshiftRight]
  rw [Int.shiftRight_eq_div_pow]

/-- Signed 64-bit addition is exact when the mathematical sum fits in `i64`. -/
theorem word64_add_toInt_exact (a b : Word64) (h : FitsI64 (a.toInt + b.toInt)) :
    (a + b).toInt = a.toInt + b.toInt := by
  rw [BitVec.toInt_add]
  unfold FitsI64 I64_MIN_INT I64_MAX_INT at h
  rw [Int.bmod_eq_of_le] <;> omega

/-- Signed 64-bit subtraction is exact when the mathematical difference fits in `i64`. -/
theorem word64_sub_toInt_exact (a b : Word64) (h : FitsI64 (a.toInt - b.toInt)) :
    (a - b).toInt = a.toInt - b.toInt := by
  rw [BitVec.toInt_sub]
  unfold FitsI64 I64_MIN_INT I64_MAX_INT at h
  rw [Int.bmod_eq_of_le] <;> omega

/-- Signed 64-bit multiplication is exact when the mathematical product fits in `i64`. -/
theorem word64_mul_toInt_exact (a b : Word64) (h : FitsI64 (a.toInt * b.toInt)) :
    (a * b).toInt = a.toInt * b.toInt := by
  rw [BitVec.toInt_mul]
  unfold FitsI64 I64_MIN_INT I64_MAX_INT at h
  rw [Int.bmod_eq_of_le] <;> omega

/-- Signed 32-bit addition is exact when the mathematical sum fits in `i32`. -/
theorem word32_add_toInt_exact (a b : Word32) (h : FitsI32 (a.toInt + b.toInt)) :
    (a + b).toInt = a.toInt + b.toInt := by
  rw [BitVec.toInt_add]
  unfold FitsI32 I32_MIN_INT I32_MAX_INT at h
  rw [Int.bmod_eq_of_le] <;> omega

/-- Signed 32-bit subtraction is exact when the mathematical difference fits in `i32`. -/
theorem word32_sub_toInt_exact (a b : Word32) (h : FitsI32 (a.toInt - b.toInt)) :
    (a - b).toInt = a.toInt - b.toInt := by
  rw [BitVec.toInt_sub]
  unfold FitsI32 I32_MIN_INT I32_MAX_INT at h
  rw [Int.bmod_eq_of_le] <;> omega

/-- Signed 32-bit multiplication is exact when the mathematical product fits in `i32`. -/
theorem word32_mul_toInt_exact (a b : Word32) (h : FitsI32 (a.toInt * b.toInt)) :
    (a * b).toInt = a.toInt * b.toInt := by
  rw [BitVec.toInt_mul]
  unfold FitsI32 I32_MIN_INT I32_MAX_INT at h
  rw [Int.bmod_eq_of_le] <;> omega

/-- Signed 32x32 -> 64 widening multiplication NEVER overflows `i64` for ANY `Word32` inputs! -/
theorem word32_widen_mul_fits_i64 (a b : Word32) :
    FitsI64 (a.toInt * b.toInt) := by
  have ha := word32_toInt_fits a
  have hb := word32_toInt_fits b
  unfold FitsI32 I32_MIN_INT I32_MAX_INT at ha hb
  unfold FitsI64 I64_MIN_INT I64_MAX_INT
  have h1 : a.toInt.natAbs ≤ 2147483648 := by omega
  have h2 : b.toInt.natAbs ≤ 2147483648 := by omega
  have h3 : (a.toInt * b.toInt).natAbs = a.toInt.natAbs * b.toInt.natAbs := Int.natAbs_mul _ _
  have h4 : a.toInt.natAbs * b.toInt.natAbs ≤ 2147483648 * 2147483648 := Nat.mul_le_mul h1 h2
  omega

/-! ### Modular Congruence Algebra (`ModEq`) -/

/-- Integer congruence modulo `q`: `a ≡ b (mod q)`. -/
def ModEq (q a b : Int) : Prop := a % q = b % q

theorem ModEq.refl (q a : Int) : ModEq q a a := rfl

theorem ModEq.symm {q a b : Int} (h : ModEq q a b) : ModEq q b a := Eq.symm h

theorem ModEq.trans {q a b c : Int} (h1 : ModEq q a b) (h2 : ModEq q b c) : ModEq q a c :=
  Eq.trans h1 h2

/-- Fundamental divisibility characterization: `a ≡ b (mod q) ↔ q ∣ (a - b)`. -/
theorem modEq_iff_dvd {q a b : Int} : ModEq q a b ↔ q ∣ (a - b) := by
  unfold ModEq
  constructor
  · intro h
    have hsub : (a - b) % q = 0 := by
      rw [Int.sub_emod, h, Int.sub_self, Int.zero_emod]
    exact Int.dvd_of_emod_eq_zero hsub
  · rintro ⟨k, hk⟩
    have ha : a = b + q * k := by omega
    rw [ha, Int.add_mul_emod_self_left]

theorem ModEq.add {q a b c d : Int} (h1 : ModEq q a b) (h2 : ModEq q c d) :
    ModEq q (a + c) (b + d) := by
  unfold ModEq at *
  rw [Int.add_emod, h1, h2, ← Int.add_emod]

theorem ModEq.sub {q a b c d : Int} (h1 : ModEq q a b) (h2 : ModEq q c d) :
    ModEq q (a - c) (b - d) := by
  unfold ModEq at *
  rw [Int.sub_emod, h1, h2, ← Int.sub_emod]

theorem ModEq.mul {q a b c d : Int} (h1 : ModEq q a b) (h2 : ModEq q c d) :
    ModEq q (a * c) (b * d) := by
  unfold ModEq at *
  rw [Int.mul_emod, h1, h2, ← Int.mul_emod]

theorem ModEq.neg {q a b : Int} (h : ModEq q a b) : ModEq q (-a) (-b) := by
  have := ModEq.sub (ModEq.refl q 0) h
  simpa using this

theorem modEq_add_mul_right (q a k : Int) : ModEq q (a + k * q) a := by
  unfold ModEq
  rw [Int.add_mul_emod_self_right]

theorem modEq_sub_mul_right (q a k : Int) : ModEq q (a - k * q) a := by
  unfold ModEq
  have h : a - k * q = a + (-k) * q := by rw [Int.neg_mul]; omega
  rw [h, Int.add_mul_emod_self_right]

/-- Cancellation of a factor coprime to `q` (witnessed by a modular inverse `inv`). -/
theorem modEq_cancel_unit {q u inv a b : Int} (hinv : ModEq q (u * inv) 1)
    (h : ModEq q (a * u) (b * u)) : ModEq q a b := by
  have h1 : ModEq q ((a * u) * inv) ((b * u) * inv) := ModEq.mul h (ModEq.refl q inv)
  have ha : (a * u) * inv = a * (u * inv) := Int.mul_assoc a u inv
  have hb : (b * u) * inv = b * (u * inv) := Int.mul_assoc b u inv
  rw [ha, hb] at h1
  have h2 : ModEq q (a * (u * inv)) (a * 1) := ModEq.mul (ModEq.refl q a) hinv
  have h3 : ModEq q (b * (u * inv)) (b * 1) := ModEq.mul (ModEq.refl q b) hinv
  have h4 : ModEq q (a * 1) (b * 1) := (h2.symm.trans h1).trans h3
  simpa [Int.mul_one] using h4

/-- Branchless constant-time conditional addition of `q` when `a < 0`: `caddq(a, q)`. -/
def caddqMath (a q : Int) : Int :=
  if a < 0 then a + q else a

/-- Branchless constant-time conditional subtraction of `q` when `a ≥ q`: `csubq(a, q)`. -/
def csubqMath (a q : Int) : Int :=
  if a ≥ q then a - q else a

/-- `caddqMath` maps `[-q, q)` into canonical `[0, q)` while preserving congruence mod `q`. -/
theorem caddqMath_sound {a q : Int} (hlo : -q ≤ a) (hhi : a < q) :
    0 ≤ caddqMath a q ∧ caddqMath a q < q ∧ ModEq q (caddqMath a q) a := by
  unfold caddqMath
  split
  · refine ⟨by omega, by omega, ?_⟩
    simpa [Int.one_mul] using modEq_add_mul_right q a 1
  · exact ⟨by omega, by omega, ModEq.refl q a⟩

/-- `caddqMath` equals exact Euclidean remainder `a % q` on `[-q, q)`. -/
theorem caddqMath_eq_emod {a q : Int} (hlo : -q ≤ a) (hhi : a < q) :
    caddqMath a q = a % q := by
  have ⟨h0, hlt, hmod⟩ := caddqMath_sound hlo hhi
  have hself : caddqMath a q % q = caddqMath a q := Int.emod_eq_of_lt h0 hlt
  rw [← hself]
  exact hmod

/-- `csubqMath` maps `[0, 2q)` into canonical `[0, q)` while preserving congruence mod `q`. -/
theorem csubqMath_sound {a q : Int} (hlo : 0 ≤ a) (hhi : a < 2 * q) :
    0 ≤ csubqMath a q ∧ csubqMath a q < q ∧ ModEq q (csubqMath a q) a := by
  unfold csubqMath
  split
  · refine ⟨by omega, by omega, ?_⟩
    simpa [Int.one_mul] using modEq_sub_mul_right q a 1
  · exact ⟨by omega, by omega, ModEq.refl q a⟩

/-- `csubqMath` equals exact Euclidean remainder `a % q` on `[0, 2q)`. -/
theorem csubqMath_eq_emod {a q : Int} (hlo : 0 ≤ a) (hhi : a < 2 * q) :
    csubqMath a q = a % q := by
  have ⟨h0, hlt, hmod⟩ := csubqMath_sound hlo hhi
  have hself : csubqMath a q % q = csubqMath a q := Int.emod_eq_of_lt h0 hlt
  rw [← hself]
  exact hmod

/-! ============================================================================
    Part 2: General Arbitrary-Odd-Modulus Montgomery Reduction (Unsigned & Signed, Width `W`),
            Montgomery Domain Homomorphism & Constructive Hensel-Lifting Inverse
    ============================================================================ -/

/-- Specification for unsigned Montgomery arithmetic with radix `R = 2^W` and odd modulus `q`. -/
structure UnsignedMontSpec (W q qinvNeg : Nat) : Prop where
  w_pos : 1 ≤ W
  q_gt_one : 1 < q
  q_lt_R : q < 2 ^ W
  q_odd : q % 2 = 1
  qinvNeg_lt_R : qinvNeg < 2 ^ W
  inv_neg_eq : (q * qinvNeg) % (2 ^ W) = 2 ^ W - 1

/-- Unsigned Montgomery reduction (raw, before conditional subtraction):
    `t = (a * qinvNeg) % 2^W`, `u = (a + t * q) / 2^W`. -/
def montReduceURaw (W q qinvNeg a : Nat) : Nat :=
  let R := 2 ^ W
  let t := (a * qinvNeg) % R
  (a + t * q) / R

/-- Canonical unsigned Montgomery reduction with single conditional subtraction. -/
def montReduceU (W q qinvNeg a : Nat) : Nat :=
  let u := montReduceURaw W q qinvNeg a
  if u ≥ q then u - q else u

/-- Key divisibility lemma: `2^W ∣ (a + ((a * qinvNeg) % 2^W) * q)`. -/
theorem montReduceU_exact_div {W q qinvNeg : Nat} (spec : UnsignedMontSpec W q qinvNeg) (a : Nat) :
    (a + ((a * qinvNeg) % (2 ^ W)) * q) % (2 ^ W) = 0 := by
  have hRpos : 0 < 2 ^ W := Nat.two_pow_pos W
  have h1 : (a + ((a * qinvNeg) % (2 ^ W)) * q) % (2 ^ W) = (a + a * (q * qinvNeg)) % (2 ^ W) := by
    rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
    have hcomm : a * qinvNeg * q = a * (q * qinvNeg) := by
      rw [Nat.mul_assoc, Nat.mul_comm qinvNeg q]
    rw [hcomm]
  rw [h1]
  have h2 : (a + a * (q * qinvNeg)) % (2 ^ W) = (a + a * (2 ^ W - 1)) % (2 ^ W) := by
    have hlt : 2 ^ W - 1 < 2 ^ W := by omega
    rw [Nat.add_mod, Nat.mul_mod a (q * qinvNeg), spec.inv_neg_eq,
        ← Nat.mod_eq_of_lt hlt, ← Nat.mul_mod, ← Nat.add_mod, Nat.mod_eq_of_lt hlt]
  rw [h2]
  have h3 : a + a * (2 ^ W - 1) = a * (2 ^ W) := by
    have hsub : 1 + (2 ^ W - 1) = 2 ^ W := by omega
    calc a + a * (2 ^ W - 1) = a * 1 + a * (2 ^ W - 1) := by rw [Nat.mul_one]
      _ = a * (1 + (2 ^ W - 1)) := by rw [← Nat.mul_add]
      _ = a * (2 ^ W) := by rw [hsub]
  rw [h3, Nat.mul_mod_left]

/-- Fundamental unsigned Montgomery identity: `u * 2^W = a + t * q`. -/
theorem montReduceURaw_mul_R {W q qinvNeg : Nat} (spec : UnsignedMontSpec W q qinvNeg) (a : Nat) :
    montReduceURaw W q qinvNeg a * (2 ^ W) = a + ((a * qinvNeg) % (2 ^ W)) * q := by
  unfold montReduceURaw
  dsimp only
  have hdiv := montReduceU_exact_div spec a
  have hdm := Nat.div_add_mod (a + ((a * qinvNeg) % (2 ^ W)) * q) (2 ^ W)
  rw [hdiv, Nat.add_zero, Nat.mul_comm] at hdm
  exact hdm

/-- Unsigned Montgomery congruence: `montReduceURaw(a) * 2^W ≡ a (mod q)`. -/
theorem montReduceURaw_congruent {W q qinvNeg : Nat} (spec : UnsignedMontSpec W q qinvNeg) (a : Nat) :
    (montReduceURaw W q qinvNeg a * (2 ^ W)) % q = a % q := by
  rw [montReduceURaw_mul_R spec a, Nat.add_mul_mod_self_right]

/-- Unsigned Montgomery range bound: for `a < 2^W * q`, `montReduceURaw(a) < 2 * q`. -/
theorem montReduceURaw_lt_two_q {W q qinvNeg : Nat} (spec : UnsignedMontSpec W q qinvNeg)
    {a : Nat} (ha : a < 2 ^ W * q) :
    montReduceURaw W q qinvNeg a < 2 * q := by
  have hRpos : 0 < 2 ^ W := Nat.two_pow_pos W
  have hqpos : 0 < q := by have := spec.q_gt_one; omega
  have ht : (a * qinvNeg) % (2 ^ W) < 2 ^ W := Nat.mod_lt _ hRpos
  have htq : ((a * qinvNeg) % (2 ^ W)) * q < 2 ^ W * q := Nat.mul_lt_mul_of_pos_right ht hqpos
  have hsum : a + ((a * qinvNeg) % (2 ^ W)) * q < (2 * q) * (2 ^ W) := by
    have hcomm : (2 * q) * (2 ^ W) = 2 ^ W * q + 2 ^ W * q := by
      rw [Nat.mul_comm (2 * q), Nat.two_mul, Nat.mul_add]
    omega
  have heq := montReduceURaw_mul_R spec a
  have hlt : montReduceURaw W q qinvNeg a * (2 ^ W) < (2 * q) * (2 ^ W) := by omega
  exact Nat.lt_of_mul_lt_mul_right hlt

/-- Unsigned Montgomery overflow-free intermediate sum bound:
    when `2 * q ≤ 2^W` and `a < 2^W * q`, `a + t * q < 2^(2W)` fits in unsigned `2W`-bit word! -/
theorem montReduceU_no_overflow_2W {W q qinvNeg : Nat} (spec : UnsignedMontSpec W q qinvNeg)
    (hq_half : 2 * q ≤ 2 ^ W) {a : Nat} (ha : a < 2 ^ W * q) :
    a + ((a * qinvNeg) % (2 ^ W)) * q < 2 ^ (2 * W) := by
  have hRpos : 0 < 2 ^ W := Nat.two_pow_pos W
  have hqpos : 0 < q := by have := spec.q_gt_one; omega
  have ht : (a * qinvNeg) % (2 ^ W) < 2 ^ W := Nat.mod_lt _ hRpos
  have htq : ((a * qinvNeg) % (2 ^ W)) * q < 2 ^ W * q := Nat.mul_lt_mul_of_pos_right ht hqpos
  have hpow : 2 ^ (2 * W) = 2 ^ W * 2 ^ W := by
    rw [Nat.two_mul, Nat.pow_add]
  have hbound : 2 ^ W * q + 2 ^ W * q ≤ 2 ^ W * 2 ^ W := by
    have : 2 ^ W * q + 2 ^ W * q = 2 ^ W * (2 * q) := by
      rw [Nat.two_mul, Nat.mul_add]
    rw [this]
    exact Nat.mul_le_mul_left (2 ^ W) hq_half
  omega

/-- Canonical unsigned Montgomery reduction soundness:
    for `a < 2^W * q`, `montReduceU(a) < q` and `montReduceU(a) * 2^W ≡ a (mod q)`. -/
theorem montReduceU_sound {W q qinvNeg : Nat} (spec : UnsignedMontSpec W q qinvNeg)
    {a : Nat} (ha : a < 2 ^ W * q) :
    montReduceU W q qinvNeg a < q ∧
    (montReduceU W q qinvNeg a * (2 ^ W)) % q = a % q := by
  have hlt := montReduceURaw_lt_two_q spec ha
  have hcong := montReduceURaw_congruent spec a
  unfold montReduceU
  dsimp only
  split
  · rename_i hge
    constructor
    · omega
    · have hsub : (montReduceURaw W q qinvNeg a - q) * (2 ^ W) + q * (2 ^ W) =
                  montReduceURaw W q qinvNeg a * (2 ^ W) := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hge]
      have hmod : ((montReduceURaw W q qinvNeg a - q) * (2 ^ W)) % q =
                  ((montReduceURaw W q qinvNeg a - q) * (2 ^ W) + q * (2 ^ W)) % q := by
        rw [Nat.add_mul_mod_self_left]
      rw [hmod, hsub]
      exact hcong
  · exact ⟨by omega, hcong⟩

/-! ### Signed Montgomery Reduction (Seiler 2018 / FIPS 204 / Dilithium Style) -/

/-- Specification for signed Montgomery arithmetic with radix `R = 2^W` (`W ≥ 2`) and odd `q`. -/
structure SignedMontSpec (W : Nat) (q qinvS : Int) : Prop where
  w_ge_two : 2 ≤ W
  q_gt_one : 1 < q
  q_lt_half_R : q < ((2 ^ (W - 1) : Nat) : Int)
  q_odd : q % 2 = 1
  qinvS_lo : -((2 ^ (W - 1) : Nat) : Int) ≤ qinvS
  qinvS_hi : qinvS < ((2 ^ (W - 1) : Nat) : Int)
  inv_eq : (q * qinvS) % ((2 ^ W : Nat) : Int) = 1

/-- Signed Montgomery reduction (exact mathematical model of FIPS 204 `montgomery_reduce`):
    `t = swrap W (a * qinvS)`, `r = (a - t * q) / 2^W`. -/
def montReduceS (W : Nat) (q qinvS a : Int) : Int :=
  let t := swrap W (a * qinvS)
  (a - t * q) / ((2 ^ W : Nat) : Int)

/-- Key signed divisibility lemma: `2^W ∣ (a - swrap W (a * qinvS) * q)`. -/
theorem montReduceS_exact_div {W : Nat} {q qinvS : Int} (spec : SignedMontSpec W q qinvS) (a : Int) :
    (a - swrap W (a * qinvS) * q) % ((2 ^ W : Nat) : Int) = 0 := by
  have h1 : (a - swrap W (a * qinvS) * q) % ((2 ^ W : Nat) : Int) =
            (a - (a * qinvS) * q) % ((2 ^ W : Nat) : Int) := by
    rw [Int.sub_emod, Int.mul_emod (swrap W (a * qinvS)), swrap_mod_eq, ← Int.mul_emod, ← Int.sub_emod]
  rw [h1]
  have h2 : (a - (a * qinvS) * q) % ((2 ^ W : Nat) : Int) =
            (a - a * (q * qinvS)) % ((2 ^ W : Nat) : Int) := by
    have hassoc : (a * qinvS) * q = a * (q * qinvS) := by
      rw [Int.mul_assoc, Int.mul_comm qinvS q]
    rw [hassoc]
  rw [h2]
  rw [Int.sub_emod, Int.mul_emod a (q * qinvS), spec.inv_eq, Int.mul_one, Int.emod_emod,
      Int.sub_self, Int.zero_emod]

/-- Fundamental signed Montgomery identity: `montReduceS(a) * 2^W = a - t * q`. -/
theorem montReduceS_mul_R {W : Nat} {q qinvS : Int} (spec : SignedMontSpec W q qinvS) (a : Int) :
    montReduceS W q qinvS a * ((2 ^ W : Nat) : Int) = a - swrap W (a * qinvS) * q := by
  unfold montReduceS
  dsimp only
  have hdiv := montReduceS_exact_div spec a
  have hdm := Int.emod_add_mul_ediv (a - swrap W (a * qinvS) * q) ((2 ^ W : Nat) : Int)
  rw [hdiv, Int.zero_add, Int.mul_comm] at hdm
  exact hdm

/-- Signed Montgomery congruence: `montReduceS(a) * 2^W ≡ a (mod q)`. -/
theorem montReduceS_congruent {W : Nat} {q qinvS : Int} (spec : SignedMontSpec W q qinvS) (a : Int) :
    ModEq q (montReduceS W q qinvS a * ((2 ^ W : Nat) : Int)) a := by
  rw [montReduceS_mul_R spec a]
  exact modEq_sub_mul_right q a (swrap W (a * qinvS))

/-- Tight signed Montgomery output range:
    for `-2^(W-1) * q ≤ a < 2^(W-1) * q`, we have `-q < montReduceS(a) < q`! -/
theorem montReduceS_bounds {W : Nat} {q qinvS : Int} (spec : SignedMontSpec W q qinvS)
    {a : Int}
    (hlo : -((2 ^ (W - 1) : Nat) : Int) * q ≤ a)
    (hhi : a < ((2 ^ (W - 1) : Nat) : Int) * q) :
    -q < montReduceS W q qinvS a ∧ montReduceS W q qinvS a < q := by
  have hW1 : 1 ≤ W := by have := spec.w_ge_two; omega
  have ht := swrap_bounds hW1 (a * qinvS)
  have hpow : (2 ^ W : Nat) = 2 * (2 ^ (W - 1) : Nat) := by
    cases W with
    | zero => omega
    | succ k => simp [Nat.pow_succ, Nat.mul_comm]
  have hR_eq : ((2 ^ W : Nat) : Int) = 2 * ((2 ^ (W - 1) : Nat) : Int) := by
    exact_mod_cast hpow
  have hRposN : 0 < 2 ^ W := Nat.two_pow_pos W
  have hqpos : 0 < q := by have := spec.q_gt_one; omega
  have htq_lo : -((2 ^ (W - 1) : Nat) : Int) * q ≤ swrap W (a * qinvS) * q :=
    Int.mul_le_mul_of_nonneg_right ht.1 (by omega)
  have htq_hi : swrap W (a * qinvS) * q < ((2 ^ (W - 1) : Nat) : Int) * q :=
    Int.mul_lt_mul_of_pos_right ht.2 hqpos
  have heq := montReduceS_mul_R spec a
  have h_gt : -q * ((2 ^ W : Nat) : Int) < montReduceS W q qinvS a * ((2 ^ W : Nat) : Int) := by
    have h1 : -q * ((2 ^ W : Nat) : Int) =
              -((2 ^ (W - 1) : Nat) : Int) * q - ((2 ^ (W - 1) : Nat) : Int) * q := by
      rw [hR_eq, Int.neg_mul, Int.neg_mul]
      have hcomm : q * (2 * ((2 ^ (W - 1) : Nat) : Int)) = 2 * (((2 ^ (W - 1) : Nat) : Int) * q) := by
        rw [Int.mul_comm q, Int.mul_assoc, Int.mul_comm ((2 ^ (W - 1) : Nat) : Int) q]
      omega
    omega
  have h_lt : montReduceS W q qinvS a * ((2 ^ W : Nat) : Int) < q * ((2 ^ W : Nat) : Int) := by
    have h1 : q * ((2 ^ W : Nat) : Int) =
              ((2 ^ (W - 1) : Nat) : Int) * q + ((2 ^ (W - 1) : Nat) : Int) * q := by
      rw [hR_eq]
      have hcomm : q * (2 * ((2 ^ (W - 1) : Nat) : Int)) = 2 * (((2 ^ (W - 1) : Nat) : Int) * q) := by
        rw [Int.mul_comm q, Int.mul_assoc, Int.mul_comm ((2 ^ (W - 1) : Nat) : Int) q]
      omega
    have hneg_lo : -(((2 ^ (W - 1) : Nat) : Int) * q) ≤ swrap W (a * qinvS) * q := by
      rw [← Int.neg_mul]; exact htq_lo
    omega
  constructor
  · by_cases hlt : -q < montReduceS W q qinvS a
    · exact hlt
    · have hge : montReduceS W q qinvS a ≤ -q := by omega
      have := Int.mul_le_mul_of_nonneg_right hge (by omega : (0 : Int) ≤ ((2 ^ W : Nat) : Int))
      omega
  · by_cases hlt : montReduceS W q qinvS a < q
    · exact hlt
    · have hge : q ≤ montReduceS W q qinvS a := by omega
      have := Int.mul_le_mul_of_nonneg_right hge (by omega : (0 : Int) ≤ ((2 ^ W : Nat) : Int))
      omega

/-- Signed Montgomery intermediate difference `a - t * q` NEVER overflows signed `2W`-bit arithmetic
    whenever `q < 2^(W-1)` and `-2^(W-1) * q ≤ a < 2^(W-1) * q`! -/
theorem montReduceS_no_overflow_2W {W : Nat} {q qinvS : Int} (spec : SignedMontSpec W q qinvS)
    {a : Int}
    (hlo : -((2 ^ (W - 1) : Nat) : Int) * q ≤ a)
    (hhi : a < ((2 ^ (W - 1) : Nat) : Int) * q) :
    -((2 ^ (2 * W - 1) : Nat) : Int) < a - swrap W (a * qinvS) * q ∧
    a - swrap W (a * qinvS) * q < ((2 ^ (2 * W - 1) : Nat) : Int) := by
  have hb := montReduceS_bounds spec hlo hhi
  have heq := montReduceS_mul_R spec a
  have hRposN : 0 < 2 ^ W := Nat.two_pow_pos W
  have hRpos : (0 : Int) < ((2 ^ W : Nat) : Int) := by omega
  have hpow : (2 ^ (2 * W - 1) : Nat) = (2 ^ (W - 1) : Nat) * (2 ^ W : Nat) := by
    have hW := spec.w_ge_two
    have hexp : 2 * W - 1 = (W - 1) + W := by omega
    rw [hexp, Nat.pow_add]
  have hH : ((2 ^ (2 * W - 1) : Nat) : Int) = ((2 ^ (W - 1) : Nat) : Int) * ((2 ^ W : Nat) : Int) := by
    exact_mod_cast hpow
  have hqR : q * ((2 ^ W : Nat) : Int) < ((2 ^ (W - 1) : Nat) : Int) * ((2 ^ W : Nat) : Int) :=
    Int.mul_lt_mul_of_pos_right spec.q_lt_half_R hRpos
  have hr_lo : -q * ((2 ^ W : Nat) : Int) < montReduceS W q qinvS a * ((2 ^ W : Nat) : Int) :=
    Int.mul_lt_mul_of_pos_right hb.1 hRpos
  have hr_hi : montReduceS W q qinvS a * ((2 ^ W : Nat) : Int) < q * ((2 ^ W : Nat) : Int) :=
    Int.mul_lt_mul_of_pos_right hb.2 hRpos
  have hneg : -(((2 ^ (W - 1) : Nat) : Int) * ((2 ^ W : Nat) : Int)) < -q * ((2 ^ W : Nat) : Int) := by
    rw [Int.neg_mul]
    omega
  rw [← heq, hH]
  omega

/-! ### Montgomery Domain Homomorphism (`toMont`, `fromMont`, `montMul`) -/

/-- Signed Montgomery multiplication: `montMulS(x, y) = montReduceS(x * y)`. -/
def montMulS (W : Nat) (q qinvS x y : Int) : Int :=
  montReduceS W q qinvS (x * y)

/-- Convert standard residue `x` into Montgomery form: `toMontS(x) = montMulS(x, R^2 mod q)`. -/
def toMontS (W : Nat) (q qinvS x : Int) : Int :=
  let R : Int := ((2 ^ W : Nat) : Int)
  montMulS W q qinvS x ((R * R) % q)

/-- Convert Montgomery form `x_m` back to standard residue: `fromMontS(x_m) = montReduceS(x_m)`. -/
def fromMontS (W : Nat) (q qinvS x_m : Int) : Int :=
  montReduceS W q qinvS x_m

/-- `toMontS(x) ≡ x * R (mod q)`. -/
theorem toMontS_congruent {W : Nat} {q qinvS : Int} (spec : SignedMontSpec W q qinvS)
    {rInv : Int} (hrInv : ModEq q (((2 ^ W : Nat) : Int) * rInv) 1) (x : Int) :
    ModEq q (toMontS W q qinvS x) (x * ((2 ^ W : Nat) : Int)) := by
  unfold toMontS montMulS
  dsimp only
  have h1 : ModEq q (montReduceS W q qinvS (x * ((((2 ^ W : Nat) : Int) * ((2 ^ W : Nat) : Int)) % q)) * ((2 ^ W : Nat) : Int))
                    (x * ((((2 ^ W : Nat) : Int) * ((2 ^ W : Nat) : Int)) % q)) :=
    montReduceS_congruent spec _
  have h2 : ModEq q (x * ((((2 ^ W : Nat) : Int) * ((2 ^ W : Nat) : Int)) % q))
                    (x * (((2 ^ W : Nat) : Int) * ((2 ^ W : Nat) : Int))) := by
    apply ModEq.mul (ModEq.refl q x)
    unfold ModEq
    exact Int.emod_emod _ q
  have h3 : ModEq q (montReduceS W q qinvS (x * ((((2 ^ W : Nat) : Int) * ((2 ^ W : Nat) : Int)) % q)) * ((2 ^ W : Nat) : Int))
                    ((x * ((2 ^ W : Nat) : Int)) * ((2 ^ W : Nat) : Int)) := by
    have hassoc : x * (((2 ^ W : Nat) : Int) * ((2 ^ W : Nat) : Int)) =
                  (x * ((2 ^ W : Nat) : Int)) * ((2 ^ W : Nat) : Int) := (Int.mul_assoc _ _ _).symm
    rw [hassoc] at h2
    exact h1.trans h2
  exact modEq_cancel_unit hrInv h3

/-- Round-trip identity: `fromMontS (toMontS x) ≡ x (mod q)`. -/
theorem fromMontS_toMontS_congruent {W : Nat} {q qinvS : Int} (spec : SignedMontSpec W q qinvS)
    {rInv : Int} (hrInv : ModEq q (((2 ^ W : Nat) : Int) * rInv) 1) (x : Int) :
    ModEq q (fromMontS W q qinvS (toMontS W q qinvS x)) x := by
  unfold fromMontS
  have h1 : ModEq q (montReduceS W q qinvS (toMontS W q qinvS x) * ((2 ^ W : Nat) : Int)) (toMontS W q qinvS x) :=
    montReduceS_congruent spec _
  have h2 := toMontS_congruent spec hrInv x
  exact modEq_cancel_unit hrInv (h1.trans h2)

/-- Multiplicative homomorphism: `montMulS (toMontS x) (toMontS y) ≡ toMontS (x * y) (mod q)`. -/
theorem montMulS_homomorphism {W : Nat} {q qinvS : Int} (spec : SignedMontSpec W q qinvS)
    {rInv : Int} (hrInv : ModEq q (((2 ^ W : Nat) : Int) * rInv) 1) (x y : Int) :
    ModEq q (montMulS W q qinvS (toMontS W q qinvS x) (toMontS W q qinvS y))
            (toMontS W q qinvS (x * y)) := by
  have hx := toMontS_congruent spec hrInv x
  have hy := toMontS_congruent spec hrInv y
  have hxy := toMontS_congruent spec hrInv (x * y)
  have h1 : ModEq q (montMulS W q qinvS (toMontS W q qinvS x) (toMontS W q qinvS y) * ((2 ^ W : Nat) : Int))
                    (toMontS W q qinvS x * toMontS W q qinvS y) :=
    montReduceS_congruent spec _
  have h2 : ModEq q (toMontS W q qinvS x * toMontS W q qinvS y)
                    ((x * ((2 ^ W : Nat) : Int)) * (y * ((2 ^ W : Nat) : Int))) :=
    ModEq.mul hx hy
  have h3 : ModEq q ((x * ((2 ^ W : Nat) : Int)) * (y * ((2 ^ W : Nat) : Int)))
                    (((x * y) * ((2 ^ W : Nat) : Int)) * ((2 ^ W : Nat) : Int)) := by
    have heq : (x * ((2 ^ W : Nat) : Int)) * (y * ((2 ^ W : Nat) : Int)) =
               (((x * y) * ((2 ^ W : Nat) : Int)) * ((2 ^ W : Nat) : Int)) := by
      calc (x * ((2 ^ W : Nat) : Int)) * (y * ((2 ^ W : Nat) : Int))
          = x * (((2 ^ W : Nat) : Int) * (y * ((2 ^ W : Nat) : Int))) := Int.mul_assoc _ _ _
        _ = x * ((((2 ^ W : Nat) : Int) * y) * ((2 ^ W : Nat) : Int)) := by rw [Int.mul_assoc]
        _ = x * ((y * ((2 ^ W : Nat) : Int)) * ((2 ^ W : Nat) : Int)) := by rw [Int.mul_comm ((2 ^ W : Nat) : Int) y]
        _ = (x * (y * ((2 ^ W : Nat) : Int))) * ((2 ^ W : Nat) : Int) := by rw [← Int.mul_assoc]
        _ = ((x * y) * ((2 ^ W : Nat) : Int)) * ((2 ^ W : Nat) : Int) := by rw [← Int.mul_assoc]
    rw [heq]
    exact ModEq.refl q _
  have h4 : ModEq q (((x * y) * ((2 ^ W : Nat) : Int)) * ((2 ^ W : Nat) : Int))
                    (toMontS W q qinvS (x * y) * ((2 ^ W : Nat) : Int)) :=
    ModEq.mul hxy.symm (ModEq.refl q _)
  exact modEq_cancel_unit hrInv ((h1.trans h2).trans (h3.trans h4))

/-! ### Constructive Hensel Lifting / Newton-Raphson Inverse Modulo `2^W` -/

/-- Quadratic Hensel lifting theorem: if `q * inv ≡ 1 (mod 2^k)`, then
    `q * (inv * (2 - q * inv)) ≡ 1 (mod 2^(2k))`! -/
theorem hensel_lift_quad {k : Nat} {q inv : Int}
    (h : (q * inv) % ((2 ^ k : Nat) : Int) = 1 % ((2 ^ k : Nat) : Int)) :
    (q * (inv * (2 - q * inv))) % ((2 ^ (2 * k) : Nat) : Int) = 1 % ((2 ^ (2 * k) : Nat) : Int) := by
  have hdvd : ((2 ^ k : Nat) : Int) ∣ (q * inv - 1) := by
    have hsub : (q * inv - 1) % ((2 ^ k : Nat) : Int) = 0 := by
      rw [Int.sub_emod, h, Int.sub_self, Int.zero_emod]
    exact Int.dvd_of_emod_eq_zero hsub
  rcases hdvd with ⟨t, ht⟩
  have hsq : q * (inv * (2 - q * inv)) - 1 = -((q * inv - 1) * (q * inv - 1)) := by
    have h1 : q * (inv * (2 - q * inv)) = (q * inv) * (2 - q * inv) := (Int.mul_assoc q inv _).symm
    rw [h1]
    have h2 : (q * inv) * (2 - q * inv) - 1 = -((q * inv - 1) * (q * inv - 1)) := by
      rw [Int.mul_sub, Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_one, Int.one_mul]
      omega
    exact h2
  have hpow : ((2 ^ (2 * k) : Nat) : Int) = ((2 ^ k : Nat) : Int) * ((2 ^ k : Nat) : Int) := by
    have : 2 ^ (2 * k) = 2 ^ k * 2 ^ k := by rw [Nat.two_mul, Nat.pow_add]
    exact_mod_cast this
  have hdvd2 : ((2 ^ (2 * k) : Nat) : Int) ∣ (q * (inv * (2 - q * inv)) - 1) := by
    refine ⟨-(t * t), ?_⟩
    rw [hsq, ht, hpow]
    have hrearr : (((2 ^ k : Nat) : Int) * t) * (((2 ^ k : Nat) : Int) * t) =
                  (((2 ^ k : Nat) : Int) * ((2 ^ k : Nat) : Int)) * (t * t) := by
      calc (((2 ^ k : Nat) : Int) * t) * (((2 ^ k : Nat) : Int) * t)
          = ((2 ^ k : Nat) : Int) * (t * (((2 ^ k : Nat) : Int) * t)) := Int.mul_assoc _ _ _
        _ = ((2 ^ k : Nat) : Int) * ((t * ((2 ^ k : Nat) : Int)) * t) := by rw [Int.mul_assoc]
        _ = ((2 ^ k : Nat) : Int) * ((((2 ^ k : Nat) : Int) * t) * t) := by rw [Int.mul_comm t]
        _ = ((2 ^ k : Nat) : Int) * (((2 ^ k : Nat) : Int) * (t * t)) := by rw [Int.mul_assoc]
        _ = (((2 ^ k : Nat) : Int) * ((2 ^ k : Nat) : Int)) * (t * t) := (Int.mul_assoc _ _ _).symm
    rw [hrearr, Int.mul_neg]
  exact modEq_iff_dvd.mpr hdvd2

/-- Constructive 5-step Hensel inverse modulo `2^32` for ANY odd integer `q`. -/
def computeModInv32 (q : Int) : Int :=
  let i1 : Int := 1
  let i2 := (i1 * (2 - q * i1)) % (2 ^ 2 : Nat)
  let i4 := (i2 * (2 - q * i2)) % (2 ^ 4 : Nat)
  let i8 := (i4 * (2 - q * i4)) % (2 ^ 8 : Nat)
  let i16 := (i8 * (2 - q * i8)) % (2 ^ 16 : Nat)
  (i16 * (2 - q * i16)) % (2 ^ 32 : Nat)

/-- Constructive 6-step Hensel inverse modulo `2^64` for ANY odd integer `q`. -/
def computeModInv64 (q : Int) : Int :=
  let i32 := computeModInv32 q
  (i32 * (2 - q * i32)) % (2 ^ 64 : Nat)

/-- Helper: reducing `inv` mod `2^k` preserves `q * inv ≡ 1 (mod 2^k)`. -/
theorem mod_lift_step {k : Nat} {q inv : Int}
    (h : (q * inv) % ((2 ^ k : Nat) : Int) = 1 % ((2 ^ k : Nat) : Int)) :
    (q * (inv % ((2 ^ k : Nat) : Int))) % ((2 ^ k : Nat) : Int) = 1 % ((2 ^ k : Nat) : Int) := by
  rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
  exact h

/-- Universal soundness of `computeModInv32`: for EVERY odd integer `q`,
    `(q * computeModInv32 q) % 2^32 = 1`! -/
theorem computeModInv32_sound {q : Int} (hodd : q % 2 = 1) :
    (q * computeModInv32 q) % ((2 ^ 32 : Nat) : Int) = 1 := by
  unfold computeModInv32
  dsimp only
  have h1 : (q * 1) % ((2 ^ 1 : Nat) : Int) = 1 % ((2 ^ 1 : Nat) : Int) := by
    simpa [Int.mul_one] using hodd
  have h2 := mod_lift_step (hensel_lift_quad h1)
  have h4 := mod_lift_step (hensel_lift_quad h2)
  have h8 := mod_lift_step (hensel_lift_quad h4)
  have h16 := mod_lift_step (hensel_lift_quad h8)
  have h32 := mod_lift_step (hensel_lift_quad h16)
  simpa using h32

/-- Universal soundness of `computeModInv64`: for EVERY odd integer `q`,
    `(q * computeModInv64 q) % 2^64 = 1`! -/
theorem computeModInv64_sound {q : Int} (hodd : q % 2 = 1) :
    (q * computeModInv64 q) % ((2 ^ 64 : Nat) : Int) = 1 := by
  unfold computeModInv64
  dsimp only
  have h32 : (q * computeModInv32 q) % ((2 ^ 32 : Nat) : Int) = 1 % ((2 ^ 32 : Nat) : Int) := by
    simpa using computeModInv32_sound hodd
  have h64 := mod_lift_step (hensel_lift_quad h32)
  simpa using h64

/-- Constructive existence of `UnsignedMontSpec 64` for ANY odd `1 < q < 2^64`! -/
theorem exists_unsignedMontSpec64 {q : Nat} (hq1 : 1 < q) (hqR : q < 2 ^ 64) (hodd : q % 2 = 1) :
    ∃ qinvNeg : Nat, UnsignedMontSpec 64 q qinvNeg := by
  have hoddI : ((q : Int) % 2) = 1 := by exact_mod_cast hodd
  have hinv := computeModInv64_sound hoddI
  have hinv_ge : 0 ≤ computeModInv64 (q : Int) := by
    unfold computeModInv64
    exact Int.emod_nonneg _ (by decide)
  have hinv_lt : computeModInv64 (q : Int) < ((2 ^ 64 : Nat) : Int) := by
    unfold computeModInv64
    exact Int.emod_lt_of_pos _ (by decide)
  let invN : Nat := (computeModInv64 (q : Int)).toNat
  have hinv_eq : (invN : Int) = computeModInv64 (q : Int) := Int.toNat_of_nonneg hinv_ge
  have hinvN_lt : invN < 2 ^ 64 := by omega
  have hinvN_pos : 0 < invN := by
    match Nat.eq_zero_or_pos invN with
    | .inl h0 =>
      have hinv0 : computeModInv64 (q : Int) = 0 := by omega
      rw [hinv0, Int.mul_zero, Int.zero_emod] at hinv
      omega
    | .inr hpos => exact hpos
  refine ⟨2 ^ 64 - invN, ⟨by omega, hq1, hqR, hodd, by omega, ?_⟩⟩
  have hprodI : ((q : Int) * ((2 ^ 64 - invN : Nat) : Int)) % ((2 ^ 64 : Nat) : Int) =
                ((2 ^ 64 - 1 : Nat) : Int) := by
    have hcast : ((2 ^ 64 - invN : Nat) : Int) = ((2 ^ 64 : Nat) : Int) - computeModInv64 (q : Int) := by omega
    rw [hcast, Int.mul_sub, Int.sub_emod, Int.mul_emod_left, hinv]
    omega
  exact_mod_cast hprodI

/-! ============================================================================
    Part 3: General Arbitrary-Modulus Barrett Reduction
            (Unsigned Floor Barrett, Canonicalization & Centered Signed Barrett)
    ============================================================================ -/

/-- Specification for unsigned floor Barrett reduction with shift `k` and modulus `q`. -/
structure BarrettUSpec (q k mu : Nat) : Prop where
  q_ge_two : 2 ≤ q
  mu_eq : mu = (2 ^ k) / q

/-- Raw unsigned Barrett reduction: `t = (a * mu) / 2^k`, `r = a - t * q`. -/
def barrettReduceURaw (q k mu a : Nat) : Nat :=
  let t := (a * mu) / (2 ^ k)
  a - t * q

/-- Canonical unsigned Barrett reduction with single conditional subtraction. -/
def barrettReduceU (q k mu a : Nat) : Nat :=
  let r := barrettReduceURaw q k mu a
  if r ≥ q then r - q else r

/-- Crucial no-underflow lemma: for floor `mu = 2^k / q`, `t * q ≤ a` ALWAYS holds! -/
theorem barrett_quot_le_exact {q k mu : Nat} (spec : BarrettUSpec q k mu) (a : Nat) :
    ((a * mu) / (2 ^ k)) * q ≤ a := by
  have hRpos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hmu_q : mu * q ≤ 2 ^ k := by
    rw [spec.mu_eq]
    exact Nat.div_mul_le_self (2 ^ k) q
  have h1 : ((a * mu) / (2 ^ k)) * (2 ^ k) ≤ a * mu := Nat.div_mul_le_self (a * mu) (2 ^ k)
  have h2 : (((a * mu) / (2 ^ k)) * q) * (2 ^ k) ≤ a * (2 ^ k) := by
    calc (((a * mu) / (2 ^ k)) * q) * (2 ^ k)
        = (((a * mu) / (2 ^ k)) * (2 ^ k)) * q := by
          rw [Nat.mul_assoc, Nat.mul_comm q, ← Nat.mul_assoc]
      _ ≤ (a * mu) * q := Nat.mul_le_mul_right q h1
      _ = a * (mu * q) := Nat.mul_assoc a mu q
      _ ≤ a * (2 ^ k) := Nat.mul_le_mul_left a hmu_q
  exact Nat.le_of_mul_le_mul_right h2 hRpos

/-- Upper error bound for floor Barrett: for all `a < 2^k`, `a - t * q < 2 * q`! -/
theorem barrettReduceURaw_lt_two_q {q k mu : Nat} (spec : BarrettUSpec q k mu)
    {a : Nat} (ha : a < 2 ^ k) :
    barrettReduceURaw q k mu a < 2 * q := by
  have hqpos : 0 < q := by have := spec.q_ge_two; omega
  by_cases ha0 : a = 0
  · subst ha0
    unfold barrettReduceURaw
    dsimp only
    omega
  · have hapos : 0 < a := by omega
    unfold barrettReduceURaw
    dsimp only
    have hRpos : 0 < 2 ^ k := Nat.two_pow_pos k
    have hmu_hi : 2 ^ k < (mu + 1) * q := by
      rw [spec.mu_eq]
      have hdm := Nat.div_add_mod (2 ^ k) q
      have hmod := Nat.mod_lt (2 ^ k) hqpos
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm ((2 ^ k) / q) q]
      omega
    have ht_hi : a * mu < ((a * mu) / (2 ^ k) + 1) * (2 ^ k) := by
      have hdm := Nat.div_add_mod (a * mu) (2 ^ k)
      have hmod := Nat.mod_lt (a * mu) hRpos
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm ((a * mu) / (2 ^ k)) (2 ^ k)]
      omega
    have hmul : a * (2 ^ k) < ((a * mu) / (2 ^ k) + 2) * q * (2 ^ k) := by
      have h2 : a * (2 ^ k) < a * (mu * q) + a * q := by
        have hdist : a * ((mu + 1) * q) = a * (mu * q) + a * q := by
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_add]
        have hlt := Nat.mul_lt_mul_of_pos_left hmu_hi hapos
        omega
      have h3 : a * (mu * q) = (a * mu) * q := (Nat.mul_assoc a mu q).symm
      have h4 : (a * mu) * q < (((a * mu) / (2 ^ k) + 1) * (2 ^ k)) * q :=
        Nat.mul_lt_mul_of_pos_right ht_hi hqpos
      have h5 : a * q < (2 ^ k) * q := Nat.mul_lt_mul_of_pos_right ha hqpos
      have h6 : (((a * mu) / (2 ^ k) + 1) * (2 ^ k)) * q + (2 ^ k) * q =
                ((a * mu) / (2 ^ k) + 2) * q * (2 ^ k) := by
        have ha1 : (((a * mu) / (2 ^ k) + 1) * (2 ^ k)) * q =
                   ((a * mu) / (2 ^ k) + 1) * q * (2 ^ k) := by
          rw [Nat.mul_assoc, Nat.mul_comm (2 ^ k) q, ← Nat.mul_assoc]
        have ha2 : (2 ^ k) * q = q * (2 ^ k) := Nat.mul_comm _ _
        rw [ha1, ha2, ← Nat.add_mul]
        have ha3 : ((a * mu) / (2 ^ k) + 1) * q + q = ((a * mu) / (2 ^ k) + 2) * q := by
          rw [Nat.add_mul, Nat.one_mul, Nat.add_mul]
          omega
        rw [ha3]
      omega
    have hlt_q : a < ((a * mu) / (2 ^ k) + 2) * q := Nat.lt_of_mul_lt_mul_right hmul
    have hle_a := barrett_quot_le_exact spec a
    rw [Nat.add_mul] at hlt_q
    omega

/-- Exact congruence of raw unsigned Barrett reduction: `barrettReduceURaw(a) % q = a % q`. -/
theorem barrettReduceURaw_congruent {q k mu : Nat} (spec : BarrettUSpec q k mu) (a : Nat) :
    barrettReduceURaw q k mu a % q = a % q := by
  unfold barrettReduceURaw
  dsimp only
  have hle := barrett_quot_le_exact spec a
  have hadd : (a - ((a * mu) / (2 ^ k)) * q) + ((a * mu) / (2 ^ k)) * q = a :=
    Nat.sub_add_cancel hle
  have hmod : (a - ((a * mu) / (2 ^ k)) * q) % q =
              ((a - ((a * mu) / (2 ^ k)) * q) + ((a * mu) / (2 ^ k)) * q) % q := by
    rw [Nat.add_mul_mod_self_right]
  rw [hmod, hadd]

/-- Main unsigned Barrett soundness theorem:
    for ALL `a < 2^k`, `barrettReduceU q k mu a = a % q` (exact remainder without division!). -/
theorem barrettReduceU_eq_mod {q k mu : Nat} (spec : BarrettUSpec q k mu)
    {a : Nat} (ha : a < 2 ^ k) :
    barrettReduceU q k mu a = a % q := by
  have hlt := barrettReduceURaw_lt_two_q spec ha
  have hcong := barrettReduceURaw_congruent spec a
  unfold barrettReduceU
  dsimp only
  split
  · rename_i hge
    have hltq : barrettReduceURaw q k mu a - q < q := by omega
    have hmod : (barrettReduceURaw q k mu a - q) % q = barrettReduceURaw q k mu a % q := by
      have h1 : (barrettReduceURaw q k mu a - q) + 1 * q = barrettReduceURaw q k mu a := by omega
      have h2 : (barrettReduceURaw q k mu a - q) % q =
                ((barrettReduceURaw q k mu a - q) + 1 * q) % q := by
        rw [Nat.add_mul_mod_self_right]
      rw [h2, h1]
    rw [← Nat.mod_eq_of_lt hltq, hmod, hcong]
  · rename_i hnot
    have hltq : barrettReduceURaw q k mu a < q := by omega
    rw [← Nat.mod_eq_of_lt hltq, hcong]

/-- General signed centered Barrett reduction:
    `t = (a * mu + 2^(k-1)) / 2^k`, `r = a - t * q`. -/
def barrettReduceS (q k : Nat) (mu a : Int) : Int :=
  let half : Int := ((2 ^ (k - 1) : Nat) : Int)
  let t := (a * mu + half) / ((2 ^ k : Nat) : Int)
  a - t * (q : Int)

/-- Signed centered Barrett reduction ALWAYS preserves congruence modulo `q`. -/
theorem barrettReduceS_congruent (q k : Nat) (mu a : Int) :
    ModEq (q : Int) (barrettReduceS q k mu a) a := by
  unfold barrettReduceS
  dsimp only
  exact modEq_sub_mul_right (q : Int) a _

/-- General signed centered Barrett error bound (exact integer inequality without real numbers!):
    Let `err = 2^k - mu * q`. Then `-q * 2^(k-1) ≤ r * 2^k - a * err < q * 2^(k-1)` for `q ≥ 1`. -/
theorem barrettReduceS_scaled_error {q k : Nat} (hq : 1 ≤ q) (hk : 1 ≤ k) (mu a : Int) :
    -(q : Int) * ((2 ^ (k - 1) : Nat) : Int) ≤
      barrettReduceS q k mu a * ((2 ^ k : Nat) : Int) - a * (((2 ^ k : Nat) : Int) - mu * (q : Int)) ∧
    barrettReduceS q k mu a * ((2 ^ k : Nat) : Int) - a * (((2 ^ k : Nat) : Int) - mu * (q : Int)) <
      (q : Int) * ((2 ^ (k - 1) : Nat) : Int) := by
  unfold barrettReduceS
  dsimp only
  let R : Int := ((2 ^ k : Nat) : Int)
  let H : Int := ((2 ^ (k - 1) : Nat) : Int)
  have hR_eq : R = 2 * H := by
    have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
      cases k with
      | zero => omega
      | succ k' => simp [Nat.pow_succ, Nat.mul_comm]
    show ((2 ^ k : Nat) : Int) = 2 * ((2 ^ (k - 1) : Nat) : Int)
    exact_mod_cast hpow
  have hRposN : 0 < 2 ^ k := Nat.two_pow_pos k
  have hRpos : (0 : Int) < R := by omega
  let num := a * mu + H
  let t := num / R
  let rem := num % R
  have hdm : rem + R * t = num := Int.emod_add_mul_ediv num R
  have hrem_lo : 0 ≤ rem := Int.emod_nonneg num (by omega)
  have hrem_hi : rem < R := Int.emod_lt_of_pos num hRpos
  have hkey : (a - t * (q : Int)) * R - a * (R - mu * (q : Int)) = (q : Int) * (rem - H) := by
    have hRt : R * t = a * mu + H - rem := by omega
    calc (a - t * (q : Int)) * R - a * (R - mu * (q : Int))
        = a * R - (t * (q : Int)) * R - (a * R - a * (mu * (q : Int))) := by
          rw [Int.sub_mul, Int.mul_sub]
      _ = a * (mu * (q : Int)) - (t * (q : Int)) * R := by omega
      _ = (a * mu) * (q : Int) - (R * t) * (q : Int) := by
          rw [Int.mul_assoc a mu (q : Int)]
          have hcomm : (t * (q : Int)) * R = (R * t) * (q : Int) := by
            rw [Int.mul_comm (t * (q : Int)) R, ← Int.mul_assoc]
          rw [hcomm]
      _ = (a * mu - R * t) * (q : Int) := by rw [← Int.sub_mul]
      _ = (rem - H) * (q : Int) := by
          rw [hRt]
          have hsimp : a * mu - (a * mu + H - rem) = rem - H := by omega
          rw [hsimp]
      _ = (q : Int) * (rem - H) := Int.mul_comm _ _
  rw [hkey]
  have hqpos : (0 : Int) < (q : Int) := by omega
  constructor
  · have h1 : -H ≤ rem - H := by omega
    have h2 : (q : Int) * (-H) ≤ (q : Int) * (rem - H) := Int.mul_le_mul_of_nonneg_left h1 (by omega)
    rw [Int.mul_neg, ← Int.neg_mul] at h2
    exact h2
  · have h1 : rem - H < H := by omega
    exact Int.mul_lt_mul_of_pos_left h1 hqpos

/-! ============================================================================
    Part 4: ML-DSA / FIPS 204 / Dilithium Concrete Prime `q = 8380417 = 2^23 - 2^13 + 1`
            `montgomery_reduce`, `reduce32`, `caddq`, `freeze`, Single-Mul & `umulhi64` Barrett
    ============================================================================ -/

/-- Exact FIPS 204 (ML-DSA / Dilithium) prime modulus `q = 2^23 - 2^13 + 1 = 8380417`. -/
def DILITHIUM_Q_NAT : Nat := 8380417
def DILITHIUM_Q : Int := 8380417

/-- Signed Montgomery inverse `q^(-1) mod 2^32 = 58728449` (`q * 58728449 ≡ 1 (mod 2^32)`). -/
def DILITHIUM_QINV_NAT : Nat := 58728449
def DILITHIUM_QINV : Int := 58728449

/-- Unsigned negated Montgomery inverse `-q^(-1) mod 2^32 = 4236238847`. -/
def DILITHIUM_QINV_NEG_NAT : Nat := 4236238847

/-- Montgomery domain constants for `q = 8380417`, `R = 2^32`. -/
def DILITHIUM_R_MOD_Q : Int := 4193792              -- 2^32 mod q
def DILITHIUM_R2_MOD_Q : Int := 2365951             -- (2^32)^2 mod q
def DILITHIUM_R_INV_MOD_Q : Int := 8265825          -- (2^32)^(-1) mod q
def DILITHIUM_ZETA : Nat := 1753                    -- primitive 512th root of unity mod q

/-- Barrett constants for `q = 8380417`. -/
def DILITHIUM_REDUCE32_HALF : Int := 4194304        -- 2^22
def DILITHIUM_REDUCE32_MAX_A : Int := 2143289343    -- 2^31 - 2^22 - 1
def DILITHIUM_BARRETT_MU54 : Nat := 2149582593      -- floor(2^54 / q), single-mul u64 for u32 inputs
def DILITHIUM_BARRETT_MU86 : Nat := 9232386939138740611 -- floor(2^86 / q), umulhi64 (s=22) for u64 inputs

/-- Structural identity: `DILITHIUM_Q = 2^23 - 2^13 + 1`. -/
theorem dilithium_q_structure : DILITHIUM_Q_NAT = 2 ^ 23 - 2 ^ 13 + 1 := by decide

/-- Verified signed Montgomery specification for Dilithium `q = 8380417` at `W = 32`. -/
theorem dilithium_signedMontSpec : SignedMontSpec 32 DILITHIUM_Q DILITHIUM_QINV := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Verified unsigned Montgomery specification for Dilithium `q = 8380417` at `W = 32`. -/
theorem dilithium_unsignedMontSpec : UnsignedMontSpec 32 DILITHIUM_Q_NAT DILITHIUM_QINV_NEG_NAT := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Verified `R * R_INV ≡ 1 (mod q)` for Dilithium. -/
theorem dilithium_R_inv_sound :
    ModEq DILITHIUM_Q (((2 ^ 32 : Nat) : Int) * DILITHIUM_R_INV_MOD_Q) 1 := by
  unfold ModEq; decide

/-- FIPS 204 / PQClean `montgomery_reduce(a)` for `q = 8380417`. -/
def dilithiumMontReduce (a : Int) : Int :=
  montReduceS 32 DILITHIUM_Q DILITHIUM_QINV a

/-- FIPS 204 `montgomery_mul(x, y) = montgomery_reduce(x * y)`. -/
def dilithiumMontMul (x y : Int) : Int :=
  montMulS 32 DILITHIUM_Q DILITHIUM_QINV x y

/-- Convert to Dilithium Montgomery domain. -/
def dilithiumToMont (x : Int) : Int :=
  toMontS 32 DILITHIUM_Q DILITHIUM_QINV x

/-- Convert from Dilithium Montgomery domain. -/
def dilithiumFromMont (x : Int) : Int :=
  fromMontS 32 DILITHIUM_Q DILITHIUM_QINV x

/-- Exact congruence of Dilithium `montgomery_reduce`: `r * 2^32 ≡ a (mod 8380417)`. -/
theorem dilithiumMontReduce_congruent (a : Int) :
    ModEq DILITHIUM_Q (dilithiumMontReduce a * ((2 ^ 32 : Nat) : Int)) a :=
  montReduceS_congruent dilithium_signedMontSpec a

/-- Exact FIPS 204 range bound for Dilithium `montgomery_reduce`:
    for `-2^31 * q ≤ a < 2^31 * q`, we have `-q < dilithiumMontReduce a < q`! -/
theorem dilithiumMontReduce_bounds {a : Int}
    (hlo : -((2 ^ 31 : Nat) : Int) * DILITHIUM_Q ≤ a)
    (hhi : a < ((2 ^ 31 : Nat) : Int) * DILITHIUM_Q) :
    -DILITHIUM_Q < dilithiumMontReduce a ∧ dilithiumMontReduce a < DILITHIUM_Q :=
  montReduceS_bounds dilithium_signedMontSpec hlo hhi

/-- Exact `i64` non-overflow of Dilithium `montgomery_reduce` intermediate subtraction `a - t * q`
    and `i32` output fit (`FitsI32`)! -/
theorem dilithiumMontReduce_no_overflow {a : Int}
    (hlo : -((2 ^ 31 : Nat) : Int) * DILITHIUM_Q ≤ a)
    (hhi : a < ((2 ^ 31 : Nat) : Int) * DILITHIUM_Q) :
    FitsI64 (a - swrap32 (a * DILITHIUM_QINV) * DILITHIUM_Q) ∧
    FitsI32 (dilithiumMontReduce a) := by
  have hno := montReduceS_no_overflow_2W dilithium_signedMontSpec hlo hhi
  have hb := dilithiumMontReduce_bounds hlo hhi
  unfold FitsI64 I64_MIN_INT I64_MAX_INT FitsI32 I32_MIN_INT I32_MAX_INT DILITHIUM_Q at *
  unfold swrap32
  have h63 : ((2 ^ (2 * 32 - 1) : Nat) : Int) = 9223372036854775808 := by decide
  rw [h63] at hno
  omega

/-- Product-form bound for Dilithium `montgomery_mul(x, y)`:
    whenever `-2^31 < x < 2^31` and `-q < y < q`, `x * y` satisfies the exact Montgomery precondition,
    so `|montgomery_mul(x, y)| < q` and ZERO overflow occurs! -/
theorem dilithiumMontMul_product_sound {x y : Int}
    (hx_lo : -((2 ^ 31 : Nat) : Int) < x) (hx_hi : x < ((2 ^ 31 : Nat) : Int))
    (hy_lo : -DILITHIUM_Q < y) (hy_hi : y < DILITHIUM_Q) :
    -DILITHIUM_Q < dilithiumMontMul x y ∧
    dilithiumMontMul x y < DILITHIUM_Q ∧
    ModEq DILITHIUM_Q (dilithiumMontMul x y * ((2 ^ 32 : Nat) : Int)) (x * y) := by
  have hprod_bound : -((2 ^ 31 : Nat) : Int) * DILITHIUM_Q ≤ x * y ∧
                     x * y < ((2 ^ 31 : Nat) : Int) * DILITHIUM_Q := by
    have h1 : x.natAbs ≤ 2147483647 := by
      have : ((2 ^ 31 : Nat) : Int) = 2147483648 := by decide
      omega
    have h2 : y.natAbs ≤ 8380416 := by
      unfold DILITHIUM_Q at hy_lo hy_hi
      omega
    have h3 : (x * y).natAbs = x.natAbs * y.natAbs := Int.natAbs_mul x y
    have h4 : x.natAbs * y.natAbs ≤ 2147483647 * 8380416 := Nat.mul_le_mul h1 h2
    have h5 : ((2 ^ 31 : Nat) : Int) * DILITHIUM_Q = 17996808470921216 := by decide
    omega
  have hb := dilithiumMontReduce_bounds hprod_bound.1 hprod_bound.2
  have hc := dilithiumMontReduce_congruent (x * y)
  exact ⟨hb.1, hb.2, hc⟩

/-- Dilithium Montgomery domain round-trip: `dilithiumFromMont (dilithiumToMont x) ≡ x (mod q)`. -/
theorem dilithium_roundtrip_congruent (x : Int) :
    ModEq DILITHIUM_Q (dilithiumFromMont (dilithiumToMont x)) x :=
  fromMontS_toMontS_congruent dilithium_signedMontSpec dilithium_R_inv_sound x

/-- Dilithium Montgomery multiplicative homomorphism. -/
theorem dilithium_montMul_homomorphism (x y : Int) :
    ModEq DILITHIUM_Q
      (dilithiumMontMul (dilithiumToMont x) (dilithiumToMont y))
      (dilithiumToMont (x * y)) :=
  montMulS_homomorphism dilithium_signedMontSpec dilithium_R_inv_sound x y

/-! ### Dilithium Special Barrett `reduce32`, `caddq`, and `freeze` -/

/-- FIPS 204 / PQClean `reduce32(a)`: special Barrett exploiting `q = 2^23 - 2^13 + 1`.
    `t = (a + 2^22) >> 23`, `r = a - t * q`. -/
def dilithiumReduce32 (a : Int) : Int :=
  barrettReduceS DILITHIUM_Q_NAT 23 1 a

/-- Exact congruence of `dilithiumReduce32`: `reduce32(a) ≡ a (mod 8380417)`. -/
theorem dilithiumReduce32_congruent (a : Int) :
    ModEq DILITHIUM_Q (dilithiumReduce32 a) a := by
  exact barrettReduceS_congruent DILITHIUM_Q_NAT 23 1 a

/-- Tight FIPS 204 range bound & `i32` non-overflow for `dilithiumReduce32`:
    for ALL `-2^31 ≤ a ≤ 2^31 - 2^22 - 1` (`2143289343`):
    1. `-6283009 ≤ dilithiumReduce32 a ≤ 6283008` (strictly within `(-q, q)`!)
    2. `FitsI32 (a + 2^22)` (no signed 32-bit overflow in `a + (1 << 22)`!)
    3. `FitsI32 (((a + 2^22) / 2^23) * q)` (no signed 32-bit overflow in `t * q`!) -/
theorem dilithiumReduce32_bounds_and_no_overflow {a : Int}
    (hlo : I32_MIN_INT ≤ a) (hhi : a ≤ DILITHIUM_REDUCE32_MAX_A) :
    -6283009 ≤ dilithiumReduce32 a ∧
    dilithiumReduce32 a ≤ 6283008 ∧
    -DILITHIUM_Q < dilithiumReduce32 a ∧
    dilithiumReduce32 a < DILITHIUM_Q ∧
    FitsI32 (a + DILITHIUM_REDUCE32_HALF) ∧
    FitsI32 (((a + DILITHIUM_REDUCE32_HALF) / 8388608) * DILITHIUM_Q) := by
  unfold dilithiumReduce32 barrettReduceS DILITHIUM_Q_NAT DILITHIUM_Q
    DILITHIUM_REDUCE32_HALF DILITHIUM_REDUCE32_MAX_A
    FitsI32 I32_MIN_INT I32_MAX_INT at *
  dsimp only
  have h1 : ((2 ^ 23 : Nat) : Int) = 8388608 := by decide
  have h2 : ((2 ^ (23 - 1) : Nat) : Int) = 4194304 := by decide
  rw [h1, h2, Int.mul_one]
  omega

/-- FIPS 204 `caddq(a)` for `q = 8380417`. -/
def dilithiumCaddq (a : Int) : Int := caddqMath a DILITHIUM_Q

/-- FIPS 204 `freeze(a) = caddq(reduce32(a))`: canonical reduction to `[0, q)`. -/
def dilithiumFreeze (a : Int) : Int := dilithiumCaddq (dilithiumReduce32 a)

/-- Exact canonicalization theorem for `dilithiumFreeze`:
    for ALL `-2^31 ≤ a ≤ 2^31 - 2^22 - 1`, `dilithiumFreeze a = a % DILITHIUM_Q`! -/
theorem dilithiumFreeze_eq_emod {a : Int}
    (hlo : I32_MIN_INT ≤ a) (hhi : a ≤ DILITHIUM_REDUCE32_MAX_A) :
    dilithiumFreeze a = a % DILITHIUM_Q ∧
    0 ≤ dilithiumFreeze a ∧ dilithiumFreeze a < DILITHIUM_Q := by
  have hb := dilithiumReduce32_bounds_and_no_overflow hlo hhi
  have hcong := dilithiumReduce32_congruent a
  have hc := caddqMath_sound (by omega : -DILITHIUM_Q ≤ dilithiumReduce32 a) hb.2.2.2.1
  have heq := caddqMath_eq_emod (by omega : -DILITHIUM_Q ≤ dilithiumReduce32 a) hb.2.2.2.1
  unfold dilithiumFreeze dilithiumCaddq
  refine ⟨?_, hc.1, hc.2.1⟩
  rw [heq]
  exact hcong

/-! ### Exact 64-Bit Dilithium Barrett Reduction (Single-Mul `k=54` & `umulhi64` `k=86`) -/

/-- Verified Barrett spec for Dilithium single-mul `k = 54`, `mu = 2149582593`. -/
theorem dilithium_barrett54_spec : BarrettUSpec DILITHIUM_Q_NAT 54 DILITHIUM_BARRETT_MU54 :=
  ⟨by decide, by decide⟩

/-- Verified Barrett spec for Dilithium `umulhi64` `k = 86` (`s = 22`), `mu = 9232386939138740611`. -/
theorem dilithium_barrett86_spec : BarrettUSpec DILITHIUM_Q_NAT 86 DILITHIUM_BARRETT_MU86 :=
  ⟨by decide, by decide⟩

/-- Single-multiply 64-bit Dilithium Barrett soundness for ALL `u32` inputs `a < 2^32`:
    `a * mu < 2^64` (ZERO 64-bit overflow!) and `barrettReduceU q 54 mu54 a = a % q`. -/
theorem dilithium_barrett54_u32_sound {a : Nat} (ha : FitsU32 a) :
    FitsU64 (a * DILITHIUM_BARRETT_MU54) ∧
    barrettReduceU DILITHIUM_Q_NAT 54 DILITHIUM_BARRETT_MU54 a = a % DILITHIUM_Q_NAT := by
  unfold FitsU32 U32_MOD_NAT at ha
  constructor
  · unfold FitsU64 U64_MOD_NAT DILITHIUM_BARRETT_MU54
    omega
  · apply barrettReduceU_eq_mod dilithium_barrett54_spec
    have hpow : 4294967296 ≤ 2 ^ 54 := by decide
    omega

/-- Full-range 64-bit Dilithium `umulhi64` Barrett soundness for ALL `u64` inputs `a < 2^64`
    (covering all `q^2` products and full 64-bit unsigned domain without overflow!). -/
theorem dilithium_barrett86_u64_sound {a : Nat} (ha : FitsU64 a) :
    FitsU64 DILITHIUM_BARRETT_MU86 ∧
    barrettReduceU DILITHIUM_Q_NAT 86 DILITHIUM_BARRETT_MU86 a = a % DILITHIUM_Q_NAT := by
  unfold FitsU64 U64_MOD_NAT at ha
  constructor
  · unfold FitsU64 U64_MOD_NAT DILITHIUM_BARRETT_MU86
    decide
  · apply barrettReduceU_eq_mod dilithium_barrett86_spec
    have hpow : 18446744073709551616 ≤ 2 ^ 86 := by decide
    omega

/-! ============================================================================
    Part 5: Bit-Exact `BitVec 32` / `BitVec 64` Hardware Lowering &
            Branchless Constant-Time Operations
    ============================================================================ -/

/-- Bit-exact x86-64 / ARM64 hardware lowering of Dilithium `montgomery_reduce(a : Word64) : Word32`. -/
def bvDilithiumMontReduce (a : Word64) : Word32 :=
  let t32 : Word32 := trunc64to32 a * BitVec.ofInt 32 DILITHIUM_QINV
  let t64 : Word64 := sext32to64 t32
  let prod : Word64 := t64 * BitVec.ofInt 64 DILITHIUM_Q
  let diff : Word64 := a - prod
  trunc64to32 (sar64 diff 32)

/-- Helper: low-32 signed multiplication `(trunc64to32 a * BitVec.ofInt 32 c).toInt = swrap32 (a.toInt * c)`. -/
theorem trunc32_mul_toInt_eq_swrap32 (a : Word64) (c : Int) :
    (trunc64to32 a * BitVec.ofInt 32 c).toInt = swrap32 (a.toInt * c) := by
  have ha_eq : a = BitVec.ofInt 64 a.toInt := (BitVec.ofInt_toInt).symm
  rw [BitVec.toInt_mul]
  have ht : (trunc64to32 a).toInt = swrap32 a.toInt := by
    conv => lhs; rw [ha_eq]
    exact trunc64to32_ofInt_toInt a.toInt
  rw [ht, BitVec.toInt_ofInt, Int.bmod_def]
  have hmod1 : (swrap32 a.toInt * Int.bmod c (2 ^ 32)) % ((2 ^ 32 : Nat) : Int) =
               (a.toInt * c) % ((2 ^ 32 : Nat) : Int) := by
    unfold swrap32
    rw [Int.mul_emod, swrap_mod_eq, Int.bmod_emod, ← Int.mul_emod]
  rw [hmod1]
  unfold swrap32 swrap
  dsimp only
  have h1 : ((2 ^ 32 : Nat) : Int) = 4294967296 := by decide
  have h2 : ((2 ^ (32 - 1) : Nat) : Int) = 2147483648 := by decide
  have h3 : (((2 ^ 32 : Nat) + 1) / 2 : Nat) = 2147483648 := by decide
  omega

/-- Bit-exact hardware soundness of `bvDilithiumMontReduce`:
    for ALL `Word64` inputs `a` with `-2^31 * q ≤ a.toInt < 2^31 * q`,
    `(bvDilithiumMontReduce a).toInt = dilithiumMontReduce a.toInt` with ZERO overflow! -/
theorem bvDilithiumMontReduce_sound (a : Word64)
    (hlo : -((2 ^ 31 : Nat) : Int) * DILITHIUM_Q ≤ a.toInt)
    (hhi : a.toInt < ((2 ^ 31 : Nat) : Int) * DILITHIUM_Q) :
    (bvDilithiumMontReduce a).toInt = dilithiumMontReduce a.toInt := by
  unfold bvDilithiumMontReduce
  dsimp only
  have ht32 : (trunc64to32 a * BitVec.ofInt 32 DILITHIUM_QINV).toInt =
              swrap32 (a.toInt * DILITHIUM_QINV) :=
    trunc32_mul_toInt_eq_swrap32 a DILITHIUM_QINV
  have ht64 : (sext32to64 (trunc64to32 a * BitVec.ofInt 32 DILITHIUM_QINV)).toInt =
              swrap32 (a.toInt * DILITHIUM_QINV) := by
    rw [sext32to64_toInt, ht32]
  have hq64 : (BitVec.ofInt 64 DILITHIUM_Q).toInt = DILITHIUM_Q :=
    bv64_toInt_ofInt_exact (by unfold FitsI64 I64_MIN_INT I64_MAX_INT DILITHIUM_Q; decide)
  have hprod_fits : FitsI64 ((sext32to64 (trunc64to32 a * BitVec.ofInt 32 DILITHIUM_QINV)).toInt *
                             (BitVec.ofInt 64 DILITHIUM_Q).toInt) := by
    rw [ht64, hq64]
    have htb := swrap_bounds (by decide : 1 ≤ 32) (a.toInt * DILITHIUM_QINV)
    unfold swrap32 FitsI64 I64_MIN_INT I64_MAX_INT DILITHIUM_Q
    have h31 : ((2 ^ (32 - 1) : Nat) : Int) = 2147483648 := by decide
    rw [h31] at htb
    omega
  have hprod : (sext32to64 (trunc64to32 a * BitVec.ofInt 32 DILITHIUM_QINV) *
                BitVec.ofInt 64 DILITHIUM_Q).toInt =
               swrap32 (a.toInt * DILITHIUM_QINV) * DILITHIUM_Q := by
    rw [word64_mul_toInt_exact _ _ hprod_fits, ht64, hq64]
  have hno := dilithiumMontReduce_no_overflow hlo hhi
  have hdiff_fits : FitsI64 (a.toInt - (sext32to64 (trunc64to32 a * BitVec.ofInt 32 DILITHIUM_QINV) *
                             BitVec.ofInt 64 DILITHIUM_Q).toInt) := by
    rw [hprod]
    exact hno.1
  have hdiff : (a - sext32to64 (trunc64to32 a * BitVec.ofInt 32 DILITHIUM_QINV) *
                BitVec.ofInt 64 DILITHIUM_Q).toInt =
               a.toInt - swrap32 (a.toInt * DILITHIUM_QINV) * DILITHIUM_Q := by
    rw [word64_sub_toInt_exact _ _ hdiff_fits, hprod]
  have hsar : (sar64 (a - sext32to64 (trunc64to32 a * BitVec.ofInt 32 DILITHIUM_QINV) *
                      BitVec.ofInt 64 DILITHIUM_Q) 32).toInt =
              dilithiumMontReduce a.toInt := by
    rw [sar64_toInt_eq_ediv, hdiff]
    rfl
  have htrunc_eq : trunc64to32 (sar64 (a - sext32to64 (trunc64to32 a * BitVec.ofInt 32 DILITHIUM_QINV) *
                                       BitVec.ofInt 64 DILITHIUM_Q) 32) =
                   trunc64to32 (BitVec.ofInt 64 (dilithiumMontReduce a.toInt)) := by
    congr 1
    rw [← hsar, BitVec.ofInt_toInt]
  rw [htrunc_eq, trunc64to32_ofInt_toInt]
  have hfit := hno.2
  unfold FitsI32 I32_MIN_INT I32_MAX_INT at hfit
  exact swrap_eq_self (by decide : 1 ≤ 32) (by omega) (by omega)

/-- Bit-exact 32-bit hardware lowering of Dilithium `reduce32(a : Word32) : Word32`. -/
def bvDilithiumReduce32 (a : Word32) : Word32 :=
  let t : Word32 := sar32 (a + BitVec.ofInt 32 DILITHIUM_REDUCE32_HALF) 23
  a - t * BitVec.ofInt 32 DILITHIUM_Q

/-- Bit-exact hardware soundness of `bvDilithiumReduce32`:
    for ALL `Word32` inputs `a` with `a.toInt ≤ 2143289343`,
    `(bvDilithiumReduce32 a).toInt = dilithiumReduce32 a.toInt` with ZERO overflow! -/
theorem bvDilithiumReduce32_sound (a : Word32) (hhi : a.toInt ≤ DILITHIUM_REDUCE32_MAX_A) :
    (bvDilithiumReduce32 a).toInt = dilithiumReduce32 a.toInt := by
  have ha_fits := word32_toInt_fits a
  have hb := dilithiumReduce32_bounds_and_no_overflow ha_fits.1 hhi
  unfold bvDilithiumReduce32
  dsimp only
  have hhalf : (BitVec.ofInt 32 DILITHIUM_REDUCE32_HALF).toInt = DILITHIUM_REDUCE32_HALF :=
    bv32_toInt_ofInt_exact (by unfold FitsI32 I32_MIN_INT I32_MAX_INT DILITHIUM_REDUCE32_HALF; decide)
  have hq32 : (BitVec.ofInt 32 DILITHIUM_Q).toInt = DILITHIUM_Q :=
    bv32_toInt_ofInt_exact (by unfold FitsI32 I32_MIN_INT I32_MAX_INT DILITHIUM_Q; decide)
  have hadd_fits : FitsI32 (a.toInt + (BitVec.ofInt 32 DILITHIUM_REDUCE32_HALF).toInt) := by
    rw [hhalf]; exact hb.2.2.2.2.1
  have hadd : (a + BitVec.ofInt 32 DILITHIUM_REDUCE32_HALF).toInt =
              a.toInt + DILITHIUM_REDUCE32_HALF := by
    rw [word32_add_toInt_exact _ _ hadd_fits, hhalf]
  have hsar : (sar32 (a + BitVec.ofInt 32 DILITHIUM_REDUCE32_HALF) 23).toInt =
              (a.toInt + DILITHIUM_REDUCE32_HALF) / 8388608 := by
    rw [sar32_toInt_eq_ediv, hadd]
    rfl
  have hmul_fits : FitsI32 ((sar32 (a + BitVec.ofInt 32 DILITHIUM_REDUCE32_HALF) 23).toInt *
                            (BitVec.ofInt 32 DILITHIUM_Q).toInt) := by
    rw [hsar, hq32]; exact hb.2.2.2.2.2
  have hmul : (sar32 (a + BitVec.ofInt 32 DILITHIUM_REDUCE32_HALF) 23 *
               BitVec.ofInt 32 DILITHIUM_Q).toInt =
              ((a.toInt + DILITHIUM_REDUCE32_HALF) / 8388608) * DILITHIUM_Q := by
    rw [word32_mul_toInt_exact _ _ hmul_fits, hsar, hq32]
  have hsub_fits : FitsI32 (a.toInt - (sar32 (a + BitVec.ofInt 32 DILITHIUM_REDUCE32_HALF) 23 *
                                       BitVec.ofInt 32 DILITHIUM_Q).toInt) := by
    rw [hmul]
    have hred_eq : a.toInt - ((a.toInt + DILITHIUM_REDUCE32_HALF) / 8388608) * DILITHIUM_Q =
                   dilithiumReduce32 a.toInt := by
      unfold dilithiumReduce32 barrettReduceS DILITHIUM_Q_NAT DILITHIUM_Q DILITHIUM_REDUCE32_HALF
      dsimp only
      have h1 : ((2 ^ 23 : Nat) : Int) = 8388608 := by decide
      have h2 : ((2 ^ (23 - 1) : Nat) : Int) = 4194304 := by decide
      rw [h1, h2, Int.mul_one]
      rfl
    rw [hred_eq]
    unfold FitsI32 I32_MIN_INT I32_MAX_INT
    omega
  rw [word32_sub_toInt_exact _ _ hsub_fits, hmul]
  unfold dilithiumReduce32 barrettReduceS DILITHIUM_Q_NAT DILITHIUM_Q DILITHIUM_REDUCE32_HALF
  dsimp only
  have h1 : ((2 ^ 23 : Nat) : Int) = 8388608 := by decide
  have h2 : ((2 ^ (23 - 1) : Nat) : Int) = 4194304 := by decide
  rw [h1, h2, Int.mul_one]
  rfl

/-- Branchless constant-time 32-bit hardware `caddq(a) = a + ((a >>a 31) & q)`. -/
def bvDilithiumCaddq (a : Word32) : Word32 :=
  a + (sar32 a 31 &&& BitVec.ofInt 32 DILITHIUM_Q)

/-- Sign-mask lemma: `sar32 a 31` is `0` when `a.toInt ≥ 0` and `-1` (all ones) when `a.toInt < 0`. -/
theorem sar32_31_mask (a : Word32) :
    (0 ≤ a.toInt → sar32 a 31 = 0#32) ∧
    (a.toInt < 0 → sar32 a 31 = BitVec.allOnes 32) := by
  have hf := word32_toInt_fits a
  unfold FitsI32 I32_MIN_INT I32_MAX_INT at hf
  constructor
  · intro hge
    apply BitVec.eq_of_toInt_eq
    rw [sar32_toInt_eq_ediv]
    have h0 : (0#32 : Word32).toInt = 0 := by decide
    have h31 : ((2 ^ 31 : Nat) : Int) = 2147483648 := by decide
    rw [h0, h31]
    omega
  · intro hlt
    apply BitVec.eq_of_toInt_eq
    rw [sar32_toInt_eq_ediv]
    have h1 : (BitVec.allOnes 32).toInt = -1 := by decide
    have h31 : ((2 ^ 31 : Nat) : Int) = 2147483648 := by decide
    rw [h1, h31]
    omega

/-- Bit-exact branchless hardware soundness of `bvDilithiumCaddq`:
    for ALL `a : Word32` with `-q ≤ a.toInt < q`,
    `(bvDilithiumCaddq a).toInt = caddqMath a.toInt DILITHIUM_Q`! -/
theorem bvDilithiumCaddq_sound (a : Word32)
    (hlo : -DILITHIUM_Q ≤ a.toInt) (hhi : a.toInt < DILITHIUM_Q) :
    (bvDilithiumCaddq a).toInt = caddqMath a.toInt DILITHIUM_Q := by
  unfold bvDilithiumCaddq caddqMath
  have hmask := sar32_31_mask a
  by_cases hneg : a.toInt < 0
  · simp only [hneg, ↓reduceIte]; rw [ hmask.2 hneg, BitVec.allOnes_and]
    have hq32 : (BitVec.ofInt 32 DILITHIUM_Q).toInt = DILITHIUM_Q :=
      bv32_toInt_ofInt_exact (by unfold FitsI32 I32_MIN_INT I32_MAX_INT DILITHIUM_Q; decide)
    have hfits : FitsI32 (a.toInt + (BitVec.ofInt 32 DILITHIUM_Q).toInt) := by
      rw [hq32]; unfold FitsI32 I32_MIN_INT I32_MAX_INT DILITHIUM_Q at *; omega
    rw [word32_add_toInt_exact _ _ hfits, hq32]
  · simp only [hneg, ↓reduceIte]; rw [ hmask.1 (by omega), BitVec.zero_and, BitVec.add_zero]

/-- Bit-exact branchless hardware `freeze(a) = bvDilithiumCaddq (bvDilithiumReduce32 a)`. -/
def bvDilithiumFreeze (a : Word32) : Word32 :=
  bvDilithiumCaddq (bvDilithiumReduce32 a)

/-- End-to-end bit-exact hardware soundness of `bvDilithiumFreeze`:
    for ALL `a : Word32` with `a.toInt ≤ 2143289343`,
    `(bvDilithiumFreeze a).toInt = a.toInt % DILITHIUM_Q`! -/
theorem bvDilithiumFreeze_sound (a : Word32) (hhi : a.toInt ≤ DILITHIUM_REDUCE32_MAX_A) :
    (bvDilithiumFreeze a).toInt = a.toInt % DILITHIUM_Q ∧
    0 ≤ (bvDilithiumFreeze a).toInt ∧ (bvDilithiumFreeze a).toInt < DILITHIUM_Q := by
  have ha_fits := word32_toInt_fits a
  have hred := bvDilithiumReduce32_sound a hhi
  have hb := dilithiumReduce32_bounds_and_no_overflow ha_fits.1 hhi
  unfold bvDilithiumFreeze
  rw [bvDilithiumCaddq_sound (bvDilithiumReduce32 a) (by rw [hred]; omega) (by rw [hred]; exact hb.2.2.2.1)]
  rw [hred]
  exact dilithiumFreeze_eq_emod ha_fits.1 hhi

/-- Branchless constant-time 64-bit unsigned conditional subtraction `csubq64(r, q)`. -/
def bvCsubq64 (r q : Word64) : Word64 :=
  if r.toNat ≥ q.toNat then r - q else r

/-- Bit-exact 64-bit `umulhi64` Barrett reduction for ANY modulus `q` with `k = 64 + s`. -/
def bvBarrettU64Umulhi (a q mu : Word64) (s : Nat) : Word64 :=
  let hi : Word64 := umulhi64 a mu
  let t : Word64 := hi >>> s
  let r : Word64 := a - t * q
  bvCsubq64 r q

/-- Bit-exact hardware soundness of `bvBarrettU64Umulhi` for ANY 64-bit modulus `q` and shift `s`:
    whenever `BarrettUSpec q.toNat (64 + s) mu.toNat`, for ALL `a : Word64`,
    `(bvBarrettU64Umulhi a q mu s).toNat = a.toNat % q.toNat`! -/
theorem bvBarrettU64Umulhi_sound (a q mu : Word64) (s : Nat)
    (spec : BarrettUSpec q.toNat (64 + s) mu.toNat) :
    (bvBarrettU64Umulhi a q mu s).toNat = a.toNat % q.toNat := by
  unfold bvBarrettU64Umulhi umulhi64 bvCsubq64
  dsimp only
  have hhi_lt : (a.toNat * mu.toNat) / U64_MOD_NAT < 2 ^ 64 := by
    have ha := a.isLt
    have hmu := mu.isLt
    have hprod : a.toNat * mu.toNat < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul_of_lt_of_lt ha hmu
    unfold U64_MOD_NAT
    have h64 : (18446744073709551616 : Nat) = 2 ^ 64 := by decide
    rw [h64]
    exact Nat.div_lt_of_lt_mul hprod
  have hhi_nat : (BitVec.ofNat 64 ((a.toNat * mu.toNat) / U64_MOD_NAT)).toNat =
                 (a.toNat * mu.toNat) / (2 ^ 64) := by
    rw [BitVec.toNat_ofNat]
    unfold U64_MOD_NAT
    have h64 : (18446744073709551616 : Nat) = 2 ^ 64 := by decide
    rw [h64]
    exact Nat.mod_eq_of_lt hhi_lt
  have ht_nat : (BitVec.ofNat 64 ((a.toNat * mu.toNat) / U64_MOD_NAT) >>> s).toNat =
                (a.toNat * mu.toNat) / (2 ^ (64 + s)) := by
    rw [BitVec.toNat_ushiftRight, hhi_nat, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← Nat.pow_add]
  have hle : ((a.toNat * mu.toNat) / (2 ^ (64 + s))) * q.toNat ≤ a.toNat :=
    barrett_quot_le_exact spec a.toNat
  have htq_lt : ((a.toNat * mu.toNat) / (2 ^ (64 + s))) * q.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt hle a.isLt
  have hmul_nat : ((BitVec.ofNat 64 ((a.toNat * mu.toNat) / U64_MOD_NAT) >>> s) * q).toNat =
                  ((a.toNat * mu.toNat) / (2 ^ (64 + s))) * q.toNat := by
    rw [BitVec.toNat_mul, ht_nat]
    exact Nat.mod_eq_of_lt htq_lt
  have hr_nat : (a - (BitVec.ofNat 64 ((a.toNat * mu.toNat) / U64_MOD_NAT) >>> s) * q).toNat =
                barrettReduceURaw q.toNat (64 + s) mu.toNat a.toNat := by
    rw [BitVec.toNat_sub, hmul_nat]
    unfold barrettReduceURaw
    dsimp only
    have hsub_eq : (2 ^ 64 - ((a.toNat * mu.toNat) / (2 ^ (64 + s))) * q.toNat + a.toNat) % 2 ^ 64 =
                   a.toNat - ((a.toNat * mu.toNat) / (2 ^ (64 + s))) * q.toNat := by
      have h1 : 2 ^ 64 - ((a.toNat * mu.toNat) / (2 ^ (64 + s))) * q.toNat + a.toNat =
                (a.toNat - ((a.toNat * mu.toNat) / (2 ^ (64 + s))) * q.toNat) + 2 ^ 64 := by omega
      rw [h1, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
    exact hsub_eq
  have ha_lt_k : a.toNat < 2 ^ (64 + s) := by
    have hpow : 2 ^ 64 ≤ 2 ^ (64 + s) := Nat.pow_le_pow_right (by decide) (by omega)
    exact Nat.lt_of_lt_of_le a.isLt hpow
  have hmain := barrettReduceU_eq_mod spec ha_lt_k
  unfold barrettReduceU at hmain
  dsimp only at hmain
  rw [← hmain]
  split
  · rename_i hge
    rw [hr_nat] at hge
    simp only [hge, ↓reduceIte]; rw [BitVec.toNat_sub, hr_nat]
    have hsub_eq : (2 ^ 64 - q.toNat + barrettReduceURaw q.toNat (64 + s) mu.toNat a.toNat) % 2 ^ 64 =
                   barrettReduceURaw q.toNat (64 + s) mu.toNat a.toNat - q.toNat := by
      have hlt64 : barrettReduceURaw q.toNat (64 + s) mu.toNat a.toNat < 2 ^ 64 := by
        unfold barrettReduceURaw; dsimp only; omega
      have h1 : 2 ^ 64 - q.toNat + barrettReduceURaw q.toNat (64 + s) mu.toNat a.toNat =
                (barrettReduceURaw q.toNat (64 + s) mu.toNat a.toNat - q.toNat) + 2 ^ 64 := by omega
      rw [h1, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
    exact hsub_eq
  · rename_i hnot
    rw [hr_nat] at hnot
    simp only [hnot, ↓reduceIte]; exact hr_nat

/-- Bit-exact 64-bit unsigned Montgomery reduction for ANY odd 64-bit modulus `q < 2^63`
    taking a 128-bit input `a = a_hi * 2^64 + a_lo < 2^64 * q`! -/
def bvMontReduceU64 (a_lo a_hi q qinvNeg : Word64) : Word64 :=
  let t : Word64 := a_lo * qinvNeg
  let tq_lo : Word64 := t * q
  let tq_hi : Word64 := umulhi64 t q
  let sum_lo : Word64 := a_lo + tq_lo
  let carry : Word64 := if sum_lo.toNat < a_lo.toNat then 1#64 else 0#64
  let u : Word64 := a_hi + tq_hi + carry
  bvCsubq64 u q

/-- Bit-exact hardware soundness of `bvMontReduceU64` for ANY odd modulus `q < 2^63`:
    for all 128-bit inputs `a = a_hi * 2^64 + a_lo < 2^64 * q`,
    `(bvMontReduceU64 a_lo a_hi q qinvNeg).toNat = montReduceU 64 q.toNat qinvNeg.toNat (a_hi.toNat * 2^64 + a_lo.toNat)`! -/
theorem bvMontReduceU64_sound (a_lo a_hi q qinvNeg : Word64)
    (spec : UnsignedMontSpec 64 q.toNat qinvNeg.toNat)
    (hq_half : 2 * q.toNat ≤ 2 ^ 64)
    (ha_hi_lt : a_hi.toNat < q.toNat) :
    (bvMontReduceU64 a_lo a_hi q qinvNeg).toNat =
      montReduceU 64 q.toNat qinvNeg.toNat (a_hi.toNat * 2 ^ 64 + a_lo.toNat) := by
  let a := a_hi.toNat * 2 ^ 64 + a_lo.toNat
  have ha_lt : a < 2 ^ 64 * q.toNat := by
    have h1 : (a_hi.toNat + 1) * 2 ^ 64 ≤ q.toNat * 2 ^ 64 := Nat.mul_le_mul_right (2 ^ 64) ha_hi_lt
    have h2 := a_lo.isLt
    rw [Nat.add_mul, Nat.one_mul] at h1
    rw [Nat.mul_comm (2 ^ 64) q.toNat]
    omega
  unfold bvMontReduceU64 umulhi64 bvCsubq64
  dsimp only
  have ht_eq : (a_lo * qinvNeg).toNat = (a * qinvNeg.toNat) % (2 ^ 64) := by
    rw [BitVec.toNat_mul]
    have ha_mod : a % (2 ^ 64) = a_lo.toNat := by
      show (a_hi.toNat * 2 ^ 64 + a_lo.toNat) % (2 ^ 64) = a_lo.toNat
      rw [Nat.mul_add_mod_self_right]
      exact Nat.mod_eq_of_lt a_lo.isLt
    rw [Nat.mul_mod a qinvNeg.toNat, ha_mod, Nat.mod_eq_of_lt qinvNeg.isLt]
  have htq_hi_lt : ((a_lo * qinvNeg).toNat * q.toNat) / U64_MOD_NAT < 2 ^ 64 := by
    have h1 := (a_lo * qinvNeg).isLt
    have h2 := q.isLt
    have hprod : (a_lo * qinvNeg).toNat * q.toNat < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul_of_lt_of_lt h1 h2
    unfold U64_MOD_NAT
    have h64 : (18446744073709551616 : Nat) = 2 ^ 64 := by decide
    rw [h64]
    exact Nat.div_lt_of_lt_mul hprod
  have htq_hi_nat : (BitVec.ofNat 64 (((a_lo * qinvNeg).toNat * q.toNat) / U64_MOD_NAT)).toNat =
                    ((a_lo * qinvNeg).toNat * q.toNat) / (2 ^ 64) := by
    rw [BitVec.toNat_ofNat]
    unfold U64_MOD_NAT
    have h64 : (18446744073709551616 : Nat) = 2 ^ 64 := by decide
    rw [h64]
    exact Nat.mod_eq_of_lt htq_hi_lt
  have htq_lo_nat : ((a_lo * qinvNeg) * q).toNat = ((a_lo * qinvNeg).toNat * q.toNat) % (2 ^ 64) := by
    rw [BitVec.toNat_mul]
  have hsum_lo_nat : (a_lo + (a_lo * qinvNeg) * q).toNat =
                     (a_lo.toNat + ((a_lo * qinvNeg).toNat * q.toNat) % (2 ^ 64)) % (2 ^ 64) := by
    rw [BitVec.toNat_add, htq_lo_nat]
  -- Exact carry identity: `a_lo + tq_lo = carry * 2^64 + sum_lo`
  have hcarry_id :
      a_lo.toNat + ((a_lo * qinvNeg).toNat * q.toNat) % (2 ^ 64) =
      (if (a_lo + (a_lo * qinvNeg) * q).toNat < a_lo.toNat then 1 else 0) * (2 ^ 64) +
      (a_lo + (a_lo * qinvNeg) * q).toNat := by
    rw [hsum_lo_nat]
    have h1 := a_lo.isLt
    have h2 : ((a_lo * qinvNeg).toNat * q.toNat) % (2 ^ 64) < 2 ^ 64 := Nat.mod_lt _ (by decide)
    by_cases hov : a_lo.toNat + ((a_lo * qinvNeg).toNat * q.toNat) % (2 ^ 64) < 2 ^ 64
    · have hmod : (a_lo.toNat + ((a_lo * qinvNeg).toNat * q.toNat) % (2 ^ 64)) % (2 ^ 64) =
                  a_lo.toNat + ((a_lo * qinvNeg).toNat * q.toNat) % (2 ^ 64) := Nat.mod_eq_of_lt hov
      rw [hmod]
      split <;> omega
    · have hmod : (a_lo.toNat + ((a_lo * qinvNeg).toNat * q.toNat) % (2 ^ 64)) % (2 ^ 64) =
                  a_lo.toNat + ((a_lo * qinvNeg).toNat * q.toNat) % (2 ^ 64) - 2 ^ 64 := by
        have hsub : a_lo.toNat + ((a_lo * qinvNeg).toNat * q.toNat) % (2 ^ 64) =
                    (a_lo.toNat + ((a_lo * qinvNeg).toNat * q.toNat) % (2 ^ 64) - 2 ^ 64) + 2 ^ 64 := by omega
        conv => lhs; rw [hsub]
        rw [Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hmod]
      split <;> omega
  have htotal : a + (a_lo * qinvNeg).toNat * q.toNat =
                (a_hi.toNat + ((a_lo * qinvNeg).toNat * q.toNat) / (2 ^ 64) +
                 (if (a_lo + (a_lo * qinvNeg) * q).toNat < a_lo.toNat then 1 else 0)) * (2 ^ 64) +
                (a_lo + (a_lo * qinvNeg) * q).toNat := by
    have hdm := Nat.div_add_mod ((a_lo * qinvNeg).toNat * q.toNat) (2 ^ 64)
    have hdm' : ((a_lo * qinvNeg).toNat * q.toNat) / (2 ^ 64) * (2 ^ 64) +
                ((a_lo * qinvNeg).toNat * q.toNat) % (2 ^ 64) =
                (a_lo * qinvNeg).toNat * q.toNat := by
      rw [Nat.mul_comm]; exact hdm
    show (a_hi.toNat * 2 ^ 64 + a_lo.toNat) + (a_lo * qinvNeg).toNat * q.toNat = _
    calc (a_hi.toNat * 2 ^ 64 + a_lo.toNat) + (a_lo * qinvNeg).toNat * q.toNat
        = (a_hi.toNat * 2 ^ 64 + a_lo.toNat) +
          (((a_lo * qinvNeg).toNat * q.toNat) / (2 ^ 64) * (2 ^ 64) +
           ((a_lo * qinvNeg).toNat * q.toNat) % (2 ^ 64)) := by rw [hdm']
      _ = (a_hi.toNat * 2 ^ 64 + ((a_lo * qinvNeg).toNat * q.toNat) / (2 ^ 64) * (2 ^ 64)) +
          (a_lo.toNat + ((a_lo * qinvNeg).toNat * q.toNat) % (2 ^ 64)) := by
          rw [Nat.add_assoc, Nat.add_left_comm a_lo.toNat, ← Nat.add_assoc]
      _ = (a_hi.toNat * 2 ^ 64 + ((a_lo * qinvNeg).toNat * q.toNat) / (2 ^ 64) * (2 ^ 64)) +
          ((if (a_lo + (a_lo * qinvNeg) * q).toNat < a_lo.toNat then 1 else 0) * (2 ^ 64) +
           (a_lo + (a_lo * qinvNeg) * q).toNat) := by rw [hcarry_id]
      _ = (a_hi.toNat + ((a_lo * qinvNeg).toNat * q.toNat) / (2 ^ 64) +
           (if (a_lo + (a_lo * qinvNeg) * q).toNat < a_lo.toNat then 1 else 0)) * (2 ^ 64) +
          (a_lo + (a_lo * qinvNeg) * q).toNat := by
          rw [Nat.add_mul, Nat.add_mul, ← Nat.add_assoc]
  have hu_raw : a_hi.toNat + ((a_lo * qinvNeg).toNat * q.toNat) / (2 ^ 64) +
                (if (a_lo + (a_lo * qinvNeg) * q).toNat < a_lo.toNat then 1 else 0) =
                montReduceURaw 64 q.toNat qinvNeg.toNat a := by
    unfold montReduceURaw
    dsimp only
    rw [← ht_eq, htotal]
    have hlt := (a_lo + (a_lo * qinvNeg) * q).isLt
    rw [Nat.mul_comm _ (2 ^ 64), Nat.mul_add_div (by decide : 0 < 2 ^ 64),
        Nat.div_eq_of_lt hlt, Nat.add_zero]
  have hu_lt_2q : montReduceURaw 64 q.toNat qinvNeg.toNat a < 2 * q.toNat :=
    montReduceURaw_lt_two_q spec ha_lt
  have hu_lt_64 : montReduceURaw 64 q.toNat qinvNeg.toNat a < 2 ^ 64 := by omega
  have hu_nat : (a_hi + BitVec.ofNat 64 (((a_lo * qinvNeg).toNat * q.toNat) / U64_MOD_NAT) +
                 if (a_lo + (a_lo * qinvNeg) * q).toNat < a_lo.toNat then 1#64 else 0#64).toNat =
                montReduceURaw 64 q.toNat qinvNeg.toNat a := by
    rw [BitVec.toNat_add, BitVec.toNat_add, htq_hi_nat]
    have hc_nat : (if (a_lo + (a_lo * qinvNeg) * q).toNat < a_lo.toNat then (1#64 : Word64) else 0#64).toNat =
                  if (a_lo + (a_lo * qinvNeg) * q).toNat < a_lo.toNat then 1 else 0 := by
      split <;> decide
    rw [hc_nat]
    have h1 : a_hi.toNat + ((a_lo * qinvNeg).toNat * q.toNat) / (2 ^ 64) < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt h1, hu_raw]
    exact Nat.mod_eq_of_lt hu_lt_64
  unfold montReduceU
  dsimp only
  let u := a_hi + BitVec.ofNat 64 (((a_lo * qinvNeg).toNat * q.toNat) / U64_MOD_NAT) +
           if (a_lo + (a_lo * qinvNeg) * q).toNat < a_lo.toNat then 1#64 else 0#64
  change (if u.toNat ≥ q.toNat then u - q else u).toNat =
         if montReduceURaw 64 q.toNat qinvNeg.toNat a ≥ q.toNat then
           montReduceURaw 64 q.toNat qinvNeg.toNat a - q.toNat
         else montReduceURaw 64 q.toNat qinvNeg.toNat a
  have hu_nat' : u.toNat = montReduceURaw 64 q.toNat qinvNeg.toNat a := hu_nat
  rw [hu_nat']
  by_cases hge : montReduceURaw 64 q.toNat qinvNeg.toNat a ≥ q.toNat
  · simp only [hge, ↓reduceIte]
    rw [BitVec.toNat_sub, hu_nat']
    have hsub_eq : (2 ^ 64 - q.toNat + montReduceURaw 64 q.toNat qinvNeg.toNat a) % 2 ^ 64 =
                   montReduceURaw 64 q.toNat qinvNeg.toNat a - q.toNat := by
      have h1 : 2 ^ 64 - q.toNat + montReduceURaw 64 q.toNat qinvNeg.toNat a =
                (montReduceURaw 64 q.toNat qinvNeg.toNat a - q.toNat) + 2 ^ 64 := by omega
      rw [h1, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
    exact hsub_eq
  · simp only [hge, ↓reduceIte]
    exact hu_nat'

/-! ============================================================================
    Part 6: ML-DSA / Dilithium NTT Butterflies (Cooley-Tukey & Gentleman-Sande)
            and 8-Layer Overflow-Free Coefficient Growth Invariant
    ============================================================================ -/

/-- Forward NTT Cooley-Tukey butterfly using Dilithium Montgomery multiplication:
    `t = montMul(zeta, b)`, `(a + t, a - t)`. -/
def ctButterfly (a b zeta : Int) : Int × Int :=
  let t := dilithiumMontMul zeta b
  (a + t, a - t)

/-- Inverse NTT Gentleman-Sande butterfly using Dilithium Montgomery multiplication:
    `(a + b, montMul(zeta, a - b))`. -/
def gsButterfly (a b zeta : Int) : Int × Int :=
  (a + b, dilithiumMontMul zeta (a - b))

/-- Algebraic soundness of Cooley-Tukey butterfly:
    `a' * R ≡ a * R + zeta * b (mod q)` and `b' * R ≡ a * R - zeta * b (mod q)`. -/
theorem ctButterfly_congruent (a b zeta : Int) :
    let (a', b') := ctButterfly a b zeta
    ModEq DILITHIUM_Q (a' * ((2 ^ 32 : Nat) : Int)) (a * ((2 ^ 32 : Nat) : Int) + zeta * b) ∧
    ModEq DILITHIUM_Q (b' * ((2 ^ 32 : Nat) : Int)) (a * ((2 ^ 32 : Nat) : Int) - zeta * b) := by
  unfold ctButterfly
  dsimp only
  have ht := dilithiumMontReduce_congruent (zeta * b)
  constructor
  · rw [Int.add_mul]
    exact ModEq.add (ModEq.refl DILITHIUM_Q _) ht
  · rw [Int.sub_mul]
    exact ModEq.sub (ModEq.refl DILITHIUM_Q _) ht

/-- Algebraic soundness of Gentleman-Sande butterfly:
    `a' = a + b` and `b' * R ≡ zeta * (a - b) (mod q)`. -/
theorem gsButterfly_congruent (a b zeta : Int) :
    let (a', b') := gsButterfly a b zeta
    a' = a + b ∧
    ModEq DILITHIUM_Q (b' * ((2 ^ 32 : Nat) : Int)) (zeta * (a - b)) := by
  unfold gsButterfly
  dsimp only
  exact ⟨rfl, dilithiumMontReduce_congruent (zeta * (a - b))⟩

/-- Exact butterfly round-trip invertibility:
    composing `gsButterfly` with `ctButterfly` using inverse twiddle `zetaInv`
    (`zetaInv * zeta ≡ R^2 (mod q)`) recovers `(2a, 2b)` modulo `q`! -/
theorem gs_after_ct_invertible {a b zeta zetaInv : Int}
    (hinv : ModEq DILITHIUM_Q (zetaInv * zeta) (((2 ^ 32 : Nat) : Int) * ((2 ^ 32 : Nat) : Int))) :
    let (u, v) := ctButterfly a b zeta
    let (a2, b2) := gsButterfly u v zetaInv
    ModEq DILITHIUM_Q a2 (2 * a) ∧
    ModEq DILITHIUM_Q b2 (2 * b) := by
  unfold ctButterfly gsButterfly
  dsimp only
  constructor
  · have hadd : (a + dilithiumMontMul zeta b) + (a - dilithiumMontMul zeta b) = 2 * a := by omega
    rw [hadd]
    exact ModEq.refl DILITHIUM_Q _
  · have hsub : (a + dilithiumMontMul zeta b) - (a - dilithiumMontMul zeta b) =
                2 * dilithiumMontMul zeta b := by omega
    rw [hsub]
    let R : Int := ((2 ^ 32 : Nat) : Int)
    have h1 : ModEq DILITHIUM_Q
                (dilithiumMontMul zetaInv (2 * dilithiumMontMul zeta b) * R)
                (zetaInv * (2 * dilithiumMontMul zeta b)) :=
      dilithiumMontReduce_congruent _
    have h2 : ModEq DILITHIUM_Q
                ((dilithiumMontMul zetaInv (2 * dilithiumMontMul zeta b) * R) * R)
                ((zetaInv * (2 * dilithiumMontMul zeta b)) * R) :=
      ModEq.mul h1 (ModEq.refl DILITHIUM_Q R)
    have hrearr1 : (zetaInv * (2 * dilithiumMontMul zeta b)) * R =
                   (2 * zetaInv) * (dilithiumMontMul zeta b * R) := by
      calc (zetaInv * (2 * dilithiumMontMul zeta b)) * R
          = zetaInv * ((2 * dilithiumMontMul zeta b) * R) := Int.mul_assoc _ _ _
        _ = zetaInv * (2 * (dilithiumMontMul zeta b * R)) := by rw [Int.mul_assoc]
        _ = (zetaInv * 2) * (dilithiumMontMul zeta b * R) := (Int.mul_assoc _ _ _).symm
        _ = (2 * zetaInv) * (dilithiumMontMul zeta b * R) := by rw [Int.mul_comm zetaInv 2]
    have h3 : ModEq DILITHIUM_Q
                ((2 * zetaInv) * (dilithiumMontMul zeta b * R))
                ((2 * zetaInv) * (zeta * b)) :=
      ModEq.mul (ModEq.refl DILITHIUM_Q _) (dilithiumMontReduce_congruent (zeta * b))
    have hrearr2 : (2 * zetaInv) * (zeta * b) = (2 * b) * (zetaInv * zeta) := by
      calc (2 * zetaInv) * (zeta * b)
          = 2 * (zetaInv * (zeta * b)) := Int.mul_assoc _ _ _
        _ = 2 * ((zetaInv * zeta) * b) := by rw [Int.mul_assoc]
        _ = 2 * (b * (zetaInv * zeta)) := by rw [Int.mul_comm (zetaInv * zeta) b]
        _ = (2 * b) * (zetaInv * zeta) := (Int.mul_assoc _ _ _).symm
    have h4 : ModEq DILITHIUM_Q ((2 * b) * (zetaInv * zeta)) ((2 * b) * (R * R)) :=
      ModEq.mul (ModEq.refl DILITHIUM_Q _) hinv
    have h5 : ModEq DILITHIUM_Q
                ((dilithiumMontMul zetaInv (2 * dilithiumMontMul zeta b) * R) * R)
                (((2 * b) * R) * R) := by
      rw [hrearr1] at h2
      rw [hrearr2] at h3
      have hassoc : (2 * b) * (R * R) = ((2 * b) * R) * R := (Int.mul_assoc _ _ _).symm
      rw [hassoc] at h4
      exact (h2.trans h3).trans h4
    have h6 := modEq_cancel_unit dilithium_R_inv_sound h5
    exact modEq_cancel_unit dilithium_R_inv_sound h6

/-- Coefficient magnitude invariant at ML-DSA NTT layer `L` (`0 ≤ L ≤ 8`):
    `-(L + 1) * q ≤ x ≤ (L + 1) * q`. -/
def NttLayerBound (layer : Nat) (x : Int) : Prop :=
  -((layer + 1 : Nat) : Int) * DILITHIUM_Q ≤ x ∧ x ≤ ((layer + 1 : Nat) : Int) * DILITHIUM_Q

/-- Single-layer inductive invariant for ML-DSA forward NTT (layers `0..7`):
    if `layer < 8`, `a` and `b` satisfy `NttLayerBound layer`, and `|zeta| < q`, then:
    1. Both butterfly outputs satisfy `NttLayerBound (layer + 1)`.
    2. Both butterfly outputs fit in signed 32-bit `i32` (`FitsI32`) without overflow! -/
theorem ctButterfly_preserves_ntt_bound {layer : Nat} (hL : layer < 8)
    {a b zeta : Int}
    (ha : NttLayerBound layer a) (hb : NttLayerBound layer b)
    (hz_lo : -DILITHIUM_Q < zeta) (hz_hi : zeta < DILITHIUM_Q) :
    let (a', b') := ctButterfly a b zeta
    NttLayerBound (layer + 1) a' ∧
    NttLayerBound (layer + 1) b' ∧
    FitsI32 a' ∧ FitsI32 b' := by
  unfold ctButterfly
  dsimp only
  have hb_i31 : -((2 ^ 31 : Nat) : Int) < b ∧ b < ((2 ^ 31 : Nat) : Int) := by
    unfold NttLayerBound DILITHIUM_Q at hb
    have h31 : ((2 ^ 31 : Nat) : Int) = 2147483648 := by decide
    have h9 : ((layer + 1 : Nat) : Int) ≤ 8 := by omega
    have hlo' : -8 * (8380417 : Int) ≤ -((layer + 1 : Nat) : Int) * 8380417 := by
      have : ((layer + 1 : Nat) : Int) * 8380417 ≤ 8 * 8380417 :=
        Int.mul_le_mul_of_nonneg_right h9 (by decide)
      omega
    have hhi' : ((layer + 1 : Nat) : Int) * 8380417 ≤ 8 * 8380417 :=
      Int.mul_le_mul_of_nonneg_right h9 (by decide)
    omega
  have ht := dilithiumMontMul_product_sound (x := b) (y := zeta) hb_i31.1 hb_i31.2 hz_lo hz_hi
  have ht_comm : dilithiumMontMul zeta b = dilithiumMontMul b zeta := by
    unfold dilithiumMontMul montMulS
    rw [Int.mul_comm zeta b]
  rw [ht_comm]
  unfold NttLayerBound FitsI32 I32_MIN_INT I32_MAX_INT DILITHIUM_Q at *
  have hstep_lo : -((layer + 1 + 1 : Nat) : Int) * 8380417 =
                  -((layer + 1 : Nat) : Int) * 8380417 - 8380417 := by omega
  have hstep_hi : ((layer + 1 + 1 : Nat) : Int) * 8380417 =
                  ((layer + 1 : Nat) : Int) * 8380417 + 8380417 := by omega
  have hmax : ((layer + 1 + 1 : Nat) : Int) * 8380417 ≤ 9 * 8380417 := by
    have : ((layer + 1 + 1 : Nat) : Int) ≤ 9 := by omega
    exact Int.mul_le_mul_of_nonneg_right this (by decide)
  have hmin : -9 * (8380417 : Int) ≤ -((layer + 1 + 1 : Nat) : Int) * 8380417 := by
    omega
  refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

/-- End-to-end 8-layer ML-DSA NTT post-condition:
    any coefficient satisfying `NttLayerBound 8` (`|x| ≤ 9 * q = 75,423,753`) satisfies
    `FitsI32 x` AND `x ≤ DILITHIUM_REDUCE32_MAX_A`, so `dilithiumFreeze x = x % q`! -/
theorem ntt_layer8_freeze_sound {x : Int} (hx : NttLayerBound 8 x) :
    FitsI32 x ∧
    x ≤ DILITHIUM_REDUCE32_MAX_A ∧
    dilithiumFreeze x = x % DILITHIUM_Q := by
  unfold NttLayerBound DILITHIUM_Q at hx
  have hfit : FitsI32 x := by
    unfold FitsI32 I32_MIN_INT I32_MAX_INT
    omega
  have hle : x ≤ DILITHIUM_REDUCE32_MAX_A := by
    unfold DILITHIUM_REDUCE32_MAX_A
    omega
  have hfr := dilithiumFreeze_eq_emod hfit.1 hle
  exact ⟨hfit, hle, hfr.1⟩

/-! ============================================================================
    Part 7: Compiler IR Operational Semantics & `@cryptosafe` / DOIT
            Constant-Time Lowering Pass (`fast_rem_bounds.zed` & `cryptosafe_doit.zed`)
    ============================================================================ -/

/-- Abstract x86-64 / ARM64 machine opcode class for DOIT/DIT constant-time auditing
    (mirrors `zed/backend/mop_verify/cryptosafe_doit.zed`). -/
inductive MachineOp where
  | imul32
  | imul64
  | umulhi64
  | add
  | sub
  | sar
  | shr
  | bitAnd
  | cmov
  | sext32to64
  | trunc64to32
  | idiv
  | udiv
  | secretBranch
  deriving DecidableEq, Repr

/-- DOIT / DIT constant-time opcode admissibility:
    variable-time division (`idiv`, `udiv`) and secret-dependent branches are forbidden on `#secret`
    operands; all constant-time ALU/multiply/shift/cmov ops are admitted. -/
def isDoitConstantTimeOp : MachineOp → Bool
  | .imul32 | .imul64 | .umulhi64 | .add | .sub | .sar | .shr
  | .bitAnd | .cmov | .sext32to64 | .trunc64to32 => true
  | .idiv | .udiv | .secretBranch => false

/-- Whole-plan DOIT constant-time check: every emitted instruction must be DOIT-admissible. -/
def planIsConstantTime (ops : List MachineOp) : Bool :=
  ops.all isDoitConstantTimeOp

/-- High-level modular-reduction IR operation before backend lowering. -/
inductive ModReduceKind where
  | dilithiumMont32
  | dilithiumFreeze32
  | barrettU64 (q mu : Word64) (s : Nat)
  | montgomeryU64 (q qinvNeg : Word64)
  | genericRemU64 (q : Word64)
  deriving DecidableEq, Repr

/-- A single modular-reduction IR site in a function, tagged with `@cryptosafe` / `#secret`. -/
structure ModReduceSite where
  kind : ModReduceKind
  fnCryptosafe : Bool
  secretOperand : Bool
  deriving DecidableEq, Repr

/-- Lowering strategy selected by the backend fast-rem pass. -/
inductive LoweredModPlan where
  | emitDilithiumMont32 (ops : List MachineOp)
  | emitDilithiumFreeze32 (ops : List MachineOp)
  | emitBarrettU64 (q mu : Word64) (s : Nat) (ops : List MachineOp)
  | emitMontU64 (q qinvNeg : Word64) (ops : List MachineOp)
  | emitSlowUdiv (q : Word64) (ops : List MachineOp)
  | rejectNonConstantTime
  deriving DecidableEq, Repr

/-- Exact instruction templates emitted for each constant-time lowering strategy. -/
def OPS_DILITHIUM_MONT32 : List MachineOp :=
  [.trunc64to32, .imul32, .sext32to64, .imul64, .sub, .sar, .trunc64to32]

def OPS_DILITHIUM_FREEZE32 : List MachineOp :=
  [.add, .sar, .imul32, .sub, .sar, .bitAnd, .add]

def OPS_BARRETT_U64 : List MachineOp :=
  [.umulhi64, .shr, .imul64, .sub, .sub, .cmov]

def OPS_MONT_U64 : List MachineOp :=
  [.imul64, .imul64, .umulhi64, .add, .cmov, .add, .add, .sub, .cmov]

def OPS_SLOW_UDIV : List MachineOp :=
  [.udiv]

/-- Executable verifier for `BarrettUSpec q (64 + s) mu` used by the lowering pass. -/
def checkBarrettU64Spec (q mu : Word64) (s : Nat) : Bool :=
  decide (2 ≤ q.toNat ∧ s ≤ 64 ∧ mu.toNat = (2 ^ (64 + s)) / q.toNat)

/-- Executable verifier for `UnsignedMontSpec 64 q qinvNeg` with `2 * q ≤ 2^64`. -/
def checkMontU64Spec (q qinvNeg : Word64) : Bool :=
  decide (1 < q.toNat ∧ q.toNat % 2 = 1 ∧ 2 * q.toNat ≤ 2 ^ 64 ∧
          (q.toNat * qinvNeg.toNat) % (2 ^ 64) = 2 ^ 64 - 1)

/-- Backend modular-reduction lowering pass (`lowerModReduceSite`):
    emits verified constant-time Barrett/Montgomery sequences whenever valid, and fails closed
    with `.rejectNonConstantTime` if a `@cryptosafe` or `#secret` site would require `udiv`. -/
def lowerModReduceSite (site : ModReduceSite) : LoweredModPlan :=
  match site.kind with
  | .dilithiumMont32 =>
      .emitDilithiumMont32 OPS_DILITHIUM_MONT32
  | .dilithiumFreeze32 =>
      .emitDilithiumFreeze32 OPS_DILITHIUM_FREEZE32
  | .barrettU64 q mu s =>
      if checkBarrettU64Spec q mu s then
        .emitBarrettU64 q mu s OPS_BARRETT_U64
      else if site.fnCryptosafe || site.secretOperand then
        .rejectNonConstantTime
      else
        .emitSlowUdiv q OPS_SLOW_UDIV
  | .montgomeryU64 q qinvNeg =>
      if checkMontU64Spec q qinvNeg then
        .emitMontU64 q qinvNeg OPS_MONT_U64
      else
        .rejectNonConstantTime
  | .genericRemU64 q =>
      if site.fnCryptosafe || site.secretOperand then
        .rejectNonConstantTime
      else
        .emitSlowUdiv q OPS_SLOW_UDIV

/-- Extract the emitted machine opcode list from an accepted `LoweredModPlan`. -/
def planOps : LoweredModPlan → List MachineOp
  | .emitDilithiumMont32 ops => ops
  | .emitDilithiumFreeze32 ops => ops
  | .emitBarrettU64 _ _ _ ops => ops
  | .emitMontU64 _ _ ops => ops
  | .emitSlowUdiv _ ops => ops
  | .rejectNonConstantTime => []

/-- Theorem: every constant-time template satisfies `planIsConstantTime`. -/
theorem ct_templates_constant_time :
    planIsConstantTime OPS_DILITHIUM_MONT32 = true ∧
    planIsConstantTime OPS_DILITHIUM_FREEZE32 = true ∧
    planIsConstantTime OPS_BARRETT_U64 = true ∧
    planIsConstantTime OPS_MONT_U64 = true := by
  decide

/-- Main DOIT Constant-Time Non-Interference Theorem:
    for ANY `@cryptosafe` or `#secret` site, `lowerModReduceSite` NEVER emits a variable-time
    instruction (`udiv`/`idiv`/`secretBranch`) — every accepted plan is 100% constant-time! -/
theorem lowerModReduceSite_doit_constant_time (site : ModReduceSite)
    (hsec : site.fnCryptosafe = true ∨ site.secretOperand = true) :
    planIsConstantTime (planOps (lowerModReduceSite site)) = true := by
  have hflag : (site.fnCryptosafe || site.secretOperand) = true := by
    cases hsec with
    | inl h => simp [h]
    | inr h => simp [h]
  unfold lowerModReduceSite
  cases hkind : site.kind with
  | dilithiumMont32 => simp [planOps, planIsConstantTime, OPS_DILITHIUM_MONT32, isDoitConstantTimeOp]
  | dilithiumFreeze32 => simp [planOps, planIsConstantTime, OPS_DILITHIUM_FREEZE32, isDoitConstantTimeOp]
  | barrettU64 q mu s =>
    dsimp only
    by_cases hchk : checkBarrettU64Spec q mu s = true
    · simp [hchk, planOps, planIsConstantTime, OPS_BARRETT_U64, isDoitConstantTimeOp]
    · simp [hchk, hflag, planOps, planIsConstantTime]
  | montgomeryU64 q qinvNeg =>
    dsimp only
    by_cases hchk : checkMontU64Spec q qinvNeg = true
    · simp [hchk, planOps, planIsConstantTime, OPS_MONT_U64, isDoitConstantTimeOp]
    · simp [hchk, planOps, planIsConstantTime]
  | genericRemU64 q =>
    simp [hflag, planOps, planIsConstantTime]

/-- Fail-closed security theorem: a generic runtime remainder on a `@cryptosafe` or `#secret`
    operand is ALWAYS rejected with `.rejectNonConstantTime`. -/
theorem lowerModReduceSite_fail_closed (q : Word64) (cs sec : Bool)
    (h : cs = true ∨ sec = true) :
    lowerModReduceSite ⟨.genericRemU64 q, cs, sec⟩ = .rejectNonConstantTime := by
  unfold lowerModReduceSite
  cases h with
  | inl h1 => simp [h1]
  | inr h2 => simp [h2]

/-- End-to-end semantic soundness of `lowerModReduceSite` for `barrettU64`:
    whenever `lowerModReduceSite` emits `.emitBarrettU64 q mu s ops`, the hardware evaluator
    `bvBarrettU64Umulhi a q mu s` equals `a.toNat % q.toNat` for ALL `a : Word64`! -/
theorem lowerModReduceSite_barrettU64_sound (q mu : Word64) (s : Nat) (cs sec : Bool)
    (ops : List MachineOp)
    (hplan : lowerModReduceSite ⟨.barrettU64 q mu s, cs, sec⟩ = .emitBarrettU64 q mu s ops)
    (a : Word64) :
    (bvBarrettU64Umulhi a q mu s).toNat = a.toNat % q.toNat := by
  unfold lowerModReduceSite at hplan
  dsimp only at hplan
  by_cases hchk : checkBarrettU64Spec q mu s = true
  · unfold checkBarrettU64Spec at hchk
    have hprop : 2 ≤ q.toNat ∧ s ≤ 64 ∧ mu.toNat = (2 ^ (64 + s)) / q.toNat :=
      of_decide_eq_true hchk
    exact bvBarrettU64Umulhi_sound a q mu s ⟨hprop.1, hprop.2.2⟩
  · simp only [hchk, Bool.false_eq_true, ↓reduceIte] at hplan
    split at hplan <;> cases hplan

/-- End-to-end semantic soundness of `lowerModReduceSite` for `montgomeryU64`:
    whenever `lowerModReduceSite` emits `.emitMontU64 q qinvNeg ops`, the hardware evaluator
    `bvMontReduceU64 a_lo a_hi q qinvNeg` equals `montReduceU 64 q qinvNeg (a_hi * 2^64 + a_lo)`
    for ALL `a_lo, a_hi : Word64` with `a_hi.toNat < q.toNat`! -/
theorem lowerModReduceSite_montU64_sound (q qinvNeg : Word64) (cs sec : Bool)
    (ops : List MachineOp)
    (hplan : lowerModReduceSite ⟨.montgomeryU64 q qinvNeg, cs, sec⟩ = .emitMontU64 q qinvNeg ops)
    (a_lo a_hi : Word64) (ha_hi_lt : a_hi.toNat < q.toNat) :
    (bvMontReduceU64 a_lo a_hi q qinvNeg).toNat =
      montReduceU 64 q.toNat qinvNeg.toNat (a_hi.toNat * 2 ^ 64 + a_lo.toNat) ∧
    (bvMontReduceU64 a_lo a_hi q qinvNeg).toNat < q.toNat ∧
    ((bvMontReduceU64 a_lo a_hi q qinvNeg).toNat * (2 ^ 64)) % q.toNat =
      (a_hi.toNat * 2 ^ 64 + a_lo.toNat) % q.toNat := by
  unfold lowerModReduceSite at hplan
  dsimp only at hplan
  by_cases hchk : checkMontU64Spec q qinvNeg = true
  · unfold checkMontU64Spec at hchk
    have hprop : 1 < q.toNat ∧ q.toNat % 2 = 1 ∧ 2 * q.toNat ≤ 2 ^ 64 ∧
                 (q.toNat * qinvNeg.toNat) % (2 ^ 64) = 2 ^ 64 - 1 :=
      of_decide_eq_true hchk
    have hspec : UnsignedMontSpec 64 q.toNat qinvNeg.toNat :=
      ⟨by decide, hprop.1, q.isLt, hprop.2.1, qinvNeg.isLt, hprop.2.2.2⟩
    have heq := bvMontReduceU64_sound a_lo a_hi q qinvNeg hspec hprop.2.2.1 ha_hi_lt
    have ha_lt : a_hi.toNat * 2 ^ 64 + a_lo.toNat < 2 ^ 64 * q.toNat := by
      have h1 : (a_hi.toNat + 1) * 2 ^ 64 ≤ q.toNat * 2 ^ 64 := Nat.mul_le_mul_right (2 ^ 64) ha_hi_lt
      have h2 := a_lo.isLt
      rw [Nat.add_mul, Nat.one_mul] at h1
      rw [Nat.mul_comm (2 ^ 64) q.toNat]
      omega
    have hsound := montReduceU_sound hspec ha_lt
    rw [← heq] at hsound
    exact ⟨heq, hsound.1, hsound.2⟩
  · simp only [hchk, Bool.false_eq_true, ↓reduceIte] at hplan
    cases hplan

/-! ============================================================================
    Part 8: Constructive Negative-Control Counterexample Theorems (`¬ ...`)
    ============================================================================ -/

/-- Counterexample 1: Even moduli (`q = 4`) have NO Montgomery inverse modulo `2^32`. -/
theorem ce_even_modulus_no_mont_inv :
    ¬ ∃ qinv : Nat, (4 * qinv) % (2 ^ 32) = 1 := by
  rintro ⟨qinv, h⟩
  have h2 : ((4 * qinv) % (2 ^ 32)) % 2 = 1 % 2 := by rw [h]
  have hdvd : 2 ∣ (2 ^ 32 : Nat) := ⟨2 ^ 31, by decide⟩
  rw [Nat.mod_mod_of_dvd _ hdvd] at h2
  omega

/-- Counterexample 2: Wrong Montgomery inverse (`58728448 ≠ 58728449`) breaks exact
    divisibility by `2^32` for Dilithium `q = 8380417` at `a = 1`. -/
theorem ce_wrong_qinv_breaks_divisibility :
    ¬ ((1 - swrap32 (1 * 58728448) * DILITHIUM_Q) % ((2 ^ 32 : Nat) : Int) = 0) := by
  decide

/-- Counterexample 3: Sharp upper boundary of Dilithium `montgomery_reduce`:
    at `a = 2^31 * q` (just 1 step outside `a < 2^31 * q`), `dilithiumMontReduce a = q`
    violates the strict `< q` output invariant! -/
theorem ce_dilithium_mont_boundary_not_strict_lt :
    dilithiumMontReduce (((2 ^ 31 : Nat) : Int) * DILITHIUM_Q) = DILITHIUM_Q ∧
    ¬ (dilithiumMontReduce (((2 ^ 31 : Nat) : Int) * DILITHIUM_Q) < DILITHIUM_Q) := by
  decide

/-- Counterexample 4: Sharp upper boundary of Dilithium `reduce32`:
    at `a = 2143289344 = 2^31 - 2^22` (just 1 above `DILITHIUM_REDUCE32_MAX_A`),
    `a + 2^22` overflows signed `i32` AND hardware `bvDilithiumReduce32` diverges from math! -/
theorem ce_dilithium_reduce32_overflows_i32_at_boundary :
    ¬ FitsI32 (2143289344 + DILITHIUM_REDUCE32_HALF) ∧
    (bvDilithiumReduce32 (BitVec.ofInt 32 2143289344)).toInt ≠ dilithiumReduce32 2143289344 := by
  constructor
  · unfold FitsI32 I32_MIN_INT I32_MAX_INT DILITHIUM_REDUCE32_HALF; omega
  · decide

/-- Counterexample 5: Raw unsigned Barrett `barrettReduceURaw` can produce `r ≥ q`,
    proving that conditional subtraction (`csubq`) is strictly necessary for `[0, q)`. -/
theorem ce_raw_barrett_needs_csubq :
    ∃ a : Nat, a < 2 ^ 54 ∧
      DILITHIUM_Q_NAT ≤ barrettReduceURaw DILITHIUM_Q_NAT 54 DILITHIUM_BARRETT_MU54 a := by
  refine ⟨DILITHIUM_Q_NAT, by decide, by decide⟩

/-- Counterexample 6: Naive single-multiply 64-bit Barrett with `k = 46` (`mu46 = 2^46 / q = 8396807`)
    overflows `u64` at `a = (q - 1)^2`, proving `umulhi64` (`k = 86`) is strictly necessary for `q^2`! -/
theorem ce_naive_u64_barrett46_overflows :
    ¬ FitsU64 (((DILITHIUM_Q_NAT - 1) * (DILITHIUM_Q_NAT - 1)) * ((2 ^ 46) / DILITHIUM_Q_NAT)) := by
  unfold FitsU64 U64_MOD_NAT DILITHIUM_Q_NAT
  decide

/-- Counterexample 7: `caddqMath` fails to produce a non-negative residue when `a < -q`. -/
theorem ce_caddq_fails_below_neg_q :
    caddqMath (-DILITHIUM_Q - 1) DILITHIUM_Q < 0 := by
  decide

/-- Counterexample 8: Variable-time `idiv` and `udiv` are rejected by DOIT constant-time policy. -/
theorem ce_doit_rejects_div_and_secret_branch :
    isDoitConstantTimeOp .idiv = false ∧
    isDoitConstantTimeOp .udiv = false ∧
    isDoitConstantTimeOp .secretBranch = false := by
  decide

/-! ============================================================================
    Part 9: Concrete Odd-Modulus Instantiations (`8380417`, `3329`, `998244353`, `1000000007`)
            & Kernel-Checked Executable Witnesses (`decide`)
    ============================================================================ -/

/-- ML-KEM / Kyber prime `q = 3329` Montgomery constants. -/
def KYBER_Q : Int := 3329
def KYBER_QINV32 : Int := 1806234369
def KYBER_QINV64_NEG : Nat := 14119045929652129023

/-- NTT prime `p = 998244353` (used in `zed/backend/wasm_full/corpus_fft.zed`) constants. -/
def NTT998_Q : Nat := 998244353
def NTT998_QINV64_NEG : Nat := 17450252288407896063
def NTT998_BARRETT_MU93 : Nat := 9920937979283557438 -- floor(2^93 / 998244353)

/-- Standard 30-bit prime `p = 1000000007` constants. -/
def P1E9_7_Q : Nat := 1000000007
def P1E9_7_QINV64_NEG : Nat := 4947476124452486217

/-- Verified `SignedMontSpec 32` for ML-KEM / Kyber `q = 3329`. -/
theorem kyber_signedMontSpec32 : SignedMontSpec 32 KYBER_Q KYBER_QINV32 :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Verified `UnsignedMontSpec 64` for ML-KEM / Kyber `q = 3329`. -/
theorem kyber_unsignedMontSpec64 : UnsignedMontSpec 64 3329 KYBER_QINV64_NEG :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Verified `UnsignedMontSpec 64` for NTT prime `p = 998244353` (`corpus_fft.zed`). -/
theorem ntt998_unsignedMontSpec64 : UnsignedMontSpec 64 NTT998_Q NTT998_QINV64_NEG :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Verified `BarrettUSpec` for NTT prime `p = 998244353` at `k = 64 + 29 = 93`. -/
theorem ntt998_barrett93_spec : BarrettUSpec NTT998_Q (64 + 29) NTT998_BARRETT_MU93 :=
  ⟨by decide, by decide⟩

/-- Verified `UnsignedMontSpec 64` for `p = 1000000007`. -/
theorem p1e9_7_unsignedMontSpec64 : UnsignedMontSpec 64 P1E9_7_Q P1E9_7_QINV64_NEG :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Universal `bvBarrettU64Umulhi` exactness theorem instantiated for Dilithium `q = 8380417` (`s = 22`). -/
theorem bvBarrettU64_dilithium_exact (a : Word64) :
    (bvBarrettU64Umulhi a (BitVec.ofNat 64 DILITHIUM_Q_NAT)
                          (BitVec.ofNat 64 DILITHIUM_BARRETT_MU86) 22).toNat =
      a.toNat % DILITHIUM_Q_NAT := by
  have hspec : BarrettUSpec (BitVec.ofNat 64 DILITHIUM_Q_NAT).toNat (64 + 22)
                            (BitVec.ofNat 64 DILITHIUM_BARRETT_MU86).toNat := by
    refine ⟨by decide, by decide⟩
  simpa [DILITHIUM_Q_NAT] using
    bvBarrettU64Umulhi_sound a (BitVec.ofNat 64 DILITHIUM_Q_NAT)
                               (BitVec.ofNat 64 DILITHIUM_BARRETT_MU86) 22 hspec

/-- Universal `bvBarrettU64Umulhi` exactness theorem instantiated for `corpus_fft.zed` prime `p = 998244353` (`s = 29`). -/
theorem bvBarrettU64_ntt998_exact (a : Word64) :
    (bvBarrettU64Umulhi a (BitVec.ofNat 64 NTT998_Q)
                          (BitVec.ofNat 64 NTT998_BARRETT_MU93) 29).toNat =
      a.toNat % NTT998_Q := by
  have hspec : BarrettUSpec (BitVec.ofNat 64 NTT998_Q).toNat (64 + 29)
                            (BitVec.ofNat 64 NTT998_BARRETT_MU93).toNat := by
    refine ⟨by decide, by decide⟩
  simpa [NTT998_Q] using
    bvBarrettU64Umulhi_sound a (BitVec.ofNat 64 NTT998_Q)
                               (BitVec.ofNat 64 NTT998_BARRETT_MU93) 29 hspec

/-- Binary modular exponentiation (`O(log exp)` steps) for kernel-checked primitive root witnesses. -/
def modPowAux (fuel base exp acc m : Nat) : Nat :=
  match fuel with
  | 0 => acc
  | f + 1 =>
    if exp == 0 then acc
    else
      let acc' := if exp % 2 == 1 then (acc * base) % m else acc
      let base' := (base * base) % m
      modPowAux f base' (exp / 2) acc' m

def modPow (base exp m : Nat) : Nat :=
  modPowAux 64 (base % m) exp (1 % m) m

/-- Kernel-checked executable witness suite (`decide`) covering:
    1. Hensel lifting `computeModInv32 DILITHIUM_Q = 58728449`
    2. Primitive 512th root of unity `1753^256 ≡ -1 (mod q)` and `1753^512 ≡ 1 (mod q)`
    3. `bvDilithiumMontReduce`, `bvDilithiumReduce32`, `bvDilithiumCaddq`, `bvDilithiumFreeze`
    4. `bvBarrettU64Umulhi` on `a = (q - 1)^2` and `a = 2^64 - 1`
    5. `bvMontReduceU64` on `p = 998244353` and `p = 1000000007`
    6. Compiler `@cryptosafe` lowering pass dispatch and fail-closed rejection -/
theorem witness_dilithium_montgomery_barrett_suite :
    computeModInv32 DILITHIUM_Q = DILITHIUM_QINV ∧
    modPow DILITHIUM_ZETA 256 DILITHIUM_Q_NAT = DILITHIUM_Q_NAT - 1 ∧
    modPow DILITHIUM_ZETA 512 DILITHIUM_Q_NAT = 1 ∧
    (bvDilithiumMontReduce (BitVec.ofInt 64 (1753 * DILITHIUM_R2_MOD_Q))).toInt % DILITHIUM_Q =
      (1753 * DILITHIUM_R_MOD_Q) % DILITHIUM_Q ∧
    (bvDilithiumReduce32 (BitVec.ofInt 32 (-2147483648))).toInt = -2096896 ∧
    (bvDilithiumReduce32 (BitVec.ofInt 32 2143289343)).toInt = 6283008 ∧
    (bvDilithiumFreeze (BitVec.ofInt 32 (-1))).toInt = DILITHIUM_Q - 1 ∧
    (bvDilithiumFreeze (BitVec.ofInt 32 2143289343)).toInt = 2143289343 % DILITHIUM_Q ∧
    (bvBarrettU64Umulhi (BitVec.ofNat 64 ((DILITHIUM_Q_NAT - 1) * (DILITHIUM_Q_NAT - 1)))
                        (BitVec.ofNat 64 DILITHIUM_Q_NAT)
                        (BitVec.ofNat 64 DILITHIUM_BARRETT_MU86) 22).toNat = 1 ∧
    (bvBarrettU64Umulhi (BitVec.allOnes 64)
                        (BitVec.ofNat 64 DILITHIUM_Q_NAT)
                        (BitVec.ofNat 64 DILITHIUM_BARRETT_MU86) 22).toNat =
      (2 ^ 64 - 1) % DILITHIUM_Q_NAT ∧
    (bvMontReduceU64 (BitVec.ofNat 64 123456789) (BitVec.ofNat 64 42)
                     (BitVec.ofNat 64 NTT998_Q) (BitVec.ofNat 64 NTT998_QINV64_NEG)).toNat =
      montReduceU 64 NTT998_Q NTT998_QINV64_NEG (42 * 2 ^ 64 + 123456789) ∧
    lowerModReduceSite ⟨.dilithiumMont32, true, true⟩ = .emitDilithiumMont32 OPS_DILITHIUM_MONT32 ∧
    lowerModReduceSite ⟨.genericRemU64 (BitVec.ofNat 64 DILITHIUM_Q_NAT), true, false⟩ =
      .rejectNonConstantTime := by
  decide

/-! ============================================================================
    Part 10: Zero-Trust Kernel Verification Audit (`#guard_msgs` + `#print axioms`)
    ============================================================================ -/

end ZedVerify.DilithiumMontgomeryFastRemSound

/--
info: 'ZedVerify.DilithiumMontgomeryFastRemSound.montReduceU_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DilithiumMontgomeryFastRemSound.montReduceU_sound

/--
info: 'ZedVerify.DilithiumMontgomeryFastRemSound.montReduceS_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DilithiumMontgomeryFastRemSound.montReduceS_bounds

/--
info: 'ZedVerify.DilithiumMontgomeryFastRemSound.montReduceS_no_overflow_2W' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DilithiumMontgomeryFastRemSound.montReduceS_no_overflow_2W

/--
info: 'ZedVerify.DilithiumMontgomeryFastRemSound.computeModInv64_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DilithiumMontgomeryFastRemSound.computeModInv64_sound

/--
info: 'ZedVerify.DilithiumMontgomeryFastRemSound.exists_unsignedMontSpec64' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DilithiumMontgomeryFastRemSound.exists_unsignedMontSpec64

/--
info: 'ZedVerify.DilithiumMontgomeryFastRemSound.barrettReduceU_eq_mod' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DilithiumMontgomeryFastRemSound.barrettReduceU_eq_mod

/--
info: 'ZedVerify.DilithiumMontgomeryFastRemSound.bvDilithiumMontReduce_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DilithiumMontgomeryFastRemSound.bvDilithiumMontReduce_sound

/--
info: 'ZedVerify.DilithiumMontgomeryFastRemSound.bvDilithiumFreeze_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DilithiumMontgomeryFastRemSound.bvDilithiumFreeze_sound

/--
info: 'ZedVerify.DilithiumMontgomeryFastRemSound.bvBarrettU64Umulhi_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DilithiumMontgomeryFastRemSound.bvBarrettU64Umulhi_sound

/--
info: 'ZedVerify.DilithiumMontgomeryFastRemSound.bvMontReduceU64_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DilithiumMontgomeryFastRemSound.bvMontReduceU64_sound

/--
info: 'ZedVerify.DilithiumMontgomeryFastRemSound.ctButterfly_preserves_ntt_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DilithiumMontgomeryFastRemSound.ctButterfly_preserves_ntt_bound

/--
info: 'ZedVerify.DilithiumMontgomeryFastRemSound.lowerModReduceSite_doit_constant_time' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.DilithiumMontgomeryFastRemSound.lowerModReduceSite_doit_constant_time

/--
info: 'ZedVerify.DilithiumMontgomeryFastRemSound.witness_dilithium_montgomery_barrett_suite' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.DilithiumMontgomeryFastRemSound.witness_dilithium_montgomery_barrett_suite
