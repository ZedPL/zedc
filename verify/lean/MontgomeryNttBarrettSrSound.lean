/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Barrett / Montgomery Constant-Modulus Strength Reduction (`x % C` via Multiply-High + Shift-Sub)
  and Power-of-2 NTT Butterfly Shift Fusion Soundness
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/MontgomeryNttBarrettSrSound.lean

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  pure kernel-checked formal proofs covering:

    Part 1 — Machine Arithmetic (`Word32`/`Word64`/`Word128`), Power-of-2 Shifts & Bitmasks,
             Modular Congruence Algebra, and Overflow-Free Range Predicates
    Part 2 — Constant-Modulus Barrett & Granlund-Montgomery Strength Reduction
             (`x % C` via Multiply-High + Shift-Sub, 0/1/2-Fixup Exactness, Signed Centered Barrett)
    Part 3 — Montgomery Constant-Modulus Strength Reduction (`a * R^-1 mod C`):
             Arbitrary Odd Modulus, Divisibility, Congruence, Canonical Bounds, Domain Round-Trip,
             and Bit-Exact `BitVec 64` Lowering (`R = 2^32`, `C < 2^31`)
    Part 4 — Power-of-2 NTT Butterfly Shift Fusion Soundness:
             Cooley-Tukey & Gentleman-Sande Butterflies, Lazy Harvey Bounds,
             Bitmask/Shift Index Fusion, Odd-Modulus Halving Shift Fusion (`x * 2^-1 mod q`),
             and Multi-Stage Inverse-NTT `2^(-k)` Shift Fusion
    Part 5 — Mechanized Compiler IR Operational Semantics & Guarded Strength-Reduction /
             NTT Butterfly Shift-Fusion Lowering Pass (`@cryptosafe` DOIT Constant-Time Invariant)
    Part 6 — Constructive Negative-Control Counterexample & Boundary Theorems (`¬ ...`)
             Proving Every Side Condition Is Strictly Necessary
    Part 7 — Concrete Cryptographic & NTT Prime Instantiations
             (`q = 3329`, `8380417`, `998244353`, `1000000007`) & Kernel-Checked `decide` Witnesses
    Part 8 — Zero-Trust Kernel Verification Audit (`#guard_msgs` + `#print axioms`)

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/MontgomeryNttBarrettSrSound.lean
-/

namespace ZedVerify.MontgomeryNttBarrettSrSound

/-! ============================================================================
    Part 1: Machine Arithmetic (`Word32`/`Word64`/`Word128`), Power-of-2 Shifts
            & Bitmasks, Modular Congruence Algebra, and Range Predicates
    ============================================================================ -/

/-- Exact 32-bit machine word. -/
abbrev Word32 := BitVec 32

/-- Exact 64-bit machine word. -/
abbrev Word64 := BitVec 64

/-- Exact 128-bit machine word (wide intermediate products). -/
abbrev Word128 := BitVec 128

/-- Unsigned width moduli as `Nat`. -/
def U16_MOD : Nat := 2 ^ 16
def U31_MOD : Nat := 2 ^ 31
def U32_MOD : Nat := 2 ^ 32
def U64_MOD : Nat := 2 ^ 64

/-- Unsigned range predicates. -/
def FitsU16 (n : Nat) : Prop := n < U16_MOD
def FitsU31 (n : Nat) : Prop := n < U31_MOD
def FitsU32 (n : Nat) : Prop := n < U32_MOD
def FitsU64 (n : Nat) : Prop := n < U64_MOD

/-- Unsigned 64x64 -> high 64 bits (`umulhi64`, x86-64 `mul` RDX output). -/
def umulhi64 (a b : Word64) : Word64 :=
  BitVec.ofNat 64 ((a.toNat * b.toNat) / U64_MOD)

/-- Unsigned 32x32 -> high 32 bits (`umulhi32`). -/
def umulhi32 (a b : Word32) : Word32 :=
  BitVec.ofNat 32 ((a.toNat * b.toNat) / U32_MOD)

/-- Modular congruence relation on `Nat`. -/
def ModEq (m a b : Nat) : Prop := a % m = b % m

theorem modEq_refl (m a : Nat) : ModEq m a a := rfl

theorem modEq_symm {m a b : Nat} (h : ModEq m a b) : ModEq m b a := h.symm

theorem modEq_trans {m a b c : Nat} (h1 : ModEq m a b) (h2 : ModEq m b c) : ModEq m a c :=
  h1.trans h2

theorem modEq_add {m a b c d : Nat} (h1 : ModEq m a b) (h2 : ModEq m c d) :
    ModEq m (a + c) (b + d) := by
  unfold ModEq at *
  rw [Nat.add_mod, h1, h2, ← Nat.add_mod]

theorem modEq_mul {m a b c d : Nat} (h1 : ModEq m a b) (h2 : ModEq m c d) :
    ModEq m (a * c) (b * d) := by
  unfold ModEq at *
  rw [Nat.mul_mod, h1, h2, ← Nat.mul_mod]

theorem modEq_add_mul_right (m a k : Nat) : ModEq m (a + k * m) a := by
  unfold ModEq
  exact Nat.add_mul_mod_self_right a k m

theorem modEq_add_mul_left (m a k : Nat) : ModEq m (a + m * k) a := by
  unfold ModEq
  exact Nat.add_mul_mod_self_left a m k

/-- Exact correspondence between unsigned right shift on `Nat` and division by `2^k`. -/
theorem nat_shr_eq_div_pow (x k : Nat) : x >>> k = x / 2 ^ k :=
  Nat.shiftRight_eq_div_pow x k

/-- Exact correspondence between left shift on `Nat` and multiplication by `2^k`. -/
theorem nat_shl_eq_mul_pow (x k : Nat) : x <<< k = x * 2 ^ k :=
  Nat.shiftLeft_eq x k

/-- Exact correspondence between bitmask `x &&& (2^k - 1)` and `x % 2^k`. -/
theorem nat_and_mask_eq_mod_pow (x k : Nat) : x &&& (2 ^ k - 1) = x % 2 ^ k :=
  Nat.and_two_pow_sub_one_eq_mod x k

/-- Exact `BitVec 64` `umulhi64` value: since `a, b < 2^64`, `(a * b) / 2^64 < 2^64`,
    so `ofNat 64` never truncates. -/
theorem umulhi64_toNat (a b : Word64) :
    (umulhi64 a b).toNat = (a.toNat * b.toNat) / U64_MOD := by
  unfold umulhi64 U64_MOD
  rw [BitVec.toNat_ofNat]
  have ha : a.toNat < 2 ^ 64 := a.isLt
  have hb : b.toNat < 2 ^ 64 := b.isLt
  have hprod : a.toNat * b.toNat < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul_of_lt_of_lt ha hb
  have hq : (a.toNat * b.toNat) / 2 ^ 64 < 2 ^ 64 := by
    rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 64)]
    exact hprod
  exact Nat.mod_eq_of_lt hq

/-- Exact `BitVec 32` `umulhi32` value without truncation. -/
theorem umulhi32_toNat (a b : Word32) :
    (umulhi32 a b).toNat = (a.toNat * b.toNat) / U32_MOD := by
  unfold umulhi32 U32_MOD
  rw [BitVec.toNat_ofNat]
  have ha : a.toNat < 2 ^ 32 := a.isLt
  have hb : b.toNat < 2 ^ 32 := b.isLt
  have hprod : a.toNat * b.toNat < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul_of_lt_of_lt ha hb
  have hq : (a.toNat * b.toNat) / 2 ^ 32 < 2 ^ 32 := by
    rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 32)]
    exact hprod
  exact Nat.mod_eq_of_lt hq

/-- BitVec logical right shift corresponds to exact division by `2^k`. -/
theorem bv64_ushiftRight_toNat (x : Word64) (k : Nat) :
    (x >>> k).toNat = x.toNat / 2 ^ k := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

/-- BitVec bitmask with `2^k - 1` (for `k ≤ 64`) corresponds to exact `% 2^k`. -/
theorem bv64_and_mask_toNat (x : Word64) (k : Nat) (hk : k ≤ 64) :
    (x &&& BitVec.ofNat 64 (2 ^ k - 1)).toNat = x.toNat % 2 ^ k := by
  rw [BitVec.toNat_and, BitVec.toNat_ofNat]
  have hpow : 2 ^ k ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have hlt : 2 ^ k - 1 < 2 ^ 64 := by
    have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
    omega
  rw [Nat.mod_eq_of_lt hlt, Nat.and_two_pow_sub_one_eq_mod]

/-- Power-of-two `BitVec 64` shift-left without overflow when `x * 2^k < 2^64`. -/
theorem bv64_shiftLeft_toNat_no_overflow (x : Word64) (k : Nat)
    (hfit : x.toNat * 2 ^ k < U64_MOD) :
    (x <<< k).toNat = x.toNat * 2 ^ k := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  exact Nat.mod_eq_of_lt hfit

/-- Division composition lemma: `(x / a) / b = x / (a * b)`. -/
theorem nat_div_div_eq_div_mul (x a b : Nat) : (x / a) / b = x / (a * b) :=
  Nat.div_div_eq_div_mul x a b

/-- Helper: `2^a * 2^b = 2^(a + b)`. -/
theorem pow2_mul_pow2 (a b : Nat) : 2 ^ a * 2 ^ b = 2 ^ (a + b) :=
  (Nat.pow_add 2 a b).symm

/-- Cancellation of `2` modulo an odd modulus `C`:
    if `C % 2 = 1` and `(u * 2) % C = (v * 2) % C`, then `u % C = v % C`. -/
theorem cancel_two_mod_odd (C u v : Nat) (hC_odd : C % 2 = 1)
    (huv : (u * 2) % C = (v * 2) % C) : u % C = v % C := by
  have h2h : 2 * ((C + 1) / 2) = C + 1 := by omega
  have hmul : ∀ a : Nat, (a * 2 * ((C + 1) / 2)) % C = a % C := by
    intro a
    rw [Nat.mul_assoc, h2h, Nat.mul_add, Nat.mul_one, Nat.add_comm, Nat.add_mul_mod_self_right]
  calc u % C
    _ = (u * 2 * ((C + 1) / 2)) % C := (hmul u).symm
    _ = ((u * 2) % C * (((C + 1) / 2) % C)) % C := Nat.mul_mod (u * 2) ((C + 1) / 2) C
    _ = ((v * 2) % C * (((C + 1) / 2) % C)) % C := by rw [huv]
    _ = (v * 2 * ((C + 1) / 2)) % C := (Nat.mul_mod (v * 2) ((C + 1) / 2) C).symm
    _ = v % C := hmul v

/-- Cancellation of `2^k` modulo an odd modulus `C`. -/
theorem cancel_pow2_mod_odd (C k u v : Nat) (hC_odd : C % 2 = 1)
    (huv : (u * 2 ^ k) % C = (v * 2 ^ k) % C) : u % C = v % C := by
  induction k generalizing u v with
  | zero =>
    simpa only [Nat.pow_zero, Nat.mul_one] using huv
  | succ k ih =>
    rw [Nat.pow_succ, ← Nat.mul_assoc, ← Nat.mul_assoc] at huv
    exact ih u v (cancel_two_mod_odd C _ _ hC_odd huv)

/-- If `(C * cInv) % 2^w = 2^w - 1` with `w ≥ 1`, then `C` must be odd (`C % 2 = 1`). -/
theorem odd_of_mont_inv (C cInv w : Nat) (hw : 1 ≤ w)
    (hInv : (C * cInv) % 2 ^ w = 2 ^ w - 1) : C % 2 = 1 := by
  have h2div : 2 ∣ 2 ^ w := by
    refine ⟨2 ^ (w - 1), ?_⟩
    calc 2 ^ w = 2 ^ (1 + (w - 1)) := by congr 1; omega
      _ = 2 ^ 1 * 2 ^ (w - 1) := Nat.pow_add 2 1 (w - 1)
      _ = 2 * 2 ^ (w - 1) := by simp
  have hmod2 : (C * cInv) % 2 = (2 ^ w - 1) % 2 := by
    have hstep := congrArg (· % 2) hInv
    rw [Nat.mod_mod_of_dvd _ h2div] at hstep
    exact hstep
  have hrhs_odd : (2 ^ w - 1) % 2 = 1 := by
    obtain ⟨k, hk⟩ := h2div
    have hkpos : 0 < k := by
      have : 0 < 2 ^ w := Nat.two_pow_pos w
      omega
    omega
  rw [hrhs_odd, Nat.mul_mod] at hmod2
  have hlt : C % 2 < 2 := Nat.mod_lt C (by decide)
  by_cases h0 : C % 2 = 0
  · rw [h0, Nat.zero_mul] at hmod2; omega
  · omega

/-! ============================================================================
    Part 2: Constant-Modulus Barrett & Granlund-Montgomery Strength Reduction
            (`x % C` via Multiply-High + Shift-Sub)
    ============================================================================ -/

/-- Classical unsigned Barrett quotient estimate `q̂ = (x * m) >>> k` where `m = ⌊2^k / C⌋`. -/
def barrettQuot (x m k : Nat) : Nat := (x * m) >>> k

/-- Single-subtract Barrett remainder: `r = x - q̂ * C; if r ≥ C then r - C else r`. -/
def barrettRem1 (x C m k : Nat) : Nat :=
  let q := barrettQuot x m k
  let r := x - q * C
  if r ≥ C then r - C else r

/-- Double-subtract Barrett remainder (handles quotient error up to 2). -/
def barrettRem2 (x C m k : Nat) : Nat :=
  let q := barrettQuot x m k
  let r0 := x - q * C
  let r1 := if r0 ≥ C then r0 - C else r0
  if r1 ≥ C then r1 - C else r1

/-- Barrett quotient never exceeds the true quotient `x / C` when `m = ⌊2^k / C⌋`. -/
theorem barrettQuot_le_div (x C k : Nat) (hC : 0 < C) :
    barrettQuot x (2 ^ k / C) k ≤ x / C := by
  unfold barrettQuot
  rw [nat_shr_eq_div_pow]
  have h1 : (2 ^ k / C) * C ≤ 2 ^ k := Nat.div_mul_le_self (2 ^ k) C
  have h2 : x * (2 ^ k / C) * C ≤ x * 2 ^ k := by
    calc x * (2 ^ k / C) * C
      _ = x * ((2 ^ k / C) * C) := Nat.mul_assoc x (2 ^ k / C) C
      _ ≤ x * 2 ^ k := Nat.mul_le_mul_left x h1
  have h3 : (x * (2 ^ k / C)) / 2 ^ k * C ≤ x := by
    have hpow : 0 < 2 ^ k := Nat.two_pow_pos k
    have hmul : ((x * (2 ^ k / C)) / 2 ^ k) * 2 ^ k ≤ x * (2 ^ k / C) :=
      Nat.div_mul_le_self (x * (2 ^ k / C)) (2 ^ k)
    have hstep : ((x * (2 ^ k / C)) / 2 ^ k) * C * 2 ^ k ≤ x * 2 ^ k := by
      calc ((x * (2 ^ k / C)) / 2 ^ k) * C * 2 ^ k
        _ = ((x * (2 ^ k / C)) / 2 ^ k) * 2 ^ k * C := by rw [Nat.mul_right_comm]
        _ ≤ x * (2 ^ k / C) * C := Nat.mul_le_mul_right C hmul
        _ ≤ x * 2 ^ k := h2
    exact Nat.le_of_mul_le_mul_right hstep hpow
  exact (Nat.le_div_iff_mul_le hC).2 h3

/-- Tight Barrett quotient error bound (`≤ 1`):
    When `x * (2^k % C) < C * 2^k` (for example, `x ≤ 2^k`), the Barrett quotient
    `q̂ = (x * ⌊2^k / C⌋) / 2^k` satisfies `x - q̂ * C < 2 * C`. -/
theorem barrett_rem_lt_two_mul (x C k : Nat) (hC : 0 < C)
    (hbound : x * (2 ^ k % C) < C * 2 ^ k) :
    x - barrettQuot x (2 ^ k / C) k * C < 2 * C := by
  have hq_le : barrettQuot x (2 ^ k / C) k ≤ x / C := barrettQuot_le_div x C k hC
  have hpow : 0 < 2 ^ k := Nat.two_pow_pos k
  have hdivmod : C * (2 ^ k / C) + 2 ^ k % C = 2 ^ k := Nat.div_add_mod (2 ^ k) C
  unfold barrettQuot at *
  rw [nat_shr_eq_div_pow] at *
  generalize hm : 2 ^ k / C = m at hq_le hdivmod ⊢
  generalize hq : (x * m) / 2 ^ k = q at hq_le ⊢
  have hxm_lt : x * m < (q + 1) * 2 ^ k := by
    have hrem : x * m % 2 ^ k < 2 ^ k := Nat.mod_lt (x * m) hpow
    have hdm : 2 ^ k * q + x * m % 2 ^ k = x * m := by rw [← hq]; exact Nat.div_add_mod (x * m) (2 ^ k)
    have hmul : (q + 1) * 2 ^ k = 2 ^ k * q + 2 ^ k := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
    omega
  have h1 : x * 2 ^ k = x * (C * m) + x * (2 ^ k % C) := by
    calc x * 2 ^ k
      _ = x * (C * m + 2 ^ k % C) := by rw [hdivmod]
      _ = x * (C * m) + x * (2 ^ k % C) := Nat.mul_add x (C * m) (2 ^ k % C)
  have h2 : x * (C * m) = (x * m) * C := by
    rw [Nat.mul_comm C m, ← Nat.mul_assoc]
  have h3 : (x * m) * C < (q + 1) * 2 ^ k * C := Nat.mul_lt_mul_of_pos_right hxm_lt hC
  have h4 : x * 2 ^ k < (q * C + 2 * C) * 2 ^ k := by
    have hsum : (q + 1) * 2 ^ k * C + C * 2 ^ k = (q * C + 2 * C) * 2 ^ k := by
      rw [Nat.mul_right_comm (q + 1) (2 ^ k) C, ← Nat.add_mul]
      congr 1
      rw [Nat.add_mul, Nat.one_mul, Nat.two_mul, Nat.add_assoc]
    omega
  have hx_lt : x < q * C + 2 * C := Nat.lt_of_mul_lt_mul_right h4
  have hqc_le : q * C ≤ x := by
    calc q * C
      _ ≤ (x / C) * C := Nat.mul_le_mul_right C hq_le
      _ ≤ x := Nat.div_mul_le_self x C
  omega

/-- Main Soundness Theorem (Single-Subtract Barrett Strength Reduction):
    For any `C > 0` and `x` satisfying `x * (2^k % C) < C * 2^k` (in particular, any `x ≤ 2^k`),
    `barrettRem1 x C (2^k / C) k = x % C`. -/
theorem barrettRem1_eq_mod (x C k : Nat) (hC : 0 < C)
    (hbound : x * (2 ^ k % C) < C * 2 ^ k) :
    barrettRem1 x C (2 ^ k / C) k = x % C := by
  have hq_le : barrettQuot x (2 ^ k / C) k ≤ x / C := barrettQuot_le_div x C k hC
  have hlt2 : x - barrettQuot x (2 ^ k / C) k * C < 2 * C := barrett_rem_lt_two_mul x C k hC hbound
  unfold barrettRem1
  dsimp only
  generalize barrettQuot x (2 ^ k / C) k = q at hq_le hlt2 ⊢
  have hqc_le : q * C ≤ x := by
    calc q * C
      _ ≤ (x / C) * C := Nat.mul_le_mul_right C hq_le
      _ ≤ x := Nat.div_mul_le_self x C
  have hmod_r : (x - q * C) % C = x % C := by
    have hrec : x = (x - q * C) + q * C := (Nat.sub_add_cancel hqc_le).symm
    conv => rhs; rw [hrec]
    rw [Nat.add_mul_mod_self_right]
  split
  · rename_i hge
    have hltC : x - q * C - C < C := by omega
    have hmod2 : (x - q * C - C) % C = (x - q * C) % C := by
      have hrec2 : x - q * C = (x - q * C - C) + 1 * C := by omega
      conv => rhs; rw [hrec2]
      rw [Nat.add_mul_mod_self_right]
    rw [← Nat.mod_eq_of_lt hltC, hmod2, hmod_r]
  · rename_i hlt
    have hltC : x - q * C < C := by omega
    rw [← Nat.mod_eq_of_lt hltC, hmod_r]

/-- Convenient corollary: whenever `x ≤ 2^k` and `C > 0`, `barrettRem1 x C (2^k / C) k = x % C`. -/
theorem barrettRem1_eq_mod_of_le_pow2 (x C k : Nat) (hC : 0 < C) (hx : x ≤ 2 ^ k) :
    barrettRem1 x C (2 ^ k / C) k = x % C := by
  apply barrettRem1_eq_mod x C k hC
  have hmod : 2 ^ k % C < C := Nat.mod_lt (2 ^ k) hC
  have hpow : 0 < 2 ^ k := Nat.two_pow_pos k
  calc x * (2 ^ k % C)
    _ ≤ 2 ^ k * (2 ^ k % C) := Nat.mul_le_mul_right (2 ^ k % C) hx
    _ < 2 ^ k * C := Nat.mul_lt_mul_of_pos_left hmod hpow
    _ = C * 2 ^ k := Nat.mul_comm (2 ^ k) C

/-- Double-subtract Barrett soundness for wider inputs `x * (2^k % C) < 2 * C * 2^k`. -/
theorem barrettRem2_eq_mod (x C k : Nat) (hC : 0 < C)
    (hbound : x * (2 ^ k % C) < 2 * C * 2 ^ k) :
    barrettRem2 x C (2 ^ k / C) k = x % C := by
  have hq_le : barrettQuot x (2 ^ k / C) k ≤ x / C := barrettQuot_le_div x C k hC
  have hpow : 0 < 2 ^ k := Nat.two_pow_pos k
  have hdivmod : C * (2 ^ k / C) + 2 ^ k % C = 2 ^ k := Nat.div_add_mod (2 ^ k) C
  unfold barrettRem2
  dsimp only
  generalize hm : 2 ^ k / C = m at hq_le hdivmod ⊢
  generalize hq : barrettQuot x m k = q at hq_le ⊢
  have hq_def : q = (x * m) / 2 ^ k := by
    rw [← hq]; unfold barrettQuot; exact nat_shr_eq_div_pow (x * m) k
  have hqc_le : q * C ≤ x := by
    calc q * C
      _ ≤ (x / C) * C := Nat.mul_le_mul_right C hq_le
      _ ≤ x := Nat.div_mul_le_self x C
  have hxm_lt : x * m < (q + 1) * 2 ^ k := by
    rw [hq_def]
    have hrem : x * m % 2 ^ k < 2 ^ k := Nat.mod_lt (x * m) hpow
    have hdm : 2 ^ k * ((x * m) / 2 ^ k) + x * m % 2 ^ k = x * m := Nat.div_add_mod (x * m) (2 ^ k)
    have hmul : ((x * m) / 2 ^ k + 1) * 2 ^ k = 2 ^ k * ((x * m) / 2 ^ k) + 2 ^ k := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
    omega
  have h1 : x * 2 ^ k = (x * m) * C + x * (2 ^ k % C) := by
    calc x * 2 ^ k
      _ = x * (C * m + 2 ^ k % C) := by rw [hdivmod]
      _ = x * (C * m) + x * (2 ^ k % C) := Nat.mul_add x (C * m) (2 ^ k % C)
      _ = (x * m) * C + x * (2 ^ k % C) := by rw [Nat.mul_comm C m, ← Nat.mul_assoc]
  have h2 : (x * m) * C < (q + 1) * 2 ^ k * C := Nat.mul_lt_mul_of_pos_right hxm_lt hC
  have h3 : x * 2 ^ k < (q * C + 3 * C) * 2 ^ k := by
    have hsum : (q + 1) * 2 ^ k * C + 2 * C * 2 ^ k = (q * C + 3 * C) * 2 ^ k := by
      rw [Nat.mul_right_comm (q + 1) (2 ^ k) C, ← Nat.add_mul]
      congr 1
      rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
      have h3c : C + 2 * C = 3 * C := by omega
      rw [h3c]
    omega
  have hx_lt : x < q * C + 3 * C := Nat.lt_of_mul_lt_mul_right h3
  have hmod_r : (x - q * C) % C = x % C := by
    have hrec : x = (x - q * C) + q * C := (Nat.sub_add_cancel hqc_le).symm
    conv => rhs; rw [hrec]
    rw [Nat.add_mul_mod_self_right]
  split
  · rename_i hge1
    split
    · rename_i hge2
      have hltC : x - q * C - C - C < C := by omega
      have hmod2 : (x - q * C - C - C) % C = (x - q * C) % C := by
        have hrec2 : x - q * C = (x - q * C - C - C) + 2 * C := by omega
        conv => rhs; rw [hrec2]
        rw [Nat.add_mul_mod_self_right]
      rw [← Nat.mod_eq_of_lt hltC, hmod2, hmod_r]
    · rename_i hlt2
      have hltC : x - q * C - C < C := by omega
      have hmod1 : (x - q * C - C) % C = (x - q * C) % C := by
        have hrec1 : x - q * C = (x - q * C - C) + 1 * C := by omega
        conv => rhs; rw [hrec1]
        rw [Nat.add_mul_mod_self_right]
      rw [← Nat.mod_eq_of_lt hltC, hmod1, hmod_r]
  · rename_i hlt1
    have hltC : x - q * C < C := by omega
    rw [← Nat.mod_eq_of_lt hltC, hmod_r]

/-- Granlund-Montgomery exact multiply-high + shift quotient:
    `q = ((x * m) >>> W) >>> s`. -/
def granlundQuot (x m W s : Nat) : Nat := ((x * m) >>> W) >>> s

/-- Granlund-Montgomery exact strength-reduced remainder (ZERO conditional fixup!):
    `x - (((x * m) >>> W) >>> s) * C`. -/
def granlundRem (x C m W s : Nat) : Nat := x - granlundQuot x m W s * C

/-- Granlund-Montgomery Exact Quotient Theorem:
    If `C > 0`, `2^(W + s) ≤ m * C`, and `x * (m * C - 2^(W + s)) < 2^(W + s)`,
    then `granlundQuot x m W s = x / C` EXACTLY (zero off-by-one error!). -/
theorem granlundQuot_eq_div (x C m W s : Nat) (hC : 0 < C)
    (hlo : 2 ^ (W + s) ≤ m * C)
    (hhi : x * (m * C - 2 ^ (W + s)) < 2 ^ (W + s)) :
    granlundQuot x m W s = x / C := by
  unfold granlundQuot
  rw [nat_shr_eq_div_pow, nat_shr_eq_div_pow, nat_div_div_eq_div_mul, pow2_mul_pow2]
  have hpow : 0 < 2 ^ (W + s) := Nat.two_pow_pos (W + s)
  have hlower : (x / C) * 2 ^ (W + s) ≤ x * m := by
    have hstep : (x / C) * 2 ^ (W + s) * C ≤ x * m * C := by
      calc (x / C) * 2 ^ (W + s) * C
        _ = ((x / C) * C) * 2 ^ (W + s) := by rw [Nat.mul_right_comm]
        _ ≤ x * 2 ^ (W + s) := Nat.mul_le_mul_right (2 ^ (W + s)) (Nat.div_mul_le_self x C)
        _ ≤ x * (m * C) := Nat.mul_le_mul_left x hlo
        _ = x * m * C := (Nat.mul_assoc x m C).symm
    exact Nat.le_of_mul_le_mul_right hstep hC
  have hupper : x * m < (x / C + 1) * 2 ^ (W + s) := by
    have hx_lt : x < (x / C + 1) * C := by
      have hdm : C * (x / C) + x % C = x := Nat.div_add_mod x C
      have hrm : x % C < C := Nat.mod_lt x hC
      have hmul : (x / C + 1) * C = C * (x / C) + C := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
      omega
    have hle1 : x + 1 ≤ (x / C + 1) * C := hx_lt
    have hstep : x * m * C < (x / C + 1) * 2 ^ (W + s) * C := by
      have hexp : x * m * C = x * 2 ^ (W + s) + x * (m * C - 2 ^ (W + s)) := by
        have hmc : m * C = 2 ^ (W + s) + (m * C - 2 ^ (W + s)) := (Nat.add_sub_of_le hlo).symm
        calc x * m * C
          _ = x * (m * C) := Nat.mul_assoc x m C
          _ = x * (2 ^ (W + s) + (m * C - 2 ^ (W + s))) := congrArg (x * ·) hmc
          _ = x * 2 ^ (W + s) + x * (m * C - 2 ^ (W + s)) := Nat.mul_add x _ _
      have hrhs : (x / C + 1) * 2 ^ (W + s) * C = ((x / C + 1) * C) * 2 ^ (W + s) := by
        rw [Nat.mul_right_comm]
      have hge_x1 : (x + 1) * 2 ^ (W + s) ≤ ((x / C + 1) * C) * 2 ^ (W + s) :=
        Nat.mul_le_mul_right (2 ^ (W + s)) hle1
      have hx1_exp : (x + 1) * 2 ^ (W + s) = x * 2 ^ (W + s) + 2 ^ (W + s) := by
        rw [Nat.add_mul, Nat.one_mul]
      omega
    exact Nat.lt_of_mul_lt_mul_right hstep
  have hge : x / C ≤ (x * m) / 2 ^ (W + s) := (Nat.le_div_iff_mul_le hpow).2 hlower
  have hlt : (x * m) / 2 ^ (W + s) < x / C + 1 := (Nat.div_lt_iff_lt_mul hpow).2 hupper
  omega

/-- Main Soundness Theorem (Granlund-Montgomery Multiply-High + Shift-Sub Strength Reduction):
    `granlundRem x C m W s = x % C` with ZERO conditional fixup. -/
theorem granlundRem_eq_mod (x C m W s : Nat) (hC : 0 < C)
    (hlo : 2 ^ (W + s) ≤ m * C)
    (hhi : x * (m * C - 2 ^ (W + s)) < 2 ^ (W + s)) :
    granlundRem x C m W s = x % C := by
  unfold granlundRem
  rw [granlundQuot_eq_div x C m W s hC hlo hhi]
  have hdm : C * (x / C) + x % C = x := Nat.div_add_mod x C
  rw [Nat.mul_comm (x / C) C]
  omega

/-- Bit-exact `BitVec 64` lowering of Granlund-Montgomery constant-modulus strength reduction:
    `x - ((umulhi64 x m) >>> s) * C = x % C` (zero `div`/`rem` instructions!). -/
def bv64GranlundRem (x C m : Word64) (s : Nat) : Word64 :=
  let q := (umulhi64 x m) >>> s
  x - q * C

/-- Bit-exact `BitVec 64` Granlund-Montgomery Soundness Theorem. -/
theorem bv64GranlundRem_sound (x C m : Word64) (s : Nat)
    (hC : 0 < C.toNat)
    (hlo : 2 ^ (64 + s) ≤ m.toNat * C.toNat)
    (hhi : x.toNat * (m.toNat * C.toNat - 2 ^ (64 + s)) < 2 ^ (64 + s)) :
    (bv64GranlundRem x C m s).toNat = x.toNat % C.toNat := by
  unfold bv64GranlundRem
  dsimp only
  have hq : ((umulhi64 x m) >>> s).toNat = x.toNat / C.toNat := by
    rw [bv64_ushiftRight_toNat, umulhi64_toNat]
    have hgm := granlundQuot_eq_div x.toNat C.toNat m.toNat 64 s hC hlo hhi
    unfold granlundQuot at hgm
    rw [nat_shr_eq_div_pow, nat_shr_eq_div_pow] at hgm
    exact hgm
  have hqc_le : (x.toNat / C.toNat) * C.toNat ≤ x.toNat := Nat.div_mul_le_self x.toNat C.toNat
  have hqc_lt : (x.toNat / C.toNat) * C.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt hqc_le x.isLt
  have hmul : (((umulhi64 x m) >>> s) * C).toNat = (x.toNat / C.toNat) * C.toNat := by
    rw [BitVec.toNat_mul, hq, Nat.mod_eq_of_lt hqc_lt]
  have hsub_ge : (((umulhi64 x m) >>> s) * C).toNat ≤ x.toNat := by
    rw [hmul]; exact hqc_le
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.2 hsub_ge), hmul]
  have hdm : C.toNat * (x.toNat / C.toNat) + x.toNat % C.toNat = x.toNat :=
    Nat.div_add_mod x.toNat C.toNat
  rw [Nat.mul_comm (x.toNat / C.toNat) C.toNat]
  omega

/-- Bit-exact `BitVec 64` single-subtract Barrett lowering using `umulhi64` (`k = 64 + s`). -/
def bv64BarrettRem1 (x C m : Word64) (s : Nat) : Word64 :=
  let q := (umulhi64 x m) >>> s
  let r := x - q * C
  if r.toNat ≥ C.toNat then r - C else r

/-- Bit-exact `BitVec 64` Single-Subtract Barrett Soundness Theorem. -/
theorem bv64BarrettRem1_sound (x C m : Word64) (s : Nat)
    (hC : 0 < C.toNat)
    (hm : m.toNat = 2 ^ (64 + s) / C.toNat)
    (hbound : x.toNat * (2 ^ (64 + s) % C.toNat) < C.toNat * 2 ^ (64 + s)) :
    (bv64BarrettRem1 x C m s).toNat = x.toNat % C.toNat := by
  have hmain := barrettRem1_eq_mod x.toNat C.toNat (64 + s) hC hbound
  have hq : ((umulhi64 x m) >>> s).toNat = barrettQuot x.toNat (2 ^ (64 + s) / C.toNat) (64 + s) := by
    rw [bv64_ushiftRight_toNat, umulhi64_toNat, hm]
    unfold barrettQuot U64_MOD
    rw [nat_shr_eq_div_pow, nat_div_div_eq_div_mul, pow2_mul_pow2]
  have hq_le : ((umulhi64 x m) >>> s).toNat ≤ x.toNat / C.toNat := by
    rw [hq]; exact barrettQuot_le_div x.toNat C.toNat (64 + s) hC
  have hqc_le : ((umulhi64 x m) >>> s).toNat * C.toNat ≤ x.toNat := by
    calc ((umulhi64 x m) >>> s).toNat * C.toNat
      _ ≤ (x.toNat / C.toNat) * C.toNat := Nat.mul_le_mul_right C.toNat hq_le
      _ ≤ x.toNat := Nat.div_mul_le_self x.toNat C.toNat
  have hqc_lt : ((umulhi64 x m) >>> s).toNat * C.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt hqc_le x.isLt
  have hmul : (((umulhi64 x m) >>> s) * C).toNat = ((umulhi64 x m) >>> s).toNat * C.toNat := by
    rw [BitVec.toNat_mul, Nat.mod_eq_of_lt hqc_lt]
  have hr_toNat : (x - ((umulhi64 x m) >>> s) * C).toNat =
      x.toNat - barrettQuot x.toNat (2 ^ (64 + s) / C.toNat) (64 + s) * C.toNat := by
    have hle : (((umulhi64 x m) >>> s) * C).toNat ≤ x.toNat := by rw [hmul]; exact hqc_le
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.2 hle), hmul, hq]
  unfold bv64BarrettRem1
  dsimp only
  split
  · rename_i hge
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.2 hge), hr_toNat]
    unfold barrettRem1 at hmain
    dsimp only at hmain
    rw [hr_toNat] at hge
    simp only [hge, ↓reduceIte] at hmain
    exact hmain
  · rename_i hlt
    rw [hr_toNat]
    unfold barrettRem1 at hmain
    dsimp only at hmain
    rw [hr_toNat] at hlt
    simp only [hlt, ↓reduceIte] at hmain
    exact hmain

/-- Signed centered Barrett reduction (as in ML-KEM `q = 3329`, `v = 20159`, `pow = 2^26`):
    `t = (v * a + halfPow) / pow`, `r = a - t * q`. -/
def barrettCenteredInt (a q v halfPow pow : Int) : Int :=
  let t := (v * a + halfPow) / pow
  a - t * q

/-- Signed centered Barrett reduction always preserves exact congruence modulo `q`. -/
theorem barrettCenteredInt_mod_eq (a q v halfPow pow : Int) :
    barrettCenteredInt a q v halfPow pow % q = a % q := by
  unfold barrettCenteredInt
  dsimp only
  have h : a - (v * a + halfPow) / pow * q = a + q * (-((v * a + halfPow) / pow)) := by
    rw [Int.mul_neg, Int.mul_comm q]
    omega
  rw [h, Int.add_mul_emod_self_left]

/-! ============================================================================
    Part 3: Montgomery Constant-Modulus Strength Reduction (`a * R^-1 mod C`)
    ============================================================================ -/

/-- Unsigned Montgomery reduction (REDC) for odd modulus `C` and radix `R = 2^w`:
    `m = (a * cInv) &&& (2^w - 1)`, `t = (a + m * C) >>> w`.
    Requires `(C * cInv) % 2^w = 2^w - 1` (i.e., `C * cInv ≡ -1 (mod 2^w)`). -/
def montReduce (a C cInv w : Nat) : Nat :=
  let m := (a * cInv) &&& (2 ^ w - 1)
  (a + m * C) >>> w

/-- Canonical Montgomery reduction with single conditional subtraction. -/
def montReduceCanon (a C cInv w : Nat) : Nat :=
  let t := montReduce a C cInv w
  if t ≥ C then t - C else t

/-- Montgomery multiplication `montMul a b = montReduceCanon (a * b)`. -/
def montMul (a b C cInv w : Nat) : Nat :=
  montReduceCanon (a * b) C cInv w

/-- Core Divisibility Lemma:
    If `(C * cInv) % 2^w = 2^w - 1`, then `a + ((a * cInv) &&& (2^w - 1)) * C`
    is an EXACT multiple of `2^w` (zero remainder on shift-right by `w`). -/
theorem montReduce_exact_div (a C cInv w : Nat)
    (hInv : (C * cInv) % 2 ^ w = 2 ^ w - 1) :
    (a + ((a * cInv) &&& (2 ^ w - 1)) * C) % 2 ^ w = 0 := by
  rw [nat_and_mask_eq_mod_pow]
  have hpow : 0 < 2 ^ w := Nat.two_pow_pos w
  have h1 : (a + (a * cInv % 2 ^ w) * C) % 2 ^ w = (a + a * (C * cInv)) % 2 ^ w := by
    rw [Nat.add_mod, Nat.mul_mod (a * cInv % 2 ^ w) C, Nat.mod_mod, ← Nat.mul_mod]
    have hassoc : a * cInv * C = a * (C * cInv) := by
      rw [Nat.mul_assoc, Nat.mul_comm cInv C]
    rw [hassoc, ← Nat.add_mod]
  rw [h1]
  have h2 : (a + a * (C * cInv)) % 2 ^ w = (a + a * (2 ^ w - 1)) % 2 ^ w := by
    have hlt : 2 ^ w - 1 < 2 ^ w := by omega
    rw [Nat.add_mod, Nat.mul_mod a (C * cInv), hInv]
    symm
    rw [Nat.add_mod, Nat.mul_mod a (2 ^ w - 1), Nat.mod_eq_of_lt hlt]
  rw [h2]
  have h3 : a + a * (2 ^ w - 1) = a * 2 ^ w := by
    calc a + a * (2 ^ w - 1)
      _ = a * 1 + a * (2 ^ w - 1) := by rw [Nat.mul_one]
      _ = a * (1 + (2 ^ w - 1)) := (Nat.mul_add a 1 (2 ^ w - 1)).symm
      _ = a * 2 ^ w := by
            have hsub : 1 + (2 ^ w - 1) = 2 ^ w := by omega
            rw [hsub]
  rw [h3, Nat.mul_mod_left]

/-- Fundamental Montgomery Equation:
    `montReduce a C cInv w * 2^w = a + ((a * cInv) % 2^w) * C`. -/
theorem montReduce_mul_pow2 (a C cInv w : Nat)
    (hInv : (C * cInv) % 2 ^ w = 2 ^ w - 1) :
    montReduce a C cInv w * 2 ^ w = a + ((a * cInv) % 2 ^ w) * C := by
  unfold montReduce
  dsimp only
  rw [nat_shr_eq_div_pow]
  have hdiv : (a + ((a * cInv) &&& (2 ^ w - 1)) * C) % 2 ^ w = 0 :=
    montReduce_exact_div a C cInv w hInv
  have hdm : 2 ^ w * ((a + ((a * cInv) &&& (2 ^ w - 1)) * C) / 2 ^ w) +
      (a + ((a * cInv) &&& (2 ^ w - 1)) * C) % 2 ^ w =
      a + ((a * cInv) &&& (2 ^ w - 1)) * C :=
    Nat.div_add_mod _ (2 ^ w)
  rw [hdiv, Nat.add_zero, Nat.mul_comm] at hdm
  rw [hdm, nat_and_mask_eq_mod_pow]

/-- Main Soundness Theorem (Montgomery Modular Congruence):
    `(montReduce a C cInv w * 2^w) % C = a % C`. -/
theorem montReduce_mod_eq (a C cInv w : Nat)
    (hInv : (C * cInv) % 2 ^ w = 2 ^ w - 1) :
    (montReduce a C cInv w * 2 ^ w) % C = a % C := by
  rw [montReduce_mul_pow2 a C cInv w hInv]
  exact Nat.add_mul_mod_self_right a ((a * cInv) % 2 ^ w) C

/-- Tight Montgomery Range Bound:
    If `a < C * 2^w`, then `montReduce a C cInv w < 2 * C`. -/
theorem montReduce_lt_two_mul (a C cInv w : Nat)
    (ha : a < C * 2 ^ w) :
    montReduce a C cInv w < 2 * C := by
  unfold montReduce
  dsimp only
  rw [nat_shr_eq_div_pow, nat_and_mask_eq_mod_pow]
  have hpow : 0 < 2 ^ w := Nat.two_pow_pos w
  have hm_lt : (a * cInv) % 2 ^ w < 2 ^ w := Nat.mod_lt (a * cInv) hpow
  have hmc_le : ((a * cInv) % 2 ^ w) * C ≤ (2 ^ w - 1) * C :=
    Nat.mul_le_mul_right C (Nat.le_sub_one_of_lt hm_lt)
  have hsum : a + ((a * cInv) % 2 ^ w) * C < (2 * C) * 2 ^ w := by
    have hmul : (2 * C) * 2 ^ w = C * 2 ^ w + 2 ^ w * C := by
      rw [Nat.two_mul, Nat.add_mul, Nat.mul_comm C (2 ^ w)]
    have hmc_le2 : (2 ^ w - 1) * C ≤ 2 ^ w * C := Nat.mul_le_mul_right C (Nat.sub_le _ _)
    omega
  exact (Nat.div_lt_iff_lt_mul hpow).2 hsum

/-- Canonical Montgomery Soundness Theorem:
    If `(C * cInv) % 2^w = 2^w - 1` and `a < C * 2^w`, then:
    1. `montReduceCanon a C cInv w < C`, AND
    2. `(montReduceCanon a C cInv w * 2^w) % C = a % C`. -/
theorem montReduceCanon_sound (a C cInv w : Nat)
    (hInv : (C * cInv) % 2 ^ w = 2 ^ w - 1)
    (ha : a < C * 2 ^ w) :
    montReduceCanon a C cInv w < C ∧
    (montReduceCanon a C cInv w * 2 ^ w) % C = a % C := by
  have hlt2 : montReduce a C cInv w < 2 * C := montReduce_lt_two_mul a C cInv w ha
  have hmod : (montReduce a C cInv w * 2 ^ w) % C = a % C := montReduce_mod_eq a C cInv w hInv
  unfold montReduceCanon
  dsimp only
  split
  · rename_i hge
    constructor
    · omega
    · have hrec : montReduce a C cInv w = (montReduce a C cInv w - C) + C :=
        (Nat.sub_add_cancel hge).symm
      rw [hrec, Nat.add_mul, Nat.add_mul_mod_self_left] at hmod
      exact hmod
  · rename_i hlt
    constructor
    · omega
    · exact hmod

/-- Montgomery Multiplication Soundness:
    If `a < C`, `b < C`, and `C ≤ 2^w`, then `a * b < C * 2^w`, so `montMul a b C cInv w`
    is strictly `< C` and satisfies `(montMul a b C cInv w * 2^w) % C = (a * b) % C`. -/
theorem montMul_sound (a b C cInv w : Nat)
    (hInv : (C * cInv) % 2 ^ w = 2 ^ w - 1)
    (hC_le : C ≤ 2 ^ w) (ha : a < C) (hb : b < C) :
    montMul a b C cInv w < C ∧
    (montMul a b C cInv w * 2 ^ w) % C = (a * b) % C := by
  have hab : a * b < C * 2 ^ w := by
    calc a * b
      _ < C * C := Nat.mul_lt_mul_of_lt_of_lt ha hb
      _ ≤ C * 2 ^ w := Nat.mul_le_mul_left C hC_le
  exact montReduceCanon_sound (a * b) C cInv w hInv hab

/-- Montgomery Domain Round-Trip Theorem:
    Converting `x` into Montgomery domain via `toMont x = montMul x r2` (where `r2 = (2^w * 2^w) % C`)
    and back via `fromMont m = montReduceCanon m C cInv w` yields `x % C`. -/
theorem mont_roundtrip_eq_mod (x C cInv w : Nat)
    (hC : 0 < C) (hC_le : C ≤ 2 ^ w)
    (hInv : (C * cInv) % 2 ^ w = 2 ^ w - 1)
    (hx : x < C) :
    let r2 := (2 ^ w * 2 ^ w) % C
    let xm := montMul x r2 C cInv w
    montReduceCanon xm C cInv w = x % C := by
  dsimp only
  have hr2 : (2 ^ w * 2 ^ w) % C < C := Nat.mod_lt _ hC
  have h1 := montMul_sound x ((2 ^ w * 2 ^ w) % C) C cInv w hInv hC_le hx hr2
  let xm := montMul x ((2 ^ w * 2 ^ w) % C) C cInv w
  have hxm_lt : xm < C := h1.1
  have hxm_mod : (xm * 2 ^ w) % C = (x * ((2 ^ w * 2 ^ w) % C)) % C := h1.2
  have hpow : 0 < 2 ^ w := Nat.two_pow_pos w
  have hxm_lt_CR : xm < C * 2 ^ w :=
    Nat.lt_of_lt_of_le hxm_lt (Nat.le_mul_of_pos_right C hpow)
  have h2 := montReduceCanon_sound xm C cInv w hInv hxm_lt_CR
  let res := montReduceCanon xm C cInv w
  have hres_lt : res < C := h2.1
  have hres_mod : (res * 2 ^ w) % C = xm % C := h2.2
  have hmul2 : (res * 2 ^ w * 2 ^ w) % C = (x * (2 ^ w * 2 ^ w)) % C := by
    calc (res * 2 ^ w * 2 ^ w) % C
      _ = ((res * 2 ^ w) % C * (2 ^ w % C)) % C := Nat.mul_mod (res * 2 ^ w) (2 ^ w) C
      _ = (xm % C * (2 ^ w % C)) % C := by rw [hres_mod]
      _ = (xm * 2 ^ w) % C := (Nat.mul_mod xm (2 ^ w) C).symm
      _ = (x * ((2 ^ w * 2 ^ w) % C)) % C := hxm_mod
      _ = (x * (2 ^ w * 2 ^ w)) % C := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  change res = x % C
  by_cases hw : w = 0
  · subst hw
    simp only [Nat.pow_zero, Nat.mul_one] at hmul2
    rw [← Nat.mod_eq_of_lt hres_lt, hmul2]
  · have hC_odd : C % 2 = 1 := odd_of_mont_inv C cInv w (Nat.pos_of_ne_zero hw) hInv
    have hmul2' : (res * 2 ^ (w + w)) % C = (x * 2 ^ (w + w)) % C := by
      rw [← pow2_mul_pow2, ← Nat.mul_assoc]
      exact hmul2
    have hfin := cancel_pow2_mod_odd C (w + w) res x hC_odd hmul2'
    rw [← Nat.mod_eq_of_lt hres_lt, hfin]

/-- Bit-exact `BitVec 64` Montgomery reduction for `R = 2^32` (covers all 31-bit NTT primes
    `C < 2^31`, including `3329`, `8380417`, `998244353`, `1000000007`).
    Zero division instructions: uses `&&& 0xFFFFFFFF`, `*`, `+`, `>>> 32`, and single conditional sub. -/
def bv64MontReduce32 (a C cInv : Word64) : Word64 :=
  let m := (a * cInv) &&& BitVec.ofNat 64 (U32_MOD - 1)
  let t := (a + m * C) >>> 32
  if t.toNat ≥ C.toNat then t - C else t

/-- Bit-exact `BitVec 64` Montgomery Reduction (`R = 2^32`, `C < 2^31`) Soundness Theorem.
    Note the tight 31-bit modulus ceiling `C < 2^31` ensuring `a + m * C < 2^64` without carry overflow! -/
theorem bv64MontReduce32_sound (a C cInv : Word64)
    (hC_lt : C.toNat < U31_MOD)
    (hInv : (C.toNat * cInv.toNat) % U32_MOD = U32_MOD - 1)
    (ha : a.toNat < C.toNat * U32_MOD) :
    (bv64MontReduce32 a C cInv).toNat < C.toNat ∧
    ((bv64MontReduce32 a C cInv).toNat * U32_MOD) % C.toNat = a.toNat % C.toNat := by
  have hm_toNat : ((a * cInv) &&& BitVec.ofNat 64 (U32_MOD - 1)).toNat =
      (a.toNat * cInv.toNat) % U32_MOD := by
    unfold U32_MOD
    rw [bv64_and_mask_toNat (a * cInv) 32 (by decide), BitVec.toNat_mul]
    have hdiv : 2 ^ 32 ∣ 2 ^ 64 := ⟨2 ^ 32, by decide⟩
    exact Nat.mod_mod_of_dvd (a.toNat * cInv.toNat) hdiv
  have hm_lt : ((a * cInv) &&& BitVec.ofNat 64 (U32_MOD - 1)).toNat < U32_MOD := by
    rw [hm_toNat]; exact Nat.mod_lt _ (by decide : 0 < U32_MOD)
  have hC_lt32 : C.toNat < U32_MOD := by
    have : U31_MOD < U32_MOD := by decide
    omega
  have hmc_lt : ((a * cInv) &&& BitVec.ofNat 64 (U32_MOD - 1)).toNat * C.toNat < 2 ^ 64 := by
    have h1 : ((a * cInv) &&& BitVec.ofNat 64 (U32_MOD - 1)).toNat * C.toNat < U32_MOD * U32_MOD :=
      Nat.mul_lt_mul_of_lt_of_lt hm_lt hC_lt32
    exact h1
  have hmc_toNat : (((a * cInv) &&& BitVec.ofNat 64 (U32_MOD - 1)) * C).toNat =
      ((a.toNat * cInv.toNat) % U32_MOD) * C.toNat := by
    rw [BitVec.toNat_mul, Nat.mod_eq_of_lt hmc_lt, hm_toNat]
  have hsum_lt : a.toNat + ((a.toNat * cInv.toNat) % U32_MOD) * C.toNat < 2 ^ 64 := by
    have hC_le : C.toNat ≤ U31_MOD - 1 := Nat.le_sub_one_of_lt hC_lt
    have hm_le : (a.toNat * cInv.toNat) % U32_MOD ≤ U32_MOD - 1 := by
      have : (a.toNat * cInv.toNat) % U32_MOD < U32_MOD := Nat.mod_lt _ (by decide : 0 < U32_MOD)
      omega
    have h1 : a.toNat < (U31_MOD - 1) * U32_MOD := by
      calc a.toNat < C.toNat * U32_MOD := ha
        _ ≤ (U31_MOD - 1) * U32_MOD := Nat.mul_le_mul_right U32_MOD hC_le
    have h2 : ((a.toNat * cInv.toNat) % U32_MOD) * C.toNat ≤ (U32_MOD - 1) * (U31_MOD - 1) :=
      Nat.mul_le_mul hm_le hC_le
    have h3 : (U31_MOD - 1) * U32_MOD + (U32_MOD - 1) * (U31_MOD - 1) < 2 ^ 64 := by decide
    omega
  have hadd_toNat : (a + ((a * cInv) &&& BitVec.ofNat 64 (U32_MOD - 1)) * C).toNat =
      a.toNat + ((a.toNat * cInv.toNat) % U32_MOD) * C.toNat := by
    rw [BitVec.toNat_add, hmc_toNat, Nat.mod_eq_of_lt hsum_lt]
  have ht_toNat : ((a + ((a * cInv) &&& BitVec.ofNat 64 (U32_MOD - 1)) * C) >>> 32).toNat =
      montReduce a.toNat C.toNat cInv.toNat 32 := by
    rw [bv64_ushiftRight_toNat, hadd_toNat]
    unfold montReduce
    dsimp only
    rw [nat_shr_eq_div_pow, nat_and_mask_eq_mod_pow]
    rfl
  have hmain := montReduceCanon_sound a.toNat C.toNat cInv.toNat 32 hInv ha
  unfold bv64MontReduce32
  dsimp only
  split
  · rename_i hge
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.2 hge), ht_toNat]
    unfold montReduceCanon at hmain
    dsimp only at hmain
    rw [ht_toNat] at hge
    simp only [hge, ↓reduceIte] at hmain
    exact hmain
  · rename_i hlt
    rw [ht_toNat]
    unfold montReduceCanon at hmain
    dsimp only at hmain
    rw [ht_toNat] at hlt
    simp only [hlt, ↓reduceIte] at hmain
    exact hmain

/-! ============================================================================
    Part 4: Power-of-2 NTT Butterfly Shift Fusion Soundness
    ============================================================================ -/

/-- Reference Radix-2 Cooley-Tukey (CT) NTT butterfly over `Z_q`:
    `(u, v) ↦ ((u + w * v) % q, (u + q - (w * v) % q) % q)`. -/
def ctButterflyRef (u v w q : Nat) : Nat × Nat :=
  let t := (w * v) % q
  ((u + t) % q, (u + q - t) % q)

/-- Reference Radix-2 Gentleman-Sande (GS) NTT butterfly over `Z_q`:
    `(u, v) ↦ ((u + v) % q, ((u + q - v % q) * w) % q)`. -/
def gsButterflyRef (u v w q : Nat) : Nat × Nat :=
  ((u + v) % q, ((u + q - v % q) * w) % q)

/-- Montgomery-fused Cooley-Tukey butterfly:
    Computes `t = montMul v wMont q qInv sh` (zero division!) and reduces `(u + t, u + q - t)`
    using single conditional subtract/add. -/
def ctButterflyMontFused (u v wMont q qInv sh : Nat) : Nat × Nat :=
  let t := montMul v wMont q qInv sh
  let s := u + t
  let hi := if s ≥ q then s - q else s
  let lo := if u ≥ t then u - t else u + q - t
  (hi, lo)

/-- Main Soundness Theorem (Montgomery-Fused Cooley-Tukey Butterfly):
    When `wMont = (w * 2^sh) % q`, `u < q`, `v < q`, `q ≤ 2^sh`, and `(q * qInv) % 2^sh = 2^sh - 1`,
    the fused Montgomery CT butterfly is bit-identical to `ctButterflyRef u v w q`! -/
theorem ctButterflyMontFused_sound (u v w q qInv sh : Nat)
    (hq : 0 < q) (hq_le : q ≤ 2 ^ sh)
    (hInv : (q * qInv) % 2 ^ sh = 2 ^ sh - 1)
    (hu : u < q) (hv : v < q) :
    let wMont := (w * 2 ^ sh) % q
    ctButterflyMontFused u v wMont q qInv sh = ctButterflyRef u v w q := by
  dsimp only
  have hwM_lt : (w * 2 ^ sh) % q < q := Nat.mod_lt _ hq
  have hm := montMul_sound v ((w * 2 ^ sh) % q) q qInv sh hInv hq_le hv hwM_lt
  let t := montMul v ((w * 2 ^ sh) % q) q qInv sh
  have ht_lt : t < q := hm.1
  have ht_mod : (t * 2 ^ sh) % q = (v * ((w * 2 ^ sh) % q)) % q := hm.2
  have ht_eq : t = (w * v) % q := by
    have hmul : (t * 2 ^ sh) % q = ((w * v) * 2 ^ sh) % q := by
      calc (t * 2 ^ sh) % q
        _ = (v * ((w * 2 ^ sh) % q)) % q := ht_mod
        _ = (v * (w * 2 ^ sh)) % q := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        _ = ((w * v) * 2 ^ sh) % q := by rw [← Nat.mul_assoc, Nat.mul_comm v w]
    by_cases hsh : sh = 0
    · subst hsh
      simp only [Nat.pow_zero, Nat.mul_one] at hmul
      rw [← Nat.mod_eq_of_lt ht_lt, hmul]
    · have hq_odd : q % 2 = 1 := odd_of_mont_inv q qInv sh (Nat.pos_of_ne_zero hsh) hInv
      have hfin := cancel_pow2_mod_odd q sh t (w * v) hq_odd hmul
      rw [← Nat.mod_eq_of_lt ht_lt, hfin]
  unfold ctButterflyMontFused ctButterflyRef
  dsimp only
  change (let s := u + t; let hi := if s ≥ q then s - q else s;
          let lo := if u ≥ t then u - t else u + q - t; (hi, lo)) =
         ((u + (w * v) % q) % q, (u + q - (w * v) % q) % q)
  dsimp only
  rw [← ht_eq]
  apply Prod.ext <;> dsimp only
  · split
    · rename_i hge
      have hlt : u + t - q < q := by omega
      have hrec : u + t = (u + t - q) + 1 * q := by omega
      conv => rhs; rw [hrec]
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
    · rename_i hlt
      have hlt' : u + t < q := by omega
      exact (Nat.mod_eq_of_lt hlt').symm
  · split
    · rename_i hge
      have hlt : u - t < q := by omega
      have hrec : u + q - t = (u - t) + 1 * q := by omega
      rw [hrec, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
    · rename_i hlt
      have hlt' : u + q - t < q := by omega
      exact (Nat.mod_eq_of_lt hlt').symm

/-- Lazy Harvey Cooley-Tukey Butterfly (eliminates intermediate conditional subtractions!):
    Given `u < 2*q` and lazy Montgomery product `t < 2*q` (`t ≡ w * v (mod q)`),
    outputs `(u + t, u + 2*q - t)` both strictly `< 4*q` and congruent to `ctButterflyRef`. -/
def ctButterflyLazy (u t q : Nat) : Nat × Nat :=
  (u + t, u + 2 * q - t)

/-- Lazy Harvey Butterfly Bounds & Congruence Theorem:
    Both outputs stay strictly `< 4 * q` and are congruent modulo `q` to the exact CT butterfly. -/
theorem ctButterflyLazy_sound (u v w t q : Nat)
    (hq : 0 < q) (hu : u < 2 * q) (ht : t < 2 * q) (ht_mod : t % q = (w * v) % q) :
    (ctButterflyLazy u t q).1 < 4 * q ∧
    (ctButterflyLazy u t q).2 < 4 * q ∧
    (ctButterflyLazy u t q).1 % q = (ctButterflyRef u v w q).1 ∧
    (ctButterflyLazy u t q).2 % q = (ctButterflyRef u v w q).2 := by
  unfold ctButterflyLazy ctButterflyRef
  dsimp only
  refine ⟨by omega, by omega, ?_, ?_⟩
  · rw [Nat.add_mod, ht_mod, ← Nat.add_mod]
    rw [Nat.add_mod u ((w * v) % q), Nat.mod_mod, ← Nat.add_mod]
  · have hrem_lt : (w * v) % q < q := Nat.mod_lt _ hq
    have hdm : q * (t / q) + t % q = t := Nat.div_add_mod t q
    have hdiv_lt : t / q < 2 := (Nat.div_lt_iff_lt_mul hq).2 ht
    match hqdiv : t / q with
    | 0 =>
      rw [hqdiv, Nat.mul_zero, Nat.zero_add] at hdm
      have ht_eq : t = (w * v) % q := by omega
      rw [ht_eq]
      have hrec : u + 2 * q - (w * v) % q = (u + q - (w * v) % q) + 1 * q := by omega
      rw [hrec, Nat.add_mul_mod_self_right]
    | 1 =>
      rw [hqdiv, Nat.mul_one] at hdm
      have ht_eq : t = q + (w * v) % q := by omega
      rw [ht_eq]
      have hrec : u + 2 * q - (q + (w * v) % q) = u + q - (w * v) % q := by omega
      rw [hrec]
    | k + 2 =>
      rw [hqdiv] at hdiv_lt
      omega

/-- Power-of-2 Odd-Modulus Halving Shift Fusion (`x * 2^-1 mod q` via `>>> 1` + masked add):
    Used in Gentleman-Sande Inverse NTT stages to fuse `/ 2` directly into every butterfly!
    `halveMod x q = (x >>> 1) + (if (x &&& 1) = 1 then (q + 1) >>> 1 else 0)`. -/
def halveMod (x q : Nat) : Nat :=
  (x >>> 1) + if (x &&& 1) = 1 then (q + 1) >>> 1 else 0

/-- Main Soundness Theorem (Power-of-2 Halving Shift Fusion):
    For any odd modulus `q` (`q % 2 = 1`) and `x < q`:
    1. `halveMod x q < q`, AND
    2. `(2 * halveMod x q) % q = x % q` (exact division by 2 modulo `q`, zero `div`/`rem`!). -/
theorem halveMod_sound (x q : Nat) (hq_odd : q % 2 = 1) (hx : x < q) :
    halveMod x q < q ∧ (2 * halveMod x q) % q = x % q := by
  unfold halveMod
  rw [nat_shr_eq_div_pow, nat_shr_eq_div_pow]
  have hand : x &&& 1 = x % 2 := by
    have h := nat_and_mask_eq_mod_pow x 1
    simpa only [Nat.pow_one] using h
  rw [hand]
  simp only [Nat.pow_one]
  split
  · rename_i hodd
    constructor
    · omega
    · have h2 : 2 * (x / 2 + (q + 1) / 2) = x + q := by omega
      rw [h2, Nat.add_mod_right]
  · rename_i heven
    have hx_even : x % 2 = 0 := by omega
    constructor
    · omega
    · have h2 : 2 * (x / 2 + 0) = x := by omega
      rw [h2]

/-- Iterated `k`-stage halving shift fusion (`x * 2^(-k) mod q`). -/
def halveModIter (k x q : Nat) : Nat :=
  match k with
  | 0 => x % q
  | k' + 1 => halveMod (halveModIter k' x q) q

/-- Multi-Stage Inverse-NTT `2^(-k)` Shift Fusion Soundness Theorem:
    Applying `k` fused halving shifts yields a canonical result `< q` whose product with `2^k`
    is congruent to `x` modulo `q` (`N = 2^k` inverse scaling fused across `log2(N)` GS stages!). -/
theorem halveModIter_sound (k x q : Nat) (hq : 0 < q) (hq_odd : q % 2 = 1) :
    halveModIter k x q < q ∧ (2 ^ k * halveModIter k x q) % q = x % q := by
  induction k with
  | zero =>
    unfold halveModIter
    constructor
    · exact Nat.mod_lt x hq
    · simp only [Nat.pow_zero, Nat.one_mul, Nat.mod_mod]
  | succ k ih =>
    unfold halveModIter
    have hstep := halveMod_sound (halveModIter k x q) q hq_odd ih.1
    constructor
    · exact hstep.1
    · calc (2 ^ (k + 1) * halveMod (halveModIter k x q) q) % q
        _ = (2 ^ k * (2 * halveMod (halveModIter k x q) q)) % q := by
              rw [Nat.pow_succ, Nat.mul_assoc]
        _ = (2 ^ k % q * ((2 * halveMod (halveModIter k x q) q) % q)) % q := by
              rw [Nat.mul_mod]
        _ = (2 ^ k % q * (halveModIter k x q % q)) % q := by rw [hstep.2]
        _ = (2 ^ k * halveModIter k x q) % q := by rw [← Nat.mul_mod]
        _ = x % q := ih.2

/-- Fused Gentleman-Sande Inverse-NTT Butterfly with per-stage halving shift fusion:
    `(u, v) ↦ (halveMod ((u + v) % q) q, halveMod (((u + q - v % q) * w) % q) q)`. -/
def gsButterflyHalvedFused (u v w q : Nat) : Nat × Nat :=
  let (hi, lo) := gsButterflyRef u v w q
  (halveMod hi q, halveMod lo q)

/-- Fused GS Inverse-NTT Butterfly Soundness:
    Both outputs are `< q` and satisfy `2 * out ≡ gsButterflyRef (mod q)`. -/
theorem gsButterflyHalvedFused_sound (u v w q : Nat) (hq : 0 < q) (hq_odd : q % 2 = 1) :
    (gsButterflyHalvedFused u v w q).1 < q ∧
    (gsButterflyHalvedFused u v w q).2 < q ∧
    (2 * (gsButterflyHalvedFused u v w q).1) % q = (gsButterflyRef u v w q).1 ∧
    (2 * (gsButterflyHalvedFused u v w q).2) % q = (gsButterflyRef u v w q).2 := by
  unfold gsButterflyHalvedFused gsButterflyRef
  dsimp only
  have h1 := halveMod_sound ((u + v) % q) q hq_odd (Nat.mod_lt _ hq)
  have h2 := halveMod_sound (((u + q - v % q) * w) % q) q hq_odd (Nat.mod_lt _ hq)
  refine ⟨h1.1, h2.1, ?_, ?_⟩
  · rw [h1.2, Nat.mod_mod]
  · rw [h2.2, Nat.mod_mod]

/-- Power-of-2 NTT Butterfly Index & Stride Shift Fusion:
    In stage `s` (`len = 2^(s+1)`, `half = 2^s`), block base `b * 2^(s+1) + j` fuses to
    `(b <<< (s + 1)) + j`, and partner index `base + 2^s` fuses to `base + (1 <<< s)`. -/
theorem ntt_index_stride_shift_fusion (b s j : Nat) :
    (b <<< (s + 1)) + j = b * 2 ^ (s + 1) + j ∧
    ((b <<< (s + 1)) + j) + (1 <<< s) = b * 2 ^ (s + 1) + j + 2 ^ s := by
  rw [nat_shl_eq_mul_pow, nat_shl_eq_mul_pow, Nat.one_mul]
  exact ⟨rfl, rfl⟩

/-- Power-of-2 NTT Circular Wrap Bitmask Fusion:
    `idx % 2^n = idx &&& (2^n - 1)`. -/
theorem ntt_pow2_wrap_bitmask_fusion (idx n : Nat) :
    idx &&& (2 ^ n - 1) = idx % 2 ^ n :=
  nat_and_mask_eq_mod_pow idx n

/-! ============================================================================
    Part 5: Mechanized Compiler IR Operational Semantics & Guarded Lowering Pass
            (`@cryptosafe` DOIT Constant-Time Invariant)
    ============================================================================ -/

/-- Unary arithmetic / NTT IR operations representing both high-level source ops
    and strength-reduced / shift-fused target ops. -/
inductive SrOp where
  -- High-level reference operations (may require variable-time `div`/`rem` hardware ops)
  | uremConst (C : Nat)
  | udivConst (C : Nat)
  | pow2Wrap (k : Nat)
  | pow2Stride (s j : Nat)
  | nttHalveSpec (q : Nat)
  -- Strength-reduced / shift-fused low-level operations (constant-time, zero `div`/`rem`)
  | barrettRem1Op (C m k : Nat)
  | granlundRemOp (C m W s : Nat)
  | granlundDivOp (m W s : Nat)
  | montRedcOp (C cInv w : Nat)
  | halveShiftFusedOp (q : Nat)
  | bitMaskOp (k : Nat)
  | shiftLeftAddOp (s j : Nat)
  deriving DecidableEq, Repr

/-- Operational semantics of a single `SrOp` on an unsigned accumulator `x`. -/
def evalOp (op : SrOp) (x : Nat) : Nat :=
  match op with
  | .uremConst C            => x % C
  | .udivConst C            => x / C
  | .pow2Wrap k             => x % 2 ^ k
  | .pow2Stride s j         => x * 2 ^ s + j
  | .nttHalveSpec q         => (x * ((q + 1) / 2)) % q
  | .barrettRem1Op C m k    => barrettRem1 x C m k
  | .granlundRemOp C m W s  => granlundRem x C m W s
  | .granlundDivOp m W s    => granlundQuot x m W s
  | .montRedcOp C cInv w    => montReduceCanon x C cInv w
  | .halveShiftFusedOp q    => halveMod x q
  | .bitMaskOp k            => x &&& (2 ^ k - 1)
  | .shiftLeftAddOp s j     => (x <<< s) + j

/-- Sequential operational semantics of an `SrOp` pipeline. -/
def evalProg (prog : List SrOp) (x : Nat) : Nat :=
  match prog with
  | [] => x
  | op :: rest => evalProg rest (evalOp op x)

/-- `@cryptosafe` DOIT Constant-Time Opcode Predicate:
    Rejects variable-time hardware division/remainder (`uremConst`, `udivConst`, `pow2Wrap`, `nttHalveSpec`);
    accepts only constant-time multiply-high, shift, bitmask, add, sub, and cmov primitives. -/
def isConstTimeOp (op : SrOp) : Bool :=
  match op with
  | .uremConst _          => false
  | .udivConst _          => false
  | .pow2Wrap _           => false
  | .nttHalveSpec _       => false
  | .pow2Stride _ _       => true
  | .barrettRem1Op _ _ _  => true
  | .granlundRemOp _ _ _ _ => true
  | .granlundDivOp _ _ _  => true
  | .montRedcOp _ _ _     => true
  | .halveShiftFusedOp _  => true
  | .bitMaskOp _          => true
  | .shiftLeftAddOp _ _   => true

/-- Program-level `@cryptosafe` DOIT constant-time predicate. -/
def isConstTimeProg (prog : List SrOp) : Bool :=
  prog.all isConstTimeOp

/-- Compiler lowering certificate for a constant modulus `C`. -/
structure SrCert where
  mode  : Nat   -- 0 = Granlund-Montgomery exact (zero fixup), 1 = Barrett single-subtract
  C     : Nat
  m     : Nat
  W     : Nat
  s     : Nat
  deriving DecidableEq, Repr

/-- Side-condition predicate certifying that `cert` is sound for input `x`. -/
def CertValidFor (cert : SrCert) (x : Nat) : Prop :=
  0 < cert.C ∧
  if cert.mode = 0 then
    2 ^ (cert.W + cert.s) ≤ cert.m * cert.C ∧
    x * (cert.m * cert.C - 2 ^ (cert.W + cert.s)) < 2 ^ (cert.W + cert.s)
  else
    cert.m = 2 ^ (cert.W + cert.s) / cert.C ∧
    x * (2 ^ (cert.W + cert.s) % cert.C) < cert.C * 2 ^ (cert.W + cert.s)

/-- Guarded compiler strength-reduction & NTT shift-fusion lowering pass on a single IR op. -/
def lowerOp (cert : SrCert) (op : SrOp) : SrOp :=
  match op with
  | .uremConst C =>
    if C = cert.C then
      if cert.mode = 0 then .granlundRemOp cert.C cert.m cert.W cert.s
      else .barrettRem1Op cert.C cert.m (cert.W + cert.s)
    else .uremConst C
  | .udivConst C =>
    if C = cert.C ∧ cert.mode = 0 then .granlundDivOp cert.m cert.W cert.s
    else .udivConst C
  | .pow2Wrap k      => .bitMaskOp k
  | .pow2Stride s j  => .shiftLeftAddOp s j
  | .nttHalveSpec q  => .halveShiftFusedOp q
  | other            => other

/-- Guarded lowering pass on an entire IR pipeline. -/
def lowerProg (cert : SrCert) (prog : List SrOp) : List SrOp :=
  prog.map (lowerOp cert)

/-- Side-condition predicate for an op on input `x` under certificate `cert`. -/
def OpPrecond (cert : SrCert) (op : SrOp) (x : Nat) : Prop :=
  match op with
  | .uremConst C     => C = cert.C → CertValidFor cert x
  | .udivConst C     => (C = cert.C ∧ cert.mode = 0) → CertValidFor cert x
  | .nttHalveSpec q  => q % 2 = 1 ∧ x < q
  | _                => True

/-- Exact equivalence between `halveMod x q` and `(x * ((q + 1) / 2)) % q` for odd `q` and `x < q`. -/
theorem halveMod_eq_mul_inv2 (x q : Nat) (hq_odd : q % 2 = 1) (hx : x < q) :
    halveMod x q = (x * ((q + 1) / 2)) % q := by
  have h := halveMod_sound x q hq_odd hx
  have hq_pos : 0 < q := by omega
  have hmul2 : (halveMod x q * 2) % q = (((x * ((q + 1) / 2)) % q) * 2) % q := by
    rw [Nat.mul_comm (halveMod x q) 2, h.2]
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc]
    have h2h : ((q + 1) / 2) * 2 = q + 1 := by omega
    rw [h2h, Nat.mul_add, Nat.mul_one, Nat.add_comm, Nat.add_mul_mod_self_right]
  have hfin := cancel_two_mod_odd q (halveMod x q) ((x * ((q + 1) / 2)) % q) hq_odd hmul2
  rw [Nat.mod_eq_of_lt h.1, Nat.mod_mod] at hfin
  exact hfin

/-- Main Single-Op Compiler Lowering Soundness Theorem:
    Whenever `OpPrecond cert op x` holds, `lowerOp cert op` preserves exact semantics on `x`. -/
theorem lowerOp_sound (cert : SrCert) (op : SrOp) (x : Nat)
    (hpre : OpPrecond cert op x) :
    evalOp (lowerOp cert op) x = evalOp op x := by
  cases op with
  | uremConst C =>
    unfold lowerOp
    dsimp only
    split
    · rename_i hCeq
      have hvalid := hpre hCeq
      unfold CertValidFor at hvalid
      obtain ⟨hCpos, hmode⟩ := hvalid
      subst hCeq
      split
      · rename_i hm0
        simp only [hm0, ↓reduceIte] at hmode
        unfold evalOp
        exact granlundRem_eq_mod x cert.C cert.m cert.W cert.s hCpos hmode.1 hmode.2
      · rename_i hmne
        simp only [hmne, ↓reduceIte] at hmode
        unfold evalOp
        rw [hmode.1]
        exact barrettRem1_eq_mod x cert.C (cert.W + cert.s) hCpos hmode.2
    · rfl
  | udivConst C =>
    unfold lowerOp
    dsimp only
    split
    · rename_i hcond
      have hvalid := hpre hcond
      unfold CertValidFor at hvalid
      obtain ⟨hCpos, hmode⟩ := hvalid
      obtain ⟨hCeq, hm0⟩ := hcond
      subst hCeq
      simp only [hm0, ↓reduceIte] at hmode
      unfold evalOp
      exact granlundQuot_eq_div x cert.C cert.m cert.W cert.s hCpos hmode.1 hmode.2
    · rfl
  | pow2Wrap k =>
    dsimp only [lowerOp, evalOp]
    exact nat_and_mask_eq_mod_pow x k
  | pow2Stride s j =>
    dsimp only [lowerOp, evalOp]
    rw [nat_shl_eq_mul_pow]
  | nttHalveSpec q =>
    unfold lowerOp evalOp
    exact halveMod_eq_mul_inv2 x q hpre.1 hpre.2
  | barrettRem1Op C m k => rfl
  | granlundRemOp C m W s => rfl
  | granlundDivOp m W s => rfl
  | montRedcOp C cInv w => rfl
  | halveShiftFusedOp q => rfl
  | bitMaskOp k => rfl
  | shiftLeftAddOp s j => rfl

/-- Program-level precondition threading along a pipeline. -/
def ProgPrecond (cert : SrCert) (prog : List SrOp) (x : Nat) : Prop :=
  match prog with
  | [] => True
  | op :: rest => OpPrecond cert op x ∧ ProgPrecond cert rest (evalOp op x)

/-- Main Multi-Op Compiler Pipeline Soundness Theorem:
    Lowering an entire arithmetic/NTT IR pipeline preserves exact end-to-end semantics. -/
theorem lowerProg_sound (cert : SrCert) (prog : List SrOp) (x : Nat)
    (hpre : ProgPrecond cert prog x) :
    evalProg (lowerProg cert prog) x = evalProg prog x := by
  induction prog generalizing x with
  | nil => rfl
  | cons op rest ih =>
    simp only [lowerProg, evalProg, List.map_cons]
    rw [lowerOp_sound cert op x hpre.1]
    exact ih (evalOp op x) hpre.2

/-- Predicate: every `uremConst`/`udivConst` in `op` matches `cert` (with `mode = 0` for `udivConst`). -/
def OpCoveredByCert (cert : SrCert) (op : SrOp) : Prop :=
  match op with
  | .uremConst C => C = cert.C
  | .udivConst C => C = cert.C ∧ cert.mode = 0
  | _            => True

/-- `@cryptosafe` DOIT Constant-Time Lowering Theorem (Single Op):
    Any covered op lowered by `lowerOp cert` is strictly constant-time (zero `div`/`rem`). -/
theorem lowerOp_doit_const_time (cert : SrCert) (op : SrOp)
    (hcov : OpCoveredByCert cert op) :
    isConstTimeOp (lowerOp cert op) = true := by
  cases op with
  | uremConst C =>
    unfold lowerOp
    have hEq : C = cert.C := hcov
    simp only [hEq, ↓reduceIte]
    split <;> rfl
  | udivConst C =>
    dsimp only [OpCoveredByCert] at hcov
    dsimp only [lowerOp]
    simp only [hcov]
    rfl
  | pow2Wrap _ => rfl
  | pow2Stride _ _ => rfl
  | nttHalveSpec _ => rfl
  | barrettRem1Op _ _ _ => rfl
  | granlundRemOp _ _ _ _ => rfl
  | granlundDivOp _ _ _ => rfl
  | montRedcOp _ _ _ => rfl
  | halveShiftFusedOp _ => rfl
  | bitMaskOp _ => rfl
  | shiftLeftAddOp _ _ => rfl

/-- `@cryptosafe` DOIT Constant-Time Lowering Theorem (Full Pipeline):
    Lowering any covered pipeline eliminates ALL variable-time `div`/`rem` instructions. -/
theorem lowerProg_doit_const_time (cert : SrCert) (prog : List SrOp)
    (hcov : ∀ op ∈ prog, OpCoveredByCert cert op) :
    isConstTimeProg (lowerProg cert prog) = true := by
  unfold isConstTimeProg lowerProg
  induction prog with
  | nil => rfl
  | cons op rest ih =>
    simp only [List.map_cons, List.all_cons, Bool.and_eq_true]
    constructor
    · exact lowerOp_doit_const_time cert op (hcov op (List.mem_cons_self))
    · exact ih (fun o ho => hcov o (List.mem_cons_of_mem op ho))

/-! ============================================================================
    Part 6: Constructive Negative-Control Counterexample & Boundary Theorems
            Proving Every Side Condition Is Strictly Necessary
    ============================================================================ -/

/-- Counterexample 1: An even modulus (`C = 4`) has NO Montgomery inverse modulo `2^16`.
    Proves that the odd-modulus side condition (`C % 2 = 1`) is strictly necessary. -/
theorem neg_even_modulus_no_mont_inv :
    ¬ ∃ cInv : Nat, (4 * cInv) % 2 ^ 16 = 2 ^ 16 - 1 := by
  intro ⟨cInv, h⟩
  have hodd := odd_of_mont_inv 4 cInv 16 (by decide) h
  omega

/-- Counterexample 2: Single-subtract Barrett fails when `x` exceeds the bound
    `x * (2^k % C) < C * 2^k` (`C = 3`, `k = 2`, `2^2 / 3 = 1`, `x = 12`:
    `barrettRem1 12 3 1 2 = 6 ≠ 0 = 12 % 3`). -/
theorem neg_barrett1_fails_above_bound :
    ∃ x C k : Nat, 0 < C ∧ barrettRem1 x C (2 ^ k / C) k ≠ x % C := by
  refine ⟨24, 3, 2, by decide, by decide⟩

/-- Counterexample 3: Using floor `⌊2^(W+s) / C⌋` instead of ceil breaks zero-fixup
    Granlund-Montgomery (`C = 3`, `W = 2`, `s = 1`, `m = ⌊8/3⌋ = 2`, `x = 4`:
    `granlundRem 4 3 2 2 1 = 1`? Try `x = 3`: `granlundRem 3 3 2 2 1 = 3 ≠ 0 = 3 % 3`!). -/
theorem neg_granlund_floor_fails :
    ∃ x C W s : Nat, 0 < C ∧ granlundRem x C (2 ^ (W + s) / C) W s ≠ x % C := by
  refine ⟨3, 3, 2, 1, by decide, by decide⟩

/-- Counterexample 4: Power-of-2 bitmask fusion `x &&& (C - 1)` fails for non-power-of-2 `C`
    (`C = 3`, `x = 4`: `4 &&& 2 = 0 ≠ 1 = 4 % 3`). -/
theorem neg_non_pow2_bitmask_fails :
    ∃ x C : Nat, 0 < C ∧ (x &&& (C - 1)) ≠ x % C := by
  refine ⟨4, 3, by decide, by decide⟩

/-- Counterexample 5: Power-of-2 NTT halving shift fusion fails for an even modulus
    (`q = 4`, `x = 1`: `(2 * halveMod 1 4) % 4 = 0 ≠ 1 = 1 % 4`).
    Proves `q % 2 = 1` is strictly necessary for NTT halving shift fusion. -/
theorem neg_even_modulus_halve_fails :
    ∃ x q : Nat, 0 < q ∧ x < q ∧ (2 * halveMod x q) % q ≠ x % q := by
  refine ⟨1, 4, by decide, by decide, by decide⟩

/-- Counterexample 6: Unbounded Montgomery input (`a ≥ C * 2^w`) breaks canonical `< C` output
    even after single conditional subtraction (`C = 3`, `w = 2`, `cInv = 1`, `a = 24`:
    `montReduceCanon 24 3 1 2 = 3 ≥ 3`). -/
theorem neg_mont_unbounded_input_breaks_canon :
    ∃ a C cInv w : Nat, (C * cInv) % 2 ^ w = 2 ^ w - 1 ∧ ¬ (montReduceCanon a C cInv w < C) := by
  refine ⟨24, 3, 1, 2, by decide, by decide⟩

/-- Counterexample 7: Modulus `C = 2^31 + 1` (violating `C < 2^31`) overflows 64-bit unsigned
    addition `a + m * C ≥ 2^64` in `bv64MontReduce32` even when `a < C * 2^32`!
    Proves the 31-bit modulus ceiling `C < 2^31` is strictly necessary for overflow-free 64-bit REDC. -/
theorem neg_bv64_mont32_large_modulus_overflows :
    ∃ a C cInv : Word64,
      C.toNat ≥ U31_MOD ∧
      (C.toNat * cInv.toNat) % U32_MOD = U32_MOD - 1 ∧
      a.toNat < C.toNat * U32_MOD ∧
      a.toNat + ((a.toNat * cInv.toNat) % U32_MOD) * C.toNat ≥ U64_MOD := by
  -- C = 2^31 + 1 = 2147483649; cInv = 2^31 - 1 = 2147483647 since (2^31+1)(2^31-1) = 2^62 - 1 ≡ -1 (mod 2^32)?
  -- Wait: 2^62 - 1 ≡ 2^32 - 1 (mod 2^32) because 2^32 ∣ 2^62!
  -- Choose a = C * 2^32 - 1 = 9223372041149743103; then a * cInv ≡ -cInv (mod 2^32),
  -- or simpler: choose a = C * 2^32 - C = C * (2^32 - 1) = 9223372039002259454,
  -- then a * cInv = C * cInv * (2^32 - 1) ≡ (-1)*(-1) = 1 (mod 2^32) -> small m!
  -- Instead choose a = C * (2^32 - 1) + 1 = 9223372039002259455:
  -- wait, C * 2^32 - 1 = 9223372041149743103, and m = (a * cInv) % 2^32 = (2^32 - 1) * (2^31 - 1) % 2^32 = 2^31 + 1!
  -- Let's check: a + m * C = (2^31+1)*2^32 - 1 + (2^31+1)*(2^31+1) ≈ 2^63 + 2^62 < 2^64.
  -- To exceed 2^64, we want m ≈ 2^32 - 1! Since C*cInv ≡ -1, take a = C * 2^32 - 2?
  -- Wait: if a ≡ C (mod 2^32), then a * cInv ≡ C * cInv ≡ 2^32 - 1 (mod 2^32)!
  -- Take a = (C - 1) * 2^32 + C = 2147483648 * 4294967296 + 2147483649 = 9223372039002259457 < C * 2^32!
  -- Then m = (a * cInv) % 2^32 = (C * cInv) % 2^32 = 2^32 - 1,
  -- and a + m * C ≈ 2^63 + 2^63 + 2^32 > 2^64!
  refine ⟨BitVec.ofNat 64 9223372039002259457,
          BitVec.ofNat 64 2147483649,
          BitVec.ofNat 64 2147483647,
          by decide, by decide, by decide, by decide⟩

/-- Counterexample 8: Unlowered `uremConst` and `udivConst` violate `@cryptosafe` DOIT
    (variable-time hardware division instructions). -/
theorem neg_unlowered_div_rem_violates_doit (C : Nat) :
    isConstTimeOp (.uremConst C) = false ∧ isConstTimeOp (.udivConst C) = false :=
  ⟨rfl, rfl⟩

/-! ============================================================================
    Part 7: Concrete Cryptographic & NTT Prime Instantiations & `decide` Witnesses
    ============================================================================ -/

/-- FIPS 203 ML-KEM (Kyber) prime `q = 3329`, `R = 2^16`, `qInv = 3327`, Barrett `v = 20159`, `k = 26`. -/
def Q_KYBER : Nat := 3329
def QINV_KYBER : Nat := 3327
def BARRETT_V_KYBER : Nat := 20159

/-- FIPS 204 ML-DSA (Dilithium) prime `q = 8380417`, `R = 2^32`, `qInv = 4236238847`,
    and exact 64-bit Granlund-Montgomery parameters `(s = 22, m = 9232386939138740612)`. -/
def Q_DILITHIUM : Nat := 8380417
def QINV_DILITHIUM : Nat := 4236238847
def GM64_M_DILITHIUM : Nat := 9232386939138740612
def GM64_S_DILITHIUM : Nat := 22

/-- Standard NTT prime `q = 998244353 = 119 * 2^23 + 1`, `R = 2^32`, `qInv = 998244351`,
    and exact 64-bit Granlund-Montgomery parameters `(s = 29, m = 9920937979283557439)`. -/
def Q_NTT998 : Nat := 998244353
def QINV_NTT998 : Nat := 998244351
def GM64_M_NTT998 : Nat := 9920937979283557439
def GM64_S_NTT998 : Nat := 29

/-- Competitive/hash prime `q = 1000000007`, `R = 2^32`, `qInv = 2226617417`,
    and exact 64-bit Granlund-Montgomery parameters `(s = 29, m = 9903520244958400485)`. -/
def Q_MOD1E97 : Nat := 1000000007
def QINV_MOD1E97 : Nat := 2226617417
def GM64_M_MOD1E97 : Nat := 9903520244958400485
def GM64_S_MOD1E97 : Nat := 29

/-- Concrete ML-KEM (Kyber) Montgomery & Barrett & Halving parameter verification. -/
theorem kyber_params_valid :
    0 < Q_KYBER ∧ Q_KYBER % 2 = 1 ∧ Q_KYBER ≤ 2 ^ 16 ∧
    (Q_KYBER * QINV_KYBER) % 2 ^ 16 = 2 ^ 16 - 1 ∧
    (2 ^ 26 + Q_KYBER / 2) / Q_KYBER = BARRETT_V_KYBER := by
  decide

/-- Concrete ML-KEM Cooley-Tukey Montgomery-fused butterfly soundness for all `u, v < 3329`. -/
theorem kyber_ct_butterfly_sound (u v w : Nat) (hu : u < Q_KYBER) (hv : v < Q_KYBER) :
    ctButterflyMontFused u v ((w * 2 ^ 16) % Q_KYBER) Q_KYBER QINV_KYBER 16 =
    ctButterflyRef u v w Q_KYBER :=
  ctButterflyMontFused_sound u v w Q_KYBER QINV_KYBER 16
    (by decide) (by decide) (by decide) hu hv

/-- Concrete ML-DSA (Dilithium) exact 64-bit Granlund-Montgomery strength reduction:
    valid for **EVERY** 64-bit unsigned word `x : Word64` (`0 ≤ x < 2^64`) with ZERO fixup! -/
theorem dilithium_bv64_granlund_all_u64 (x : Word64) :
    (bv64GranlundRem x (BitVec.ofNat 64 Q_DILITHIUM)
      (BitVec.ofNat 64 GM64_M_DILITHIUM) GM64_S_DILITHIUM).toNat =
    x.toNat % Q_DILITHIUM := by
  have hx : x.toNat ≤ 2 ^ 64 - 1 := Nat.le_sub_one_of_lt x.isLt
  have hlo : 2 ^ (64 + GM64_S_DILITHIUM) ≤
      (BitVec.ofNat 64 GM64_M_DILITHIUM).toNat * (BitVec.ofNat 64 Q_DILITHIUM).toNat := by decide
  have hrem_max : (2 ^ 64 - 1) *
      ((BitVec.ofNat 64 GM64_M_DILITHIUM).toNat * (BitVec.ofNat 64 Q_DILITHIUM).toNat -
       2 ^ (64 + GM64_S_DILITHIUM)) < 2 ^ (64 + GM64_S_DILITHIUM) := by decide
  have hhi : x.toNat *
      ((BitVec.ofNat 64 GM64_M_DILITHIUM).toNat * (BitVec.ofNat 64 Q_DILITHIUM).toNat -
       2 ^ (64 + GM64_S_DILITHIUM)) < 2 ^ (64 + GM64_S_DILITHIUM) :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hx) hrem_max
  exact bv64GranlundRem_sound x (BitVec.ofNat 64 Q_DILITHIUM)
    (BitVec.ofNat 64 GM64_M_DILITHIUM) GM64_S_DILITHIUM (by decide) hlo hhi

/-- Concrete NTT prime `998244353` exact 64-bit Granlund-Montgomery strength reduction:
    valid for **EVERY** 64-bit unsigned word `x : Word64` (`0 ≤ x < 2^64`) with ZERO fixup! -/
theorem ntt998_bv64_granlund_all_u64 (x : Word64) :
    (bv64GranlundRem x (BitVec.ofNat 64 Q_NTT998)
      (BitVec.ofNat 64 GM64_M_NTT998) GM64_S_NTT998).toNat =
    x.toNat % Q_NTT998 := by
  have hx : x.toNat ≤ 2 ^ 64 - 1 := Nat.le_sub_one_of_lt x.isLt
  have hlo : 2 ^ (64 + GM64_S_NTT998) ≤
      (BitVec.ofNat 64 GM64_M_NTT998).toNat * (BitVec.ofNat 64 Q_NTT998).toNat := by decide
  have hrem_max : (2 ^ 64 - 1) *
      ((BitVec.ofNat 64 GM64_M_NTT998).toNat * (BitVec.ofNat 64 Q_NTT998).toNat -
       2 ^ (64 + GM64_S_NTT998)) < 2 ^ (64 + GM64_S_NTT998) := by decide
  have hhi : x.toNat *
      ((BitVec.ofNat 64 GM64_M_NTT998).toNat * (BitVec.ofNat 64 Q_NTT998).toNat -
       2 ^ (64 + GM64_S_NTT998)) < 2 ^ (64 + GM64_S_NTT998) :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hx) hrem_max
  exact bv64GranlundRem_sound x (BitVec.ofNat 64 Q_NTT998)
    (BitVec.ofNat 64 GM64_M_NTT998) GM64_S_NTT998 (by decide) hlo hhi

/-- Concrete prime `1000000007` exact 64-bit Granlund-Montgomery strength reduction:
    valid for **EVERY** 64-bit unsigned word `x : Word64` (`0 ≤ x < 2^64`) with ZERO fixup! -/
theorem mod1e97_bv64_granlund_all_u64 (x : Word64) :
    (bv64GranlundRem x (BitVec.ofNat 64 Q_MOD1E97)
      (BitVec.ofNat 64 GM64_M_MOD1E97) GM64_S_MOD1E97).toNat =
    x.toNat % Q_MOD1E97 := by
  have hx : x.toNat ≤ 2 ^ 64 - 1 := Nat.le_sub_one_of_lt x.isLt
  have hlo : 2 ^ (64 + GM64_S_MOD1E97) ≤
      (BitVec.ofNat 64 GM64_M_MOD1E97).toNat * (BitVec.ofNat 64 Q_MOD1E97).toNat := by decide
  have hrem_max : (2 ^ 64 - 1) *
      ((BitVec.ofNat 64 GM64_M_MOD1E97).toNat * (BitVec.ofNat 64 Q_MOD1E97).toNat -
       2 ^ (64 + GM64_S_MOD1E97)) < 2 ^ (64 + GM64_S_MOD1E97) := by decide
  have hhi : x.toNat *
      ((BitVec.ofNat 64 GM64_M_MOD1E97).toNat * (BitVec.ofNat 64 Q_MOD1E97).toNat -
       2 ^ (64 + GM64_S_MOD1E97)) < 2 ^ (64 + GM64_S_MOD1E97) :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hx) hrem_max
  exact bv64GranlundRem_sound x (BitVec.ofNat 64 Q_MOD1E97)
    (BitVec.ofNat 64 GM64_M_MOD1E97) GM64_S_MOD1E97 (by decide) hlo hhi

/-- Concrete ML-DSA (Dilithium) 8-stage (`N = 256 = 2^8`) Inverse-NTT halving shift fusion:
    fusing 8 stages of `halveMod` computes `x * 256^-1 mod 8380417` canonically in `[0, 8380416]`. -/
theorem dilithium_intt_256_halve_fusion (x : Nat) :
    halveModIter 8 x Q_DILITHIUM < Q_DILITHIUM ∧
    (256 * halveModIter 8 x Q_DILITHIUM) % Q_DILITHIUM = x % Q_DILITHIUM :=
  halveModIter_sound 8 x Q_DILITHIUM (by decide) (by decide)

/-- Concrete ML-DSA `BitVec 64` Montgomery reduction (`R = 2^32`) soundness. -/
theorem dilithium_bv64_mont32_sound (a : Word64) (ha : a.toNat < Q_DILITHIUM * U32_MOD) :
    (bv64MontReduce32 a (BitVec.ofNat 64 Q_DILITHIUM) (BitVec.ofNat 64 QINV_DILITHIUM)).toNat <
      Q_DILITHIUM ∧
    ((bv64MontReduce32 a (BitVec.ofNat 64 Q_DILITHIUM) (BitVec.ofNat 64 QINV_DILITHIUM)).toNat *
      U32_MOD) % Q_DILITHIUM = a.toNat % Q_DILITHIUM :=
  bv64MontReduce32_sound a (BitVec.ofNat 64 Q_DILITHIUM) (BitVec.ofNat 64 QINV_DILITHIUM)
    (by decide) (by decide) ha

/-- Kernel-checked executable `decide` witness suite covering Barrett, Granlund-Montgomery,
    Montgomery REDC, CT/GS butterflies, halving shift fusion, and `@cryptosafe` compiler lowering. -/
theorem witness_montgomery_ntt_barrett_sr_suite :
    -- 1. Kyber Barrett & Montgomery & CT butterfly
    barrettRem1 12345678 Q_KYBER BARRETT_V_KYBER 26 = 12345678 % Q_KYBER ∧
    ctButterflyMontFused 1234 2345 ((17 * 2 ^ 16) % Q_KYBER) Q_KYBER QINV_KYBER 16 =
      ctButterflyRef 1234 2345 17 Q_KYBER ∧
    -- 2. Dilithium BitVec 64 Granlund-Montgomery exact remainder at extreme u64 boundary
    (bv64GranlundRem (BitVec.ofNat 64 (2 ^ 64 - 1)) (BitVec.ofNat 64 Q_DILITHIUM)
      (BitVec.ofNat 64 GM64_M_DILITHIUM) GM64_S_DILITHIUM).toNat =
      (2 ^ 64 - 1) % Q_DILITHIUM ∧
    -- 3. NTT998 BitVec 64 Granlund-Montgomery exact remainder at extreme u64 boundary
    (bv64GranlundRem (BitVec.ofNat 64 (2 ^ 64 - 1)) (BitVec.ofNat 64 Q_NTT998)
      (BitVec.ofNat 64 GM64_M_NTT998) GM64_S_NTT998).toNat =
      (2 ^ 64 - 1) % Q_NTT998 ∧
    -- 4. MOD1E97 BitVec 64 Granlund-Montgomery exact remainder at extreme u64 boundary
    (bv64GranlundRem (BitVec.ofNat 64 (2 ^ 64 - 1)) (BitVec.ofNat 64 Q_MOD1E97)
      (BitVec.ofNat 64 GM64_M_MOD1E97) GM64_S_MOD1E97).toNat =
      (2 ^ 64 - 1) % Q_MOD1E97 ∧
    -- 5. Dilithium 8-stage INTT halving shift fusion (256 * out ≡ in mod 8380417)
    (256 * halveModIter 8 1234567 Q_DILITHIUM) % Q_DILITHIUM = 1234567 % Q_DILITHIUM ∧
    -- 6. GS halved butterfly exactness on NTT998
    (2 * (gsButterflyHalvedFused 998244350 123456789 3 Q_NTT998).1) % Q_NTT998 =
      (gsButterflyRef 998244350 123456789 3 Q_NTT998).1 ∧
    -- 7. Compiler lowering pass eliminates variable-time division and preserves value
    let cert : SrCert := ⟨0, Q_DILITHIUM, GM64_M_DILITHIUM, 64, GM64_S_DILITHIUM⟩
    let prog : List SrOp := [.pow2Stride 3 5, .uremConst Q_DILITHIUM, .nttHalveSpec Q_DILITHIUM]
    isConstTimeProg (lowerProg cert prog) = true ∧
    evalProg (lowerProg cert prog) 987654321 = evalProg prog 987654321 := by
  decide

end ZedVerify.MontgomeryNttBarrettSrSound

/-! ============================================================================
    Part 8: Zero-Trust Kernel Verification Audit (`#guard_msgs` + `#print axioms`)
    ============================================================================ -/

/--
info: 'ZedVerify.MontgomeryNttBarrettSrSound.barrettRem1_eq_mod' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.MontgomeryNttBarrettSrSound.barrettRem1_eq_mod

/--
info: 'ZedVerify.MontgomeryNttBarrettSrSound.granlundRem_eq_mod' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.MontgomeryNttBarrettSrSound.granlundRem_eq_mod

/--
info: 'ZedVerify.MontgomeryNttBarrettSrSound.bv64GranlundRem_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.MontgomeryNttBarrettSrSound.bv64GranlundRem_sound

/--
info: 'ZedVerify.MontgomeryNttBarrettSrSound.bv64BarrettRem1_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.MontgomeryNttBarrettSrSound.bv64BarrettRem1_sound

/--
info: 'ZedVerify.MontgomeryNttBarrettSrSound.montReduceCanon_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.MontgomeryNttBarrettSrSound.montReduceCanon_sound

/--
info: 'ZedVerify.MontgomeryNttBarrettSrSound.mont_roundtrip_eq_mod' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.MontgomeryNttBarrettSrSound.mont_roundtrip_eq_mod

/--
info: 'ZedVerify.MontgomeryNttBarrettSrSound.bv64MontReduce32_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.MontgomeryNttBarrettSrSound.bv64MontReduce32_sound

/--
info: 'ZedVerify.MontgomeryNttBarrettSrSound.ctButterflyMontFused_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.MontgomeryNttBarrettSrSound.ctButterflyMontFused_sound

/--
info: 'ZedVerify.MontgomeryNttBarrettSrSound.halveModIter_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.MontgomeryNttBarrettSrSound.halveModIter_sound

/--
info: 'ZedVerify.MontgomeryNttBarrettSrSound.lowerProg_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.MontgomeryNttBarrettSrSound.lowerProg_sound

/--
info: 'ZedVerify.MontgomeryNttBarrettSrSound.lowerProg_doit_const_time' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.MontgomeryNttBarrettSrSound.lowerProg_doit_const_time

/--
info: 'ZedVerify.MontgomeryNttBarrettSrSound.dilithium_bv64_granlund_all_u64' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.MontgomeryNttBarrettSrSound.dilithium_bv64_granlund_all_u64

/--
info: 'ZedVerify.MontgomeryNttBarrettSrSound.witness_montgomery_ntt_barrett_sr_suite' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.MontgomeryNttBarrettSrSound.witness_montgomery_ntt_barrett_sr_suite
