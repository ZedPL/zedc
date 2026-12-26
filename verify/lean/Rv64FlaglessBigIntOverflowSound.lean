/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  RISC-V 64 (RV64IM) 2-4 Instruction Flagless `sltu`/`xor`/`slt`/`mulh`
  Signed 64-Bit BigInt Overflow Detection — Exact Equivalence to Z Arithmetic

  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/Rv64FlaglessBigIntOverflowSound.lean

  Standalone zero-trust Lean 4.36 verification:
    - ZERO Mathlib, ZERO external imports beyond Lean 4 core `Init`
    - ZERO `sorry`, ZERO `axiom`, ZERO `admit`, ZERO `unsafe`, ZERO `implemented_by`
    - Verified with:
        lean --trust=0 -DwarningAsError=true verify/lean/Rv64FlaglessBigIntOverflowSound.lean

  Structure:
    Part 1 — Exact Z Arithmetic Specification & Signed 64-Bit Domain (`inI64`)
    Part 2 — BitVec 64 Core Algebra: `slt`/`sltu`/`xor` Biasing, Modular Wrap,
             and Exact Overflow Predicates (`add`, `sub`, `neg`, `mul`, `uadd`, `usub`)
    Part 3 — Concrete RV64IM Machine State, Register File, Instruction IR,
             Operational Semantics, and Frame/x0 Invariant Preservation
    Part 4 — 2-4 Instruction Flagless RV64 Sequences & Exact Equivalence to Z:
               * 2-insn unsigned add-with-carry (`add; sltu`) & sub-with-borrow (`sub; sltu`)
               * 2-insn signed const add/sub (`addi; blt` / `addi; bge`)
               * 4-insn signed reg add (`add; slt; slt; bne`) & `xor`-sign add (`add; xor; xor; and; bltz`)
               * 4-insn signed reg sub (`sub; slt; slt; bne`)
               * 3-insn signed neg (`sub; and; bltz`)
               * 4-insn signed mul (`mul; mulh; srai 63; bne`)
               * `sltu`/`xor` signed-comparison equivalence (`slt a b = sltu (a ^ INT64_MIN) (b ^ INT64_MIN)`)
    Part 5 — Master Fast/Slow BigInt Dispatch Soundness & Operand Preservation
    Part 6 — Negative-Control Counterexample & Refutation Theorems (5 refutations)
    Part 7 — Zero-Trust `#print axioms` Audit on Master Soundness Theorem
-/

namespace ZedVerify.Rv64FlaglessBigIntOverflowSound

/-! ============================================================================
    Part 1: Exact Z Arithmetic Specification & Signed 64-Bit Domain (`inI64`)
    ============================================================================ -/

/-- Minimum signed 64-bit integer in Z (`-2^63`). -/
def I64_MIN_INT : Int := -9223372036854775808

/-- Maximum signed 64-bit integer in Z (`2^63 - 1`). -/
def I64_MAX_INT : Int := 9223372036854775807

/-- Half-modulus `2^63` in Z. -/
def I64_HALF_INT : Int := 9223372036854775808

/-- Full 64-bit two's-complement modulus `2^64` in Z. -/
def I64_MOD_INT : Int := 18446744073709551616

/-- Minimum signed 64-bit bitvector (`0x8000_0000_0000_0000`, `-2^63`). -/
def INT64_MIN : BitVec 64 := BitVec.intMin 64

/-- Maximum signed 64-bit bitvector (`0x7fff_ffff_ffff_ffff`, `2^63 - 1`). -/
def INT64_MAX : BitVec 64 := BitVec.intMax 64

/-- Mathematical representability predicate for signed 64-bit integers. -/
def inI64 (z : Int) : Prop :=
  I64_MIN_INT ≤ z ∧ z ≤ I64_MAX_INT

/-- Decidable boolean version of `inI64`. -/
def inI64Bool (z : Int) : Bool :=
  decide (I64_MIN_INT ≤ z ∧ z ≤ I64_MAX_INT)

theorem inI64Bool_eq_true_iff (z : Int) :
    inI64Bool z = true ↔ inI64 z := by
  simp [inI64Bool, inI64]

theorem bv64_toInt_bounds (x : BitVec 64) :
    I64_MIN_INT ≤ x.toInt ∧ x.toInt ≤ I64_MAX_INT := by
  have hlo := BitVec.le_toInt x
  have hhi := BitVec.toInt_lt (x := x)
  simp only [I64_MIN_INT, I64_MAX_INT] at *
  omega

theorem bv64_toInt_inI64 (x : BitVec 64) : inI64 x.toInt :=
  bv64_toInt_bounds x

theorem int64_min_toInt : INT64_MIN.toInt = I64_MIN_INT := by
  decide

theorem int64_max_toInt : INT64_MAX.toInt = I64_MAX_INT := by
  decide

theorem bv64_zero_toInt : (0 : BitVec 64).toInt = 0 := by
  decide

theorem bv64_eq_int64_min_iff (a : BitVec 64) :
    a = INT64_MIN ↔ a.toInt = I64_MIN_INT := by
  constructor
  · intro h
    rw [h, int64_min_toInt]
  · intro h
    apply BitVec.eq_of_toInt_eq
    rw [h, int64_min_toInt]

/-- Sign-extension of a 12-bit RV64 immediate to 64 bits. -/
def signExt12 (imm : BitVec 12) : BitVec 64 :=
  imm.signExtend 64

theorem imm12_toInt_bounds (imm : BitVec 12) :
    -2048 ≤ imm.toInt ∧ imm.toInt ≤ 2047 := by
  have hlo := BitVec.le_toInt imm
  have hhi := BitVec.toInt_lt (x := imm)
  omega

theorem signExt12_toInt (imm : BitVec 12) :
    (signExt12 imm).toInt = imm.toInt := by
  have hb := imm12_toInt_bounds imm
  have hmin : min 64 12 = 12 := by decide
  simp only [signExt12, BitVec.toInt_signExtend, hmin, Int.bmod]
  omega

/-- Checked signed 64-bit operations promoted to exact Z BigInt on overflow. -/
inductive BigIntOp where
  | addReg
  | addXor
  | subReg
  | addImm (imm : BitVec 12)
  | negReg
  | mulReg
  deriving DecidableEq, Repr

/-- Exact mathematical Z semantics for each checked operation on 64-bit inputs. -/
def specZ (op : BigIntOp) (a b : BitVec 64) : Int :=
  match op with
  | .addReg => a.toInt + b.toInt
  | .addXor => a.toInt + b.toInt
  | .subReg => a.toInt - b.toInt
  | .addImm imm => a.toInt + imm.toInt
  | .negReg => -a.toInt
  | .mulReg => a.toInt * b.toInt

/-- Exact Z overflow predicate: true iff the exact Z result falls outside `[-2^63, 2^63 - 1]`. -/
def overflowsZ (op : BigIntOp) (a b : BitVec 64) : Prop :=
  ¬ inI64 (specZ op a b)

/-! ============================================================================
    Part 2: BitVec 64 Core Algebra — `slt`/`sltu`/`xor` & Exact Overflow Lemmas
    ============================================================================ -/

theorem bv64_slt_iff (x y : BitVec 64) :
    BitVec.slt x y = true ↔ x.toInt < y.toInt := by
  simp [BitVec.slt_eq_decide]

theorem bv64_slt_false_iff (x y : BitVec 64) :
    BitVec.slt x y = false ↔ y.toInt ≤ x.toInt := by
  simp [BitVec.slt_eq_decide]

theorem bv64_ult_iff (x y : BitVec 64) :
    BitVec.ult x y = true ↔ x.toNat < y.toNat := by
  simp [BitVec.ult_eq_decide]

theorem bv64_toInt_eq_toNat_or_sub (x : BitVec 64) :
    (x.toNat < 2^63 ∧ x.toInt = (x.toNat : Int)) ∨
    (2^63 ≤ x.toNat ∧ x.toInt = (x.toNat : Int) - I64_MOD_INT) := by
  have hdef : x.toInt = if 2 * x.toNat < 2 ^ 64 then (x.toNat : Int) else (x.toNat : Int) - (2 ^ 64 : Int) :=
    BitVec.toInt_eq_toNat_cond x
  by_cases h : x.toNat < 2 ^ 63
  · left
    refine ⟨h, ?_⟩
    have h2 : 2 * x.toNat < 2 ^ 64 := by omega
    simpa only [h2, ↓reduceIte] using hdef
  · right
    refine ⟨by omega, ?_⟩
    have h2 : ¬ (2 * x.toNat < 2 ^ 64) := by omega
    have hmod : (2 ^ 64 : Int) = I64_MOD_INT := by decide
    rw [← hmod]
    simpa only [h2, ↓reduceIte] using hdef

theorem bv64_msb_iff_lt_zero (x : BitVec 64) :
    x.msb = true ↔ x.toInt < 0 := by
  rw [BitVec.msb_eq_toInt]
  simp

private theorem testBit_add_two_pow_63 (m i : Nat) (hi : i < 63) :
    Nat.testBit (m + 2^63) i = Nat.testBit m i := by
  have hpow_eq : 2^63 = 2^i * 2^(63 - i) := by
    rw [← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hi)]
  have hdiv : (m + 2^63) / 2^i = 2^(63 - i) + m / 2^i := by
    rw [Nat.add_comm, hpow_eq, Nat.mul_add_div (Nat.two_pow_pos i)]
  have heven : 2^(63 - i) % 2 = 0 := by
    have hpow_even : 2^(63 - i) = 2 * 2^(63 - i - 1) := by
      rw [← Nat.pow_succ']
      congr 1
      omega
    omega
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
  have hmod : (2^(63 - i) + m / 2^i) % 2 = (m / 2^i) % 2 := by omega
  simp [hmod]

private theorem xor_two_pow_63_eq (n : Nat) (hn : n < 2^64) :
    n ^^^ 2^63 = if n < 2^63 then n + 2^63 else n - 2^63 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor]
  by_cases hlt2 : n < 2^63
  · simp only [hlt2, ↓reduceIte]
    by_cases hi : i < 63
    · have h1 : Nat.testBit (2^63) i = false := by
        rw [Nat.testBit_two_pow]
        simp [Nat.ne_of_gt hi]
      rw [h1, testBit_add_two_pow_63 n i hi]
      simp
    · by_cases hi63 : i = 63
      · subst hi63
        have hn63 : Nat.testBit n 63 = false := Nat.testBit_lt_two_pow hlt2
        have h1 : Nat.testBit (2^63) 63 = true := by decide
        have h2 : Nat.testBit (n + 2^63) 63 = true := by
          simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
          have hq : (n + 2^63) / 2^63 = 1 := by omega
          simp [hq]
        simp [hn63, h1, h2]
      · have hge : 64 ≤ i := by omega
        have h1 : Nat.testBit (2^63) i = false := by
          rw [Nat.testBit_two_pow]
          simp [Nat.ne_of_lt (by omega : 63 < i)]
        have hn1 : Nat.testBit n i = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt2 (Nat.pow_le_pow_right (by omega) (by omega)))
        have hn2 : Nat.testBit (n + 2^63) i = false := by
          apply Nat.testBit_lt_two_pow
          have hsum : n + 2^63 < 2^64 := by omega
          exact Nat.lt_of_lt_of_le hsum (Nat.pow_le_pow_right (by omega) hge)
        simp [h1, hn1, hn2]
  · simp only [hlt2, ↓reduceIte]
    have hsub_lt : n - 2^63 < 2^63 := by omega
    by_cases hi : i < 63
    · have h1 : Nat.testBit (2^63) i = false := by
        rw [Nat.testBit_two_pow]
        simp [Nat.ne_of_gt hi]
      have h2 := testBit_add_two_pow_63 (n - 2^63) i hi
      have hadd : (n - 2^63) + 2^63 = n := by omega
      rw [hadd] at h2
      rw [h1, h2]
      simp
    · by_cases hi63 : i = 63
      · subst hi63
        have hn63 : Nat.testBit n 63 = true := by
          simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
          have hq : n / 2^63 = 1 := by omega
          simp [hq]
        have h1 : Nat.testBit (2^63) 63 = true := by decide
        have h2 : Nat.testBit (n - 2^63) 63 = false := Nat.testBit_lt_two_pow hsub_lt
        simp [hn63, h1, h2]
      · have hge : 64 ≤ i := by omega
        have h1 : Nat.testBit (2^63) i = false := by
          rw [Nat.testBit_two_pow]
          simp [Nat.ne_of_lt (by omega : 63 < i)]
        have hn1 : Nat.testBit n i = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by omega) hge))
        have hn2 : Nat.testBit (n - 2^63) i = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hsub_lt (Nat.pow_le_pow_right (by omega) (by omega)))
        simp [h1, hn1, hn2]

/-- Exact `xor` with `INT64_MIN` flips the sign bit, translating signed order (`slt`)
    bijectively into unsigned order (`sltu`). -/
theorem bv64_xor_int64_min_toNat (x : BitVec 64) :
    (x ^^^ INT64_MIN).toNat = (x.toInt + I64_HALF_INT).toNat := by
  have hmin_nat : INT64_MIN.toNat = 2^63 := by decide
  have hlt := x.isLt
  have hcases := bv64_toInt_eq_toNat_or_sub x
  have hxor : (x ^^^ INT64_MIN).toNat = x.toNat ^^^ 2^63 := by
    rw [BitVec.toNat_xor, hmin_nat]
  rw [hxor, xor_two_pow_63_eq x.toNat hlt]
  rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp only [h1, ↓reduceIte, h2, I64_HALF_INT]
    omega
  · have hnot : ¬ (x.toNat < 2^63) := by omega
    simp only [hnot, ↓reduceIte, h2, I64_HALF_INT, I64_MOD_INT]
    omega

/-- Fundamental `sltu`/`xor` signed comparison bridge:
    `slt x y` is bit-exact identical to `sltu (x ^^^ INT64_MIN) (y ^^^ INT64_MIN)`. -/
theorem bv64_slt_eq_sltu_xor_bias (x y : BitVec 64) :
    BitVec.slt x y = BitVec.ult (x ^^^ INT64_MIN) (y ^^^ INT64_MIN) := by
  have hx := bv64_xor_int64_min_toNat x
  have hy := bv64_xor_int64_min_toNat y
  have hxb := bv64_toInt_bounds x
  have hyb := bv64_toInt_bounds y
  simp only [BitVec.slt_eq_decide, BitVec.ult_eq_decide, hx, hy, decide_eq_decide,
             I64_MIN_INT, I64_MAX_INT, I64_HALF_INT] at *
  omega

/-- Exact wrap-around characterization for 64-bit signed addition in Z. -/
theorem bv64_add_toInt_cases (a b : BitVec 64) :
    (inI64 (a.toInt + b.toInt) ∧ (a + b).toInt = a.toInt + b.toInt) ∨
    (I64_MAX_INT < a.toInt + b.toInt ∧ (a + b).toInt = a.toInt + b.toInt - I64_MOD_INT) ∨
    (a.toInt + b.toInt < I64_MIN_INT ∧ (a + b).toInt = a.toInt + b.toInt + I64_MOD_INT) := by
  have ha := bv64_toInt_bounds a
  have hb := bv64_toInt_bounds b
  have hadd : (a + b).toInt = (a.toInt + b.toInt).bmod (2^64) := BitVec.toInt_add a b
  rw [hadd]
  simp only [inI64, I64_MIN_INT, I64_MAX_INT, I64_MOD_INT, Int.bmod] at *
  by_cases h1 : -9223372036854775808 ≤ a.toInt + b.toInt ∧ a.toInt + b.toInt ≤ 9223372036854775807
  · left; exact ⟨h1, by omega⟩
  · by_cases h2 : 9223372036854775807 < a.toInt + b.toInt
    · right; left; exact ⟨h2, by omega⟩
    · right; right; exact ⟨by omega, by omega⟩

/-- Exact wrap-around characterization for 64-bit signed subtraction in Z. -/
theorem bv64_sub_toInt_cases (a b : BitVec 64) :
    (inI64 (a.toInt - b.toInt) ∧ (a - b).toInt = a.toInt - b.toInt) ∨
    (I64_MAX_INT < a.toInt - b.toInt ∧ (a - b).toInt = a.toInt - b.toInt - I64_MOD_INT) ∨
    (a.toInt - b.toInt < I64_MIN_INT ∧ (a - b).toInt = a.toInt - b.toInt + I64_MOD_INT) := by
  have ha := bv64_toInt_bounds a
  have hb := bv64_toInt_bounds b
  have hsub : (a - b).toInt = (a.toInt - b.toInt).bmod (2^64) := BitVec.toInt_sub
  rw [hsub]
  simp only [inI64, I64_MIN_INT, I64_MAX_INT, I64_MOD_INT, Int.bmod] at *
  by_cases h1 : -9223372036854775808 ≤ a.toInt - b.toInt ∧ a.toInt - b.toInt ≤ 9223372036854775807
  · left; exact ⟨h1, by omega⟩
  · by_cases h2 : 9223372036854775807 < a.toInt - b.toInt
    · right; left; exact ⟨h2, by omega⟩
    · right; right; exact ⟨by omega, by omega⟩

/-- Flagless RV64 `slt` signed addition overflow predicate:
    `(slt (a + b) a) != (slt b 0)` iff `a.toInt + b.toInt ∉ inI64`. -/
theorem rv64_add_slt_overflow_iff (a b : BitVec 64) :
    (BitVec.slt (a + b) a != BitVec.slt b 0) = true ↔ ¬ inI64 (a.toInt + b.toInt) := by
  have hcases := bv64_add_toInt_cases a b
  have ha := bv64_toInt_bounds a
  have hb := bv64_toInt_bounds b
  simp only [bne_iff_ne, ne_eq, BitVec.slt_eq_decide, decide_eq_decide, bv64_zero_toInt, inI64,
             I64_MIN_INT, I64_MAX_INT, I64_MOD_INT] at *
  rcases hcases with ⟨⟨h1, h2⟩, heq⟩ | ⟨hhi, heq⟩ | ⟨hlo, heq⟩
  · rw [heq]
    constructor
    · intro hne; exfalso; exact hne (by omega)
    · intro hnot; exfalso; exact hnot ⟨h1, h2⟩
  · rw [heq]
    constructor
    · intro _; omega
    · intro _ hEq; omega
  · rw [heq]
    constructor
    · intro _; omega
    · intro _ hEq; omega

/-- Flagless RV64 `xor`/`and` sign-bit signed addition overflow predicate:
    `(((a + b) ^^^ a) &&& ((a + b) ^^^ b)) <s 0` iff `a.toInt + b.toInt ∉ inI64`. -/
theorem rv64_add_xor_overflow_iff (a b : BitVec 64) :
    BitVec.slt (((a + b) ^^^ a) &&& ((a + b) ^^^ b)) 0 = true ↔ ¬ inI64 (a.toInt + b.toInt) := by
  have hmsb : BitVec.slt (((a + b) ^^^ a) &&& ((a + b) ^^^ b)) 0 = true ↔
      ((((a + b) ^^^ a) &&& ((a + b) ^^^ b)).msb = true) := by
    rw [bv64_slt_iff, bv64_zero_toInt, bv64_msb_iff_lt_zero]
  rw [hmsb, BitVec.msb_and, BitVec.msb_xor, BitVec.msb_xor]
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
  have ha_m := bv64_msb_iff_lt_zero a
  have hb_m := bv64_msb_iff_lt_zero b
  have hs_m := bv64_msb_iff_lt_zero (a + b)
  have hcases := bv64_add_toInt_cases a b
  have ha := bv64_toInt_bounds a
  have hb := bv64_toInt_bounds b
  simp only [inI64, I64_MIN_INT, I64_MAX_INT, I64_MOD_INT] at *
  rcases hcases with ⟨⟨h1, h2⟩, heq⟩ | ⟨hhi, heq⟩ | ⟨hlo, heq⟩
  · constructor
    · rintro ⟨hsa, hsb⟩
      exfalso
      cases hm_s : (a + b).msb with
      | false =>
          have hsn : ¬ ((a + b).toInt < 0) := by
            intro h; exact Bool.false_ne_true (hm_s.symm.trans (hs_m.mpr h))
          cases hm_a : a.msb with
          | false => exact hsa (hm_s.trans hm_a.symm)
          | true =>
              cases hm_b : b.msb with
              | false => exact hsb (hm_s.trans hm_b.symm)
              | true =>
                  have ha_lt : a.toInt < 0 := ha_m.mp hm_a
                  have hb_lt : b.toInt < 0 := hb_m.mp hm_b
                  omega
      | true =>
          have hs_lt : (a + b).toInt < 0 := hs_m.mp hm_s
          cases hm_a : a.msb with
          | true => exact hsa (hm_s.trans hm_a.symm)
          | false =>
              cases hm_b : b.msb with
              | true => exact hsb (hm_s.trans hm_b.symm)
              | false =>
                  have ha_ge : ¬ (a.toInt < 0) := by
                    intro h; exact Bool.false_ne_true (hm_a.symm.trans (ha_m.mpr h))
                  have hb_ge : ¬ (b.toInt < 0) := by
                    intro h; exact Bool.false_ne_true (hm_b.symm.trans (hb_m.mpr h))
                  omega
    · intro hnot; exfalso; exact hnot ⟨h1, h2⟩
  · constructor
    · intro _; omega
    · intro _
      have hs_neg : (a + b).msb = true := hs_m.mpr (by omega)
      have ha_pos : a.msb = false := by
        cases h : a.msb with
        | false => rfl
        | true => have := ha_m.mp h; omega
      have hb_pos : b.msb = false := by
        cases h : b.msb with
        | false => rfl
        | true => have := hb_m.mp h; omega
      simp [hs_neg, ha_pos, hb_pos]
  · constructor
    · intro _; omega
    · intro _
      have hs_pos : (a + b).msb = false := by
        cases h : (a + b).msb with
        | false => rfl
        | true => have := hs_m.mp h; omega
      have ha_neg : a.msb = true := ha_m.mpr (by omega)
      have hb_neg : b.msb = true := hb_m.mpr (by omega)
      simp [hs_pos, ha_neg, hb_neg]

/-- Flagless RV64 `slt` signed subtraction overflow predicate:
    `(slt a (a - b)) != (slt b 0)` iff `a.toInt - b.toInt ∉ inI64`. -/
theorem rv64_sub_slt_overflow_iff (a b : BitVec 64) :
    (BitVec.slt a (a - b) != BitVec.slt b 0) = true ↔ ¬ inI64 (a.toInt - b.toInt) := by
  have hcases := bv64_sub_toInt_cases a b
  have ha := bv64_toInt_bounds a
  have hb := bv64_toInt_bounds b
  simp only [bne_iff_ne, ne_eq, BitVec.slt_eq_decide, decide_eq_decide, bv64_zero_toInt, inI64,
             I64_MIN_INT, I64_MAX_INT, I64_MOD_INT] at *
  rcases hcases with ⟨⟨h1, h2⟩, heq⟩ | ⟨hhi, heq⟩ | ⟨hlo, heq⟩
  · rw [heq]
    constructor
    · intro hne; exfalso; exact hne (by omega)
    · intro hnot; exfalso; exact hnot ⟨h1, h2⟩
  · rw [heq]
    constructor
    · intro _; omega
    · intro _ hEq; omega
  · rw [heq]
    constructor
    · intro _; omega
    · intro _ hEq; omega

/-- Flagless RV64 2-insn constant add (`addi + blt` for `imm > 0`). -/
theorem rv64_add_imm_pos_overflow_iff (a : BitVec 64) (imm : BitVec 12) (hpos : 0 < imm.toInt) :
    BitVec.slt (a + signExt12 imm) a = true ↔ ¬ inI64 (a.toInt + imm.toInt) := by
  have hse := signExt12_toInt imm
  have hslt := rv64_add_slt_overflow_iff a (signExt12 imm)
  have hneg : BitVec.slt (signExt12 imm) 0 = false := by
    rw [bv64_slt_false_iff, bv64_zero_toInt, hse]
    omega
  rw [hse] at hslt
  rw [hneg] at hslt
  simpa using hslt

/-- Flagless RV64 2-insn constant add (`addi + bge` for `imm < 0`). -/
theorem rv64_add_imm_neg_overflow_iff (a : BitVec 64) (imm : BitVec 12) (hneg : imm.toInt < 0) :
    (!(BitVec.slt (a + signExt12 imm) a)) = true ↔ ¬ inI64 (a.toInt + imm.toInt) := by
  have hse := signExt12_toInt imm
  have hslt := rv64_add_slt_overflow_iff a (signExt12 imm)
  have hlt : BitVec.slt (signExt12 imm) 0 = true := by
    rw [bv64_slt_iff, bv64_zero_toInt, hse]
    exact hneg
  rw [hse] at hslt
  rw [hlt] at hslt
  simpa using hslt

theorem rv64_add_imm_zero_no_overflow (a : BitVec 64) (imm : BitVec 12) (hzero : imm.toInt = 0) :
    inI64 (a.toInt + imm.toInt) ∧ (a + signExt12 imm).toInt = a.toInt + imm.toInt := by
  have hse : signExt12 imm = 0 := by
    apply BitVec.eq_of_toInt_eq
    rw [signExt12_toInt, hzero, bv64_zero_toInt]
  rw [hse, hzero, Int.add_zero]
  have haz : a + (0 : BitVec 64) = a := BitVec.add_zero a
  rw [haz]
  exact ⟨bv64_toInt_inI64 a, rfl⟩

/-- Flagless RV64 3-insn negation overflow (`neg; and; bltz`):
    `slt ((-a) &&& a) 0 = true` iff `¬ inI64 (-a.toInt)` (i.e., `a = INT64_MIN`). -/
theorem rv64_neg_and_overflow_iff (a : BitVec 64) :
    BitVec.slt ((-a) &&& a) 0 = true ↔ ¬ inI64 (-a.toInt) := by
  have ha := bv64_toInt_bounds a
  have hneg_in : ¬ inI64 (-a.toInt) ↔ a.toInt = I64_MIN_INT := by
    simp only [inI64, I64_MIN_INT, I64_MAX_INT] at *
    omega
  rw [hneg_in, ← bv64_eq_int64_min_iff]
  rw [bv64_slt_iff, bv64_zero_toInt, ← bv64_msb_iff_lt_zero, BitVec.msb_and]
  simp only [Bool.and_eq_true, bv64_msb_iff_lt_zero]
  constructor
  · rintro ⟨hneg_lt, ha_lt⟩
    have hneg_toInt : (-a).toInt = (-a.toInt).bmod (2^64) := BitVec.toInt_neg
    rw [hneg_toInt] at hneg_lt
    apply BitVec.eq_of_toInt_eq
    rw [int64_min_toInt]
    simp only [I64_MIN_INT, I64_MAX_INT, Int.bmod] at *
    omega
  · intro hmin
    rw [hmin]
    decide

/-- Signed 64x64→64 high half multiplication (`RV64M MULH`). -/
def rv64Mulh (a b : BitVec 64) : BitVec 64 :=
  BitVec.ofInt 64 ((a.toInt * b.toInt) / I64_MOD_INT)

/-- Arithmetic shift right by 63 (`srai dst, 63`): sign-extension mask `0` or `-1`. -/
theorem bv64_sshiftRight_63_toInt (x : BitVec 64) :
    (BitVec.sshiftRight x 63).toInt = if x.toInt < 0 then -1 else 0 := by
  have h : (BitVec.sshiftRight x 63).toInt = x.toInt >>> 63 := BitVec.toInt_sshiftRight
  have hx := bv64_toInt_bounds x
  rw [h, Int.shiftRight_eq_div_pow]
  simp only [I64_MIN_INT, I64_MAX_INT] at *
  split <;> omega

/-- Flagless RV64M 4-insn signed multiplication overflow (`mul; mulh; srai 63; bne`):
    `mulh(a, b) != srai(a * b, 63)` iff `a.toInt * b.toInt ∉ inI64`. -/
theorem rv64_mul_mulh_overflow_iff (a b : BitVec 64) :
    (rv64Mulh a b != BitVec.sshiftRight (a * b) 63) = true ↔ ¬ inI64 (a.toInt * b.toInt) := by
  have hprod_lo : (a * b).toInt = (a.toInt * b.toInt).bmod (2^64) := BitVec.toInt_mul a b
  have ha := bv64_toInt_bounds a
  have hb := bv64_toInt_bounds b
  have hbound : -I64_HALF_INT * I64_HALF_INT ≤ a.toInt * b.toInt ∧
                a.toInt * b.toInt ≤ I64_HALF_INT * I64_HALF_INT := by
    have h1 : a.toInt.natAbs ≤ 2^63 := by
      simp only [I64_MIN_INT, I64_MAX_INT] at *; omega
    have h2 : b.toInt.natAbs ≤ 2^63 := by
      simp only [I64_MIN_INT, I64_MAX_INT] at *; omega
    have hmul : (a.toInt * b.toInt).natAbs ≤ 2^63 * 2^63 := by
      rw [Int.natAbs_mul]
      exact Nat.mul_le_mul h1 h2
    simp only [I64_HALF_INT] at *
    omega
  have hmulh_toInt : (rv64Mulh a b).toInt = (a.toInt * b.toInt) / I64_MOD_INT := by
    unfold rv64Mulh
    rw [BitVec.toInt_ofInt]
    simp only [I64_MIN_INT, I64_MAX_INT, I64_HALF_INT, I64_MOD_INT, Int.bmod] at *
    omega
  have hsrai := bv64_sshiftRight_63_toInt (a * b)
  simp only [bne_iff_ne, ne_eq]
  have hEq_iff : rv64Mulh a b = BitVec.sshiftRight (a * b) 63 ↔
                 (rv64Mulh a b).toInt = (BitVec.sshiftRight (a * b) 63).toInt := by
    constructor
    · intro h; rw [h]
    · intro h; exact BitVec.eq_of_toInt_eq h
  rw [hEq_iff, hmulh_toInt, hsrai, hprod_lo]
  have hmain : ∀ p : Int,
      (p / I64_MOD_INT = if p.bmod (2^64) < 0 then -1 else 0) ↔ inI64 p := by
    intro p
    simp only [inI64, I64_MIN_INT, I64_MAX_INT, I64_MOD_INT, Int.bmod]
    split <;> omega
  exact not_congr (hmain (a.toInt * b.toInt))

/-- Exact 2-instruction unsigned add-with-carry (`add rd, r1, r2; sltu carry, rd, r1`):
    `sltu (a + b) a = true` iff `a.toNat + b.toNat ≥ 2^64` (used for BigInt multi-limb carry). -/
theorem rv64_uadd_sltu_carry_iff (a b : BitVec 64) :
    BitVec.ult (a + b) a = true ↔ 2^64 ≤ a.toNat + b.toNat := by
  rw [bv64_ult_iff, BitVec.toNat_add]
  have ha := a.isLt
  have hb := b.isLt
  omega

/-- Exact 2-instruction unsigned sub-with-borrow (`sub rd, r1, r2; sltu borrow, r1, r2`):
    `sltu a b = true` iff `(a.toNat : Int) - (b.toNat : Int) < 0` (used for BigInt multi-limb borrow). -/
theorem rv64_usub_sltu_borrow_iff (a b : BitVec 64) :
    BitVec.ult a b = true ↔ (a.toNat : Int) - (b.toNat : Int) < 0 := by
  rw [bv64_ult_iff]
  omega

/-! ============================================================================
    Part 3: Concrete RV64IM Machine State, Register File, IR & Semantics
    ============================================================================ -/

/-- RV64 general-purpose register identifier (`x0`..`x31`). -/
abbrev Reg := Fin 32

/-- Hardwired zero register `x0`. -/
def x0 : Reg := ⟨0, by decide⟩

/-- 64-bit register file mapping `x0..x31` to `BitVec 64`. -/
abbrev RegFile := Reg → BitVec 64

/-- Read a register (with `x0` always returning `0`). -/
def readReg (rf : RegFile) (r : Reg) : BitVec 64 :=
  if r = x0 then 0 else rf r

/-- Write a register (writes to `x0` are silently dropped per RV64I spec). -/
def writeReg (rf : RegFile) (r : Reg) (v : BitVec 64) : RegFile :=
  if r = x0 then rf else fun r' => if r' = r then v else rf r'

/-- Concrete RV64IM instruction subset for 2-4 instruction flagless overflow checks. -/
inductive Rv64Inst where
  | addi (rd rs1 : Reg) (imm : BitVec 12)
  | add (rd rs1 rs2 : Reg)
  | sub (rd rs1 rs2 : Reg)
  | xor (rd rs1 rs2 : Reg)
  | and (rd rs1 rs2 : Reg)
  | slt (rd rs1 rs2 : Reg)
  | sltu (rd rs1 rs2 : Reg)
  | srai (rd rs1 : Reg) (shamt : Fin 64)
  | srli (rd rs1 : Reg) (shamt : Fin 64)
  | mul (rd rs1 rs2 : Reg)
  | mulh (rd rs1 rs2 : Reg)
  deriving DecidableEq, Repr

/-- Terminal conditional branch to the out-of-line cold `S1BigInt` slow-path stub. -/
inductive Rv64BranchCond where
  | bne (rs1 rs2 : Reg)
  | blt (rs1 rs2 : Reg)
  | bge (rs1 rs2 : Reg)
  | bltz (rs1 : Reg)
  deriving DecidableEq, Repr

/-- Concrete RV64 execution state for checked BigInt lowering. -/
structure Rv64State where
  regs : RegFile
  bigintActive : Bool

/-- Architectural `x0` zero invariant. -/
def x0Invariant (st : Rv64State) : Prop :=
  st.regs x0 = 0

/-- Destination register written by an instruction. -/
def instDst : Rv64Inst → Reg
  | .addi rd _ _ => rd
  | .add rd _ _ => rd
  | .sub rd _ _ => rd
  | .xor rd _ _ => rd
  | .and rd _ _ => rd
  | .slt rd _ _ => rd
  | .sltu rd _ _ => rd
  | .srai rd _ _ => rd
  | .srli rd _ _ => rd
  | .mul rd _ _ => rd
  | .mulh rd _ _ => rd

/-- Single-instruction RV64IM operational semantics. -/
def stepInst (st : Rv64State) (ins : Rv64Inst) : Rv64State :=
  let rf := st.regs
  let rf' :=
    match ins with
    | .addi rd rs1 imm =>
        writeReg rf rd (readReg rf rs1 + signExt12 imm)
    | .add rd rs1 rs2 =>
        writeReg rf rd (readReg rf rs1 + readReg rf rs2)
    | .sub rd rs1 rs2 =>
        writeReg rf rd (readReg rf rs1 - readReg rf rs2)
    | .xor rd rs1 rs2 =>
        writeReg rf rd (readReg rf rs1 ^^^ readReg rf rs2)
    | .and rd rs1 rs2 =>
        writeReg rf rd (readReg rf rs1 &&& readReg rf rs2)
    | .slt rd rs1 rs2 =>
        writeReg rf rd (if BitVec.slt (readReg rf rs1) (readReg rf rs2) then 1 else 0)
    | .sltu rd rs1 rs2 =>
        writeReg rf rd (if BitVec.ult (readReg rf rs1) (readReg rf rs2) then 1 else 0)
    | .srai rd rs1 shamt =>
        writeReg rf rd (BitVec.sshiftRight (readReg rf rs1) shamt.val)
    | .srli rd rs1 shamt =>
        writeReg rf rd (BitVec.ushiftRight (readReg rf rs1) shamt.val)
    | .mul rd rs1 rs2 =>
        writeReg rf rd (readReg rf rs1 * readReg rf rs2)
    | .mulh rd rs1 rs2 =>
        writeReg rf rd (rv64Mulh (readReg rf rs1) (readReg rf rs2))
  { st with regs := rf' }

/-- Sequential execution of a straight-line RV64IM instruction block. -/
def execSeq (st : Rv64State) : List Rv64Inst → Rv64State
  | [] => st
  | ins :: rest => execSeq (stepInst st ins) rest

/-- Evaluation of the terminal conditional branch to the cold BigInt stub. -/
def evalBranch (st : Rv64State) : Rv64BranchCond → Bool
  | .bne rs1 rs2 => readReg st.regs rs1 != readReg st.regs rs2
  | .blt rs1 rs2 => BitVec.slt (readReg st.regs rs1) (readReg st.regs rs2)
  | .bge rs1 rs2 => !(BitVec.slt (readReg st.regs rs1) (readReg st.regs rs2))
  | .bltz rs1 => BitVec.slt (readReg st.regs rs1) 0

theorem readReg_x0 (rf : RegFile) : readReg rf x0 = 0 := by
  simp [readReg]

theorem readReg_writeReg_eq (rf : RegFile) (r : Reg) (v : BitVec 64) (h : r ≠ x0) :
    readReg (writeReg rf r v) r = v := by
  simp [readReg, writeReg, h]

theorem readReg_writeReg_ne (rf : RegFile) (r r' : Reg) (v : BitVec 64) (hne : r' ≠ r) :
    readReg (writeReg rf r v) r' = readReg rf r' := by
  by_cases h0 : r = x0
  · simp [writeReg, h0]
  · by_cases h0' : r' = x0
    · simp [readReg, h0']
    · simp [readReg, writeReg, h0, h0', hne]

theorem writeReg_preserves_x0 (rf : RegFile) (r : Reg) (v : BitVec 64) (hx0 : rf x0 = 0) :
    writeReg rf r v x0 = 0 := by
  by_cases h : r = x0
  · simp [writeReg, h, hx0]
  · simp [writeReg, h, Ne.symm h, hx0]

theorem stepInst_preserves_x0 (st : Rv64State) (ins : Rv64Inst) (hx0 : x0Invariant st) :
    x0Invariant (stepInst st ins) := by
  cases ins <;> exact writeReg_preserves_x0 st.regs _ _ hx0

theorem execSeq_preserves_x0 (st : Rv64State) (seq : List Rv64Inst) (hx0 : x0Invariant st) :
    x0Invariant (execSeq st seq) := by
  induction seq generalizing st with
  | nil => exact hx0
  | cons ins rest ih =>
      exact ih (stepInst st ins) (stepInst_preserves_x0 st ins hx0)

theorem stepInst_preserves_other (st : Rv64State) (ins : Rv64Inst) (r : Reg)
    (hne : r ≠ instDst ins) :
    readReg (stepInst st ins).regs r = readReg st.regs r := by
  cases ins <;> exact readReg_writeReg_ne st.regs _ r _ hne

theorem execSeq_preserves_nonwritten (st : Rv64State) (seq : List Rv64Inst) (r : Reg)
    (hnot : ∀ ins ∈ seq, r ≠ instDst ins) :
    readReg (execSeq st seq).regs r = readReg st.regs r := by
  induction seq generalizing st with
  | nil => rfl
  | cons ins rest ih =>
      have h1 : r ≠ instDst ins := hnot ins (by simp)
      have hrest : ∀ i ∈ rest, r ≠ instDst i := fun i hi => hnot i (by simp [hi])
      rw [execSeq, ih (stepInst st ins) hrest, stepInst_preserves_other st ins r h1]

/-! ============================================================================
    Part 4: 2-4 Instruction Flagless RV64 Sequences & Exact Equivalence to Z
    ============================================================================ -/

/-- Register-allocation disjointness invariant for 2-scratch binary flagless sequences
    (`dst`, `t0`, `t1` non-zero, pairwise distinct, and disjoint from inputs `r1`, `r2`). -/
structure BinRegs where
  dst : Reg
  r1  : Reg
  r2  : Reg
  t0  : Reg
  t1  : Reg
  dst_ne_x0 : dst ≠ x0
  t0_ne_x0  : t0 ≠ x0
  t1_ne_x0  : t1 ≠ x0
  dst_ne_r1 : dst ≠ r1
  dst_ne_r2 : dst ≠ r2
  t0_ne_r1  : t0 ≠ r1
  t0_ne_r2  : t0 ≠ r2
  t1_ne_r1  : t1 ≠ r1
  t1_ne_r2  : t1 ≠ r2
  t0_ne_dst : t0 ≠ dst
  t1_ne_dst : t1 ≠ dst
  t1_ne_t0  : t1 ≠ t0

/-- Register-allocation disjointness invariant for 1-scratch unary/imm flagless sequences. -/
structure UnaryRegs where
  dst : Reg
  r1  : Reg
  t0  : Reg
  dst_ne_x0 : dst ≠ x0
  t0_ne_x0  : t0 ≠ x0
  dst_ne_r1 : dst ≠ r1
  t0_ne_r1  : t0 ≠ r1
  t0_ne_dst : t0 ≠ dst

/-- Projection from `BinRegs` to `UnaryRegs`. -/
def BinRegs.toUnary (rg : BinRegs) : UnaryRegs :=
  { dst := rg.dst, r1 := rg.r1, t0 := rg.t0
  , dst_ne_x0 := rg.dst_ne_x0, t0_ne_x0 := rg.t0_ne_x0
  , dst_ne_r1 := rg.dst_ne_r1, t0_ne_r1 := rg.t0_ne_r1, t0_ne_dst := rg.t0_ne_dst }

/-- A compiled flagless RV64 check sequence: straight-line ALU instructions + terminal branch. -/
structure FlaglessSeq where
  insns  : List Rv64Inst
  branch : Rv64BranchCond

/-- 4-instruction flagless signed add (`add; slt; slt; bne`). -/
def seqAddSlt (rg : BinRegs) : FlaglessSeq :=
  { insns  := [ .add rg.dst rg.r1 rg.r2
              , .slt rg.t0 rg.r2 x0
              , .slt rg.t1 rg.dst rg.r1 ]
  , branch := .bne rg.t0 rg.t1 }

/-- 4-ALU + branch flagless `xor`-sign signed add (`add; xor; xor; and; bltz`). -/
def seqAddXor (rg : BinRegs) : FlaglessSeq :=
  { insns  := [ .add rg.dst rg.r1 rg.r2
              , .xor rg.t0 rg.dst rg.r1
              , .xor rg.t1 rg.dst rg.r2
              , .and rg.t0 rg.t0 rg.t1 ]
  , branch := .bltz rg.t0 }

/-- 4-instruction flagless signed sub (`sub; slt; slt; bne`). -/
def seqSubSlt (rg : BinRegs) : FlaglessSeq :=
  { insns  := [ .sub rg.dst rg.r1 rg.r2
              , .slt rg.t0 rg.r2 x0
              , .slt rg.t1 rg.r1 rg.dst ]
  , branch := .bne rg.t0 rg.t1 }

/-- 2-instruction flagless signed constant add (`addi; blt` if `imm > 0`, `addi; bge` if `imm < 0`). -/
def seqAddImm (rg : UnaryRegs) (imm : BitVec 12) : FlaglessSeq :=
  { insns  := [ .addi rg.dst rg.r1 imm ]
  , branch := if 0 < imm.toInt then .blt rg.dst rg.r1 else .bge rg.dst rg.r1 }

/-- 3-instruction flagless signed negation (`sub dst, x0, r1; and t0, dst, r1; bltz t0`). -/
def seqNegAnd (rg : UnaryRegs) : FlaglessSeq :=
  { insns  := [ .sub rg.dst x0 rg.r1
              , .and rg.t0 rg.dst rg.r1 ]
  , branch := .bltz rg.t0 }

/-- 4-instruction flagless signed multiplication (`mul; mulh; srai 63; bne`). -/
def seqMulMulh (rg : BinRegs) : FlaglessSeq :=
  { insns  := [ .mul rg.dst rg.r1 rg.r2
              , .mulh rg.t0 rg.r1 rg.r2
              , .srai rg.t1 rg.dst ⟨63, by decide⟩ ]
  , branch := .bne rg.t0 rg.t1 }

/-- 2-instruction flagless unsigned add-with-carry (`add; sltu`) for BigInt multi-limb addition. -/
def seqUAddCarry (rg : BinRegs) : List Rv64Inst :=
  [ .add rg.dst rg.r1 rg.r2
  , .sltu rg.t0 rg.dst rg.r1 ]

/-- 2-instruction flagless unsigned sub-with-borrow (`sub; sltu`) for BigInt multi-limb subtraction. -/
def seqUSubBorrow (rg : BinRegs) : List Rv64Inst :=
  [ .sub rg.dst rg.r1 rg.r2
  , .sltu rg.t0 rg.r1 rg.r2 ]

private theorem bool_bv1_bne_eq (p q : Bool) :
    ((if p then (1 : BitVec 64) else 0) != (if q then (1 : BitVec 64) else 0)) = (p != q) := by
  cases p <;> cases q <;> decide

private theorem bool_bne_comm (p q : Bool) : (p != q) = (q != p) := by
  cases p <;> cases q <;> decide

/-- Soundness of the 4-instruction flagless signed `add` sequence (`add; slt; slt; bne`). -/
theorem seqAddSlt_sound (st : Rv64State) (rg : BinRegs) :
    let st' := execSeq st (seqAddSlt rg).insns
    let a := readReg st.regs rg.r1
    let b := readReg st.regs rg.r2
    (evalBranch st' (seqAddSlt rg).branch = true ↔ overflowsZ .addReg a b) ∧
    readReg st'.regs rg.dst = a + b ∧
    readReg st'.regs rg.r1 = a ∧
    readReg st'.regs rg.r2 = b := by
  dsimp only [seqAddSlt, execSeq, stepInst, evalBranch, overflowsZ, specZ]
  simp only [readReg_x0, readReg_writeReg_eq, readReg_writeReg_ne,
             rg.dst_ne_x0, rg.t0_ne_x0, rg.t1_ne_x0,
             rg.dst_ne_r1.symm, rg.dst_ne_r2.symm,
             rg.t0_ne_r1.symm, rg.t0_ne_r2.symm, rg.t0_ne_dst.symm,
             rg.t1_ne_r1.symm, rg.t1_ne_r2.symm, rg.t1_ne_dst.symm, rg.t1_ne_t0.symm,
             ne_eq, not_false_eq_true, and_self, and_true]
  rw [bool_bv1_bne_eq, bool_bne_comm]
  exact rv64_add_slt_overflow_iff _ _

/-- Soundness of the flagless `xor`-sign signed `add` sequence (`add; xor; xor; and; bltz`). -/
theorem seqAddXor_sound (st : Rv64State) (rg : BinRegs) :
    let st' := execSeq st (seqAddXor rg).insns
    let a := readReg st.regs rg.r1
    let b := readReg st.regs rg.r2
    (evalBranch st' (seqAddXor rg).branch = true ↔ overflowsZ .addXor a b) ∧
    readReg st'.regs rg.dst = a + b ∧
    readReg st'.regs rg.r1 = a ∧
    readReg st'.regs rg.r2 = b := by
  dsimp only [seqAddXor, execSeq, stepInst, evalBranch, overflowsZ, specZ]
  simp only [readReg_writeReg_eq, readReg_writeReg_ne,
             rg.dst_ne_x0, rg.t0_ne_x0, rg.t1_ne_x0,
             rg.dst_ne_r1.symm, rg.dst_ne_r2.symm,
             rg.t0_ne_r1.symm, rg.t0_ne_r2.symm, rg.t0_ne_dst.symm,
             rg.t1_ne_r1.symm, rg.t1_ne_r2.symm, rg.t1_ne_dst.symm, rg.t1_ne_t0.symm,
             ne_eq, not_false_eq_true, and_self, and_true]
  exact rv64_add_xor_overflow_iff _ _

/-- Soundness of the 4-instruction flagless signed `sub` sequence (`sub; slt; slt; bne`). -/
theorem seqSubSlt_sound (st : Rv64State) (rg : BinRegs) :
    let st' := execSeq st (seqSubSlt rg).insns
    let a := readReg st.regs rg.r1
    let b := readReg st.regs rg.r2
    (evalBranch st' (seqSubSlt rg).branch = true ↔ overflowsZ .subReg a b) ∧
    readReg st'.regs rg.dst = a - b ∧
    readReg st'.regs rg.r1 = a ∧
    readReg st'.regs rg.r2 = b := by
  dsimp only [seqSubSlt, execSeq, stepInst, evalBranch, overflowsZ, specZ]
  simp only [readReg_x0, readReg_writeReg_eq, readReg_writeReg_ne,
             rg.dst_ne_x0, rg.t0_ne_x0, rg.t1_ne_x0,
             rg.dst_ne_r1.symm, rg.dst_ne_r2.symm,
             rg.t0_ne_r1.symm, rg.t0_ne_r2.symm, rg.t0_ne_dst.symm,
             rg.t1_ne_r1.symm, rg.t1_ne_r2.symm, rg.t1_ne_dst.symm, rg.t1_ne_t0.symm,
             ne_eq, not_false_eq_true, and_self, and_true]
  rw [bool_bv1_bne_eq, bool_bne_comm]
  exact rv64_sub_slt_overflow_iff _ _

/-- Soundness of the 2-instruction flagless constant add (`addi; blt` / `addi; bge`) for `imm ≠ 0`. -/
theorem seqAddImm_sound (st : Rv64State) (rg : UnaryRegs) (imm : BitVec 12) (hnz : imm.toInt ≠ 0) :
    let st' := execSeq st (seqAddImm rg imm).insns
    let a := readReg st.regs rg.r1
    (evalBranch st' (seqAddImm rg imm).branch = true ↔ overflowsZ (.addImm imm) a 0) ∧
    readReg st'.regs rg.dst = a + signExt12 imm ∧
    readReg st'.regs rg.r1 = a := by
  dsimp only [seqAddImm, execSeq, stepInst, overflowsZ, specZ]
  refine ⟨?_, readReg_writeReg_eq _ _ _ rg.dst_ne_x0, readReg_writeReg_ne _ _ _ _ rg.dst_ne_r1.symm⟩
  by_cases hpos : 0 < imm.toInt
  · simp only [hpos, ↓reduceIte, evalBranch, readReg_writeReg_eq _ _ _ rg.dst_ne_x0,
               readReg_writeReg_ne _ _ _ _ rg.dst_ne_r1.symm]
    exact rv64_add_imm_pos_overflow_iff _ imm hpos
  · have hneg : imm.toInt < 0 := by omega
    simp only [hpos, ↓reduceIte, evalBranch, readReg_writeReg_eq _ _ _ rg.dst_ne_x0,
               readReg_writeReg_ne _ _ _ _ rg.dst_ne_r1.symm]
    exact rv64_add_imm_neg_overflow_iff _ imm hneg

/-- Soundness of the 3-instruction flagless signed negation (`sub; and; bltz`). -/
theorem seqNegAnd_sound (st : Rv64State) (rg : UnaryRegs) :
    let st' := execSeq st (seqNegAnd rg).insns
    let a := readReg st.regs rg.r1
    (evalBranch st' (seqNegAnd rg).branch = true ↔ overflowsZ .negReg a 0) ∧
    readReg st'.regs rg.dst = -a ∧
    readReg st'.regs rg.r1 = a := by
  dsimp only [seqNegAnd, execSeq, stepInst, evalBranch, overflowsZ, specZ]
  have hzs : (0 : BitVec 64) - readReg st.regs rg.r1 = -readReg st.regs rg.r1 :=
    BitVec.zero_sub _
  simp only [readReg_x0, hzs, readReg_writeReg_eq, readReg_writeReg_ne,
             rg.dst_ne_x0, rg.t0_ne_x0,
             rg.dst_ne_r1.symm, rg.t0_ne_r1.symm, rg.t0_ne_dst.symm,
             ne_eq, not_false_eq_true, and_self, and_true]
  exact rv64_neg_and_overflow_iff _

/-- Soundness of the 4-instruction flagless signed multiplication (`mul; mulh; srai 63; bne`). -/
theorem seqMulMulh_sound (st : Rv64State) (rg : BinRegs) :
    let st' := execSeq st (seqMulMulh rg).insns
    let a := readReg st.regs rg.r1
    let b := readReg st.regs rg.r2
    (evalBranch st' (seqMulMulh rg).branch = true ↔ overflowsZ .mulReg a b) ∧
    readReg st'.regs rg.dst = a * b ∧
    readReg st'.regs rg.r1 = a ∧
    readReg st'.regs rg.r2 = b := by
  dsimp only [seqMulMulh, execSeq, stepInst, evalBranch, overflowsZ, specZ]
  simp only [readReg_writeReg_eq, readReg_writeReg_ne,
             rg.dst_ne_x0, rg.t0_ne_x0, rg.t1_ne_x0,
             rg.dst_ne_r1.symm, rg.dst_ne_r2.symm,
             rg.t0_ne_r1.symm, rg.t0_ne_r2.symm, rg.t0_ne_dst.symm,
             rg.t1_ne_r1.symm, rg.t1_ne_r2.symm, rg.t1_ne_dst.symm, rg.t1_ne_t0.symm,
             ne_eq, not_false_eq_true, and_self, and_true]
  exact rv64_mul_mulh_overflow_iff _ _

/-- Soundness of the 2-instruction flagless unsigned add-with-carry (`add; sltu`)
    for BigInt multi-limb addition. -/
theorem seqUAddCarry_sound (st : Rv64State) (rg : BinRegs) :
    let st' := execSeq st (seqUAddCarry rg)
    let a := readReg st.regs rg.r1
    let b := readReg st.regs rg.r2
    (readReg st'.regs rg.dst).toNat + (readReg st'.regs rg.t0).toNat * 2^64 = a.toNat + b.toNat := by
  dsimp only [seqUAddCarry, execSeq, stepInst]
  simp only [readReg_writeReg_eq, readReg_writeReg_ne,
             rg.dst_ne_x0, rg.t0_ne_x0, rg.dst_ne_r1.symm, rg.t0_ne_dst.symm,
             ne_eq, not_false_eq_true]
  generalize ha_eq : readReg st.regs rg.r1 = a
  generalize hb_eq : readReg st.regs rg.r2 = b
  have ha := a.isLt
  have hb := b.isLt
  by_cases hc : BitVec.ult (a + b) a = true
  · simp only [hc, ↓reduceIte]
    have hge : 2^64 ≤ a.toNat + b.toNat := (rv64_uadd_sltu_carry_iff a b).mp hc
    rw [BitVec.toNat_add]
    have h1 : (1 : BitVec 64).toNat = 1 := by decide
    rw [h1]
    omega
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]
    have hlt : a.toNat + b.toNat < 2^64 :=
      Classical.byContradiction fun hge =>
        hc ((rv64_uadd_sltu_carry_iff a b).mpr (by omega))
    rw [BitVec.toNat_add]
    have h0 : (0 : BitVec 64).toNat = 0 := by decide
    rw [h0]
    omega

/-- Soundness of the 2-instruction flagless unsigned sub-with-borrow (`sub; sltu`)
    for BigInt multi-limb subtraction. -/
theorem seqUSubBorrow_sound (st : Rv64State) (rg : BinRegs) :
    let st' := execSeq st (seqUSubBorrow rg)
    let a := readReg st.regs rg.r1
    let b := readReg st.regs rg.r2
    ((readReg st'.regs rg.dst).toNat : Int) - ((readReg st'.regs rg.t0).toNat : Int) * I64_MOD_INT =
      (a.toNat : Int) - (b.toNat : Int) := by
  dsimp only [seqUSubBorrow, execSeq, stepInst]
  simp only [readReg_writeReg_eq, readReg_writeReg_ne,
             rg.dst_ne_x0, rg.t0_ne_x0, rg.dst_ne_r1.symm, rg.dst_ne_r2.symm, rg.t0_ne_dst.symm,
             ne_eq, not_false_eq_true]
  generalize ha_eq : readReg st.regs rg.r1 = a
  generalize hb_eq : readReg st.regs rg.r2 = b
  have ha := a.isLt
  have hb := b.isLt
  have hsub : (a - b).toNat = (2^64 - b.toNat + a.toNat) % 2^64 := BitVec.toNat_sub a b
  by_cases hbr : BitVec.ult a b = true
  · simp only [hbr, ↓reduceIte]
    have hlt : a.toNat < b.toNat := (bv64_ult_iff a b).mp hbr
    have h1 : (1 : BitVec 64).toNat = 1 := by decide
    rw [h1, hsub]
    simp only [I64_MOD_INT]
    omega
  · simp only [hbr, Bool.false_eq_true, ↓reduceIte]
    have hge : b.toNat ≤ a.toNat :=
      Classical.byContradiction fun hlt =>
        hbr ((bv64_ult_iff a b).mpr (by omega))
    have h0 : (0 : BitVec 64).toNat = 0 := by decide
    rw [h0, hsub]
    simp only [I64_MOD_INT]
    omega

/-! ============================================================================
    Part 5: Master Fast/Slow BigInt Dispatch Soundness & Frame Preservation
    ============================================================================ -/

/-- Exact fast-path vs. cold-stub BigInt dispatch semantics for an RV64 checked sequence:
    - If the flagless branch is NOT taken (`false`), return the fast-path `dst` register as `Int`.
    - If the flagless branch IS taken (`true`), invoke the cold `S1BigInt` slow-path stub on
      the preserved post-sequence operand registers `r1`, `r2` to compute the exact Z value. -/
def evalFastSlowDispatch (st : Rv64State) (seq : FlaglessSeq) (dst r1 r2 : Reg)
    (op : BigIntOp) : Int :=
  let st' := execSeq st seq.insns
  if evalBranch st' seq.branch then
    specZ op (readReg st'.regs r1) (readReg st'.regs r2)
  else
    (readReg st'.regs dst).toInt

/-- Helper: when `inI64 (a.toInt * b.toInt)`, `(a * b).toInt = a.toInt * b.toInt`. -/
theorem bv64_mul_toInt_of_inI64 (a b : BitVec 64) (hin : inI64 (a.toInt * b.toInt)) :
    (a * b).toInt = a.toInt * b.toInt := by
  rw [BitVec.toInt_mul]
  simp only [inI64, I64_MIN_INT, I64_MAX_INT, Int.bmod] at hin ⊢
  omega

/-- Helper: when `inI64 (-a.toInt)`, `(-a).toInt = -a.toInt`. -/
theorem bv64_neg_toInt_of_inI64 (a : BitVec 64) (hin : inI64 (-a.toInt)) :
    (-a).toInt = -a.toInt := by
  rw [BitVec.toInt_neg]
  simp only [inI64, I64_MIN_INT, I64_MAX_INT, Int.bmod] at hin ⊢
  omega

/-- Compiler lowering map from `BigIntOp` to its 2-4 instruction flagless RV64 sequence. -/
def compileFlagless (op : BigIntOp) (rg : BinRegs) : FlaglessSeq :=
  match op with
  | .addReg     => seqAddSlt rg
  | .addXor     => seqAddXor rg
  | .subReg     => seqSubSlt rg
  | .addImm imm => seqAddImm rg.toUnary imm
  | .negReg     => seqNegAnd rg.toUnary
  | .mulReg     => seqMulMulh rg

/-- Master Soundness Theorem:
    For every RV64 state satisfying `x0Invariant`, every valid disjoint register assignment `rg`,
    and every checked `BigIntOp` (with non-zero immediate for `addImm`), the compiled 2-4 instruction
    flagless RV64 sequence:
      1. Preserves the architectural `x0 = 0` invariant,
      2. Preserves every register `r ∉ {dst, t0, t1}` untouched (including live operands `r1`, `r2`),
      3. Triggers the cold BigInt stub branch IF AND ONLY IF the exact Z result overflows signed `i64`,
      4. Produces the EXACT mathematical Z result `specZ op a b` across both fast and slow paths. -/
theorem rv64_flagless_bigint_master_soundness
    (st : Rv64State) (hx0 : x0Invariant st) (rg : BinRegs) (op : BigIntOp)
    (himm : ∀ imm, op = .addImm imm → imm.toInt ≠ 0) :
    let seq := compileFlagless op rg
    let st' := execSeq st seq.insns
    let a := readReg st.regs rg.r1
    let b := readReg st.regs rg.r2
    x0Invariant st' ∧
    (∀ r : Reg, r ≠ rg.dst → r ≠ rg.t0 → r ≠ rg.t1 → readReg st'.regs r = readReg st.regs r) ∧
    (evalBranch st' seq.branch = true ↔ overflowsZ op a b) ∧
    evalFastSlowDispatch st seq rg.dst rg.r1 rg.r2 op = specZ op a b := by
  cases op with
  | addReg =>
      dsimp only [compileFlagless, evalFastSlowDispatch]
      have h := seqAddSlt_sound st rg
      rcases h with ⟨hbr, hdst, hr1, hr2⟩
      refine ⟨execSeq_preserves_x0 st _ hx0, ?_, hbr, ?_⟩
      · intro r hd ht0 ht1
        apply execSeq_preserves_nonwritten
        intro ins hins
        simp only [seqAddSlt, List.mem_cons, List.not_mem_nil, or_false] at hins
        rcases hins with rfl | rfl | rfl <;> assumption
      · by_cases hov : evalBranch (execSeq st (seqAddSlt rg).insns) (seqAddSlt rg).branch = true
        · simp only [hov, ↓reduceIte, hr1, hr2]
        · simp only [hov, hdst]
          have hno : inI64 (specZ .addReg (readReg st.regs rg.r1) (readReg st.regs rg.r2)) :=
            Classical.byContradiction fun hnot => hov (hbr.mpr hnot)
          rcases bv64_add_toInt_cases (readReg st.regs rg.r1) (readReg st.regs rg.r2) with
            ⟨_, heq⟩ | ⟨hhi, _⟩ | ⟨hlo, _⟩
          · exact heq
          · exfalso; simp only [inI64, specZ, I64_MIN_INT, I64_MAX_INT] at *; omega
          · exfalso; simp only [inI64, specZ, I64_MIN_INT, I64_MAX_INT] at *; omega
  | addXor =>
      dsimp only [compileFlagless, evalFastSlowDispatch]
      have h := seqAddXor_sound st rg
      rcases h with ⟨hbr, hdst, hr1, hr2⟩
      refine ⟨execSeq_preserves_x0 st _ hx0, ?_, hbr, ?_⟩
      · intro r hd ht0 ht1
        apply execSeq_preserves_nonwritten
        intro ins hins
        simp only [seqAddXor, List.mem_cons, List.not_mem_nil, or_false] at hins
        rcases hins with rfl | rfl | rfl | rfl <;> assumption
      · by_cases hov : evalBranch (execSeq st (seqAddXor rg).insns) (seqAddXor rg).branch = true
        · simp only [hov, ↓reduceIte, hr1, hr2]
        · simp only [hov, hdst]
          have hno : inI64 (specZ .addXor (readReg st.regs rg.r1) (readReg st.regs rg.r2)) :=
            Classical.byContradiction fun hnot => hov (hbr.mpr hnot)
          rcases bv64_add_toInt_cases (readReg st.regs rg.r1) (readReg st.regs rg.r2) with
            ⟨_, heq⟩ | ⟨hhi, _⟩ | ⟨hlo, _⟩
          · exact heq
          · exfalso; simp only [inI64, specZ, I64_MIN_INT, I64_MAX_INT] at *; omega
          · exfalso; simp only [inI64, specZ, I64_MIN_INT, I64_MAX_INT] at *; omega
  | subReg =>
      dsimp only [compileFlagless, evalFastSlowDispatch]
      have h := seqSubSlt_sound st rg
      rcases h with ⟨hbr, hdst, hr1, hr2⟩
      refine ⟨execSeq_preserves_x0 st _ hx0, ?_, hbr, ?_⟩
      · intro r hd ht0 ht1
        apply execSeq_preserves_nonwritten
        intro ins hins
        simp only [seqSubSlt, List.mem_cons, List.not_mem_nil, or_false] at hins
        rcases hins with rfl | rfl | rfl <;> assumption
      · by_cases hov : evalBranch (execSeq st (seqSubSlt rg).insns) (seqSubSlt rg).branch = true
        · simp only [hov, ↓reduceIte, hr1, hr2]
        · simp only [hov, hdst]
          have hno : inI64 (specZ .subReg (readReg st.regs rg.r1) (readReg st.regs rg.r2)) :=
            Classical.byContradiction fun hnot => hov (hbr.mpr hnot)
          rcases bv64_sub_toInt_cases (readReg st.regs rg.r1) (readReg st.regs rg.r2) with
            ⟨_, heq⟩ | ⟨hhi, _⟩ | ⟨hlo, _⟩
          · exact heq
          · exfalso; simp only [inI64, specZ, I64_MIN_INT, I64_MAX_INT] at *; omega
          · exfalso; simp only [inI64, specZ, I64_MIN_INT, I64_MAX_INT] at *; omega
  | addImm imm =>
      dsimp only [compileFlagless, evalFastSlowDispatch]
      have hnz : imm.toInt ≠ 0 := himm imm rfl
      have h := seqAddImm_sound st rg.toUnary imm hnz
      rcases h with ⟨hbr, hdst, hr1⟩
      refine ⟨execSeq_preserves_x0 st _ hx0, ?_, ?_, ?_⟩
      · intro r hd _ _
        apply execSeq_preserves_nonwritten
        intro ins hins
        simp only [seqAddImm, BinRegs.toUnary, List.mem_cons, List.not_mem_nil, or_false] at hins
        rcases hins with rfl
        exact hd
      · simpa only [overflowsZ, specZ, BinRegs.toUnary] using hbr
      · by_cases hov : evalBranch (execSeq st (seqAddImm rg.toUnary imm).insns)
            (seqAddImm rg.toUnary imm).branch = true
        · simp only [hov, ↓reduceIte, specZ]
          have hr1' : readReg (execSeq st (seqAddImm rg.toUnary imm).insns).regs rg.r1 =
              readReg st.regs rg.r1 := hr1
          rw [hr1']
        · simp only [hov, Bool.false_eq_true, ↓reduceIte]
          have hdst' : readReg (execSeq st (seqAddImm rg.toUnary imm).insns).regs rg.dst =
              readReg st.regs rg.r1 + signExt12 imm := hdst
          rw [hdst']
          have hno : inI64 ((readReg st.regs rg.r1).toInt + imm.toInt) :=
            Classical.byContradiction fun hnot => hov (hbr.mpr hnot)
          have hse := signExt12_toInt imm
          rcases bv64_add_toInt_cases (readReg st.regs rg.r1) (signExt12 imm) with
            ⟨_, heq⟩ | ⟨hhi, _⟩ | ⟨hlo, _⟩
          · rw [heq, hse]; rfl
          · exfalso; rw [hse] at hhi; simp only [inI64, I64_MIN_INT, I64_MAX_INT] at *; omega
          · exfalso; rw [hse] at hlo; simp only [inI64, I64_MIN_INT, I64_MAX_INT] at *; omega
  | negReg =>
      dsimp only [compileFlagless, evalFastSlowDispatch]
      have h := seqNegAnd_sound st rg.toUnary
      rcases h with ⟨hbr, hdst, hr1⟩
      refine ⟨execSeq_preserves_x0 st _ hx0, ?_, ?_, ?_⟩
      · intro r hd ht0 _
        apply execSeq_preserves_nonwritten
        intro ins hins
        simp only [seqNegAnd, BinRegs.toUnary, List.mem_cons, List.not_mem_nil, or_false] at hins
        rcases hins with rfl | rfl <;> assumption
      · simpa only [overflowsZ, specZ, BinRegs.toUnary] using hbr
      · by_cases hov : evalBranch (execSeq st (seqNegAnd rg.toUnary).insns)
            (seqNegAnd rg.toUnary).branch = true
        · simp only [hov, ↓reduceIte, specZ]
          have hr1' : readReg (execSeq st (seqNegAnd rg.toUnary).insns).regs rg.r1 =
              readReg st.regs rg.r1 := hr1
          rw [hr1']
        · simp only [hov, Bool.false_eq_true, ↓reduceIte]
          have hdst' : readReg (execSeq st (seqNegAnd rg.toUnary).insns).regs rg.dst =
              -readReg st.regs rg.r1 := hdst
          rw [hdst']
          have hno : inI64 (-(readReg st.regs rg.r1).toInt) :=
            Classical.byContradiction fun hnot => hov (hbr.mpr hnot)
          exact bv64_neg_toInt_of_inI64 (readReg st.regs rg.r1) hno
  | mulReg =>
      dsimp only [compileFlagless, evalFastSlowDispatch]
      have h := seqMulMulh_sound st rg
      rcases h with ⟨hbr, hdst, hr1, hr2⟩
      refine ⟨execSeq_preserves_x0 st _ hx0, ?_, hbr, ?_⟩
      · intro r hd ht0 ht1
        apply execSeq_preserves_nonwritten
        intro ins hins
        simp only [seqMulMulh, List.mem_cons, List.not_mem_nil, or_false] at hins
        rcases hins with rfl | rfl | rfl <;> assumption
      · by_cases hov : evalBranch (execSeq st (seqMulMulh rg).insns) (seqMulMulh rg).branch = true
        · simp only [hov, ↓reduceIte, hr1, hr2]
        · simp only [hov, hdst]
          have hno : inI64 ((readReg st.regs rg.r1).toInt * (readReg st.regs rg.r2).toInt) :=
            Classical.byContradiction fun hnot => hov (hbr.mpr hnot)
          exact bv64_mul_toInt_of_inI64 (readReg st.regs rg.r1) (readReg st.regs rg.r2) hno

/-! ============================================================================
    Part 6: Negative-Control Counterexample & Refutation Theorems (5 Refutations)
    ============================================================================ -/

/-- Negative Control 1: Using raw unsigned `sltu (a + b) a` (without `xor` sign-bit biasing
    or signed `slt`) as a signed 64-bit overflow detector is UNSOUND:
      - Misses real signed overflow at `(INT64_MAX, 1)` (`sltu = false` despite `2^63 ∉ inI64`),
      - False-positives at `(-1, 1)` (`sltu = true` despite `0 ∈ inI64`). -/
theorem neg_ctrl_raw_sltu_unsound_for_signed_add :
    ¬ (∀ a b : BitVec 64, BitVec.ult (a + b) a = true ↔ ¬ inI64 (a.toInt + b.toInt)) := by
  intro h
  have h1 := (h INT64_MAX 1).mpr
  have hov : ¬ inI64 (INT64_MAX.toInt + (1 : BitVec 64).toInt) := by
    simp only [inI64, INT64_MAX, I64_MIN_INT, I64_MAX_INT]
    decide
  have hult : BitVec.ult (INT64_MAX + 1) INT64_MAX = false := by decide
  have ht := h1 hov
  rw [hult] at ht
  exact Bool.false_ne_true ht

/-- Negative Control 2: Reusing the `add` operand order (`slt t1, dst, r1`) for signed `sub`
    instead of (`slt t1, r1, dst`) is UNSOUND:
    At `(a = 0, b = 1)`, `0 - 1 = -1 ∈ inI64` (no overflow), yet the swapped predicate returns `true`. -/
theorem neg_ctrl_sub_swapped_slt_operands_unsound :
    ¬ (∀ a b : BitVec 64,
        (BitVec.slt (a - b) a != BitVec.slt b 0) = true ↔ ¬ inI64 (a.toInt - b.toInt)) := by
  intro h
  have h1 := (h 0 1).mp
  have hbad : (BitVec.slt ((0 : BitVec 64) - 1) 0 != BitVec.slt (1 : BitVec 64) 0) = true := by
    decide
  have hno : inI64 ((0 : BitVec 64).toInt - (1 : BitVec 64).toInt) := by
    simp only [inI64, I64_MIN_INT, I64_MAX_INT]
    decide
  exact h1 hbad hno

/-- Negative Control 3: Using `blt dst, r1` instead of `bge dst, r1` for a negative constant
    `addi` (`imm = -1`) is UNSOUND:
    At `a = INT64_MIN, imm = -1`, `a + imm` overflows signed `i64`, yet `blt (a + (-1)) a = false`. -/
theorem neg_ctrl_add_imm_wrong_branch_dir_unsound :
    ¬ (∀ a : BitVec 64,
        BitVec.slt (a + signExt12 (-1 : BitVec 12)) a = true ↔
        ¬ inI64 (a.toInt + (-1 : BitVec 12).toInt)) := by
  intro h
  have h1 := (h INT64_MIN).mpr
  have hov : ¬ inI64 (INT64_MIN.toInt + (-1 : BitVec 12).toInt) := by
    simp only [inI64, INT64_MIN, I64_MIN_INT, I64_MAX_INT]
    decide
  have hblt : BitVec.slt (INT64_MIN + signExt12 (-1 : BitVec 12)) INT64_MIN = false := by
    decide
  have ht := h1 hov
  rw [hblt] at ht
  exact Bool.false_ne_true ht

/-- Negative Control 4: Using logical shift right `srli 63` instead of arithmetic shift right
    `srai 63` in the 4-instruction `mul` overflow check is UNSOUND:
    At `(a = -1, b = 1)`, `-1 * 1 = -1 ∈ inI64` (no overflow), yet `mulh(-1, 1) = -1 ≠ 1 = srli(-1, 63)`. -/
theorem neg_ctrl_mul_srli_instead_of_srai_unsound :
    ¬ (∀ a b : BitVec 64,
        (rv64Mulh a b != BitVec.ushiftRight (a * b) 63) = true ↔
        ¬ inI64 (a.toInt * b.toInt)) := by
  intro h
  have h1 := (h (-1) 1).mp
  have hbad : (rv64Mulh (-1) 1 != BitVec.ushiftRight ((-1 : BitVec 64) * 1) 63) = true := by
    decide
  have hno : inI64 ((-1 : BitVec 64).toInt * (1 : BitVec 64).toInt) := by
    simp only [inI64, I64_MIN_INT, I64_MAX_INT]
    decide
  exact h1 hbad hno

/-- Negative Control 5: Violating the register-disjointness invariant (`dst = r1` without a
    scratch destination) clobbers `r1` before the cold BigInt stub branch, corrupting the
    operand passed to the slow-path BigInt runtime:
    At `a = INT64_MAX, b = 1` with `dst = r1 = x10, r2 = x11`, `add x10, x10, x11` overwrites
    `x10` with `INT64_MIN ≠ INT64_MAX`. -/
theorem neg_ctrl_aliased_dst_clobbers_cold_stub_operand :
    ∃ (st : Rv64State) (r1 r2 : Reg),
      x0Invariant st ∧
      readReg st.regs r1 = INT64_MAX ∧
      readReg st.regs r2 = 1 ∧
      let st' := execSeq st [.add r1 r1 r2]
      readReg st'.regs r1 ≠ INT64_MAX := by
  let r1 : Reg := ⟨10, by decide⟩
  let r2 : Reg := ⟨11, by decide⟩
  let rf : RegFile := fun r =>
    if r = r1 then INT64_MAX else if r = r2 then 1 else 0
  let st : Rv64State := { regs := rf, bigintActive := false }
  refine ⟨st, r1, r2, ?_, ?_, ?_, ?_⟩
  · unfold x0Invariant; decide
  · decide
  · decide
  · decide

/-! ============================================================================
    Part 7: Zero-Trust `#print axioms` Verification
    ============================================================================ -/

#print axioms ZedVerify.Rv64FlaglessBigIntOverflowSound.rv64_flagless_bigint_master_soundness

end ZedVerify.Rv64FlaglessBigIntOverflowSound
