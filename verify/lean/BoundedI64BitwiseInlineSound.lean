/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proof (`w82_lean_01_bounded_i64_bitops`):
  Bounded-i64 Bitwise Inline (`s1_int_bitand/bitor/bitxor/shr/shl` -> raw x64) Soundness
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/BoundedI64BitwiseInlineSound.lean

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proof (zero `sorry`, zero `admit`, zero custom `axiom`,
  zero `unsafe`, zero `implemented_by`, zero `extern`, zero `partial`, zero `native_decide`)
  proving that for any two tagged-small-int / unboxed `i64` values proven within
  `[-2^61, 2^61 - 1]` and shift amount `0 <= k <= 62`:
    1. Raw 64-bit `and` / `or` / `xor` / `sar` / `shl` (with non-overflow check for `shl`)
       produces the EXACT same mathematical integer as arbitrary-precision BigInt bitwise
       semantics (`s1_int_bitand`, `s1_int_bitor`, `s1_int_bitxor`, `s1_int_shr`, `s1_int_shl`).
    2. Every bounded result in `[-2^61, 2^61 - 1]` is strictly disjoint from the runtime BigInt
       handle tag (`S1_BI_TAG_MASK = 0xFFFFFFFFFF000000`, `S1_BI_TAG_VAL = 0x5A45444249000000`),
       so `s1_bi_sanitize_i64` performs zero heap allocations.
    3. Eliding `s1_int_drop` on bounded values preserves exact heap reference-count balance
       (every live BigInt slot's RC and global `activeCount` are identically preserved).

  Verify with:
    lean --trust=0 -DwarningAsError=true verify/lean/BoundedI64BitwiseInlineSound.lean
-/

namespace ZedVerify.BoundedI64BitwiseInlineSound

/-! ============================================================================
    Part 1: Machine Constants, `[-2^61, 2^61 - 1]` Bounds & BigInt Tag Disjointness
    ============================================================================ -/

/-- Minimum signed 64-bit integer: `-2^63`. -/
def I64_MIN : Int := -(2 ^ 63)

/-- Maximum signed 64-bit integer: `2^63 - 1`. -/
def I64_MAX : Int := 2 ^ 63 - 1

/-- Lower bound of the proven bounded-i62 small-int interval: `-2^61`. -/
def BOUNDED_I62_MIN : Int := -(2 ^ 61)

/-- Upper bound of the proven bounded-i62 small-int interval: `2^61 - 1`. -/
def BOUNDED_I62_MAX : Int := 2 ^ 61 - 1

/-- Maximum inline shift amount: `62` (`0 ≤ k ≤ 62`). -/
def SHIFT_MAX : Nat := 62

/-- Exact signed 64-bit representability predicate: `-2^63 ≤ x ≤ 2^63 - 1`. -/
def fitsI64 (x : Int) : Prop :=
  I64_MIN ≤ x ∧ x ≤ I64_MAX

/-- Bounded small-int range predicate: `-2^61 ≤ x ≤ 2^61 - 1`. -/
def inBoundedI62 (x : Int) : Prop :=
  BOUNDED_I62_MIN ≤ x ∧ x ≤ BOUNDED_I62_MAX

/-- Valid inline shift amount predicate: `0 ≤ k ≤ 62`. -/
def validShift (k : Nat) : Prop :=
  k ≤ SHIFT_MAX

instance (x : Int) : Decidable (fitsI64 x) := by
  unfold fitsI64; infer_instance

instance (x : Int) : Decidable (inBoundedI62 x) := by
  unfold inBoundedI62; infer_instance

instance (k : Nat) : Decidable (validShift k) := by
  unfold validShift; infer_instance

/-- Runtime BigInt handle tag mask (`S1_BI_TAG_MASK` in `rt_shim.c`). -/
def S1_BI_TAG_MASK : BitVec 64 := BitVec.ofNat 64 0xFFFFFFFFFF000000

/-- Runtime BigInt handle tag value (`S1_BI_TAG_VAL` in `rt_shim.c`). -/
def S1_BI_TAG_VAL : BitVec 64 := BitVec.ofNat 64 0x5A45444249000000

/-- Runtime 24-bit BigInt slot index mask (`S1_BI_SLOT_MAX` in `rt_shim.c`). -/
def S1_BI_SLOT_MASK : BitVec 64 := BitVec.ofNat 64 0x00FFFFFF

/-- Runtime tag test matching `s1_val_has_bi_tag(w)` in `rt_shim.c`. -/
def hasBiTag (w : BitVec 64) : Bool :=
  (w &&& S1_BI_TAG_MASK) == S1_BI_TAG_VAL

/-- Pack a 24-bit BigInt slot index into a tagged 64-bit handle (`s1_bi_pack_handle`). -/
def packBiHandle (slot : Nat) : BitVec 64 :=
  S1_BI_TAG_VAL ||| (BitVec.ofNat 64 slot &&& S1_BI_SLOT_MASK)

/-- Extract the 24-bit slot index from a tagged BigInt handle. -/
def unpackBiSlot (w : BitVec 64) : Nat :=
  (w &&& S1_BI_SLOT_MASK).toNat

theorem inBoundedI62_implies_fitsI64 {x : Int} (h : inBoundedI62 x) : fitsI64 x := by
  unfold inBoundedI62 BOUNDED_I62_MIN BOUNDED_I62_MAX at h
  unfold fitsI64 I64_MIN I64_MAX
  omega

theorem toInt_ofInt64_eq {x : Int} (h : fitsI64 x) :
    (BitVec.ofInt 64 x).toInt = x := by
  rw [BitVec.toInt_ofInt]
  apply Int.bmod_eq_of_le
  · unfold fitsI64 I64_MIN at h; omega
  · unfold fitsI64 I64_MAX at h; omega

theorem inBoundedI62_ofNat_iff (n : Nat) :
    inBoundedI62 (Int.ofNat n) ↔ n < 2 ^ 61 := by
  unfold inBoundedI62 BOUNDED_I62_MIN BOUNDED_I62_MAX
  rw [Int.ofNat_eq_natCast]
  omega

theorem inBoundedI62_negSucc_iff (n : Nat) :
    inBoundedI62 (Int.negSucc n) ↔ n < 2 ^ 61 := by
  unfold inBoundedI62 BOUNDED_I62_MIN BOUNDED_I62_MAX
  omega

theorem fitsI64_ofNat_iff (n : Nat) :
    fitsI64 (Int.ofNat n) ↔ n < 2 ^ 63 := by
  unfold fitsI64 I64_MIN I64_MAX
  rw [Int.ofNat_eq_natCast]
  omega

theorem fitsI64_negSucc_iff (n : Nat) :
    fitsI64 (Int.negSucc n) ↔ n < 2 ^ 63 := by
  unfold fitsI64 I64_MIN I64_MAX
  omega

/-- Every integer in `[-2^61, 2^61 - 1]` encodes to a `BitVec 64` that is strictly
    disjoint from the runtime BigInt handle tag (`S1_BI_TAG_VAL = 0x5A45444249000000`). -/
theorem inBoundedI62_disjoint_biTag {x : Int} (hx : inBoundedI62 x) :
    hasBiTag (BitVec.ofInt 64 x) = false := by
  have hfit : fitsI64 x := inBoundedI62_implies_fitsI64 hx
  have htoInt : (BitVec.ofInt 64 x).toInt = x := toInt_ofInt64_eq hfit
  unfold hasBiTag
  rw [beq_eq_false_iff_ne]
  intro heq
  have htoNat : ((BitVec.ofInt 64 x) &&& S1_BI_TAG_MASK).toNat = S1_BI_TAG_VAL.toNat :=
    congrArg BitVec.toNat heq
  have hle : ((BitVec.ofInt 64 x) &&& S1_BI_TAG_MASK).toNat ≤ (BitVec.ofInt 64 x).toNat := by
    rw [BitVec.toNat_and]
    exact Nat.and_le_left
  have hval : S1_BI_TAG_VAL.toNat = 0x5A45444249000000 := by decide
  have hcond := BitVec.toInt_eq_toNat_cond (BitVec.ofInt 64 x)
  rw [htoInt] at hcond
  unfold inBoundedI62 BOUNDED_I62_MIN BOUNDED_I62_MAX at hx
  by_cases hsign : 2 * (BitVec.ofInt 64 x).toNat < 2 ^ 64
  · simp only [hsign, ↓reduceIte] at hcond
    -- Positive case: x ∈ [0, 2^61 - 1], so toNat < 2^61 < 0x5A45444249000000
    omega
  · simp only [hsign, ↓reduceIte] at hcond
    -- Negative case: x ∈ [-2^61, -1], so toNat ≥ 2^64 - 2^61.
    -- Its top bit (bit 63) is 1, whereas bit 63 of S1_BI_TAG_VAL is 0.
    have hbit63 : ((BitVec.ofInt 64 x) &&& S1_BI_TAG_MASK).getLsbD 63 =
        S1_BI_TAG_VAL.getLsbD 63 := congrArg (fun v => v.getLsbD 63) heq
    rw [BitVec.getLsbD_and] at hbit63
    have hmask63 : S1_BI_TAG_MASK.getLsbD 63 = true := by decide
    have hval63 : S1_BI_TAG_VAL.getLsbD 63 = false := by decide
    rw [hmask63, hval63, Bool.and_true] at hbit63
    rw [BitVec.getLsbD] at hbit63
    have hge : (BitVec.ofInt 64 x).toNat ≥ 2 ^ 63 := by omega
    have hlt : (BitVec.ofInt 64 x).toNat < 2 ^ 64 := (BitVec.ofInt 64 x).isLt
    have hdiv : (BitVec.ofInt 64 x).toNat / 2 ^ 63 = 1 := by omega
    have htb : (BitVec.ofInt 64 x).toNat.testBit 63 = true := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
      decide
    rw [htb] at hbit63
    exact Bool.noConfusion hbit63

/-- Every packed BigInt handle satisfies `hasBiTag = true`. -/
theorem packBiHandle_hasBiTag (slot : Nat) :
    hasBiTag (packBiHandle slot) = true := by
  unfold hasBiTag packBiHandle
  rw [beq_iff_eq]
  apply BitVec.eq_of_getLsbD_eq
  intro i _hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
  have hdisj : (S1_BI_SLOT_MASK &&& S1_BI_TAG_MASK) = 0#64 := by decide
  have hmask_val : (S1_BI_TAG_VAL &&& S1_BI_TAG_MASK) = S1_BI_TAG_VAL := by decide
  have h1 := congrArg (fun v => v.getLsbD i) hdisj
  have h2 := congrArg (fun v => v.getLsbD i) hmask_val
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at h1 h2
  cases hm : S1_BI_TAG_MASK.getLsbD i
  · rw [hm, Bool.and_false] at h2
    simp only [Bool.and_false]
    exact h2
  · rw [hm, Bool.and_true] at h1 h2
    simp [h1]

/-- Unpacking a packed 24-bit slot (`slot < 2^24`) recovers `slot` exactly. -/
theorem unpackBiSlot_packBiHandle {slot : Nat} (hslot : slot < 2 ^ 24) :
    unpackBiSlot (packBiHandle slot) = slot := by
  unfold unpackBiSlot packBiHandle
  have h : ((S1_BI_TAG_VAL ||| (BitVec.ofNat 64 slot &&& S1_BI_SLOT_MASK)) &&& S1_BI_SLOT_MASK) =
      BitVec.ofNat 64 slot := by
    apply BitVec.eq_of_getLsbD_eq
    intro i _hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
    have hdisj : (S1_BI_TAG_VAL &&& S1_BI_SLOT_MASK) = 0#64 := by decide
    have h1 := congrArg (fun v => v.getLsbD i) hdisj
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at h1
    cases hs : S1_BI_SLOT_MASK.getLsbD i
    · simp only [Bool.and_false]
      have hge24 : 24 ≤ i := by
        cases Nat.lt_or_ge i 24 with
        | inl hi24 =>
          have htrue : S1_BI_SLOT_MASK.getLsbD i = true := by
            unfold S1_BI_SLOT_MASK
            rw [BitVec.getLsbD, BitVec.toNat_ofNat]
            have : (0x00FFFFFF % 2 ^ 64) = 2 ^ 24 - 1 := by decide
            rw [this, Nat.testBit_two_pow_sub_one]
            exact decide_eq_true hi24
          rw [htrue] at hs
          exact Bool.noConfusion hs
        | inr hge => exact hge
      symm
      rw [BitVec.getLsbD, BitVec.toNat_ofNat]
      have hmod : slot % 2 ^ 64 = slot := Nat.mod_eq_of_lt (by omega)
      rw [hmod]
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hslot (Nat.pow_le_pow_right (by omega) hge24))
    · rw [hs, Bool.and_true] at h1
      simp [h1]
  rw [h, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by omega)


/-! ============================================================================
    Part 2: Arbitrary-Precision Two's-Complement BigInt Bitwise & Shift Semantics
    ============================================================================ -/

/-- Exact bit `i` of an arbitrary-precision two's-complement integer `x : Int`.
    - For `x = ofNat n ≥ 0`: `n.testBit i` (zero-extended above MSB).
    - For `x = negSucc n = -(n + 1) < 0`: `!(n.testBit i)` (one-extended above MSB). -/
def intTestBit : Int → Nat → Bool
  | Int.ofNat n, i   => n.testBit i
  | Int.negSucc n, i => !(n.testBit i)

/-- Auxiliary `Nat` bitwise difference `a &&& ~~~b = a ^^^ (a &&& b)`. -/
def natAndNot (a b : Nat) : Nat :=
  a ^^^ (a &&& b)

theorem natAndNot_testBit (a b i : Nat) :
    (natAndNot a b).testBit i = (a.testBit i && !(b.testBit i)) := by
  unfold natAndNot
  rw [Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl

theorem natAndNot_lt_two_pow {a b n : Nat} (ha : a < 2 ^ n) :
    natAndNot a b < 2 ^ n := by
  unfold natAndNot
  have hand : a &&& b < 2 ^ n := Nat.lt_of_le_of_lt Nat.and_le_left ha
  exact Nat.xor_lt_two_pow ha hand

/-- Arbitrary-precision two's-complement BigInt bitwise AND (`s1_int_bitand`). -/
def bigIntBitAnd : Int → Int → Int
  | Int.ofNat a,   Int.ofNat b   => Int.ofNat (a &&& b)
  | Int.ofNat a,   Int.negSucc b => Int.ofNat (natAndNot a b)
  | Int.negSucc a, Int.ofNat b   => Int.ofNat (natAndNot b a)
  | Int.negSucc a, Int.negSucc b => Int.negSucc (a ||| b)

/-- Arbitrary-precision two's-complement BigInt bitwise OR (`s1_int_bitor`). -/
def bigIntBitOr : Int → Int → Int
  | Int.ofNat a,   Int.ofNat b   => Int.ofNat (a ||| b)
  | Int.ofNat a,   Int.negSucc b => Int.negSucc (natAndNot b a)
  | Int.negSucc a, Int.ofNat b   => Int.negSucc (natAndNot a b)
  | Int.negSucc a, Int.negSucc b => Int.negSucc (a &&& b)

/-- Arbitrary-precision two's-complement BigInt bitwise XOR (`s1_int_bitxor`). -/
def bigIntBitXor : Int → Int → Int
  | Int.ofNat a,   Int.ofNat b   => Int.ofNat (a ^^^ b)
  | Int.ofNat a,   Int.negSucc b => Int.negSucc (a ^^^ b)
  | Int.negSucc a, Int.ofNat b   => Int.negSucc (a ^^^ b)
  | Int.negSucc a, Int.negSucc b => Int.ofNat (a ^^^ b)

/-- Arbitrary-precision BigInt arithmetic right shift (`s1_int_shr` for `k ≥ 0`):
    exact floor division by `2^k`. -/
def bigIntShr (a : Int) (k : Nat) : Int :=
  a >>> k

/-- Arbitrary-precision BigInt left shift (`s1_int_shl` for `k ≥ 0`):
    exact multiplication by `2^k`. -/
def bigIntShl (a : Int) (k : Nat) : Int :=
  a <<< k

theorem intTestBit_bigIntBitAnd (a b : Int) (i : Nat) :
    intTestBit (bigIntBitAnd a b) i = (intTestBit a i && intTestBit b i) := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      simp [bigIntBitAnd, intTestBit, Nat.testBit_and]
    | negSucc n =>
      simp [bigIntBitAnd, intTestBit, natAndNot_testBit]
  | negSucc m =>
    cases b with
    | ofNat n =>
      simp [bigIntBitAnd, intTestBit, natAndNot_testBit, Bool.and_comm]
    | negSucc n =>
      simp [bigIntBitAnd, intTestBit, Nat.testBit_or, Bool.not_or]

theorem intTestBit_bigIntBitOr (a b : Int) (i : Nat) :
    intTestBit (bigIntBitOr a b) i = (intTestBit a i || intTestBit b i) := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      simp [bigIntBitOr, intTestBit, Nat.testBit_or]
    | negSucc n =>
      simp only [bigIntBitOr, intTestBit, natAndNot_testBit]
      cases m.testBit i <;> cases n.testBit i <;> rfl
  | negSucc m =>
    cases b with
    | ofNat n =>
      simp only [bigIntBitOr, intTestBit, natAndNot_testBit]
      cases m.testBit i <;> cases n.testBit i <;> rfl
    | negSucc n =>
      simp [bigIntBitOr, intTestBit, Nat.testBit_and, Bool.not_and]

theorem intTestBit_bigIntBitXor (a b : Int) (i : Nat) :
    intTestBit (bigIntBitXor a b) i = xor (intTestBit a i) (intTestBit b i) := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      simp [bigIntBitXor, intTestBit, Nat.testBit_xor]
    | negSucc n =>
      simp only [bigIntBitXor, intTestBit, Nat.testBit_xor]
      cases m.testBit i <;> cases n.testBit i <;> rfl
  | negSucc m =>
    cases b with
    | ofNat n =>
      simp only [bigIntBitXor, intTestBit, Nat.testBit_xor]
      cases m.testBit i <;> cases n.testBit i <;> rfl
    | negSucc n =>
      simp only [bigIntBitXor, intTestBit, Nat.testBit_xor]
      cases m.testBit i <;> cases n.testBit i <;> rfl

theorem bigIntShr_eq_ediv_pow (a : Int) (k : Nat) :
    bigIntShr a k = a / (2 ^ k : Int) := by
  unfold bigIntShr
  simpa using Int.shiftRight_eq_div_pow a k

theorem bigIntShl_eq_mul_pow (a : Int) (k : Nat) :
    bigIntShl a k = a * (2 ^ k : Int) := by
  unfold bigIntShl
  exact Int.shiftLeft_eq a k

/-- Range closure: `bigIntBitAnd` of two `[-2^61, 2^61 - 1]` integers stays in `[-2^61, 2^61 - 1]`. -/
theorem bigIntBitAnd_inBoundedI62 {a b : Int}
    (ha : inBoundedI62 a) (hb : inBoundedI62 b) :
    inBoundedI62 (bigIntBitAnd a b) := by
  cases a with
  | ofNat m =>
    rw [inBoundedI62_ofNat_iff] at ha
    cases b with
    | ofNat n =>
      rw [inBoundedI62_ofNat_iff] at hb
      rw [bigIntBitAnd, inBoundedI62_ofNat_iff]
      exact Nat.and_lt_two_pow m hb
    | negSucc n =>
      rw [bigIntBitAnd, inBoundedI62_ofNat_iff]
      exact natAndNot_lt_two_pow ha
  | negSucc m =>
    rw [inBoundedI62_negSucc_iff] at ha
    cases b with
    | ofNat n =>
      rw [inBoundedI62_ofNat_iff] at hb
      rw [bigIntBitAnd, inBoundedI62_ofNat_iff]
      exact natAndNot_lt_two_pow hb
    | negSucc n =>
      rw [inBoundedI62_negSucc_iff] at hb
      rw [bigIntBitAnd, inBoundedI62_negSucc_iff]
      exact Nat.or_lt_two_pow ha hb

/-- Range closure: `bigIntBitOr` of two `[-2^61, 2^61 - 1]` integers stays in `[-2^61, 2^61 - 1]`. -/
theorem bigIntBitOr_inBoundedI62 {a b : Int}
    (ha : inBoundedI62 a) (hb : inBoundedI62 b) :
    inBoundedI62 (bigIntBitOr a b) := by
  cases a with
  | ofNat m =>
    rw [inBoundedI62_ofNat_iff] at ha
    cases b with
    | ofNat n =>
      rw [inBoundedI62_ofNat_iff] at hb
      rw [bigIntBitOr, inBoundedI62_ofNat_iff]
      exact Nat.or_lt_two_pow ha hb
    | negSucc n =>
      rw [inBoundedI62_negSucc_iff] at hb
      rw [bigIntBitOr, inBoundedI62_negSucc_iff]
      exact natAndNot_lt_two_pow hb
  | negSucc m =>
    rw [inBoundedI62_negSucc_iff] at ha
    cases b with
    | ofNat n =>
      rw [inBoundedI62_ofNat_iff] at hb
      rw [bigIntBitOr, inBoundedI62_negSucc_iff]
      exact natAndNot_lt_two_pow ha
    | negSucc n =>
      rw [inBoundedI62_negSucc_iff] at hb
      rw [bigIntBitOr, inBoundedI62_negSucc_iff]
      exact Nat.and_lt_two_pow m hb

/-- Range closure: `bigIntBitXor` of two `[-2^61, 2^61 - 1]` integers stays in `[-2^61, 2^61 - 1]`. -/
theorem bigIntBitXor_inBoundedI62 {a b : Int}
    (ha : inBoundedI62 a) (hb : inBoundedI62 b) :
    inBoundedI62 (bigIntBitXor a b) := by
  cases a with
  | ofNat m =>
    rw [inBoundedI62_ofNat_iff] at ha
    cases b with
    | ofNat n =>
      rw [inBoundedI62_ofNat_iff] at hb
      rw [bigIntBitXor, inBoundedI62_ofNat_iff]
      exact Nat.xor_lt_two_pow ha hb
    | negSucc n =>
      rw [inBoundedI62_negSucc_iff] at hb
      rw [bigIntBitXor, inBoundedI62_negSucc_iff]
      exact Nat.xor_lt_two_pow ha hb
  | negSucc m =>
    rw [inBoundedI62_negSucc_iff] at ha
    cases b with
    | ofNat n =>
      rw [inBoundedI62_ofNat_iff] at hb
      rw [bigIntBitXor, inBoundedI62_negSucc_iff]
      exact Nat.xor_lt_two_pow ha hb
    | negSucc n =>
      rw [inBoundedI62_negSucc_iff] at hb
      rw [bigIntBitXor, inBoundedI62_ofNat_iff]
      exact Nat.xor_lt_two_pow ha hb

/-- Range closure: `bigIntShr` of any `[-2^61, 2^61 - 1]` integer stays in `[-2^61, 2^61 - 1]`
    for every non-negative shift count `k`. -/
theorem bigIntShr_inBoundedI62 {a : Int} (ha : inBoundedI62 a) (k : Nat) :
    inBoundedI62 (bigIntShr a k) := by
  cases a with
  | ofNat m =>
    rw [inBoundedI62_ofNat_iff] at ha
    change inBoundedI62 (Int.ofNat (m >>> k))
    rw [inBoundedI62_ofNat_iff, Nat.shiftRight_eq_div_pow]
    exact Nat.lt_of_le_of_lt (Nat.div_le_self m (2 ^ k)) ha
  | negSucc m =>
    rw [inBoundedI62_negSucc_iff] at ha
    change inBoundedI62 (Int.negSucc (m >>> k))
    rw [inBoundedI62_negSucc_iff, Nat.shiftRight_eq_div_pow]
    exact Nat.lt_of_le_of_lt (Nat.div_le_self m (2 ^ k)) ha

/-- Helper: bit `i < w` of `(2^w - 1) - n` (when `n < 2^w`) equals `!(n.testBit i)`. -/
private theorem testBit_two_pow_sub_one_sub :
    ∀ (i w n : Nat), n < 2 ^ w → i < w →
      ((2 ^ w - 1) - n).testBit i = !(n.testBit i)
  | 0, w, n, hn, hi => by
    cases w with
    | zero => omega
    | succ w' =>
      rw [Nat.testBit_zero, Nat.testBit_zero]
      have hpow : 2 ^ (w' + 1) = 2 * 2 ^ w' := by rw [Nat.pow_succ]; omega
      have hpos : 0 < 2 ^ w' := Nat.two_pow_pos w'
      have hmod : ((2 ^ (w' + 1) - 1) - n) % 2 = 1 - n % 2 := by omega
      rw [hmod]
      have hparity : n % 2 = 0 ∨ n % 2 = 1 := by omega
      cases hparity with
      | inl h0 => simp [h0]
      | inr h1 => simp [h1]
  | i + 1, w, n, hn, hi => by
    cases w with
    | zero => omega
    | succ w' =>
      rw [Nat.testBit_succ, Nat.testBit_succ]
      have hpow : 2 ^ (w' + 1) = 2 * 2 ^ w' := by rw [Nat.pow_succ]; omega
      have hpos : 0 < 2 ^ w' := Nat.two_pow_pos w'
      have hdiv : ((2 ^ (w' + 1) - 1) - n) / 2 = (2 ^ w' - 1) - n / 2 := by omega
      rw [hdiv]
      exact testBit_two_pow_sub_one_sub i w' (n / 2) (by omega) (by omega)

/-- Core two's-complement bit-representation bridge: for any signed 64-bit integer `x`,
    every bit `i < 64` of `BitVec.ofInt 64 x` equals `intTestBit x i`. -/
theorem getLsbD_ofInt64_eq_intTestBit {x : Int} (hx : fitsI64 x) {i : Nat} (hi : i < 64) :
    (BitVec.ofInt 64 x).getLsbD i = intTestBit x i := by
  cases x with
  | ofNat m =>
    rw [fitsI64_ofNat_iff] at hx
    have htoNat : (BitVec.ofInt 64 (Int.ofNat m)).toNat = m := by
      rw [BitVec.toNat_ofInt, Int.ofNat_eq_natCast]
      have hmod : (m : Int) % ((2 ^ 64 : Nat) : Int) = (m : Int) :=
        Int.emod_eq_of_lt (by omega) (by omega)
      rw [hmod]; rfl
    rw [BitVec.getLsbD, htoNat]; rfl
  | negSucc m =>
    rw [fitsI64_negSucc_iff] at hx
    have htoNat : (BitVec.ofInt 64 (Int.negSucc m)).toNat = (2 ^ 64 - 1) - m := by
      rw [BitVec.toNat_ofInt]
      have hmod : (Int.negSucc m) % ((2 ^ 64 : Nat) : Int) = (((2 ^ 64 - 1) - m : Nat) : Int) := by
        have h1 : Int.negSucc m = (((2 ^ 64 - 1) - m : Nat) : Int) + (-1) * ((2 ^ 64 : Nat) : Int) := by omega
        rw [h1, Int.add_mul_emod_self_right]
        exact Int.emod_eq_of_lt (by omega) (by omega)
      rw [hmod]; rfl
    rw [BitVec.getLsbD, htoNat, intTestBit]
    exact testBit_two_pow_sub_one_sub i 64 m (by omega) hi


/-! ============================================================================
    Part 3: Exact Soundness of Raw x64 `and`/`or`/`xor`/`sar`/`shl` vs. BigInt
    ============================================================================ -/

/-- Raw x64 64-bit bitwise AND (`and rax, rbx`). -/
def x64And (a b : BitVec 64) : BitVec 64 := a &&& b

/-- Raw x64 64-bit bitwise OR (`or rax, rbx`). -/
def x64Or (a b : BitVec 64) : BitVec 64 := a ||| b

/-- Raw x64 64-bit bitwise XOR (`xor rax, rbx`). -/
def x64Xor (a b : BitVec 64) : BitVec 64 := a ^^^ b

/-- Raw x64 64-bit arithmetic right shift (`sar rax, cl`, for `0 ≤ k ≤ 62`). -/
def x64Sar (a : BitVec 64) (k : Nat) : BitVec 64 := a.sshiftRight k

/-- Raw x64 64-bit left shift (`shl rax, cl`, for `0 ≤ k ≤ 62`). -/
def x64Shl (a : BitVec 64) (k : Nat) : BitVec 64 := a <<< k

/-- Exact x64 left-shift non-overflow check matching `rt_shim.c` (`(r >> b) == a`). -/
def x64ShlNoOverflow (a : BitVec 64) (k : Nat) : Bool :=
  (x64Shl a k).sshiftRight k == a

/-- Unboxed-safe left-shift check: non-overflowing `i64` AND tag-disjoint from BigInt handles. -/
def x64ShlSafeUnboxed (a : BitVec 64) (k : Nat) : Bool :=
  x64ShlNoOverflow a k && !hasBiTag (x64Shl a k)

/-- BitVec-level equality for raw x64 `and` vs. BigInt `s1_int_bitand`. -/
theorem x64And_ofInt64_eq {a b : Int} (ha : inBoundedI62 a) (hb : inBoundedI62 b) :
    x64And (BitVec.ofInt 64 a) (BitVec.ofInt 64 b) = BitVec.ofInt 64 (bigIntBitAnd a b) := by
  have ha64 := inBoundedI62_implies_fitsI64 ha
  have hb64 := inBoundedI62_implies_fitsI64 hb
  have hr64 := inBoundedI62_implies_fitsI64 (bigIntBitAnd_inBoundedI62 ha hb)
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [x64And, BitVec.getLsbD_and, getLsbD_ofInt64_eq_intTestBit ha64 hi,
      getLsbD_ofInt64_eq_intTestBit hb64 hi, getLsbD_ofInt64_eq_intTestBit hr64 hi,
      intTestBit_bigIntBitAnd]

/-- BitVec-level equality for raw x64 `or` vs. BigInt `s1_int_bitor`. -/
theorem x64Or_ofInt64_eq {a b : Int} (ha : inBoundedI62 a) (hb : inBoundedI62 b) :
    x64Or (BitVec.ofInt 64 a) (BitVec.ofInt 64 b) = BitVec.ofInt 64 (bigIntBitOr a b) := by
  have ha64 := inBoundedI62_implies_fitsI64 ha
  have hb64 := inBoundedI62_implies_fitsI64 hb
  have hr64 := inBoundedI62_implies_fitsI64 (bigIntBitOr_inBoundedI62 ha hb)
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [x64Or, BitVec.getLsbD_or, getLsbD_ofInt64_eq_intTestBit ha64 hi,
      getLsbD_ofInt64_eq_intTestBit hb64 hi, getLsbD_ofInt64_eq_intTestBit hr64 hi,
      intTestBit_bigIntBitOr]

/-- BitVec-level equality for raw x64 `xor` vs. BigInt `s1_int_bitxor`. -/
theorem x64Xor_ofInt64_eq {a b : Int} (ha : inBoundedI62 a) (hb : inBoundedI62 b) :
    x64Xor (BitVec.ofInt 64 a) (BitVec.ofInt 64 b) = BitVec.ofInt 64 (bigIntBitXor a b) := by
  have ha64 := inBoundedI62_implies_fitsI64 ha
  have hb64 := inBoundedI62_implies_fitsI64 hb
  have hr64 := inBoundedI62_implies_fitsI64 (bigIntBitXor_inBoundedI62 ha hb)
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [x64Xor, BitVec.getLsbD_xor, getLsbD_ofInt64_eq_intTestBit ha64 hi,
      getLsbD_ofInt64_eq_intTestBit hb64 hi, getLsbD_ofInt64_eq_intTestBit hr64 hi,
      intTestBit_bigIntBitXor]

/-- Exact mathematical integer equivalence + tag disjointness for raw x64 `and`. -/
theorem x64And_eq_bigIntBitAnd {a b : Int} (ha : inBoundedI62 a) (hb : inBoundedI62 b) :
    (x64And (BitVec.ofInt 64 a) (BitVec.ofInt 64 b)).toInt = bigIntBitAnd a b ∧
    hasBiTag (x64And (BitVec.ofInt 64 a) (BitVec.ofInt 64 b)) = false := by
  rw [x64And_ofInt64_eq ha hb]
  have hr := bigIntBitAnd_inBoundedI62 ha hb
  exact ⟨toInt_ofInt64_eq (inBoundedI62_implies_fitsI64 hr), inBoundedI62_disjoint_biTag hr⟩

/-- Exact mathematical integer equivalence + tag disjointness for raw x64 `or`. -/
theorem x64Or_eq_bigIntBitOr {a b : Int} (ha : inBoundedI62 a) (hb : inBoundedI62 b) :
    (x64Or (BitVec.ofInt 64 a) (BitVec.ofInt 64 b)).toInt = bigIntBitOr a b ∧
    hasBiTag (x64Or (BitVec.ofInt 64 a) (BitVec.ofInt 64 b)) = false := by
  rw [x64Or_ofInt64_eq ha hb]
  have hr := bigIntBitOr_inBoundedI62 ha hb
  exact ⟨toInt_ofInt64_eq (inBoundedI62_implies_fitsI64 hr), inBoundedI62_disjoint_biTag hr⟩

/-- Exact mathematical integer equivalence + tag disjointness for raw x64 `xor`. -/
theorem x64Xor_eq_bigIntBitXor {a b : Int} (ha : inBoundedI62 a) (hb : inBoundedI62 b) :
    (x64Xor (BitVec.ofInt 64 a) (BitVec.ofInt 64 b)).toInt = bigIntBitXor a b ∧
    hasBiTag (x64Xor (BitVec.ofInt 64 a) (BitVec.ofInt 64 b)) = false := by
  rw [x64Xor_ofInt64_eq ha hb]
  have hr := bigIntBitXor_inBoundedI62 ha hb
  exact ⟨toInt_ofInt64_eq (inBoundedI62_implies_fitsI64 hr), inBoundedI62_disjoint_biTag hr⟩

/-- BitVec-level equality for raw x64 `sar` vs. BigInt `s1_int_shr`. -/
theorem x64Sar_ofInt64_eq {a : Int} (ha : inBoundedI62 a) (k : Nat) :
    x64Sar (BitVec.ofInt 64 a) k = BitVec.ofInt 64 (bigIntShr a k) := by
  have ha64 := inBoundedI62_implies_fitsI64 ha
  rw [← BitVec.ofInt_toInt (x := x64Sar (BitVec.ofInt 64 a) k)]
  congr 1
  rw [x64Sar, BitVec.toInt_sshiftRight, toInt_ofInt64_eq ha64]
  rfl

/-- Exact mathematical integer equivalence + tag disjointness for raw x64 `sar` (`0 ≤ k ≤ 62`). -/
theorem x64Sar_eq_bigIntShr {a : Int} (ha : inBoundedI62 a) {k : Nat} (_hk : validShift k) :
    (x64Sar (BitVec.ofInt 64 a) k).toInt = bigIntShr a k ∧
    hasBiTag (x64Sar (BitVec.ofInt 64 a) k) = false := by
  rw [x64Sar_ofInt64_eq ha k]
  have hr := bigIntShr_inBoundedI62 ha k
  exact ⟨toInt_ofInt64_eq (inBoundedI62_implies_fitsI64 hr), inBoundedI62_disjoint_biTag hr⟩

/-- Helper: `x64Shl w k` is always divisible by `((2 ^ k : Nat) : Int)` when `k ≤ 62`. -/
private theorem x64Shl_toInt_div_pow_mul {w : BitVec 64} {k : Nat} (hk : k ≤ 62) :
    ((x64Shl w k).toInt / ((2 ^ k : Nat) : Int)) * ((2 ^ k : Nat) : Int) = (x64Shl w k).toInt := by
  have hdvd : ((2 ^ k : Nat) : Int) ∣ (x64Shl w k).toInt := by
    have htoNat : (x64Shl w k).toNat = (w.toNat * 2 ^ k) % 2 ^ 64 := by
      rw [x64Shl, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    have hpow_dvd : 2 ^ k ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 (by omega)
    have hnat_dvd : 2 ^ k ∣ (x64Shl w k).toNat := by
      rw [htoNat]
      exact (Nat.dvd_mod_iff hpow_dvd).2 (Nat.dvd_mul_left (2 ^ k) w.toNat)
    have hcond := BitVec.toInt_eq_toNat_cond (x64Shl w k)
    rw [hcond]
    have hnat_dvd_int : ((2 ^ k : Nat) : Int) ∣ ((x64Shl w k).toNat : Int) := Int.ofNat_dvd.2 hnat_dvd
    have h64_dvd_int : ((2 ^ k : Nat) : Int) ∣ ((2 ^ 64 : Nat) : Int) := Int.ofNat_dvd.2 hpow_dvd
    split
    · exact hnat_dvd_int
    · exact Int.dvd_sub hnat_dvd_int h64_dvd_int
  have hmul := Int.mul_ediv_cancel' hdvd
  rw [Int.mul_comm] at hmul
  exact hmul

/-- Helper: `x64Shl (BitVec.ofInt 64 a) k` equals `BitVec.ofInt 64 (bigIntShl a k)` modulo `2^64`. -/
theorem x64Shl_ofInt64_eq_ofInt64_bigIntShl (a : Int) (k : Nat) :
    x64Shl (BitVec.ofInt 64 a) k = BitVec.ofInt 64 (bigIntShl a k) := by
  apply BitVec.eq_of_toNat_eq
  rw [x64Shl, BitVec.toNat_shiftLeft, BitVec.toNat_ofInt, BitVec.toNat_ofInt,
      Nat.shiftLeft_eq, bigIntShl_eq_mul_pow]
  have h1 : (((a % ((2 ^ 64 : Nat) : Int)).toNat * 2 ^ k) % 2 ^ 64 : Nat) =
      (((a % ((2 ^ 64 : Nat) : Int)) * (2 ^ k : Int)) % ((2 ^ 64 : Nat) : Int)).toNat := by
    have hnn : 0 ≤ a % ((2 ^ 64 : Nat) : Int) := Int.emod_nonneg a (by decide)
    have hcoe : ((a % ((2 ^ 64 : Nat) : Int)).toNat : Int) = a % ((2 ^ 64 : Nat) : Int) :=
      Int.toNat_of_nonneg hnn
    have hmul : (((a % ((2 ^ 64 : Nat) : Int)).toNat * 2 ^ k : Nat) : Int) =
        (a % ((2 ^ 64 : Nat) : Int)) * (2 ^ k : Int) := by
      rw [Int.natCast_mul, hcoe, Int.natCast_pow]; rfl
    rw [← hmul]
    have hmod_nat : ((((a % ((2 ^ 64 : Nat) : Int)).toNat * 2 ^ k : Nat) : Int) % ((2 ^ 64 : Nat) : Int)) =
        ((((a % ((2 ^ 64 : Nat) : Int)).toNat * 2 ^ k) % 2 ^ 64 : Nat) : Int) := by
      exact (Int.natCast_emod _ _).symm
    rw [hmod_nat]
    rfl
  rw [h1]
  congr 1
  rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]

/-- Soundness of the x64 `shl` non-overflow check: for any `a ∈ [-2^61, 2^61 - 1]` and
    `0 ≤ k ≤ 62`, `x64ShlNoOverflow (BitVec.ofInt 64 a) k = true` holds **if and only if**
    `bigIntShl a k` fits in signed `i64`. -/
theorem x64ShlNoOverflow_iff_fitsI64 {a : Int} (ha : inBoundedI62 a)
    {k : Nat} (hk : validShift k) :
    x64ShlNoOverflow (BitVec.ofInt 64 a) k = true ↔ fitsI64 (bigIntShl a k) := by
  have ha64 := inBoundedI62_implies_fitsI64 ha
  unfold x64ShlNoOverflow
  rw [beq_iff_eq]
  constructor
  · intro heq
    have htoInt : ((x64Shl (BitVec.ofInt 64 a) k).sshiftRight k).toInt =
        (BitVec.ofInt 64 a).toInt := congrArg BitVec.toInt heq
    rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow, toInt_ofInt64_eq ha64] at htoInt
    have hmul : (x64Shl (BitVec.ofInt 64 a) k).toInt = bigIntShl a k := by
      have hdiv := x64Shl_toInt_div_pow_mul (w := BitVec.ofInt 64 a) hk
      rw [htoInt] at hdiv
      rw [← hdiv, bigIntShl_eq_mul_pow, Int.natCast_pow]
      rfl
    rw [← hmul]
    have hge := BitVec.le_toInt (x64Shl (BitVec.ofInt 64 a) k)
    have hlt := BitVec.toInt_lt (x := x64Shl (BitVec.ofInt 64 a) k)
    unfold fitsI64 I64_MIN I64_MAX
    omega
  · intro hfit
    rw [x64Shl_ofInt64_eq_ofInt64_bigIntShl]
    apply BitVec.eq_of_toInt_eq
    rw [BitVec.toInt_sshiftRight, toInt_ofInt64_eq hfit, toInt_ofInt64_eq ha64,
        Int.shiftRight_eq_div_pow, bigIntShl_eq_mul_pow, Int.natCast_pow]
    have hne : ((2 : Int) ^ k) ≠ 0 := by
      change ((2 : Nat) : Int) ^ k ≠ 0
      rw [← Int.natCast_pow]
      exact Int.ofNat_ne_zero.2 (Nat.ne_of_gt (Nat.two_pow_pos k))
    exact Int.mul_ediv_cancel a hne

/-- Exact mathematical integer equivalence for raw x64 `shl` under the non-overflow check. -/
theorem x64Shl_eq_bigIntShl_of_noOverflow {a : Int} (ha : inBoundedI62 a)
    {k : Nat} (hk : validShift k)
    (hno : x64ShlNoOverflow (BitVec.ofInt 64 a) k = true) :
    (x64Shl (BitVec.ofInt 64 a) k).toInt = bigIntShl a k := by
  have hfit : fitsI64 (bigIntShl a k) := (x64ShlNoOverflow_iff_fitsI64 ha hk).1 hno
  rw [x64Shl_ofInt64_eq_ofInt64_bigIntShl]
  exact toInt_ofInt64_eq hfit

/-- When the shifted result also stays in `[-2^61, 2^61 - 1]`, both the non-overflow check
    AND BigInt tag disjointness hold automatically. -/
theorem x64Shl_safeUnboxed_of_inBoundedI62 {a : Int} (ha : inBoundedI62 a)
    {k : Nat} (hk : validShift k) (hr : inBoundedI62 (bigIntShl a k)) :
    x64ShlSafeUnboxed (BitVec.ofInt 64 a) k = true := by
  unfold x64ShlSafeUnboxed
  have hno : x64ShlNoOverflow (BitVec.ofInt 64 a) k = true :=
    (x64ShlNoOverflow_iff_fitsI64 ha hk).2 (inBoundedI62_implies_fitsI64 hr)
  have htag : hasBiTag (x64Shl (BitVec.ofInt 64 a) k) = false := by
    rw [x64Shl_ofInt64_eq_ofInt64_bigIntShl]
    exact inBoundedI62_disjoint_biTag hr
  simp [hno, htag]

/-- Full soundness of `x64ShlSafeUnboxed`: exact mathematical `Int` equality AND tag disjointness. -/
theorem x64Shl_safeUnboxed_sound {a : Int} (ha : inBoundedI62 a)
    {k : Nat} (hk : validShift k)
    (hsafe : x64ShlSafeUnboxed (BitVec.ofInt 64 a) k = true) :
    (x64Shl (BitVec.ofInt 64 a) k).toInt = bigIntShl a k ∧
    hasBiTag (x64Shl (BitVec.ofInt 64 a) k) = false := by
  unfold x64ShlSafeUnboxed at hsafe
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hsafe
  exact ⟨x64Shl_eq_bigIntShl_of_noOverflow ha hk hsafe.1, hsafe.2⟩


/-! ============================================================================
    Part 4: BigInt Heap & Perceus RC Balance Model (`s1_int_drop` Elision)
    ============================================================================ -/

/-- A live heap-allocated BigInt slot entry: reference count `rc ≥ 1` and exact mathematical value. -/
structure HeapEntry where
  rc  : Nat
  val : Int
deriving DecidableEq, Repr

/-- Concrete runtime BigInt heap matching `rt_shim.c` (`g_bi_slots`, `g_s1_bigint_active`,
    `g_bi_next_slot`). -/
structure BiHeap where
  slots       : Nat → Option HeapEntry
  activeCount : Nat
  nextSlot    : Nat

/-- Well-formedness invariant: every live slot has `rc ≥ 1`, all slots `≥ nextSlot` are empty,
    and `nextSlot < 2^24` (fits in the 24-bit BigInt handle index). -/
def BiHeap.wellFormed (h : BiHeap) : Prop :=
  (∀ s e, h.slots s = some e → 1 ≤ e.rc ∧ s < h.nextSlot) ∧
  h.nextSlot < 2 ^ 24

/-- Decode a 64-bit runtime integer word against the BigInt heap. -/
def decodeWord (h : BiHeap) (w : BitVec 64) : Option Int :=
  if hasBiTag w then
    (h.slots (unpackBiSlot w)).map (·.val)
  else
    some w.toInt

/-- Exact operational model of `s1_int_drop(v)` in `rt_shim.c`:
    - If `hasBiTag w = false` (tagged-small-int / unboxed i64): pure no-op!
    - If `hasBiTag w = true`: decrements the slot's RC; frees the slot and decrements
      `activeCount` when `rc = 1`. -/
def s1IntDrop (h : BiHeap) (w : BitVec 64) : BiHeap :=
  if hasBiTag w then
    let sl := unpackBiSlot w
    match h.slots sl with
    | none => h
    | some e =>
      if e.rc ≤ 1 then
        { h with
          slots := fun s => if s == sl then none else h.slots s
          activeCount := h.activeCount - 1 }
      else
        { h with
          slots := fun s => if s == sl then some { e with rc := e.rc - 1 } else h.slots s }
  else
    h

/-- Exact operational model of `s1_bi_sanitize_i64` / BigInt promotion:
    - If `x` fits in `i64` AND its `BitVec 64` has `hasBiTag = false`: returns unboxed word
      with ZERO heap allocation (`h` unchanged).
    - Otherwise: allocates a fresh BigInt heap slot with `rc = 1` and increments `activeCount`. -/
def s1BiBox (h : BiHeap) (x : Int) : BiHeap × BitVec 64 :=
  if fitsI64 x && !hasBiTag (BitVec.ofInt 64 x) then
    (h, BitVec.ofInt 64 x)
  else
    let sl := h.nextSlot
    let h' : BiHeap := {
      slots := fun s => if s == sl then some ⟨1, x⟩ else h.slots s
      activeCount := h.activeCount + 1
      nextSlot := sl + 1
    }
    (h', packBiHandle sl)

/-- Core RC-balance theorem: `s1_int_drop` on any tag-disjoint 64-bit word is an exact no-op. -/
theorem s1IntDrop_small_noop (h : BiHeap) {w : BitVec 64} (htag : hasBiTag w = false) :
    s1IntDrop h w = h := by
  unfold s1IntDrop
  rw [htag]
  rfl

/-- Corollary: `s1_int_drop` on any value proven in `[-2^61, 2^61 - 1]` is an exact no-op,
    so eliding `s1_int_drop` preserves every heap slot's RC and `activeCount` identically. -/
theorem s1IntDrop_boundedI62_noop (h : BiHeap) {x : Int} (hx : inBoundedI62 x) :
    s1IntDrop h (BitVec.ofInt 64 x) = h :=
  s1IntDrop_small_noop h (inBoundedI62_disjoint_biTag hx)

/-- Corollary: `s1BiBox` on any value proven in `[-2^61, 2^61 - 1]` performs zero heap
    allocations and returns `(h, BitVec.ofInt 64 x)` directly. -/
theorem s1BiBox_boundedI62_noAlloc (h : BiHeap) {x : Int} (hx : inBoundedI62 x) :
    s1BiBox h x = (h, BitVec.ofInt 64 x) := by
  unfold s1BiBox
  have hfit : fitsI64 x := inBoundedI62_implies_fitsI64 hx
  have htag : hasBiTag (BitVec.ofInt 64 x) = false := inBoundedI62_disjoint_biTag hx
  simp [hfit, htag]

/-- Decoding a bounded-i62 word always yields `some x` regardless of heap state. -/
theorem decodeWord_boundedI62 (h : BiHeap) {x : Int} (hx : inBoundedI62 x) :
    decodeWord h (BitVec.ofInt 64 x) = some x := by
  unfold decodeWord
  rw [inBoundedI62_disjoint_biTag hx]
  simp [toInt_ofInt64_eq (inBoundedI62_implies_fitsI64 hx)]


/-! ============================================================================
    Part 5: End-to-End SSA IR Simulation & Master Soundness Theorem
    ============================================================================ -/

/-- SSA virtual register identifier. -/
abbrev Reg := Nat

/-- Low-ZIR bitwise/shift + RC-drop instruction subset. -/
inductive BitOpInstr where
  | constI64 (dst : Reg) (imm : Int)
  | bitAnd   (dst a b : Reg)
  | bitOr    (dst a b : Reg)
  | bitXor   (dst a b : Reg)
  | shr      (dst a : Reg) (k : Nat)
  | shl      (dst a : Reg) (k : Nat)
  | intDrop  (src : Reg)
deriving DecidableEq, Repr

/-- Register file mapping each virtual register to a 64-bit runtime word. -/
abbrev RegFile := Reg → BitVec 64

/-- Update a single register in a register file. -/
def RegFile.set (rf : RegFile) (r : Reg) (w : BitVec 64) : RegFile :=
  fun r' => if r' == r then w else rf r'

/-- Machine execution state: register file + BigInt heap. -/
structure ExecState where
  rf   : RegFile
  heap : BiHeap

/-- Baseline runtime semantics: every bitwise/shift instruction decodes operands as arbitrary-precision
    BigInts, evaluates exact mathematical BigInt semantics (`s1_int_bitand/bitor/bitxor/shr/shl`),
    re-boxes via `s1BiBox`, and executes `s1_int_drop`. -/
def stepBaseline (st : ExecState) : BitOpInstr → Option ExecState
  | .constI64 dst imm =>
    let (h', w) := s1BiBox st.heap imm
    some ⟨st.rf.set dst w, h'⟩
  | .bitAnd dst a b => do
    let va ← decodeWord st.heap (st.rf a)
    let vb ← decodeWord st.heap (st.rf b)
    let (h', w) := s1BiBox st.heap (bigIntBitAnd va vb)
    some ⟨st.rf.set dst w, h'⟩
  | .bitOr dst a b => do
    let va ← decodeWord st.heap (st.rf a)
    let vb ← decodeWord st.heap (st.rf b)
    let (h', w) := s1BiBox st.heap (bigIntBitOr va vb)
    some ⟨st.rf.set dst w, h'⟩
  | .bitXor dst a b => do
    let va ← decodeWord st.heap (st.rf a)
    let vb ← decodeWord st.heap (st.rf b)
    let (h', w) := s1BiBox st.heap (bigIntBitXor va vb)
    some ⟨st.rf.set dst w, h'⟩
  | .shr dst a k => do
    let va ← decodeWord st.heap (st.rf a)
    let (h', w) := s1BiBox st.heap (bigIntShr va k)
    some ⟨st.rf.set dst w, h'⟩
  | .shl dst a k => do
    let va ← decodeWord st.heap (st.rf a)
    let (h', w) := s1BiBox st.heap (bigIntShl va k)
    some ⟨st.rf.set dst w, h'⟩
  | .intDrop src =>
    some ⟨st.rf, s1IntDrop st.heap (st.rf src)⟩

/-- Static boundedness environment: `benv r = true` certifies that register `r` holds an
    unboxed integer in `[-2^61, 2^61 - 1]`. -/
abbrev BoundedEnv := Reg → Bool

def BoundedEnv.set (benv : BoundedEnv) (r : Reg) (flag : Bool) : BoundedEnv :=
  fun r' => if r' == r then flag else benv r'

/-- Inlined x64 lowering semantics:
    - When operands are certified bounded in `[-2^61, 2^61 - 1]` (and `k ≤ 62` for shifts),
      lowers `bitAnd`/`bitOr`/`bitXor`/`shr` directly to raw x64 `and`/`or`/`xor`/`sar`
      with zero runtime calls.
    - For `shl` on a certified bounded operand with `k ≤ 62`, executes raw x64 `shl` with the
      inline non-overflow + tag-disjointness check (`x64ShlSafeUnboxed`); only falls back to
      `s1BiBox` on overflow/tag-collision.
    - For `intDrop` on a certified bounded register, **elides** `s1_int_drop` completely (no-op). -/
def stepInlined (benv : BoundedEnv) (st : ExecState) : BitOpInstr → Option ExecState
  | .constI64 dst imm =>
    if inBoundedI62 imm then
      some ⟨st.rf.set dst (BitVec.ofInt 64 imm), st.heap⟩
    else
      let (h', w) := s1BiBox st.heap imm
      some ⟨st.rf.set dst w, h'⟩
  | .bitAnd dst a b =>
    if benv a && benv b then
      some ⟨st.rf.set dst (x64And (st.rf a) (st.rf b)), st.heap⟩
    else
      stepBaseline st (.bitAnd dst a b)
  | .bitOr dst a b =>
    if benv a && benv b then
      some ⟨st.rf.set dst (x64Or (st.rf a) (st.rf b)), st.heap⟩
    else
      stepBaseline st (.bitOr dst a b)
  | .bitXor dst a b =>
    if benv a && benv b then
      some ⟨st.rf.set dst (x64Xor (st.rf a) (st.rf b)), st.heap⟩
    else
      stepBaseline st (.bitXor dst a b)
  | .shr dst a k =>
    if benv a && decide (validShift k) then
      some ⟨st.rf.set dst (x64Sar (st.rf a) k), st.heap⟩
    else
      stepBaseline st (.shr dst a k)
  | .shl dst a k =>
    if benv a && decide (validShift k) then
      let wa := st.rf a
      if x64ShlSafeUnboxed wa k then
        some ⟨st.rf.set dst (x64Shl wa k), st.heap⟩
      else
        let (h', w) := s1BiBox st.heap (bigIntShl wa.toInt k)
        some ⟨st.rf.set dst w, h'⟩
    else
      stepBaseline st (.shl dst a k)
  | .intDrop src =>
    if benv src then
      some st -- `s1_int_drop` ELIDED!
    else
      some ⟨st.rf, s1IntDrop st.heap (st.rf src)⟩

/-- Forward transfer function updating the static boundedness certificate after each instruction.
    Note: `shl` conservatively clears boundedness (`false`) unless proven separately, since
    a non-overflowing `i64` left shift can leave `[-2^61, 2^61 - 1]` (into `[-2^63, 2^63 - 1]`). -/
def transferBounded (benv : BoundedEnv) : BitOpInstr → BoundedEnv
  | .constI64 dst imm => benv.set dst (decide (inBoundedI62 imm))
  | .bitAnd dst a b   => benv.set dst (benv a && benv b)
  | .bitOr dst a b    => benv.set dst (benv a && benv b)
  | .bitXor dst a b   => benv.set dst (benv a && benv b)
  | .shr dst a k      => benv.set dst (benv a && decide (validShift k))
  | .shl dst _ _      => benv.set dst false
  | .intDrop _        => benv

/-- Soundness invariant linking `benv` to the concrete machine state `st`:
    every register certified bounded holds a tag-disjoint `BitVec 64` whose `.toInt`
    lies in `[-2^61, 2^61 - 1]`. -/
def envSatisfies (benv : BoundedEnv) (st : ExecState) : Prop :=
  ∀ r, benv r = true →
    hasBiTag (st.rf r) = false ∧ inBoundedI62 (st.rf r).toInt

theorem envSatisfies_of_word {st : ExecState} {benv : BoundedEnv}
    (hsat : envSatisfies benv st) {r : Reg} (hr : benv r = true) :
    st.rf r = BitVec.ofInt 64 (st.rf r).toInt ∧
    inBoundedI62 (st.rf r).toInt ∧
    decodeWord st.heap (st.rf r) = some (st.rf r).toInt := by
  have ⟨htag, hbd⟩ := hsat r hr
  refine ⟨(BitVec.ofInt_toInt (x := st.rf r)).symm, hbd, ?_⟩
  unfold decodeWord
  rw [htag]
  rfl

/-- Helper: updating a register preserves `envSatisfies`. -/
private theorem envSatisfies_set {benv : BoundedEnv} {st : ExecState} {h' : BiHeap}
    (hsat : envSatisfies benv st) {dst : Reg} {w : BitVec 64} {flag : Bool}
    (hnew : flag = true → hasBiTag w = false ∧ inBoundedI62 w.toInt) :
    envSatisfies (benv.set dst flag) ⟨st.rf.set dst w, h'⟩ := by
  intro r hr
  simp only [BoundedEnv.set] at hr
  simp only [RegFile.set]
  by_cases heq : (r == dst) = true
  · simp only [heq, ↓reduceIte] at hr ⊢
    exact hnew hr
  · simp only [heq] at hr ⊢
    exact hsat r hr

/-- Single-instruction bisimulation: `stepInlined` produces the **exact same** `ExecState`
    (identical register file AND identical BigInt heap / RC balance) as `stepBaseline`,
    and preserves `envSatisfies`. -/
theorem stepInlined_sound {benv : BoundedEnv} {st : ExecState}
    (hsat : envSatisfies benv st) (instr : BitOpInstr) :
    stepInlined benv st instr = stepBaseline st instr ∧
    (∀ st', stepInlined benv st instr = some st' →
      envSatisfies (transferBounded benv instr) st') := by
  cases instr with
  | constI64 dst imm =>
    simp only [stepInlined, stepBaseline, transferBounded]
    by_cases hbd : inBoundedI62 imm
    · simp only [hbd, ↓reduceIte, s1BiBox_boundedI62_noAlloc st.heap hbd]
      refine ⟨trivial, ?_⟩
      intro st' hst'
      injection hst' with hst'
      subst hst'
      exact envSatisfies_set hsat fun _ =>
        ⟨inBoundedI62_disjoint_biTag hbd,
         by rw [toInt_ofInt64_eq (inBoundedI62_implies_fitsI64 hbd)]; exact hbd⟩
    · simp only [hbd, ↓reduceIte]
      refine ⟨trivial, ?_⟩
      intro st' hst'
      injection hst' with hst'
      subst hst'
      exact envSatisfies_set hsat fun hf => Bool.noConfusion hf
  | bitAnd dst a b =>
    simp only [stepInlined, transferBounded]
    by_cases hab : (benv a && benv b) = true
    · simp only [hab, ↓reduceIte]
      simp only [Bool.and_eq_true] at hab
      have ⟨hwa, hba, hda⟩ := envSatisfies_of_word hsat hab.1
      have ⟨hwb, hbb, hdb⟩ := envSatisfies_of_word hsat hab.2
      have hres_bd := bigIntBitAnd_inBoundedI62 hba hbb
      have hx64 : x64And (st.rf a) (st.rf b) =
          BitVec.ofInt 64 (bigIntBitAnd (st.rf a).toInt (st.rf b).toInt) := by
        have h := x64And_ofInt64_eq hba hbb
        rw [← hwa, ← hwb] at h
        exact h
      have heq : stepBaseline st (.bitAnd dst a b) =
          some ⟨st.rf.set dst (x64And (st.rf a) (st.rf b)), st.heap⟩ := by
        simp [stepBaseline, hda, hdb, s1BiBox_boundedI62_noAlloc st.heap hres_bd, hx64]
      refine ⟨heq.symm, ?_⟩
      intro st' hst'
      injection hst' with hst'
      subst hst'
      exact envSatisfies_set hsat fun _ => by
        rw [hx64]
        exact ⟨inBoundedI62_disjoint_biTag hres_bd,
               by rw [toInt_ofInt64_eq (inBoundedI62_implies_fitsI64 hres_bd)]; exact hres_bd⟩
    · simp only [hab]
      refine ⟨rfl, ?_⟩
      intro st' hst'
      simp only [stepBaseline] at hst'
      cases hda : decodeWord st.heap (st.rf a) with
      | none => simp [hda] at hst'
      | some va =>
        cases hdb : decodeWord st.heap (st.rf b) with
        | none => simp [hda, hdb] at hst'
        | some vb =>
          simp only [hda, hdb] at hst'
          injection hst' with hst'
          subst hst'
          exact envSatisfies_set hsat fun hf => Bool.noConfusion hf
  | bitOr dst a b =>
    simp only [stepInlined, transferBounded]
    by_cases hab : (benv a && benv b) = true
    · simp only [hab, ↓reduceIte]
      simp only [Bool.and_eq_true] at hab
      have ⟨hwa, hba, hda⟩ := envSatisfies_of_word hsat hab.1
      have ⟨hwb, hbb, hdb⟩ := envSatisfies_of_word hsat hab.2
      have hres_bd := bigIntBitOr_inBoundedI62 hba hbb
      have hx64 : x64Or (st.rf a) (st.rf b) =
          BitVec.ofInt 64 (bigIntBitOr (st.rf a).toInt (st.rf b).toInt) := by
        have h := x64Or_ofInt64_eq hba hbb
        rw [← hwa, ← hwb] at h
        exact h
      have heq : stepBaseline st (.bitOr dst a b) =
          some ⟨st.rf.set dst (x64Or (st.rf a) (st.rf b)), st.heap⟩ := by
        simp [stepBaseline, hda, hdb, s1BiBox_boundedI62_noAlloc st.heap hres_bd, hx64]
      refine ⟨heq.symm, ?_⟩
      intro st' hst'
      injection hst' with hst'
      subst hst'
      exact envSatisfies_set hsat fun _ => by
        rw [hx64]
        exact ⟨inBoundedI62_disjoint_biTag hres_bd,
               by rw [toInt_ofInt64_eq (inBoundedI62_implies_fitsI64 hres_bd)]; exact hres_bd⟩
    · simp only [hab]
      refine ⟨rfl, ?_⟩
      intro st' hst'
      simp only [stepBaseline] at hst'
      cases hda : decodeWord st.heap (st.rf a) with
      | none => simp [hda] at hst'
      | some va =>
        cases hdb : decodeWord st.heap (st.rf b) with
        | none => simp [hda, hdb] at hst'
        | some vb =>
          simp only [hda, hdb] at hst'
          injection hst' with hst'
          subst hst'
          exact envSatisfies_set hsat fun hf => Bool.noConfusion hf
  | bitXor dst a b =>
    simp only [stepInlined, transferBounded]
    by_cases hab : (benv a && benv b) = true
    · simp only [hab, ↓reduceIte]
      simp only [Bool.and_eq_true] at hab
      have ⟨hwa, hba, hda⟩ := envSatisfies_of_word hsat hab.1
      have ⟨hwb, hbb, hdb⟩ := envSatisfies_of_word hsat hab.2
      have hres_bd := bigIntBitXor_inBoundedI62 hba hbb
      have hx64 : x64Xor (st.rf a) (st.rf b) =
          BitVec.ofInt 64 (bigIntBitXor (st.rf a).toInt (st.rf b).toInt) := by
        have h := x64Xor_ofInt64_eq hba hbb
        rw [← hwa, ← hwb] at h
        exact h
      have heq : stepBaseline st (.bitXor dst a b) =
          some ⟨st.rf.set dst (x64Xor (st.rf a) (st.rf b)), st.heap⟩ := by
        simp [stepBaseline, hda, hdb, s1BiBox_boundedI62_noAlloc st.heap hres_bd, hx64]
      refine ⟨heq.symm, ?_⟩
      intro st' hst'
      injection hst' with hst'
      subst hst'
      exact envSatisfies_set hsat fun _ => by
        rw [hx64]
        exact ⟨inBoundedI62_disjoint_biTag hres_bd,
               by rw [toInt_ofInt64_eq (inBoundedI62_implies_fitsI64 hres_bd)]; exact hres_bd⟩
    · simp only [hab]
      refine ⟨rfl, ?_⟩
      intro st' hst'
      simp only [stepBaseline] at hst'
      cases hda : decodeWord st.heap (st.rf a) with
      | none => simp [hda] at hst'
      | some va =>
        cases hdb : decodeWord st.heap (st.rf b) with
        | none => simp [hda, hdb] at hst'
        | some vb =>
          simp only [hda, hdb] at hst'
          injection hst' with hst'
          subst hst'
          exact envSatisfies_set hsat fun hf => Bool.noConfusion hf
  | shr dst a k =>
    simp only [stepInlined, transferBounded]
    by_cases hak : (benv a && decide (validShift k)) = true
    · simp only [hak, ↓reduceIte]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hak
      have ⟨hwa, hba, hda⟩ := envSatisfies_of_word hsat hak.1
      have hres_bd := bigIntShr_inBoundedI62 hba k
      have hx64 : x64Sar (st.rf a) k = BitVec.ofInt 64 (bigIntShr (st.rf a).toInt k) := by
        have h := x64Sar_ofInt64_eq hba k
        rw [← hwa] at h
        exact h
      have heq : stepBaseline st (.shr dst a k) =
          some ⟨st.rf.set dst (x64Sar (st.rf a) k), st.heap⟩ := by
        simp [stepBaseline, hda, s1BiBox_boundedI62_noAlloc st.heap hres_bd, hx64]
      refine ⟨heq.symm, ?_⟩
      intro st' hst'
      injection hst' with hst'
      subst hst'
      exact envSatisfies_set hsat fun _ => by
        rw [hx64]
        exact ⟨inBoundedI62_disjoint_biTag hres_bd,
               by rw [toInt_ofInt64_eq (inBoundedI62_implies_fitsI64 hres_bd)]; exact hres_bd⟩
    · simp only [hak]
      refine ⟨rfl, ?_⟩
      intro st' hst'
      simp only [stepBaseline] at hst'
      cases hda : decodeWord st.heap (st.rf a) with
      | none => simp [hda] at hst'
      | some va =>
        simp only [hda] at hst'
        injection hst' with hst'
        subst hst'
        exact envSatisfies_set hsat fun hf => Bool.noConfusion hf
  | shl dst a k =>
    simp only [stepInlined, transferBounded]
    by_cases hak : (benv a && decide (validShift k)) = true
    · simp only [hak, ↓reduceIte]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hak
      have ⟨hwa, hba, hda⟩ := envSatisfies_of_word hsat hak.1
      by_cases hsafe : x64ShlSafeUnboxed (st.rf a) k = true
      · simp only [hsafe, ↓reduceIte]
        have hsafe' : x64ShlSafeUnboxed (BitVec.ofInt 64 (st.rf a).toInt) k = true := by
          rw [← hwa]; exact hsafe
        have ⟨_hval, htag⟩ := x64Shl_safeUnboxed_sound hba hak.2 hsafe'
        have hno : x64ShlNoOverflow (BitVec.ofInt 64 (st.rf a).toInt) k = true := by
          unfold x64ShlSafeUnboxed at hsafe'
          rw [Bool.and_eq_true] at hsafe'
          exact hsafe'.1
        have hfit : fitsI64 (bigIntShl (st.rf a).toInt k) :=
          (x64ShlNoOverflow_iff_fitsI64 hba hak.2).1 hno
        have hbv : x64Shl (st.rf a) k = BitVec.ofInt 64 (bigIntShl (st.rf a).toInt k) := by
          have h := x64Shl_ofInt64_eq_ofInt64_bigIntShl (st.rf a).toInt k
          rw [← hwa] at h
          exact h
        have htag' : hasBiTag (BitVec.ofInt 64 (bigIntShl (st.rf a).toInt k)) = false := by
          rw [← hbv, hwa]; exact htag
        have hbox : s1BiBox st.heap (bigIntShl (st.rf a).toInt k) =
            (st.heap, x64Shl (st.rf a) k) := by
          unfold s1BiBox
          simp [hfit, htag', hbv]
        have heq : stepBaseline st (.shl dst a k) =
            some ⟨st.rf.set dst (x64Shl (st.rf a) k), st.heap⟩ := by
          simp [stepBaseline, hda, hbox]
        refine ⟨heq.symm, ?_⟩
        intro st' hst'
        injection hst' with hst'
        subst hst'
        exact envSatisfies_set hsat fun hf => Bool.noConfusion hf
      · simp only [hsafe]
        have heq : stepBaseline st (.shl dst a k) =
            some ⟨st.rf.set dst (s1BiBox st.heap (bigIntShl (st.rf a).toInt k)).2,
                  (s1BiBox st.heap (bigIntShl (st.rf a).toInt k)).1⟩ := by
          simp [stepBaseline, hda]
        refine ⟨heq.symm, ?_⟩
        intro st' hst'
        injection hst' with hst'
        subst hst'
        exact envSatisfies_set hsat fun hf => Bool.noConfusion hf
    · simp only [hak]
      refine ⟨rfl, ?_⟩
      intro st' hst'
      simp only [stepBaseline] at hst'
      cases hda : decodeWord st.heap (st.rf a) with
      | none => simp [hda] at hst'
      | some va =>
        simp only [hda] at hst'
        injection hst' with hst'
        subst hst'
        exact envSatisfies_set hsat fun hf => Bool.noConfusion hf
  | intDrop src =>
    simp only [stepInlined, stepBaseline, transferBounded]
    by_cases hsrc : benv src = true
    · simp only [hsrc, ↓reduceIte]
      have ⟨htag, _⟩ := hsat src hsrc
      rw [s1IntDrop_small_noop st.heap htag]
      refine ⟨rfl, ?_⟩
      intro st' hst'
      injection hst' with hst'
      subst hst'
      exact hsat
    · simp only [hsrc]
      refine ⟨rfl, ?_⟩
      intro st' hst'
      injection hst' with hst'
      subst hst'
      intro r hr
      exact hsat r hr

/-- Execute a list of SSA instructions under baseline arbitrary-precision BigInt semantics. -/
def evalBaselineProg : List BitOpInstr → ExecState → Option ExecState
  | [], st => some st
  | instr :: rest, st => do
    let st' ← stepBaseline st instr
    evalBaselineProg rest st'

/-- Execute a list of SSA instructions under bounded-i64 raw x64 inline + `s1_int_drop` elision. -/
def evalInlinedProg : BoundedEnv → List BitOpInstr → ExecState → Option ExecState
  | _, [], st => some st
  | benv, instr :: rest, st => do
    let st' ← stepInlined benv st instr
    evalInlinedProg (transferBounded benv instr) rest st'

/-- **MASTER SOUNDNESS THEOREM (`bounded_i64_bitwise_inline_master_sound`)**:
    1. For ANY two values `a, b ∈ [-2^61, 2^61 - 1]` and shift amount `0 ≤ k ≤ 62`:
       - Raw x64 `and`, `or`, `xor`, `sar` produce the EXACT same mathematical `Int` as
         arbitrary-precision BigInt `s1_int_bitand`, `s1_int_bitor`, `s1_int_bitxor`, `s1_int_shr`,
         and are tag-disjoint from BigInt heap handles.
       - Raw x64 `shl` with non-overflow check (`x64ShlNoOverflow`) holds iff `bigIntShl a k`
         fits in `i64` and produces the EXACT same mathematical `Int` as `s1_int_shl` (and is
         tag-disjoint whenever `x64ShlSafeUnboxed` holds, including whenever `bigIntShl a k ∈ [-2^61, 2^61 - 1]`).
       - Eliding `s1_int_drop` on any bounded value leaves the BigInt heap (every slot's RC
         and `activeCount`) identically unchanged.
    2. For ANY straight-line SSA program `prog` and initial state `st` satisfying `benv`:
       - `evalInlinedProg benv prog st = evalBaselineProg prog st`, proving exact register-level
         mathematical integer parity AND exact BigInt heap RC balance across arbitrary programs! -/
theorem bounded_i64_bitwise_inline_master_sound :
    (∀ a b : Int, inBoundedI62 a → inBoundedI62 b →
      (x64And (BitVec.ofInt 64 a) (BitVec.ofInt 64 b)).toInt = bigIntBitAnd a b ∧
      hasBiTag (x64And (BitVec.ofInt 64 a) (BitVec.ofInt 64 b)) = false ∧
      (x64Or (BitVec.ofInt 64 a) (BitVec.ofInt 64 b)).toInt = bigIntBitOr a b ∧
      hasBiTag (x64Or (BitVec.ofInt 64 a) (BitVec.ofInt 64 b)) = false ∧
      (x64Xor (BitVec.ofInt 64 a) (BitVec.ofInt 64 b)).toInt = bigIntBitXor a b ∧
      hasBiTag (x64Xor (BitVec.ofInt 64 a) (BitVec.ofInt 64 b)) = false) ∧
    (∀ a : Int, ∀ k : Nat, inBoundedI62 a → validShift k →
      (x64Sar (BitVec.ofInt 64 a) k).toInt = bigIntShr a k ∧
      hasBiTag (x64Sar (BitVec.ofInt 64 a) k) = false) ∧
    (∀ a : Int, ∀ k : Nat, inBoundedI62 a → validShift k →
      (x64ShlNoOverflow (BitVec.ofInt 64 a) k = true ↔ fitsI64 (bigIntShl a k)) ∧
      (x64ShlNoOverflow (BitVec.ofInt 64 a) k = true →
        (x64Shl (BitVec.ofInt 64 a) k).toInt = bigIntShl a k) ∧
      (inBoundedI62 (bigIntShl a k) → x64ShlSafeUnboxed (BitVec.ofInt 64 a) k = true)) ∧
    (∀ h : BiHeap, ∀ a : Int, inBoundedI62 a →
      s1IntDrop h (BitVec.ofInt 64 a) = h) ∧
    (∀ prog : List BitOpInstr, ∀ benv : BoundedEnv, ∀ st : ExecState,
      envSatisfies benv st →
      evalInlinedProg benv prog st = evalBaselineProg prog st) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a b ha hb
    have h1 := x64And_eq_bigIntBitAnd ha hb
    have h2 := x64Or_eq_bigIntBitOr ha hb
    have h3 := x64Xor_eq_bigIntBitXor ha hb
    exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
  · intro a k ha hk
    exact x64Sar_eq_bigIntShr ha hk
  · intro a k ha hk
    exact ⟨x64ShlNoOverflow_iff_fitsI64 ha hk,
           x64Shl_eq_bigIntShl_of_noOverflow ha hk,
           x64Shl_safeUnboxed_of_inBoundedI62 ha hk⟩
  · intro h a ha
    exact s1IntDrop_boundedI62_noop h ha
  · intro prog
    induction prog with
    | nil =>
      intro benv st _
      rfl
    | cons instr rest ih =>
      intro benv st hsat
      simp only [evalInlinedProg, evalBaselineProg]
      have ⟨hstep, hpres⟩ := stepInlined_sound hsat instr
      rw [hstep]
      cases hres : stepBaseline st instr with
      | none => rfl
      | some st' =>
        have hstep' : stepInlined benv st instr = some st' := by rw [hstep]; exact hres
        exact ih (transferBounded benv instr) st' (hpres st' hstep')


/-! ============================================================================
    Part 6: Fail-Closed Negative Controls & Kernel-Checked Boundary Witnesses
    ============================================================================ -/

/-- Negative control 1: Without the non-overflow check, `shl` on a bounded `[-2^61, 2^61 - 1]`
    value (`2^61 - 1` shifted left by `3`) overflows `i64` and diverges from `bigIntShl`;
    `x64ShlNoOverflow` catches it (`= false`). -/
theorem neg_ctrl_shl_overflow_caught :
    let a : Int := BOUNDED_I62_MAX
    let k : Nat := 3
    inBoundedI62 a ∧ validShift k ∧
    x64ShlNoOverflow (BitVec.ofInt 64 a) k = false ∧
    (x64Shl (BitVec.ofInt 64 a) k).toInt ≠ bigIntShl a k := by
  decide

/-- Negative control 2: Tag-collision sharpness! `a = 0x5A45444249000000 / 4 = 0x1691511092400000`
    lies inside `[-2^61, 2^61 - 1]`, and `a << 2` fits in signed `i64` (`x64ShlNoOverflow = true`),
    YET its raw 64-bit word collides with `S1_BI_TAG_VAL` (`hasBiTag = true`). `x64ShlSafeUnboxed`
    rejects it (`= false`) and routes it to `s1BiBox`, proving the tag check is essential when
    `shl` leaves `[-2^61, 2^61 - 1]`. -/
theorem neg_ctrl_shl_tag_collision_caught :
    let a : Int := 0x1691511092400000
    let k : Nat := 2
    inBoundedI62 a ∧ validShift k ∧
    x64ShlNoOverflow (BitVec.ofInt 64 a) k = true ∧
    hasBiTag (x64Shl (BitVec.ofInt 64 a) k) = true ∧
    x64ShlSafeUnboxed (BitVec.ofInt 64 a) k = false := by
  decide

/-- Negative control 3: Eliding `s1_int_drop` on an actual heap-allocated BigInt handle
    (`packBiHandle 1`) DOES change `activeCount` (`1 → 0`), so elision is UNSOUND without
    the bounded-i62 / tag-disjointness proof! -/
theorem neg_ctrl_drop_heap_bigint_not_noop :
    let h : BiHeap := {
      slots := fun s => if s == 1 then some ⟨1, 2 ^ 100⟩ else none
      activeCount := 1
      nextSlot := 2
    }
    let w : BitVec 64 := packBiHandle 1
    hasBiTag w = true ∧
    (s1IntDrop h w).activeCount = 0 ∧
    (s1IntDrop h w).activeCount ≠ h.activeCount := by
  decide

/-- Executable boundary witnesses at the exact corners `-2^61`, `2^61 - 1`, `-1`, `0`, `k = 0`, `k = 62`. -/
theorem boundary_witnesses_all_ops :
    (x64And (BitVec.ofInt 64 BOUNDED_I62_MIN) (BitVec.ofInt 64 BOUNDED_I62_MAX)).toInt =
      bigIntBitAnd BOUNDED_I62_MIN BOUNDED_I62_MAX ∧
    (x64Or (BitVec.ofInt 64 BOUNDED_I62_MIN) (BitVec.ofInt 64 BOUNDED_I62_MAX)).toInt =
      bigIntBitOr BOUNDED_I62_MIN BOUNDED_I62_MAX ∧
    (x64Xor (BitVec.ofInt 64 BOUNDED_I62_MIN) (BitVec.ofInt 64 BOUNDED_I62_MAX)).toInt =
      bigIntBitXor BOUNDED_I62_MIN BOUNDED_I62_MAX ∧
    (x64Sar (BitVec.ofInt 64 BOUNDED_I62_MIN) 62).toInt = bigIntShr BOUNDED_I62_MIN 62 ∧
    (x64Sar (BitVec.ofInt 64 BOUNDED_I62_MAX) 62).toInt = bigIntShr BOUNDED_I62_MAX 62 ∧
    (x64Sar (BitVec.ofInt 64 (-1)) 62).toInt = bigIntShr (-1) 62 ∧
    (x64Shl (BitVec.ofInt 64 (-1)) 61).toInt = bigIntShl (-1) 61 ∧
    x64ShlSafeUnboxed (BitVec.ofInt 64 (-1)) 61 = true ∧
    (x64Shl (BitVec.ofInt 64 1) 62).toInt = bigIntShl 1 62 ∧
    x64ShlNoOverflow (BitVec.ofInt 64 1) 62 = true := by
  decide

end ZedVerify.BoundedI64BitwiseInlineSound

/-! ============================================================================
    Part 7: Zero-Trust Axiom Audit
    ============================================================================ -/

/-- info: 'ZedVerify.BoundedI64BitwiseInlineSound.bounded_i64_bitwise_inline_master_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.BoundedI64BitwiseInlineSound.bounded_i64_bitwise_inline_master_sound

#print axioms ZedVerify.BoundedI64BitwiseInlineSound.bounded_i64_bitwise_inline_master_sound
