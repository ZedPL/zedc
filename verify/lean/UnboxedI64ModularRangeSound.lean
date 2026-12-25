/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Unboxed 60-Bit Small-Int & Montgomery/Modular Range Narrowing
  (`x & mask`, `x % q`, bounded products `|a * b| < 2^59`),
  Exact Arbitrary-Precision `Int` Equivalence, & Sound `s1_int_dup`/`s1_int_drop` Elision
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/UnboxedI64ModularRangeSound.lean

  Mirrors:
    - zed/selfhost/stage1_driver/lower_fast_v2.zed
    - zed/selfhost/stage1_driver/ir_opt_bigint_elim.zed
    - zed/selfhost/stage1_driver/ir_opt_bigint_elim_facts.zed
    - zed/selfhost/stage1_driver/ir_opt_bigint_elim_rewrite.zed
    - zed/selfhost/stage1_driver/ir_opt_rc_coalesce_hoist.zed

  Standalone zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs covering:

    Part 1 — 60-Bit Unboxed Small-Int Domain, `|a * b| < 2^59` Product Envelope,
             5-Level `RNG_K` Static Range Lattice, BigInt Tag Disjointness,
             & Exact Two's-Complement `BitVec 64` Arithmetic Primitives
    Part 2 — Bitmask Narrowing (`x & mask`) & Modular Narrowing (`x % q`, `tmod`/`emod`,
             Machine `srem`/`sdiv` Fast Paths)
    Part 3 — Montgomery Modular Reduction & Multiplication Within `|a * b| < 2^59`,
             Exact Congruence, Range Preservation, & Bit-Exact `BitVec 64` Equivalence
    Part 4 — Mechanized Operational Semantics: Reference-Counted BigInt Heap,
             `s1_int_dup` / `s1_int_drop`, Abstract Range Domain, & Unboxed Lowering Pass
    Part 5 — Preservation, End-to-End Exact `Int` Equivalence, & RC Elision Soundness
    Part 6 — Constructive Negative-Control & Boundary Counterexample Theorems (`¬ ...`)
    Part 7 — Concrete Cryptographic Prime Instantiations (Kyber, Falcon, Dilithium, NTT-28)
             & Kernel-Checked Executable Witnesses (`decide` / `rfl`)

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/UnboxedI64ModularRangeSound.lean
-/

namespace ZedVerify.UnboxedI64ModularRangeSound

/-! ============================================================================
    Part 1: 60-Bit Unboxed Small-Int Domain, `|a * b| < 2^59` Product Envelope,
            5-Level `RNG_K` Static Range Lattice, BigInt Tag Disjointness,
            & Exact Two's-Complement `BitVec 64` Arithmetic Primitives
    ============================================================================ -/

/-- Exact 64-bit two's-complement machine word. -/
abbrev Word64 := BitVec 64

/-- Signed 64-bit minimum: `-2^63`. -/
def I64_MIN : Int := -9223372036854775808

/-- Signed 64-bit maximum: `2^63 - 1`. -/
def I64_MAX : Int := 9223372036854775807

/-- Unsigned 64-bit modulus: `2^64`. -/
def U64_MOD : Int := 18446744073709551616

/-- Safe `i62` symmetric bound (`BI_K[#safe] = 2^62 - 1`). -/
def SAFE_I62_MIN : Int := -4611686018427387903
def SAFE_I62_MAX : Int := 4611686018427387903

/-- Unboxed 60-bit small-int limit (`2^60`, `RC_SMALL_INT_LIMIT`, `RNG_K[#c2Lo..#c2Hi]`). -/
def SMALL60_LIMIT : Int := 1152921504606846976
def SMALL60_MIN : Int := -1152921504606846976
def SMALL60_MAX : Int := 1152921504606846975

/-- Bounded-product envelope (`2^59`): `|a * b| < 2^59`. -/
def PROD59_LIMIT : Int := 576460752303423488
def PROD59_MIN : Int := -576460752303423487
def PROD59_MAX : Int := 576460752303423487

/-- Montgomery intermediate threshold (`2^58`): `q * R ≤ 2^58` ensures `t + m * q < 2^59`. -/
def MONT58_LIMIT : Int := 288230376151711744

/-- 5-level `RNG_K` symmetric bounds from `lower_fast_v2.zed`. -/
def C5_MIN : Int := -67108864        -- -2^26
def C5_MAX : Int := 67108863         --  2^26 - 1
def C4_MIN : Int := -1073741824      -- -2^30
def C4_MAX : Int := 1073741823       --  2^30 - 1
def C3_MIN : Int := -34359738368     -- -2^35
def C3_MAX : Int := 34359738367      --  2^35 - 1

/-- BigInt NaN-box tag mask (`BI_K[#bm] = -16777216 = 0xFFFFFFFFFF000000`). -/
def BIGINT_TAG_MASK : Int := -16777216

/-- BigInt NaN-box tag value (`BI_K[#bt] = 6504680288289816576 = 0x5A45440000000000`). -/
def BIGINT_TAG_VAL : Int := 6504680288289816576

/-- Exact 64-bit signed two's-complement representability: `x ∈ [-2^63, 2^63 - 1]`. -/
def fitsI64 (x : Int) : Prop := I64_MIN ≤ x ∧ x ≤ I64_MAX

/-- Safe `i62` membership: `x ∈ [-(2^62 - 1), 2^62 - 1]`. -/
def inSafeI62 (x : Int) : Prop := SAFE_I62_MIN ≤ x ∧ x ≤ SAFE_I62_MAX

/-- Unboxed 60-bit small-int membership: `x ∈ [-2^60, 2^60 - 1]`. -/
def inSmall60 (x : Int) : Prop := SMALL60_MIN ≤ x ∧ x ≤ SMALL60_MAX

/-- Strict bounded-product envelope: `|x| < 2^59`, i.e., `-(2^59 - 1) ≤ x ≤ 2^59 - 1`. -/
def inProd59 (x : Int) : Prop := -PROD59_LIMIT < x ∧ x < PROD59_LIMIT

/-- Hardware BigInt tag check on a raw 64-bit word. -/
def isBigIntTag (w : Word64) : Bool :=
  (w &&& BitVec.ofInt 64 BIGINT_TAG_MASK) == BitVec.ofInt 64 BIGINT_TAG_VAL

/-- A 64-bit word is non-BigInt iff its high tag bits do not match `BIGINT_TAG_VAL`. -/
def isNonBiWord (w : Word64) : Prop := isBigIntTag w = false

/-- 5-level static range class mirroring `nf_vreg_range_cls` in `lower_fast_v2.zed`. -/
inductive RangeCls where
  | c0Unknown : RangeCls
  | c1NonBi : RangeCls
  | c2Small60 : RangeCls
  | c3Bits35 : RangeCls
  | c4Bits30 : RangeCls
  | c5Bits26 : RangeCls
  deriving DecidableEq, Repr

/-- Numeric rank of a `RangeCls` (`0..5`). -/
def RangeCls.rank : RangeCls → Nat
  | .c0Unknown => 0
  | .c1NonBi   => 1
  | .c2Small60 => 2
  | .c3Bits35  => 3
  | .c4Bits30  => 4
  | .c5Bits26  => 5

/-- Concretization of `RangeCls` to mathematical integers. -/
def inRangeCls (c : RangeCls) (x : Int) : Prop :=
  match c with
  | .c0Unknown => True
  | .c1NonBi   => fitsI64 x ∧ isNonBiWord (BitVec.ofInt 64 x)
  | .c2Small60 => inSmall60 x
  | .c3Bits35  => C3_MIN ≤ x ∧ x ≤ C3_MAX
  | .c4Bits30  => C4_MIN ≤ x ∧ x ≤ C4_MAX
  | .c5Bits26  => C5_MIN ≤ x ∧ x ≤ C5_MAX

theorem inProd59_implies_inSmall60 {x : Int} (h : inProd59 x) : inSmall60 x := by
  unfold inProd59 inSmall60 PROD59_LIMIT SMALL60_MIN SMALL60_MAX at *
  omega

theorem inSmall60_implies_inSafeI62 {x : Int} (h : inSmall60 x) : inSafeI62 x := by
  unfold inSmall60 inSafeI62 SMALL60_MIN SMALL60_MAX SAFE_I62_MIN SAFE_I62_MAX at *
  omega

theorem inSafeI62_implies_fitsI64 {x : Int} (h : inSafeI62 x) : fitsI64 x := by
  unfold inSafeI62 fitsI64 SAFE_I62_MIN SAFE_I62_MAX I64_MIN I64_MAX at *
  omega

theorem inSmall60_implies_fitsI64 {x : Int} (h : inSmall60 x) : fitsI64 x :=
  inSafeI62_implies_fitsI64 (inSmall60_implies_inSafeI62 h)

theorem inProd59_implies_fitsI64 {x : Int} (h : inProd59 x) : fitsI64 x :=
  inSmall60_implies_fitsI64 (inProd59_implies_inSmall60 h)

/-- Round-trip: `BitVec.ofInt 64 x` preserves `x` exactly whenever `fitsI64 x`. -/
theorem bv64_ofInt_toInt_eq_of_fitsI64 {x : Int} (h : fitsI64 x) :
    (BitVec.ofInt 64 x).toInt = x := by
  rw [BitVec.toInt_ofInt]
  unfold fitsI64 I64_MIN I64_MAX at h
  rw [Int.bmod_eq_of_le] <;> omega

/-- Exactness of `BitVec 64` addition vs. arbitrary-precision `Int` addition. -/
theorem bv64_add_exact {a b : Int} (h : fitsI64 (a + b)) :
    (BitVec.ofInt 64 a + BitVec.ofInt 64 b).toInt = a + b := by
  have hcast : BitVec.ofInt 64 a + BitVec.ofInt 64 b = BitVec.ofInt 64 (a + b) := by
    rw [BitVec.ofInt_add]
  rw [hcast]
  exact bv64_ofInt_toInt_eq_of_fitsI64 h

theorem bv64_ofInt_sub (a b : Int) :
    BitVec.ofInt 64 (a - b) = BitVec.ofInt 64 a - BitVec.ofInt 64 b := by
  rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg]
  exact (BitVec.sub_eq_add_neg _ _).symm

/-- Exactness of `BitVec 64` subtraction vs. arbitrary-precision `Int` subtraction. -/
theorem bv64_sub_exact {a b : Int} (h : fitsI64 (a - b)) :
    (BitVec.ofInt 64 a - BitVec.ofInt 64 b).toInt = a - b := by
  rw [← bv64_ofInt_sub]
  exact bv64_ofInt_toInt_eq_of_fitsI64 h

/-- Exactness of `BitVec 64` multiplication vs. arbitrary-precision `Int` multiplication. -/
theorem bv64_mul_exact {a b : Int} (h : fitsI64 (a * b)) :
    (BitVec.ofInt 64 a * BitVec.ofInt 64 b).toInt = a * b := by
  have hcast : BitVec.ofInt 64 a * BitVec.ofInt 64 b = BitVec.ofInt 64 (a * b) := by
    rw [BitVec.ofInt_mul]
  rw [hcast]
  exact bv64_ofInt_toInt_eq_of_fitsI64 h

/-- Exactness of `BitVec 64` negation vs. arbitrary-precision `Int` negation. -/
theorem bv64_neg_exact {a : Int} (h : fitsI64 (-a)) :
    (-(BitVec.ofInt 64 a)).toInt = -a := by
  have hcast : -(BitVec.ofInt 64 a) = BitVec.ofInt 64 (-a) := by
    rw [BitVec.ofInt_neg]
  rw [hcast]
  exact bv64_ofInt_toInt_eq_of_fitsI64 h

/-- Any `x` in `inSmall60` is strictly disjoint from the hardware BigInt NaN-box tag. -/
theorem inSmall60_disjoint_bigint_tag {x : Int} (h : inSmall60 x) :
    isNonBiWord (BitVec.ofInt 64 x) := by
  unfold isNonBiWord isBigIntTag
  have hfit : fitsI64 x := inSmall60_implies_fitsI64 h
  have htoInt : (BitVec.ofInt 64 x).toInt = x := bv64_ofInt_toInt_eq_of_fitsI64 hfit
  -- The top byte of `BIGINT_TAG_VAL` is `0x5A` (`90`), whereas `inSmall60 x` has
  -- unsigned high 4 bits either `0x0` (non-negative `< 2^60`) or `0xF` (negative `≥ -2^60`).
  -- Equivalently, `(BitVec.ofInt 64 x).toNat` is either `< 2^60` or `≥ 2^64 - 2^60`.
  -- Meanwhile `BIGINT_TAG_VAL` has `toNat = 6504680288289816576` which lies strictly
  -- between `2^60` and `2^64 - 2^60`, and masking with `0xFFFFFFFFFF000000` clears only
  -- the low 24 bits (`< 2^24`), so the masked `toNat` cannot equal `6504680288289816576`.
  have hnat :
      (BitVec.ofInt 64 x).toNat < 1152921504606846976 ∨
      17293822569102704640 ≤ (BitVec.ofInt 64 x).toNat := by
    have hbv := BitVec.toInt_eq_toNat_cond (BitVec.ofInt 64 x)
    unfold inSmall60 SMALL60_MIN SMALL60_MAX at h
    split at hbv <;> omega
  -- Show `(w &&& mask) != tag` by comparing `toNat`.
  apply Bool.eq_false_iff.mpr
  intro heq
  have hbeq : (BitVec.ofInt 64 x &&& BitVec.ofInt 64 BIGINT_TAG_MASK) =
      BitVec.ofInt 64 BIGINT_TAG_VAL := eq_of_beq heq
  have htonat := congrArg BitVec.toNat hbeq
  rw [BitVec.toNat_and] at htonat
  have hmask_nat : (BitVec.ofInt 64 BIGINT_TAG_MASK).toNat = 18446744073692774400 := by
    decide
  have htag_nat : (BitVec.ofInt 64 BIGINT_TAG_VAL).toNat = 6504680288289816576 := by
    decide
  rw [hmask_nat, htag_nat] at htonat
  -- Case 1: `w.toNat < 2^60` implies `w.toNat &&& mask ≤ w.toNat < 2^60 < tag`.
  -- Case 2: `w.toNat ≥ 2^64 - 2^60` implies `(w.toNat &&& mask) ≥ 2^64 - 2^60 > tag`
  -- because the top 4 bits of `mask` are `0xF` (`mask ≥ 2^64 - 2^24`).
  rcases hnat with hlo | hhi
  · have hle : (BitVec.ofInt 64 x).toNat &&& 18446744073692774400 ≤ (BitVec.ofInt 64 x).toNat :=
      Nat.and_le_left
    omega
  · -- For `w.toNat ≥ 2^64 - 2^60`, bit 63 is 1, and bit 63 of `mask` is 1,
    -- so bit 63 of `w &&& mask` is 1, hence `(w &&& mask).toNat ≥ 2^63 > tag`.
    have hbit63_w : ((BitVec.ofInt 64 x).toNat >>> 63) = 1 := by
      have hlt : (BitVec.ofInt 64 x).toNat < 2 ^ 64 := (BitVec.ofInt 64 x).isLt
      rw [Nat.shiftRight_eq_div_pow]
      omega
    have hbit63_and :
        (((BitVec.ofInt 64 x).toNat &&& 18446744073692774400) >>> 63) = 1 := by
      rw [Nat.shiftRight_and_distrib, hbit63_w]
      decide
    rw [htonat] at hbit63_and
    exact absurd hbit63_and (by decide)

/-- Sum of two values in `inProd59` stays in `inSmall60`. -/
theorem prod59_add_inSmall60 {a b : Int} (ha : inProd59 a) (hb : inProd59 b) :
    inSmall60 (a + b) := by
  unfold inProd59 inSmall60 PROD59_LIMIT SMALL60_MIN SMALL60_MAX at *
  omega

/-- Difference of two values in `inProd59` stays in `inSmall60`. -/
theorem prod59_sub_inSmall60 {a b : Int} (ha : inProd59 a) (hb : inProd59 b) :
    inSmall60 (a - b) := by
  unfold inProd59 inSmall60 PROD59_LIMIT SMALL60_MIN SMALL60_MAX at *
  omega

/-- Sum of two values in `inSmall60` stays in `inSafeI62` (and thus `fitsI64`). -/
theorem small60_add_inSafeI62 {a b : Int} (ha : inSmall60 a) (hb : inSmall60 b) :
    inSafeI62 (a + b) := by
  unfold inSmall60 inSafeI62 SMALL60_MIN SMALL60_MAX SAFE_I62_MIN SAFE_I62_MAX at *
  omega

/-- Difference of two values in `inSmall60` stays in `inSafeI62` (and thus `fitsI64`). -/
theorem small60_sub_inSafeI62 {a b : Int} (ha : inSmall60 a) (hb : inSmall60 b) :
    inSafeI62 (a - b) := by
  unfold inSmall60 inSafeI62 SMALL60_MIN SMALL60_MAX SAFE_I62_MIN SAFE_I62_MAX at *
  omega

/-- Bounded-product rule: `|a| < 2^29` and `|b| < 2^30` implies `|a * b| < 2^59`. -/
theorem bounded_mul_29_30_inProd59 {a b : Int}
    (ha : -536870912 < a ∧ a < 536870912)
    (hb : -1073741824 < b ∧ b < 1073741824) :
    inProd59 (a * b) := by
  unfold inProd59 PROD59_LIMIT
  have h1 : a.natAbs ≤ 536870911 := by omega
  have h2 : b.natAbs ≤ 1073741823 := by omega
  have hprod : (a * b).natAbs ≤ 536870911 * 1073741823 := by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul h1 h2
  have hbound : 536870911 * 1073741823 < 576460752303423488 := by decide
  have hlt : (a * b).natAbs < 576460752303423488 := Nat.lt_of_le_of_lt hprod hbound
  omega

/-- Exact machine multiplication for bounded products `|a * b| < 2^59`. -/
theorem bv64_mul_exact_of_inProd59 {a b : Int} (h : inProd59 (a * b)) :
    (BitVec.ofInt 64 a * BitVec.ofInt 64 b).toInt = a * b ∧
    isNonBiWord (BitVec.ofInt 64 a * BitVec.ofInt 64 b) := by
  have h60 : inSmall60 (a * b) := inProd59_implies_inSmall60 h
  have hfit : fitsI64 (a * b) := inSmall60_implies_fitsI64 h60
  have hcast : BitVec.ofInt 64 a * BitVec.ofInt 64 b = BitVec.ofInt 64 (a * b) := by
    rw [BitVec.ofInt_mul]
  constructor
  · exact bv64_mul_exact hfit
  · rw [hcast]
    exact inSmall60_disjoint_bigint_tag h60

/-- Monotonicity of the 5-level `RangeCls` lattice (`c5 ⊆ c4 ⊆ c3 ⊆ c2 ⊆ c1 ⊆ c0`). -/
theorem rangeCls_mono {c1 c2 : RangeCls} {x : Int}
    (hle : c2.rank ≤ c1.rank) (hx : inRangeCls c1 x) : inRangeCls c2 x := by
  cases c1 <;> cases c2 <;> simp [RangeCls.rank] at hle <;> simp only [inRangeCls] at hx ⊢
  all_goals
    first
    | exact hx
    | trivial
    | exact ⟨inSmall60_implies_fitsI64 hx, inSmall60_disjoint_bigint_tag hx⟩
    | (have h60 : inSmall60 x := by
         simp only [inSmall60, SMALL60_MIN, SMALL60_MAX, C3_MIN, C3_MAX, C4_MIN, C4_MAX, C5_MIN, C5_MAX] at hx ⊢
         omega
       exact ⟨inSmall60_implies_fitsI64 h60, inSmall60_disjoint_bigint_tag h60⟩)
    | (simp only [inSmall60, SMALL60_MIN, SMALL60_MAX, C3_MIN, C3_MAX, C4_MIN, C4_MAX, C5_MIN, C5_MAX] at hx ⊢
       omega)

/-- `C5 * C4` (`[-2^26, 2^26-1] * [-2^30, 2^30-1]`) lands strictly inside `inProd59` (and `C2`). -/
theorem rangeCls_c5_c4_mul_inProd59 {a b : Int}
    (ha : inRangeCls .c5Bits26 a) (hb : inRangeCls .c4Bits30 b) :
    inProd59 (a * b) := by
  unfold inRangeCls C5_MIN C5_MAX C4_MIN C4_MAX at ha hb
  have h1 : a.natAbs ≤ 67108864 := by omega
  have h2 : b.natAbs ≤ 1073741824 := by omega
  have hprod : (a * b).natAbs ≤ 67108864 * 1073741824 := by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul h1 h2
  have hbound : 67108864 * 1073741824 < 576460752303423488 := by decide
  have hlt : (a * b).natAbs < 576460752303423488 := Nat.lt_of_le_of_lt hprod hbound
  unfold inProd59 PROD59_LIMIT
  omega

/-- `C4 * C4` (`[-2^30, 2^30-1]^2`) fits in `inSafeI62` and `fitsI64` (`≤ 2^60`). -/
theorem rangeCls_c4_c4_mul_inSafeI62 {a b : Int}
    (ha : inRangeCls .c4Bits30 a) (hb : inRangeCls .c4Bits30 b) :
    inSafeI62 (a * b) := by
  unfold inRangeCls C4_MIN C4_MAX at ha hb
  have h1 : a.natAbs ≤ 1073741824 := by omega
  have h2 : b.natAbs ≤ 1073741824 := by omega
  have hprod : (a * b).natAbs ≤ 1073741824 * 1073741824 := by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul h1 h2
  have hbound : 1073741824 * 1073741824 ≤ 4611686018427387903 := by decide
  have hle : (a * b).natAbs ≤ 4611686018427387903 := Nat.le_trans hprod hbound
  unfold inSafeI62 SAFE_I62_MIN SAFE_I62_MAX
  omega

/-! ============================================================================
    Part 2: Bitmask Narrowing (`x & mask`) & Modular Narrowing (`x % q`)
    ============================================================================ -/

/-- Bitwise AND on `Word64` is bounded above by the left operand's unsigned value. -/
theorem bv64_and_toNat_le_left (x y : Word64) : (x &&& y).toNat ≤ x.toNat := by
  rw [BitVec.toNat_and]
  exact Nat.and_le_left

/-- Bitwise AND on `Word64` is bounded above by the right operand's unsigned value. -/
theorem bv64_and_toNat_le_right (x y : Word64) : (x &&& y).toNat ≤ y.toNat := by
  rw [BitVec.toNat_and]
  exact Nat.and_le_right

/-- Bitmask narrowing (`x & mask`): for any 64-bit word `x` and `0 ≤ mask ≤ 2^60 - 1`,
    `(x &&& mask).toInt` is non-negative, `≤ mask`, in `inSmall60`, and non-BigInt. -/
theorem bv64_and_mask_small60_sound (x : Word64) {mask : Int}
    (hlo : 0 ≤ mask) (hhi : mask ≤ SMALL60_MAX) :
    let r := x &&& BitVec.ofInt 64 mask
    0 ≤ r.toInt ∧ r.toInt ≤ mask ∧ inSmall60 r.toInt ∧ isNonBiWord r := by
  intro r
  have hm_fit : fitsI64 mask := by
    unfold fitsI64 I64_MIN I64_MAX SMALL60_MAX at *; omega
  have hm_nat : (BitVec.ofInt 64 mask).toNat = mask.toNat := by
    have hti := bv64_ofInt_toInt_eq_of_fitsI64 hm_fit
    have hcond := BitVec.toInt_eq_toNat_cond (BitVec.ofInt 64 mask)
    unfold SMALL60_MAX at hhi
    split at hcond <;> omega
  have hr_le : r.toNat ≤ mask.toNat := by
    have h := bv64_and_toNat_le_right x (BitVec.ofInt 64 mask)
    rw [hm_nat] at h
    exact h
  have hr_lt : r.toNat < 2 ^ 63 := by
    unfold SMALL60_MAX at hhi
    omega
  have hr_toInt : r.toInt = (r.toNat : Int) := by
    have hcond := BitVec.toInt_eq_toNat_cond r
    split at hcond
    · exact hcond
    · omega
  have h60 : inSmall60 r.toInt := by
    unfold inSmall60 SMALL60_MIN SMALL60_MAX at *
    omega
  have hnonbi : isNonBiWord r := by
    have hrec : BitVec.ofInt 64 r.toInt = r := BitVec.ofInt_toInt
    rw [← hrec]
    exact inSmall60_disjoint_bigint_tag h60
  refine ⟨?_, ?_, h60, hnonbi⟩
  · omega
  · omega

/-- Bitmask narrowing with a 59-bit mask (`0 ≤ mask < 2^59`) lands strictly inside `inProd59`. -/
theorem bv64_and_mask_prod59_sound (x : Word64) {mask : Int}
    (hlo : 0 ≤ mask) (hhi : mask < PROD59_LIMIT) :
    let r := x &&& BitVec.ofInt 64 mask
    0 ≤ r.toInt ∧ r.toInt ≤ mask ∧ inProd59 r.toInt := by
  dsimp only
  have h60 : mask ≤ SMALL60_MAX := by
    unfold PROD59_LIMIT SMALL60_MAX at *; omega
  have ⟨h0, hle, _, _⟩ := bv64_and_mask_small60_sound x hlo h60
  refine ⟨h0, hle, ?_⟩
  unfold inProd59 PROD59_LIMIT at *
  omega

/-- Power-of-two bitmask equivalence: for `0 ≤ x < 2^63` and `k ≤ 60`,
    `(BitVec.ofInt 64 x &&& BitVec.ofInt 64 (2^k - 1)).toInt = x % (2^k)`. -/
theorem bv64_and_pow2_mask_eq_emod {x : Int} {k : Nat}
    (hx0 : 0 ≤ x) (hxhi : x ≤ I64_MAX) (hk : k ≤ 60) :
    (BitVec.ofInt 64 x &&& BitVec.ofInt 64 ((2 : Int) ^ k - 1)).toInt =
      x % ((2 : Int) ^ k) := by
  have h2k_le : (2 : Nat) ^ k ≤ 2 ^ 60 := Nat.pow_le_pow_right (by omega) hk
  have h2k_pos : 0 < (2 : Nat) ^ k := Nat.two_pow_pos k
  have hx_fit : fitsI64 x := by unfold fitsI64 I64_MIN I64_MAX at *; omega
  have hm_fit : fitsI64 ((2 : Int) ^ k - 1) := by
    unfold fitsI64 I64_MIN I64_MAX
    have hpow_int : ((2 : Int) ^ k) = ((2 ^ k : Nat) : Int) := by norm_cast
    omega
  have hx_nat : (BitVec.ofInt 64 x).toNat = x.toNat := by
    have hti := bv64_ofInt_toInt_eq_of_fitsI64 hx_fit
    have hcond := BitVec.toInt_eq_toNat_cond (BitVec.ofInt 64 x)
    unfold I64_MAX at hxhi
    split at hcond <;> omega
  have hm_nat : (BitVec.ofInt 64 ((2 : Int) ^ k - 1)).toNat = 2 ^ k - 1 := by
    have hti := bv64_ofInt_toInt_eq_of_fitsI64 hm_fit
    have hcond := BitVec.toInt_eq_toNat_cond (BitVec.ofInt 64 ((2 : Int) ^ k - 1))
    have hpow_int : ((2 : Int) ^ k) = ((2 ^ k : Nat) : Int) := by norm_cast
    split at hcond <;> omega
  have hand_nat :
      (BitVec.ofInt 64 x &&& BitVec.ofInt 64 ((2 : Int) ^ k - 1)).toNat = x.toNat % 2 ^ k := by
    rw [BitVec.toNat_and, hx_nat, hm_nat, Nat.and_two_pow_sub_one_eq_mod]
  have hr_lt : (BitVec.ofInt 64 x &&& BitVec.ofInt 64 ((2 : Int) ^ k - 1)).toNat < 2 ^ 63 := by
    rw [hand_nat]
    have hlt := Nat.mod_lt x.toNat h2k_pos
    omega
  have hr_toInt :
      (BitVec.ofInt 64 x &&& BitVec.ofInt 64 ((2 : Int) ^ k - 1)).toInt =
      ((BitVec.ofInt 64 x &&& BitVec.ofInt 64 ((2 : Int) ^ k - 1)).toNat : Int) := by
    have hcond := BitVec.toInt_eq_toNat_cond (BitVec.ofInt 64 x &&& BitVec.ofInt 64 ((2 : Int) ^ k - 1))
    split at hcond
    · exact hcond
    · omega
  rw [hr_toInt, hand_nat]
  have hcast_x : (x.toNat : Int) = x := Int.toNat_of_nonneg hx0
  have hpow_int : ((2 : Int) ^ k) = ((2 ^ k : Nat) : Int) := by norm_cast
  rw [hpow_int, ← hcast_x]
  exact (Int.natCast_emod x.toNat (2 ^ k)).symm

/-- Masked product soundness: if `a` is masked by `m1 < 2^29` and `b` by `m2 < 2^30`,
    then `a * b` is strictly in `[0, 2^59 - 1]`, hence `inProd59`, `inSmall60`, and exact in `Word64`. -/
theorem bv64_masked_mul_inProd59 (x y : Word64) {m1 m2 : Int}
    (hm1_lo : 0 ≤ m1) (hm1_hi : m1 < 536870912)
    (hm2_lo : 0 ≤ m2) (hm2_hi : m2 < 1073741824) :
    let a := x &&& BitVec.ofInt 64 m1
    let b := y &&& BitVec.ofInt 64 m2
    inProd59 (a.toInt * b.toInt) ∧
    (a * b).toInt = a.toInt * b.toInt ∧
    isNonBiWord (a * b) := by
  dsimp only
  have ⟨ha0, hale, _, _⟩ := bv64_and_mask_small60_sound x hm1_lo (by unfold SMALL60_MAX; omega)
  have ⟨hb0, hble, _, _⟩ := bv64_and_mask_small60_sound y hm2_lo (by unfold SMALL60_MAX; omega)
  have hprod : inProd59 ((x &&& BitVec.ofInt 64 m1).toInt * (y &&& BitVec.ofInt 64 m2).toInt) :=
    bounded_mul_29_30_inProd59 (by omega) (by omega)
  have hrec_a : BitVec.ofInt 64 (x &&& BitVec.ofInt 64 m1).toInt = (x &&& BitVec.ofInt 64 m1) :=
    BitVec.ofInt_toInt
  have hrec_b : BitVec.ofInt 64 (y &&& BitVec.ofInt 64 m2).toInt = (y &&& BitVec.ofInt 64 m2) :=
    BitVec.ofInt_toInt
  have ⟨hmul_eq, hmul_nb⟩ := bv64_mul_exact_of_inProd59 hprod
  rw [hrec_a, hrec_b] at hmul_eq hmul_nb
  exact ⟨hprod, hmul_eq, hmul_nb⟩

/-- Euclidean modular narrowing (`x % q`): for `0 < q ≤ 2^60`, `x % q` is in `[0, q - 1] ⊆ inSmall60`. -/
theorem int_emod_inSmall60 (x : Int) {q : Int} (hq0 : 0 < q) (hqhi : q ≤ SMALL60_LIMIT) :
    0 ≤ x % q ∧ x % q < q ∧ inSmall60 (x % q) := by
  have h0 : 0 ≤ x % q := Int.emod_nonneg x (by omega)
  have hlt : x % q < q := Int.emod_lt_of_pos x hq0
  refine ⟨h0, hlt, ?_⟩
  unfold inSmall60 SMALL60_MIN SMALL60_MAX SMALL60_LIMIT at *
  omega

/-- Euclidean modular narrowing (`x % q`): for `0 < q ≤ 2^59`, `x % q` is in `inProd59`. -/
theorem int_emod_inProd59 (x : Int) {q : Int} (hq0 : 0 < q) (hqhi : q ≤ PROD59_LIMIT) :
    0 ≤ x % q ∧ x % q < q ∧ inProd59 (x % q) := by
  have h0 : 0 ≤ x % q := Int.emod_nonneg x (by omega)
  have hlt : x % q < q := Int.emod_lt_of_pos x hq0
  refine ⟨h0, hlt, ?_⟩
  unfold inProd59 PROD59_LIMIT at *
  omega

/-- Truncated remainder (`Int.tmod x q`, hardware `idiv` semantics) stays in `(-q, q) ⊆ inSmall60`
    whenever `0 < q ≤ 2^60`. -/
theorem int_tmod_inSmall60 (x : Int) {q : Int} (hq0 : 0 < q) (hqhi : q ≤ SMALL60_LIMIT) :
    -q < Int.tmod x q ∧ Int.tmod x q < q ∧ inSmall60 (Int.tmod x q) := by
  have habs : (Int.tmod x q).natAbs < q.natAbs := by
    rw [Int.natAbs_tmod]
    exact Nat.mod_lt x.natAbs (by omega)
  have hq_nat : (q.natAbs : Int) = q := by omega
  have hlo : -q < Int.tmod x q := by omega
  have hhi : Int.tmod x q < q := by omega
  refine ⟨hlo, hhi, ?_⟩
  unfold inSmall60 SMALL60_MIN SMALL60_MAX SMALL60_LIMIT at *
  omega

/-- Exact equivalence of `Word64.srem` and arbitrary-precision `Int.tmod` for any `fitsI64 x`
    and positive `0 < q ≤ I64_MAX` (no `INT64_MIN / -1` trap because `q > 0`). -/
theorem bv64_srem_eq_tmod_of_fitsI64 {x q : Int}
    (hx : fitsI64 x) (hq0 : 0 < q) (hqhi : q ≤ I64_MAX) :
    (BitVec.srem (BitVec.ofInt 64 x) (BitVec.ofInt 64 q)).toInt = Int.tmod x q := by
  have hq_fit : fitsI64 q := by unfold fitsI64 I64_MIN I64_MAX at *; omega
  rw [BitVec.toInt_srem, bv64_ofInt_toInt_eq_of_fitsI64 hx, bv64_ofInt_toInt_eq_of_fitsI64 hq_fit]

/-- Exact equivalence of `Word64.sdiv` and arbitrary-precision `Int.tdiv` for `fitsI64 x`
    and `0 < q ≤ I64_MAX`. -/
theorem bv64_sdiv_eq_tdiv_of_fitsI64 {x q : Int}
    (hx : fitsI64 x) (hq0 : 0 < q) (hqhi : q ≤ I64_MAX) :
    (BitVec.sdiv (BitVec.ofInt 64 x) (BitVec.ofInt 64 q)).toInt = Int.tdiv x q := by
  have hq_fit : fitsI64 q := by unfold fitsI64 I64_MIN I64_MAX at *; omega
  rw [BitVec.toInt_sdiv, bv64_ofInt_toInt_eq_of_fitsI64 hx, bv64_ofInt_toInt_eq_of_fitsI64 hq_fit]
  -- Since `q > 0`, `x.tdiv q` lies in `[I64_MIN, I64_MAX]`, so `bmod 2^64` is the identity.
  have hdiv_bound : fitsI64 (Int.tdiv x q) := by
    unfold fitsI64 I64_MIN I64_MAX at *
    have habs : (Int.tdiv x q).natAbs ≤ x.natAbs := by
      rw [Int.natAbs_tdiv]
      exact Nat.div_le_self x.natAbs q.natAbs
    by_cases hq1 : q = 1
    · subst hq1
      rw [Int.tdiv_one]
      omega
    · have hqge2 : 2 ≤ q.natAbs := by omega
      have hdiv2 : x.natAbs / q.natAbs ≤ x.natAbs / 2 :=
        Nat.div_le_div_left hqge2 (by omega)
      have habs2 : (Int.tdiv x q).natAbs ≤ x.natAbs / 2 := by
        rw [Int.natAbs_tdiv]; exact hdiv2
      omega
  unfold fitsI64 I64_MIN I64_MAX at hdiv_bound
  rw [Int.bmod_eq_of_le] <;> omega

/-- Fast-path `nf_try_fast_div_mod` soundness (`lower_fast_v2.zed`):
    when `0 ≤ x ≤ 2^60 - 1` and `0 < q ≤ 2^60 - 1`, machine `srem` equals mathematical
    Euclidean `x % q`, stays in `[0, q - 1] ⊆ inSmall60`, and is non-BigInt. -/
theorem bv64_nonneg_srem_eq_emod {x q : Int}
    (hx0 : 0 ≤ x) (hxhi : x ≤ SMALL60_MAX)
    (hq0 : 0 < q) (hqhi : q ≤ SMALL60_MAX) :
    let r := BitVec.srem (BitVec.ofInt 64 x) (BitVec.ofInt 64 q)
    r.toInt = x % q ∧ inSmall60 r.toInt ∧ isNonBiWord r := by
  intro r
  have hx_fit : fitsI64 x := by unfold fitsI64 I64_MIN I64_MAX SMALL60_MAX at *; omega
  have hq_i64 : q ≤ I64_MAX := by unfold I64_MAX SMALL60_MAX at *; omega
  have hsrem : r.toInt = Int.tmod x q := bv64_srem_eq_tmod_of_fitsI64 hx_fit hq0 hq_i64
  have htmod_eq : Int.tmod x q = x % q := Int.tmod_eq_emod_of_nonneg hx0
  have heq : r.toInt = x % q := by rw [hsrem, htmod_eq]
  have ⟨_, _, h60⟩ := int_emod_inSmall60 x hq0 (by unfold SMALL60_LIMIT SMALL60_MAX at *; omega)
  have h60r : inSmall60 r.toInt := by rw [heq]; exact h60
  have hnb : isNonBiWord r := by
    have hrec : BitVec.ofInt 64 r.toInt = r := BitVec.ofInt_toInt
    rw [← hrec]
    exact inSmall60_disjoint_bigint_tag h60r
  exact ⟨heq, h60r, hnb⟩

/-- Modular product soundness: if `0 ≤ a < q` and `0 ≤ b < q` with `0 < q ≤ 2^29`,
    then `a * b < 2^58 < 2^59` (`inProd59`), so `(a * b) % q` is completely unboxed
    with zero BigInt promotion and bit-exact `BitVec 64` semantics. -/
theorem mod_mul_inProd59_sound {a b q : Int}
    (hq0 : 0 < q) (hqhi : q ≤ 536870912)
    (ha : 0 ≤ a ∧ a < q) (hb : 0 ≤ b ∧ b < q) :
    inProd59 (a * b) ∧
    (BitVec.srem (BitVec.ofInt 64 a * BitVec.ofInt 64 b) (BitVec.ofInt 64 q)).toInt =
      (a * b) % q := by
  have hprod : inProd59 (a * b) :=
    bounded_mul_29_30_inProd59 (by omega) (by omega)
  have hmul_eq : BitVec.ofInt 64 a * BitVec.ofInt 64 b = BitVec.ofInt 64 (a * b) := by
    rw [BitVec.ofInt_mul]
  have hnn : 0 ≤ a * b := Int.mul_nonneg ha.1 hb.1
  have hle : a * b ≤ SMALL60_MAX := by
    have h60 := inProd59_implies_inSmall60 hprod
    exact h60.2
  have hq60 : q ≤ SMALL60_MAX := by unfold SMALL60_MAX; omega
  have ⟨hsrem, _, _⟩ := bv64_nonneg_srem_eq_emod hnn hle hq0 hq60
  rw [hmul_eq]
  exact ⟨hprod, hsrem⟩

/-! ============================================================================
    Part 3: Montgomery Modular Reduction & Multiplication Within `|a * b| < 2^59`
    ============================================================================ -/

/-- Parameters for unboxed 60-bit Montgomery reduction with odd modulus `q` and radix `R = 2^rBits`.
    `negQInv` satisfies `(q * negQInv + 1) % R = 0` (`negQInv ≡ -q⁻¹ (mod R)`),
    and `q * R ≤ 2^58` ensures every intermediate `t + m * q < 2^59` stays strictly in `inProd59`. -/
structure MontParams where
  q        : Int
  rBits    : Nat
  negQInv  : Int
  hq_pos   : 1 < q
  hq_odd   : q % 2 = 1
  hr_pos   : 0 < rBits
  hr_le    : rBits ≤ 30
  hq_lt_R  : q < (2 : Int) ^ rBits
  hinv_lo  : 0 ≤ negQInv
  hinv_hi  : negQInv < (2 : Int) ^ rBits
  hinv_eq  : (q * negQInv + 1) % ((2 : Int) ^ rBits) = 0
  hqr_cap  : q * ((2 : Int) ^ rBits) ≤ MONT58_LIMIT

/-- Radix `R = 2^p.rBits`. -/
def MontParams.R (p : MontParams) : Int := (2 : Int) ^ p.rBits

/-- Bitmask `R - 1 = 2^p.rBits - 1`. -/
def MontParams.mask (p : MontParams) : Int := p.R - 1

theorem MontParams.R_pos (p : MontParams) : 0 < p.R := by
  unfold MontParams.R
  have h : 0 < (2 : Nat) ^ p.rBits := Nat.two_pow_pos p.rBits
  have hc : ((2 : Int) ^ p.rBits) = ((2 ^ p.rBits : Nat) : Int) := by norm_cast
  omega

theorem MontParams.R_le_pow30 (p : MontParams) : p.R ≤ 1073741824 := by
  unfold MontParams.R
  have h : (2 : Nat) ^ p.rBits ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) p.hr_le
  have hc : ((2 : Int) ^ p.rBits) = ((2 ^ p.rBits : Nat) : Int) := by norm_cast
  omega

/-- Mathematical Montgomery quotient digit `m = ((t % R) * negQInv) % R`. -/
def montM (p : MontParams) (t : Int) : Int :=
  ((t % p.R) * p.negQInv) % p.R

/-- Mathematical unreduced Montgomery quotient `u = (t + m * q) / R`. -/
def montU (p : MontParams) (t : Int) : Int :=
  (t + montM p t * p.q) / p.R

/-- Mathematical Montgomery reduction `REDC(t) ∈ [0, q - 1]`. -/
def montRedc (p : MontParams) (t : Int) : Int :=
  let u := montU p t
  if u ≥ p.q then u - p.q else u

/-- Mathematical Montgomery multiplication `montMul(a, b) = REDC(a * b)`. -/
def montMul (p : MontParams) (a b : Int) : Int :=
  montRedc p (a * b)

/-- Divisibility: `R ∣ (t + m * q)`. -/
theorem montRedc_divisible (p : MontParams) (t : Int) :
    (t + montM p t * p.q) % p.R = 0 := by
  unfold montM
  have hRpos : 0 < p.R := p.R_pos
  have hstep1 : (t + (((t % p.R) * p.negQInv) % p.R) * p.q) % p.R =
      (t % p.R + ((t % p.R) * p.negQInv) * p.q) % p.R := by
    rw [Int.add_emod, Int.mul_emod, Int.emod_emod, ← Int.mul_emod, ← Int.add_emod]
    conv => rhs; rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
  rw [hstep1]
  have hfactor : t % p.R + (t % p.R) * p.negQInv * p.q = (t % p.R) * (p.q * p.negQInv + 1) := by
    rw [Int.mul_add, Int.mul_one, Int.add_comm, Int.mul_assoc, Int.mul_comm p.negQInv p.q]
  rw [hfactor, Int.mul_emod]
  have hinv : (p.q * p.negQInv + 1) % p.R = 0 := p.hinv_eq
  rw [hinv, Int.mul_zero, Int.zero_emod]

/-- Exact Montgomery congruence: `(montRedc p t * R) % q = t % q`. -/
theorem montRedc_congruent (p : MontParams) (t : Int) :
    (montRedc p t * p.R) % p.q = t % p.q := by
  have hdiv : (t + montM p t * p.q) % p.R = 0 := montRedc_divisible p t
  have hu_mul : montU p t * p.R = t + montM p t * p.q := by
    unfold montU
    have hed := Int.mul_ediv_add_emod (t + montM p t * p.q) p.R
    rw [hdiv, Int.add_zero, Int.mul_comm] at hed
    exact hed
  unfold montRedc
  dsimp only
  split
  · have hsub : (montU p t - p.q) * p.R = t + (montM p t - p.R) * p.q := by
      rw [Int.sub_mul, hu_mul, Int.sub_mul, Int.mul_comm p.R p.q]
      omega
    rw [hsub, Int.add_mul_emod_self_right]
  · rw [hu_mul, Int.add_mul_emod_self_right]

/-- Range preservation: for `0 ≤ t < q * R`, `0 ≤ montRedc p t < q` and `inProd59 (montRedc p t)`. -/
theorem montRedc_bounds (p : MontParams) {t : Int}
    (ht0 : 0 ≤ t) (hthi : t < p.q * p.R) :
    0 ≤ montRedc p t ∧ montRedc p t < p.q ∧ inProd59 (montRedc p t) := by
  have hRpos : 0 < p.R := p.R_pos
  have hm0 : 0 ≤ montM p t := Int.emod_nonneg _ (by omega)
  have hmlt : montM p t < p.R := Int.emod_lt_of_pos _ hRpos
  have hdiv : (t + montM p t * p.q) % p.R = 0 := montRedc_divisible p t
  have hu_mul : montU p t * p.R = t + montM p t * p.q := by
    unfold montU
    have hed := Int.mul_ediv_add_emod (t + montM p t * p.q) p.R
    rw [hdiv, Int.add_zero, Int.mul_comm] at hed
    exact hed
  have hmq_nn : 0 ≤ montM p t * p.q := Int.mul_nonneg hm0 (by have := p.hq_pos; omega)
  have hmq_lt : montM p t * p.q ≤ (p.R - 1) * p.q := by
    have hq_nn : 0 ≤ p.q := by have := p.hq_pos; omega
    exact Int.mul_le_mul_of_nonneg_right (by omega) hq_nn
  have hsum_lt : t + montM p t * p.q < (2 * p.q) * p.R := by
    have h1 : (p.R - 1) * p.q = p.q * p.R - p.q := by
      rw [Int.sub_mul, Int.one_mul, Int.mul_comm]
    have h2 : (2 * p.q) * p.R = 2 * (p.q * p.R) := Int.mul_assoc 2 p.q p.R
    have hqp := p.hq_pos
    omega
  have hu0 : 0 ≤ montU p t := by
    have hsum_nn : 0 ≤ t + montM p t * p.q := by omega
    exact Int.ediv_nonneg hsum_nn (by omega)
  have hult : montU p t < 2 * p.q := by
    by_cases h : montU p t < 2 * p.q
    · exact h
    · have hge : 2 * p.q ≤ montU p t := by omega
      have hmul_le : (2 * p.q) * p.R ≤ montU p t * p.R :=
        Int.mul_le_mul_of_nonneg_right hge (by omega)
      omega
  have hq_lt_prod59 : p.q < PROD59_LIMIT := by
    have hcap : p.q * p.R ≤ MONT58_LIMIT := p.hqr_cap
    have hRge2 : 2 ≤ p.R := by
      unfold MontParams.R
      have h1 : (2 : Nat) ^ 1 ≤ 2 ^ p.rBits := Nat.pow_le_pow_right (by omega) p.hr_pos
      have hc : ((2 : Int) ^ p.rBits) = ((2 ^ p.rBits : Nat) : Int) := by norm_cast
      omega
    have hq_le_qr : p.q ≤ p.q * p.R := by
      have hq_nn : 0 ≤ p.q := by have := p.hq_pos; omega
      have := Int.mul_le_mul_of_nonneg_left (show (1 : Int) ≤ p.R by omega) hq_nn
      omega
    unfold MONT58_LIMIT PROD59_LIMIT at *
    omega
  unfold montRedc
  dsimp only
  split
  · refine ⟨by omega, by omega, ?_⟩
    unfold inProd59 PROD59_LIMIT at *; omega
  · refine ⟨by omega, by omega, ?_⟩
    unfold inProd59 PROD59_LIMIT at *; omega

/-- Intermediate overflow-freedom: for `0 ≤ t < q * R`, EVERY intermediate value in
    Montgomery reduction (`t`, `t % R`, `(t % R) * negQInv`, `m`, `m * q`, `t + m * q`, `u`)
    stays strictly inside `inProd59` (except `(t % R) * negQInv` which fits in `[0, (R-1)^2] ⊆ inSmall60`). -/
theorem montRedc_intermediates_inSmall60 (p : MontParams) {t : Int}
    (ht0 : 0 ≤ t) (hthi : t < p.q * p.R) :
    inProd59 t ∧
    inProd59 (t % p.R) ∧
    inSmall60 ((t % p.R) * p.negQInv) ∧
    inProd59 (montM p t) ∧
    inProd59 (montM p t * p.q) ∧
    inProd59 (t + montM p t * p.q) ∧
    inProd59 (montU p t) := by
  have hRpos : 0 < p.R := p.R_pos
  have hR30 : p.R ≤ 1073741824 := p.R_le_pow30
  have hcap : p.q * p.R ≤ MONT58_LIMIT := p.hqr_cap
  have hq_pos := p.hq_pos
  have ht_59 : inProd59 t := by
    unfold inProd59 PROD59_LIMIT MONT58_LIMIT at *; omega
  have htr0 : 0 ≤ t % p.R := Int.emod_nonneg t (by omega)
  have htr_lt : t % p.R < p.R := Int.emod_lt_of_pos t hRpos
  have htr_59 : inProd59 (t % p.R) := by
    unfold inProd59 PROD59_LIMIT at *; omega
  have hmul_inv_60 : inSmall60 ((t % p.R) * p.negQInv) := by
    have hnn : 0 ≤ (t % p.R) * p.negQInv := Int.mul_nonneg htr0 p.hinv_lo
    have hle1 : (t % p.R) * p.negQInv ≤ (p.R - 1) * (p.R - 1) := by
      have ha : t % p.R ≤ p.R - 1 := by omega
      have hb : p.negQInv ≤ p.R - 1 := by have := p.hinv_hi; unfold MontParams.R; omega
      exact Int.mul_le_mul ha hb p.hinv_lo (by omega)
    have hle2 : (p.R - 1) * (p.R - 1) ≤ 1073741823 * 1073741823 :=
      Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
    have hnum : (1073741823 : Int) * 1073741823 ≤ SMALL60_MAX := by decide
    unfold inSmall60 SMALL60_MIN SMALL60_MAX at *
    omega
  have hm0 : 0 ≤ montM p t := Int.emod_nonneg _ (by omega)
  have hmlt : montM p t < p.R := Int.emod_lt_of_pos _ hRpos
  have hm_59 : inProd59 (montM p t) := by
    unfold inProd59 PROD59_LIMIT at *; omega
  have hmq0 : 0 ≤ montM p t * p.q := Int.mul_nonneg hm0 (by omega)
  have hmq_lt : montM p t * p.q < p.q * p.R := by
    have h1 := Int.mul_lt_mul_of_pos_right hmlt (by omega : 0 < p.q)
    rw [Int.mul_comm p.R p.q] at h1
    exact h1
  have hmq_59 : inProd59 (montM p t * p.q) := by
    unfold inProd59 PROD59_LIMIT MONT58_LIMIT at *; omega
  have hsum_59 : inProd59 (t + montM p t * p.q) := by
    unfold inProd59 PROD59_LIMIT MONT58_LIMIT at *; omega
  have hu_nn : 0 ≤ montU p t := Int.ediv_nonneg (by omega) (by omega)
  have hu_le : montU p t ≤ t + montM p t * p.q := by
    unfold montU
    exact Int.ediv_le_self p.R (by omega)
  have hu_59 : inProd59 (montU p t) := by
    unfold inProd59 PROD59_LIMIT MONT58_LIMIT at *; omega
  exact ⟨ht_59, htr_59, hmul_inv_60, hm_59, hmq_59, hsum_59, hu_59⟩

/-- Unboxed 64-bit `BitVec 64` Montgomery reduction (bitwise `& mask`, `mul`, `add`, `ushr`, `sub`). -/
def bv64MontRedc (p : MontParams) (tw : Word64) : Word64 :=
  let maskW := BitVec.ofInt 64 p.mask
  let qW    := BitVec.ofInt 64 p.q
  let invW  := BitVec.ofInt 64 p.negQInv
  let mW    := ((tw &&& maskW) * invW) &&& maskW
  let sumW  := tw + mW * qW
  let uW    := sumW >>> p.rBits
  if uW.toInt ≥ p.q then uW - qW else uW

/-- Bit-exact equivalence between unboxed `bv64MontRedc` and arbitrary-precision `montRedc`
    for all `0 ≤ t < q * R`, plus non-BigInt guarantee. -/
theorem bv64MontRedc_exact (p : MontParams) {t : Int}
    (ht0 : 0 ≤ t) (hthi : t < p.q * p.R) :
    (bv64MontRedc p (BitVec.ofInt 64 t)).toInt = montRedc p t ∧
    isNonBiWord (bv64MontRedc p (BitVec.ofInt 64 t)) := by
  have ⟨ht59, htr59, hmulInv60, hm59, hmq59, hsum59, hu59⟩ :=
    montRedc_intermediates_inSmall60 p ht0 hthi
  have hRpos : 0 < p.R := p.R_pos
  have hR30 : p.R ≤ 1073741824 := p.R_le_pow30
  have hmask_def : p.mask = (2 : Int) ^ p.rBits - 1 := rfl
  have ht_i64 : t ≤ I64_MAX := (inProd59_implies_fitsI64 ht59).2
  have hr60 : p.rBits ≤ 60 := by have := p.hr_le; omega
  -- Step 1: `tw &&& maskW = ofInt (t % R)`
  have htr_bv :
      (BitVec.ofInt 64 t &&& BitVec.ofInt 64 p.mask) = BitVec.ofInt 64 (t % p.R) := by
    have hti := bv64_and_pow2_mask_eq_emod ht0 ht_i64 hr60
    rw [← hmask_def] at hti
    have hrec : BitVec.ofInt 64 (BitVec.ofInt 64 t &&& BitVec.ofInt 64 p.mask).toInt =
        BitVec.ofInt 64 t &&& BitVec.ofInt 64 p.mask := BitVec.ofInt_toInt
    rw [← hrec, hti]
    rfl
  -- Step 2: `mW = ofInt (montM p t)`
  have hmulInv_nn : 0 ≤ (t % p.R) * p.negQInv :=
    Int.mul_nonneg (Int.emod_nonneg t (by omega)) p.hinv_lo
  have hmulInv_i64 : (t % p.R) * p.negQInv ≤ I64_MAX :=
    (inSmall60_implies_fitsI64 hmulInv60).2
  have hm_bv :
      (((BitVec.ofInt 64 t &&& BitVec.ofInt 64 p.mask) * BitVec.ofInt 64 p.negQInv) &&&
        BitVec.ofInt 64 p.mask) = BitVec.ofInt 64 (montM p t) := by
    rw [htr_bv, ← BitVec.ofInt_mul]
    have hti := bv64_and_pow2_mask_eq_emod hmulInv_nn hmulInv_i64 hr60
    rw [← hmask_def] at hti
    have hrec :
        BitVec.ofInt 64
          (BitVec.ofInt 64 ((t % p.R) * p.negQInv) &&& BitVec.ofInt 64 p.mask).toInt =
        BitVec.ofInt 64 ((t % p.R) * p.negQInv) &&& BitVec.ofInt 64 p.mask :=
      BitVec.ofInt_toInt
    rw [← hrec, hti]
    rfl
  -- Step 3: `sumW = ofInt (t + m * q)`
  have hsum_bv :
      BitVec.ofInt 64 t +
        ((((BitVec.ofInt 64 t &&& BitVec.ofInt 64 p.mask) * BitVec.ofInt 64 p.negQInv) &&&
          BitVec.ofInt 64 p.mask) * BitVec.ofInt 64 p.q) =
      BitVec.ofInt 64 (t + montM p t * p.q) := by
    rw [hm_bv, ← BitVec.ofInt_mul, ← BitVec.ofInt_add]
  -- Step 4: `uW = sumW >>> rBits = ofInt (montU p t)`
  have hsum_nn : 0 ≤ t + montM p t * p.q := by
    have hm0 : 0 ≤ montM p t := Int.emod_nonneg _ (by omega)
    have hq0 : 0 ≤ p.q := by have := p.hq_pos; omega
    have := Int.mul_nonneg hm0 hq0
    omega
  have hsum_fit : fitsI64 (t + montM p t * p.q) := inProd59_implies_fitsI64 hsum59
  have hu_bv :
      (BitVec.ofInt 64 (t + montM p t * p.q) >>> p.rBits) = BitVec.ofInt 64 (montU p t) := by
    have hsum_nat : (BitVec.ofInt 64 (t + montM p t * p.q)).toNat = (t + montM p t * p.q).toNat := by
      have hti := bv64_ofInt_toInt_eq_of_fitsI64 hsum_fit
      have hcond := BitVec.toInt_eq_toNat_cond (BitVec.ofInt 64 (t + montM p t * p.q))
      unfold inProd59 PROD59_LIMIT at hsum59
      split at hcond <;> omega
    have hu_nn : 0 ≤ montU p t := Int.ediv_nonneg hsum_nn (by omega)
    have hu_fit : fitsI64 (montU p t) := inProd59_implies_fitsI64 hu59
    have hu_nat : (BitVec.ofInt 64 (montU p t)).toNat = (montU p t).toNat := by
      have hti := bv64_ofInt_toInt_eq_of_fitsI64 hu_fit
      have hcond := BitVec.toInt_eq_toNat_cond (BitVec.ofInt 64 (montU p t))
      unfold inProd59 PROD59_LIMIT at hu59
      split at hcond <;> omega
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, hsum_nat, hu_nat, Nat.shiftRight_eq_div_pow]
    unfold montU MontParams.R
    have hpow : ((2 : Int) ^ p.rBits) = ((2 ^ p.rBits : Nat) : Int) := by norm_cast
    rw [hpow]
    have hcast : ((t + montM p t * p.q).toNat : Int) = t + montM p t * p.q :=
      Int.toNat_of_nonneg hsum_nn
    rw [← hcast]
    rw [← Int.natCast_ediv]
    exact (Int.toNat_natCast ((t + montM p t * p.q).toNat / 2 ^ p.rBits)).symm
  -- Step 5: conditional subtraction
  have hu_toInt : (BitVec.ofInt 64 (montU p t)).toInt = montU p t :=
    bv64_ofInt_toInt_eq_of_fitsI64 (inProd59_implies_fitsI64 hu59)
  have ⟨hres0, hreslt, hres59⟩ := montRedc_bounds p ht0 hthi
  have hres_bv : bv64MontRedc p (BitVec.ofInt 64 t) = BitVec.ofInt 64 (montRedc p t) := by
    unfold bv64MontRedc montRedc
    dsimp only
    rw [hsum_bv, hu_bv, hu_toInt]
    split
    · rw [← bv64_ofInt_sub]
    · rfl
  rw [hres_bv]
  exact ⟨bv64_ofInt_toInt_eq_of_fitsI64 (inProd59_implies_fitsI64 hres59),
         inSmall60_disjoint_bigint_tag (inProd59_implies_inSmall60 hres59)⟩

/-- End-to-end unboxed Montgomery multiplication soundness:
    for `0 ≤ a < q` and `0 ≤ b < q`, `a * b < q * R ≤ 2^58 < 2^59`, so
    `bv64MontRedc p (aW * bW)` computes `montMul p a b ∈ [0, q - 1]` bit-exactly
    and satisfies `(montMul p a b * R) % q = (a * b) % q`. -/
theorem bv64MontMul_sound (p : MontParams) {a b : Int}
    (ha : 0 ≤ a ∧ a < p.q) (hb : 0 ≤ b ∧ b < p.q) :
    inProd59 (a * b) ∧
    (bv64MontRedc p (BitVec.ofInt 64 a * BitVec.ofInt 64 b)).toInt = montMul p a b ∧
    0 ≤ montMul p a b ∧ montMul p a b < p.q ∧
    (montMul p a b * p.R) % p.q = (a * b) % p.q ∧
    isNonBiWord (bv64MontRedc p (BitVec.ofInt 64 a * BitVec.ofInt 64 b)) := by
  have hq_lt_R : p.q < p.R := p.hq_lt_R
  have hq_pos : 0 < p.q := by have := p.hq_pos; omega
  have hab0 : 0 ≤ a * b := Int.mul_nonneg ha.1 hb.1
  have hab_lt_qR : a * b < p.q * p.R := by
    have h1 : a * b ≤ (p.q - 1) * (p.q - 1) :=
      Int.mul_le_mul (by omega) (by omega) hb.1 (by omega)
    have h2 : (p.q - 1) * (p.q - 1) < p.q * p.q := by
      have : (p.q - 1) * (p.q - 1) = p.q * p.q - 2 * p.q + 1 := by
        rw [Int.sub_mul, Int.mul_sub, Int.one_mul, Int.mul_one]
        omega
      omega
    have h3 : p.q * p.q < p.q * p.R := Int.mul_lt_mul_of_pos_left hq_lt_R hq_pos
    omega
  have hab59 : inProd59 (a * b) := by
    have hcap : p.q * p.R ≤ MONT58_LIMIT := p.hqr_cap
    unfold inProd59 PROD59_LIMIT MONT58_LIMIT at *; omega
  have hmul_bv : BitVec.ofInt 64 a * BitVec.ofInt 64 b = BitVec.ofInt 64 (a * b) := by
    rw [BitVec.ofInt_mul]
  rw [hmul_bv]
  have ⟨heq, hnb⟩ := bv64MontRedc_exact p hab0 hab_lt_qR
  have ⟨hr0, hrlt, _⟩ := montRedc_bounds p hab0 hab_lt_qR
  have hcong := montRedc_congruent p (a * b)
  exact ⟨hab59, heq, hr0, hrlt, hcong, hnb⟩

/-! ============================================================================
    Part 4: Mechanized Operational Semantics, Reference-Counted BigInt Heap
            (`s1_int_dup` / `s1_int_drop`), Abstract Range Domain, & Unboxed Pass
    ============================================================================ -/

/-- SSA virtual register identifier. -/
abbrev Reg := Nat

/-- Concrete runtime integer representation:
    either an unboxed 64-bit word (`.small w`) or a heap-allocated BigInt handle (`.bigint hid`). -/
inductive RtVal where
  | small  (w : Word64) : RtVal
  | bigint (hid : Nat)  : RtVal
  deriving DecidableEq, Repr

/-- Reference-counted BigInt heap mapping handle IDs to `(exactValue, refCount)`. -/
abbrev BiHeap := Nat → Option (Int × Nat)

/-- Mutable runtime heap state for BigInt objects. -/
structure HeapState where
  heap   : BiHeap
  nextId : Nat

/-- Empty BigInt heap. -/
def HeapState.empty : HeapState :=
  { heap := fun _ => none, nextId := 0 }

/-- Register environment mapping virtual registers to concrete runtime values. -/
abbrev RegEnv := Reg → RtVal

/-- Idealized mathematical integer environment (arbitrary-precision `Int`). -/
abbrev MathEnv := Reg → Int

/-- Functional register update. -/
def updReg (env : RegEnv) (r : Reg) (v : RtVal) : RegEnv :=
  fun x => if x == r then v else env x

/-- Functional mathematical environment update. -/
def updMath (menv : MathEnv) (r : Reg) (z : Int) : MathEnv :=
  fun x => if x == r then z else menv x

/-- Functional heap update. -/
def updHeap (h : BiHeap) (hid : Nat) (entry : Option (Int × Nat)) : BiHeap :=
  fun k => if k == hid then entry else h k

/-- Denotation of a concrete `RtVal` in arbitrary-precision `Int`. -/
def valToInt (h : BiHeap) : RtVal → Option Int
  | .small w    => some w.toInt
  | .bigint hid => (h hid).map Prod.fst

/-- Checked runtime integer materialization: stays unboxed `.small` whenever `inSmall60 z`,
    otherwise allocates a fresh BigInt heap handle with `refCount = 1`. -/
def mkCheckedInt (st : HeapState) (z : Int) : RtVal × HeapState :=
  if SMALL60_MIN ≤ z ∧ z ≤ SMALL60_MAX then
    (.small (BitVec.ofInt 64 z), st)
  else
    let hid := st.nextId
    (.bigint hid, { heap := updHeap st.heap hid (some (z, 1)), nextId := hid + 1 })

/-- Runtime semantics of `s1_int_dup(v)`:
    no-op on `.small` (unboxed 60-bit word); increments refcount on `.bigint`. -/
def execIntDup (st : HeapState) : RtVal → HeapState
  | .small _    => st
  | .bigint hid =>
    match st.heap hid with
    | some (z, rc) => { st with heap := updHeap st.heap hid (some (z, rc + 1)) }
    | none         => st

/-- Runtime semantics of `s1_int_drop(v)`:
    no-op on `.small` (unboxed 60-bit word); decrements refcount on `.bigint` (freeing at 0). -/
def execIntDrop (st : HeapState) : RtVal → HeapState
  | .small _    => st
  | .bigint hid =>
    match st.heap hid with
    | some (z, rc) =>
      if rc ≤ 1 then { st with heap := updHeap st.heap hid none }
      else { st with heap := updHeap st.heap hid (some (z, rc - 1)) }
    | none         => st

/-- Structured Low-ZIR instructions for checked/unchecked integer arithmetic,
    bitmask narrowing, modular reduction, Montgomery multiplication, and BigInt RC guards. -/
inductive IrInstr where
  | constI64 (dst : Reg) (c : Int) : IrInstr
  | add      (dst a b : Reg) (checked : Bool) : IrInstr
  | sub      (dst a b : Reg) (checked : Bool) : IrInstr
  | mul      (dst a b : Reg) (checked : Bool) : IrInstr
  | andMask  (dst a : Reg) (mask : Int) (checked : Bool) : IrInstr
  | modPos   (dst a : Reg) (q : Int) (checked : Bool) : IrInstr
  | montMul  (dst a b : Reg) (p : MontParams) (checked : Bool) : IrInstr
  | intDup   (r : Reg) : IrInstr
  | intDrop  (r : Reg) : IrInstr

/-- Function wrapper carrying `@cryptosafe` annotation. -/
structure IrFn where
  body       : List IrInstr
  retReg     : Reg
  cryptosafe : Bool

/-- Read raw `Word64` from an `RtVal` (used by unchecked fast-path instructions). -/
def rtValWord : RtVal → Word64
  | .small w  => w
  | .bigint _ => 0#64

/-- Concrete single-instruction operational semantics. -/
def evalInstr (ins : IrInstr) (env : RegEnv) (st : HeapState) : Option (RegEnv × HeapState) :=
  match ins with
  | .constI64 dst c =>
    let (v, st') := mkCheckedInt st c
    some (updReg env dst v, st')
  | .add dst a b checked =>
    if checked then
      match valToInt st.heap (env a), valToInt st.heap (env b) with
      | some za, some zb =>
        let (v, st') := mkCheckedInt st (za + zb)
        some (updReg env dst v, st')
      | _, _ => none
    else
      some (updReg env dst (.small (rtValWord (env a) + rtValWord (env b))), st)
  | .sub dst a b checked =>
    if checked then
      match valToInt st.heap (env a), valToInt st.heap (env b) with
      | some za, some zb =>
        let (v, st') := mkCheckedInt st (za - zb)
        some (updReg env dst v, st')
      | _, _ => none
    else
      some (updReg env dst (.small (rtValWord (env a) - rtValWord (env b))), st)
  | .mul dst a b checked =>
    if checked then
      match valToInt st.heap (env a), valToInt st.heap (env b) with
      | some za, some zb =>
        let (v, st') := mkCheckedInt st (za * zb)
        some (updReg env dst v, st')
      | _, _ => none
    else
      some (updReg env dst (.small (rtValWord (env a) * rtValWord (env b))), st)
  | .andMask dst a mask checked =>
    if checked then
      match valToInt st.heap (env a) with
      | some za =>
        let w := BitVec.ofInt 64 za &&& BitVec.ofInt 64 mask
        let (v, st') := mkCheckedInt st w.toInt
        some (updReg env dst v, st')
      | none => none
    else
      some (updReg env dst (.small (rtValWord (env a) &&& BitVec.ofInt 64 mask)), st)
  | .modPos dst a q checked =>
    if q ≤ 0 then none
    else if checked then
      match valToInt st.heap (env a) with
      | some za =>
        let (v, st') := mkCheckedInt st (za % q)
        some (updReg env dst v, st')
      | none => none
    else
      some (updReg env dst (.small (BitVec.srem (rtValWord (env a)) (BitVec.ofInt 64 q))), st)
  | .montMul dst a b p checked =>
    if checked then
      match valToInt st.heap (env a), valToInt st.heap (env b) with
      | some za, some zb =>
        let (v, st') := mkCheckedInt st (montMul p za zb)
        some (updReg env dst v, st')
      | _, _ => none
    else
      let prodW := rtValWord (env a) * rtValWord (env b)
      some (updReg env dst (.small (bv64MontRedc p prodW)), st)
  | .intDup r =>
    some (env, execIntDup st (env r))
  | .intDrop r =>
    some (env, execIntDrop st (env r))

/-- Concrete multi-instruction operational semantics. -/
def evalProg : List IrInstr → RegEnv → HeapState → Option (RegEnv × HeapState)
  | [], env, st => some (env, st)
  | ins :: rest, env, st =>
    match evalInstr ins env st with
    | some (env', st') => evalProg rest env' st'
    | none             => none

/-- Whole-function concrete evaluation returning `(returnValue, finalHeap)`. -/
def evalFn (fn : IrFn) (env : RegEnv) (st : HeapState) : Option (RtVal × HeapState) :=
  match evalProg fn.body env st with
  | some (env', st') => some (env' fn.retReg, st')
  | none             => none

/-- Idealized arbitrary-precision mathematical `Int` semantics (no boxing, no heap, no RC). -/
def evalInstrMath (ins : IrInstr) (menv : MathEnv) : Option MathEnv :=
  match ins with
  | .constI64 dst c       => some (updMath menv dst c)
  | .add dst a b _        => some (updMath menv dst (menv a + menv b))
  | .sub dst a b _        => some (updMath menv dst (menv a - menv b))
  | .mul dst a b _        => some (updMath menv dst (menv a * menv b))
  | .andMask dst a mask _ =>
    let w := BitVec.ofInt 64 (menv a) &&& BitVec.ofInt 64 mask
    some (updMath menv dst w.toInt)
  | .modPos dst a q _     =>
    if q ≤ 0 then none else some (updMath menv dst (menv a % q))
  | .montMul dst a b p _  => some (updMath menv dst (montMul p (menv a) (menv b)))
  | .intDup _             => some menv
  | .intDrop _            => some menv

/-- Multi-instruction arbitrary-precision mathematical `Int` semantics. -/
def evalProgMath : List IrInstr → MathEnv → Option MathEnv
  | [], menv => some menv
  | ins :: rest, menv =>
    match evalInstrMath ins menv with
    | some menv' => evalProgMath rest menv'
    | none       => none

/-! ### Abstract Closed-Interval Domain (Within 60-Bit Small-Int Envelope) -/

/-- Abstract integer range: either a proved closed 60-bit small-int interval `[lo, hi]`
    or `.top` (possibly BigInt / unbounded). -/
inductive AbsRange where
  | interval (lo hi : Int) : AbsRange
  | top : AbsRange
  deriving DecidableEq, Repr

/-- Abstract register environment. -/
abbrev AbsEnv := Reg → AbsRange

/-- Functional update on `AbsEnv`. -/
def updAbs (aenv : AbsEnv) (r : Reg) (ar : AbsRange) : AbsEnv :=
  fun x => if x == r then ar else aenv x

/-- Decidable check: `[lo, hi]` is a valid non-empty closed interval inside `inSmall60`. -/
def validSmall60Interval (lo hi : Int) : Bool :=
  decide (lo ≤ hi ∧ SMALL60_MIN ≤ lo ∧ hi ≤ SMALL60_MAX)

/-- Decidable check: `[lo, hi]` lies strictly inside `inProd59`. -/
def validProd59Interval (lo hi : Int) : Bool :=
  decide (lo ≤ hi ∧ -PROD59_LIMIT < lo ∧ hi < PROD59_LIMIT)

/-- Exact interval endpoints for `a * b` given `a ∈ [l1, h1]` and `b ∈ [l2, h2]`. -/
def mulIntervalBounds (l1 h1 l2 h2 : Int) : Int × Int :=
  let p1 := l1 * l2
  let p2 := l1 * h2
  let p3 := h1 * l2
  let p4 := h1 * h2
  let lo := min (min p1 p2) (min p3 p4)
  let hi := max (max p1 p2) (max p3 p4)
  (lo, hi)

/-- Soundness relation between a concrete runtime environment and an abstract range environment:
    every register classified as `.interval lo hi` MUST hold an unboxed `.small w` with
    `lo ≤ w.toInt ≤ hi`, `inSmall60 w.toInt`, and `isNonBiWord w` (never `.bigint`!). -/
def EnvSat (env : RegEnv) (aenv : AbsEnv) : Prop :=
  ∀ r lo hi, aenv r = .interval lo hi →
    ∃ w : Word64,
      env r = .small w ∧
      lo ≤ w.toInt ∧ w.toInt ≤ hi ∧
      inSmall60 w.toInt ∧
      isNonBiWord w

/-- Exact agreement between concrete runtime state `(env, h)` and idealized `MathEnv`. -/
def MathAgree (env : RegEnv) (h : BiHeap) (menv : MathEnv) : Prop :=
  ∀ r, valToInt h (env r) = some (menv r)

/-- Abstract transfer function for a single instruction. -/
def transferInstr (aenv : AbsEnv) (ins : IrInstr) : AbsEnv :=
  match ins with
  | .constI64 dst c =>
    if validSmall60Interval c c then updAbs aenv dst (.interval c c)
    else updAbs aenv dst .top
  | .add dst a b _ =>
    match aenv a, aenv b with
    | .interval l1 h1, .interval l2 h2 =>
      if validSmall60Interval (l1 + l2) (h1 + h2) then
        updAbs aenv dst (.interval (l1 + l2) (h1 + h2))
      else updAbs aenv dst .top
    | _, _ => updAbs aenv dst .top
  | .sub dst a b _ =>
    match aenv a, aenv b with
    | .interval l1 h1, .interval l2 h2 =>
      if validSmall60Interval (l1 - h2) (h1 - l2) then
        updAbs aenv dst (.interval (l1 - h2) (h1 - l2))
      else updAbs aenv dst .top
    | _, _ => updAbs aenv dst .top
  | .mul dst a b _ =>
    match aenv a, aenv b with
    | .interval l1 h1, .interval l2 h2 =>
      let (lo, hi) := mulIntervalBounds l1 h1 l2 h2
      if validProd59Interval lo hi then
        updAbs aenv dst (.interval lo hi)
      else updAbs aenv dst .top
    | _, _ => updAbs aenv dst .top
  | .andMask dst _ mask _ =>
    if validSmall60Interval 0 mask then
      updAbs aenv dst (.interval 0 mask)
    else updAbs aenv dst .top
  | .modPos dst a q checked =>
    if checked then
      if decide (0 < q ∧ q ≤ SMALL60_LIMIT) then
        updAbs aenv dst (.interval 0 (q - 1))
      else updAbs aenv dst .top
    else
      match aenv a with
      | .interval l1 h1 =>
        if decide (0 ≤ l1 ∧ h1 ≤ SMALL60_MAX ∧ 0 < q ∧ q ≤ SMALL60_MAX) then
          updAbs aenv dst (.interval 0 (q - 1))
        else updAbs aenv dst .top
      | .top => updAbs aenv dst .top
  | .montMul dst a b p _ =>
    match aenv a, aenv b with
    | .interval l1 h1, .interval l2 h2 =>
      if decide (0 ≤ l1 ∧ h1 < p.q ∧ 0 ≤ l2 ∧ h2 < p.q) then
        updAbs aenv dst (.interval 0 (p.q - 1))
      else updAbs aenv dst .top
    | _, _ => updAbs aenv dst .top
  | .intDup _  => aenv
  | .intDrop _ => aenv

/-- Single-instruction unboxed lowering & `s1_int_dup`/`s1_int_drop` elision rewrite. -/
def optInstr (aenv : AbsEnv) (ins : IrInstr) : List IrInstr :=
  match ins with
  | .constI64 dst c => [.constI64 dst c]
  | .add dst a b true =>
    match aenv a, aenv b with
    | .interval l1 h1, .interval l2 h2 =>
      if validSmall60Interval (l1 + l2) (h1 + h2) then [.add dst a b false]
      else [.add dst a b true]
    | _, _ => [.add dst a b true]
  | .sub dst a b true =>
    match aenv a, aenv b with
    | .interval l1 h1, .interval l2 h2 =>
      if validSmall60Interval (l1 - h2) (h1 - l2) then [.sub dst a b false]
      else [.sub dst a b true]
    | _, _ => [.sub dst a b true]
  | .mul dst a b true =>
    match aenv a, aenv b with
    | .interval l1 h1, .interval l2 h2 =>
      let (lo, hi) := mulIntervalBounds l1 h1 l2 h2
      if validProd59Interval lo hi then [.mul dst a b false]
      else [.mul dst a b true]
    | _, _ => [.mul dst a b true]
  | .andMask dst a mask true =>
    match aenv a with
    | .interval _ _ =>
      if validSmall60Interval 0 mask then [.andMask dst a mask false]
      else [.andMask dst a mask true]
    | .top => [.andMask dst a mask true]
  | .modPos dst a q true =>
    match aenv a with
    | .interval l1 h1 =>
      if decide (0 ≤ l1 ∧ h1 ≤ SMALL60_MAX ∧ 0 < q ∧ q ≤ SMALL60_MAX) then
        [.modPos dst a q false]
      else [.modPos dst a q true]
    | .top => [.modPos dst a q true]
  | .montMul dst a b p true =>
    match aenv a, aenv b with
    | .interval l1 h1, .interval l2 h2 =>
      if decide (0 ≤ l1 ∧ h1 < p.q ∧ 0 ≤ l2 ∧ h2 < p.q) then
        [.montMul dst a b p false]
      else [.montMul dst a b p true]
    | _, _ => [.montMul dst a b p true]
  | .intDup r =>
    match aenv r with
    | .interval _ _ => []   -- Sound elision of `s1_int_dup` on proved unboxed 60-bit small-int!
    | .top          => [.intDup r]
  | .intDrop r =>
    match aenv r with
    | .interval _ _ => []   -- Sound elision of `s1_int_drop` on proved unboxed 60-bit small-int!
    | .top          => [.intDrop r]
  | other => [other]

/-- Program-level forward optimization pass threading abstract ranges. -/
def optProg (aenv : AbsEnv) : List IrInstr → List IrInstr
  | []          => []
  | ins :: rest => optInstr aenv ins ++ optProg (transferInstr aenv ins) rest

/-- Whole-function optimization pass respecting `@cryptosafe` verbatim. -/
def optFn (aenv : AbsEnv) (fn : IrFn) : IrFn :=
  if fn.cryptosafe then fn
  else { fn with body := optProg aenv fn.body }

/-! ============================================================================
    Part 5: Preservation, Exact Arbitrary-Precision `Int` Equivalence,
            & Sound `s1_int_dup` / `s1_int_drop` Elision Theorems
    ============================================================================ -/

/-- `s1_int_dup` is an exact no-op on any unboxed `.small w`. -/
theorem execIntDup_small (st : HeapState) (w : Word64) :
    execIntDup st (.small w) = st := rfl

/-- `s1_int_drop` is an exact no-op on any unboxed `.small w`. -/
theorem execIntDrop_small (st : HeapState) (w : Word64) :
    execIntDrop st (.small w) = st := rfl

/-- `mkCheckedInt` produces `.small (BitVec.ofInt 64 z)` with zero heap allocation
    whenever `inSmall60 z`. -/
theorem mkCheckedInt_of_inSmall60 (st : HeapState) {z : Int} (h : inSmall60 z) :
    mkCheckedInt st z = (.small (BitVec.ofInt 64 z), st) := by
  unfold mkCheckedInt
  unfold inSmall60 at h
  simp only [h.1, h.2, and_self, ↓reduceIte]

/-- Helper: singleton program evaluation equals single-instruction evaluation. -/
theorem evalProg_singleton (ins : IrInstr) (env : RegEnv) (st : HeapState) :
    evalProg [ins] env st = evalInstr ins env st := by
  simp only [evalProg]
  cases evalInstr ins env st <;> rfl

/-- Helper: `evalProg` distributes over list append. -/
theorem evalProg_append (p1 p2 : List IrInstr) (env : RegEnv) (st : HeapState) :
    evalProg (p1 ++ p2) env st =
      match evalProg p1 env st with
      | some (env', st') => evalProg p2 env' st'
      | none             => none := by
  induction p1 generalizing env st with
  | nil => rfl
  | cons ins rest ih =>
    simp only [List.cons_append, evalProg]
    cases evalInstr ins env st with
    | none => rfl
    | some res => exact ih res.1 res.2

/-- Soundness of `mulIntervalBounds`: for `l1 ≤ x ≤ h1` and `l2 ≤ y ≤ h2`,
    `x * y` lies inside `[lo, hi]` where `(lo, hi) = mulIntervalBounds l1 h1 l2 h2`. -/
theorem mulIntervalBounds_sound {x y l1 h1 l2 h2 : Int}
    (hx : l1 ≤ x ∧ x ≤ h1) (hy : l2 ≤ y ∧ y ≤ h2) :
    let (lo, hi) := mulIntervalBounds l1 h1 l2 h2
    lo ≤ x * y ∧ x * y ≤ hi := by
  dsimp only [mulIntervalBounds]
  have hstep1 : min (x * l2) (x * h2) ≤ x * y ∧ x * y ≤ max (x * l2) (x * h2) := by
    by_cases hx0 : 0 ≤ x
    · have h1 := Int.mul_le_mul_of_nonneg_left hy.1 hx0
      have h2 := Int.mul_le_mul_of_nonneg_left hy.2 hx0
      omega
    · have hxneg : 0 ≤ -x := by omega
      have h1 := Int.mul_le_mul_of_nonneg_left hy.1 hxneg
      have h2 := Int.mul_le_mul_of_nonneg_left hy.2 hxneg
      rw [Int.neg_mul, Int.neg_mul] at h1 h2
      omega
  have hstep2l : min (l1 * l2) (h1 * l2) ≤ x * l2 ∧ x * l2 ≤ max (l1 * l2) (h1 * l2) := by
    by_cases hl0 : 0 ≤ l2
    · have h1 := Int.mul_le_mul_of_nonneg_right hx.1 hl0
      have h2 := Int.mul_le_mul_of_nonneg_right hx.2 hl0
      omega
    · have hlneg : 0 ≤ -l2 := by omega
      have h1 := Int.mul_le_mul_of_nonneg_right hx.1 hlneg
      have h2 := Int.mul_le_mul_of_nonneg_right hx.2 hlneg
      rw [Int.mul_neg, Int.mul_neg] at h1 h2
      omega
  have hstep2h : min (l1 * h2) (h1 * h2) ≤ x * h2 ∧ x * h2 ≤ max (l1 * h2) (h1 * h2) := by
    by_cases hh0 : 0 ≤ h2
    · have h1 := Int.mul_le_mul_of_nonneg_right hx.1 hh0
      have h2 := Int.mul_le_mul_of_nonneg_right hx.2 hh0
      omega
    · have hhneg : 0 ≤ -h2 := by omega
      have h1 := Int.mul_le_mul_of_nonneg_right hx.1 hhneg
      have h2 := Int.mul_le_mul_of_nonneg_right hx.2 hhneg
      rw [Int.mul_neg, Int.mul_neg] at h1 h2
      omega
  omega

/-- Helper: updating a register with `.small w` preserves `EnvSat` when the new interval holds. -/
theorem envSat_upd_interval {env : RegEnv} {aenv : AbsEnv} (hsat : EnvSat env aenv)
    (dst : Reg) (w : Word64) (lo hi : Int)
    (hlo : lo ≤ w.toInt) (hhi : w.toInt ≤ hi)
    (h60 : inSmall60 w.toInt) (hnb : isNonBiWord w) :
    EnvSat (updReg env dst (.small w)) (updAbs aenv dst (.interval lo hi)) := by
  intro r rlo rhi hr
  unfold updAbs at hr
  unfold updReg
  by_cases heq : r = dst
  · subst heq
    simp only [beq_self_eq_true, ite_true] at hr ⊢
    cases hr
    exact ⟨w, rfl, hlo, hhi, h60, hnb⟩
  · have hne : (r == dst) = false := beq_false_of_ne heq
    simp only [hne, Bool.false_eq_true, ite_false] at hr ⊢
    exact hsat r rlo rhi hr

/-- Helper: updating a register to `.top` preserves `EnvSat` for any runtime value. -/
theorem envSat_upd_top {env : RegEnv} {aenv : AbsEnv} (hsat : EnvSat env aenv)
    (dst : Reg) (v : RtVal) :
    EnvSat (updReg env dst v) (updAbs aenv dst .top) := by
  intro r rlo rhi hr
  unfold updAbs at hr
  unfold updReg
  by_cases heq : r = dst
  · subst heq
    simp only [beq_self_eq_true, ite_true] at hr
    cases hr
  · have hne : (r == dst) = false := beq_false_of_ne heq
    simp only [hne, Bool.false_eq_true, ite_false] at hr ⊢
    exact hsat r rlo rhi hr

/-- Core single-instruction soundness theorem:
    if `EnvSat env aenv`, then:
    1. Executing `optInstr aenv ins` produces the EXACT same `(env', st')` (or `none`)
       as executing `ins` (exact bit-for-bit value & heap equivalence!).
    2. Whenever execution succeeds with `(env', st')`, `EnvSat env' (transferInstr aenv ins)` holds. -/
theorem optInstr_sound (aenv : AbsEnv) (ins : IrInstr) (env : RegEnv) (st : HeapState)
    (hsat : EnvSat env aenv) :
    evalProg (optInstr aenv ins) env st = evalInstr ins env st ∧
    (∀ env' st', evalInstr ins env st = some (env', st') →
      EnvSat env' (transferInstr aenv ins)) := by
  cases ins with
  | constI64 dst c =>
    constructor
    · exact evalProg_singleton _ env st
    · intro env' st' hev
      simp only [evalInstr, transferInstr] at hev ⊢
      by_cases h60 : validSmall60Interval c c = true
      · simp only [h60]
        unfold validSmall60Interval at h60
        have hc60 : inSmall60 c := by
          unfold inSmall60; have := of_decide_eq_true h60; omega
        rw [mkCheckedInt_of_inSmall60 st hc60] at hev
        cases hev
        have hti := bv64_ofInt_toInt_eq_of_fitsI64 (inSmall60_implies_fitsI64 hc60)
        exact envSat_upd_interval hsat dst (BitVec.ofInt 64 c) c c
          (by omega) (by omega) (by rw [hti]; exact hc60) (inSmall60_disjoint_bigint_tag hc60)
      · simp only [h60]
        cases hev
        exact envSat_upd_top hsat dst (mkCheckedInt st c).1
  | add dst a b checked =>
    cases checked with
    | false =>
      constructor
      · exact evalProg_singleton _ env st
      · intro env' st' hev
        simp only [evalInstr, Bool.false_eq_true, ite_false] at hev
        cases hev
        simp only [transferInstr]
        cases ha : aenv a with
        | top => dsimp only; exact envSat_upd_top hsat dst _
        | interval l1 h1 =>
          cases hb : aenv b with
          | top => dsimp only; exact envSat_upd_top hsat dst _
          | interval l2 h2 =>
            dsimp only
            by_cases hok : validSmall60Interval (l1 + l2) (h1 + h2) = true
            · simp only [hok, ↓reduceIte]
              have ⟨wa, hwa, hla, hha, _, _⟩ := hsat a l1 h1 ha
              have ⟨wb, hwb, hlb, hhb, _, _⟩ := hsat b l2 h2 hb
              rw [hwa, hwb]
              simp only [rtValWord]
              have hsum60 : inSmall60 (wa.toInt + wb.toInt) := by
                unfold validSmall60Interval at hok
                have := of_decide_eq_true hok
                unfold inSmall60; omega
              have hsum_bv : wa + wb = BitVec.ofInt 64 (wa.toInt + wb.toInt) := by
                rw [BitVec.ofInt_add, BitVec.ofInt_toInt, BitVec.ofInt_toInt]
              have hti : (wa + wb).toInt = wa.toInt + wb.toInt := by
                rw [hsum_bv]
                exact bv64_ofInt_toInt_eq_of_fitsI64 (inSmall60_implies_fitsI64 hsum60)
              have hnb : isNonBiWord (wa + wb) := by
                rw [hsum_bv]; exact inSmall60_disjoint_bigint_tag hsum60
              exact envSat_upd_interval hsat dst (wa + wb) (l1 + l2) (h1 + h2)
                (by omega) (by omega) (by rw [hti]; exact hsum60) hnb
            · simp only [hok]
              exact envSat_upd_top hsat dst _
    | true =>
      constructor
      · simp only [optInstr]
        cases ha : aenv a with
        | top => dsimp only; exact evalProg_singleton _ env st
        | interval l1 h1 =>
          cases hb : aenv b with
          | top => dsimp only; exact evalProg_singleton _ env st
          | interval l2 h2 =>
            dsimp only
            by_cases hok : validSmall60Interval (l1 + l2) (h1 + h2) = true
            · simp only [hok, ↓reduceIte, evalProg_singleton]
              have ⟨wa, hwa, hla, hha, _, _⟩ := hsat a l1 h1 ha
              have ⟨wb, hwb, hlb, hhb, _, _⟩ := hsat b l2 h2 hb
              simp only [evalInstr, Bool.false_eq_true, ite_false, ite_true,
                         hwa, hwb, valToInt, rtValWord]
              have hsum60 : inSmall60 (wa.toInt + wb.toInt) := by
                unfold validSmall60Interval at hok
                have := of_decide_eq_true hok
                unfold inSmall60; omega
              rw [mkCheckedInt_of_inSmall60 st hsum60]
              have hsum_bv : BitVec.ofInt 64 (wa.toInt + wb.toInt) = wa + wb := by
                rw [BitVec.ofInt_add, BitVec.ofInt_toInt, BitVec.ofInt_toInt]
              rw [hsum_bv]
            · simp only [hok]; exact evalProg_singleton _ env st
      · intro env' st' hev
        simp only [evalInstr, ite_true] at hev
        simp only [transferInstr]
        cases ha : aenv a with
        | top =>
          dsimp only
          cases h1 : valToInt st.heap (env a) <;> cases h2 : valToInt st.heap (env b) <;>
            simp [h1, h2] at hev
          rcases hev with ⟨rfl, rfl⟩
          exact envSat_upd_top hsat dst _
        | interval l1 h1 =>
          cases hb : aenv b with
          | top =>
            dsimp only
            cases hv1 : valToInt st.heap (env a) <;> cases hv2 : valToInt st.heap (env b) <;>
              simp [hv1, hv2] at hev
            rcases hev with ⟨rfl, rfl⟩
            exact envSat_upd_top hsat dst _
          | interval l2 h2 =>
            dsimp only
            have ⟨wa, hwa, hla, hha, _, _⟩ := hsat a l1 h1 ha
            have ⟨wb, hwb, hlb, hhb, _, _⟩ := hsat b l2 h2 hb
            rw [hwa, hwb] at hev
            simp only [valToInt] at hev
            by_cases hok : validSmall60Interval (l1 + l2) (h1 + h2) = true
            · simp only [hok, ↓reduceIte]
              have hsum60 : inSmall60 (wa.toInt + wb.toInt) := by
                unfold validSmall60Interval at hok
                have := of_decide_eq_true hok
                unfold inSmall60; omega
              rw [mkCheckedInt_of_inSmall60 st hsum60] at hev
              cases hev
              have hti := bv64_ofInt_toInt_eq_of_fitsI64 (inSmall60_implies_fitsI64 hsum60)
              exact envSat_upd_interval hsat dst (BitVec.ofInt 64 (wa.toInt + wb.toInt))
                (l1 + l2) (h1 + h2) (by omega) (by omega)
                (by rw [hti]; exact hsum60) (inSmall60_disjoint_bigint_tag hsum60)
            · simp only [hok]
              cases hev
              exact envSat_upd_top hsat dst _
  | sub dst a b checked =>
    cases checked with
    | false =>
      constructor
      · exact evalProg_singleton _ env st
      · intro env' st' hev
        simp only [evalInstr, Bool.false_eq_true, ite_false] at hev
        cases hev
        simp only [transferInstr]
        cases ha : aenv a with
        | top => dsimp only; exact envSat_upd_top hsat dst _
        | interval l1 h1 =>
          cases hb : aenv b with
          | top => dsimp only; exact envSat_upd_top hsat dst _
          | interval l2 h2 =>
            dsimp only
            by_cases hok : validSmall60Interval (l1 - h2) (h1 - l2) = true
            · simp only [hok, ↓reduceIte]
              have ⟨wa, hwa, hla, hha, _, _⟩ := hsat a l1 h1 ha
              have ⟨wb, hwb, hlb, hhb, _, _⟩ := hsat b l2 h2 hb
              rw [hwa, hwb]
              simp only [rtValWord]
              have hsub60 : inSmall60 (wa.toInt - wb.toInt) := by
                unfold validSmall60Interval at hok
                have := of_decide_eq_true hok
                unfold inSmall60; omega
              have hsub_bv : wa - wb = BitVec.ofInt 64 (wa.toInt - wb.toInt) := by
                rw [bv64_ofInt_sub, BitVec.ofInt_toInt, BitVec.ofInt_toInt]
              have hti : (wa - wb).toInt = wa.toInt - wb.toInt := by
                rw [hsub_bv]
                exact bv64_ofInt_toInt_eq_of_fitsI64 (inSmall60_implies_fitsI64 hsub60)
              have hnb : isNonBiWord (wa - wb) := by
                rw [hsub_bv]; exact inSmall60_disjoint_bigint_tag hsub60
              exact envSat_upd_interval hsat dst (wa - wb) (l1 - h2) (h1 - l2)
                (by omega) (by omega) (by rw [hti]; exact hsub60) hnb
            · simp only [hok]
              exact envSat_upd_top hsat dst _
    | true =>
      constructor
      · simp only [optInstr]
        cases ha : aenv a with
        | top => dsimp only; exact evalProg_singleton _ env st
        | interval l1 h1 =>
          cases hb : aenv b with
          | top => dsimp only; exact evalProg_singleton _ env st
          | interval l2 h2 =>
            dsimp only
            by_cases hok : validSmall60Interval (l1 - h2) (h1 - l2) = true
            · simp only [hok, ↓reduceIte, evalProg_singleton]
              have ⟨wa, hwa, hla, hha, _, _⟩ := hsat a l1 h1 ha
              have ⟨wb, hwb, hlb, hhb, _, _⟩ := hsat b l2 h2 hb
              simp only [evalInstr, Bool.false_eq_true, ite_false, ite_true,
                         hwa, hwb, valToInt, rtValWord]
              have hsub60 : inSmall60 (wa.toInt - wb.toInt) := by
                unfold validSmall60Interval at hok
                have := of_decide_eq_true hok
                unfold inSmall60; omega
              rw [mkCheckedInt_of_inSmall60 st hsub60]
              have hsub_bv : BitVec.ofInt 64 (wa.toInt - wb.toInt) = wa - wb := by
                rw [bv64_ofInt_sub, BitVec.ofInt_toInt, BitVec.ofInt_toInt]
              rw [hsub_bv]
            · simp only [hok]; exact evalProg_singleton _ env st
      · intro env' st' hev
        simp only [evalInstr, ite_true] at hev
        simp only [transferInstr]
        cases ha : aenv a with
        | top =>
          dsimp only
          cases h1 : valToInt st.heap (env a) <;> cases h2 : valToInt st.heap (env b) <;>
            simp [h1, h2] at hev
          rcases hev with ⟨rfl, rfl⟩
          exact envSat_upd_top hsat dst _
        | interval l1 h1 =>
          cases hb : aenv b with
          | top =>
            dsimp only
            cases hv1 : valToInt st.heap (env a) <;> cases hv2 : valToInt st.heap (env b) <;>
              simp [hv1, hv2] at hev
            rcases hev with ⟨rfl, rfl⟩
            exact envSat_upd_top hsat dst _
          | interval l2 h2 =>
            dsimp only
            have ⟨wa, hwa, hla, hha, _, _⟩ := hsat a l1 h1 ha
            have ⟨wb, hwb, hlb, hhb, _, _⟩ := hsat b l2 h2 hb
            rw [hwa, hwb] at hev
            simp only [valToInt] at hev
            by_cases hok : validSmall60Interval (l1 - h2) (h1 - l2) = true
            · simp only [hok, ↓reduceIte]
              have hsub60 : inSmall60 (wa.toInt - wb.toInt) := by
                unfold validSmall60Interval at hok
                have := of_decide_eq_true hok
                unfold inSmall60; omega
              rw [mkCheckedInt_of_inSmall60 st hsub60] at hev
              cases hev
              have hti := bv64_ofInt_toInt_eq_of_fitsI64 (inSmall60_implies_fitsI64 hsub60)
              exact envSat_upd_interval hsat dst (BitVec.ofInt 64 (wa.toInt - wb.toInt))
                (l1 - h2) (h1 - l2) (by omega) (by omega)
                (by rw [hti]; exact hsub60) (inSmall60_disjoint_bigint_tag hsub60)
            · simp only [hok]
              cases hev
              exact envSat_upd_top hsat dst _
  | mul dst a b checked =>
    cases checked with
    | false =>
      constructor
      · exact evalProg_singleton _ env st
      · intro env' st' hev
        simp only [evalInstr, Bool.false_eq_true, ite_false] at hev
        cases hev
        simp only [transferInstr]
        cases ha : aenv a with
        | top => dsimp only; exact envSat_upd_top hsat dst _
        | interval l1 h1 =>
          cases hb : aenv b with
          | top => dsimp only; exact envSat_upd_top hsat dst _
          | interval l2 h2 =>
            dsimp only
            by_cases hok : validProd59Interval (mulIntervalBounds l1 h1 l2 h2).1
                                               (mulIntervalBounds l1 h1 l2 h2).2 = true
            · simp only [hok, ↓reduceIte]
              have ⟨wa, hwa, hla, hha, _, _⟩ := hsat a l1 h1 ha
              have ⟨wb, hwb, hlb, hhb, _, _⟩ := hsat b l2 h2 hb
              rw [hwa, hwb]
              simp only [rtValWord]
              have hm := mulIntervalBounds_sound ⟨hla, hha⟩ ⟨hlb, hhb⟩
              dsimp only at hm
              have hp59 : inProd59 (wa.toInt * wb.toInt) := by
                unfold validProd59Interval at hok
                have := of_decide_eq_true hok
                unfold inProd59; omega
              have h60 : inSmall60 (wa.toInt * wb.toInt) := inProd59_implies_inSmall60 hp59
              have hmul_bv : wa * wb = BitVec.ofInt 64 (wa.toInt * wb.toInt) := by
                rw [BitVec.ofInt_mul, BitVec.ofInt_toInt, BitVec.ofInt_toInt]
              have hti : (wa * wb).toInt = wa.toInt * wb.toInt := by
                rw [hmul_bv]
                exact bv64_ofInt_toInt_eq_of_fitsI64 (inSmall60_implies_fitsI64 h60)
              have hnb : isNonBiWord (wa * wb) := by
                rw [hmul_bv]; exact inSmall60_disjoint_bigint_tag h60
              exact envSat_upd_interval hsat dst (wa * wb)
                (mulIntervalBounds l1 h1 l2 h2).1 (mulIntervalBounds l1 h1 l2 h2).2
                (by omega) (by omega) (by rw [hti]; exact h60) hnb
            · simp only [hok]
              exact envSat_upd_top hsat dst _
    | true =>
      constructor
      · simp only [optInstr]
        cases ha : aenv a with
        | top => dsimp only; exact evalProg_singleton _ env st
        | interval l1 h1 =>
          cases hb : aenv b with
          | top => dsimp only; exact evalProg_singleton _ env st
          | interval l2 h2 =>
            dsimp only
            by_cases hok : validProd59Interval (mulIntervalBounds l1 h1 l2 h2).1
                                               (mulIntervalBounds l1 h1 l2 h2).2 = true
            · simp only [hok, ↓reduceIte, evalProg_singleton]
              have ⟨wa, hwa, hla, hha, _, _⟩ := hsat a l1 h1 ha
              have ⟨wb, hwb, hlb, hhb, _, _⟩ := hsat b l2 h2 hb
              simp only [evalInstr, Bool.false_eq_true, ite_false, ite_true,
                         hwa, hwb, valToInt, rtValWord]
              have hm := mulIntervalBounds_sound ⟨hla, hha⟩ ⟨hlb, hhb⟩
              dsimp only at hm
              have hp59 : inProd59 (wa.toInt * wb.toInt) := by
                unfold validProd59Interval at hok
                have := of_decide_eq_true hok
                unfold inProd59; omega
              have h60 : inSmall60 (wa.toInt * wb.toInt) := inProd59_implies_inSmall60 hp59
              rw [mkCheckedInt_of_inSmall60 st h60]
              have hmul_bv : BitVec.ofInt 64 (wa.toInt * wb.toInt) = wa * wb := by
                rw [BitVec.ofInt_mul, BitVec.ofInt_toInt, BitVec.ofInt_toInt]
              rw [hmul_bv]
            · simp only [hok]; exact evalProg_singleton _ env st
      · intro env' st' hev
        simp only [evalInstr, ite_true] at hev
        simp only [transferInstr]
        cases ha : aenv a with
        | top =>
          dsimp only
          cases h1 : valToInt st.heap (env a) <;> cases h2 : valToInt st.heap (env b) <;>
            simp [h1, h2] at hev
          rcases hev with ⟨rfl, rfl⟩
          exact envSat_upd_top hsat dst _
        | interval l1 h1 =>
          cases hb : aenv b with
          | top =>
            dsimp only
            cases hv1 : valToInt st.heap (env a) <;> cases hv2 : valToInt st.heap (env b) <;>
              simp [hv1, hv2] at hev
            rcases hev with ⟨rfl, rfl⟩
            exact envSat_upd_top hsat dst _
          | interval l2 h2 =>
            dsimp only
            have ⟨wa, hwa, hla, hha, _, _⟩ := hsat a l1 h1 ha
            have ⟨wb, hwb, hlb, hhb, _, _⟩ := hsat b l2 h2 hb
            rw [hwa, hwb] at hev
            simp only [valToInt] at hev
            by_cases hok : validProd59Interval (mulIntervalBounds l1 h1 l2 h2).1
                                               (mulIntervalBounds l1 h1 l2 h2).2 = true
            · simp only [hok, ↓reduceIte]
              have hm := mulIntervalBounds_sound ⟨hla, hha⟩ ⟨hlb, hhb⟩
              dsimp only at hm
              have hp59 : inProd59 (wa.toInt * wb.toInt) := by
                unfold validProd59Interval at hok
                have := of_decide_eq_true hok
                unfold inProd59; omega
              have h60 : inSmall60 (wa.toInt * wb.toInt) := inProd59_implies_inSmall60 hp59
              rw [mkCheckedInt_of_inSmall60 st h60] at hev
              cases hev
              have hti := bv64_ofInt_toInt_eq_of_fitsI64 (inSmall60_implies_fitsI64 h60)
              exact envSat_upd_interval hsat dst (BitVec.ofInt 64 (wa.toInt * wb.toInt))
                (mulIntervalBounds l1 h1 l2 h2).1 (mulIntervalBounds l1 h1 l2 h2).2
                (by omega) (by omega)
                (by rw [hti]; exact h60) (inSmall60_disjoint_bigint_tag h60)
            · simp only [hok]
              cases hev
              exact envSat_upd_top hsat dst _
  | andMask dst a mask checked =>
    cases checked with
    | false =>
      constructor
      · exact evalProg_singleton _ env st
      · intro env' st' hev
        simp only [evalInstr, Bool.false_eq_true, ite_false] at hev
        cases hev
        simp only [transferInstr]
        by_cases hok : validSmall60Interval 0 mask = true
        · simp only [hok, ↓reduceIte]
          unfold validSmall60Interval at hok
          have hm := of_decide_eq_true hok
          have ⟨h0, hle, h60, hnb⟩ :=
            bv64_and_mask_small60_sound (rtValWord (env a)) hm.1 hm.2.2
          exact envSat_upd_interval hsat dst _ 0 mask h0 hle h60 hnb
        · simp only [hok]
          exact envSat_upd_top hsat dst _
    | true =>
      constructor
      · simp only [optInstr]
        cases ha : aenv a with
        | top => dsimp only; exact evalProg_singleton _ env st
        | interval l1 h1 =>
          dsimp only
          by_cases hok : validSmall60Interval 0 mask = true
          · simp only [hok, ↓reduceIte, evalProg_singleton]
            have ⟨wa, hwa, _, _, _, _⟩ := hsat a l1 h1 ha
            simp only [evalInstr, Bool.false_eq_true, ite_false, ite_true,
                       hwa, valToInt, rtValWord]
            unfold validSmall60Interval at hok
            have hm := of_decide_eq_true hok
            have hrec : BitVec.ofInt 64 wa.toInt = wa := BitVec.ofInt_toInt
            rw [hrec]
            have ⟨_, _, h60, _⟩ := bv64_and_mask_small60_sound wa hm.1 hm.2.2
            rw [mkCheckedInt_of_inSmall60 st h60, BitVec.ofInt_toInt]
          · simp only [hok]; exact evalProg_singleton _ env st
      · intro env' st' hev
        simp only [evalInstr, ite_true] at hev
        simp only [transferInstr]
        cases hva : valToInt st.heap (env a) with
        | none => simp [hva] at hev
        | some za =>
          simp only [hva] at hev
          by_cases hok : validSmall60Interval 0 mask = true
          · simp only [hok, ↓reduceIte]
            unfold validSmall60Interval at hok
            have hm := of_decide_eq_true hok
            have ⟨h0, hle, h60, hnb⟩ :=
              bv64_and_mask_small60_sound (BitVec.ofInt 64 za) hm.1 hm.2.2
            rw [mkCheckedInt_of_inSmall60 st h60, BitVec.ofInt_toInt] at hev
            cases hev
            exact envSat_upd_interval hsat dst _ 0 mask h0 hle h60 hnb
          · simp only [hok]
            cases hev
            exact envSat_upd_top hsat dst _
  | modPos dst a q checked =>
    cases checked with
    | false =>
      constructor
      · exact evalProg_singleton _ env st
      · intro env' st' hev
        simp only [evalInstr, Bool.false_eq_true, ite_false] at hev
        by_cases hqle : q ≤ 0
        · simp only [hqle, ↓reduceIte] at hev; cases hev
        · simp only [hqle, ↓reduceIte] at hev
          cases hev
          simp only [transferInstr, Bool.false_eq_true, ite_false]
          cases ha : aenv a with
          | top => dsimp only; exact envSat_upd_top hsat dst _
          | interval l1 h1 =>
            dsimp only
            by_cases hok : decide (0 ≤ l1 ∧ h1 ≤ SMALL60_MAX ∧ 0 < q ∧ q ≤ SMALL60_MAX) = true
            · simp only [hok, ↓reduceIte]
              have hcond := of_decide_eq_true hok
              have ⟨wa, hwa, hla, hha, _, _⟩ := hsat a l1 h1 ha
              rw [hwa]
              simp only [rtValWord]
              have ⟨heq, h60, hnb⟩ :=
                bv64_nonneg_srem_eq_emod (by omega : 0 ≤ wa.toInt) (by omega : wa.toInt ≤ SMALL60_MAX)
                  hcond.2.2.1 hcond.2.2.2
              rw [BitVec.ofInt_toInt] at heq h60 hnb
              have ⟨h0, hlt, _⟩ :=
                int_emod_inSmall60 wa.toInt hcond.2.2.1 (by unfold SMALL60_LIMIT SMALL60_MAX at *; omega)
              exact envSat_upd_interval hsat dst (BitVec.srem wa (BitVec.ofInt 64 q)) 0 (q - 1)
                (by omega) (by omega) h60 hnb
            · simp only [hok]
              exact envSat_upd_top hsat dst _
    | true =>
      constructor
      · simp only [optInstr]
        cases ha : aenv a with
        | top => dsimp only; exact evalProg_singleton _ env st
        | interval l1 h1 =>
          dsimp only
          by_cases hok : decide (0 ≤ l1 ∧ h1 ≤ SMALL60_MAX ∧ 0 < q ∧ q ≤ SMALL60_MAX) = true
          · simp only [hok, ↓reduceIte, evalProg_singleton]
            have hcond := of_decide_eq_true hok
            have ⟨wa, hwa, hla, hha, _, _⟩ := hsat a l1 h1 ha
            have hqgt : ¬(q ≤ 0) := by omega
            simp only [evalInstr, Bool.false_eq_true,
                       hqgt, ↓reduceIte, hwa, valToInt, rtValWord]
            have ⟨heq, h60, _⟩ :=
              bv64_nonneg_srem_eq_emod (by omega : 0 ≤ wa.toInt) (by omega : wa.toInt ≤ SMALL60_MAX)
                hcond.2.2.1 hcond.2.2.2
            have hrec : BitVec.ofInt 64 wa.toInt = wa := BitVec.ofInt_toInt
            rw [hrec] at heq h60
            have h60m : inSmall60 (wa.toInt % q) := by rw [← heq]; exact h60
            rw [mkCheckedInt_of_inSmall60 st h60m, ← heq, BitVec.ofInt_toInt]
          · simp only [hok]; exact evalProg_singleton _ env st
      · intro env' st' hev
        simp only [evalInstr, ite_true] at hev
        by_cases hqle : q ≤ 0
        · simp only [hqle, ↓reduceIte] at hev; cases hev
        · simp only [hqle, ↓reduceIte] at hev
          cases hva : valToInt st.heap (env a) with
          | none => simp [hva] at hev
          | some za =>
            simp only [hva] at hev
            simp only [transferInstr, ite_true]
            by_cases hok : decide (0 < q ∧ q ≤ SMALL60_LIMIT) = true
            · simp only [hok, ↓reduceIte]
              have hq := of_decide_eq_true hok
              have ⟨h0, hlt, h60⟩ := int_emod_inSmall60 za hq.1 hq.2
              rw [mkCheckedInt_of_inSmall60 st h60] at hev
              cases hev
              have hti := bv64_ofInt_toInt_eq_of_fitsI64 (inSmall60_implies_fitsI64 h60)
              exact envSat_upd_interval hsat dst (BitVec.ofInt 64 (za % q)) 0 (q - 1)
                (by omega) (by omega) (by rw [hti]; exact h60) (inSmall60_disjoint_bigint_tag h60)
            · simp only [hok]
              cases hev
              exact envSat_upd_top hsat dst _
  | montMul dst a b p checked =>
    cases checked with
    | false =>
      constructor
      · exact evalProg_singleton _ env st
      · intro env' st' hev
        simp only [evalInstr, Bool.false_eq_true, ite_false] at hev
        cases hev
        simp only [transferInstr]
        cases ha : aenv a with
        | top => dsimp only; exact envSat_upd_top hsat dst _
        | interval l1 h1 =>
          cases hb : aenv b with
          | top => dsimp only; exact envSat_upd_top hsat dst _
          | interval l2 h2 =>
            dsimp only
            by_cases hok : decide (0 ≤ l1 ∧ h1 < p.q ∧ 0 ≤ l2 ∧ h2 < p.q) = true
            · simp only [hok, ↓reduceIte]
              have hcond := of_decide_eq_true hok
              have ⟨wa, hwa, hla, hha, _, _⟩ := hsat a l1 h1 ha
              have ⟨wb, hwb, hlb, hhb, _, _⟩ := hsat b l2 h2 hb
              rw [hwa, hwb]
              simp only [rtValWord]
              have ⟨_, heq, hr0, hrlt, _, hnb⟩ :=
                bv64MontMul_sound p (a := wa.toInt) (b := wb.toInt) (by omega) (by omega)
              rw [BitVec.ofInt_toInt, BitVec.ofInt_toInt] at heq hnb
              have h60 : inSmall60 (bv64MontRedc p (wa * wb)).toInt := by
                rw [heq]
                have hcap : p.q * p.R ≤ MONT58_LIMIT := p.hqr_cap
                have hRpos := p.R_pos
                have hq_le_qr : p.q ≤ p.q * p.R := by
                  have h1 : p.q * 1 ≤ p.q * p.R :=
                    Int.mul_le_mul_of_nonneg_left (show (1 : Int) ≤ p.R by omega)
                      (by have := p.hq_pos; omega)
                  simpa using h1
                unfold inSmall60 SMALL60_MIN SMALL60_MAX MONT58_LIMIT at *
                omega
              exact envSat_upd_interval hsat dst (bv64MontRedc p (wa * wb)) 0 (p.q - 1)
                (by omega) (by omega) h60 hnb
            · simp only [hok]
              exact envSat_upd_top hsat dst _
    | true =>
      constructor
      · simp only [optInstr]
        cases ha : aenv a with
        | top => dsimp only; exact evalProg_singleton _ env st
        | interval l1 h1 =>
          cases hb : aenv b with
          | top => dsimp only; exact evalProg_singleton _ env st
          | interval l2 h2 =>
            dsimp only
            by_cases hok : decide (0 ≤ l1 ∧ h1 < p.q ∧ 0 ≤ l2 ∧ h2 < p.q) = true
            · simp only [hok, ↓reduceIte, evalProg_singleton]
              have hcond := of_decide_eq_true hok
              have ⟨wa, hwa, hla, hha, _, _⟩ := hsat a l1 h1 ha
              have ⟨wb, hwb, hlb, hhb, _, _⟩ := hsat b l2 h2 hb
              simp only [evalInstr, Bool.false_eq_true, ite_false, ite_true,
                         hwa, hwb, valToInt, rtValWord]
              have ⟨_, heq, hr0, hrlt, _, _⟩ :=
                bv64MontMul_sound p (a := wa.toInt) (b := wb.toInt) (by omega) (by omega)
              rw [BitVec.ofInt_toInt, BitVec.ofInt_toInt] at heq
              have h60 : inSmall60 (montMul p wa.toInt wb.toInt) := by
                have hcap : p.q * p.R ≤ MONT58_LIMIT := p.hqr_cap
                have hRpos := p.R_pos
                have hq_le_qr : p.q ≤ p.q * p.R := by
                  have h1 : p.q * 1 ≤ p.q * p.R :=
                    Int.mul_le_mul_of_nonneg_left (show (1 : Int) ≤ p.R by omega)
                      (by have := p.hq_pos; omega)
                  simpa using h1
                unfold inSmall60 SMALL60_MIN SMALL60_MAX MONT58_LIMIT at *
                omega
              rw [mkCheckedInt_of_inSmall60 st h60, ← heq, BitVec.ofInt_toInt]
            · simp only [hok]; exact evalProg_singleton _ env st
      · intro env' st' hev
        simp only [evalInstr, ite_true] at hev
        simp only [transferInstr]
        cases ha : aenv a with
        | top =>
          dsimp only
          cases h1 : valToInt st.heap (env a) <;> cases h2 : valToInt st.heap (env b) <;>
            simp [h1, h2] at hev
          rcases hev with ⟨rfl, rfl⟩
          exact envSat_upd_top hsat dst _
        | interval l1 h1 =>
          cases hb : aenv b with
          | top =>
            dsimp only
            cases hv1 : valToInt st.heap (env a) <;> cases hv2 : valToInt st.heap (env b) <;>
              simp [hv1, hv2] at hev
            rcases hev with ⟨rfl, rfl⟩
            exact envSat_upd_top hsat dst _
          | interval l2 h2 =>
            dsimp only
            have ⟨wa, hwa, hla, hha, _, _⟩ := hsat a l1 h1 ha
            have ⟨wb, hwb, hlb, hhb, _, _⟩ := hsat b l2 h2 hb
            rw [hwa, hwb] at hev
            simp only [valToInt] at hev
            by_cases hok : decide (0 ≤ l1 ∧ h1 < p.q ∧ 0 ≤ l2 ∧ h2 < p.q) = true
            · simp only [hok, ↓reduceIte]
              have hcond := of_decide_eq_true hok
              have ⟨_, heq, hr0, hrlt, _, _⟩ :=
                bv64MontMul_sound p (a := wa.toInt) (b := wb.toInt) (by omega) (by omega)
              have h60 : inSmall60 (montMul p wa.toInt wb.toInt) := by
                have hcap : p.q * p.R ≤ MONT58_LIMIT := p.hqr_cap
                have hRpos := p.R_pos
                have hq_le_qr : p.q ≤ p.q * p.R := by
                  have h1 : p.q * 1 ≤ p.q * p.R :=
                    Int.mul_le_mul_of_nonneg_left (show (1 : Int) ≤ p.R by omega)
                      (by have := p.hq_pos; omega)
                  simpa using h1
                unfold inSmall60 SMALL60_MIN SMALL60_MAX MONT58_LIMIT at *
                omega
              rw [mkCheckedInt_of_inSmall60 st h60] at hev
              cases hev
              have hti := bv64_ofInt_toInt_eq_of_fitsI64 (inSmall60_implies_fitsI64 h60)
              exact envSat_upd_interval hsat dst (BitVec.ofInt 64 (montMul p wa.toInt wb.toInt))
                0 (p.q - 1) (by omega) (by omega)
                (by rw [hti]; exact h60) (inSmall60_disjoint_bigint_tag h60)
            · simp only [hok]
              cases hev
              exact envSat_upd_top hsat dst _
  | intDup r =>
    constructor
    · simp only [optInstr]
      cases hr : aenv r with
      | top => dsimp only; exact evalProg_singleton _ env st
      | interval lo hi =>
        have ⟨w, hw, _, _, _, _⟩ := hsat r lo hi hr
        simp [evalProg, evalInstr, hw, execIntDup_small]
    · intro env' st' hev
      simp only [evalInstr] at hev
      cases hev
      exact hsat
  | intDrop r =>
    constructor
    · simp only [optInstr]
      cases hr : aenv r with
      | top => dsimp only; exact evalProg_singleton _ env st
      | interval lo hi =>
        have ⟨w, hw, _, _, _, _⟩ := hsat r lo hi hr
        simp [evalProg, evalInstr, hw, execIntDrop_small]
    · intro env' st' hev
      simp only [evalInstr] at hev
      cases hev
      exact hsat

/-- Multi-step program soundness theorem:
    `optProg aenv prog` is bit-for-bit semantically equivalent to `prog`
    (identical final registers AND identical BigInt heap / refcounts!). -/
theorem optProg_sound (prog : List IrInstr) (aenv : AbsEnv) (env : RegEnv) (st : HeapState)
    (hsat : EnvSat env aenv) :
    evalProg (optProg aenv prog) env st = evalProg prog env st := by
  induction prog generalizing aenv env st with
  | nil => rfl
  | cons ins rest ih =>
    simp only [optProg, evalProg_append]
    have ⟨hstep, hpres⟩ := optInstr_sound aenv ins env st hsat
    rw [hstep]
    simp only [evalProg]
    cases hev : evalInstr ins env st with
    | none => rfl
    | some res =>
      exact ih (transferInstr aenv ins) res.1 res.2 (hpres res.1 res.2 hev)

/-- Whole-function soundness theorem: `optFn aenv fn` produces the exact same return value
    and final BigInt heap state as `fn`. -/
theorem optFn_sound (fn : IrFn) (aenv : AbsEnv) (env : RegEnv) (st : HeapState)
    (hsat : EnvSat env aenv) :
    evalFn (optFn aenv fn) env st = evalFn fn env st := by
  unfold optFn evalFn
  by_cases hcs : fn.cryptosafe = true
  · simp only [hcs, ↓reduceIte]
  · simp only [hcs, Bool.false_eq_true, ↓reduceIte]
    rw [optProg_sound fn.body aenv env st hsat]

/-- `@cryptosafe` non-interference: functions marked `cryptosafe = true` are preserved verbatim. -/
theorem optFn_cryptosafe_id (fn : IrFn) (aenv : AbsEnv) (hcs : fn.cryptosafe = true) :
    optFn aenv fn = fn := by
  unfold optFn
  simp only [hcs, ↓reduceIte]

/-! ### Exact Arbitrary-Precision `Int` Denotational Equivalence -/

/-- Freshness invariant: no heap handles are allocated at or above `st.nextId`. -/
def HeapFresh (st : HeapState) : Prop :=
  ∀ hid, st.nextId ≤ hid → st.heap hid = none

/-- `mkCheckedInt` always denotes `z` in arbitrary-precision `Int`, maintains `HeapFresh`,
    and preserves all existing live handles. -/
theorem mkCheckedInt_valToInt (st : HeapState) (z : Int) (hfresh : HeapFresh st) :
    valToInt (mkCheckedInt st z).2.heap (mkCheckedInt st z).1 = some z ∧
    HeapFresh (mkCheckedInt st z).2 ∧
    (∀ u, valToInt st.heap u ≠ none → valToInt (mkCheckedInt st z).2.heap u = valToInt st.heap u) := by
  by_cases h60 : SMALL60_MIN ≤ z ∧ z ≤ SMALL60_MAX
  · have hm : mkCheckedInt st z = (.small (BitVec.ofInt 64 z), st) :=
      mkCheckedInt_of_inSmall60 st h60
    rw [hm]
    have hti := bv64_ofInt_toInt_eq_of_fitsI64 (inSmall60_implies_fitsI64 h60)
    exact ⟨by simp [valToInt, hti], hfresh, fun _ _ => rfl⟩
  · have hm : mkCheckedInt st z =
        (.bigint st.nextId, { heap := updHeap st.heap st.nextId (some (z, 1)), nextId := st.nextId + 1 }) := by
      unfold mkCheckedInt
      simp only [h60, ↓reduceIte]
    rw [hm]
    refine ⟨?_, ?_, ?_⟩
    · simp [valToInt, updHeap]
    · intro hid hge
      dsimp only at hge ⊢
      unfold updHeap
      have hne : (hid == st.nextId) = false := beq_false_of_ne (by omega)
      simp only [hne, Bool.false_eq_true, ite_false]
      exact hfresh hid (by omega)
    · intro u hne_none
      cases u with
      | small w => rfl
      | bigint hid =>
        dsimp only [valToInt] at hne_none ⊢
        unfold updHeap
        by_cases heq : hid = st.nextId
        · subst heq
          rw [hfresh st.nextId (Nat.le_refl _)] at hne_none
          exact absurd rfl hne_none
        · have hne : (hid == st.nextId) = false := beq_false_of_ne heq
          simp only [hne, Bool.false_eq_true, ite_false]

/-- Predicate: instruction is checked (or `constI64` / `intDup` / `intDrop`). -/
def isCheckedOrRc : IrInstr → Bool
  | .constI64 _ _      => true
  | .add _ _ _ c       => c
  | .sub _ _ _ c       => c
  | .mul _ _ _ c       => c
  | .andMask _ _ _ c   => c
  | .modPos _ _ _ c    => c
  | .montMul _ _ _ _ c => c
  | .intDup _          => true
  | .intDrop _         => true

/-- Helper: updating `env` and `menv` with `mkCheckedInt st z` preserves `MathAgree` and `HeapFresh`. -/
theorem mathAgree_upd_mkCheckedInt {env : RegEnv} {st : HeapState} {menv : MathEnv}
    (hagree : MathAgree env st.heap menv) (hfresh : HeapFresh st)
    (dst : Reg) (z : Int) :
    MathAgree (updReg env dst (mkCheckedInt st z).1) (mkCheckedInt st z).2.heap (updMath menv dst z) ∧
    HeapFresh (mkCheckedInt st z).2 := by
  have ⟨hv, hfr', hpres⟩ := mkCheckedInt_valToInt st z hfresh
  refine ⟨?_, hfr'⟩
  intro r
  unfold updReg updMath
  by_cases heq : r = dst
  · subst heq; simp only [beq_self_eq_true, ite_true]; exact hv
  · have hne : (r == dst) = false := beq_false_of_ne heq
    simp only [hne, Bool.false_eq_true, ite_false]
    rw [hpres (env r) (by rw [hagree r]; exact Option.some_ne_none _)]
    exact hagree r

/-- Single-step bridge between concrete checked IR and exact arbitrary-precision `Int` semantics. -/
theorem evalInstr_checked_matches_math (ins : IrInstr) (env : RegEnv) (st : HeapState)
    (menv : MathEnv) (hchk : isCheckedOrRc ins = true)
    (hagree : MathAgree env st.heap menv) (hfresh : HeapFresh st)
    (hdrop_small : ∀ r, ins = .intDrop r → ∃ w, env r = .small w) :
    match evalInstr ins env st, evalInstrMath ins menv with
    | some (env', st'), some menv' => MathAgree env' st'.heap menv' ∧ HeapFresh st'
    | none, none => True
    | _, _ => False := by
  cases ins with
  | constI64 dst c =>
    simp only [evalInstr, evalInstrMath]
    exact mathAgree_upd_mkCheckedInt hagree hfresh dst c
  | add dst a b checked =>
    simp only [isCheckedOrRc] at hchk; subst hchk
    simp only [evalInstr, evalInstrMath, ite_true, hagree a, hagree b]
    exact mathAgree_upd_mkCheckedInt hagree hfresh dst (menv a + menv b)
  | sub dst a b checked =>
    simp only [isCheckedOrRc] at hchk; subst hchk
    simp only [evalInstr, evalInstrMath, ite_true, hagree a, hagree b]
    exact mathAgree_upd_mkCheckedInt hagree hfresh dst (menv a - menv b)
  | mul dst a b checked =>
    simp only [isCheckedOrRc] at hchk; subst hchk
    simp only [evalInstr, evalInstrMath, ite_true, hagree a, hagree b]
    exact mathAgree_upd_mkCheckedInt hagree hfresh dst (menv a * menv b)
  | andMask dst a mask checked =>
    simp only [isCheckedOrRc] at hchk; subst hchk
    simp only [evalInstr, evalInstrMath, ite_true, hagree a]
    exact mathAgree_upd_mkCheckedInt hagree hfresh dst
      (BitVec.ofInt 64 (menv a) &&& BitVec.ofInt 64 mask).toInt
  | modPos dst a q checked =>
    simp only [isCheckedOrRc] at hchk; subst hchk
    simp only [evalInstr, evalInstrMath, ite_true]
    by_cases hq : q ≤ 0
    · simp [hq]
    · simp only [hq, ↓reduceIte, hagree a]
      exact mathAgree_upd_mkCheckedInt hagree hfresh dst (menv a % q)
  | montMul dst a b p checked =>
    simp only [isCheckedOrRc] at hchk; subst hchk
    simp only [evalInstr, evalInstrMath, ite_true, hagree a, hagree b]
    exact mathAgree_upd_mkCheckedInt hagree hfresh dst (montMul p (menv a) (menv b))
  | intDup r =>
    simp only [evalInstr, evalInstrMath]
    cases hv : env r with
    | small w =>
      simp only [execIntDup]
      exact ⟨hagree, hfresh⟩
    | bigint hid =>
      simp only [execIntDup]
      cases hget : st.heap hid with
      | none => exact ⟨hagree, hfresh⟩
      | some entry =>
        refine ⟨?_, ?_⟩
        · intro x
          have hx := hagree x
          cases hux : env x with
          | small w =>
            rw [hux] at hx
            exact hx
          | bigint hidx =>
            rw [hux] at hx
            dsimp only [valToInt] at hx ⊢
            unfold updHeap
            by_cases heq : hidx = hid
            · subst heq
              simp only [beq_self_eq_true, ite_true, Option.map_some]
              rw [hget] at hx; exact hx
            · have hne : (hidx == hid) = false := beq_false_of_ne heq
              simp only [hne, Bool.false_eq_true, ite_false]
              exact hx
        · intro hidx hge
          dsimp only
          unfold updHeap
          by_cases heq : hidx = hid
          · subst heq
            have hnone := hfresh hidx hge
            rw [hnone] at hget
            cases hget
          · have hne : (hidx == hid) = false := beq_false_of_ne heq
            simp only [hne, Bool.false_eq_true, ite_false]
            exact hfresh hidx hge
  | intDrop r =>
    have ⟨w, hw⟩ := hdrop_small r rfl
    simp only [evalInstr, evalInstrMath, hw, execIntDrop]
    exact ⟨hagree, hfresh⟩

/-- End-to-end exact arbitrary-precision `Int` equivalence for optimized unboxed programs:
    for any checked program `prog` whose `intDrop`s are on proved `.small` registers under `aenv`,
    running the optimized unboxed program `optProg aenv prog` yields the EXACT same
    arbitrary-precision `Int` values as the idealized mathematical `Int` interpreter `evalProgMath`! -/
theorem optProg_exact_math_equiv (prog : List IrInstr) (aenv : AbsEnv)
    (env : RegEnv) (st : HeapState) (menv : MathEnv)
    (hsat : EnvSat env aenv) (hagree : MathAgree env st.heap menv) (hfresh : HeapFresh st)
    (hchk : ∀ ins ∈ prog, isCheckedOrRc ins = true)
    (hdrop_safe : ∀ (p1 : List IrInstr) (r : Reg) (p2 : List IrInstr),
      prog = p1 ++ .intDrop r :: p2 →
      ∃ lo hi, (p1.foldl transferInstr aenv) r = .interval lo hi) :
    match evalProg (optProg aenv prog) env st, evalProgMath prog menv with
    | some (env', st'), some menv' => MathAgree env' st'.heap menv'
    | none, none => True
    | _, _ => False := by
  rw [optProg_sound prog aenv env st hsat]
  induction prog generalizing aenv env st menv with
  | nil =>
    simp only [evalProg, evalProgMath]
    exact hagree
  | cons ins rest ih =>
    have hins_chk : isCheckedOrRc ins = true := hchk ins (List.mem_cons_self ..)
    have hdrop_sm : ∀ r, ins = .intDrop r → ∃ w, env r = .small w := by
      intro r heq
      subst heq
      have ⟨lo, hi, hinterval⟩ := hdrop_safe [] r rest rfl
      simp only [List.foldl] at hinterval
      have ⟨w, hw, _, _, _, _⟩ := hsat r lo hi hinterval
      exact ⟨w, hw⟩
    have hstep := evalInstr_checked_matches_math ins env st menv hins_chk hagree hfresh hdrop_sm
    simp only [evalProg, evalProgMath]
    cases hev : evalInstr ins env st with
    | none =>
      rw [hev] at hstep
      cases hmev : evalInstrMath ins menv with
      | none => trivial
      | some _ => rw [hmev] at hstep; exact False.elim hstep
    | some res =>
      rw [hev] at hstep
      cases hmev : evalInstrMath ins menv with
      | none => rw [hmev] at hstep; exact False.elim hstep
      | some menv' =>
        rw [hmev] at hstep
        have ⟨_, hpres⟩ := optInstr_sound aenv ins env st hsat
        have hsat' := hpres res.1 res.2 hev
        have hchk' : ∀ i ∈ rest, isCheckedOrRc i = true :=
          fun i hi => hchk i (List.mem_cons_of_mem ins hi)
        have hdrop_safe' : ∀ p1 r p2, rest = p1 ++ .intDrop r :: p2 →
            ∃ lo hi, (p1.foldl transferInstr (transferInstr aenv ins)) r = .interval lo hi := by
          intro p1 r p2 hrest
          have hcat : ins :: rest = (ins :: p1) ++ .intDrop r :: p2 := by
            rw [hrest]; rfl
          exact hdrop_safe (ins :: p1) r p2 hcat
        exact ih (transferInstr aenv ins) res.1 res.2 menv' hsat' hstep.1 hstep.2 hchk' hdrop_safe'

/-! ============================================================================
    Part 6: Constructive Negative-Control & Boundary Counterexample Theorems
    ============================================================================ -/

/-- Counterexample 1: `SMALL60_MAX + 1 = 2^60` leaves `inSmall60` (sharp upper boundary). -/
theorem counterexample_small60_upper_boundary :
    ¬ inSmall60 (SMALL60_MAX + 1) := by
  unfold inSmall60 SMALL60_MAX
  omega

/-- Counterexample 2: `SMALL60_MIN - 1 = -2^60 - 1` leaves `inSmall60` (sharp lower boundary). -/
theorem counterexample_small60_lower_boundary :
    ¬ inSmall60 (SMALL60_MIN - 1) := by
  unfold inSmall60 SMALL60_MIN
  omega

/-- Counterexample 3: two values at `PROD59_LIMIT = 2^59` sum to `2^60`, leaving `inSmall60`. -/
theorem counterexample_prod59_add_boundary :
    ¬ inSmall60 (PROD59_LIMIT + PROD59_LIMIT) := by
  unfold inSmall60 PROD59_LIMIT SMALL60_MAX
  omega

/-- Counterexample 4: without the `|a * b| < 2^59` product bound, two `inSmall60` values
    (`a = 2^32`, `b = 2^32`) silently wrap to `0` in `BitVec 64` instead of `2^64`. -/
theorem counterexample_unbounded_mul_wraps_i64 :
    let a : Int := 4294967296
    let b : Int := 4294967296
    inSmall60 a ∧ inSmall60 b ∧
    (BitVec.ofInt 64 a * BitVec.ofInt 64 b).toInt ≠ a * b := by
  refine ⟨?_, ?_, ?_⟩
  · unfold inSmall60 SMALL60_MIN SMALL60_MAX; omega
  · unfold inSmall60 SMALL60_MIN SMALL60_MAX; omega
  · decide

/-- Counterexample 5: a negative bitmask (`mask = -1`) does NOT narrow into `inSmall60`:
    `(-2^62) & (-1) = -2^62 ∉ inSmall60`. -/
theorem counterexample_negative_bitmask_not_small60 :
    let x : Word64 := BitVec.ofInt 64 (-4611686018427387904)
    let mask : Int := -1
    ¬ inSmall60 (x &&& BitVec.ofInt 64 mask).toInt := by
  unfold inSmall60 SMALL60_MIN SMALL60_MAX
  decide

/-- Counterexample 6: a 61-bit mask (`mask = 2^60`) does NOT guarantee `inSmall60`:
    `(2^60) & (2^60) = 2^60 ∉ inSmall60`. -/
theorem counterexample_61bit_mask_not_small60 :
    let x : Word64 := BitVec.ofInt 64 SMALL60_LIMIT
    ¬ inSmall60 (x &&& BitVec.ofInt 64 SMALL60_LIMIT).toInt := by
  unfold inSmall60 SMALL60_LIMIT SMALL60_MIN SMALL60_MAX
  decide

/-- Counterexample 7: modulus `q = 2^60 + 1` exceeds `SMALL60_LIMIT`, allowing `x % q = 2^60 ∉ inSmall60`. -/
theorem counterexample_mod_too_large_not_small60 :
    let q : Int := SMALL60_LIMIT + 1
    ¬ inSmall60 (SMALL60_LIMIT % q) := by
  unfold inSmall60 SMALL60_LIMIT SMALL60_MIN SMALL60_MAX
  decide

/-- Counterexample 8: without `0 ≤ x`, machine `srem` (`Int.tmod`) disagrees with Euclidean `x % q`:
    `srem (-1) 7 = -1 ≠ 6 = (-1) % 7`, proving non-negativity is necessary for `nf_try_fast_div_mod`. -/
theorem counterexample_srem_vs_emod_negative_input :
    (BitVec.srem (BitVec.ofInt 64 (-1)) (BitVec.ofInt 64 7)).toInt ≠ (-1 : Int) % 7 := by
  decide

/-- Counterexample 9: Montgomery reduction requires an ODD modulus (`q % 2 = 1`):
    for even `q = 6` and `R = 16`, no `negQInv : Int` satisfies `(q * negQInv + 1) % R = 0`. -/
theorem counterexample_montgomery_even_modulus_no_inv :
    ∀ negQInv : Int, (6 * negQInv + 1) % 16 ≠ 0 := by
  intro k h
  have h2 : (6 * k + 1) % 2 = ((6 * k + 1) % 16) % 2 := by omega
  omega

/-- Counterexample 10: `BIGINT_TAG_VAL` is a valid `i64` word outside `inSmall60` that triggers
    `isBigIntTag = true`, proving `inSmall60` (not mere `fitsI64`) is required for tag disjointness. -/
theorem counterexample_bigint_tag_collision_outside_small60 :
    fitsI64 BIGINT_TAG_VAL ∧
    ¬ inSmall60 BIGINT_TAG_VAL ∧
    ¬ isNonBiWord (BitVec.ofInt 64 BIGINT_TAG_VAL) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold fitsI64 I64_MIN I64_MAX BIGINT_TAG_VAL; omega
  · unfold inSmall60 SMALL60_MIN SMALL60_MAX BIGINT_TAG_VAL; omega
  · unfold isNonBiWord isBigIntTag BIGINT_TAG_MASK BIGINT_TAG_VAL; decide

/-- Counterexample 11: eliding `s1_int_dup` on a `.bigint` handle is UNSOUND:
    it diverges on the heap refcount (`1 ≠ 2`), proving the `.small` side condition is necessary. -/
theorem counterexample_elide_int_dup_unsound_on_bigint :
    let st0 : HeapState := { heap := updHeap HeapState.empty.heap 0 (some (SMALL60_LIMIT, 1)), nextId := 1 }
    let env0 : RegEnv := fun _ => .bigint 0
    evalProg [] env0 st0 ≠ evalProg [.intDup 0] env0 st0 := by
  intro st0 env0 heq
  simp only [evalProg, evalInstr, execIntDup, st0, env0, HeapState.empty, updHeap] at heq
  have hheap := congrArg (fun o => o.bind (fun p => p.2.heap 0)) heq
  simp only [Option.bind_some, beq_self_eq_true, ite_true] at hheap
  cases hheap

/-- Counterexample 12: eliding `s1_int_drop` on a `.bigint` handle is UNSOUND:
    it leaks the heap object (`some (_, 1) ≠ none`), proving the `.small` side condition is necessary. -/
theorem counterexample_elide_int_drop_unsound_on_bigint :
    let st0 : HeapState := { heap := updHeap HeapState.empty.heap 0 (some (SMALL60_LIMIT, 1)), nextId := 1 }
    let env0 : RegEnv := fun _ => .bigint 0
    evalProg [] env0 st0 ≠ evalProg [.intDrop 0] env0 st0 := by
  intro st0 env0 heq
  simp only [evalProg, evalInstr, execIntDrop, st0, env0, HeapState.empty, updHeap] at heq
  have hheap := congrArg (fun o => o.bind (fun p => p.2.heap 0)) heq
  simp only [Option.bind_some, beq_self_eq_true, ite_true, Nat.le_refl] at hheap
  cases hheap

/-! ============================================================================
    Part 7: Concrete Cryptographic Prime Instantiations & Executable Witnesses
    ============================================================================ -/

/-- ML-KEM / Kyber prime `q = 3329`, `R = 2^16 = 65536`, `negQInv = 3327`. -/
def kyberMontParams : MontParams where
  q       := 3329
  rBits   := 16
  negQInv := 3327
  hq_pos  := by decide
  hq_odd  := by decide
  hr_pos  := by decide
  hr_le   := by decide
  hq_lt_R := by decide
  hinv_lo := by decide
  hinv_hi := by decide
  hinv_eq := by decide
  hqr_cap := by decide

/-- Falcon NTT prime `q = 12289`, `R = 2^16 = 65536`, `negQInv = 12287`. -/
def falconMontParams : MontParams where
  q       := 12289
  rBits   := 16
  negQInv := 12287
  hq_pos  := by decide
  hq_odd  := by decide
  hr_pos  := by decide
  hr_le   := by decide
  hq_lt_R := by decide
  hinv_lo := by decide
  hinv_hi := by decide
  hinv_eq := by decide
  hqr_cap := by decide

/-- ML-DSA / FIPS 204 / Dilithium prime `q = 8380417`, `R = 2^24 = 16777216`, `negQInv = 8380415`. -/
def dilithiumMontParams : MontParams where
  q       := 8380417
  rBits   := 24
  negQInv := 8380415
  hq_pos  := by decide
  hq_odd  := by decide
  hr_pos  := by decide
  hr_le   := by decide
  hq_lt_R := by decide
  hinv_lo := by decide
  hinv_hi := by decide
  hinv_eq := by decide
  hqr_cap := by decide

/-- 28-bit NTT prime `q = 167772161 = 5 * 2^25 + 1`, `R = 2^28 = 268435456`, `negQInv = 167772159`. -/
def ntt28MontParams : MontParams where
  q       := 167772161
  rBits   := 28
  negQInv := 167772159
  hq_pos  := by decide
  hq_odd  := by decide
  hr_pos  := by decide
  hr_le   := by decide
  hq_lt_R := by decide
  hinv_lo := by decide
  hinv_hi := by decide
  hinv_eq := by decide
  hqr_cap := by decide

/-- Witness 1: Kyber Montgomery multiplication bit-exactness & congruence. -/
theorem witness_kyber_montMul :
    (bv64MontRedc kyberMontParams (BitVec.ofInt 64 2000 * BitVec.ofInt 64 1500)).toInt =
      montMul kyberMontParams 2000 1500 ∧
    (montMul kyberMontParams 2000 1500 * kyberMontParams.R) % kyberMontParams.q =
      (2000 * 1500) % kyberMontParams.q := by
  decide

/-- Witness 2: Dilithium (`q = 8380417`) Montgomery multiplication bit-exactness & congruence. -/
theorem witness_dilithium_montMul :
    (bv64MontRedc dilithiumMontParams (BitVec.ofInt 64 7000000 * BitVec.ofInt 64 6000000)).toInt =
      montMul dilithiumMontParams 7000000 6000000 ∧
    (montMul dilithiumMontParams 7000000 6000000 * dilithiumMontParams.R) % dilithiumMontParams.q =
      (7000000 * 6000000) % dilithiumMontParams.q := by
  decide

/-- Witness 3: 28-bit NTT prime (`q = 167772161`) Montgomery multiplication stays `< 2^59`. -/
theorem witness_ntt28_montMul :
    (bv64MontRedc ntt28MontParams (BitVec.ofInt 64 100000000 * BitVec.ofInt 64 150000000)).toInt =
      montMul ntt28MontParams 100000000 150000000 ∧
    (montMul ntt28MontParams 100000000 150000000 * ntt28MontParams.R) % ntt28MontParams.q =
      (100000000 * 150000000) % ntt28MontParams.q := by
  decide

/-- Witness 4: End-to-end concrete IR program combining bitmask narrowing (`& 0x3FFF`),
    modular reduction (`% 3329`), bounded product (`*`), Kyber Montgomery multiply, and
    `s1_int_dup` / `s1_int_drop`: `optProg` strips all overflow checks and elides all RC ops! -/
def sampleModularProg : List IrInstr :=
  [ .constI64 0 123456789
  , .andMask 1 0 16383 true
  , .intDup 1
  , .modPos 2 1 3329 true
  , .constI64 3 2500
  , .montMul 4 2 3 kyberMontParams true
  , .mul 5 2 3 true
  , .intDrop 1
  , .intDrop 2
  , .intDrop 4
  , .intDrop 5
  ]

theorem witness_sampleModularProg_rc_elided_and_unchecked :
    let opt := optProg (fun _ => .top) sampleModularProg
    (opt.filter (fun i => match i with | .intDup _ | .intDrop _ => true | _ => false)).length = 0 ∧
    (opt.filter (fun i => match i with
      | .add _ _ _ true | .sub _ _ _ true | .mul _ _ _ true
      | .andMask _ _ _ true | .modPos _ _ _ true | .montMul _ _ _ _ true => true
      | _ => false)).length = 0 := by
  decide

/-- Witness 5: Concrete execution of `sampleModularProg` after `optProg` produces exact
    return values matching `evalProgMath` with zero BigInt heap allocations. -/
theorem witness_sampleModularProg_exec_exact :
    let env0 : RegEnv := fun _ => .small 0#64
    let menv0 : MathEnv := fun _ => 0
    (match evalProg (optProg (fun _ => .top) sampleModularProg) env0 HeapState.empty,
           evalProgMath sampleModularProg menv0 with
     | some (env', st'), some menv' =>
       st'.nextId == 0 &&
       (valToInt st'.heap (env' 4) == some (menv' 4)) &&
       (valToInt st'.heap (env' 5) == some (menv' 5))
     | _, _ => false) = true := by
  decide

/-- Witness 6: `@cryptosafe` function preserves all checks and RC instructions untouched. -/
theorem witness_cryptosafe_preserved :
    let fn : IrFn := { body := sampleModularProg, retReg := 4, cryptosafe := true }
    (optFn (fun _ => .top) fn).body.length = sampleModularProg.length := by
  rfl

end ZedVerify.UnboxedI64ModularRangeSound
