/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Bitmask-Bounded & Right-Shift-Bounded BigInt Overflow Guard Elimination (`ir_opt_bigint_elim`)
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/BitmaskBigIntElimSound.lean

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (zero `sorry`, zero custom `axiom`, zero `admit`,
  zero `native_decide`, zero `unsafe`, zero `implemented_by`, zero `extern`,
  zero `partial`, zero `Lean.ofReduceBool`) covering:

    Part 1 — Signed 64-Bit (`i64`) Constants, BigInt Tag Disjointness & Representation
      - `I64_MIN`, `I64_MAX`, `SAFE_I62_MIN`, `SAFE_I62_MAX`, `U32_MASK`, `U32_MAX`
      - `BIGINT_TAG_MASK`, `BIGINT_TAG_VAL` (matching `ir_opt_bigint_elim_facts.zed`)
      - `bitvec64_toInt_eq_toNat_of_lt_half`, `bitvec64_nonneg_iff_toNat_lt_half`
      - `inSafeI62_implies_fitsI64`, `inU32_implies_inSafeI62`, `inU32_implies_fitsI64`
      - `inSafeI62_disjoint_bigint_tag` (every safe `i62` / `u32` word is tag-disjoint from BigInt)

    Part 2 — Bitmask (`& 0xFFFFFFFF`, general `& mask`) & Non-Negative Right-Shift Bounds
      - `bitvec64_and_toNat_le_left`, `bitvec64_and_toNat_le_right`
      - `bitvec64_and_u32_toNat_lt`, `bitvec64_and_u32_toInt_inU32`, `bitvec64_and_u32_inSafeI62`
      - `bitvec64_and_mask_nonneg_bounds` (general non-negative mask `mask.toNat ≤ M < 2^63`)
      - `bitvec64_nonneg_ushr_toNat_lt` (non-negative `x >>> k` lies in `[0, 2^(63 - k))`)
      - `bitvec64_nonneg_ushr_31_u32` (non-negative `x >>> k` with `k ≥ 31` is `u32`-bounded)
      - `bitvec64_ushr_ge_2_safe_i62` (any `x >>> k` with `2 ≤ k ≤ 63` lies in `inSafeI62`)
      - `bitvec64_ushr_32_u32` (any `x >>> 32` is `u32`-bounded)
      - `bitvec64_nonneg_sar_eq_ushr`, `bitvec64_nonneg_sar_toNat_lt`, `bitvec64_nonneg_sar_31_u32`

    Part 3 — Exact Signed 64-Bit Overflow-Freedom for `+`, `-`, `^`, `|`, `&`, `<< r` (`r ≤ 31`)
      - Exact `BitVec 64` vs mathematical `Int` agreement (`add`, `sub`, `shl`)
      - `u32_add_no_overflow`, `u32_sub_no_overflow`
      - `u32_xor_no_overflow`, `u32_or_no_overflow`, `u32_and_no_overflow`
      - `u32_shl_no_overflow` (for all `r ≤ 31`, exact match and `fitsI64`), `u32_shl_30_inSafeI62`
      - `nonneg_shr_add_no_overflow`, `nonneg_shr_sub_no_overflow` (for `k ≥ 1`)
      - `nonneg_shr_bitwise_no_overflow` (`&`, `|`, `^` for `k ≥ 1`)
      - `nonneg_shr_shl_no_overflow` (for `r ≤ k`, subsuming `k ≥ 31, r ≤ 31`)
      - `bitmask_u32_all_six_ops_sound` (bundled theorem for `& 0xFFFFFFFF` values)
      - `nonneg_sar_31_all_six_ops_sound` (bundled theorem for non-negative `sar k`, `k ≥ 31`)
      - `u32_rotl_no_overflow` (SHA-256 / ChaCha20 32-bit rotate pattern)

    Part 4 — Operational Semantics of Checked BigInt IR vs. Guard-Eliminated IR (`ir_opt_bigint_elim`)
      - Concrete runtime values `RtVal` (`.small (BitVec 64)` vs `.bigint Int`)
      - SSA instruction set (`constI64`, `binOp`, `shl`, `ushr`, `sar`, `rcGuard`)
      - Checked operational semantics (exact math `Int` + overflow promotion to `.bigint` + RC guard)
      - Unchecked operational semantics (raw 64-bit two's-complement ALU, stripped RC guards)
      - Abstract domain `BoundFact`, forward transfer `transferInstr`, pass `optBigIntElim`
      - `transferInstr_sound`, `optInstr_sound`, `ir_opt_bigint_elim_sound`
      - `ir_opt_bigint_elim_preserves_reg` (end-to-end simulation over arbitrary SSA programs)

    Part 5 — Explicit Fail-Closed Negative-Control Counterexamples (`¬ ...`)
      - `neg_ctrl_unmasked_add_overflows_i64` (`I64_MAX + 1`)
      - `neg_ctrl_unmasked_sub_overflows_i64` (`I64_MIN - 1`)
      - `neg_ctrl_unmasked_shl1_overflows_i64` (`2^62 << 1`)
      - `neg_ctrl_u32_shl32_overflows_i64` (`0x80000000 << 32`, sharpness of `r ≤ 31`)
      - `neg_ctrl_33bit_shl31_overflows_i64` (`2^32 << 31`, sharpness of `& 0xFFFFFFFF`)
      - `neg_ctrl_neg_sar31_not_nonneg` (`(-1).sshiftRight 31 = -1`, necessity of non-negativity)
      - `neg_ctrl_unmasked_elim_diverges_semantics` (end-to-end IR divergence without mask)

    Part 6 — Executable Kernel-Checked Boundary Witnesses (`decide`)

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/BitmaskBigIntElimSound.lean
-/

namespace ZedVerify.BitmaskBigIntElimSound

/-! ============================================================================
    Part 1: Machine Constants, `BitVec 64` Representation & BigInt Tag Disjointness
    ============================================================================ -/

/-- Minimum signed 64-bit integer: `-2^63`. -/
def I64_MIN : Int := -(2 ^ 63)

/-- Maximum signed 64-bit integer: `2^63 - 1`. -/
def I64_MAX : Int := 2 ^ 63 - 1

/-- Lower bound of Zed's safe `i62` interval (`-BI_K[#safe] = -(2^62 - 1)`). -/
def SAFE_I62_MIN : Int := -(2 ^ 62 - 1)

/-- Upper bound of Zed's safe `i62` interval (`BI_K[#safe] = 4611686018427387903 = 2^62 - 1`). -/
def SAFE_I62_MAX : Int := 2 ^ 62 - 1

/-- Unsigned 32-bit mask `0xFFFFFFFF = 2^32 - 1` as a `Nat`. -/
def U32_MASK_NAT : Nat := 0xFFFFFFFF

/-- Unsigned 32-bit mask `0xFFFFFFFF` as a `BitVec 64`. -/
def U32_MASK : BitVec 64 := BitVec.ofNat 64 0xFFFFFFFF

/-- Unsigned 32-bit maximum as a mathematical `Int`: `2^32 - 1`. -/
def U32_MAX : Int := 2 ^ 32 - 1

/-- BigInt NaN/sentinel tag mask (`BI_K[#bm] = -16777216 = 0xFFFFFFFFFF000000`). -/
def BIGINT_TAG_MASK : BitVec 64 := BitVec.ofInt 64 (-16777216)

/-- BigInt NaN/sentinel tag value (`BI_K[#bt] = 6504680288289816576 = 0x5A45440000000000`). -/
def BIGINT_TAG_VAL : BitVec 64 := BitVec.ofNat 64 6504680288289816576

/-- Exact signed 64-bit representability predicate: `-2^63 ≤ x ≤ 2^63 - 1`. -/
def fitsI64 (x : Int) : Prop :=
  I64_MIN ≤ x ∧ x ≤ I64_MAX

/-- Zed's `in_safe_i62` predicate: `-(2^62 - 1) ≤ x ≤ 2^62 - 1`. -/
def inSafeI62 (x : Int) : Prop :=
  SAFE_I62_MIN ≤ x ∧ x ≤ SAFE_I62_MAX

/-- Unsigned 32-bit range predicate: `0 ≤ x ≤ 2^32 - 1`. -/
def inU32 (x : Int) : Prop :=
  0 ≤ x ∧ x ≤ U32_MAX

/-- Decidability of `fitsI64` so runtime overflow guards are executable. -/
instance (x : Int) : Decidable (fitsI64 x) := by
  unfold fitsI64
  infer_instance

theorem inSafeI62_implies_fitsI64 {x : Int} (h : inSafeI62 x) : fitsI64 x := by
  unfold inSafeI62 SAFE_I62_MIN SAFE_I62_MAX at h
  unfold fitsI64 I64_MIN I64_MAX
  omega

theorem inU32_implies_inSafeI62 {x : Int} (h : inU32 x) : inSafeI62 x := by
  unfold inU32 U32_MAX at h
  unfold inSafeI62 SAFE_I62_MIN SAFE_I62_MAX
  omega

theorem inU32_implies_fitsI64 {x : Int} (h : inU32 x) : fitsI64 x :=
  inSafeI62_implies_fitsI64 (inU32_implies_inSafeI62 h)

theorem bitvec64_toInt_eq_toNat_of_lt_half (w : BitVec 64) (h : w.toNat < 2 ^ 63) :
    w.toInt = (w.toNat : Int) := by
  rw [BitVec.toInt_eq_toNat_cond]
  split
  · rfl
  · omega

theorem bitvec64_nonneg_iff_toNat_lt_half (w : BitVec 64) :
    0 ≤ w.toInt ↔ w.toNat < 2 ^ 63 := by
  rw [BitVec.toInt_eq_toNat_cond]
  have hlt := w.isLt
  split <;> omega

theorem bitvec64_ofInt_toInt_of_fitsI64 {z : Int} (h : fitsI64 z) :
    (BitVec.ofInt 64 z).toInt = z := by
  unfold fitsI64 I64_MIN I64_MAX at h
  rw [BitVec.toInt_ofInt]
  rw [Int.bmod_eq_of_le_mul_two] <;> omega

theorem bitvec64_toInt_fitsI64 (w : BitVec 64) : fitsI64 w.toInt := by
  unfold fitsI64 I64_MIN I64_MAX
  rw [BitVec.toInt_eq_toNat_cond]
  have hlt := w.isLt
  split <;> omega

theorem bitvec64_ofInt_toNat_of_nonneg {z : Int} (h0 : 0 ≤ z) (hlt : z < 2 ^ 63) :
    (BitVec.ofInt 64 z).toNat = z.toNat := by
  have hfits : fitsI64 z := by
    unfold fitsI64 I64_MIN I64_MAX
    omega
  have hti : (BitVec.ofInt 64 z).toInt = z := bitvec64_ofInt_toInt_of_fitsI64 hfits
  have hnn : 0 ≤ (BitVec.ofInt 64 z).toInt := by omega
  have hnatlt : (BitVec.ofInt 64 z).toNat < 2 ^ 63 :=
    (bitvec64_nonneg_iff_toNat_lt_half _).mp hnn
  have heq : (BitVec.ofInt 64 z).toInt = ((BitVec.ofInt 64 z).toNat : Int) :=
    bitvec64_toInt_eq_toNat_of_lt_half _ hnatlt
  omega

/-- Helper: if `a < 2^i`, then bit `i` of `a` is `false`. -/
private theorem nat_testBit_false_of_lt {a i : Nat} (h : a < 2 ^ i) :
    Nat.testBit a i = false := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  rw [Nat.div_eq_of_lt h]
  rfl

/-- Helper: masking any `BitVec 64` with `BIGINT_TAG_MASK` clears the low 24 bits,
    preserving the upper 40 bits `(w.toNat / 2^24) * 2^24`. -/
private theorem and_bigint_mask_div (w : BitVec 64) :
    (w &&& BIGINT_TAG_MASK).toNat = (w.toNat / 2 ^ 24) * 2 ^ 24 := by
  have hmask : BIGINT_TAG_MASK.toNat = (2 ^ 40 - 1) * 2 ^ 24 := by decide
  rw [BitVec.toNat_and, hmask]
  have hlt := w.isLt
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases hi : i < 24
  · have h1 : Nat.testBit ((2 ^ 40 - 1) * 2 ^ 24) i = false := by
      rw [← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
      have : ¬ (24 ≤ i) := by omega
      simp [this]
    have h2 : Nat.testBit ((w.toNat / 2 ^ 24) * 2 ^ 24) i = false := by
      rw [← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
      have : ¬ (24 ≤ i) := by omega
      simp [this]
    rw [h1, h2, Bool.and_false]
  · have hge : 24 ≤ i := by omega
    have h2 : Nat.testBit ((w.toNat / 2 ^ 24) * 2 ^ 24) i = Nat.testBit w.toNat i := by
      rw [← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
      simp only [decide_eq_true hge, Bool.true_and]
      rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
      have : 24 + (i - 24) = i := by omega
      rw [this]
    by_cases hi64 : i < 64
    · have h1 : Nat.testBit ((2 ^ 40 - 1) * 2 ^ 24) i = true := by
        rw [← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
        simp only [decide_eq_true hge, Bool.true_and]
        rw [Nat.testBit_two_pow_sub_one]
        simp [show i - 24 < 40 by omega]
      rw [h1, h2, Bool.and_true]
    · have ha0 : Nat.testBit w.toNat i = false :=
        nat_testBit_false_of_lt (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega)))
      rw [ha0, h2, ha0, Bool.false_and]

/-- Every `BitVec 64` whose signed value lies in `inSafeI62` (`[-(2^62 - 1), 2^62 - 1]`)
    is guaranteed tag-disjoint from Zed's BigInt sentinel prefix `0x5A45440000000000`.
    This justifies `nb = 1` (`non_bi`) in `ir_opt_bigint_elim_facts.zed`. -/
theorem inSafeI62_disjoint_bigint_tag (w : BitVec 64) (h : inSafeI62 w.toInt) :
    (w &&& BIGINT_TAG_MASK) ≠ BIGINT_TAG_VAL := by
  intro heq
  have hnat : (w &&& BIGINT_TAG_MASK).toNat = BIGINT_TAG_VAL.toNat :=
    congrArg BitVec.toNat heq
  rw [and_bigint_mask_div] at hnat
  have htv : BIGINT_TAG_VAL.toNat = 6504680288289816576 := by decide
  rw [htv] at hnat
  unfold inSafeI62 SAFE_I62_MIN SAFE_I62_MAX at h
  rw [BitVec.toInt_eq_toNat_cond] at h
  have hlt := w.isLt
  split at h <;> omega

/-! ============================================================================
    Part 2: Bitmask (`& 0xFFFFFFFF`, general `& mask`) & Right-Shift Range Lemmas
    ============================================================================ -/

theorem bitvec64_and_toNat_le_left (a b : BitVec 64) :
    (a &&& b).toNat ≤ a.toNat := by
  rw [BitVec.toNat_and]
  exact Nat.and_le_left

theorem bitvec64_and_toNat_le_right (a b : BitVec 64) :
    (a &&& b).toNat ≤ b.toNat := by
  rw [BitVec.toNat_and]
  exact Nat.and_le_right

/-- Masking any 64-bit word with `0xFFFFFFFF` yields a value strictly below `2^32`. -/
theorem bitvec64_and_u32_toNat_lt (x : BitVec 64) :
    (x &&& U32_MASK).toNat < 2 ^ 32 := by
  have hle : (x &&& U32_MASK).toNat ≤ U32_MASK.toNat := bitvec64_and_toNat_le_right x U32_MASK
  have hmask : U32_MASK.toNat = 2 ^ 32 - 1 := by decide
  omega

/-- Commutative form: `(0xFFFFFFFF &&& x).toNat < 2^32`. -/
theorem bitvec64_u32_and_toNat_lt (x : BitVec 64) :
    (U32_MASK &&& x).toNat < 2 ^ 32 := by
  have hle : (U32_MASK &&& x).toNat ≤ U32_MASK.toNat := bitvec64_and_toNat_le_left U32_MASK x
  have hmask : U32_MASK.toNat = 2 ^ 32 - 1 := by decide
  omega

/-- Masking any 64-bit word with `0xFFFFFFFF` produces a non-negative signed `i64`
    whose mathematical value lies in `[0, 2^32 - 1]`. -/
theorem bitvec64_and_u32_toInt_inU32 (x : BitVec 64) :
    inU32 (x &&& U32_MASK).toInt := by
  have hlt : (x &&& U32_MASK).toNat < 2 ^ 32 := bitvec64_and_u32_toNat_lt x
  have hhalf : (x &&& U32_MASK).toNat < 2 ^ 63 := by omega
  rw [bitvec64_toInt_eq_toNat_of_lt_half _ hhalf]
  unfold inU32 U32_MAX
  omega

theorem bitvec64_and_u32_inSafeI62 (x : BitVec 64) :
    inSafeI62 (x &&& U32_MASK).toInt :=
  inU32_implies_inSafeI62 (bitvec64_and_u32_toInt_inU32 x)

/-- General non-negative mask bound matching `eval_bitwise` (`op == IR[#and]`):
    if `mask.toNat ≤ M` with `M < 2^63`, then `(x &&& mask).toInt ∈ [0, M]`. -/
theorem bitvec64_and_mask_nonneg_bounds (x mask : BitVec 64) (M : Nat)
    (hm : mask.toNat ≤ M) (hM : M < 2 ^ 63) :
    0 ≤ (x &&& mask).toInt ∧ (x &&& mask).toInt ≤ (M : Int) := by
  have hle : (x &&& mask).toNat ≤ M := Nat.le_trans (bitvec64_and_toNat_le_right x mask) hm
  have hhalf : (x &&& mask).toNat < 2 ^ 63 := Nat.lt_of_le_of_lt hle hM
  rw [bitvec64_toInt_eq_toNat_of_lt_half _ hhalf]
  omega

/-- Logical right shift of a non-negative `BitVec 64` by `k ≤ 63` bits is strictly
    less than `2^(63 - k)`. -/
theorem bitvec64_nonneg_ushr_toNat_lt (x : BitVec 64) (k : Nat)
    (hnn : 0 ≤ x.toInt) (hk : k ≤ 63) :
    (x >>> k).toNat < 2 ^ (63 - k) := by
  have hx : x.toNat < 2 ^ 63 := (bitvec64_nonneg_iff_toNat_lt_half x).mp hnn
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k)]
  rw [← Nat.pow_add]
  have heq : 63 - k + k = 63 := by omega
  rw [heq]
  exact hx

/-- Logical right shift of a non-negative `BitVec 64` by `k ≤ 63` bits preserves
    non-negativity and exact mathematical `toInt = toNat`. -/
theorem bitvec64_nonneg_ushr_toInt_eq_toNat (x : BitVec 64) (k : Nat)
    (hnn : 0 ≤ x.toInt) (hk : k ≤ 63) :
    (x >>> k).toInt = ((x >>> k).toNat : Int) := by
  have hlt := bitvec64_nonneg_ushr_toNat_lt x k hnn hk
  have hpow : 2 ^ (63 - k) ≤ 2 ^ 63 := Nat.pow_le_pow_right (by omega) (by omega)
  exact bitvec64_toInt_eq_toNat_of_lt_half _ (Nat.lt_of_lt_of_le hlt hpow)

/-- Logical right shift of a non-negative `BitVec 64` by `k ≥ 31` (`k ≤ 63`) is `u32`-bounded. -/
theorem bitvec64_nonneg_ushr_31_u32 (x : BitVec 64) (k : Nat)
    (hnn : 0 ≤ x.toInt) (hk1 : 31 ≤ k) (hk2 : k ≤ 63) :
    (x >>> k).toNat < 2 ^ 32 ∧ inU32 (x >>> k).toInt := by
  have hlt := bitvec64_nonneg_ushr_toNat_lt x k hnn hk2
  have hpow : 2 ^ (63 - k) ≤ 2 ^ 32 := Nat.pow_le_pow_right (by omega) (by omega)
  have hu32 : (x >>> k).toNat < 2 ^ 32 := Nat.lt_of_lt_of_le hlt hpow
  refine ⟨hu32, ?_⟩
  rw [bitvec64_nonneg_ushr_toInt_eq_toNat x k hnn hk2]
  unfold inU32 U32_MAX
  omega

/-- Logical right shift of ANY `BitVec 64` (even negative!) by `2 ≤ k ≤ 63` lies in `inSafeI62`.
    Matches `ir_opt_bigint_elim_facts.zed` line 242 (`lo1 >= 2`). -/
theorem bitvec64_ushr_ge_2_safe_i62 (x : BitVec 64) (k : Nat)
    (hk1 : 2 ≤ k) (hk2 : k ≤ 63) :
    (x >>> k).toNat < 2 ^ (64 - k) ∧ inSafeI62 (x >>> k).toInt := by
  have hx := x.isLt
  have hlt : (x >>> k).toNat < 2 ^ (64 - k) := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k)]
    rw [← Nat.pow_add]
    have heq : 64 - k + k = 64 := by omega
    rw [heq]
    exact hx
  have hpow : 2 ^ (64 - k) ≤ 2 ^ 62 := Nat.pow_le_pow_right (by omega) (by omega)
  have h62 : (x >>> k).toNat < 2 ^ 62 := Nat.lt_of_lt_of_le hlt hpow
  refine ⟨hlt, ?_⟩
  have hhalf : (x >>> k).toNat < 2 ^ 63 := by omega
  rw [bitvec64_toInt_eq_toNat_of_lt_half _ hhalf]
  unfold inSafeI62 SAFE_I62_MIN SAFE_I62_MAX
  omega

/-- Logical right shift of ANY `BitVec 64` by `32` bits is `u32`-bounded (`< 2^32`). -/
theorem bitvec64_ushr_32_u32 (x : BitVec 64) :
    (x >>> 32).toNat < 2 ^ 32 ∧ inU32 (x >>> 32).toInt := by
  have h := bitvec64_ushr_ge_2_safe_i62 x 32 (by omega) (by omega)
  have hu32 : (x >>> 32).toNat < 2 ^ 32 := h.1
  refine ⟨hu32, ?_⟩
  have hhalf : (x >>> 32).toNat < 2 ^ 63 := by omega
  rw [bitvec64_toInt_eq_toNat_of_lt_half _ hhalf]
  unfold inU32 U32_MAX
  omega

/-- For any non-negative `BitVec 64`, arithmetic right shift (`sshiftRight` / `sar`)
    coincides bit-for-bit with logical right shift (`>>>`). -/
theorem bitvec64_nonneg_sar_eq_ushr (x : BitVec 64) (k : Nat) (hnn : 0 ≤ x.toInt) :
    x.sshiftRight k = x >>> k := by
  have hmsb : x.msb = false := by
    rw [BitVec.msb_eq_toInt]
    exact decide_eq_false (by omega)
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_sshiftRight, BitVec.getLsbD_ushiftRight]
  have hge64 : ¬ (64 ≤ i) := by omega
  by_cases hsum : k + i < 64
  · simp [hge64, hsum]
  · have hlt64 : x.getLsbD (k + i) = false := BitVec.getLsbD_of_ge x (k + i) (by omega)
    simp [hge64, hsum, hmsb, hlt64]

theorem bitvec64_nonneg_sar_toNat_lt (x : BitVec 64) (k : Nat)
    (hnn : 0 ≤ x.toInt) (hk : k ≤ 63) :
    (x.sshiftRight k).toNat < 2 ^ (63 - k) := by
  rw [bitvec64_nonneg_sar_eq_ushr x k hnn]
  exact bitvec64_nonneg_ushr_toNat_lt x k hnn hk

theorem bitvec64_nonneg_sar_31_u32 (x : BitVec 64) (k : Nat)
    (hnn : 0 ≤ x.toInt) (hk1 : 31 ≤ k) (hk2 : k ≤ 63) :
    (x.sshiftRight k).toNat < 2 ^ 32 ∧ inU32 (x.sshiftRight k).toInt := by
  rw [bitvec64_nonneg_sar_eq_ushr x k hnn]
  exact bitvec64_nonneg_ushr_31_u32 x k hnn hk1 hk2

/-! ============================================================================
    Part 3: Overflow-Freedom for `+`, `-`, `^`, `|`, `&`, `<< r` (`r ≤ 31`)
    ============================================================================ -/

/-- Exact signed 64-bit addition: if `a.toInt + b.toInt` fits in `i64`, then
    two's-complement `a + b` agrees with mathematical addition with zero overflow. -/
theorem bitvec64_add_toInt_exact (a b : BitVec 64) (h : fitsI64 (a.toInt + b.toInt)) :
    (a + b).toInt = a.toInt + b.toInt := by
  have heq : a + b = BitVec.ofInt 64 (a.toInt + b.toInt) := by
    apply BitVec.eq_of_toInt_eq
    rw [BitVec.toInt_add, BitVec.toInt_ofInt]
  rw [heq, bitvec64_ofInt_toInt_of_fitsI64 h]

/-- Exact signed 64-bit subtraction: if `a.toInt - b.toInt` fits in `i64`, then
    two's-complement `a - b` agrees with mathematical subtraction with zero overflow. -/
theorem bitvec64_sub_toInt_exact (a b : BitVec 64) (h : fitsI64 (a.toInt - b.toInt)) :
    (a - b).toInt = a.toInt - b.toInt := by
  have heq : a - b = BitVec.ofInt 64 (a.toInt - b.toInt) := by
    apply BitVec.eq_of_toInt_eq
    rw [BitVec.toInt_sub, BitVec.toInt_ofInt]
  rw [heq, bitvec64_ofInt_toInt_of_fitsI64 h]

/-- Exact signed 64-bit left shift for non-negative bounded values:
    if `a.toNat * 2^r < 2^63`, then `(a <<< r)` does not overflow signed `i64`
    and `(a <<< r).toInt = a.toInt * 2^r`. -/
theorem bitvec64_shl_toInt_exact (a : BitVec 64) (r : Nat)
    (h : a.toNat * 2 ^ r < 2 ^ 63) :
    fitsI64 (a.toInt * (2 ^ r : Int)) ∧
    (a <<< r).toInt = a.toInt * (2 ^ r : Int) ∧
    (a <<< r).toNat = a.toNat * 2 ^ r := by
  have ha_lt : a.toNat < 2 ^ 63 := by
    have hpow : 1 ≤ 2 ^ r := Nat.two_pow_pos r
    have : a.toNat ≤ a.toNat * 2 ^ r := Nat.le_mul_of_pos_right a.toNat hpow
    omega
  have ha_int : a.toInt = (a.toNat : Int) := bitvec64_toInt_eq_toNat_of_lt_half a ha_lt
  have hshl_nat : (a <<< r).toNat = a.toNat * 2 ^ r := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by omega)
  have hshl_lt : (a <<< r).toNat < 2 ^ 63 := by
    rw [hshl_nat]
    exact h
  have hshl_int : (a <<< r).toInt = ((a <<< r).toNat : Int) :=
    bitvec64_toInt_eq_toNat_of_lt_half _ hshl_lt
  have hcast : ((a.toNat * 2 ^ r : Nat) : Int) = (a.toNat : Int) * (2 ^ r : Int) := by
    rw [Int.natCast_mul, Int.natCast_pow]
    rfl
  have hfits : fitsI64 (a.toInt * (2 ^ r : Int)) := by
    rw [ha_int, ← hcast]
    unfold fitsI64 I64_MIN I64_MAX
    omega
  refine ⟨hfits, ?_, hshl_nat⟩
  rw [hshl_int, hshl_nat, ha_int, hcast]

/-- General bitwise closure lemma: if `a.toNat < 2^n` and `b.toNat < 2^n` with `n ≤ 63`,
    then `a &&& b`, `a ||| b`, and `a ^^^ b` all stay strictly below `2^n` and hence
    cannot overflow signed 64-bit `i64`. -/
theorem bitvec64_bitwise_closed_lt_two_pow (a b : BitVec 64) (n : Nat)
    (ha : a.toNat < 2 ^ n) (hb : b.toNat < 2 ^ n) (hn : n ≤ 63) :
    (a &&& b).toNat < 2 ^ n ∧
    (a ||| b).toNat < 2 ^ n ∧
    (a ^^^ b).toNat < 2 ^ n ∧
    fitsI64 (a &&& b).toInt ∧
    fitsI64 (a ||| b).toInt ∧
    fitsI64 (a ^^^ b).toInt := by
  have hand : (a &&& b).toNat < 2 ^ n :=
    Nat.lt_of_le_of_lt (bitvec64_and_toNat_le_left a b) ha
  have hor : (a ||| b).toNat < 2 ^ n := by
    rw [BitVec.toNat_or]
    exact Nat.or_lt_two_pow ha hb
  have hxor : (a ^^^ b).toNat < 2 ^ n := by
    rw [BitVec.toNat_xor]
    exact Nat.xor_lt_two_pow ha hb
  have _ : 2 ^ n ≤ 2 ^ 63 := Nat.pow_le_pow_right (by omega) hn
  refine ⟨hand, hor, hxor,
    bitvec64_toInt_fitsI64 (a &&& b),
    bitvec64_toInt_fitsI64 (a ||| b),
    bitvec64_toInt_fitsI64 (a ^^^ b)⟩

/-! --- Section 3A: `u32`-bounded values (`< 2^32`, e.g. from `& 0xFFFFFFFF`) --- -/

/-- Addition of two `u32`-bounded values never overflows `i64` (stays in `[0, 2^33 - 2] ⊆ inSafeI62`). -/
theorem u32_add_no_overflow (a b : BitVec 64)
    (ha : a.toNat < 2 ^ 32) (hb : b.toNat < 2 ^ 32) :
    fitsI64 (a.toInt + b.toInt) ∧
    inSafeI62 (a.toInt + b.toInt) ∧
    (a + b).toInt = a.toInt + b.toInt ∧
    (a + b).toNat < 2 ^ 33 := by
  have ha_int := bitvec64_toInt_eq_toNat_of_lt_half a (by omega)
  have hb_int := bitvec64_toInt_eq_toNat_of_lt_half b (by omega)
  have hsafe : inSafeI62 (a.toInt + b.toInt) := by
    rw [ha_int, hb_int]
    unfold inSafeI62 SAFE_I62_MIN SAFE_I62_MAX
    omega
  have hfits : fitsI64 (a.toInt + b.toInt) := inSafeI62_implies_fitsI64 hsafe
  have hexact : (a + b).toInt = a.toInt + b.toInt := bitvec64_add_toInt_exact a b hfits
  have hnat : (a + b).toNat < 2 ^ 33 := by
    rw [BitVec.toNat_add]
    have hmod : (a.toNat + b.toNat) % 2 ^ 64 = a.toNat + b.toNat :=
      Nat.mod_eq_of_lt (by omega)
    omega
  exact ⟨hfits, hsafe, hexact, hnat⟩

/-- Subtraction of two `u32`-bounded values never overflows `i64`
    (stays in `[-(2^32 - 1), 2^32 - 1] ⊆ inSafeI62`). -/
theorem u32_sub_no_overflow (a b : BitVec 64)
    (ha : a.toNat < 2 ^ 32) (hb : b.toNat < 2 ^ 32) :
    fitsI64 (a.toInt - b.toInt) ∧
    inSafeI62 (a.toInt - b.toInt) ∧
    (a - b).toInt = a.toInt - b.toInt := by
  have ha_int := bitvec64_toInt_eq_toNat_of_lt_half a (by omega)
  have hb_int := bitvec64_toInt_eq_toNat_of_lt_half b (by omega)
  have hsafe : inSafeI62 (a.toInt - b.toInt) := by
    rw [ha_int, hb_int]
    unfold inSafeI62 SAFE_I62_MIN SAFE_I62_MAX
    omega
  have hfits : fitsI64 (a.toInt - b.toInt) := inSafeI62_implies_fitsI64 hsafe
  exact ⟨hfits, hsafe, bitvec64_sub_toInt_exact a b hfits⟩

/-- Bitwise XOR of two `u32`-bounded values stays `u32`-bounded (`< 2^32`) and never overflows `i64`. -/
theorem u32_xor_no_overflow (a b : BitVec 64)
    (ha : a.toNat < 2 ^ 32) (hb : b.toNat < 2 ^ 32) :
    (a ^^^ b).toNat < 2 ^ 32 ∧ inU32 (a ^^^ b).toInt ∧ fitsI64 (a ^^^ b).toInt := by
  have h := bitvec64_bitwise_closed_lt_two_pow a b 32 ha hb (by omega)
  have hlt := h.2.2.1
  have hint := bitvec64_toInt_eq_toNat_of_lt_half (a ^^^ b) (by omega)
  refine ⟨hlt, ?_, h.2.2.2.2.2⟩
  rw [hint]
  unfold inU32 U32_MAX
  omega

/-- Bitwise OR of two `u32`-bounded values stays `u32`-bounded (`< 2^32`) and never overflows `i64`. -/
theorem u32_or_no_overflow (a b : BitVec 64)
    (ha : a.toNat < 2 ^ 32) (hb : b.toNat < 2 ^ 32) :
    (a ||| b).toNat < 2 ^ 32 ∧ inU32 (a ||| b).toInt ∧ fitsI64 (a ||| b).toInt := by
  have h := bitvec64_bitwise_closed_lt_two_pow a b 32 ha hb (by omega)
  have hlt := h.2.1
  have hint := bitvec64_toInt_eq_toNat_of_lt_half (a ||| b) (by omega)
  refine ⟨hlt, ?_, h.2.2.2.2.1⟩
  rw [hint]
  unfold inU32 U32_MAX
  omega

/-- Bitwise AND of two `u32`-bounded values stays `u32`-bounded (`< 2^32`) and never overflows `i64`. -/
theorem u32_and_no_overflow (a b : BitVec 64)
    (ha : a.toNat < 2 ^ 32) (hb : b.toNat < 2 ^ 32) :
    (a &&& b).toNat < 2 ^ 32 ∧ inU32 (a &&& b).toInt ∧ fitsI64 (a &&& b).toInt := by
  have h := bitvec64_bitwise_closed_lt_two_pow a b 32 ha hb (by omega)
  have hlt := h.1
  have hint := bitvec64_toInt_eq_toNat_of_lt_half (a &&& b) (by omega)
  refine ⟨hlt, ?_, h.2.2.2.1⟩
  rw [hint]
  unfold inU32 U32_MAX
  omega

/-- Left shift of a `u32`-bounded value by `r ≤ 31` bits NEVER overflows signed 64-bit `i64`:
    `a * 2^r ≤ (2^32 - 1) * 2^31 = 2^63 - 2^31 ≤ 2^63 - 1 = I64_MAX`. -/
theorem u32_shl_no_overflow (a : BitVec 64) (r : Nat)
    (ha : a.toNat < 2 ^ 32) (hr : r ≤ 31) :
    fitsI64 (a.toInt * (2 ^ r : Int)) ∧
    (a <<< r).toInt = a.toInt * (2 ^ r : Int) ∧
    (a <<< r).toNat < 2 ^ 63 := by
  have hpow : 2 ^ r ≤ 2 ^ 31 := Nat.pow_le_pow_right (by omega) hr
  have hprod : a.toNat * 2 ^ r < 2 ^ 63 := by
    have h1 : a.toNat * 2 ^ r ≤ (2 ^ 32 - 1) * 2 ^ 31 :=
      Nat.mul_le_mul (by omega) hpow
    have h2 : (2 ^ 32 - 1) * 2 ^ 31 < 2 ^ 63 := by decide
    exact Nat.lt_of_le_of_lt h1 h2
  have hex := bitvec64_shl_toInt_exact a r hprod
  exact ⟨hex.1, hex.2.1, by rw [hex.2.2]; exact hprod⟩

/-- For `r ≤ 30`, left shift of a `u32`-bounded value even stays inside `inSafeI62`
    (`≤ 2^62 - 2^30 ≤ 2^62 - 1`), guaranteeing BigInt tag disjointness as well. -/
theorem u32_shl_30_inSafeI62 (a : BitVec 64) (r : Nat)
    (ha : a.toNat < 2 ^ 32) (hr : r ≤ 30) :
    inSafeI62 (a <<< r).toInt := by
  have h := u32_shl_no_overflow a r ha (by omega)
  have hpow : 2 ^ r ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hr
  have hprod : a.toNat * 2 ^ r ≤ (2 ^ 32 - 1) * 2 ^ 30 :=
    Nat.mul_le_mul (by omega) hpow
  have hlt62 : (2 ^ 32 - 1) * 2 ^ 30 ≤ 2 ^ 62 - 1 := by decide
  have ha_int := bitvec64_toInt_eq_toNat_of_lt_half a (by omega)
  have hcast : ((a.toNat * 2 ^ r : Nat) : Int) = (a.toNat : Int) * (2 ^ r : Int) := by
    rw [Int.natCast_mul, Int.natCast_pow]
    rfl
  rw [h.2.1, ha_int, ← hcast]
  unfold inSafeI62 SAFE_I62_MIN SAFE_I62_MAX
  omega

/-- Bundled theorem for `& 0xFFFFFFFF`-masked values: all six operations
    `+`, `-`, `^`, `|`, `&`, and `<< r` (`r ≤ 31`) are overflow-free in signed 64-bit `i64`. -/
theorem bitmask_u32_all_six_ops_sound (x y : BitVec 64) (r : Nat) (hr : r ≤ 31) :
    let a := x &&& U32_MASK
    let b := y &&& U32_MASK
    fitsI64 (a.toInt + b.toInt) ∧ (a + b).toInt = a.toInt + b.toInt ∧
    fitsI64 (a.toInt - b.toInt) ∧ (a - b).toInt = a.toInt - b.toInt ∧
    fitsI64 (a ^^^ b).toInt ∧ (a ^^^ b).toNat < 2 ^ 32 ∧
    fitsI64 (a ||| b).toInt ∧ (a ||| b).toNat < 2 ^ 32 ∧
    fitsI64 (a &&& b).toInt ∧ (a &&& b).toNat < 2 ^ 32 ∧
    fitsI64 (a.toInt * (2 ^ r : Int)) ∧ (a <<< r).toInt = a.toInt * (2 ^ r : Int) := by
  intro a b
  have ha : a.toNat < 2 ^ 32 := bitvec64_and_u32_toNat_lt x
  have hb : b.toNat < 2 ^ 32 := bitvec64_and_u32_toNat_lt y
  have hadd := u32_add_no_overflow a b ha hb
  have hsub := u32_sub_no_overflow a b ha hb
  have hxor := u32_xor_no_overflow a b ha hb
  have hor := u32_or_no_overflow a b ha hb
  have hand := u32_and_no_overflow a b ha hb
  have hshl := u32_shl_no_overflow a r ha hr
  exact ⟨hadd.1, hadd.2.2.1, hsub.1, hsub.2.2,
    hxor.2.2, hxor.1, hor.2.2, hor.1, hand.2.2, hand.1,
    hshl.1, hshl.2.1⟩

/-- SHA-256 / ChaCha20 32-bit rotate-left idiom on masked values:
    `(((x & 0xFFFFFFFF) << r) | ((x & 0xFFFFFFFF) >>> (32 - r))) & 0xFFFFFFFF`
    never overflows `i64` for any `r ≤ 31`. -/
theorem u32_rotl_no_overflow (x : BitVec 64) (r : Nat) (hr : r ≤ 31) :
    let a := x &&& U32_MASK
    fitsI64 (a.toInt * (2 ^ r : Int)) ∧
    (a <<< r).toInt = a.toInt * (2 ^ r : Int) ∧
    (a >>> (32 - r)).toNat < 2 ^ 32 ∧
    (((a <<< r) ||| (a >>> (32 - r))) &&& U32_MASK).toNat < 2 ^ 32 := by
  intro a
  have ha : a.toNat < 2 ^ 32 := bitvec64_and_u32_toNat_lt x
  have hshl := u32_shl_no_overflow a r ha hr
  have hshr : (a >>> (32 - r)).toNat < 2 ^ 32 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    exact Nat.lt_of_le_of_lt (Nat.div_le_self a.toNat _) ha
  exact ⟨hshl.1, hshl.2.1, hshr, bitvec64_and_u32_toNat_lt _⟩

/-! --- Section 3B: Non-negative right-shifted values (`x ≥ 0`, `x >>> k` or `x.sshiftRight k`) --- -/

/-- Addition of two non-negative right-shifted values (`k1 ≥ 1`, `k2 ≥ 1`) never overflows `i64`:
    each lies in `[0, 2^62 - 1]`, so their sum lies in `[0, 2^63 - 2] ⊆ fitsI64`. -/
theorem nonneg_shr_add_no_overflow (x y : BitVec 64) (k1 k2 : Nat)
    (hx : 0 ≤ x.toInt) (hy : 0 ≤ y.toInt)
    (hk1 : 1 ≤ k1) (hk1' : k1 ≤ 63) (hk2 : 1 ≤ k2) (hk2' : k2 ≤ 63) :
    fitsI64 ((x >>> k1).toInt + (y >>> k2).toInt) ∧
    ((x >>> k1) + (y >>> k2)).toInt = (x >>> k1).toInt + (y >>> k2).toInt := by
  have h1 := bitvec64_nonneg_ushr_toNat_lt x k1 hx hk1'
  have h2 := bitvec64_nonneg_ushr_toNat_lt y k2 hy hk2'
  have hp1 : 2 ^ (63 - k1) ≤ 2 ^ 62 := Nat.pow_le_pow_right (by omega) (by omega)
  have hp2 : 2 ^ (63 - k2) ≤ 2 ^ 62 := Nat.pow_le_pow_right (by omega) (by omega)
  have hlt1 : (x >>> k1).toNat < 2 ^ 62 := Nat.lt_of_lt_of_le h1 hp1
  have hlt2 : (y >>> k2).toNat < 2 ^ 62 := Nat.lt_of_lt_of_le h2 hp2
  have hi1 := bitvec64_nonneg_ushr_toInt_eq_toNat x k1 hx hk1'
  have hi2 := bitvec64_nonneg_ushr_toInt_eq_toNat y k2 hy hk2'
  have hfits : fitsI64 ((x >>> k1).toInt + (y >>> k2).toInt) := by
    rw [hi1, hi2]
    unfold fitsI64 I64_MIN I64_MAX
    omega
  exact ⟨hfits, bitvec64_add_toInt_exact _ _ hfits⟩

/-- Subtraction of two non-negative right-shifted values (`k1 ≥ 1`, `k2 ≥ 1`) never overflows `i64`
    and stays inside `inSafeI62`. -/
theorem nonneg_shr_sub_no_overflow (x y : BitVec 64) (k1 k2 : Nat)
    (hx : 0 ≤ x.toInt) (hy : 0 ≤ y.toInt)
    (hk1 : 1 ≤ k1) (hk1' : k1 ≤ 63) (hk2 : 1 ≤ k2) (hk2' : k2 ≤ 63) :
    fitsI64 ((x >>> k1).toInt - (y >>> k2).toInt) ∧
    inSafeI62 ((x >>> k1).toInt - (y >>> k2).toInt) ∧
    ((x >>> k1) - (y >>> k2)).toInt = (x >>> k1).toInt - (y >>> k2).toInt := by
  have h1 := bitvec64_nonneg_ushr_toNat_lt x k1 hx hk1'
  have h2 := bitvec64_nonneg_ushr_toNat_lt y k2 hy hk2'
  have hp1 : 2 ^ (63 - k1) ≤ 2 ^ 62 := Nat.pow_le_pow_right (by omega) (by omega)
  have hp2 : 2 ^ (63 - k2) ≤ 2 ^ 62 := Nat.pow_le_pow_right (by omega) (by omega)
  have hlt1 : (x >>> k1).toNat < 2 ^ 62 := Nat.lt_of_lt_of_le h1 hp1
  have hlt2 : (y >>> k2).toNat < 2 ^ 62 := Nat.lt_of_lt_of_le h2 hp2
  have hi1 := bitvec64_nonneg_ushr_toInt_eq_toNat x k1 hx hk1'
  have hi2 := bitvec64_nonneg_ushr_toInt_eq_toNat y k2 hy hk2'
  have hsafe : inSafeI62 ((x >>> k1).toInt - (y >>> k2).toInt) := by
    rw [hi1, hi2]
    unfold inSafeI62 SAFE_I62_MIN SAFE_I62_MAX
    omega
  have hfits := inSafeI62_implies_fitsI64 hsafe
  exact ⟨hfits, hsafe, bitvec64_sub_toInt_exact _ _ hfits⟩

/-- Bitwise `&`, `|`, `^` on non-negative right-shifted values (`k1 ≥ 1`, `k2 ≥ 1`)
    preserve `< 2^62` and never overflow `i64`. -/
theorem nonneg_shr_bitwise_no_overflow (x y : BitVec 64) (k1 k2 : Nat)
    (hx : 0 ≤ x.toInt) (hy : 0 ≤ y.toInt)
    (hk1 : 1 ≤ k1) (hk1' : k1 ≤ 63) (hk2 : 1 ≤ k2) (hk2' : k2 ≤ 63) :
    ((x >>> k1) &&& (y >>> k2)).toNat < 2 ^ 62 ∧
    ((x >>> k1) ||| (y >>> k2)).toNat < 2 ^ 62 ∧
    ((x >>> k1) ^^^ (y >>> k2)).toNat < 2 ^ 62 ∧
    fitsI64 ((x >>> k1) &&& (y >>> k2)).toInt ∧
    fitsI64 ((x >>> k1) ||| (y >>> k2)).toInt ∧
    fitsI64 ((x >>> k1) ^^^ (y >>> k2)).toInt := by
  have h1 := bitvec64_nonneg_ushr_toNat_lt x k1 hx hk1'
  have h2 := bitvec64_nonneg_ushr_toNat_lt y k2 hy hk2'
  have hlt1 : (x >>> k1).toNat < 2 ^ 62 :=
    Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
  have hlt2 : (y >>> k2).toNat < 2 ^ 62 :=
    Nat.lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by omega) (by omega))
  exact bitvec64_bitwise_closed_lt_two_pow (x >>> k1) (y >>> k2) 62 hlt1 hlt2 (by omega)

/-- Left shift of a non-negative right-shifted value `(x >>> k) <<< r` never overflows `i64`
    whenever `r ≤ k` (`k ≤ 63`). In particular, if `k ≥ 31`, any `r ≤ 31` is overflow-free! -/
theorem nonneg_shr_shl_no_overflow (x : BitVec 64) (k r : Nat)
    (hx : 0 ≤ x.toInt) (hk : k ≤ 63) (hr : r ≤ k) :
    fitsI64 ((x >>> k).toInt * (2 ^ r : Int)) ∧
    ((x >>> k) <<< r).toInt = (x >>> k).toInt * (2 ^ r : Int) := by
  have h1 := bitvec64_nonneg_ushr_toNat_lt x k hx hk
  have hprod : (x >>> k).toNat * 2 ^ r < 2 ^ 63 := by
    have hmul : (x >>> k).toNat * 2 ^ r < 2 ^ (63 - k) * 2 ^ r :=
      Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos r)
    rw [← Nat.pow_add] at hmul
    have hpow : 2 ^ (63 - k + r) ≤ 2 ^ 63 := Nat.pow_le_pow_right (by omega) (by omega)
    exact Nat.lt_of_lt_of_le hmul hpow
  have hex := bitvec64_shl_toInt_exact (x >>> k) r hprod
  exact ⟨hex.1, hex.2.1⟩

/-- Arithmetic right-shift (`sar`) counterpart: for non-negative `x` and `31 ≤ k ≤ 63`,
    all six operations `+`, `-`, `^`, `|`, `&`, `<< r` (`r ≤ 31`) are overflow-free in `i64`. -/
theorem nonneg_sar_31_all_six_ops_sound (x y : BitVec 64) (k1 k2 r : Nat)
    (hx : 0 ≤ x.toInt) (hy : 0 ≤ y.toInt)
    (hk1 : 31 ≤ k1) (hk1' : k1 ≤ 63) (hk2 : 31 ≤ k2) (hk2' : k2 ≤ 63) (hr : r ≤ 31) :
    let a := x.sshiftRight k1
    let b := y.sshiftRight k2
    fitsI64 (a.toInt + b.toInt) ∧ (a + b).toInt = a.toInt + b.toInt ∧
    fitsI64 (a.toInt - b.toInt) ∧ (a - b).toInt = a.toInt - b.toInt ∧
    fitsI64 (a ^^^ b).toInt ∧ (a ^^^ b).toNat < 2 ^ 32 ∧
    fitsI64 (a ||| b).toInt ∧ (a ||| b).toNat < 2 ^ 32 ∧
    fitsI64 (a &&& b).toInt ∧ (a &&& b).toNat < 2 ^ 32 ∧
    fitsI64 (a.toInt * (2 ^ r : Int)) ∧ (a <<< r).toInt = a.toInt * (2 ^ r : Int) := by
  intro a b
  have ha : a.toNat < 2 ^ 32 := (bitvec64_nonneg_sar_31_u32 x k1 hx hk1 hk1').1
  have hb : b.toNat < 2 ^ 32 := (bitvec64_nonneg_sar_31_u32 y k2 hy hk2 hk2').1
  have hadd := u32_add_no_overflow a b ha hb
  have hsub := u32_sub_no_overflow a b ha hb
  have hxor := u32_xor_no_overflow a b ha hb
  have hor := u32_or_no_overflow a b ha hb
  have hand := u32_and_no_overflow a b ha hb
  have hshl := u32_shl_no_overflow a r ha hr
  exact ⟨hadd.1, hadd.2.2.1, hsub.1, hsub.2.2,
    hxor.2.2, hxor.1, hor.2.2, hor.1, hand.2.2, hand.1,
    hshl.1, hshl.2.1⟩

/-! ============================================================================
    Part 4: Operational Semantics & End-to-End Soundness of `ir_opt_bigint_elim`
    ============================================================================ -/

/-- SSA virtual register index. -/
abbrev Reg := Nat

/-- Concrete Zed runtime integer value: either an unboxed 64-bit signed word (`.small w`)
    or a heap-allocated arbitrary-precision BigInt (`.bigint z`). -/
inductive RtVal where
  | small (w : BitVec 64)
  | bigint (z : Int)
  deriving DecidableEq, Repr

/-- Exact mathematical integer denoted by a runtime value. -/
def RtVal.toInt : RtVal → Int
  | .small w => w.toInt
  | .bigint z => z

/-- Canonical runtime boxing: stays `.small` iff `z ∈ [-2^63, 2^63 - 1]`,
    otherwise allocates `.bigint z`. -/
def RtVal.ofMathInt (z : Int) : RtVal :=
  if fitsI64 z then .small (BitVec.ofInt 64 z) else .bigint z

theorem RtVal.ofMathInt_small {z : Int} (h : fitsI64 z) :
    RtVal.ofMathInt z = .small (BitVec.ofInt 64 z) := by
  unfold RtVal.ofMathInt
  simp [h]

theorem RtVal.ofMathInt_bigint {z : Int} (h : ¬ fitsI64 z) :
    RtVal.ofMathInt z = .bigint z := by
  unfold RtVal.ofMathInt
  simp [h]

theorem RtVal.ofMathInt_toInt (z : Int) : (RtVal.ofMathInt z).toInt = z := by
  unfold RtVal.ofMathInt
  split
  · rename_i h
    exact bitvec64_ofInt_toInt_of_fitsI64 h
  · rfl

/-- Binary arithmetic and bitwise opcodes modeled from `ir_opt_bigint_elim`. -/
inductive BinOp where
  | add
  | sub
  | bitAnd
  | bitOr
  | bitXor
  deriving DecidableEq, Repr

/-- SSA IR instruction with explicit `IR_INT_CHECKED` flag (`checked : Bool`)
    and `IR_INT_RC_GUARD` (`rcGuard`). -/
inductive Instr where
  | constI64 (dst : Reg) (c : BitVec 64)
  | binOp    (dst : Reg) (op : BinOp) (a b : Reg) (checked : Bool)
  | shl      (dst : Reg) (a : Reg) (r : Nat) (checked : Bool)
  | ushr     (dst : Reg) (a : Reg) (k : Nat) (checked : Bool)
  | sar      (dst : Reg) (a : Reg) (k : Nat) (checked : Bool)
  | rcGuard  (src : Reg)
  deriving DecidableEq, Repr

/-- Concrete register file and BigInt RC-guard event counter. -/
structure State where
  regs : Reg → RtVal
  rcOps : Nat

/-- Update a register in the concrete state. -/
def State.set (st : State) (r : Reg) (v : RtVal) : State :=
  { st with regs := fun x => if x = r then v else st.regs x }

/-- Checked binary operation semantics:
    - `+`, `-`: compute exact mathematical `Int` and promote to `.bigint` if outside `i64`.
    - `&`, `|`, `^`: on two `.small` words, exact 64-bit bitwise op (never overflows);
      if either operand is `.bigint`, falls back to `.bigint 0` (opaque runtime helper). -/
def evalCheckedBinOp (op : BinOp) (va vb : RtVal) : RtVal :=
  match op with
  | .add => RtVal.ofMathInt (va.toInt + vb.toInt)
  | .sub => RtVal.ofMathInt (va.toInt - vb.toInt)
  | .bitAnd =>
      match va, vb with
      | .small wa, .small wb => .small (wa &&& wb)
      | _, _ => .bigint 0
  | .bitOr =>
      match va, vb with
      | .small wa, .small wb => .small (wa ||| wb)
      | _, _ => .bigint 0
  | .bitXor =>
      match va, vb with
      | .small wa, .small wb => .small (wa ^^^ wb)
      | _, _ => .bigint 0

/-- Unchecked raw `i64` binary operation semantics (after `IR_INT_CHECKED` is stripped). -/
def evalUncheckedBinOp (op : BinOp) (va vb : RtVal) : RtVal :=
  match va, vb with
  | .small wa, .small wb =>
      match op with
      | .add    => .small (wa + wb)
      | .sub    => .small (wa - wb)
      | .bitAnd => .small (wa &&& wb)
      | .bitOr  => .small (wa ||| wb)
      | .bitXor => .small (wa ^^^ wb)
  | _, _ => .bigint 0

/-- Checked left shift semantics: exact mathematical `a * 2^r` with BigInt promotion on overflow. -/
def evalCheckedShl (va : RtVal) (r : Nat) : RtVal :=
  RtVal.ofMathInt (va.toInt * (2 ^ r : Int))

/-- Unchecked raw `i64` left shift semantics. -/
def evalUncheckedShl (va : RtVal) (r : Nat) : RtVal :=
  match va with
  | .small wa => .small (wa <<< r)
  | .bigint _ => .bigint 0

/-- Checked logical right shift semantics. -/
def evalCheckedUshr (va : RtVal) (k : Nat) : RtVal :=
  match va with
  | .small wa => .small (wa >>> k)
  | .bigint z => RtVal.ofMathInt (z / (2 ^ k : Int))

/-- Unchecked raw `i64` logical right shift semantics. -/
def evalUncheckedUshr (va : RtVal) (k : Nat) : RtVal :=
  match va with
  | .small wa => .small (wa >>> k)
  | .bigint _ => .bigint 0

/-- Checked arithmetic right shift semantics. -/
def evalCheckedSar (va : RtVal) (k : Nat) : RtVal :=
  match va with
  | .small wa => .small (wa.sshiftRight k)
  | .bigint z => RtVal.ofMathInt (z / (2 ^ k : Int))

/-- Unchecked raw `i64` arithmetic right shift semantics. -/
def evalUncheckedSar (va : RtVal) (k : Nat) : RtVal :=
  match va with
  | .small wa => .small (wa.sshiftRight k)
  | .bigint _ => .bigint 0

/-- Single-instruction operational semantics.
    An `rcGuard` increments `rcOps` ONLY when its operand is a heap `.bigint`;
    on `.small` values (non-BigInt), `s1_int_dup` / `s1_int_drop` is a runtime no-op. -/
def stepInstr (st : State) : Instr → State
  | .constI64 dst c => st.set dst (.small c)
  | .binOp dst op a b checked =>
      let va := st.regs a
      let vb := st.regs b
      let res := if checked then evalCheckedBinOp op va vb else evalUncheckedBinOp op va vb
      st.set dst res
  | .shl dst a r checked =>
      let va := st.regs a
      let res := if checked then evalCheckedShl va r else evalUncheckedShl va r
      st.set dst res
  | .ushr dst a k checked =>
      let va := st.regs a
      let res := if checked then evalCheckedUshr va k else evalUncheckedUshr va k
      st.set dst res
  | .sar dst a k checked =>
      let va := st.regs a
      let res := if checked then evalCheckedSar va k else evalUncheckedSar va k
      st.set dst res
  | .rcGuard src =>
      match st.regs src with
      | .small _ => st
      | .bigint _ => { st with rcOps := st.rcOps + 1 }

/-- Execute a list of SSA instructions sequentially. -/
def evalProg (prog : List Instr) (st : State) : State :=
  prog.foldl stepInstr st

/-! --- Abstract Domain & Forward Analysis (`ir_opt_bigint_elim`) --- -/

/-- Abstract bit-width / non-BigInt domain for `ir_opt_bigint_elim`.
    - `top`: arbitrary `RtVal` (may be `.bigint` or arbitrary `i64`).
    - `nonBi`: guaranteed `.small w` (unboxed `i64`, never `.bigint`).
    - `nonNegBits n`: guaranteed `.small w` with `w.toNat < 2^n` (for `n ≤ 63`).
      Special cases:
      * `nonNegBits 63` = non-negative `i64` (`0 ≤ w.toInt ≤ 2^63 - 1`)
      * `nonNegBits 62` = non-negative `i62` (e.g. non-neg `>>> 1`)
      * `nonNegBits 32` = `u32`-bounded (`& 0xFFFFFFFF` or non-neg `>>> 31`)
    - `exactConst c`: guaranteed `.small c` (compile-time `IR_CONST_I64`). -/
inductive BoundFact where
  | top
  | nonBi
  | nonNegBits (n : Nat)
  | exactConst (c : BitVec 64)
  deriving DecidableEq, Repr

/-- Concretization relation `satFact v f`: concrete `RtVal` `v` satisfies abstract fact `f`. -/
def satFact (v : RtVal) : BoundFact → Prop
  | .top => True
  | .nonBi => ∃ w, v = .small w
  | .nonNegBits n => n ≤ 63 ∧ ∃ w, v = .small w ∧ w.toNat < 2 ^ n
  | .exactConst c => v = .small c

/-- Abstract register environment. -/
abbrev AbsEnv := Reg → BoundFact

def AbsEnv.set (ae : AbsEnv) (r : Reg) (f : BoundFact) : AbsEnv :=
  fun x => if x = r then f else ae x

/-- Concrete state `st` satisfies abstract environment `ae` on all registers. -/
def satEnv (st : State) (ae : AbsEnv) : Prop :=
  ∀ r, satFact (st.regs r) (ae r)

/-- Predicate: `f` guarantees `v` is unboxed (`.small w`, never `.bigint`). -/
def isNonBiFact : BoundFact → Bool
  | .top => false
  | .nonBi => true
  | .nonNegBits n => decide (n ≤ 63)
  | .exactConst _ => true

/-- Extract an upper bit-width `n ≤ 63` such that `w.toNat < 2^n`, if known. -/
def nonNegBitsOf : BoundFact → Option Nat
  | .nonNegBits n => if n ≤ 63 then some n else none
  | .exactConst c =>
      if c.toNat < 2 ^ 32 then some 32
      else if c.toNat < 2 ^ 62 then some 62
      else if c.toNat < 2 ^ 63 then some 63
      else none
  | _ => none

theorem isNonBiFact_sound {v : RtVal} {f : BoundFact}
    (hsat : satFact v f) (hnb : isNonBiFact f = true) :
    ∃ w, v = .small w := by
  cases f with
  | top => simp [isNonBiFact] at hnb
  | nonBi => exact hsat
  | nonNegBits n => exact hsat.2.imp fun w hw => hw.1
  | exactConst c => exact ⟨c, hsat⟩

theorem nonNegBitsOf_sound {v : RtVal} {f : BoundFact} {n : Nat}
    (hsat : satFact v f) (h : nonNegBitsOf f = some n) :
    n ≤ 63 ∧ ∃ w, v = .small w ∧ w.toNat < 2 ^ n := by
  cases f with
  | top => simp [nonNegBitsOf] at h
  | nonBi => simp [nonNegBitsOf] at h
  | nonNegBits m =>
      simp only [nonNegBitsOf] at h
      split at h
      · injection h with heq
        subst heq
        exact hsat
      · contradiction
  | exactConst c =>
      simp only [nonNegBitsOf] at h
      split at h
      · rename_i h32
        injection h with heq; subst heq
        exact ⟨by omega, c, hsat, h32⟩
      · split at h
        · rename_i h62
          injection h with heq; subst heq
          exact ⟨by omega, c, hsat, h62⟩
        · split at h
          · rename_i h63
            injection h with heq; subst heq
            exact ⟨by omega, c, hsat, h63⟩
          · contradiction

/-- Decides whether an `IR_INT_CHECKED` guard on `binOp` can be safely stripped. -/
def canStripBinOp (op : BinOp) (fa fb : BoundFact) : Bool :=
  match op with
  | .add | .sub =>
      match nonNegBitsOf fa, nonNegBitsOf fb with
      | some na, some nb => decide (na ≤ 62 ∧ nb ≤ 62)
      | _, _ => false
  | .bitAnd | .bitOr | .bitXor =>
      isNonBiFact fa && isNonBiFact fb

/-- Decides whether an `IR_INT_CHECKED` guard on `shl a r` can be safely stripped. -/
def canStripShl (fa : BoundFact) (r : Nat) : Bool :=
  match nonNegBitsOf fa with
  | some na => decide (na + r ≤ 63)
  | none => false

/-- Decides whether an `IR_INT_CHECKED` guard on `ushr` or `sar` can be safely stripped. -/
def canStripShr (fa : BoundFact) : Bool :=
  isNonBiFact fa

/-- Forward abstract transfer function for a single instruction, mirroring
    `eval_bitwise` and `eval_arith` in `ir_opt_bigint_elim_facts.zed`. -/
def transferInstr (ae : AbsEnv) : Instr → AbsEnv
  | .constI64 dst c => ae.set dst (.exactConst c)
  | .binOp dst op a b _ =>
      let fa := ae a
      let fb := ae b
      let resFact : BoundFact :=
        match op with
        | .add =>
            match nonNegBitsOf fa, nonNegBitsOf fb with
            | some na, some nb =>
                if na ≤ 62 ∧ nb ≤ 62 then .nonNegBits (max na nb + 1) else .top
            | _, _ => .top
        | .sub =>
            match nonNegBitsOf fa, nonNegBitsOf fb with
            | some na, some nb =>
                if na ≤ 62 ∧ nb ≤ 62 then .nonBi else .top
            | _, _ => .top
        | .bitAnd =>
            if isNonBiFact fa && isNonBiFact fb then
              match nonNegBitsOf fa, nonNegBitsOf fb with
              | some na, some nb => .nonNegBits (min na nb)
              | some na, none => .nonNegBits na
              | none, some nb => .nonNegBits nb
              | none, none => .nonBi
            else .top
        | .bitOr | .bitXor =>
            if isNonBiFact fa && isNonBiFact fb then
              match nonNegBitsOf fa, nonNegBitsOf fb with
              | some na, some nb => .nonNegBits (max na nb)
              | _, _ => .nonBi
            else .top
      ae.set dst resFact
  | .shl dst a r _ =>
      let fa := ae a
      let resFact : BoundFact :=
        match nonNegBitsOf fa with
        | some na => if na + r ≤ 63 then .nonNegBits (na + r) else .top
        | none => .top
      ae.set dst resFact
  | .ushr dst a k _ =>
      let fa := ae a
      let resFact : BoundFact :=
        if isNonBiFact fa then
          match nonNegBitsOf fa with
          | some na => .nonNegBits (na - k)
          | none =>
              if 1 ≤ k ∧ k ≤ 63 then .nonNegBits (64 - k) else .nonBi
        else .top
      ae.set dst resFact
  | .sar dst a k _ =>
      let fa := ae a
      let resFact : BoundFact :=
        if isNonBiFact fa then
          match nonNegBitsOf fa with
          | some na => .nonNegBits (na - k)
          | none => .nonBi
        else .top
      ae.set dst resFact
  | .rcGuard _ => ae

/-- Optimization rewrite for a single instruction:
    - Strips `checked := true` to `checked := false` when proved overflow-free.
    - Drops `rcGuard src` (`Option.none`) when `src` is proved `nonBi`. -/
def optInstr (ae : AbsEnv) : Instr → Option Instr
  | .constI64 dst c => some (.constI64 dst c)
  | .binOp dst op a b checked =>
      let newChecked := if checked && canStripBinOp op (ae a) (ae b) then false else checked
      some (.binOp dst op a b newChecked)
  | .shl dst a r checked =>
      let newChecked := if checked && canStripShl (ae a) r then false else checked
      some (.shl dst a r newChecked)
  | .ushr dst a k checked =>
      let newChecked := if checked && canStripShr (ae a) then false else checked
      some (.ushr dst a k newChecked)
  | .sar dst a k checked =>
      let newChecked := if checked && canStripShr (ae a) then false else checked
      some (.sar dst a k newChecked)
  | .rcGuard src =>
      if isNonBiFact (ae src) then none else some (.rcGuard src)

/-- Whole-program `ir_opt_bigint_elim` pass: threads the forward abstract environment
    through the SSA instruction list, stripping proved-safe overflow and RC guards. -/
def optBigIntElim : List Instr → AbsEnv → List Instr
  | [], _ => []
  | ins :: rest, ae =>
      let ae' := transferInstr ae ins
      match optInstr ae ins with
      | none => optBigIntElim rest ae'
      | some ins' => ins' :: optBigIntElim rest ae'

/-! --- Soundness Proofs for Operational Semantics & Pass --- -/

theorem canStripBinOp_sound (op : BinOp) (va vb : RtVal) (fa fb : BoundFact)
    (hsa : satFact va fa) (hsb : satFact vb fb)
    (hstrip : canStripBinOp op fa fb = true) :
    evalCheckedBinOp op va vb = evalUncheckedBinOp op va vb := by
  cases op with
  | add =>
      simp only [canStripBinOp] at hstrip
      split at hstrip
      · rename_i na nb hna hnb
        simp only [decide_eq_true_eq] at hstrip
        obtain ⟨_, wa, hwa, hlt_a⟩ := nonNegBitsOf_sound hsa hna
        obtain ⟨_, wb, hwb, hlt_b⟩ := nonNegBitsOf_sound hsb hnb
        subst hwa; subst hwb
        have hpa : wa.toNat < 2 ^ 62 :=
          Nat.lt_of_lt_of_le hlt_a (Nat.pow_le_pow_right (by omega) hstrip.1)
        have hpb : wb.toNat < 2 ^ 62 :=
          Nat.lt_of_lt_of_le hlt_b (Nat.pow_le_pow_right (by omega) hstrip.2)
        have hia := bitvec64_toInt_eq_toNat_of_lt_half wa (by omega)
        have hib := bitvec64_toInt_eq_toNat_of_lt_half wb (by omega)
        have hfits : fitsI64 (wa.toInt + wb.toInt) := by
          rw [hia, hib]; unfold fitsI64 I64_MIN I64_MAX; omega
        simp only [evalCheckedBinOp, evalUncheckedBinOp, RtVal.toInt]
        rw [RtVal.ofMathInt_small hfits]
        congr 1
        apply BitVec.eq_of_toInt_eq
        rw [bitvec64_ofInt_toInt_of_fitsI64 hfits, bitvec64_add_toInt_exact wa wb hfits]
      · simp at hstrip
  | sub =>
      simp only [canStripBinOp] at hstrip
      split at hstrip
      · rename_i na nb hna hnb
        simp only [decide_eq_true_eq] at hstrip
        obtain ⟨_, wa, hwa, hlt_a⟩ := nonNegBitsOf_sound hsa hna
        obtain ⟨_, wb, hwb, hlt_b⟩ := nonNegBitsOf_sound hsb hnb
        subst hwa; subst hwb
        have hpa : wa.toNat < 2 ^ 62 :=
          Nat.lt_of_lt_of_le hlt_a (Nat.pow_le_pow_right (by omega) hstrip.1)
        have hpb : wb.toNat < 2 ^ 62 :=
          Nat.lt_of_lt_of_le hlt_b (Nat.pow_le_pow_right (by omega) hstrip.2)
        have hia := bitvec64_toInt_eq_toNat_of_lt_half wa (by omega)
        have hib := bitvec64_toInt_eq_toNat_of_lt_half wb (by omega)
        have hfits : fitsI64 (wa.toInt - wb.toInt) := by
          rw [hia, hib]; unfold fitsI64 I64_MIN I64_MAX; omega
        simp only [evalCheckedBinOp, evalUncheckedBinOp, RtVal.toInt]
        rw [RtVal.ofMathInt_small hfits]
        congr 1
        apply BitVec.eq_of_toInt_eq
        rw [bitvec64_ofInt_toInt_of_fitsI64 hfits, bitvec64_sub_toInt_exact wa wb hfits]
      · simp at hstrip
  | bitAnd | bitOr | bitXor =>
      simp only [canStripBinOp, Bool.and_eq_true] at hstrip
      obtain ⟨wa, hwa⟩ := isNonBiFact_sound hsa hstrip.1
      obtain ⟨wb, hwb⟩ := isNonBiFact_sound hsb hstrip.2
      subst hwa; subst hwb
      rfl

theorem canStripShl_sound (va : RtVal) (fa : BoundFact) (r : Nat)
    (hsa : satFact va fa) (hstrip : canStripShl fa r = true) :
    evalCheckedShl va r = evalUncheckedShl va r := by
  simp only [canStripShl] at hstrip
  split at hstrip
  · rename_i na hna
    simp only [decide_eq_true_eq] at hstrip
    obtain ⟨_, wa, hwa, hlt_a⟩ := nonNegBitsOf_sound hsa hna
    subst hwa
    have hprod : wa.toNat * 2 ^ r < 2 ^ 63 := by
      have hmul : wa.toNat * 2 ^ r < 2 ^ na * 2 ^ r :=
        Nat.mul_lt_mul_of_pos_right hlt_a (Nat.two_pow_pos r)
      rw [← Nat.pow_add] at hmul
      exact Nat.lt_of_lt_of_le hmul (Nat.pow_le_pow_right (by omega) hstrip)
    have hex := bitvec64_shl_toInt_exact wa r hprod
    simp only [evalCheckedShl, evalUncheckedShl, RtVal.toInt]
    rw [RtVal.ofMathInt_small hex.1]
    congr 1
    apply BitVec.eq_of_toInt_eq
    rw [bitvec64_ofInt_toInt_of_fitsI64 hex.1, hex.2.1]
  · simp at hstrip

theorem canStripUshr_sound (va : RtVal) (fa : BoundFact) (k : Nat)
    (hsa : satFact va fa) (hstrip : canStripShr fa = true) :
    evalCheckedUshr va k = evalUncheckedUshr va k := by
  obtain ⟨wa, hwa⟩ := isNonBiFact_sound hsa hstrip
  subst hwa; rfl

theorem canStripSar_sound (va : RtVal) (fa : BoundFact) (k : Nat)
    (hsa : satFact va fa) (hstrip : canStripShr fa = true) :
    evalCheckedSar va k = evalUncheckedSar va k := by
  obtain ⟨wa, hwa⟩ := isNonBiFact_sound hsa hstrip
  subst hwa; rfl

/-- Helper: setting register `dst` preserves `satEnv` if the new value satisfies `f`. -/
private theorem satEnv_set {st : State} {ae : AbsEnv} {dst : Reg} {v : RtVal} {f : BoundFact}
    (hsat : satEnv st ae) (hv : satFact v f) :
    satEnv (st.set dst v) (ae.set dst f) := by
  intro r
  simp only [State.set, AbsEnv.set]
  split
  · exact hv
  · exact hsat r

/-- Forward abstract transfer soundness: executing any instruction `ins` preserves
    the abstract invariant `satEnv`. -/
theorem transferInstr_sound (st : State) (ae : AbsEnv) (ins : Instr)
    (hsat : satEnv st ae) :
    satEnv (stepInstr st ins) (transferInstr ae ins) := by
  cases ins with
  | constI64 dst c =>
      exact satEnv_set hsat rfl
  | binOp dst op a b checked =>
      apply satEnv_set hsat
      cases op with
      | add =>
          dsimp only
          cases hna : nonNegBitsOf (ae a) with
          | none => trivial
          | some na =>
              cases hnb : nonNegBitsOf (ae b) with
              | none => trivial
              | some nb =>
                  by_cases hle : na ≤ 62 ∧ nb ≤ 62
                  · simp only [hle]
                    obtain ⟨_, wa, hwa, hlt_a⟩ := nonNegBitsOf_sound (hsat a) hna
                    obtain ⟨_, wb, hwb, hlt_b⟩ := nonNegBitsOf_sound (hsat b) hnb
                    have hpa : wa.toNat < 2 ^ 62 :=
                      Nat.lt_of_lt_of_le hlt_a (Nat.pow_le_pow_right (by omega) hle.1)
                    have hpb : wb.toNat < 2 ^ 62 :=
                      Nat.lt_of_lt_of_le hlt_b (Nat.pow_le_pow_right (by omega) hle.2)
                    have hia := bitvec64_toInt_eq_toNat_of_lt_half wa (by omega)
                    have hib := bitvec64_toInt_eq_toNat_of_lt_half wb (by omega)
                    have hfits : fitsI64 (wa.toInt + wb.toInt) := by
                      rw [hia, hib]; unfold fitsI64 I64_MIN I64_MAX; omega
                    have hval : (if checked then evalCheckedBinOp .add (st.regs a) (st.regs b)
                                 else evalUncheckedBinOp .add (st.regs a) (st.regs b)) = .small (wa + wb) := by
                      rw [hwa, hwb]
                      cases checked
                      · rfl
                      · simp only [↓reduceIte, evalCheckedBinOp, RtVal.toInt]
                        rw [RtVal.ofMathInt_small hfits]
                        congr 1
                        apply BitVec.eq_of_toInt_eq
                        rw [bitvec64_ofInt_toInt_of_fitsI64 hfits, bitvec64_add_toInt_exact wa wb hfits]
                    rw [hval]
                    refine ⟨by omega, wa + wb, rfl, ?_⟩
                    rw [BitVec.toNat_add]
                    have hmod : (wa.toNat + wb.toNat) % 2 ^ 64 = wa.toNat + wb.toNat :=
                      Nat.mod_eq_of_lt (by omega)
                    rw [hmod]
                    have h1 : wa.toNat < 2 ^ max na nb :=
                      Nat.lt_of_lt_of_le hlt_a (Nat.pow_le_pow_right (by omega) (Nat.le_max_left na nb))
                    have h2 : wb.toNat < 2 ^ max na nb :=
                      Nat.lt_of_lt_of_le hlt_b (Nat.pow_le_pow_right (by omega) (Nat.le_max_right na nb))
                    have hpow : 2 ^ (max na nb + 1) = 2 ^ max na nb + 2 ^ max na nb := by
                      rw [Nat.pow_succ]; omega
                    omega
                  · simp only [hle, ↓reduceIte]; trivial
      | sub =>
          dsimp only
          cases hna : nonNegBitsOf (ae a) with
          | none => trivial
          | some na =>
              cases hnb : nonNegBitsOf (ae b) with
              | none => trivial
              | some nb =>
                  by_cases hle : na ≤ 62 ∧ nb ≤ 62
                  · simp only [hle]
                    obtain ⟨_, wa, hwa, hlt_a⟩ := nonNegBitsOf_sound (hsat a) hna
                    obtain ⟨_, wb, hwb, hlt_b⟩ := nonNegBitsOf_sound (hsat b) hnb
                    have hpa : wa.toNat < 2 ^ 62 :=
                      Nat.lt_of_lt_of_le hlt_a (Nat.pow_le_pow_right (by omega) hle.1)
                    have hpb : wb.toNat < 2 ^ 62 :=
                      Nat.lt_of_lt_of_le hlt_b (Nat.pow_le_pow_right (by omega) hle.2)
                    have hia := bitvec64_toInt_eq_toNat_of_lt_half wa (by omega)
                    have hib := bitvec64_toInt_eq_toNat_of_lt_half wb (by omega)
                    have hfits : fitsI64 (wa.toInt - wb.toInt) := by
                      rw [hia, hib]; unfold fitsI64 I64_MIN I64_MAX; omega
                    rw [hwa, hwb]
                    cases checked
                    · exact ⟨wa - wb, rfl⟩
                    · simp only [↓reduceIte, evalCheckedBinOp, RtVal.toInt]
                      rw [RtVal.ofMathInt_small hfits]
                      exact ⟨BitVec.ofInt 64 (wa.toInt - wb.toInt), rfl⟩
                  · simp only [hle, ↓reduceIte]; trivial
      | bitAnd =>
          dsimp only
          cases hnb : (isNonBiFact (ae a) && isNonBiFact (ae b)) with
          | false => simp only [Bool.false_eq_true, ↓reduceIte]; trivial
          | true =>
              simp only [↓reduceIte]
              have hnb' := Bool.and_eq_true_iff.mp hnb
              obtain ⟨wa, hwa⟩ := isNonBiFact_sound (hsat a) hnb'.1
              obtain ⟨wb, hwb⟩ := isNonBiFact_sound (hsat b) hnb'.2
              have hval : (if checked then evalCheckedBinOp .bitAnd (st.regs a) (st.regs b)
                           else evalUncheckedBinOp .bitAnd (st.regs a) (st.regs b)) = .small (wa &&& wb) := by
                rw [hwa, hwb]; cases checked <;> rfl
              rw [hval]
              cases hna : nonNegBitsOf (ae a) with
              | some na =>
                  cases hnb2 : nonNegBitsOf (ae b) with
                  | some nb =>
                      obtain ⟨hn1, wa', hwa', hlt_a⟩ := nonNegBitsOf_sound (hsat a) hna
                      obtain ⟨hn2, wb', hwb', hlt_b⟩ := nonNegBitsOf_sound (hsat b) hnb2
                      have hwa_eq : wa' = wa := by rw [hwa] at hwa'; injection hwa' with h; exact h.symm
                      rw [hwa_eq] at hlt_a
                      have hwb_eq : wb' = wb := by rw [hwb] at hwb'; injection hwb' with h; exact h.symm
                      rw [hwb_eq] at hlt_b
                      refine ⟨by omega, wa &&& wb, rfl, ?_⟩
                      by_cases hle : na ≤ nb
                      · rw [Nat.min_eq_left hle]
                        exact Nat.lt_of_le_of_lt (bitvec64_and_toNat_le_left wa wb) hlt_a
                      · rw [Nat.min_eq_right (by omega)]
                        exact Nat.lt_of_le_of_lt (bitvec64_and_toNat_le_right wa wb) hlt_b
                  | none =>
                      obtain ⟨hn1, wa', hwa', hlt_a⟩ := nonNegBitsOf_sound (hsat a) hna
                      have hwa_eq : wa' = wa := by rw [hwa] at hwa'; injection hwa' with h; exact h.symm
                      rw [hwa_eq] at hlt_a
                      exact ⟨hn1, wa &&& wb, rfl, Nat.lt_of_le_of_lt (bitvec64_and_toNat_le_left wa wb) hlt_a⟩
              | none =>
                  cases hnb2 : nonNegBitsOf (ae b) with
                  | some nb =>
                      obtain ⟨hn2, wb', hwb', hlt_b⟩ := nonNegBitsOf_sound (hsat b) hnb2
                      have hwb_eq : wb' = wb := by rw [hwb] at hwb'; injection hwb' with h; exact h.symm
                      rw [hwb_eq] at hlt_b
                      exact ⟨hn2, wa &&& wb, rfl, Nat.lt_of_le_of_lt (bitvec64_and_toNat_le_right wa wb) hlt_b⟩
                  | none => exact ⟨wa &&& wb, rfl⟩
      | bitOr =>
          dsimp only
          cases hnb : (isNonBiFact (ae a) && isNonBiFact (ae b)) with
          | false => simp only [Bool.false_eq_true, ↓reduceIte]; trivial
          | true =>
              simp only [↓reduceIte]
              have hnb' := Bool.and_eq_true_iff.mp hnb
              obtain ⟨wa, hwa⟩ := isNonBiFact_sound (hsat a) hnb'.1
              obtain ⟨wb, hwb⟩ := isNonBiFact_sound (hsat b) hnb'.2
              have hval : (if checked then evalCheckedBinOp .bitOr (st.regs a) (st.regs b)
                           else evalUncheckedBinOp .bitOr (st.regs a) (st.regs b)) = .small (wa ||| wb) := by
                rw [hwa, hwb]; cases checked <;> rfl
              rw [hval]
              cases hna : nonNegBitsOf (ae a) with
              | none => exact ⟨wa ||| wb, rfl⟩
              | some na =>
                  cases hnb2 : nonNegBitsOf (ae b) with
                  | none => exact ⟨wa ||| wb, rfl⟩
                  | some nb =>
                      obtain ⟨hn1, wa', hwa', hlt_a⟩ := nonNegBitsOf_sound (hsat a) hna
                      obtain ⟨hn2, wb', hwb', hlt_b⟩ := nonNegBitsOf_sound (hsat b) hnb2
                      have hwa_eq : wa' = wa := by rw [hwa] at hwa'; injection hwa' with h; exact h.symm
                      rw [hwa_eq] at hlt_a
                      have hwb_eq : wb' = wb := by rw [hwb] at hwb'; injection hwb' with h; exact h.symm
                      rw [hwb_eq] at hlt_b
                      have h1 : wa.toNat < 2 ^ max na nb :=
                        Nat.lt_of_lt_of_le hlt_a (Nat.pow_le_pow_right (by omega) (Nat.le_max_left na nb))
                      have h2 : wb.toNat < 2 ^ max na nb :=
                        Nat.lt_of_lt_of_le hlt_b (Nat.pow_le_pow_right (by omega) (Nat.le_max_right na nb))
                      exact ⟨by omega, wa ||| wb, rfl, by rw [BitVec.toNat_or]; exact Nat.or_lt_two_pow h1 h2⟩
      | bitXor =>
          dsimp only
          cases hnb : (isNonBiFact (ae a) && isNonBiFact (ae b)) with
          | false => simp only [Bool.false_eq_true, ↓reduceIte]; trivial
          | true =>
              simp only [↓reduceIte]
              have hnb' := Bool.and_eq_true_iff.mp hnb
              obtain ⟨wa, hwa⟩ := isNonBiFact_sound (hsat a) hnb'.1
              obtain ⟨wb, hwb⟩ := isNonBiFact_sound (hsat b) hnb'.2
              have hval : (if checked then evalCheckedBinOp .bitXor (st.regs a) (st.regs b)
                           else evalUncheckedBinOp .bitXor (st.regs a) (st.regs b)) = .small (wa ^^^ wb) := by
                rw [hwa, hwb]; cases checked <;> rfl
              rw [hval]
              cases hna : nonNegBitsOf (ae a) with
              | none => exact ⟨wa ^^^ wb, rfl⟩
              | some na =>
                  cases hnb2 : nonNegBitsOf (ae b) with
                  | none => exact ⟨wa ^^^ wb, rfl⟩
                  | some nb =>
                      obtain ⟨hn1, wa', hwa', hlt_a⟩ := nonNegBitsOf_sound (hsat a) hna
                      obtain ⟨hn2, wb', hwb', hlt_b⟩ := nonNegBitsOf_sound (hsat b) hnb2
                      have hwa_eq : wa' = wa := by rw [hwa] at hwa'; injection hwa' with h; exact h.symm
                      rw [hwa_eq] at hlt_a
                      have hwb_eq : wb' = wb := by rw [hwb] at hwb'; injection hwb' with h; exact h.symm
                      rw [hwb_eq] at hlt_b
                      have h1 : wa.toNat < 2 ^ max na nb :=
                        Nat.lt_of_lt_of_le hlt_a (Nat.pow_le_pow_right (by omega) (Nat.le_max_left na nb))
                      have h2 : wb.toNat < 2 ^ max na nb :=
                        Nat.lt_of_lt_of_le hlt_b (Nat.pow_le_pow_right (by omega) (Nat.le_max_right na nb))
                      exact ⟨by omega, wa ^^^ wb, rfl, by rw [BitVec.toNat_xor]; exact Nat.xor_lt_two_pow h1 h2⟩
  | shl dst a r checked =>
      apply satEnv_set hsat
      cases hna : nonNegBitsOf (ae a) with
      | none => trivial
      | some na =>
          by_cases hle : na + r ≤ 63
          · simp only [hle, ↓reduceIte]
            obtain ⟨_, wa, hwa, hlt_a⟩ := nonNegBitsOf_sound (hsat a) hna
            have hprod : wa.toNat * 2 ^ r < 2 ^ (na + r) := by
              rw [Nat.pow_add]
              exact Nat.mul_lt_mul_of_pos_right hlt_a (Nat.two_pow_pos r)
            have hprod63 : wa.toNat * 2 ^ r < 2 ^ 63 :=
              Nat.lt_of_lt_of_le hprod (Nat.pow_le_pow_right (by omega) hle)
            have hex := bitvec64_shl_toInt_exact wa r hprod63
            have hval : (if checked then evalCheckedShl (st.regs a) r
                         else evalUncheckedShl (st.regs a) r) = .small (wa <<< r) := by
              rw [hwa]
              cases checked
              · rfl
              · simp only [↓reduceIte, evalCheckedShl, RtVal.toInt]
                rw [RtVal.ofMathInt_small hex.1]
                congr 1
                apply BitVec.eq_of_toInt_eq
                rw [bitvec64_ofInt_toInt_of_fitsI64 hex.1, hex.2.1]
            rw [hval]
            exact ⟨hle, wa <<< r, rfl, by rw [hex.2.2]; exact hprod⟩
          · simp only [hle, ↓reduceIte]; trivial
  | ushr dst a k checked =>
      apply satEnv_set hsat
      cases hnb : isNonBiFact (ae a) with
      | false => simp only [Bool.false_eq_true, ↓reduceIte]; trivial
      | true =>
          simp only [↓reduceIte]
          obtain ⟨wa, hwa⟩ := isNonBiFact_sound (hsat a) hnb
          have hval : (if checked then evalCheckedUshr (st.regs a) k
                       else evalUncheckedUshr (st.regs a) k) = .small (wa >>> k) := by
            rw [hwa]; cases checked <;> rfl
          rw [hval]
          cases hna : nonNegBitsOf (ae a) with
          | some na =>
              obtain ⟨hn, wa', hwa', hlt_a⟩ := nonNegBitsOf_sound (hsat a) hna
              have hwa_eq : wa' = wa := by rw [hwa] at hwa'; injection hwa' with h; exact h.symm
              rw [hwa_eq] at hlt_a
              refine ⟨by omega, wa >>> k, rfl, ?_⟩
              rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
              rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k), ← Nat.pow_add]
              have hpow : 2 ^ na ≤ 2 ^ (na - k + k) := Nat.pow_le_pow_right (by omega) (by omega)
              exact Nat.lt_of_lt_of_le hlt_a hpow
          | none =>
              by_cases hk : 1 ≤ k ∧ k ≤ 63
              · simp only [hk]
                refine ⟨by omega, wa >>> k, rfl, ?_⟩
                rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
                rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k), ← Nat.pow_add]
                have heq : 64 - k + k = 64 := by omega
                rw [heq]
                exact wa.isLt
              · simp only [hk, ↓reduceIte]
                exact ⟨wa >>> k, rfl⟩
  | sar dst a k checked =>
      apply satEnv_set hsat
      cases hnb : isNonBiFact (ae a) with
      | false => simp only [Bool.false_eq_true, ↓reduceIte]; trivial
      | true =>
          simp only [↓reduceIte]
          obtain ⟨wa, hwa⟩ := isNonBiFact_sound (hsat a) hnb
          have hval : (if checked then evalCheckedSar (st.regs a) k
                       else evalUncheckedSar (st.regs a) k) = .small (wa.sshiftRight k) := by
            rw [hwa]; cases checked <;> rfl
          rw [hval]
          cases hna : nonNegBitsOf (ae a) with
          | some na =>
              obtain ⟨hn, wa', hwa', hlt_a⟩ := nonNegBitsOf_sound (hsat a) hna
              have hwa_eq : wa' = wa := by rw [hwa] at hwa'; injection hwa' with h; exact h.symm
              rw [hwa_eq] at hlt_a
              have hnn : 0 ≤ wa.toInt := by
                rw [bitvec64_nonneg_iff_toNat_lt_half]
                exact Nat.lt_of_lt_of_le hlt_a (Nat.pow_le_pow_right (by omega) hn)
              rw [bitvec64_nonneg_sar_eq_ushr wa k hnn]
              refine ⟨by omega, wa >>> k, rfl, ?_⟩
              rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
              rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k), ← Nat.pow_add]
              have hpow : 2 ^ na ≤ 2 ^ (na - k + k) := Nat.pow_le_pow_right (by omega) (by omega)
              exact Nat.lt_of_lt_of_le hlt_a hpow
          | none => exact ⟨wa.sshiftRight k, rfl⟩
  | rcGuard src =>
      simp only [stepInstr, transferInstr]
      cases st.regs src with
      | small w => exact hsat
      | bigint z => exact hsat

/-- Single-step semantic preservation of `optInstr`: the optimized instruction
    (or eliminated `rcGuard`) produces the exact same concrete `State` (all registers
    AND `rcOps`) as the original instruction. -/
theorem optInstr_sound (st : State) (ae : AbsEnv) (ins : Instr)
    (hsat : satEnv st ae) :
    match optInstr ae ins with
    | none => stepInstr st ins = st
    | some ins' => stepInstr st ins' = stepInstr st ins := by
  cases ins with
  | constI64 dst c => rfl
  | binOp dst op a b checked =>
      simp only [optInstr, stepInstr]
      cases checked
      · rfl
      · simp only [Bool.true_and]
        cases hstrip : canStripBinOp op (ae a) (ae b)
        · rfl
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [canStripBinOp_sound op (st.regs a) (st.regs b) (ae a) (ae b) (hsat a) (hsat b) hstrip]
  | shl dst a r checked =>
      simp only [optInstr, stepInstr]
      cases checked
      · rfl
      · simp only [Bool.true_and]
        cases hstrip : canStripShl (ae a) r
        · rfl
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [canStripShl_sound (st.regs a) (ae a) r (hsat a) hstrip]
  | ushr dst a k checked =>
      simp only [optInstr, stepInstr]
      cases checked
      · rfl
      · simp only [Bool.true_and]
        cases hstrip : canStripShr (ae a)
        · rfl
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [canStripUshr_sound (st.regs a) (ae a) k (hsat a) hstrip]
  | sar dst a k checked =>
      simp only [optInstr, stepInstr]
      cases checked
      · rfl
      · simp only [Bool.true_and]
        cases hstrip : canStripShr (ae a)
        · rfl
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [canStripSar_sound (st.regs a) (ae a) k (hsat a) hstrip]
  | rcGuard src =>
      simp only [optInstr]
      cases hnb : isNonBiFact (ae src)
      · rfl
      · simp only [↓reduceIte, stepInstr]
        obtain ⟨w, hw⟩ := isNonBiFact_sound (hsat src) hnb
        rw [hw]

/-- Main End-to-End Soundness Theorem for `ir_opt_bigint_elim`:
    For ANY SSA program `prog`, ANY initial abstract environment `ae`, and ANY
    concrete initial state `st` satisfying `satEnv st ae`, executing the
    BigInt-guard-eliminated program `optBigIntElim prog ae` produces the EXACT SAME
    final concrete `State` (identical register values and identical BigInt RC-op count)
    as executing the original checked program `prog`. -/
theorem ir_opt_bigint_elim_sound (prog : List Instr) (ae : AbsEnv) (st : State)
    (hsat : satEnv st ae) :
    evalProg (optBigIntElim prog ae) st = evalProg prog st := by
  induction prog generalizing ae st with
  | nil => rfl
  | cons ins rest ih =>
      simp only [optBigIntElim, evalProg, List.foldl]
      have hstep := optInstr_sound st ae ins hsat
      have hnext := transferInstr_sound st ae ins hsat
      cases hopt : optInstr ae ins with
      | none =>
          rw [hopt] at hstep
          rw [hstep]
          exact ih (transferInstr ae ins) st (hstep ▸ hnext)
      | some ins' =>
          rw [hopt] at hstep
          simp only [List.foldl]
          rw [hstep]
          exact ih (transferInstr ae ins) (stepInstr st ins) hnext

/-- Corollary: Every register value in the optimized execution equals the original
    checked execution, both as a `RtVal` and as a mathematical `Int`. -/
theorem ir_opt_bigint_elim_preserves_reg (prog : List Instr) (ae : AbsEnv) (st : State)
    (hsat : satEnv st ae) (r : Reg) :
    (evalProg (optBigIntElim prog ae) st).regs r = (evalProg prog st).regs r ∧
    ((evalProg (optBigIntElim prog ae) st).regs r).toInt = ((evalProg prog st).regs r).toInt := by
  have heq := ir_opt_bigint_elim_sound prog ae st hsat
  rw [heq]
  exact ⟨rfl, rfl⟩

/-! ============================================================================
    Part 5: Explicit Fail-Closed Negative-Control Counterexamples (`¬ ...`)
    ============================================================================ -/

/-- Negative Control 1 (Unmasked `+` overflows `i64`):
    Without a bitmask or right-shift bound, `I64_MAX + 1 = 2^63` overflows signed 64-bit `i64`. -/
theorem neg_ctrl_unmasked_add_overflows_i64 :
    ¬ (∀ a b : BitVec 64, fitsI64 (a.toInt + b.toInt)) := by
  intro hall
  have h := hall (BitVec.ofInt 64 I64_MAX) (BitVec.ofInt 64 1)
  have hmax : (BitVec.ofInt 64 I64_MAX).toInt = I64_MAX := by decide
  have hone : (BitVec.ofInt 64 1).toInt = 1 := by decide
  rw [hmax, hone] at h
  unfold fitsI64 I64_MIN I64_MAX at h
  omega

/-- Negative Control 2 (Unmasked `-` overflows `i64`):
    Without a bitmask or right-shift bound, `I64_MIN - 1 = -2^63 - 1` underflows signed 64-bit `i64`. -/
theorem neg_ctrl_unmasked_sub_overflows_i64 :
    ¬ (∀ a b : BitVec 64, fitsI64 (a.toInt - b.toInt)) := by
  intro hall
  have h := hall (BitVec.ofInt 64 I64_MIN) (BitVec.ofInt 64 1)
  have hmin : (BitVec.ofInt 64 I64_MIN).toInt = I64_MIN := by decide
  have hone : (BitVec.ofInt 64 1).toInt = 1 := by decide
  rw [hmin, hone] at h
  unfold fitsI64 I64_MIN I64_MAX at h
  omega

/-- Negative Control 3 (Unmasked `<< 1` overflows `i64`):
    Even a 1-bit left shift overflows signed 64-bit `i64` on unmasked `2^62`. -/
theorem neg_ctrl_unmasked_shl1_overflows_i64 :
    ¬ (∀ a : BitVec 64, fitsI64 (a.toInt * (2 ^ 1 : Int))) := by
  intro hall
  have h := hall (BitVec.ofInt 64 (2 ^ 62))
  have hv : (BitVec.ofInt 64 (2 ^ 62)).toInt = 2 ^ 62 := by decide
  rw [hv] at h
  unfold fitsI64 I64_MIN I64_MAX at h
  omega

/-- Negative Control 4 (Sharpness of `r ≤ 31` for `& 0xFFFFFFFF` values):
    Shifting a `u32`-bounded value left by `r = 32` overflows signed 64-bit `i64`
    at `a = 0x80000000 = 2^31` (`2^31 * 2^32 = 2^63 > I64_MAX`). -/
theorem neg_ctrl_u32_shl32_overflows_i64 :
    ¬ (∀ a : BitVec 64, a.toNat < 2 ^ 32 → fitsI64 (a.toInt * (2 ^ 32 : Int))) := by
  intro hall
  have h := hall (BitVec.ofNat 64 0x80000000) (by decide)
  have hv : (BitVec.ofNat 64 0x80000000).toInt = 2 ^ 31 := by decide
  rw [hv] at h
  unfold fitsI64 I64_MIN I64_MAX at h
  omega

/-- Negative Control 5 (Sharpness of `& 0xFFFFFFFF` for `<< 31`):
    A 33-bit value `a = 2^32` shifted left by `r = 31` yields `2^63 > I64_MAX`,
    proving the 32-bit mask cannot be widened to 33 bits while keeping `r ≤ 31`. -/
theorem neg_ctrl_33bit_shl31_overflows_i64 :
    ¬ (∀ a : BitVec 64, a.toNat < 2 ^ 33 → fitsI64 (a.toInt * (2 ^ 31 : Int))) := by
  intro hall
  have h := hall (BitVec.ofNat 64 (2 ^ 32)) (by decide)
  have hv : (BitVec.ofNat 64 (2 ^ 32)).toInt = 2 ^ 32 := by decide
  rw [hv] at h
  unfold fitsI64 I64_MIN I64_MAX at h
  omega

/-- Negative Control 6 (Necessity of non-negativity for arithmetic right shift `sar`):
    Without `0 ≤ x.toInt`, `(-1).sshiftRight 31 = -1` is negative (not in `inU32`). -/
theorem neg_ctrl_neg_sar31_not_nonneg :
    ¬ (∀ x : BitVec 64, 0 ≤ (x.sshiftRight 31).toInt) := by
  intro hall
  have h := hall (BitVec.ofInt 64 (-1))
  have hv : ((BitVec.ofInt 64 (-1)).sshiftRight 31).toInt = -1 := by decide
  rw [hv] at h
  omega

/-- Negative Control 7 (End-to-end operational semantics divergence when unmasked):
    Stripping `IR_INT_CHECKED` from an unmasked `add` on `r0 = I64_MAX, r1 = 1`
    changes the result from `.bigint (2^63)` to wrapped `.small (BitVec.ofInt 64 I64_MIN)`. -/
theorem neg_ctrl_unmasked_elim_diverges_semantics :
    let initSt : State := {
      regs := fun r =>
        if r = 0 then .small (BitVec.ofInt 64 I64_MAX)
        else if r = 1 then .small (BitVec.ofInt 64 1)
        else .small 0,
      rcOps := 0
    }
    let checkedProg   : List Instr := [.binOp 2 .add 0 1 true]
    let uncheckedProg : List Instr := [.binOp 2 .add 0 1 false]
    (evalProg checkedProg initSt).regs 2 ≠ (evalProg uncheckedProg initSt).regs 2 ∧
    (evalProg checkedProg initSt).regs 2 = .bigint (2 ^ 63) ∧
    (evalProg uncheckedProg initSt).regs 2 = .small (BitVec.ofInt 64 I64_MIN) := by
  decide

/-! ============================================================================
    Part 6: Executable Kernel-Checked Boundary Witnesses (`decide`)
    ============================================================================ -/

/-- Exact boundary witness checks for `u32` arithmetic, shifts, bitwise ops, and
    BigInt tag disjointness. -/
theorem witness_bitmask_boundaries :
    ((U32_MASK + U32_MASK).toInt = 2 * U32_MAX) ∧
    (((0 : BitVec 64) - U32_MASK).toInt = -U32_MAX) ∧
    ((U32_MASK <<< 31).toInt = U32_MAX * 2 ^ 31) ∧
    ((U32_MASK <<< 31).toInt ≤ I64_MAX) ∧
    ((U32_MASK &&& BIGINT_TAG_MASK) ≠ BIGINT_TAG_VAL) ∧
    ((BitVec.ofInt 64 SAFE_I62_MAX &&& BIGINT_TAG_MASK) ≠ BIGINT_TAG_VAL) ∧
    ((BitVec.ofInt 64 SAFE_I62_MIN &&& BIGINT_TAG_MASK) ≠ BIGINT_TAG_VAL) := by
  decide

/-- Concrete end-to-end witness: `optBigIntElim` strips ALL `IR_INT_CHECKED` flags
    and `rcGuard`s from a bitmask-bounded `& 0xFFFFFFFF` + `+` + `<< 31` + `^` pipeline,
    and executes identically to the original checked program. -/
theorem witness_optBigIntElim_strips_all_masked_guards :
    let prog : List Instr := [
      .constI64 10 U32_MASK,
      .binOp 2 .bitAnd 0 10 true,
      .binOp 3 .bitAnd 1 10 true,
      .binOp 4 .add 2 3 true,
      .binOp 5 .bitXor 2 3 true,
      .shl 6 2 31 true,
      .rcGuard 4,
      .rcGuard 6
    ]
    let ae0 : AbsEnv := fun r => if r = 0 ∨ r = 1 then .nonBi else .top
    optBigIntElim prog ae0 = [
      .constI64 10 U32_MASK,
      .binOp 2 .bitAnd 0 10 false,
      .binOp 3 .bitAnd 1 10 false,
      .binOp 4 .add 2 3 false,
      .binOp 5 .bitXor 2 3 false,
      .shl 6 2 31 false
    ] := by
  decide

end ZedVerify.BitmaskBigIntElimSound
