/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Bitmask-Bounded Integer Lowering (`& 0xffffffff`, `& 63`, Shifts `0..63`) to
  Unchecked 64-Bit Machine Ops with Exact BigInt Overflow Fallback (`agy6c`)
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/LowerBitmaskNoOverflowSound.lean
  Mirrors:
    - zed/backend/x64_full/lower_bigint.zed (`IR_INT_CHECKED`, `IR_INT_RC_GUARD`,
      `BI_RELOC[#shift_lim] = 63`, `lower_bitop_alu`, `lower_checked_shift_body`,
      `lower_checked_alu_no_bi`, `lower_checked_alu_fast`)
    - zed/selfhost/stage1_driver/ir_opt_bigint_elim_facts.zed (`BI_K[#safe]`, `BI_K[#i64m]`,
      `FullRange`, `in_safe_i62`, `eval_fwd_op_r6`)
    - zed/selfhost/stage1_driver/ir_opt_bigint_elim_eval_aux.zed (`bi_eval_bitwise_i`,
      `bi_eval_bitwise_r6`, `bi_eval_arith_i`, `bi_eval_arith_r6`)
    - zed/selfhost/stage1_driver/ir_opt_bigint_elim_rewrite.zed (`shl_i64_safe`,
      `strip_and_mark_dead_ext`)
    - zed/selfhost/stage1_driver/ir_opt_bigint_elim_mod64.zed (`is_safe_mask_val`,
      `is_mod64_op`, `bi_compute_mod64_safe`)
    - retired C99 rt_shim.c (`g_s1_bigint_active`, `s1_int_dup`,
      `s1_int_drop`, `s1_int_add_slow`, `s1_int_sub_slow`, `s1_int_mul_slow`,
      `s1_int_neg_slow`, `s1_int_bitand`, `s1_int_bitor`, `s1_int_bitxor`,
      `s1_int_shl`, `s1_int_shr`)

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (zero `sorry`, zero `admit`, zero custom `axiom`,
  zero `unsafe`, zero `implemented_by`, zero `extern`, zero `partial`,
  zero `native_decide`, zero `Lean.ofReduceBool`) covering:

    Part 1 — Exact Arbitrary-Precision Integer, Bitmask & 64-Bit Two's-Complement Arithmetic
      - Machine constants (`I64_MIN`, `I64_MAX`, `I64_MOD`, `BI_SAFE_MAX`, `U32_MASK`, `SHIFT63_MASK`)
      - Exact two's-complement projection (`toU64`, `ofU64`, `wrapI64`) and `Mod64Eq` congruence ring
      - Exact arbitrary-precision `intBitAnd`, `intBitOr`, `intBitXor`, `intShl`, `intSar`
      - Hardware 64-bit `machAdd`, `machSub`, `machMul`, `machNeg`, `machBitAnd`, `machBitOr`,
        `machBitXor`, `machShl`, `machSar`, plus x86-64 `shl32; shr32` lowering for `& 0xffffffff`
      - No-overflow theorems for `& 0xffffffff`, `& 63`, non-negative masks `0 ≤ m ≤ BI_SAFE_MAX`,
        `shl_i64_safe` shift bounds, `sar` for `0..63`, and `shl`/`sar` roundtrip overflow check

    Part 2 — Tagged Runtime Value Model (`Val`), BigInt Heap, `g_s1_bigint_active`, & RC Conservation
      - `Val` (`.imm n` vs `.big id`), `BigIntObj`, `BiHeap`, `BiHeapWF`, `ValWF`, `RegEnvWF`
      - `g_s1_bigint_active` invariant: when `false`, heap is empty and every live `Val` is `.imm`
      - Perceus RC operations `biAlloc`, `s1IntDup`, `s1IntDrop`, `liveRefCount`, `RcBalanced`
      - Conservation theorems: `s1IntDup_imm_noop`, `s1IntDrop_imm_noop`, `biAlloc_preserves_wf`,
        `s1IntDup_preserves_wf`, `s1IntDrop_preserves_wf`, `rcBalanced_alloc_fresh`,
        `rcBalanced_dup_copy`, `rcBalanced_drop_clear`

    Part 3 — Checked BigInt-Fallback Operational Semantics vs. Unchecked 64-Bit Machine Semantics
      - Low-ZIR integer IR (`IntOp`, `CheckMode`, `Stmt`, `Program`)
      - Exact arbitrary-precision evaluator `evalOpExact`
      - Checked step `stepChecked` (fast unboxed `i64` path + exact BigInt overflow fallback)
      - Unchecked 64-bit machine step `stepUnchecked` (zero heap allocation, raw 64-bit ops)
      - Inductive multi-step block semantics `execChecked` / `execLowered`
      - `stepChecked_exact_and_wf` (unbounded inputs always compute exact math & preserve `BiHeapWF`)
      - `stepUnchecked_eq_stepChecked_of_safe` (exact state-for-state equality when no-overflow holds)

    Part 4 — Static Range, Bitmask & Non-BigInt Analysis (`FullRange`) Soundness
      - Abstract domain `AbsVal` (`known`, `lo`, `hi`, `nonBi`) & concretization `GammaVal`
      - Forward transfer functions for `constI64`, `bitAnd`, `bitOr`, `bitXor`, `shl`, `sar`,
        `add`, `sub`, `mul`, `neg`, `cmpEq`, `cmpLt`
      - Per-op and whole-block transfer soundness (`absStepStmt_sound`, `absExecBlock_sound`)

    Part 5 — Lowering Pass (`lowerStmt`, `lowerBlock`), Modular `mod64Safe` Chains, & Master Soundness
      - `canStripCheck`, `canElideRcGuard`, `lowerStmt`, `lowerBlock`
      - Direct no-overflow lowering soundness (`lowerStmt_sound`, `lowerBlock_sound`)
      - Modular low-64-bit masked chain lowering (`Mod64Rel`, `mod64_chain_lowering_sound`,
        proving unchecked `add`/`sub`/`mul`/`neg`/`shl (0..63)` chains terminated by
        `& 0xffffffff` or `& 63` match exact arbitrary-precision BigInt semantics!)
      - Unified Master Theorem `lower_bitmask_no_overflow_master_sound`

    Part 6 — Executable Decidable Negative-Control Counterexample Theorems (`¬ ...`)
      - 8 kernel-checked counterexamples proving that dropping any precondition breaks soundness:
        unbounded `I64_MAX + 1` unchecked wrap, `0xffffffff * 0xffffffff` signed `i64` overflow,
        `1 << 63` unmasked sign-bit overflow, negative shift count `-1`, shift count `64` mod-64 wrap,
        unchecked `sar` on heap `BigInt`, eliding `s1_int_drop` on heap `BigInt` leaking RC, and
        `mod64Safe` unchecked add observed by signed `cmpLt`

    Part 7 — Executable Positive Witnesses & Zero-Trust `#guard_msgs` Axiom Audit

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/LowerBitmaskNoOverflowSound.lean
-/

namespace ZedVerify.LowerBitmaskNoOverflowSound

/-! ============================================================================
    Part 1: Exact Arbitrary-Precision Integer, Bitmask & 64-Bit Machine Arithmetic
    ============================================================================ -/

/-- Machine word width in bits. -/
def I64_WIDTH : Nat := 64

/-- Modulus `2^64` for two's-complement 64-bit arithmetic. -/
def I64_MOD : Int := (2 ^ 64 : Nat)

/-- Signed 64-bit minimum `-2^63` (`-9223372036854775808`). -/
def I64_MIN : Int := -((2 ^ 63 : Nat) : Int)

/-- Signed 64-bit maximum `2^63 - 1` (`9223372036854775807`, `BI_K[#i64m]`). -/
def I64_MAX : Int := ((2 ^ 63 : Nat) : Int) - 1

/-- Safe 62-bit bound `2^62 - 1` (`4611686018427387903`, `BI_K[#safe]`). -/
def BI_SAFE_MAX : Int := ((2 ^ 62 : Nat) : Int) - 1

/-- Unsigned 32-bit bitmask `0xffffffff` (`4294967295`, `WIDTH[#u32_max]`). -/
def U32_MASK : Int := ((2 ^ 32 : Nat) : Int) - 1

/-- Shift-count bitmask `63` (`0x3f`, `BI_RELOC[#shift_lim]`). -/
def SHIFT63_MASK : Int := 63

/-- Predicate: `x` fits in signed 64-bit two's-complement `i64` (`[-2^63, 2^63 - 1]`). -/
def inI64 (x : Int) : Prop := I64_MIN ≤ x ∧ x ≤ I64_MAX

/-- Decidable Boolean check for `inI64`. -/
def inI64b (x : Int) : Bool := decide (I64_MIN ≤ x ∧ x ≤ I64_MAX)

theorem inI64b_eq_true_iff (x : Int) : inI64b x = true ↔ inI64 x := by
  unfold inI64b inI64
  simp

theorem inI64b_eq_false_iff (x : Int) : inI64b x = false ↔ ¬ inI64 x := by
  unfold inI64b inI64
  simp

/-- Predicate: `x` lies in the compiler's safe `i62` interval `[-BI_SAFE_MAX, +BI_SAFE_MAX]`. -/
def inSafeI62 (x : Int) : Prop := -BI_SAFE_MAX ≤ x ∧ x ≤ BI_SAFE_MAX

/-- Decidable Boolean check for `inSafeI62`. -/
def inSafeI62b (x : Int) : Bool := decide (-BI_SAFE_MAX ≤ x ∧ x ≤ BI_SAFE_MAX)

theorem inSafeI62_implies_inI64 {x : Int} (h : inSafeI62 x) : inI64 x := by
  unfold inSafeI62 inI64 I64_MIN I64_MAX BI_SAFE_MAX at *
  omega

/-- Unsigned 64-bit residue `x mod 2^64` as a `Nat` in `[0, 2^64)`. -/
def toU64 (x : Int) : Nat := (x % I64_MOD).toNat

/-- Reinterprets an unsigned 64-bit residue `u ∈ [0, 2^64)` as signed `i64`. -/
def ofU64 (u : Nat) : Int :=
  if u < 2 ^ 63 then (u : Int) else (u : Int) - I64_MOD

/-- Signed 64-bit two's-complement wrapping projection `wrapI64 : Int → Int`. -/
def wrapI64 (x : Int) : Int := ofU64 (toU64 x)

theorem i64_mod_pos : (0 : Int) < I64_MOD := by
  unfold I64_MOD
  omega

theorem i64_mod_ne_zero : I64_MOD ≠ 0 := by
  unfold I64_MOD
  omega

theorem emod_i64_bounds (x : Int) : 0 ≤ x % I64_MOD ∧ x % I64_MOD < I64_MOD := by
  exact ⟨Int.emod_nonneg x i64_mod_ne_zero, Int.emod_lt_of_pos x i64_mod_pos⟩

theorem toU64_coe (x : Int) : (toU64 x : Int) = x % I64_MOD := by
  unfold toU64
  have h := (emod_i64_bounds x).1
  omega

theorem toU64_lt (x : Int) : toU64 x < 2 ^ 64 := by
  have h1 := toU64_coe x
  have h2 := (emod_i64_bounds x).2
  unfold I64_MOD at h1 h2
  omega

theorem wrapI64_inI64 (x : Int) : inI64 (wrapI64 x) := by
  unfold wrapI64 ofU64 inI64 I64_MIN I64_MAX I64_MOD
  have hlt := toU64_lt x
  split <;> omega

theorem wrapI64_eq_self_of_inI64 {x : Int} (hx : inI64 x) : wrapI64 x = x := by
  unfold inI64 I64_MIN I64_MAX at hx
  unfold wrapI64 ofU64
  have hcoe := toU64_coe x
  have hmod : x % I64_MOD = if 0 ≤ x then x else x + I64_MOD := by
    unfold I64_MOD
    split
    · exact Int.emod_eq_of_lt (by omega) (by omega)
    · have h1 : (x + (2 ^ 64 : Nat)) % (2 ^ 64 : Nat) = x % (2 ^ 64 : Nat) := by
        rw [Int.add_emod, Int.emod_self, Int.add_zero, Int.emod_emod]
      rw [← h1]
      exact Int.emod_eq_of_lt (by omega) (by omega)
  unfold I64_MOD at hmod hcoe ⊢
  split at hmod <;> split <;> omega

theorem wrapI64_idem (x : Int) : wrapI64 (wrapI64 x) = wrapI64 x :=
  wrapI64_eq_self_of_inI64 (wrapI64_inI64 x)

theorem wrapI64_mod_eq (x : Int) : wrapI64 x % I64_MOD = x % I64_MOD := by
  unfold wrapI64 ofU64
  have hcoe := toU64_coe x
  split
  · rw [hcoe, Int.emod_emod]
  · rw [hcoe, Int.sub_emod, Int.emod_self, Int.sub_zero, Int.emod_emod, Int.emod_emod]

/-- Equivalence relation: two integers agree modulo `2^64` (identical low 64 two's-complement bits). -/
def Mod64Eq (a b : Int) : Prop := a % I64_MOD = b % I64_MOD

theorem mod64Eq_refl (a : Int) : Mod64Eq a a := rfl

theorem mod64Eq_symm {a b : Int} (h : Mod64Eq a b) : Mod64Eq b a := h.symm

theorem mod64Eq_trans {a b c : Int} (h1 : Mod64Eq a b) (h2 : Mod64Eq b c) : Mod64Eq a c :=
  h1.trans h2

theorem mod64Eq_toU64_iff (a b : Int) : Mod64Eq a b ↔ toU64 a = toU64 b := by
  unfold Mod64Eq
  have ha := toU64_coe a
  have hb := toU64_coe b
  constructor
  · intro h; omega
  · intro h; omega

theorem mod64Eq_wrapI64 (x : Int) : Mod64Eq (wrapI64 x) x := wrapI64_mod_eq x

theorem mod64Eq_wrapI64_right (x : Int) : Mod64Eq x (wrapI64 x) := (wrapI64_mod_eq x).symm

theorem mod64Eq_add {a1 a2 b1 b2 : Int} (ha : Mod64Eq a1 a2) (hb : Mod64Eq b1 b2) :
    Mod64Eq (a1 + b1) (a2 + b2) := by
  unfold Mod64Eq at *
  rw [Int.add_emod, ha, hb, ← Int.add_emod]

theorem mod64Eq_sub {a1 a2 b1 b2 : Int} (ha : Mod64Eq a1 a2) (hb : Mod64Eq b1 b2) :
    Mod64Eq (a1 - b1) (a2 - b2) := by
  unfold Mod64Eq at *
  rw [Int.sub_emod, ha, hb, ← Int.sub_emod]

theorem mod64Eq_mul {a1 a2 b1 b2 : Int} (ha : Mod64Eq a1 a2) (hb : Mod64Eq b1 b2) :
    Mod64Eq (a1 * b1) (a2 * b2) := by
  unfold Mod64Eq at *
  rw [Int.mul_emod, ha, hb, ← Int.mul_emod]

theorem mod64Eq_neg {a1 a2 : Int} (ha : Mod64Eq a1 a2) : Mod64Eq (-a1) (-a2) := by
  have h := mod64Eq_sub (mod64Eq_refl 0) ha
  simpa using h

theorem mod64Eq_eq_of_inI64 {a b : Int} (hm : Mod64Eq a b) (ha : inI64 a) (hb : inI64 b) :
    a = b := by
  have h1 : toU64 a = toU64 b := (mod64Eq_toU64_iff a b).mp hm
  have hwa : wrapI64 a = a := wrapI64_eq_self_of_inI64 ha
  have hwb : wrapI64 b = b := wrapI64_eq_self_of_inI64 hb
  rw [← hwa, ← hwb]
  unfold wrapI64
  rw [h1]

/-! ### Exact Arbitrary-Precision Bitwise & Shift Operations on `Int` -/

/-- Exact two's-complement bitwise AND on `Int`.
    For non-negative masks `m ≥ 0`, `intBitAnd x m` extracts the bits of `x` selected by `m`
    (equivalent to `((x % 2^k).toNat &&& m.toNat)` for any `2^k > m`, and specifically
    `(toU64 x &&& m.toNat)` whenever `0 ≤ m < 2^64`).
    For two negative operands (sign bits both `1`), uses De Morgan's law `~((~x) | (~y))`
    where `~a = -a - 1` so all infinite leading sign bits are exact. -/
def intBitAnd (x y : Int) : Int :=
  if 0 ≤ y then
    let w := y.toNat + 1
    let m : Int := (2 ^ w : Nat)
    ((x % m).toNat &&& y.toNat : Nat)
  else if 0 ≤ x then
    let w := x.toNat + 1
    let m : Int := (2 ^ w : Nat)
    ((y % m).toNat &&& x.toNat : Nat)
  else
    let nx := (-x - 1).toNat
    let ny := (-y - 1).toNat
    0 - (((nx ||| ny) : Nat) : Int) - 1

/-- Exact two's-complement bitwise OR on `Int`. -/
def intBitOr (x y : Int) : Int :=
  if 0 ≤ x ∧ 0 ≤ y then
    ((x.toNat ||| y.toNat : Nat) : Int)
  else
    -intBitAnd (-x - 1) (-y - 1) - 1

/-- Exact two's-complement bitwise XOR on `Int`. -/
def intBitXor (x y : Int) : Int :=
  if 0 ≤ x ∧ 0 ≤ y then
    ((x.toNat ^^^ y.toNat : Nat) : Int)
  else if x < 0 ∧ y < 0 then
    (((-x - 1).toNat ^^^ (-y - 1).toNat : Nat) : Int)
  else if 0 ≤ x then
    -(((x.toNat ^^^ (-y - 1).toNat) : Nat) : Int) - 1
  else
    -((((-x - 1).toNat ^^^ y.toNat) : Nat) : Int) - 1

/-- Exact arbitrary-precision arithmetic left shift `x << s` (`x * 2^s` for `s ≥ 0`;
    arithmetic right shift `x / 2^(-s)` for `s < 0`). -/
def intShl (x s : Int) : Int :=
  if 0 ≤ s then x * ((2 ^ s.toNat : Nat) : Int)
  else x / ((2 ^ (-s).toNat : Nat) : Int)

/-- Exact arbitrary-precision arithmetic right shift `x >> s` (`floor(x / 2^s)` for `s ≥ 0`;
    exact left shift `x * 2^(-s)` for `s < 0`). -/
def intSar (x s : Int) : Int :=
  if 0 ≤ s then x / ((2 ^ s.toNat : Nat) : Int)
  else x * ((2 ^ (-s).toNat : Nat) : Int)

/-! ### 64-Bit Unchecked Machine Operations (x86-64 / AArch64 Semantics) -/

/-- Unchecked 64-bit wrapping addition (`add r64, r64`). -/
def machAdd (x y : Int) : Int := wrapI64 (x + y)

/-- Unchecked 64-bit wrapping subtraction (`sub r64, r64`). -/
def machSub (x y : Int) : Int := wrapI64 (x - y)

/-- Unchecked 64-bit wrapping signed multiplication (`imul r64, r64`). -/
def machMul (x y : Int) : Int := wrapI64 (x * y)

/-- Unchecked 64-bit wrapping negation (`neg r64`). -/
def machNeg (x : Int) : Int := wrapI64 (-x)

/-- Unchecked 64-bit bitwise AND (`and r64, r64`). -/
def machBitAnd (x y : Int) : Int := ofU64 (toU64 x &&& toU64 y)

/-- Unchecked 64-bit bitwise OR (`or r64, r64`). -/
def machBitOr (x y : Int) : Int := ofU64 (toU64 x ||| toU64 y)

/-- Unchecked 64-bit bitwise XOR (`xor r64, r64`). -/
def machBitXor (x y : Int) : Int := ofU64 (toU64 x ^^^ toU64 y)

/-- Unchecked 64-bit left shift (`shl r64, cl`): hardware masks shift count by `& 63`. -/
def machShl (x s : Int) : Int :=
  let sc := toU64 s % 64
  wrapI64 (x * ((2 ^ sc : Nat) : Int))

/-- Unchecked 64-bit arithmetic right shift (`sar r64, cl`): hardware masks shift count by `& 63`. -/
def machSar (x s : Int) : Int :=
  let sc := toU64 s % 64
  wrapI64 x / ((2 ^ sc : Nat) : Int)

/-- x86-64 32-bit zero-extension lowering from `lower_bitop_alu`: `shl d, 32; shr d, 32`. -/
def machShl32Shr32 (x : Int) : Int :=
  let u := toU64 x
  let afterShl := (u * 2 ^ 32) % 2 ^ 64
  ((afterShl / 2 ^ 32 : Nat) : Int)

/-! ### Fundamental Bitmask & Shift No-Overflow Lemmas -/

private theorem nat_lt_two_pow_succ (n : Nat) : n < 2 ^ (n + 1) := by
  induction n with
  | zero => omega
  | succ k ih =>
    have hpow : 2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := by
      rw [Nat.pow_succ]; omega
    omega

private theorem two_pow_pos_int (k : Nat) : (0 : Int) < ((2 ^ k : Nat) : Int) := by
  have h : 0 < 2 ^ k := Nat.two_pow_pos k
  omega

private theorem int_emod_two_pow_toNat_testBit (x : Int) (k1 k2 i : Nat)
    (hi1 : i < k1) (hi2 : i < k2) :
    (x % ((2 ^ k1 : Nat) : Int)).toNat.testBit i =
    (x % ((2 ^ k2 : Nat) : Int)).toNat.testBit i := by
  have h1 : ∀ k : Nat, i < k →
      (x % ((2 ^ k : Nat) : Int)).toNat.testBit i =
      (x % ((2 ^ (i + 1) : Nat) : Int)).toNat.testBit i := by
    intro k hik
    have hpow : (2 ^ k : Nat) = 2 ^ (i + 1) * 2 ^ (k - (i + 1)) := by
      rw [← Nat.pow_add]
      congr 1
      omega
    have hmod : (x % ((2 ^ k : Nat) : Int)) % ((2 ^ (i + 1) : Nat) : Int) =
                x % ((2 ^ (i + 1) : Nat) : Int) := by
      have hdvd : ((2 ^ (i + 1) : Nat) : Int) ∣ ((2 ^ k : Nat) : Int) := by
        refine ⟨(2 ^ (k - (i + 1)) : Nat), ?_⟩
        exact_mod_cast hpow
      exact Int.emod_emod_of_dvd x hdvd
    have hp1 : (0 : Int) < ((2 ^ k : Nat) : Int) := two_pow_pos_int k
    have hp2 : (0 : Int) < ((2 ^ (i + 1) : Nat) : Int) := two_pow_pos_int (i + 1)
    have hnn1 : 0 ≤ x % ((2 ^ k : Nat) : Int) := Int.emod_nonneg x (by omega)
    have hnn2 : 0 ≤ x % ((2 ^ (i + 1) : Nat) : Int) := Int.emod_nonneg x (by omega)
    have hnat : (x % ((2 ^ k : Nat) : Int)).toNat % 2 ^ (i + 1) =
                (x % ((2 ^ (i + 1) : Nat) : Int)).toNat := by
      apply Int.ofNat.inj
      change (((x % ((2 ^ k : Nat) : Int)).toNat % 2 ^ (i + 1) : Nat) : Int) =
             (((x % ((2 ^ (i + 1) : Nat) : Int)).toNat : Nat) : Int)
      rw [Int.natCast_emod, Int.toNat_of_nonneg hnn1, Int.toNat_of_nonneg hnn2, hmod]
    rw [← hnat, Nat.testBit_mod_two_pow]
    simp
  rw [h1 k1 hi1, h1 k2 hi2]

/-- Core bridge lemma: for any non-negative mask `0 ≤ m < 2^64`, exact arbitrary-precision
    `intBitAnd x m` depends ONLY on the low 64 bits `toU64 x` and equals `(toU64 x &&& m.toNat)`. -/
theorem intBitAnd_nonneg_lt64_eq_toU64 (x m : Int) (hm0 : 0 ≤ m) (hm64 : m < I64_MOD) :
    intBitAnd x m = ((toU64 x &&& m.toNat : Nat) : Int) := by
  unfold intBitAnd
  simp only [hm0, ↓reduceIte]
  congr 1
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_and]
  by_cases hmi : m.toNat.testBit i = true
  · have hi1 : i < m.toNat + 1 := by
      rcases Nat.lt_or_ge i (m.toNat + 1) with hlt | hge
      · exact hlt
      · have hlt : m.toNat < 2 ^ i :=
          Nat.lt_of_lt_of_le (nat_lt_two_pow_succ m.toNat) (Nat.pow_le_pow_right (by omega) hge)
        have hf : m.toNat.testBit i = false := Nat.testBit_lt_two_pow hlt
        rw [hf] at hmi; contradiction
    have hi2 : i < 64 := by
      rcases Nat.lt_or_ge i 64 with hlt | hge
      · exact hlt
      · have hm_lt : m.toNat < 2 ^ 64 := by
          unfold I64_MOD at hm64; omega
        have hlt : m.toNat < 2 ^ i :=
          Nat.lt_of_lt_of_le hm_lt (Nat.pow_le_pow_right (by omega) hge)
        have hf : m.toNat.testBit i = false := Nat.testBit_lt_two_pow hlt
        rw [hf] at hmi; contradiction
    unfold toU64 I64_MOD
    rw [int_emod_two_pow_toNat_testBit x (m.toNat + 1) 64 i hi1 hi2]
  · simp [hmi]

/-- Any non-negative mask `0 ≤ m` bounds `intBitAnd x m` tightly in `[0, m]`. -/
theorem intBitAnd_nonneg_bounds (x m : Int) (hm0 : 0 ≤ m) :
    0 ≤ intBitAnd x m ∧ intBitAnd x m ≤ m := by
  unfold intBitAnd
  simp only [hm0, ↓reduceIte]
  have hle : ((x % ((2 ^ (m.toNat + 1) : Nat) : Int)).toNat &&& m.toNat) ≤ m.toNat :=
    Nat.and_le_right
  omega

/-- Exact `& 0xffffffff` always yields a value in `[0, 0xffffffff]` (hence in `inSafeI62` and `inI64`). -/
theorem intBitAnd_u32Mask_bounds (x : Int) :
    0 ≤ intBitAnd x U32_MASK ∧ intBitAnd x U32_MASK ≤ U32_MASK :=
  intBitAnd_nonneg_bounds x U32_MASK (by unfold U32_MASK; omega)

theorem intBitAnd_u32Mask_inSafeI62 (x : Int) : inSafeI62 (intBitAnd x U32_MASK) := by
  have h := intBitAnd_u32Mask_bounds x
  unfold inSafeI62 U32_MASK BI_SAFE_MAX at *
  omega

theorem intBitAnd_u32Mask_inI64 (x : Int) : inI64 (intBitAnd x U32_MASK) :=
  inSafeI62_implies_inI64 (intBitAnd_u32Mask_inSafeI62 x)

/-- Exact `& 63` always yields a valid 64-bit shift count in `[0, 63]`. -/
theorem intBitAnd_63_bounds (x : Int) :
    0 ≤ intBitAnd x SHIFT63_MASK ∧ intBitAnd x SHIFT63_MASK ≤ 63 :=
  intBitAnd_nonneg_bounds x SHIFT63_MASK (by unfold SHIFT63_MASK; omega)

theorem intBitAnd_63_inSafeI62 (x : Int) : inSafeI62 (intBitAnd x SHIFT63_MASK) := by
  have h := intBitAnd_63_bounds x
  unfold inSafeI62 BI_SAFE_MAX at *
  omega

/-- Key `mod64Safe` invariance theorem: for any non-negative mask `0 ≤ m < 2^64`,
    `intBitAnd a m` depends ONLY on `a mod 2^64`! Thus wrapping intermediate ops modulo `2^64`
    produces the exact same result after masking! -/
theorem intBitAnd_mod64_invariant {a b m : Int} (hab : Mod64Eq a b) (hm0 : 0 ≤ m) (hm64 : m < I64_MOD) :
    intBitAnd a m = intBitAnd b m := by
  rw [intBitAnd_nonneg_lt64_eq_toU64 a m hm0 hm64,
      intBitAnd_nonneg_lt64_eq_toU64 b m hm0 hm64]
  have h := (mod64Eq_toU64_iff a b).mp hab
  rw [h]

/-- Exact equivalence of hardware `machBitAnd x m` and arbitrary-precision `intBitAnd x m`
    for any non-negative mask `0 ≤ m ≤ I64_MAX`. -/
theorem machBitAnd_eq_intBitAnd_nonneg_mask (x m : Int) (hm0 : 0 ≤ m) (hmMax : m ≤ I64_MAX) :
    machBitAnd x m = intBitAnd x m := by
  have hm64 : m < I64_MOD := by unfold I64_MAX I64_MOD at *; omega
  rw [intBitAnd_nonneg_lt64_eq_toU64 x m hm0 hm64]
  unfold machBitAnd ofU64
  have htm : toU64 m = m.toNat := by
    have hcoe := toU64_coe m
    have hmod : m % I64_MOD = m := Int.emod_eq_of_lt hm0 hm64
    omega
  rw [htm]
  have hlt : (toU64 x &&& m.toNat) < 2 ^ 63 := by
    have hle : (toU64 x &&& m.toNat) ≤ m.toNat := Nat.and_le_right
    unfold I64_MAX at hmMax
    omega
  simp [hlt]

/-- Soundness of `lower_bitop_alu` in `lower_bigint.zed`:
    lowering `x & 0xffffffff` to `shl d, 32; shr d, 32` is bit-for-bit identical to
    exact arbitrary-precision `intBitAnd x U32_MASK`! -/
theorem machShl32Shr32_eq_intBitAnd_u32Mask (x : Int) :
    machShl32Shr32 x = intBitAnd x U32_MASK := by
  rw [intBitAnd_nonneg_lt64_eq_toU64 x U32_MASK (by unfold U32_MASK; omega)
      (by unfold U32_MASK I64_MOD; omega)]
  unfold machShl32Shr32 U32_MASK
  dsimp only
  congr 1
  have hmask : (((2 ^ 32 : Nat) : Int) - 1).toNat = 2 ^ 32 - 1 := by omega
  rw [hmask, Nat.and_two_pow_sub_one_eq_mod]
  have hu : toU64 x < 2 ^ 64 := toU64_lt x
  omega

/-- Exact equivalence of `machBitAnd`, `machBitOr`, `machBitXor` with arbitrary-precision
    `intBitAnd`, `intBitOr`, `intBitXor` on non-negative `i64` operands. -/
theorem intBitAnd_nonneg_nonneg (x y : Int) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hx64 : x < I64_MOD) (hy64 : y < I64_MOD) :
    intBitAnd x y = ((x.toNat &&& y.toNat : Nat) : Int) := by
  rw [intBitAnd_nonneg_lt64_eq_toU64 x y hy hy64]
  have htx : toU64 x = x.toNat := by
    have hcoe := toU64_coe x
    have hmod : x % I64_MOD = x := Int.emod_eq_of_lt hx hx64
    omega
  rw [htx]

theorem machBitOr_eq_intBitOr_nonneg {x y : Int} (hx0 : 0 ≤ x) (hxM : x ≤ I64_MAX)
    (hy0 : 0 ≤ y) (hyM : y ≤ I64_MAX) :
    machBitOr x y = intBitOr x y := by
  unfold machBitOr intBitOr ofU64
  have htx : toU64 x = x.toNat := by
    have hcoe := toU64_coe x
    have hmod : x % I64_MOD = x := Int.emod_eq_of_lt hx0 (by unfold I64_MAX I64_MOD at *; omega)
    omega
  have hty : toU64 y = y.toNat := by
    have hcoe := toU64_coe y
    have hmod : y % I64_MOD = y := Int.emod_eq_of_lt hy0 (by unfold I64_MAX I64_MOD at *; omega)
    omega
  rw [htx, hty]
  have hlt : (x.toNat ||| y.toNat) < 2 ^ 63 :=
    Nat.or_lt_two_pow (by unfold I64_MAX at hxM; omega) (by unfold I64_MAX at hyM; omega)
  simp [hx0, hy0, hlt]

theorem machBitXor_eq_intBitXor_nonneg {x y : Int} (hx0 : 0 ≤ x) (hxM : x ≤ I64_MAX)
    (hy0 : 0 ≤ y) (hyM : y ≤ I64_MAX) :
    machBitXor x y = intBitXor x y := by
  unfold machBitXor intBitXor ofU64
  have htx : toU64 x = x.toNat := by
    have hcoe := toU64_coe x
    have hmod : x % I64_MOD = x := Int.emod_eq_of_lt hx0 (by unfold I64_MAX I64_MOD at *; omega)
    omega
  have hty : toU64 y = y.toNat := by
    have hcoe := toU64_coe y
    have hmod : y % I64_MOD = y := Int.emod_eq_of_lt hy0 (by unfold I64_MAX I64_MOD at *; omega)
    omega
  rw [htx, hty]
  have hlt : (x.toNat ^^^ y.toNat) < 2 ^ 63 :=
    Nat.xor_lt_two_pow (by unfold I64_MAX at hxM; omega) (by unfold I64_MAX at hyM; omega)
  simp [hx0, hy0, hlt]

/-- Adding two `& 0xffffffff`-bounded integers NEVER overflows `i64` (or `inSafeI62`). -/
theorem u32_add_no_overflow {x y : Int}
    (hx : 0 ≤ x ∧ x ≤ U32_MASK) (hy : 0 ≤ y ∧ y ≤ U32_MASK) :
    inI64 (x + y) ∧ machAdd x y = x + y := by
  have h : inI64 (x + y) := by
    unfold inI64 I64_MIN I64_MAX U32_MASK at *; omega
  exact ⟨h, wrapI64_eq_self_of_inI64 h⟩

/-- Subtracting two `& 0xffffffff`-bounded integers NEVER overflows `i64` (or `inSafeI62`). -/
theorem u32_sub_no_overflow {x y : Int}
    (hx : 0 ≤ x ∧ x ≤ U32_MASK) (hy : 0 ≤ y ∧ y ≤ U32_MASK) :
    inI64 (x - y) ∧ machSub x y = x - y := by
  have h : inI64 (x - y) := by
    unfold inI64 I64_MIN I64_MAX U32_MASK at *; omega
  exact ⟨h, wrapI64_eq_self_of_inI64 h⟩

/-- Multiplying a `u32` (`& 0xffffffff`) by a `u31` (`& 0x7fffffff`) NEVER overflows signed `i64`. -/
theorem u32_mul_u31_no_overflow {x y : Int}
    (hx : 0 ≤ x ∧ x ≤ U32_MASK) (hy : 0 ≤ y ∧ y ≤ ((2 ^ 31 : Nat) : Int) - 1) :
    inI64 (x * y) ∧ machMul x y = x * y := by
  have hle : x * y ≤ U32_MASK * (((2 ^ 31 : Nat) : Int) - 1) :=
    Int.mul_le_mul hx.2 hy.2 hy.1 (by unfold U32_MASK; omega)
  have hnn : 0 ≤ x * y := Int.mul_nonneg hx.1 hy.1
  have h : inI64 (x * y) := by
    unfold inI64 I64_MIN I64_MAX U32_MASK at *; omega
  exact ⟨h, wrapI64_eq_self_of_inI64 h⟩

/-! ### Exact Shift Soundness (`0..63` Arithmetic Right Shift & Bounded Left Shift) -/

private theorem toU64_mod64_of_range {s : Int} (hs0 : 0 ≤ s) (hs63 : s ≤ 63) :
    toU64 s % 64 = s.toNat := by
  have hcoe := toU64_coe s
  have hmod : s % I64_MOD = s := Int.emod_eq_of_lt hs0 (by unfold I64_MOD; omega)
  omega

/-- Arithmetic right shift (`sar`) of ANY signed 64-bit integer by `s ∈ [0, 63]` NEVER overflows
    `i64`, and hardware `machSar x s` equals exact arbitrary-precision `intSar x s`! -/
theorem intSar_inI64_of_inI64 {x s : Int} (hx : inI64 x) (hs0 : 0 ≤ s) (_hs63 : s ≤ 63) :
    inI64 (intSar x s) := by
  unfold intSar
  simp only [hs0, ↓reduceIte]
  unfold inI64 I64_MIN I64_MAX at *
  have hd_pos : (0 : Int) < ((2 ^ s.toNat : Nat) : Int) := two_pow_pos_int s.toNat
  have hd_ge1 : (1 : Int) ≤ ((2 ^ s.toNat : Nat) : Int) := by omega
  have h1 : x / ((2 ^ s.toNat : Nat) : Int) ≤ I64_MAX := by
    by_cases hxn : 0 ≤ x
    · have hle := Int.ediv_le_self ((2 ^ s.toNat : Nat) : Int) hxn
      unfold I64_MAX at *; omega
    · have hle0 : x / ((2 ^ s.toNat : Nat) : Int) ≤ 0 := by
        have hstep := Int.ediv_le_ediv hd_pos (by omega : x ≤ 0)
        simpa using hstep
      unfold I64_MAX; omega
  have h2 : I64_MIN ≤ x / ((2 ^ s.toNat : Nat) : Int) := by
    have hmul : I64_MIN * ((2 ^ s.toNat : Nat) : Int) ≤ x := by
      have hmin_neg : I64_MIN ≤ 0 := by unfold I64_MIN; omega
      have hstep : I64_MIN * ((2 ^ s.toNat : Nat) : Int) ≤ I64_MIN * 1 :=
        Int.mul_le_mul_of_nonpos_left hmin_neg hd_ge1
      unfold I64_MIN at *; omega
    have hstep := Int.ediv_le_ediv hd_pos hmul
    rw [Int.mul_ediv_cancel I64_MIN (by omega)] at hstep
    exact hstep
  unfold I64_MIN at h2
  unfold I64_MAX at h1
  exact ⟨h2, h1⟩

theorem machSar_eq_intSar_of_inI64 {x s : Int} (hx : inI64 x) (hs0 : 0 ≤ s) (hs63 : s ≤ 63) :
    machSar x s = intSar x s := by
  unfold machSar intSar
  simp only [hs0, ↓reduceIte]
  rw [toU64_mod64_of_range hs0 hs63, wrapI64_eq_self_of_inI64 hx]

/-- Soundness of `shl_i64_safe` from `ir_opt_bigint_elim_rewrite.zed`:
    if `0 ≤ s ≤ 62` and `-(I64_MAX / 2^s) ≤ x ≤ I64_MAX / 2^s`, then exact `intShl x s`
    fits in `i64` and equals unchecked 64-bit `machShl x s`! -/
def shlI64SafeBounds (x s : Int) : Prop :=
  0 ≤ s ∧ s ≤ 62 ∧
  -(I64_MAX / ((2 ^ s.toNat : Nat) : Int)) ≤ x ∧
  x ≤ I64_MAX / ((2 ^ s.toNat : Nat) : Int)

theorem intShl_inI64_of_safe {x s : Int} (h : shlI64SafeBounds x s) :
    inI64 (intShl x s) := by
  rcases h with ⟨hs0, _hs62, hlo, hhi⟩
  unfold intShl
  simp only [hs0, ↓reduceIte]
  have hd_pos : (0 : Int) < ((2 ^ s.toNat : Nat) : Int) := two_pow_pos_int s.toNat
  have hrem := Int.emod_add_mul_ediv I64_MAX ((2 ^ s.toNat : Nat) : Int)
  have hmod_nn : 0 ≤ I64_MAX % ((2 ^ s.toNat : Nat) : Int) := Int.emod_nonneg I64_MAX (by omega)
  have hupper : (I64_MAX / ((2 ^ s.toNat : Nat) : Int)) * ((2 ^ s.toNat : Nat) : Int) ≤ I64_MAX := by
    have : ((2 ^ s.toNat : Nat) : Int) * (I64_MAX / ((2 ^ s.toNat : Nat) : Int)) ≤ I64_MAX := by omega
    rw [Int.mul_comm] at this; exact this
  have h1 : x * ((2 ^ s.toNat : Nat) : Int) ≤ I64_MAX :=
    Int.le_trans (Int.mul_le_mul_of_nonneg_right hhi (by omega)) hupper
  have h2 : I64_MIN ≤ x * ((2 ^ s.toNat : Nat) : Int) := by
    have hlo' : -(I64_MAX / ((2 ^ s.toNat : Nat) : Int)) * ((2 ^ s.toNat : Nat) : Int) ≤
                x * ((2 ^ s.toNat : Nat) : Int) :=
      Int.mul_le_mul_of_nonneg_right hlo (by omega)
    rw [Int.neg_mul] at hlo'
    unfold I64_MIN I64_MAX at *
    omega
  exact ⟨h2, h1⟩

theorem machShl_eq_intShl_of_safe {x s : Int} (h : shlI64SafeBounds x s) :
    machShl x s = intShl x s := by
  have hin := intShl_inI64_of_safe h
  rcases h with ⟨hs0, hs62, _, _⟩
  unfold machShl intShl at *
  simp only [hs0, ↓reduceIte] at hin ⊢
  rw [toU64_mod64_of_range hs0 (by omega)]
  exact wrapI64_eq_self_of_inI64 hin

/-- Exactness of the `lower_checked_shift_body` roundtrip overflow check in `lower_bigint.zed`
    (`shl d, s; mov r10, d; sar r10, s; cmp r10, orig`):
    for `inI64 x` and `0 ≤ s ≤ 63`, `machSar (machShl x s) s = x ↔ inI64 (intShl x s)`! -/
theorem machShl_roundtrip_iff_inI64 {x s : Int} (_hx : inI64 x) (hs0 : 0 ≤ s) (hs63 : s ≤ 63) :
    machSar (machShl x s) s = x ↔ inI64 (intShl x s) := by
  have hd_pos : (0 : Int) < ((2 ^ s.toNat : Nat) : Int) := two_pow_pos_int s.toNat
  have hsc : toU64 s % 64 = s.toNat := toU64_mod64_of_range hs0 hs63
  unfold machSar machShl intShl
  simp only [hs0, ↓reduceIte]
  rw [hsc, wrapI64_idem]
  constructor
  · intro hrt
    have hmul_mod : Mod64Eq (wrapI64 (x * ((2 ^ s.toNat : Nat) : Int)))
                            (x * ((2 ^ s.toNat : Nat) : Int)) :=
      mod64Eq_wrapI64 _
    have hd_dvd : ((2 ^ s.toNat : Nat) : Int) ∣ I64_MOD := by
      refine ⟨(2 ^ (64 - s.toNat) : Nat), ?_⟩
      unfold I64_MOD
      have hpow : 2 ^ 64 = 2 ^ s.toNat * 2 ^ (64 - s.toNat) := by
        rw [← Nat.pow_add]; congr 1; omega
      exact_mod_cast hpow
    have hw_mod : wrapI64 (x * ((2 ^ s.toNat : Nat) : Int)) % ((2 ^ s.toNat : Nat) : Int) = 0 := by
      have h1 : wrapI64 (x * ((2 ^ s.toNat : Nat) : Int)) % ((2 ^ s.toNat : Nat) : Int) =
                (wrapI64 (x * ((2 ^ s.toNat : Nat) : Int)) % I64_MOD) % ((2 ^ s.toNat : Nat) : Int) :=
        (Int.emod_emod_of_dvd _ hd_dvd).symm
      rw [h1, hmul_mod, Int.emod_emod_of_dvd _ hd_dvd]
      exact Int.mul_emod_left x ((2 ^ s.toNat : Nat) : Int)
    have hdecomp := Int.emod_add_mul_ediv (wrapI64 (x * ((2 ^ s.toNat : Nat) : Int)))
                                          ((2 ^ s.toNat : Nat) : Int)
    rw [hw_mod, Int.zero_add, hrt, Int.mul_comm] at hdecomp
    rw [hdecomp]
    exact wrapI64_inI64 _
  · intro hin
    rw [wrapI64_eq_self_of_inI64 hin]
    exact Int.mul_ediv_cancel x (by omega)

/-- Even when `s ∈ [0, 63]` and `x * 2^s` overflows `i64` (e.g. `1 << 63`), unchecked
    `machShl` preserves exact `mod 2^64` congruence for downstream bitmask consumers! -/
theorem machShl_mod64_eq {x1 x2 s : Int} (hx : Mod64Eq x1 x2) (hs0 : 0 ≤ s) (hs63 : s ≤ 63) :
    Mod64Eq (machShl x1 s) (intShl x2 s) := by
  unfold machShl intShl
  simp only [hs0, ↓reduceIte]
  rw [toU64_mod64_of_range hs0 hs63]
  exact mod64Eq_trans (mod64Eq_wrapI64 _) (mod64Eq_mul hx (mod64Eq_refl _))

/-- Modular congruence for unchecked 64-bit bitwise AND, OR, XOR. -/
theorem machBitAnd_mod64_eq {x1 x2 y1 y2 : Int} (hx : Mod64Eq x1 x2) (hy : Mod64Eq y1 y2) :
    machBitAnd x1 y1 = machBitAnd x2 y2 := by
  unfold machBitAnd
  rw [(mod64Eq_toU64_iff x1 x2).mp hx, (mod64Eq_toU64_iff y1 y2).mp hy]

theorem machBitOr_mod64_eq {x1 x2 y1 y2 : Int} (hx : Mod64Eq x1 x2) (hy : Mod64Eq y1 y2) :
    machBitOr x1 y1 = machBitOr x2 y2 := by
  unfold machBitOr
  rw [(mod64Eq_toU64_iff x1 x2).mp hx, (mod64Eq_toU64_iff y1 y2).mp hy]

theorem machBitXor_mod64_eq {x1 x2 y1 y2 : Int} (hx : Mod64Eq x1 x2) (hy : Mod64Eq y1 y2) :
    machBitXor x1 y1 = machBitXor x2 y2 := by
  unfold machBitXor
  rw [(mod64Eq_toU64_iff x1 x2).mp hx, (mod64Eq_toU64_iff y1 y2).mp hy]

/-- On masked values (`& 0xffffffff`, `& 63`, or any `0 ≤ m ≤ I64_MAX`), unchecked
    `machAdd`/`machSub`/`machMul`/`machNeg`/`machShl` followed by `& m` equals exact
    arbitrary-precision arithmetic followed by `& m`! -/
theorem mod64_masked_add_exact (a b m : Int) (hm0 : 0 ≤ m) (hmMax : m ≤ I64_MAX) :
    machBitAnd (machAdd a b) m = intBitAnd (a + b) m := by
  rw [machBitAnd_eq_intBitAnd_nonneg_mask _ m hm0 hmMax]
  exact intBitAnd_mod64_invariant (mod64Eq_wrapI64 (a + b)) hm0 (by unfold I64_MAX I64_MOD at *; omega)

theorem mod64_masked_sub_exact (a b m : Int) (hm0 : 0 ≤ m) (hmMax : m ≤ I64_MAX) :
    machBitAnd (machSub a b) m = intBitAnd (a - b) m := by
  rw [machBitAnd_eq_intBitAnd_nonneg_mask _ m hm0 hmMax]
  exact intBitAnd_mod64_invariant (mod64Eq_wrapI64 (a - b)) hm0 (by unfold I64_MAX I64_MOD at *; omega)

theorem mod64_masked_mul_exact (a b m : Int) (hm0 : 0 ≤ m) (hmMax : m ≤ I64_MAX) :
    machBitAnd (machMul a b) m = intBitAnd (a * b) m := by
  rw [machBitAnd_eq_intBitAnd_nonneg_mask _ m hm0 hmMax]
  exact intBitAnd_mod64_invariant (mod64Eq_wrapI64 (a * b)) hm0 (by unfold I64_MAX I64_MOD at *; omega)

theorem mod64_masked_shl_exact (a s m : Int) (hs0 : 0 ≤ s) (hs63 : s ≤ 63)
    (hm0 : 0 ≤ m) (hmMax : m ≤ I64_MAX) :
    machBitAnd (machShl a s) m = intBitAnd (intShl a s) m := by
  rw [machBitAnd_eq_intBitAnd_nonneg_mask _ m hm0 hmMax]
  exact intBitAnd_mod64_invariant (machShl_mod64_eq (mod64Eq_refl a) hs0 hs63)
    hm0 (by unfold I64_MAX I64_MOD at *; omega)


/-! ============================================================================
    Part 2: Tagged Runtime Value Model, BigInt Heap, `g_s1_bigint_active`, & RC Conservation
    ============================================================================ -/

/-- Heap identifier for a boxed `BigInt` object (`S1BigInt*`). -/
abbrev BigIntId := Nat

/-- Virtual register identifier in Low-ZIR (`IrFunc`). -/
abbrev VReg := Nat

/-- Functional map update helper. -/
def mapUpdate {α β : Type} [DecidableEq α] (f : α → β) (k : α) (v : β) : α → β :=
  fun x => if x = k then v else f x

@[simp] theorem mapUpdate_self {α β : Type} [DecidableEq α] (f : α → β) (k : α) (v : β) :
    mapUpdate f k v k = v := by
  unfold mapUpdate; simp

@[simp] theorem mapUpdate_other {α β : Type} [DecidableEq α] (f : α → β) (k k' : α) (v : β)
    (h : k' ≠ k) : mapUpdate f k v k' = f k' := by
  unfold mapUpdate; simp [h]

/-- Boxed heap `BigInt` object storing exact arbitrary-precision value and Perceus refcount. -/
structure BigIntObj where
  val : Int
  rc : Nat
  deriving DecidableEq, Repr

/-- Runtime integer value: unboxed signed 64-bit immediate `.imm n` or heap `BigInt` handle `.big id`. -/
inductive Val where
  | imm (n : Int)
  | big (id : BigIntId)
  deriving DecidableEq, Repr

/-- Runtime BigInt heap mirroring `rt_shim.c` (`g_s1_bigint_active` + allocated `S1BigInt` objects). -/
structure BiHeap where
  objs : BigIntId → Option BigIntObj
  nextId : BigIntId
  bigintActive : Bool

/-- Initial empty heap with `g_s1_bigint_active == 0`. -/
def BiHeap.empty : BiHeap :=
  { objs := fun _ => none, nextId := 0, bigintActive := false }

/-- Register file mapping virtual registers to runtime values. -/
abbrev RegEnv := VReg → Option Val

/-- Initial empty register file. -/
def RegEnv.empty : RegEnv := fun _ => none

/-- Semantic integer denotation of a runtime `Val` under heap `H`. -/
def valDenote (H : BiHeap) : Val → Option Int
  | .imm n => some n
  | .big id => (H.objs id).map (·.val)

/-- Well-formedness of a runtime `Val` under heap `H`. -/
def ValWF (H : BiHeap) : Val → Prop
  | .imm n => inI64 n
  | .big id => ∃ obj, H.objs id = some obj ∧ obj.rc > 0

/-- Well-formedness invariant of `BiHeap`:
    1. Every ID `≥ nextId` is unallocated (freshness).
    2. Every allocated `BigIntObj` has positive refcount `rc > 0`.
    3. `g_s1_bigint_active == false` implies NO `BigIntObj` exists on the heap. -/
structure BiHeapWF (H : BiHeap) : Prop where
  fresh : ∀ id, H.nextId ≤ id → H.objs id = none
  rcPos : ∀ id obj, H.objs id = some obj → obj.rc > 0
  activeFlag : H.bigintActive = false → ∀ id, H.objs id = none

theorem biHeapWF_empty : BiHeapWF BiHeap.empty :=
  ⟨fun _ _ => rfl, fun _ _ h => by simp [BiHeap.empty] at h, fun _ _ => rfl⟩

/-- When `g_s1_bigint_active == false`, every well-formed `Val` is guaranteed to be an unboxed `.imm n`. -/
theorem valWF_imm_of_not_active {H : BiHeap} {v : Val}
    (hWF : BiHeapWF H) (hAct : H.bigintActive = false) (hv : ValWF H v) :
    ∃ n, v = .imm n ∧ inI64 n := by
  cases v with
  | imm n => exact ⟨n, rfl, hv⟩
  | big id =>
    rcases hv with ⟨obj, hobj, _⟩
    rw [hWF.activeFlag hAct id] at hobj
    contradiction

/-- Register file well-formedness over a finite register bound `regBound`. -/
def RegEnvWF (H : BiHeap) (regBound : Nat) (env : RegEnv) : Prop :=
  (∀ r, regBound ≤ r → env r = none) ∧
  (∀ r v, env r = some v → ValWF H v)

theorem regEnvWF_empty (H : BiHeap) (regBound : Nat) : RegEnvWF H regBound RegEnv.empty :=
  ⟨fun _ _ => rfl, fun _ _ h => by simp [RegEnv.empty] at h⟩

/-- Allocates a fresh `BigInt` object on `H` with `rc = 1` and sets `g_s1_bigint_active := true`. -/
def biAlloc (H : BiHeap) (z : Int) : BiHeap × Val :=
  let id := H.nextId
  let H' : BiHeap :=
    { objs := mapUpdate H.objs id (some { val := z, rc := 1 })
      nextId := id + 1
      bigintActive := true }
  (H', .big id)

/-- Runtime `s1_int_dup` with inline `g_s1_bigint_active` fast guard (`IR_INT_RC_GUARD`). -/
def s1IntDup (H : BiHeap) (v : Val) : BiHeap :=
  if !H.bigintActive then H
  else match v with
  | .imm _ => H
  | .big id =>
    match H.objs id with
    | none => H
    | some obj => { H with objs := mapUpdate H.objs id (some { obj with rc := obj.rc + 1 }) }

/-- Runtime `s1_int_drop` with inline `g_s1_bigint_active` fast guard (`IR_INT_RC_GUARD`).
    Frees the `BigInt` object (`none`) when `rc` drops to `0`. -/
def s1IntDrop (H : BiHeap) (v : Val) : BiHeap :=
  if !H.bigintActive then H
  else match v with
  | .imm _ => H
  | .big id =>
    match H.objs id with
    | none => H
    | some obj =>
      if obj.rc ≤ 1 then
        { H with objs := mapUpdate H.objs id none }
      else
        { H with objs := mapUpdate H.objs id (some { obj with rc := obj.rc - 1 }) }

/-- Core RC-guard elision lemma: `s1_int_dup` on any unboxed `.imm n` is an exact no-op! -/
theorem s1IntDup_imm_noop (H : BiHeap) (n : Int) : s1IntDup H (.imm n) = H := by
  unfold s1IntDup
  cases H.bigintActive <;> rfl

/-- Core RC-guard elision lemma: `s1_int_drop` on any unboxed `.imm n` is an exact no-op! -/
theorem s1IntDrop_imm_noop (H : BiHeap) (n : Int) : s1IntDrop H (.imm n) = H := by
  unfold s1IntDrop
  cases H.bigintActive <;> rfl

theorem biAlloc_preserves_wf {H : BiHeap} (hWF : BiHeapWF H) (z : Int) :
    let res := biAlloc H z
    BiHeapWF res.1 ∧ ValWF res.1 res.2 ∧ valDenote res.1 res.2 = some z := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro id hid
    change H.nextId + 1 ≤ id at hid
    change mapUpdate H.objs H.nextId (some { val := z, rc := 1 }) id = none
    have hne : id ≠ H.nextId := by unfold BigIntId at *; omega
    rw [mapUpdate_other _ _ _ _ hne]
    exact hWF.fresh id (by unfold BigIntId at *; omega)
  · intro id obj hobj
    change mapUpdate H.objs H.nextId (some { val := z, rc := 1 }) id = some obj at hobj
    by_cases heq : id = H.nextId
    · subst heq
      rw [mapUpdate_self] at hobj
      injection hobj with hobj; subst hobj; exact Nat.zero_lt_one
    · rw [mapUpdate_other _ _ _ _ heq] at hobj
      exact hWF.rcPos id obj hobj
  · intro h; simp [biAlloc] at h
  · exact ⟨{ val := z, rc := 1 }, by simp [biAlloc], Nat.zero_lt_one⟩
  · simp [valDenote, biAlloc]

theorem biAlloc_preserves_existing_valWF {H : BiHeap} (hWF : BiHeapWF H) {v : Val} (z : Int)
    (hv : ValWF H v) : ValWF (biAlloc H z).1 v := by
  cases v with
  | imm n => exact hv
  | big id =>
    rcases hv with ⟨obj, hobj, hpos⟩
    have hne : id ≠ H.nextId := by
      intro heq; subst heq
      rw [hWF.fresh H.nextId (Nat.le_refl _)] at hobj
      contradiction
    exact ⟨obj, by simp [biAlloc, hne, hobj], hpos⟩

theorem biAlloc_preserves_existing_denote {H : BiHeap} (hWF : BiHeapWF H) {v : Val} (z : Int)
    (hv : ValWF H v) : valDenote (biAlloc H z).1 v = valDenote H v := by
  cases v with
  | imm n => rfl
  | big id =>
    rcases hv with ⟨obj, hobj, _⟩
    have hne : id ≠ H.nextId := by
      intro heq; subst heq
      rw [hWF.fresh H.nextId (Nat.le_refl _)] at hobj
      contradiction
    simp [valDenote, biAlloc, hne]

theorem s1IntDup_preserves_wf {H : BiHeap} (hWF : BiHeapWF H) (v : Val) :
    BiHeapWF (s1IntDup H v) := by
  unfold s1IntDup
  cases hact : H.bigintActive
  · simpa using hWF
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases v with
    | imm n => exact hWF
    | big id =>
      dsimp only
      cases hobj : H.objs id with
      | none => exact hWF
      | some obj =>
        dsimp only
        refine ⟨?_, ?_, ?_⟩
        · intro id' hid'
          dsimp only at hid' ⊢
          have hne : id' ≠ id := by
            intro heq; subst heq
            rw [hWF.fresh id' hid'] at hobj; contradiction
          rw [mapUpdate_other _ _ _ _ hne]
          exact hWF.fresh id' hid'
        · intro id' obj' hobj'
          dsimp only at hobj'
          by_cases heq : id' = id
          · subst heq
            rw [mapUpdate_self] at hobj'
            injection hobj' with h; subst h; dsimp only; omega
          · rw [mapUpdate_other _ _ _ _ heq] at hobj'
            exact hWF.rcPos id' obj' hobj'
        · intro hf; dsimp only at hf; contradiction

theorem s1IntDrop_preserves_wf {H : BiHeap} (hWF : BiHeapWF H) (v : Val) :
    BiHeapWF (s1IntDrop H v) := by
  unfold s1IntDrop
  cases hact : H.bigintActive
  · simpa using hWF
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases v with
    | imm n => exact hWF
    | big id =>
      dsimp only
      cases hobj : H.objs id with
      | none => exact hWF
      | some obj =>
        dsimp only
        by_cases hrc : obj.rc ≤ 1
        · simp only [hrc, ↓reduceIte]
          refine ⟨?_, ?_, ?_⟩
          · intro id' hid'
            dsimp only at hid' ⊢
            by_cases heq : id' = id
            · subst heq; simp
            · rw [mapUpdate_other _ _ _ _ heq]; exact hWF.fresh id' hid'
          · intro id' obj' hobj'
            dsimp only at hobj'
            by_cases heq : id' = id
            · subst heq; simp at hobj'
            · rw [mapUpdate_other _ _ _ _ heq] at hobj'
              exact hWF.rcPos id' obj' hobj'
          · intro hf; dsimp only at hf; contradiction
        · simp only [hrc, ↓reduceIte]
          refine ⟨?_, ?_, ?_⟩
          · intro id' hid'
            dsimp only at hid' ⊢
            have hne : id' ≠ id := by
              intro heq; subst heq
              rw [hWF.fresh id' hid'] at hobj; contradiction
            rw [mapUpdate_other _ _ _ _ hne]
            exact hWF.fresh id' hid'
          · intro id' obj' hobj'
            dsimp only at hobj'
            by_cases heq : id' = id
            · subst heq
              rw [mapUpdate_self] at hobj'
              injection hobj' with h; subst h; dsimp only; omega
            · rw [mapUpdate_other _ _ _ _ heq] at hobj'
              exact hWF.rcPos id' obj' hobj'
          · intro hf; dsimp only at hf; contradiction

/-! ### Perceus RC-Balance Conservation over Register File -/

/-- Counts how many live registers in `[0, regBound)` hold a reference to `.big id`. -/
def liveRefCount (env : RegEnv) (id : BigIntId) : Nat → Nat
  | 0 => 0
  | n + 1 =>
    liveRefCount env id n + (if env n = some (.big id) then 1 else 0)

/-- Perceus RC-balance invariant: every allocated `BigIntObj` has `obj.rc = liveRefCount env id regBound`,
    and every unallocated ID has `liveRefCount env id regBound = 0`. -/
def RcBalanced (H : BiHeap) (regBound : Nat) (env : RegEnv) : Prop :=
  ∀ id,
    match H.objs id with
    | none => liveRefCount env id regBound = 0
    | some obj => obj.rc = liveRefCount env id regBound

theorem liveRefCount_empty (id : BigIntId) (n : Nat) :
    liveRefCount RegEnv.empty id n = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [liveRefCount, RegEnv.empty, ih]

theorem rcBalanced_empty (regBound : Nat) :
    RcBalanced BiHeap.empty regBound RegEnv.empty := by
  intro id
  simp [BiHeap.empty, liveRefCount_empty]

theorem liveRefCount_update_ge {env : RegEnv} {r : VReg} {id : BigIntId} {v : Option Val}
    (n : Nat) (hn : n ≤ r) :
    liveRefCount (mapUpdate env r v) id n = liveRefCount env id n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold liveRefCount
    rw [ih (by omega)]
    have hne : k ≠ r := by omega
    simp [hne]

theorem liveRefCount_update_other {env : RegEnv} {r : VReg} {id : BigIntId} {v : Option Val}
    (n : Nat) (hnot : env r ≠ some (.big id)) (hv : v ≠ some (.big id)) :
    liveRefCount (mapUpdate env r v) id n = liveRefCount env id n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold liveRefCount
    rw [ih]
    by_cases hkr : k = r
    · subst hkr
      simp [hnot, hv]
    · simp [hkr]

theorem liveRefCount_update_inc {env : RegEnv} {r : VReg} {id : BigIntId}
    (n : Nat) (hnot : env r ≠ some (.big id)) :
    r < n → liveRefCount (mapUpdate env r (some (.big id))) id n = liveRefCount env id n + 1 := by
  induction n with
  | zero => intro hr; exact absurd hr (Nat.not_lt_zero _)
  | succ k ih =>
    intro hr
    unfold liveRefCount
    by_cases hkr : k = r
    · subst hkr
      rw [liveRefCount_update_ge k (Nat.le_refl _)]
      simp [hnot]
    · have hr' : r < k := by unfold VReg at *; omega
      rw [ih hr']
      simp [hkr]
      omega

theorem liveRefCount_update_dec {env : RegEnv} {r : VReg} {id : BigIntId} {v : Option Val}
    (n : Nat) (his : env r = some (.big id)) (hv : v ≠ some (.big id)) :
    r < n → liveRefCount (mapUpdate env r v) id n + 1 = liveRefCount env id n := by
  induction n with
  | zero => intro hr; exact absurd hr (Nat.not_lt_zero _)
  | succ k ih =>
    intro hr
    unfold liveRefCount
    by_cases hkr : k = r
    · subst hkr
      rw [liveRefCount_update_ge k (Nat.le_refl _)]
      simp [his, hv]
    · have hr' : r < k := by unfold VReg at *; omega
      have hsub := ih hr'
      simp [hkr]
      omega

/-- Storing a newly allocated `BigInt` into a dead/empty register `r < regBound` preserves `RcBalanced`. -/
theorem rcBalanced_alloc_fresh {H : BiHeap} {regBound : Nat} {env : RegEnv} {r : VReg}
    (hWF : BiHeapWF H) (hBal : RcBalanced H regBound env) (hr : r < regBound)
    (hempty : env r = none) (z : Int) :
    let res := biAlloc H z
    RcBalanced res.1 regBound (mapUpdate env r (some res.2)) := by
  dsimp only [biAlloc]
  intro id
  by_cases heq : id = H.nextId
  · subst heq
    simp only [mapUpdate_self]
    have hprev := hBal H.nextId
    rw [hWF.fresh H.nextId (Nat.le_refl _)] at hprev
    have hinc := liveRefCount_update_inc (env := env) (r := r) (id := H.nextId) regBound (by simp [hempty]) hr
    omega
  · simp only [mapUpdate_other _ _ _ _ heq]
    have hsame := liveRefCount_update_other (env := env) (r := r) (id := id)
      (v := some (.big H.nextId)) regBound (by simp [hempty]) (by intro h; injection h with h; injection h with h; exact heq h.symm)
    rw [hsame]
    exact hBal id

/-- Storing an unboxed `.imm n` into an empty register `r < regBound` preserves `RcBalanced` with zero heap changes. -/
theorem rcBalanced_store_imm {H : BiHeap} {regBound : Nat} {env : RegEnv} {r : VReg}
    (hBal : RcBalanced H regBound env) (hempty : env r = none) (n : Int) :
    RcBalanced H regBound (mapUpdate env r (some (.imm n))) := by
  intro id
  have hsame := liveRefCount_update_other (env := env) (r := r) (id := id)
    (v := some (.imm n)) regBound (by simp [hempty]) (by simp)
  rw [hsame]
  exact hBal id

/-- Dropping a register holding `.big id` (via `s1IntDrop` + clearing `env r := none`) preserves `RcBalanced`. -/
theorem rcBalanced_drop_clear {H : BiHeap} {regBound : Nat} {env : RegEnv} {r : VReg} {id : BigIntId}
    (hWF : BiHeapWF H) (hBal : RcBalanced H regBound env) (hr : r < regBound)
    (his : env r = some (.big id)) :
    RcBalanced (s1IntDrop H (.big id)) regBound (mapUpdate env r none) := by
  have hact : H.bigintActive = true := by
    cases h : H.bigintActive
    · have h0 := hBal id
      rw [hWF.activeFlag h id] at h0
      have hdec := liveRefCount_update_dec (env := env) (r := r) (id := id) (v := none) regBound his (by simp) hr
      omega
    · rfl
  unfold s1IntDrop
  simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  cases hobj : H.objs id with
  | none =>
    have h0 := hBal id
    rw [hobj] at h0
    have hdec := liveRefCount_update_dec (env := env) (r := r) (id := id) (v := none) regBound his (by simp) hr
    omega
  | some obj =>
    have hdec := liveRefCount_update_dec (env := env) (r := r) (id := id) (v := none) regBound his (by simp) hr
    have hrc_eq : obj.rc = liveRefCount env id regBound := by
      have h := hBal id; rw [hobj] at h; exact h
    by_cases hrc : obj.rc ≤ 1
    · simp only [hrc, ↓reduceIte]
      intro id'
      by_cases heq : id' = id
      · subst heq
        simp only [mapUpdate_self]
        omega
      · simp only [mapUpdate_other _ _ _ _ heq]
        have hsame := liveRefCount_update_other (env := env) (r := r) (id := id') (v := none)
          regBound (by rw [his]; intro h; injection h with h; injection h with h; exact heq h.symm) (by simp)
        rw [hsame]
        exact hBal id'
    · simp only [hrc, ↓reduceIte]
      intro id'
      by_cases heq : id' = id
      · subst heq
        simp only [mapUpdate_self]
        omega
      · simp only [mapUpdate_other _ _ _ _ heq]
        have hsame := liveRefCount_update_other (env := env) (r := r) (id := id') (v := none)
          regBound (by rw [his]; intro h; injection h with h; injection h with h; exact heq h.symm) (by simp)
        rw [hsame]
        exact hBal id'


/-! ============================================================================
    Part 3: Checked BigInt-Fallback Semantics vs. Unchecked 64-Bit Machine Semantics
    ============================================================================ -/

/-- Low-ZIR integer opcodes mirroring `IR[#add]..IR[#cmp]` in `lower_bigint.zed`. -/
inductive IntOp where
  | add
  | sub
  | mul
  | neg
  | bitAnd
  | bitOr
  | bitXor
  | shl
  | sar
  | cmpEq
  | cmpLt
  deriving DecidableEq, Repr

/-- Checked vs. unchecked lowering mode (`IR_INT_CHECKED = 1` vs `0`). -/
inductive CheckMode where
  | checked
  | unchecked
  deriving DecidableEq, Repr

/-- Stage-1 Low-ZIR integer & Perceus RC-guard statements. -/
inductive Stmt where
  | constI64 (dst : VReg) (c : Int)
  | alu (dst : VReg) (op : IntOp) (a b : VReg) (mode : CheckMode)
  | rcDup (src : VReg)
  | rcDrop (src : VReg)
  | rcClearDrop (src : VReg)
  deriving DecidableEq, Repr

/-- Exact arbitrary-precision mathematical semantics of `IntOp`. -/
def evalOpExact (op : IntOp) (x y : Int) : Int :=
  match op with
  | .add    => x + y
  | .sub    => x - y
  | .mul    => x * y
  | .neg    => -x
  | .bitAnd => intBitAnd x y
  | .bitOr  => intBitOr x y
  | .bitXor => intBitXor x y
  | .shl    => intShl x y
  | .sar    => intSar x y
  | .cmpEq  => if x = y then 1 else 0
  | .cmpLt  => if x < y then 1 else 0

/-- Unchecked 64-bit machine instruction semantics of `IntOp`. -/
def evalOpMach (op : IntOp) (x y : Int) : Int :=
  match op with
  | .add    => machAdd x y
  | .sub    => machSub x y
  | .mul    => machMul x y
  | .neg    => machNeg x
  | .bitAnd => machBitAnd x y
  | .bitOr  => machBitOr x y
  | .bitXor => machBitXor x y
  | .shl    => machShl x y
  | .sar    => machSar x y
  | .cmpEq  => if wrapI64 x = wrapI64 y then 1 else 0
  | .cmpLt  => if wrapI64 x < wrapI64 y then 1 else 0

theorem ofU64_inI64 (u : Nat) (hu : u < 2 ^ 64) : inI64 (ofU64 u) := by
  unfold ofU64 inI64 I64_MIN I64_MAX I64_MOD
  split <;> omega

theorem evalOpMach_inI64 (op : IntOp) (x y : Int) : inI64 (evalOpMach op x y) := by
  cases op with
  | add => exact wrapI64_inI64 _
  | sub => exact wrapI64_inI64 _
  | mul => exact wrapI64_inI64 _
  | neg => exact wrapI64_inI64 _
  | bitAnd =>
    apply ofU64_inI64
    exact Nat.and_lt_two_pow _ (toU64_lt y)
  | bitOr =>
    apply ofU64_inI64
    exact Nat.or_lt_two_pow (toU64_lt x) (toU64_lt y)
  | bitXor =>
    apply ofU64_inI64
    exact Nat.xor_lt_two_pow (toU64_lt x) (toU64_lt y)
  | shl => exact wrapI64_inI64 _
  | sar =>
    unfold evalOpMach machSar
    have hwx := wrapI64_inI64 x
    have hsc : toU64 y % 64 ≤ 63 := by omega
    have hs := intSar_inI64_of_inI64 hwx (s := ((toU64 y % 64 : Nat) : Int)) (by omega) (by omega)
    unfold intSar at hs
    have hnn : (0 : Int) ≤ ((toU64 y % 64 : Nat) : Int) := by omega
    simp only [hnn, ↓reduceIte, Int.toNat_natCast] at hs
    exact hs
  | cmpEq =>
    dsimp only [evalOpMach]
    unfold inI64 I64_MIN I64_MAX
    split <;> omega
  | cmpLt =>
    dsimp only [evalOpMach]
    unfold inI64 I64_MIN I64_MAX
    split <;> omega

/-- Runtime boxing helper: returns unboxed `.imm z` with ZERO heap mutation if `inI64 z`,
    otherwise allocates a fresh `BigInt` object (`rc = 1`, `bigintActive := true`). -/
def boxInt (H : BiHeap) (z : Int) : BiHeap × Val :=
  if inI64b z then (H, .imm z) else biAlloc H z

theorem boxInt_eq_imm_of_inI64 (H : BiHeap) {z : Int} (hz : inI64 z) :
    boxInt H z = (H, .imm z) := by
  unfold boxInt
  rw [(inI64b_eq_true_iff z).mpr hz]
  rfl

theorem boxInt_preserves_wf {H : BiHeap} (hWF : BiHeapWF H) (z : Int) :
    let res := boxInt H z
    BiHeapWF res.1 ∧ ValWF res.1 res.2 ∧ valDenote res.1 res.2 = some z := by
  unfold boxInt
  cases hb : inI64b z
  · exact biAlloc_preserves_wf hWF z
  · have hin : inI64 z := (inI64b_eq_true_iff z).mp hb
    exact ⟨hWF, hin, rfl⟩

theorem boxInt_preserves_existing_valWF {H : BiHeap} (hWF : BiHeapWF H) {v : Val} (z : Int)
    (hv : ValWF H v) : ValWF (boxInt H z).1 v := by
  unfold boxInt
  cases inI64b z
  · exact biAlloc_preserves_existing_valWF hWF z hv
  · exact hv

theorem boxInt_preserves_existing_denote {H : BiHeap} (hWF : BiHeapWF H) {v : Val} (z : Int)
    (hv : ValWF H v) : valDenote (boxInt H z).1 v = valDenote H v := by
  unfold boxInt
  cases inI64b z
  · exact biAlloc_preserves_existing_denote hWF z hv
  · rfl

theorem boxInt_rcBalanced_fresh {H : BiHeap} {regBound : Nat} {env : RegEnv} {r : VReg}
    (hWF : BiHeapWF H) (hBal : RcBalanced H regBound env) (hr : r < regBound)
    (hempty : env r = none) (z : Int) :
    let res := boxInt H z
    RcBalanced res.1 regBound (mapUpdate env r (some res.2)) := by
  unfold boxInt
  cases inI64b z
  · exact rcBalanced_alloc_fresh hWF hBal hr hempty z
  · exact rcBalanced_store_imm hBal hempty z

/-- Small-step operational semantics for one Low-ZIR statement. -/
def stepStmt (s : Stmt) (H : BiHeap) (env : RegEnv) : Option (BiHeap × RegEnv) :=
  match s with
  | .constI64 dst c =>
    if inI64b c then some (H, mapUpdate env dst (some (.imm c))) else none
  | .alu dst op a b .checked =>
    match env a, env b with
    | some va, some vb =>
      match valDenote H va, valDenote H vb with
      | some x, some y =>
        let res := boxInt H (evalOpExact op x y)
        some (res.1, mapUpdate env dst (some res.2))
      | _, _ => none
    | _, _ => none
  | .alu dst op a b .unchecked =>
    match env a, env b with
    | some (.imm x), some (.imm y) =>
      some (H, mapUpdate env dst (some (.imm (evalOpMach op x y))))
    | _, _ => none
  | .rcDup src =>
    match env src with
    | some va => some (s1IntDup H va, env)
    | none => none
  | .rcDrop src =>
    match env src with
    | some va => some (s1IntDrop H va, env)
    | none => none
  | .rcClearDrop src =>
    match env src with
    | some va => some (s1IntDrop H va, mapUpdate env src none)
    | none => none

/-- Multi-step operational semantics for a straight-line basic block `List Stmt`. -/
def execBlock : List Stmt → BiHeap → RegEnv → Option (BiHeap × RegEnv)
  | [], H, env => some (H, env)
  | s :: rest, H, env =>
    match stepStmt s H env with
    | none => none
    | some (H', env') => execBlock rest H' env'

theorem execBlock_append (p1 p2 : List Stmt) (H : BiHeap) (env : RegEnv) :
    execBlock (p1 ++ p2) H env =
      match execBlock p1 H env with
      | none => none
      | some (H', env') => execBlock p2 H' env' := by
  induction p1 generalizing H env with
  | nil => rfl
  | cons s rest ih =>
    simp only [List.cons_append, execBlock]
    cases stepStmt s H env with
    | none => rfl
    | some st => exact ih st.1 st.2

/-- Checked BigInt-fallback theorem: for ANY well-formed inputs (even unbounded heap `BigInt`s),
    `.alu dst op a b .checked` ALWAYS succeeds, computes the exact arbitrary-precision value
    `evalOpExact op x y`, and preserves `BiHeapWF`, `RegEnvWF`, and `RcBalanced` (for fresh SSA `dst`). -/
theorem stepStmt_checked_exact_and_wf {H : BiHeap} {regBound : Nat} {env : RegEnv}
    {dst a b : VReg} {op : IntOp} {va vb : Val} {x y : Int}
    (hWF : BiHeapWF H) (hEnvWF : RegEnvWF H regBound env)
    (hdst : dst < regBound) (ha : env a = some va) (hb : env b = some vb)
    (hx : valDenote H va = some x) (hy : valDenote H vb = some y) :
    ∃ H' env' v',
      stepStmt (.alu dst op a b .checked) H env = some (H', env') ∧
      env' dst = some v' ∧
      valDenote H' v' = some (evalOpExact op x y) ∧
      BiHeapWF H' ∧
      RegEnvWF H' regBound env' := by
  let res := boxInt H (evalOpExact op x y)
  have hbox := boxInt_preserves_wf hWF (evalOpExact op x y)
  refine ⟨res.1, mapUpdate env dst (some res.2), res.2, ?_, ?_, hbox.2.2, hbox.1, ?_⟩
  · simp [stepStmt, ha, hb, hx, hy, res]
  · simp
  · refine ⟨?_, ?_⟩
    · intro r hr
      have hne : r ≠ dst := by unfold VReg at *; omega
      rw [mapUpdate_other _ _ _ _ hne]
      exact hEnvWF.1 r hr
    · intro r v hv
      by_cases heq : r = dst
      · subst heq
        rw [mapUpdate_self] at hv
        injection hv with hv; subst hv
        exact hbox.2.1
      · rw [mapUpdate_other _ _ _ _ heq] at hv
        exact boxInt_preserves_existing_valWF hWF _ (hEnvWF.2 r v hv)

/-- Exact state-for-state equivalence between unchecked 64-bit machine execution and
    checked BigInt-fallback execution whenever operands are unboxed `.imm` and no-overflow holds! -/
theorem stepStmt_unchecked_eq_checked_of_exact {H : BiHeap} {env : RegEnv}
    {dst a b : VReg} {op : IntOp} {x y : Int}
    (ha : env a = some (.imm x)) (hb : env b = some (.imm y))
    (hin : inI64 (evalOpExact op x y))
    (heq : evalOpMach op x y = evalOpExact op x y) :
    stepStmt (.alu dst op a b .unchecked) H env =
    stepStmt (.alu dst op a b .checked) H env := by
  simp only [stepStmt, ha, hb, valDenote]
  rw [boxInt_eq_imm_of_inI64 H hin, heq]

/-- Eliding `rcDup` or `rcDrop` on an unboxed `.imm` operand leaves `(H, env)` bit-for-bit unchanged. -/
theorem stepStmt_rcDup_imm_noop {H : BiHeap} {env : RegEnv} {src : VReg} {x : Int}
    (hsrc : env src = some (.imm x)) :
    stepStmt (.rcDup src) H env = some (H, env) := by
  simp [stepStmt, hsrc, s1IntDup_imm_noop]

theorem stepStmt_rcDrop_imm_noop {H : BiHeap} {env : RegEnv} {src : VReg} {x : Int}
    (hsrc : env src = some (.imm x)) :
    stepStmt (.rcDrop src) H env = some (H, env) := by
  simp [stepStmt, hsrc, s1IntDrop_imm_noop]


/-! ============================================================================
    Part 4: Static Range, Bitmask & Non-BigInt Analysis (`FullRange`) Soundness
    ============================================================================ -/

/-- Per-vreg abstract domain mirroring `FullRange` in `ir_opt_bigint_elim_facts.zed`:
    - `nonBi = true`: provably unboxed signed 64-bit `i64` (never a heap `BigInt`)
    - `known = true`: provably unboxed `inSafeI62` integer in closed interval `[lo, hi]` -/
structure AbsVal where
  known : Bool
  lo : Int
  hi : Int
  nonBi : Bool
  deriving DecidableEq, Repr

/-- Top abstract element (unbounded, may be a heap `BigInt`). -/
def AbsVal.top : AbsVal := { known := false, lo := 0, hi := 0, nonBi := false }

/-- Unboxed `i64` with unknown exact range (`nonBi = true`, `known = false`). -/
def AbsVal.nonBiTop : AbsVal := { known := false, lo := 0, hi := 0, nonBi := true }

/-- Constructs a validated closed interval in `[-BI_SAFE_MAX, +BI_SAFE_MAX]`, falling back to `top`. -/
def AbsVal.mkRange (lo hi : Int) : AbsVal :=
  if decide (lo ≤ hi) && inSafeI62b lo && inSafeI62b hi then
    { known := true, lo := lo, hi := hi, nonBi := true }
  else
    AbsVal.top

/-- Abstract value for a constant `c : Int`. -/
def AbsVal.ofConst (c : Int) : AbsVal :=
  if inSafeI62b c then { known := true, lo := c, hi := c, nonBi := true }
  else if inI64b c then AbsVal.nonBiTop
  else AbsVal.top

/-- Concretization relation `GammaVal H a v` connecting abstract facts to runtime `Val`. -/
def GammaVal (_H : BiHeap) (a : AbsVal) (v : Val) : Prop :=
  (a.nonBi = true → ∃ n, v = .imm n ∧ inI64 n) ∧
  (a.known = true → ∃ n, v = .imm n ∧ inSafeI62 n ∧ a.lo ≤ n ∧ n ≤ a.hi)

/-- Abstract register environment. -/
abbrev AbsEnv := VReg → AbsVal

/-- Initial top abstract environment. -/
def AbsEnv.top : AbsEnv := fun _ => AbsVal.top

/-- Environment-level concretization `GammaEnv H aenv env`. -/
def GammaEnv (H : BiHeap) (aenv : AbsEnv) (env : RegEnv) : Prop :=
  ∀ r v, env r = some v → GammaVal H (aenv r) v

theorem gammaVal_top (H : BiHeap) (v : Val) : GammaVal H AbsVal.top v :=
  ⟨fun h => by simp [AbsVal.top] at h, fun h => by simp [AbsVal.top] at h⟩

theorem gammaVal_nonBiTop (H : BiHeap) {n : Int} (hn : inI64 n) :
    GammaVal H AbsVal.nonBiTop (.imm n) :=
  ⟨fun _ => ⟨n, rfl, hn⟩, fun h => by simp [AbsVal.nonBiTop] at h⟩

theorem gammaVal_mkRange (H : BiHeap) {lo hi n : Int} (hlo : lo ≤ n) (hhi : n ≤ hi) :
    GammaVal H (AbsVal.mkRange lo hi) (.imm n) := by
  unfold AbsVal.mkRange
  by_cases hcond : (decide (lo ≤ hi) && inSafeI62b lo && inSafeI62b hi) = true
  · simp only [hcond, ↓reduceIte]
    have h1 : decide (lo ≤ hi) = true := by
      cases h : decide (lo ≤ hi) <;> simp [h] at hcond; rfl
    have h2 : inSafeI62b lo = true := by
      cases h : inSafeI62b lo <;> simp [h] at hcond; rfl
    have h3 : inSafeI62b hi = true := by
      cases h : inSafeI62b hi <;> simp [h] at hcond; rfl
    have hlo62 : inSafeI62 lo := by unfold inSafeI62b inSafeI62 at *; simpa using h2
    have hhi62 : inSafeI62 hi := by unfold inSafeI62b inSafeI62 at *; simpa using h3
    have hn62 : inSafeI62 n := by
      unfold inSafeI62 at *; omega
    exact ⟨fun _ => ⟨n, rfl, inSafeI62_implies_inI64 hn62⟩,
           fun _ => ⟨n, rfl, hn62, hlo, hhi⟩⟩
  · simp [hcond]
    exact gammaVal_top H (.imm n)

theorem gammaVal_ofConst (H : BiHeap) {c : Int} (hc : inI64 c) :
    GammaVal H (AbsVal.ofConst c) (.imm c) := by
  unfold AbsVal.ofConst
  cases h62 : inSafeI62b c
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have h64 : inI64b c = true := (inI64b_eq_true_iff c).mpr hc
    simp only [h64, ↓reduceIte]
    exact gammaVal_nonBiTop H hc
  · simp only [↓reduceIte]
    have hc62 : inSafeI62 c := by unfold inSafeI62b inSafeI62 at *; simpa using h62
    exact ⟨fun _ => ⟨c, rfl, hc⟩, fun _ => ⟨c, rfl, hc62, Int.le_refl c, Int.le_refl c⟩⟩

theorem gammaVal_heap_mono {H H' : BiHeap} {a : AbsVal} {v : Val}
    (h : GammaVal H a v) : GammaVal H' a v := h

/-- Abstract transfer function mirroring `bi_eval_bitwise_i` and `bi_eval_arith_i` in
    `ir_opt_bigint_elim_eval_aux.zed` (dispatched from `eval_fwd_op_r6` in
    `ir_opt_bigint_elim_facts.zed`). -/
def absEvalOp (op : IntOp) (a b : AbsVal) : AbsVal :=
  match op with
  | .bitAnd =>
    if b.known && decide (0 ≤ b.lo && b.hi ≤ BI_SAFE_MAX) then
      let hi := if a.known && decide (0 ≤ a.lo) then min a.hi b.hi else b.hi
      AbsVal.mkRange 0 hi
    else if a.known && decide (0 ≤ a.lo && a.hi ≤ BI_SAFE_MAX) then
      AbsVal.mkRange 0 a.hi
    else if a.nonBi && b.nonBi then
      AbsVal.nonBiTop
    else
      AbsVal.top
  | .bitOr | .bitXor =>
    if a.nonBi && b.nonBi then AbsVal.nonBiTop else AbsVal.top
  | .shl =>
    if a.known && b.known && decide (0 ≤ b.lo && b.hi ≤ 62) then
      let lim := BI_SAFE_MAX / ((2 ^ b.hi.toNat : Nat) : Int)
      let lim63 := I64_MAX / ((2 ^ b.hi.toNat : Nat) : Int)
      if decide (-lim ≤ a.lo && a.hi ≤ lim) then
        let rlo := if 0 ≤ a.lo then a.lo * ((2 ^ b.lo.toNat : Nat) : Int)
                   else a.lo * ((2 ^ b.hi.toNat : Nat) : Int)
        let rhi := if 0 ≤ a.hi then a.hi * ((2 ^ b.hi.toNat : Nat) : Int)
                   else a.hi * ((2 ^ b.lo.toNat : Nat) : Int)
        AbsVal.mkRange rlo rhi
      else if decide (-lim63 ≤ a.lo && a.hi ≤ lim63) then
        AbsVal.nonBiTop
      else
        AbsVal.top
    else
      AbsVal.top
  | .sar =>
    if a.known && b.known && decide (0 ≤ b.lo && b.hi ≤ 63) then
      let rlo := if 0 ≤ a.lo then a.lo / ((2 ^ b.hi.toNat : Nat) : Int)
                 else a.lo / ((2 ^ b.lo.toNat : Nat) : Int)
      let rhi := if 0 ≤ a.hi then a.hi / ((2 ^ b.lo.toNat : Nat) : Int)
                 else a.hi / ((2 ^ b.hi.toNat : Nat) : Int)
      AbsVal.mkRange rlo rhi
    else if a.nonBi && b.known && decide (0 ≤ b.lo && b.hi ≤ 63) then
      AbsVal.nonBiTop
    else
      AbsVal.top
  | .add =>
    if a.known && b.known then AbsVal.mkRange (a.lo + b.lo) (a.hi + b.hi) else AbsVal.top
  | .sub =>
    if a.known && b.known then AbsVal.mkRange (a.lo - b.hi) (a.hi - b.lo) else AbsVal.top
  | .mul =>
    if a.known && b.known && decide (0 ≤ a.lo && 0 ≤ b.lo) then
      AbsVal.mkRange (a.lo * b.lo) (a.hi * b.hi)
    else
      AbsVal.top
  | .neg =>
    if a.known then AbsVal.mkRange (-a.hi) (-a.lo) else AbsVal.top
  | .cmpEq | .cmpLt =>
    AbsVal.mkRange 0 1

/-- Helper: exact `intBitAnd` on two `inI64` integers always stays in `inI64`. -/
private theorem intBitAnd_inI64_of_inI64 {x y : Int} (hx : inI64 x) (hy : inI64 y) :
    inI64 (intBitAnd x y) := by
  unfold intBitAnd
  by_cases hy0 : 0 ≤ y
  · simp only [hy0, ↓reduceIte]
    have hle : ((x % ((2 ^ (y.toNat + 1) : Nat) : Int)).toNat &&& y.toNat) ≤ y.toNat :=
      Nat.and_le_right
    unfold inI64 I64_MIN I64_MAX at *
    omega
  · simp only [hy0, ↓reduceIte]
    by_cases hx0 : 0 ≤ x
    · simp only [hx0, ↓reduceIte]
      have hle : ((y % ((2 ^ (x.toNat + 1) : Nat) : Int)).toNat &&& x.toNat) ≤ x.toNat :=
        Nat.and_le_right
      unfold inI64 I64_MIN I64_MAX at *
      omega
    · simp only [hx0, ↓reduceIte]
      have hnx : (-x - 1).toNat < 2 ^ 63 := by unfold inI64 I64_MIN I64_MAX at *; omega
      have hny : (-y - 1).toNat < 2 ^ 63 := by unfold inI64 I64_MIN I64_MAX at *; omega
      have hor : ((-x - 1).toNat ||| (-y - 1).toNat) < 2 ^ 63 := Nat.or_lt_two_pow hnx hny
      unfold inI64 I64_MIN I64_MAX
      omega

/-- Helper: exact `intBitOr` on two `inI64` integers always stays in `inI64`. -/
private theorem intBitOr_inI64_of_inI64 {x y : Int} (hx : inI64 x) (hy : inI64 y) :
    inI64 (intBitOr x y) := by
  unfold intBitOr
  split
  · have hxlt : x.toNat < 2 ^ 63 := by unfold inI64 I64_MAX at *; omega
    have hylt : y.toNat < 2 ^ 63 := by unfold inI64 I64_MAX at *; omega
    have hor : (x.toNat ||| y.toNat) < 2 ^ 63 := Nat.or_lt_two_pow hxlt hylt
    unfold inI64 I64_MIN I64_MAX
    omega
  · have hnx : inI64 (-x - 1) := by unfold inI64 I64_MIN I64_MAX at *; omega
    have hny : inI64 (-y - 1) := by unfold inI64 I64_MIN I64_MAX at *; omega
    have hand := intBitAnd_inI64_of_inI64 hnx hny
    unfold inI64 I64_MIN I64_MAX at *
    omega

/-- Helper: exact `intBitXor` on two `inI64` integers always stays in `inI64`. -/
private theorem intBitXor_inI64_of_inI64 {x y : Int} (hx : inI64 x) (hy : inI64 y) :
    inI64 (intBitXor x y) := by
  unfold intBitXor
  split
  · have hxlt : x.toNat < 2 ^ 63 := by unfold inI64 I64_MAX at *; omega
    have hylt : y.toNat < 2 ^ 63 := by unfold inI64 I64_MAX at *; omega
    have hxor : (x.toNat ^^^ y.toNat) < 2 ^ 63 := Nat.xor_lt_two_pow hxlt hylt
    unfold inI64 I64_MIN I64_MAX; omega
  · split
    · have hxlt : (-x - 1).toNat < 2 ^ 63 := by unfold inI64 I64_MIN at *; omega
      have hylt : (-y - 1).toNat < 2 ^ 63 := by unfold inI64 I64_MIN at *; omega
      have hxor : ((-x - 1).toNat ^^^ (-y - 1).toNat) < 2 ^ 63 := Nat.xor_lt_two_pow hxlt hylt
      unfold inI64 I64_MIN I64_MAX; omega
    · split
      · have hxlt : x.toNat < 2 ^ 63 := by unfold inI64 I64_MAX at *; omega
        have hylt : (-y - 1).toNat < 2 ^ 63 := by unfold inI64 I64_MIN at *; omega
        have hxor : (x.toNat ^^^ (-y - 1).toNat) < 2 ^ 63 := Nat.xor_lt_two_pow hxlt hylt
        unfold inI64 I64_MIN I64_MAX; omega
      · have hxlt : (-x - 1).toNat < 2 ^ 63 := by unfold inI64 I64_MIN at *; omega
        have hylt : y.toNat < 2 ^ 63 := by unfold inI64 I64_MAX at *; omega
        have hxor : ((-x - 1).toNat ^^^ y.toNat) < 2 ^ 63 := Nat.xor_lt_two_pow hxlt hylt
        unfold inI64 I64_MIN I64_MAX; omega

/-- Helper: `intBitAnd x y ≤ x` when `0 ≤ x` and `0 ≤ y` and both fit in `i64`. -/
private theorem intBitAnd_le_left_nonneg {x y : Int} (hx0 : 0 ≤ x) (hy0 : 0 ≤ y)
    (hx64 : x < I64_MOD) (hy64 : y < I64_MOD) :
    intBitAnd x y ≤ x := by
  rw [intBitAnd_nonneg_nonneg x y hx0 hy0 hx64 hy64]
  have hle : (x.toNat &&& y.toNat) ≤ x.toNat := Nat.and_le_left
  omega

/-- Helper: monotonicity of `2 ^ k` on `Int`. -/
private theorem two_pow_le_two_pow_int {a b : Nat} (h : a ≤ b) :
    ((2 ^ a : Nat) : Int) ≤ ((2 ^ b : Nat) : Int) := by
  have hnat : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) h
  omega

/-- Soundness of `absEvalOp`: every abstract transfer function over-approximates exact
    arbitrary-precision `evalOpExact` followed by `boxInt`! -/
theorem absEvalOp_sound {H : BiHeap} {op : IntOp} {a b : AbsVal} {va vb : Val} {x y : Int}
    (ha : GammaVal H a va) (hb : GammaVal H b vb)
    (hx : valDenote H va = some x) (hy : valDenote H vb = some y) :
    let res := boxInt H (evalOpExact op x y)
    GammaVal res.1 (absEvalOp op a b) res.2 := by
  cases op with
  | bitAnd =>
    dsimp only [absEvalOp, evalOpExact]
    split
    · rename_i h1
      have hbk : b.known = true := by cases h : b.known <;> simp [h] at h1; rfl
      have hbr : 0 ≤ b.lo ∧ b.hi ≤ BI_SAFE_MAX := by
        simp [hbk] at h1; exact h1
      rcases hb.2 hbk with ⟨ny, hvy, hny62, hylo, hyhi⟩
      rw [hvy] at hy; simp [valDenote] at hy; subst hy
      have hy0 : 0 ≤ ny := by omega
      have hbd := intBitAnd_nonneg_bounds x ny hy0
      have hin : inI64 (intBitAnd x ny) := by
        unfold inI64 I64_MIN I64_MAX BI_SAFE_MAX at *; omega
      rw [boxInt_eq_imm_of_inI64 H hin]
      by_cases h2 : (a.known && decide (0 ≤ a.lo)) = true
      · simp only [h2, ↓reduceIte]
        have hak : a.known = true := by cases h : a.known <;> simp [h] at h2; rfl
        have hal : 0 ≤ a.lo := by simp [hak] at h2; exact h2
        rcases ha.2 hak with ⟨nx, hvx, hnx62, hxlo, hxhi⟩
        rw [hvx] at hx; simp [valDenote] at hx; subst hx
        have hle_left := intBitAnd_le_left_nonneg (x := nx) (y := ny) (by omega) hy0
          (by unfold inSafeI62 BI_SAFE_MAX I64_MOD at *; omega)
          (by unfold inSafeI62 BI_SAFE_MAX I64_MOD at *; omega)
        exact gammaVal_mkRange H hbd.1 (by omega)
      · simp [h2]
        exact gammaVal_mkRange H hbd.1 (by omega)
    · split
      · rename_i h2
        have hak : a.known = true := by cases h : a.known <;> simp [h] at h2; rfl
        have har : 0 ≤ a.lo ∧ a.hi ≤ BI_SAFE_MAX := by simp [hak] at h2; exact h2
        rcases ha.2 hak with ⟨nx, hvx, hnx62, hxlo, hxhi⟩
        rw [hvx] at hx; simp [valDenote] at hx; subst hx
        have hbd : 0 ≤ intBitAnd nx y ∧ intBitAnd nx y ≤ nx := by
          unfold intBitAnd
          by_cases hy0 : 0 ≤ y
          · simp only [hy0, ↓reduceIte]
            by_cases hny : y < I64_MOD
            · have hle_l : ((nx % ((2 ^ (y.toNat + 1) : Nat) : Int)).toNat &&& y.toNat) ≤ nx.toNat := by
                have h1' : (((nx % ((2 ^ (y.toNat + 1) : Nat) : Int)).toNat &&& y.toNat : Nat) : Int) =
                           intBitAnd nx y := by unfold intBitAnd; simp [hy0]
                have h2' := intBitAnd_le_left_nonneg (x := nx) (y := y) (by omega) hy0
                  (by unfold inSafeI62 BI_SAFE_MAX I64_MOD at *; omega) hny
                omega
              omega
            · have hlt : nx < ((2 ^ (y.toNat + 1) : Nat) : Int) := by
                have hp : y.toNat < 2 ^ (y.toNat + 1) := nat_lt_two_pow_succ y.toNat
                unfold inSafeI62 BI_SAFE_MAX I64_MOD at *; omega
              have hmod : nx % ((2 ^ (y.toNat + 1) : Nat) : Int) = nx :=
                Int.emod_eq_of_lt (by omega) hlt
              rw [hmod]
              have hle : (nx.toNat &&& y.toNat) ≤ nx.toNat := Nat.and_le_left
              omega
          · simp only [hy0, ↓reduceIte]
            have hx0 : 0 ≤ nx := by omega
            simp only [hx0, ↓reduceIte]
            have hle : ((y % ((2 ^ (nx.toNat + 1) : Nat) : Int)).toNat &&& nx.toNat) ≤ nx.toNat :=
              Nat.and_le_right
            omega
        have hin : inI64 (intBitAnd nx y) := by
          unfold inI64 I64_MIN I64_MAX BI_SAFE_MAX at *; omega
        rw [boxInt_eq_imm_of_inI64 H hin]
        exact gammaVal_mkRange H hbd.1 (by omega)
      · split
        · rename_i h3
          have han : a.nonBi = true := by cases h : a.nonBi <;> simp [h] at h3; rfl
          have hbn : b.nonBi = true := by simp [han] at h3; exact h3
          rcases ha.1 han with ⟨nx, hvx, hnx⟩
          rcases hb.1 hbn with ⟨ny, hvy, hny⟩
          rw [hvx] at hx; rw [hvy] at hy; simp [valDenote] at hx hy; subst hx; subst hy
          have hin := intBitAnd_inI64_of_inI64 hnx hny
          rw [boxInt_eq_imm_of_inI64 H hin]
          exact gammaVal_nonBiTop H hin
        · exact gammaVal_top _ _
  | bitOr =>
    dsimp only [absEvalOp, evalOpExact]
    by_cases h3 : (a.nonBi && b.nonBi) = true
    · simp only [h3, ↓reduceIte]
      have han : a.nonBi = true := by cases h : a.nonBi <;> simp [h] at h3; rfl
      have hbn : b.nonBi = true := by simp [han] at h3; exact h3
      rcases ha.1 han with ⟨nx, hvx, hnx⟩
      rcases hb.1 hbn with ⟨ny, hvy, hny⟩
      rw [hvx] at hx; rw [hvy] at hy; simp [valDenote] at hx hy; subst hx; subst hy
      have hin := intBitOr_inI64_of_inI64 hnx hny
      rw [boxInt_eq_imm_of_inI64 H hin]
      exact gammaVal_nonBiTop H hin
    · simp [h3]
      exact gammaVal_top _ _
  | bitXor =>
    dsimp only [absEvalOp, evalOpExact]
    by_cases h3 : (a.nonBi && b.nonBi) = true
    · simp only [h3, ↓reduceIte]
      have han : a.nonBi = true := by cases h : a.nonBi <;> simp [h] at h3; rfl
      have hbn : b.nonBi = true := by simp [han] at h3; exact h3
      rcases ha.1 han with ⟨nx, hvx, hnx⟩
      rcases hb.1 hbn with ⟨ny, hvy, hny⟩
      rw [hvx] at hx; rw [hvy] at hy; simp [valDenote] at hx hy; subst hx; subst hy
      have hin := intBitXor_inI64_of_inI64 hnx hny
      rw [boxInt_eq_imm_of_inI64 H hin]
      exact gammaVal_nonBiTop H hin
    · simp [h3]
      exact gammaVal_top _ _
  | shl =>
    dsimp only [absEvalOp, evalOpExact]
    split
    · rename_i h1
      have hak : a.known = true := by cases h : a.known <;> simp [h] at h1; rfl
      have hbk : b.known = true := by cases h : b.known <;> simp [hak, h] at h1; rfl
      have hbr : 0 ≤ b.lo ∧ b.hi ≤ 62 := by simp [hak, hbk] at h1; exact h1
      rcases ha.2 hak with ⟨nx, hvx, hnx62, hxlo, hxhi⟩
      rcases hb.2 hbk with ⟨ny, hvy, hny62, hylo, hyhi⟩
      rw [hvx] at hx; rw [hvy] at hy; simp [valDenote] at hx hy; subst hx; subst hy
      have hy0 : 0 ≤ ny := by omega
      have hp_lo : ((2 ^ b.lo.toNat : Nat) : Int) ≤ ((2 ^ ny.toNat : Nat) : Int) :=
        two_pow_le_two_pow_int (by omega)
      have hp_hi : ((2 ^ ny.toNat : Nat) : Int) ≤ ((2 ^ b.hi.toNat : Nat) : Int) :=
        two_pow_le_two_pow_int (by omega)
      have hpos_ny : (0 : Int) < ((2 ^ ny.toNat : Nat) : Int) := two_pow_pos_int ny.toNat
      have hpos_hi : (0 : Int) < ((2 ^ b.hi.toNat : Nat) : Int) := two_pow_pos_int b.hi.toNat
      have hshl_eq : intShl nx ny = nx * ((2 ^ ny.toNat : Nat) : Int) := by
        unfold intShl; simp [hy0]
      split
      · rename_i hlim
        have hlim' : -(BI_SAFE_MAX / ((2 ^ b.hi.toNat : Nat) : Int)) ≤ a.lo ∧
                     a.hi ≤ BI_SAFE_MAX / ((2 ^ b.hi.toNat : Nat) : Int) := by
          simpa using hlim
        have hsafe : shlI64SafeBounds nx ny := by
          refine ⟨hy0, by omega, ?_, ?_⟩
          · have hd_le : BI_SAFE_MAX / ((2 ^ b.hi.toNat : Nat) : Int) ≤
                         I64_MAX / ((2 ^ ny.toNat : Nat) : Int) := by
              have hstep1 : BI_SAFE_MAX / ((2 ^ b.hi.toNat : Nat) : Int) ≤
                            I64_MAX / ((2 ^ b.hi.toNat : Nat) : Int) :=
                Int.ediv_le_ediv hpos_hi (by unfold BI_SAFE_MAX I64_MAX; omega)
              have hstep2 : I64_MAX / ((2 ^ b.hi.toNat : Nat) : Int) ≤
                            I64_MAX / ((2 ^ ny.toNat : Nat) : Int) := by
                have hrem := Int.emod_add_mul_ediv I64_MAX ((2 ^ b.hi.toNat : Nat) : Int)
                have hmn : 0 ≤ I64_MAX % ((2 ^ b.hi.toNat : Nat) : Int) :=
                  Int.emod_nonneg I64_MAX (by omega)
                have hqnn : 0 ≤ I64_MAX / ((2 ^ b.hi.toNat : Nat) : Int) :=
                  Int.ediv_nonneg (by unfold I64_MAX; omega) (by omega)
                have hmul : ((2 ^ ny.toNat : Nat) : Int) * (I64_MAX / ((2 ^ b.hi.toNat : Nat) : Int)) ≤ I64_MAX := by
                  have := Int.mul_le_mul_of_nonneg_right hp_hi hqnn
                  omega
                have hdiv := Int.ediv_le_ediv hpos_ny hmul
                rw [Int.mul_comm, Int.mul_ediv_cancel _ (by omega)] at hdiv
                exact hdiv
              omega
            omega
          · have hd_le : BI_SAFE_MAX / ((2 ^ b.hi.toNat : Nat) : Int) ≤
                         I64_MAX / ((2 ^ ny.toNat : Nat) : Int) := by
              have hstep1 : BI_SAFE_MAX / ((2 ^ b.hi.toNat : Nat) : Int) ≤
                            I64_MAX / ((2 ^ b.hi.toNat : Nat) : Int) :=
                Int.ediv_le_ediv hpos_hi (by unfold BI_SAFE_MAX I64_MAX; omega)
              have hstep2 : I64_MAX / ((2 ^ b.hi.toNat : Nat) : Int) ≤
                            I64_MAX / ((2 ^ ny.toNat : Nat) : Int) := by
                have hrem := Int.emod_add_mul_ediv I64_MAX ((2 ^ b.hi.toNat : Nat) : Int)
                have hmn : 0 ≤ I64_MAX % ((2 ^ b.hi.toNat : Nat) : Int) :=
                  Int.emod_nonneg I64_MAX (by omega)
                have hqnn : 0 ≤ I64_MAX / ((2 ^ b.hi.toNat : Nat) : Int) :=
                  Int.ediv_nonneg (by unfold I64_MAX; omega) (by omega)
                have hmul : ((2 ^ ny.toNat : Nat) : Int) * (I64_MAX / ((2 ^ b.hi.toNat : Nat) : Int)) ≤ I64_MAX := by
                  have := Int.mul_le_mul_of_nonneg_right hp_hi hqnn
                  omega
                have hdiv := Int.ediv_le_ediv hpos_ny hmul
                rw [Int.mul_comm, Int.mul_ediv_cancel _ (by omega)] at hdiv
                exact hdiv
              omega
            omega
        have hin := intShl_inI64_of_safe hsafe
        rw [boxInt_eq_imm_of_inI64 H hin, hshl_eq]
        apply gammaVal_mkRange
        · split
          · rename_i hnn
            exact Int.le_trans (Int.mul_le_mul_of_nonneg_left hp_lo hnn)
                               (Int.mul_le_mul_of_nonneg_right hxlo (by omega))
          · rename_i hneg
            have h1' : a.lo * ((2 ^ b.hi.toNat : Nat) : Int) ≤ a.lo * ((2 ^ ny.toNat : Nat) : Int) :=
              Int.mul_le_mul_of_nonpos_left (by omega) hp_hi
            exact Int.le_trans h1' (Int.mul_le_mul_of_nonneg_right hxlo (by omega))
        · split
          · rename_i hnn
            exact Int.le_trans (Int.mul_le_mul_of_nonneg_right hxhi (by omega))
                               (Int.mul_le_mul_of_nonneg_left hp_hi hnn)
          · rename_i hneg
            have h1' : a.hi * ((2 ^ ny.toNat : Nat) : Int) ≤ a.hi * ((2 ^ b.lo.toNat : Nat) : Int) :=
              Int.mul_le_mul_of_nonpos_left (by omega) hp_lo
            exact Int.le_trans (Int.mul_le_mul_of_nonneg_right hxhi (by omega)) h1'
      · split
        · rename_i hlim63
          have hlim63' : -(I64_MAX / ((2 ^ b.hi.toNat : Nat) : Int)) ≤ a.lo ∧
                         a.hi ≤ I64_MAX / ((2 ^ b.hi.toNat : Nat) : Int) := by
            simpa using hlim63
          have hstep2 : I64_MAX / ((2 ^ b.hi.toNat : Nat) : Int) ≤
                        I64_MAX / ((2 ^ ny.toNat : Nat) : Int) := by
            have hrem := Int.emod_add_mul_ediv I64_MAX ((2 ^ b.hi.toNat : Nat) : Int)
            have hmn : 0 ≤ I64_MAX % ((2 ^ b.hi.toNat : Nat) : Int) :=
              Int.emod_nonneg I64_MAX (by omega)
            have hqnn : 0 ≤ I64_MAX / ((2 ^ b.hi.toNat : Nat) : Int) :=
              Int.ediv_nonneg (by unfold I64_MAX; omega) (by omega)
            have hmul : ((2 ^ ny.toNat : Nat) : Int) * (I64_MAX / ((2 ^ b.hi.toNat : Nat) : Int)) ≤ I64_MAX := by
              have := Int.mul_le_mul_of_nonneg_right hp_hi hqnn
              omega
            have hdiv := Int.ediv_le_ediv hpos_ny hmul
            rw [Int.mul_comm, Int.mul_ediv_cancel _ (by omega)] at hdiv
            exact hdiv
          have hsafe : shlI64SafeBounds nx ny := ⟨hy0, by omega, by omega, by omega⟩
          have hin := intShl_inI64_of_safe hsafe
          rw [boxInt_eq_imm_of_inI64 H hin]
          exact gammaVal_nonBiTop H hin
        · exact gammaVal_top _ _
    · exact gammaVal_top _ _
  | sar =>
    dsimp only [absEvalOp, evalOpExact]
    split
    · rename_i h1
      have hak : a.known = true := by cases h : a.known <;> simp [h] at h1; rfl
      have hbk : b.known = true := by cases h : b.known <;> simp [hak, h] at h1; rfl
      have hbr : 0 ≤ b.lo ∧ b.hi ≤ 63 := by simp [hak, hbk] at h1; exact h1
      rcases ha.2 hak with ⟨nx, hvx, hnx62, hxlo, hxhi⟩
      rcases hb.2 hbk with ⟨ny, hvy, hny62, hylo, hyhi⟩
      rw [hvx] at hx; rw [hvy] at hy; simp [valDenote] at hx hy; subst hx; subst hy
      have hy0 : 0 ≤ ny := by omega
      have hin := intSar_inI64_of_inI64 (inSafeI62_implies_inI64 hnx62) hy0 (by omega)
      rw [boxInt_eq_imm_of_inI64 H hin]
      have hsar_eq : intSar nx ny = nx / ((2 ^ ny.toNat : Nat) : Int) := by
        unfold intSar; simp [hy0]
      rw [hsar_eq]
      have hpos_ny : (0 : Int) < ((2 ^ ny.toNat : Nat) : Int) := two_pow_pos_int ny.toNat
      have hpos_lo : (0 : Int) < ((2 ^ b.lo.toNat : Nat) : Int) := two_pow_pos_int b.lo.toNat
      have hpos_hi : (0 : Int) < ((2 ^ b.hi.toNat : Nat) : Int) := two_pow_pos_int b.hi.toNat
      have hp_lo : ((2 ^ b.lo.toNat : Nat) : Int) ≤ ((2 ^ ny.toNat : Nat) : Int) :=
        two_pow_le_two_pow_int (by omega)
      have hp_hi : ((2 ^ ny.toNat : Nat) : Int) ≤ ((2 ^ b.hi.toNat : Nat) : Int) :=
        two_pow_le_two_pow_int (by omega)
      apply gammaVal_mkRange
      · split
        · rename_i hnn
          have hstep1 : a.lo / ((2 ^ b.hi.toNat : Nat) : Int) ≤ a.lo / ((2 ^ ny.toNat : Nat) : Int) := by
            have hrem := Int.emod_add_mul_ediv a.lo ((2 ^ b.hi.toNat : Nat) : Int)
            have hmn : 0 ≤ a.lo % ((2 ^ b.hi.toNat : Nat) : Int) := Int.emod_nonneg a.lo (by omega)
            have hqnn : 0 ≤ a.lo / ((2 ^ b.hi.toNat : Nat) : Int) := Int.ediv_nonneg hnn (by omega)
            have hmul : ((2 ^ ny.toNat : Nat) : Int) * (a.lo / ((2 ^ b.hi.toNat : Nat) : Int)) ≤ a.lo := by
              have := Int.mul_le_mul_of_nonneg_right hp_hi hqnn; omega
            have hdiv := Int.ediv_le_ediv hpos_ny hmul
            rw [Int.mul_comm, Int.mul_ediv_cancel _ (by omega)] at hdiv
            exact hdiv
          exact Int.le_trans hstep1 (Int.ediv_le_ediv hpos_ny hxlo)
        · rename_i hneg
          have hstep1 : a.lo / ((2 ^ b.lo.toNat : Nat) : Int) ≤ a.lo / ((2 ^ ny.toNat : Nat) : Int) := by
            have hrem := Int.emod_add_mul_ediv a.lo ((2 ^ b.lo.toNat : Nat) : Int)
            have hmlt : a.lo % ((2 ^ b.lo.toNat : Nat) : Int) < ((2 ^ b.lo.toNat : Nat) : Int) :=
              Int.emod_lt_of_pos a.lo hpos_lo
            have hqneg : a.lo / ((2 ^ b.lo.toNat : Nat) : Int) ≤ 0 := by
              have := Int.ediv_le_ediv hpos_lo (by omega : a.lo ≤ 0); simpa using this
            have hmul : ((2 ^ ny.toNat : Nat) : Int) * (a.lo / ((2 ^ b.lo.toNat : Nat) : Int)) ≤ a.lo := by
              have hstep := Int.mul_le_mul_of_nonpos_right hp_lo hqneg
              have hmn : 0 ≤ a.lo % ((2 ^ b.lo.toNat : Nat) : Int) := Int.emod_nonneg a.lo (by omega)
              omega
            have hdiv := Int.ediv_le_ediv hpos_ny hmul
            rw [Int.mul_comm, Int.mul_ediv_cancel _ (by omega)] at hdiv
            exact hdiv
          exact Int.le_trans hstep1 (Int.ediv_le_ediv hpos_ny hxlo)
      · split
        · rename_i hnn
          have hstep1 : a.hi / ((2 ^ ny.toNat : Nat) : Int) ≤ a.hi / ((2 ^ b.lo.toNat : Nat) : Int) := by
            have hrem := Int.emod_add_mul_ediv a.hi ((2 ^ ny.toNat : Nat) : Int)
            have hmn : 0 ≤ a.hi % ((2 ^ ny.toNat : Nat) : Int) := Int.emod_nonneg a.hi (by omega)
            have hqnn : 0 ≤ a.hi / ((2 ^ ny.toNat : Nat) : Int) := Int.ediv_nonneg hnn (by omega)
            have hmul : ((2 ^ b.lo.toNat : Nat) : Int) * (a.hi / ((2 ^ ny.toNat : Nat) : Int)) ≤ a.hi := by
              have := Int.mul_le_mul_of_nonneg_right hp_lo hqnn; omega
            have hdiv := Int.ediv_le_ediv hpos_lo hmul
            rw [Int.mul_comm, Int.mul_ediv_cancel _ (by omega)] at hdiv
            exact hdiv
          exact Int.le_trans (Int.ediv_le_ediv hpos_ny hxhi) hstep1
        · rename_i hneg
          have hstep1 : a.hi / ((2 ^ ny.toNat : Nat) : Int) ≤ a.hi / ((2 ^ b.hi.toNat : Nat) : Int) := by
            have hrem := Int.emod_add_mul_ediv a.hi ((2 ^ ny.toNat : Nat) : Int)
            have hmn : 0 ≤ a.hi % ((2 ^ ny.toNat : Nat) : Int) := Int.emod_nonneg a.hi (by omega)
            have hqneg : a.hi / ((2 ^ ny.toNat : Nat) : Int) ≤ 0 := by
              have := Int.ediv_le_ediv hpos_ny (by omega : a.hi ≤ 0); simpa using this
            have hmul : ((2 ^ b.hi.toNat : Nat) : Int) * (a.hi / ((2 ^ ny.toNat : Nat) : Int)) ≤ a.hi := by
              have := Int.mul_le_mul_of_nonpos_right hp_hi hqneg; omega
            have hdiv := Int.ediv_le_ediv hpos_hi hmul
            rw [Int.mul_comm, Int.mul_ediv_cancel _ (by omega)] at hdiv
            exact hdiv
          exact Int.le_trans (Int.ediv_le_ediv hpos_ny hxhi) hstep1
    · split
      · rename_i h2
        have han : a.nonBi = true := by cases h : a.nonBi <;> simp [h] at h2; rfl
        have hbk : b.known = true := by cases h : b.known <;> simp [han, h] at h2; rfl
        have hbr : 0 ≤ b.lo ∧ b.hi ≤ 63 := by simp [han, hbk] at h2; exact h2
        rcases ha.1 han with ⟨nx, hvx, hnx⟩
        rcases hb.2 hbk with ⟨ny, hvy, _, hylo, hyhi⟩
        rw [hvx] at hx; rw [hvy] at hy; simp [valDenote] at hx hy; subst hx; subst hy
        have hin := intSar_inI64_of_inI64 (x := nx) (s := ny) hnx (by omega) (by omega)
        rw [boxInt_eq_imm_of_inI64 H hin]
        exact gammaVal_nonBiTop H hin
      · exact gammaVal_top _ _
  | add =>
    dsimp only [absEvalOp, evalOpExact]
    by_cases h1 : (a.known && b.known) = true
    · simp only [h1, ↓reduceIte]
      have hak : a.known = true := by cases h : a.known <;> simp [h] at h1; rfl
      have hbk : b.known = true := by simp [hak] at h1; exact h1
      rcases ha.2 hak with ⟨nx, hvx, hnx62, hxlo, hxhi⟩
      rcases hb.2 hbk with ⟨ny, hvy, hny62, hylo, hyhi⟩
      rw [hvx] at hx; rw [hvy] at hy; simp [valDenote] at hx hy; subst hx; subst hy
      have hin : inI64 (nx + ny) := by
        unfold inSafeI62 inI64 I64_MIN I64_MAX BI_SAFE_MAX at *; omega
      rw [boxInt_eq_imm_of_inI64 H hin]
      exact gammaVal_mkRange H (by omega) (by omega)
    · simp [h1]
      exact gammaVal_top _ _
  | sub =>
    dsimp only [absEvalOp, evalOpExact]
    by_cases h1 : (a.known && b.known) = true
    · simp only [h1, ↓reduceIte]
      have hak : a.known = true := by cases h : a.known <;> simp [h] at h1; rfl
      have hbk : b.known = true := by simp [hak] at h1; exact h1
      rcases ha.2 hak with ⟨nx, hvx, hnx62, hxlo, hxhi⟩
      rcases hb.2 hbk with ⟨ny, hvy, hny62, hylo, hyhi⟩
      rw [hvx] at hx; rw [hvy] at hy; simp [valDenote] at hx hy; subst hx; subst hy
      have hin : inI64 (nx - ny) := by
        unfold inSafeI62 inI64 I64_MIN I64_MAX BI_SAFE_MAX at *; omega
      rw [boxInt_eq_imm_of_inI64 H hin]
      exact gammaVal_mkRange H (by omega) (by omega)
    · simp [h1]
      exact gammaVal_top _ _
  | mul =>
    dsimp only [absEvalOp, evalOpExact]
    split
    · rename_i h1
      have hak : a.known = true := by cases h : a.known <;> simp [h] at h1; rfl
      have hbk : b.known = true := by cases h : b.known <;> simp [hak, h] at h1; rfl
      have hnn : 0 ≤ a.lo ∧ 0 ≤ b.lo := by simp [hak, hbk] at h1; exact h1
      rcases ha.2 hak with ⟨nx, hvx, _, hxlo, hxhi⟩
      rcases hb.2 hbk with ⟨ny, hvy, _, hylo, hyhi⟩
      rw [hvx] at hx; rw [hvy] at hy; simp [valDenote] at hx hy; subst hx; subst hy
      have hlo : a.lo * b.lo ≤ nx * ny :=
        Int.mul_le_mul hxlo hylo hnn.2 (by omega)
      have hhi : nx * ny ≤ a.hi * b.hi :=
        Int.mul_le_mul hxhi hyhi (by omega) (by omega)
      unfold AbsVal.mkRange
      by_cases hcond : (decide (a.lo * b.lo ≤ a.hi * b.hi) &&
                        inSafeI62b (a.lo * b.lo) && inSafeI62b (a.hi * b.hi)) = true
      · simp only [hcond, ↓reduceIte]
        have h3 : inSafeI62b (a.hi * b.hi) = true := by
          cases h : inSafeI62b (a.hi * b.hi) <;> simp [h] at hcond; rfl
        have hhi62 : inSafeI62 (a.hi * b.hi) := by unfold inSafeI62b inSafeI62 at *; simpa using h3
        have hnn_p : 0 ≤ nx * ny := Int.mul_nonneg (by omega) (by omega)
        have hin62 : inSafeI62 (nx * ny) := by
          unfold inSafeI62 BI_SAFE_MAX at *; omega
        have hin := inSafeI62_implies_inI64 hin62
        rw [boxInt_eq_imm_of_inI64 H hin]
        exact ⟨fun _ => ⟨nx * ny, rfl, hin⟩, fun _ => ⟨nx * ny, rfl, hin62, hlo, hhi⟩⟩
      · simp [hcond]
        exact gammaVal_top _ _
    · exact gammaVal_top _ _
  | neg =>
    dsimp only [absEvalOp, evalOpExact]
    by_cases h1 : a.known = true
    · simp only [h1, ↓reduceIte]
      rcases ha.2 h1 with ⟨nx, hvx, hnx62, hxlo, hxhi⟩
      rw [hvx] at hx; simp [valDenote] at hx; subst hx
      have hin : inI64 (-nx) := by
        unfold inSafeI62 inI64 I64_MIN I64_MAX BI_SAFE_MAX at *; omega
      rw [boxInt_eq_imm_of_inI64 H hin]
      exact gammaVal_mkRange H (by omega) (by omega)
    · simp [h1]
      exact gammaVal_top _ _
  | cmpEq =>
    dsimp only [absEvalOp, evalOpExact]
    have hin : inI64 (if x = y then 1 else 0) := by unfold inI64 I64_MIN I64_MAX; split <;> omega
    rw [boxInt_eq_imm_of_inI64 H hin]
    exact gammaVal_mkRange H (by split <;> omega) (by split <;> omega)
  | cmpLt =>
    dsimp only [absEvalOp, evalOpExact]
    have hin : inI64 (if x < y then 1 else 0) := by unfold inI64 I64_MIN I64_MAX; split <;> omega
    rw [boxInt_eq_imm_of_inI64 H hin]
    exact gammaVal_mkRange H (by split <;> omega) (by split <;> omega)

/-- Forward abstract transfer over a single Low-ZIR statement. -/
def absStepStmt (s : Stmt) (aenv : AbsEnv) : AbsEnv :=
  match s with
  | .constI64 dst c => mapUpdate aenv dst (AbsVal.ofConst c)
  | .alu dst op a b _ => mapUpdate aenv dst (absEvalOp op (aenv a) (aenv b))
  | .rcDup _ => aenv
  | .rcDrop _ => aenv
  | .rcClearDrop src => mapUpdate aenv src AbsVal.top

/-- Forward abstract transfer over a basic block. -/
def absExecBlock : List Stmt → AbsEnv → AbsEnv
  | [], aenv => aenv
  | s :: rest, aenv => absExecBlock rest (absStepStmt s aenv)

/-- Soundness of `absStepStmt` with respect to checked operational semantics `stepStmt`. -/
theorem absStepStmt_sound {s : Stmt} {H H' : BiHeap} {env env' : RegEnv} {aenv : AbsEnv}
    (hG : GammaEnv H aenv env)
    (hChecked : ∀ dst op a b m, s = .alu dst op a b m → m = .checked)
    (hStep : stepStmt s H env = some (H', env')) :
    GammaEnv H' (absStepStmt s aenv) env' := by
  cases s with
  | constI64 dst c =>
    unfold stepStmt at hStep
    cases hc : inI64b c
    · simp [hc] at hStep
    · simp only [hc, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hStep
      rcases hStep with ⟨rfl, rfl⟩
      intro r v hv
      by_cases heq : r = dst
      · subst heq
        simp only [absStepStmt, mapUpdate_self] at hv ⊢
        injection hv with hv; subst hv
        exact gammaVal_ofConst H ((inI64b_eq_true_iff c).mp hc)
      · simp only [absStepStmt, mapUpdate_other _ _ _ _ heq] at hv ⊢
        exact hG r v hv
  | alu dst op a b mode =>
    have hm : mode = .checked := hChecked dst op a b mode rfl
    subst hm
    unfold stepStmt at hStep
    cases ha : env a with
    | none => simp [ha] at hStep
    | some va =>
      cases hb : env b with
      | none => simp [ha, hb] at hStep
      | some vb =>
        cases hx : valDenote H va with
        | none => simp [ha, hb, hx] at hStep
        | some x =>
          cases hy : valDenote H vb with
          | none => simp [ha, hb, hx, hy] at hStep
          | some y =>
            simp only [ha, hb, hx, hy, Option.some.injEq, Prod.mk.injEq] at hStep
            rcases hStep with ⟨rfl, rfl⟩
            intro r v hv
            by_cases heq : r = dst
            · subst heq
              simp only [absStepStmt, mapUpdate_self] at hv ⊢
              injection hv with hv; subst hv
              exact absEvalOp_sound (hG a va ha) (hG b vb hb) hx hy
            · simp only [absStepStmt, mapUpdate_other _ _ _ _ heq] at hv ⊢
              exact gammaVal_heap_mono (hG r v hv)
  | rcDup src =>
    unfold stepStmt at hStep
    cases hsrc : env src with
    | none => simp [hsrc] at hStep
    | some va =>
      simp only [hsrc, Option.some.injEq, Prod.mk.injEq] at hStep
      rcases hStep with ⟨rfl, rfl⟩
      intro r v hv
      exact gammaVal_heap_mono (hG r v hv)
  | rcDrop src =>
    unfold stepStmt at hStep
    cases hsrc : env src with
    | none => simp [hsrc] at hStep
    | some va =>
      simp only [hsrc, Option.some.injEq, Prod.mk.injEq] at hStep
      rcases hStep with ⟨rfl, rfl⟩
      intro r v hv
      exact gammaVal_heap_mono (hG r v hv)
  | rcClearDrop src =>
    unfold stepStmt at hStep
    cases hsrc : env src with
    | none => simp [hsrc] at hStep
    | some va =>
      simp only [hsrc, Option.some.injEq, Prod.mk.injEq] at hStep
      rcases hStep with ⟨rfl, rfl⟩
      intro r v hv
      by_cases heq : r = src
      · subst heq; simp at hv
      · simp only [absStepStmt, mapUpdate_other _ _ _ _ heq] at hv ⊢
        exact gammaVal_heap_mono (hG r v hv)


/-! ============================================================================
    Part 5: Lowering Pass, Modular `mod64Safe` Chains, & End-to-End Master Soundness
    ============================================================================ -/

/-- Legality gate mirroring `strip_and_mark_dead_ext` in `ir_opt_bigint_elim_rewrite.zed`:
    returns `true` iff `IR_INT_CHECKED` may be soundly stripped to an unchecked 64-bit machine op.
    When `false` (unbounded operands), the lowering retains `.checked` exact BigInt fallback. -/
def canStripCheck (aenv : AbsEnv) (op : IntOp) (a b : VReg) : Bool :=
  let aa := aenv a
  let ab := aenv b
  match op with
  | .add | .sub | .mul => (absEvalOp op aa ab).known && aa.known && ab.known
  | .neg => (absEvalOp .neg aa ab).known && aa.known && ab.nonBi
  | .shl =>
    aa.known && ab.known &&
    decide (0 ≤ ab.lo && ab.hi ≤ 62 &&
      -(I64_MAX / ((2 ^ ab.hi.toNat : Nat) : Int)) ≤ aa.lo &&
      aa.hi ≤ I64_MAX / ((2 ^ ab.hi.toNat : Nat) : Int))
  | .sar =>
    aa.nonBi && ab.known && decide (0 ≤ ab.lo && ab.hi ≤ 63)
  | .bitAnd =>
    aa.nonBi && ab.nonBi &&
    ((ab.known && decide (0 ≤ ab.lo && ab.hi ≤ BI_SAFE_MAX)) ||
     (aa.known && decide (0 ≤ aa.lo && aa.hi ≤ BI_SAFE_MAX)))
  | .bitOr | .bitXor =>
    aa.known && ab.known && decide (0 ≤ aa.lo && 0 ≤ ab.lo)
  | .cmpEq | .cmpLt =>
    aa.nonBi && ab.nonBi

/-- Legality gate for dead `s1_int_dup`/`s1_int_drop` (`IR_INT_RC_GUARD`) elision. -/
def canElideRcGuard (aenv : AbsEnv) (src : VReg) : Bool := (aenv src).nonBi

/-- Single-statement lowering pass: strips proved-safe `IR_INT_CHECKED` flags to `.unchecked`,
    elides dead RC guards on provably unboxed `nonBi` registers, and retains `.checked` BigInt
    overflow fallback whenever operands are unbounded. -/
def lowerStmt (aenv : AbsEnv) (s : Stmt) : Option Stmt :=
  match s with
  | .alu dst op a b .checked =>
    if canStripCheck aenv op a b then some (.alu dst op a b .unchecked)
    else some (.alu dst op a b .checked)
  | .rcDup src => if canElideRcGuard aenv src then none else some (.rcDup src)
  | .rcDrop src => if canElideRcGuard aenv src then none else some (.rcDrop src)
  | other => some other

/-- Whole-block lowering pass threading `FullRange` forward through `List Stmt`. -/
def lowerBlock (aenv : AbsEnv) : List Stmt → List Stmt
  | [] => []
  | s :: rest =>
    let aenv' := absStepStmt s aenv
    match lowerStmt aenv s with
    | none => lowerBlock aenv' rest
    | some s' => s' :: lowerBlock aenv' rest

/-- Predicate: every ALU instruction in `prog` begins in `.checked` (BigInt-safe) mode. -/
def AllChecked : List Stmt → Prop
  | [] => True
  | s :: rest =>
    (∀ dst op a b m, s = .alu dst op a b m → m = .checked) ∧ AllChecked rest

/-- Helper: `intBitAnd` is commutative on `Int`. -/
private theorem intBitAnd_comm (x y : Int) : intBitAnd x y = intBitAnd y x := by
  unfold intBitAnd
  by_cases hy : 0 ≤ y
  · by_cases hx : 0 ≤ x
    · simp only [hy, hx, ↓reduceIte]
      have h1 : ∀ a b : Int, 0 ≤ a → 0 ≤ b →
          (((a % ((2 ^ (b.toNat + 1) : Nat) : Int)).toNat &&& b.toNat : Nat) : Int) =
          ((a.toNat &&& b.toNat : Nat) : Int) := by
        intro a b ha hb
        congr 1
        apply Nat.eq_of_testBit_eq
        intro i
        rw [Nat.testBit_and, Nat.testBit_and]
        by_cases hbi : b.toNat.testBit i = true
        · have hi : i < b.toNat + 1 := by
            rcases Nat.lt_or_ge i (b.toNat + 1) with hlt | hge
            · exact hlt
            · have hlt : b.toNat < 2 ^ i :=
                Nat.lt_of_lt_of_le (nat_lt_two_pow_succ b.toNat) (Nat.pow_le_pow_right (by omega) hge)
              have hf := Nat.testBit_lt_two_pow hlt
              rw [hf] at hbi; contradiction
          have hhp : (0 : Int) < ((2 ^ (b.toNat + 1) : Nat) : Int) := two_pow_pos_int (b.toNat + 1)
          have hnn : 0 ≤ a % ((2 ^ (b.toNat + 1) : Nat) : Int) := Int.emod_nonneg a (by omega)
          have hnat : (a % ((2 ^ (b.toNat + 1) : Nat) : Int)).toNat = a.toNat % 2 ^ (b.toNat + 1) := by
            apply Int.ofNat.inj
            change ((a % ((2 ^ (b.toNat + 1) : Nat) : Int)).toNat : Int) =
                   (((a.toNat % 2 ^ (b.toNat + 1)) : Nat) : Int)
            rw [Int.toNat_of_nonneg hnn, Int.natCast_emod, Int.toNat_of_nonneg ha]
          rw [hnat, Nat.testBit_mod_two_pow]
          simp [hi, hbi]
        · simp [hbi]
      rw [h1 x y hx hy, h1 y x hy hx, Nat.and_comm]
    · simp [hy, hx]
  · by_cases hx : 0 ≤ x
    · simp [hy, hx]
    · simp only [hy, hx, ↓reduceIte]
      rw [Nat.or_comm]

/-- Helper: `machBitAnd` is commutative. -/
private theorem machBitAnd_comm (x y : Int) : machBitAnd x y = machBitAnd y x := by
  unfold machBitAnd
  rw [Nat.and_comm]

/-- Core legality theorem: whenever `canStripCheck aenv op a b = true` under `GammaEnv H aenv env`,
    both operands are unboxed `.imm`, exact `evalOpExact op x y` fits in `inI64` (zero overflow),
    and unchecked 64-bit `evalOpMach op x y` equals `evalOpExact op x y`! -/
theorem canStripCheck_exact {H : BiHeap} {aenv : AbsEnv} {env : RegEnv}
    {op : IntOp} {a b : VReg} {va vb : Val}
    (hG : GammaEnv H aenv env) (hCan : canStripCheck aenv op a b = true)
    (ha : env a = some va) (hb : env b = some vb) :
    ∃ x y, va = .imm x ∧ vb = .imm y ∧
      inI64 (evalOpExact op x y) ∧
      evalOpMach op x y = evalOpExact op x y := by
  have hga := hG a va ha
  have hgb := hG b vb hb
  cases op with
  | add =>
    dsimp only [canStripCheck] at hCan
    have hres : (absEvalOp .add (aenv a) (aenv b)).known = true := by
      cases h : (absEvalOp .add (aenv a) (aenv b)).known <;> simp [h] at hCan; rfl
    have hak : (aenv a).known = true := by
      cases h : (aenv a).known <;> simp [hres, h] at hCan; rfl
    have hbk : (aenv b).known = true := by simp [hres, hak] at hCan; exact hCan
    rcases hga.2 hak with ⟨x, rfl, hx62, _, _⟩
    rcases hgb.2 hbk with ⟨y, rfl, hy62, _, _⟩
    have hin : inI64 (x + y) := by
      unfold inSafeI62 inI64 I64_MIN I64_MAX BI_SAFE_MAX at *; omega
    exact ⟨x, y, rfl, rfl, hin, wrapI64_eq_self_of_inI64 hin⟩
  | sub =>
    dsimp only [canStripCheck] at hCan
    have hres : (absEvalOp .sub (aenv a) (aenv b)).known = true := by
      cases h : (absEvalOp .sub (aenv a) (aenv b)).known <;> simp [h] at hCan; rfl
    have hak : (aenv a).known = true := by
      cases h : (aenv a).known <;> simp [hres, h] at hCan; rfl
    have hbk : (aenv b).known = true := by simp [hres, hak] at hCan; exact hCan
    rcases hga.2 hak with ⟨x, rfl, hx62, _, _⟩
    rcases hgb.2 hbk with ⟨y, rfl, hy62, _, _⟩
    have hin : inI64 (x - y) := by
      unfold inSafeI62 inI64 I64_MIN I64_MAX BI_SAFE_MAX at *; omega
    exact ⟨x, y, rfl, rfl, hin, wrapI64_eq_self_of_inI64 hin⟩
  | mul =>
    dsimp only [canStripCheck] at hCan
    have hres : (absEvalOp .mul (aenv a) (aenv b)).known = true := by
      cases h : (absEvalOp .mul (aenv a) (aenv b)).known <;> simp [h] at hCan; rfl
    have hak : (aenv a).known = true := by
      cases h : (aenv a).known <;> simp [hres, h] at hCan; rfl
    have hbk : (aenv b).known = true := by simp [hres, hak] at hCan; exact hCan
    rcases hga.2 hak with ⟨x, rfl, _, _, _⟩
    rcases hgb.2 hbk with ⟨y, rfl, _, _, _⟩
    have hsound := absEvalOp_sound (op := .mul) hga hgb (x := x) (y := y) rfl rfl
    rcases hsound.2 hres with ⟨z, hbox, hz62, _, _⟩
    dsimp only [evalOpExact] at hbox
    have hden : valDenote (boxInt H (x * y)).1 (boxInt H (x * y)).2 = some (x * y) := by
      unfold boxInt; cases inI64b (x * y) <;> simp [valDenote, biAlloc]
    rw [hbox] at hden
    simp [valDenote] at hden
    subst hden
    have hin := inSafeI62_implies_inI64 hz62
    exact ⟨x, y, rfl, rfl, hin, wrapI64_eq_self_of_inI64 hin⟩
  | neg =>
    dsimp only [canStripCheck] at hCan
    have hres : (absEvalOp .neg (aenv a) (aenv b)).known = true := by
      cases h : (absEvalOp .neg (aenv a) (aenv b)).known <;> simp [h] at hCan; rfl
    have hak : (aenv a).known = true := by
      cases h : (aenv a).known <;> simp [hres, h] at hCan; rfl
    have hbn : (aenv b).nonBi = true := by simp [hres, hak] at hCan; exact hCan
    rcases hga.2 hak with ⟨x, rfl, hx62, _, _⟩
    rcases hgb.1 hbn with ⟨y, rfl, _⟩
    have hin : inI64 (-x) := by
      unfold inSafeI62 inI64 I64_MIN I64_MAX BI_SAFE_MAX at *; omega
    exact ⟨x, y, rfl, rfl, hin, wrapI64_eq_self_of_inI64 hin⟩
  | shl =>
    dsimp only [canStripCheck] at hCan
    have hak : (aenv a).known = true := by cases h : (aenv a).known <;> simp [h] at hCan; rfl
    have hbk : (aenv b).known = true := by cases h : (aenv b).known <;> simp [hak, h] at hCan; rfl
    have hcond : 0 ≤ (aenv b).lo ∧ (aenv b).hi ≤ 62 ∧
                 -(I64_MAX / ((2 ^ (aenv b).hi.toNat : Nat) : Int)) ≤ (aenv a).lo ∧
                 (aenv a).hi ≤ I64_MAX / ((2 ^ (aenv b).hi.toNat : Nat) : Int) := by
      simp [hak, hbk] at hCan
      rcases hCan with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      exact ⟨h1, h2, h3, h4⟩
    rcases hga.2 hak with ⟨x, rfl, _, hxlo, hxhi⟩
    rcases hgb.2 hbk with ⟨y, rfl, _, hylo, hyhi⟩
    have hy0 : 0 ≤ y := by omega
    have hpos_ny : (0 : Int) < ((2 ^ y.toNat : Nat) : Int) := two_pow_pos_int y.toNat
    have hpos_hi : (0 : Int) < ((2 ^ (aenv b).hi.toNat : Nat) : Int) := two_pow_pos_int (aenv b).hi.toNat
    have hp_hi : ((2 ^ y.toNat : Nat) : Int) ≤ ((2 ^ (aenv b).hi.toNat : Nat) : Int) :=
      two_pow_le_two_pow_int (by omega)
    have hstep2 : I64_MAX / ((2 ^ (aenv b).hi.toNat : Nat) : Int) ≤
                  I64_MAX / ((2 ^ y.toNat : Nat) : Int) := by
      have hrem := Int.emod_add_mul_ediv I64_MAX ((2 ^ (aenv b).hi.toNat : Nat) : Int)
      have hmn : 0 ≤ I64_MAX % ((2 ^ (aenv b).hi.toNat : Nat) : Int) :=
        Int.emod_nonneg I64_MAX (by omega)
      have hqnn : 0 ≤ I64_MAX / ((2 ^ (aenv b).hi.toNat : Nat) : Int) :=
        Int.ediv_nonneg (by unfold I64_MAX; omega) (by omega)
      have hmul : ((2 ^ y.toNat : Nat) : Int) * (I64_MAX / ((2 ^ (aenv b).hi.toNat : Nat) : Int)) ≤ I64_MAX := by
        have := Int.mul_le_mul_of_nonneg_right hp_hi hqnn; omega
      have hdiv := Int.ediv_le_ediv hpos_ny hmul
      rw [Int.mul_comm, Int.mul_ediv_cancel _ (by omega)] at hdiv
      exact hdiv
    have hsafe : shlI64SafeBounds x y := ⟨hy0, by omega, by omega, by omega⟩
    exact ⟨x, y, rfl, rfl, intShl_inI64_of_safe hsafe, machShl_eq_intShl_of_safe hsafe⟩
  | sar =>
    dsimp only [canStripCheck] at hCan
    have han : (aenv a).nonBi = true := by cases h : (aenv a).nonBi <;> simp [h] at hCan; rfl
    have hbk : (aenv b).known = true := by cases h : (aenv b).known <;> simp [han, h] at hCan; rfl
    have hbr : 0 ≤ (aenv b).lo ∧ (aenv b).hi ≤ 63 := by simp [han, hbk] at hCan; exact hCan
    rcases hga.1 han with ⟨x, rfl, hx⟩
    rcases hgb.2 hbk with ⟨y, rfl, _, hylo, hyhi⟩
    exact ⟨x, y, rfl, rfl,
           intSar_inI64_of_inI64 hx (by omega) (by omega),
           machSar_eq_intSar_of_inI64 hx (by omega) (by omega)⟩
  | bitAnd =>
    dsimp only [canStripCheck] at hCan
    have han : (aenv a).nonBi = true := by cases h : (aenv a).nonBi <;> simp [h] at hCan; rfl
    have hbn : (aenv b).nonBi = true := by cases h : (aenv b).nonBi <;> simp [han, h] at hCan; rfl
    rcases hga.1 han with ⟨x, rfl, hx⟩
    rcases hgb.1 hbn with ⟨y, rfl, hy⟩
    simp [han, hbn] at hCan
    rcases hCan with ⟨hbk, hblo, hbhi⟩ | ⟨hak, halo, hahi⟩
    · rcases hgb.2 hbk with ⟨y', hy', _, hylo, hyhi⟩
      injection hy' with hy'; subst hy'
      exact ⟨x, y, rfl, rfl,
             intBitAnd_inI64_of_inI64 hx hy,
             machBitAnd_eq_intBitAnd_nonneg_mask x y (by omega) (by unfold BI_SAFE_MAX I64_MAX at *; omega)⟩
    · rcases hga.2 hak with ⟨x', hx', _, hxlo, hxhi⟩
      injection hx' with hx'; subst hx'
      refine ⟨x, y, rfl, rfl, intBitAnd_inI64_of_inI64 hx hy, ?_⟩
      dsimp only [evalOpMach, evalOpExact]
      rw [machBitAnd_comm, intBitAnd_comm]
      exact machBitAnd_eq_intBitAnd_nonneg_mask y x (by omega) (by unfold BI_SAFE_MAX I64_MAX at *; omega)
  | bitOr =>
    dsimp only [canStripCheck] at hCan
    have hak : (aenv a).known = true := by cases h : (aenv a).known <;> simp [h] at hCan; rfl
    have hbk : (aenv b).known = true := by cases h : (aenv b).known <;> simp [hak, h] at hCan; rfl
    have hnn : 0 ≤ (aenv a).lo ∧ 0 ≤ (aenv b).lo := by simp [hak, hbk] at hCan; exact hCan
    rcases hga.2 hak with ⟨x, rfl, hx62, hxlo, _⟩
    rcases hgb.2 hbk with ⟨y, rfl, hy62, hylo, _⟩
    have hx := inSafeI62_implies_inI64 hx62
    have hy := inSafeI62_implies_inI64 hy62
    exact ⟨x, y, rfl, rfl, intBitOr_inI64_of_inI64 hx hy,
           machBitOr_eq_intBitOr_nonneg (by omega) hx.2 (by omega) hy.2⟩
  | bitXor =>
    dsimp only [canStripCheck] at hCan
    have hak : (aenv a).known = true := by cases h : (aenv a).known <;> simp [h] at hCan; rfl
    have hbk : (aenv b).known = true := by cases h : (aenv b).known <;> simp [hak, h] at hCan; rfl
    have hnn : 0 ≤ (aenv a).lo ∧ 0 ≤ (aenv b).lo := by simp [hak, hbk] at hCan; exact hCan
    rcases hga.2 hak with ⟨x, rfl, hx62, hxlo, _⟩
    rcases hgb.2 hbk with ⟨y, rfl, hy62, hylo, _⟩
    have hx := inSafeI62_implies_inI64 hx62
    have hy := inSafeI62_implies_inI64 hy62
    exact ⟨x, y, rfl, rfl, intBitXor_inI64_of_inI64 hx hy,
           machBitXor_eq_intBitXor_nonneg (by omega) hx.2 (by omega) hy.2⟩
  | cmpEq =>
    dsimp only [canStripCheck] at hCan
    have han : (aenv a).nonBi = true := by cases h : (aenv a).nonBi <;> simp [h] at hCan; rfl
    have hbn : (aenv b).nonBi = true := by simp [han] at hCan; exact hCan
    rcases hga.1 han with ⟨x, rfl, hx⟩
    rcases hgb.1 hbn with ⟨y, rfl, hy⟩
    refine ⟨x, y, rfl, rfl, ?_, ?_⟩
    · dsimp only [evalOpExact]; unfold inI64 I64_MIN I64_MAX; split <;> omega
    · dsimp only [evalOpMach, evalOpExact]
      rw [wrapI64_eq_self_of_inI64 hx, wrapI64_eq_self_of_inI64 hy]
  | cmpLt =>
    dsimp only [canStripCheck] at hCan
    have han : (aenv a).nonBi = true := by cases h : (aenv a).nonBi <;> simp [h] at hCan; rfl
    have hbn : (aenv b).nonBi = true := by simp [han] at hCan; exact hCan
    rcases hga.1 han with ⟨x, rfl, hx⟩
    rcases hgb.1 hbn with ⟨y, rfl, hy⟩
    refine ⟨x, y, rfl, rfl, ?_, ?_⟩
    · dsimp only [evalOpExact]; unfold inI64 I64_MIN I64_MAX; split <;> omega
    · dsimp only [evalOpMach, evalOpExact]
      rw [wrapI64_eq_self_of_inI64 hx, wrapI64_eq_self_of_inI64 hy]

/-- Single-statement lowering soundness: lowering a checked statement via `lowerStmt`
    preserves exact `(H', env')` state bit-for-bit! -/
theorem lowerStmt_sound {s : Stmt} {H H' : BiHeap} {env env' : RegEnv} {aenv : AbsEnv}
    (hG : GammaEnv H aenv env)
    (hChecked : ∀ dst op a b m, s = .alu dst op a b m → m = .checked)
    (hStep : stepStmt s H env = some (H', env')) :
    match lowerStmt aenv s with
    | none => (H', env') = (H, env)
    | some s' => stepStmt s' H env = some (H', env') := by
  cases s with
  | constI64 dst c => simpa [lowerStmt] using hStep
  | alu dst op a b mode =>
    have hm : mode = .checked := hChecked dst op a b mode rfl
    subst hm
    dsimp only [lowerStmt]
    cases hcan : canStripCheck aenv op a b
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact hStep
    · simp only [↓reduceIte]
      dsimp only [stepStmt] at hStep
      cases ha : env a with
      | none => simp [ha] at hStep
      | some va =>
        cases hb : env b with
        | none => simp [ha, hb] at hStep
        | some vb =>
          rcases canStripCheck_exact hG hcan ha hb with ⟨x, y, rfl, rfl, hin, heq⟩
          rw [stepStmt_unchecked_eq_checked_of_exact ha hb hin heq]
          simpa [stepStmt, ha, hb] using hStep
  | rcDup src =>
    dsimp only [lowerStmt]
    cases hel : canElideRcGuard aenv src
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact hStep
    · simp only [↓reduceIte]
      dsimp only [stepStmt] at hStep
      cases hsrc : env src with
      | none => simp [hsrc] at hStep
      | some va =>
        rcases (hG src va hsrc).1 hel with ⟨x, rfl, _⟩
        simp [hsrc, s1IntDup_imm_noop] at hStep
        rcases hStep with ⟨rfl, rfl⟩
        rfl
  | rcDrop src =>
    dsimp only [lowerStmt]
    cases hel : canElideRcGuard aenv src
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact hStep
    · simp only [↓reduceIte]
      dsimp only [stepStmt] at hStep
      cases hsrc : env src with
      | none => simp [hsrc] at hStep
      | some va =>
        rcases (hG src va hsrc).1 hel with ⟨x, rfl, _⟩
        simp [hsrc, s1IntDrop_imm_noop] at hStep
        rcases hStep with ⟨rfl, rfl⟩
        rfl
  | rcClearDrop src => simpa [lowerStmt] using hStep

/-- Whole-block lowering soundness: for ANY checked basic block `prog` starting from a state
    satisfying `GammaEnv H aenv env`, executing `lowerBlock aenv prog` produces the **exact same**
    final `(BiHeap, RegEnv)` state as executing the unoptimized BigInt-checked block `prog`! -/
theorem lowerBlock_sound (prog : List Stmt) {H H' : BiHeap} {env env' : RegEnv} {aenv : AbsEnv}
    (hG : GammaEnv H aenv env) (hAll : AllChecked prog)
    (hExec : execBlock prog H env = some (H', env')) :
    execBlock (lowerBlock aenv prog) H env = some (H', env') := by
  induction prog generalizing H env aenv with
  | nil => simpa [lowerBlock, execBlock] using hExec
  | cons s rest ih =>
    rcases hAll with ⟨hsChk, hRestChk⟩
    unfold execBlock at hExec
    cases hst : stepStmt s H env with
    | none => simp [hst] at hExec
    | some st =>
      simp only [hst] at hExec
      have hG' := absStepStmt_sound hG hsChk hst
      have hLow := lowerStmt_sound hG hsChk hst
      unfold lowerBlock
      cases hl : lowerStmt aenv s with
      | none =>
        rw [hl] at hLow
        rcases st with ⟨H1, env1⟩
        injection hLow with hH hE
        subst hH; subst hE
        exact ih hG' hRestChk hExec
      | some s' =>
        rw [hl] at hLow
        unfold execBlock
        rw [hLow]
        exact ih hG' hRestChk hExec

/-! ### Modular Low-64-Bit Masked Chains (`bi_compute_mod64_safe` Soundness) -/

/-- Expression language of modular low-64-bit arithmetic & `0..63` shifts mirroring
    `is_mod64_op` / `bi_compute_mod64_safe` in `ir_opt_bigint_elim_mod64.zed`. -/
inductive Mod64Expr where
  | var (r : VReg)
  | const (c : Int)
  | add (e1 e2 : Mod64Expr)
  | sub (e1 e2 : Mod64Expr)
  | mul (e1 e2 : Mod64Expr)
  | neg (e1 : Mod64Expr)
  | shl63 (e1 : Mod64Expr) (s : Nat) (hs : s ≤ 63)

/-- Exact arbitrary-precision evaluation of `Mod64Expr`. -/
def evalMod64Exact (ρ : VReg → Int) : Mod64Expr → Int
  | .var r => ρ r
  | .const c => c
  | .add e1 e2 => evalMod64Exact ρ e1 + evalMod64Exact ρ e2
  | .sub e1 e2 => evalMod64Exact ρ e1 - evalMod64Exact ρ e2
  | .mul e1 e2 => evalMod64Exact ρ e1 * evalMod64Exact ρ e2
  | .neg e1 => -evalMod64Exact ρ e1
  | .shl63 e1 s _ => intShl (evalMod64Exact ρ e1) (s : Int)

/-- Unchecked 64-bit machine evaluation of `Mod64Expr` (zero overflow checks, zero BigInt allocs). -/
def evalMod64Unchecked (ρ : VReg → Int) : Mod64Expr → Int
  | .var r => wrapI64 (ρ r)
  | .const c => wrapI64 c
  | .add e1 e2 => machAdd (evalMod64Unchecked ρ e1) (evalMod64Unchecked ρ e2)
  | .sub e1 e2 => machSub (evalMod64Unchecked ρ e1) (evalMod64Unchecked ρ e2)
  | .mul e1 e2 => machMul (evalMod64Unchecked ρ e1) (evalMod64Unchecked ρ e2)
  | .neg e1 => machNeg (evalMod64Unchecked ρ e1)
  | .shl63 e1 s _ => machShl (evalMod64Unchecked ρ e1) (s : Int)

/-- Inductive congruence theorem: for EVERY `Mod64Expr` (even when intermediate `add`/`sub`/`mul`/
    `neg`/`shl63` overflow signed `i64`), unchecked 64-bit evaluation is congruent modulo `2^64`
    to exact arbitrary-precision BigInt evaluation! -/
theorem evalMod64Unchecked_mod64Eq (ρ : VReg → Int) (e : Mod64Expr) :
    Mod64Eq (evalMod64Unchecked ρ e) (evalMod64Exact ρ e) := by
  induction e with
  | var r => exact mod64Eq_wrapI64 (ρ r)
  | const c => exact mod64Eq_wrapI64 c
  | add e1 e2 ih1 ih2 =>
    exact mod64Eq_trans (mod64Eq_wrapI64 _) (mod64Eq_add ih1 ih2)
  | sub e1 e2 ih1 ih2 =>
    exact mod64Eq_trans (mod64Eq_wrapI64 _) (mod64Eq_sub ih1 ih2)
  | mul e1 e2 ih1 ih2 =>
    exact mod64Eq_trans (mod64Eq_wrapI64 _) (mod64Eq_mul ih1 ih2)
  | neg e1 ih1 =>
    exact mod64Eq_trans (mod64Eq_wrapI64 _) (mod64Eq_neg ih1)
  | shl63 e1 s hs ih1 =>
    exact machShl_mod64_eq ih1 (by omega) (by omega)

/-- Soundness of `bi_compute_mod64_safe`: ANY unchecked 64-bit `Mod64Expr` chain (including
    `0xffffffff * 0xffffffff`, `x << 63`, or overflowing `add`/`sub`/`mul`) terminated by a
    non-negative bitmask `0 ≤ m ≤ I64_MAX` (`& 0xffffffff`, `& 63`, etc.) produces the **exact**
    same integer as arbitrary-precision BigInt evaluation followed by `& m`! -/
theorem mod64_chain_masked_exact (ρ : VReg → Int) (e : Mod64Expr) (m : Int)
    (hm0 : 0 ≤ m) (hmMax : m ≤ I64_MAX) :
    machBitAnd (evalMod64Unchecked ρ e) m = intBitAnd (evalMod64Exact ρ e) m := by
  rw [machBitAnd_eq_intBitAnd_nonneg_mask _ m hm0 hmMax]
  exact intBitAnd_mod64_invariant (evalMod64Unchecked_mod64Eq ρ e)
    hm0 (by unfold I64_MAX I64_MOD at *; omega)

/-- Master End-to-End Soundness Theorem (`agy6c`):
    Combines:
    1. Exact state-for-state soundness of `lowerBlock` (lowering bitmask-bounded `& 0xffffffff`,
       `& 63`, `sar` in `0..63`, `shl_i64_safe` shifts, and bounded arithmetic to unchecked 64-bit
       machine ops + eliding dead `s1_int_dup`/`s1_int_drop` RC guards, while retaining exact
       BigInt overflow fallback whenever unbounded).
    2. Exactness of x86-64 `shl d, 32; shr d, 32` lowering for `& 0xffffffff`.
    3. Exactness of unchecked 64-bit `Mod64Expr` chains terminated by `& 0xffffffff` or `& 63`. -/
theorem lower_bitmask_no_overflow_master_sound
    (prog : List Stmt) {H H' : BiHeap} {env env' : RegEnv} {aenv : AbsEnv}
    (hG : GammaEnv H aenv env) (hAll : AllChecked prog)
    (hExec : execBlock prog H env = some (H', env')) :
    execBlock (lowerBlock aenv prog) H env = some (H', env') ∧
    (∀ x : Int, machShl32Shr32 x = intBitAnd x U32_MASK) ∧
    (∀ (ρ : VReg → Int) (e : Mod64Expr),
      machBitAnd (evalMod64Unchecked ρ e) U32_MASK = intBitAnd (evalMod64Exact ρ e) U32_MASK ∧
      machBitAnd (evalMod64Unchecked ρ e) SHIFT63_MASK = intBitAnd (evalMod64Exact ρ e) SHIFT63_MASK) := by
  refine ⟨lowerBlock_sound prog hG hAll hExec, machShl32Shr32_eq_intBitAnd_u32Mask, ?_⟩
  intro ρ e
  exact ⟨mod64_chain_masked_exact ρ e U32_MASK (by unfold U32_MASK; omega) (by unfold U32_MASK I64_MAX; omega),
         mod64_chain_masked_exact ρ e SHIFT63_MASK (by unfold SHIFT63_MASK; omega) (by unfold SHIFT63_MASK I64_MAX; omega)⟩


/-! ============================================================================
    Part 6: Executable Decidable Negative-Control Counterexample Theorems (`¬ ...`)
    ============================================================================ -/

/-- Negative Control 1: Lowering unbounded `I64_MAX + 1` to unchecked 64-bit `add` wraps to
    `I64_MIN` (`-2^63`) instead of exact arbitrary-precision `+2^63`. -/
theorem neg_ctrl_unbounded_add_unchecked_overflows :
    ¬ (machAdd I64_MAX 1 = evalOpExact .add I64_MAX 1) := by
  decide

/-- Negative Control 2: Multiplying two `& 0xffffffff`-bounded values (`0xffffffff * 0xffffffff`)
    overflows signed 64-bit `i64` (`> 2^63 - 1`), so unchecked `machMul` disagrees with exact
    multiplication unless followed by a `mod 2^64` bitmask! -/
theorem neg_ctrl_u32_mul_u32_overflows_signed_i64 :
    ¬ (machMul U32_MASK U32_MASK = evalOpExact .mul U32_MASK U32_MASK) := by
  decide

/-- Negative Control 3: Shifting `1 << 63` without a downstream bitmask overflows signed `i64`
    (wraps to `-2^63` instead of `+2^63`), proving why direct unchecked `shl` requires `s ≤ 62`! -/
theorem neg_ctrl_shl_by_63_without_mask_overflows :
    ¬ (machShl 1 63 = intShl 1 63) := by
  decide

/-- Negative Control 4: A negative shift count (`-1`) cannot be lowered to unchecked hardware `shl`
    (x86-64 masks `-1` to `63`, computing `1 << 63 = I64_MIN` instead of `1 / 2 = 0`). -/
theorem neg_ctrl_shl_negative_shift_unsound :
    ¬ (machShl 1 (-1) = intShl 1 (-1)) := by
  decide

/-- Negative Control 5: A shift count of `64` wraps to `64 & 63 = 0` on 64-bit hardware
    (`machShl 1 64 = 1`), disagreeing with exact `intShl 1 64 = 2^64`. -/
theorem neg_ctrl_shl_count_64_wraps_mod64 :
    ¬ (machShl 1 64 = intShl 1 64) := by
  decide

/-- Negative Control 6: Lowering `sar` to `.unchecked` when the operand is a heap `BigInt`
    (`nonBi = false`) fails (`none`), whereas `.checked` succeeds with the exact shifted value. -/
theorem neg_ctrl_unchecked_sar_on_bigint_fails :
    let H0 : BiHeap := (biAlloc BiHeap.empty (I64_MAX + 100)).1
    let env0 : RegEnv := mapUpdate (mapUpdate RegEnv.empty 0 (some (.big 0))) 1 (some (.imm 1))
    stepStmt (.alu 2 .sar 0 1 .unchecked) H0 env0 = none ∧
    ¬ (stepStmt (.alu 2 .sar 0 1 .checked) H0 env0 = none) := by
  decide

/-- Negative Control 7: Eliding `s1_int_drop` when clearing a register holding a heap `BigInt`
    (`nonBi = false`) leaks the object (`rc = 1` with `liveRefCount = 0`), violating `RcBalanced`! -/
theorem neg_ctrl_elide_rc_drop_on_bigint_leaks_heap :
    let res := biAlloc BiHeap.empty (I64_MAX + 1)
    let envCleared : RegEnv := RegEnv.empty
    ¬ RcBalanced res.1 4 envCleared := by
  dsimp only
  intro hBal
  have h0 := hBal 0
  simp [biAlloc, BiHeap.empty, mapUpdate, liveRefCount_empty] at h0

/-- Negative Control 8: Stripping `IR_INT_CHECKED` on a wrapping `add` when consumed by signed
    `cmpLt` (which observes sign, NOT just `mod 2^64`) flips `(I64_MAX + 1) < 0` from `0` to `1`! -/
theorem neg_ctrl_mod64_unchecked_add_observed_by_cmpLt_unsound :
    ¬ (evalOpMach .cmpLt (machAdd I64_MAX 1) 0 =
       evalOpExact .cmpLt (evalOpExact .add I64_MAX 1) 0) := by
  decide


/-! ============================================================================
    Part 7: Executable Positive Witnesses & Zero-Trust `#guard_msgs` Axiom Audit
    ============================================================================ -/

/-- Positive Witness 1: Mixed block with `& 0xffffffff`, `& 63`, bounded `add`, `sar`,
    dead `rcDup`/`rcDrop` guards, AND an unbounded `mul` that overflows into a heap `BigInt`:
    `lowerBlock` lowers the bounded ops to `.unchecked`, elides the dead RC guards, retains
    `.checked` on the unbounded `mul`, and produces the exact same register values & heap! -/
theorem witness_mixed_bounded_and_bigint_fallback :
    let prog : List Stmt := [
      .constI64 0 (I64_MAX),           -- r0 = I64_MAX (unbounded for mul)
      .constI64 1 U32_MASK,            -- r1 = 0xffffffff
      .constI64 2 SHIFT63_MASK,        -- r2 = 63
      .alu 3 .bitAnd 0 1 .checked,     -- r3 = r0 & 0xffffffff  (lowered to unchecked!)
      .alu 4 .bitAnd 0 2 .checked,     -- r4 = r0 & 63          (lowered to unchecked!)
      .alu 5 .add 3 3 .checked,        -- r5 = r3 + r3          (lowered to unchecked!)
      .alu 6 .sar 5 4 .checked,        -- r6 = r5 >> r4         (lowered to unchecked!)
      .rcDup 6,                        -- elided!
      .rcDrop 6,                       -- elided!
      .alu 7 .mul 0 1 .checked         -- r7 = I64_MAX * 0xffffffff (retains BigInt fallback!)
    ]
    let lowered := lowerBlock AbsEnv.top prog
    let rBase := execBlock prog BiHeap.empty RegEnv.empty
    let rOpt  := execBlock lowered BiHeap.empty RegEnv.empty
    lowered = [
      .constI64 0 I64_MAX,
      .constI64 1 U32_MASK,
      .constI64 2 SHIFT63_MASK,
      .alu 3 .bitAnd 0 1 .unchecked,
      .alu 4 .bitAnd 0 2 .unchecked,
      .alu 5 .add 3 3 .unchecked,
      .alu 6 .sar 5 4 .unchecked,
      .alu 7 .mul 0 1 .checked
    ] ∧
    (rOpt.bind  fun p => (p.2 7).bind (valDenote p.1)) = some (I64_MAX * U32_MASK) ∧
    (rOpt.bind  fun p => (p.2 5).bind (valDenote p.1)) = some (2 * U32_MASK) ∧
    (rOpt.bind  fun p => (p.2 3).bind (valDenote p.1)) = some U32_MASK ∧
    (rOpt.bind  fun p => (p.2 4).bind (valDenote p.1)) = some SHIFT63_MASK ∧
    (∀ st, rBase = some st → rOpt = some st) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro st hBase
  exact lowerBlock_sound _ (fun _ _ hv => by simp [RegEnv.empty] at hv)
    (by simp [AllChecked]; exact ⟨fun _ _ _ _ _ _ _ _ _ h => h.symm,
      fun _ _ _ _ _ _ _ _ _ h => h.symm, fun _ _ _ _ _ _ _ _ _ h => h.symm,
      fun _ _ _ _ _ _ _ _ _ h => h.symm, fun _ _ _ _ _ _ _ _ _ h => h.symm⟩) hBase

/-- Positive Witness 2: x86-64 `shl d, 32; shr d, 32` lowering matches `& 0xffffffff` on
    negative, zero, and >32-bit inputs. -/
theorem witness_shl32_shr32_matches_u32_mask :
    machShl32Shr32 (-1) = U32_MASK ∧
    machShl32Shr32 0 = 0 ∧
    machShl32Shr32 ((2 ^ 40 : Nat) + 12345) = 12345 := by
  decide

/-- Positive Witness 3: Overflowing `Mod64Expr` chain `(((I64_MAX + 17) * 3) << 63) & 0xffffffff`
    evaluated via unchecked 64-bit ops matches exact arbitrary-precision BigInt evaluation. -/
theorem witness_mod64_overflowing_chain_masked :
    let ρ : VReg → Int := fun _ => I64_MAX
    let e : Mod64Expr := .shl63 (.mul (.add (.var 0) (.const 17)) (.const 3)) 63 (by omega)
    machBitAnd (evalMod64Unchecked ρ e) U32_MASK = intBitAnd (evalMod64Exact ρ e) U32_MASK ∧
    machBitAnd (evalMod64Unchecked ρ e) SHIFT63_MASK = intBitAnd (evalMod64Exact ρ e) SHIFT63_MASK ∧
    machBitAnd (evalMod64Unchecked ρ e) U32_MASK = 0 ∧
    machBitAnd (evalMod64Unchecked ρ e) SHIFT63_MASK = 0 := by
  refine ⟨mod64_chain_masked_exact _ _ U32_MASK (by unfold U32_MASK; omega) (by unfold U32_MASK I64_MAX; omega),
          mod64_chain_masked_exact _ _ SHIFT63_MASK (by unfold SHIFT63_MASK; omega) (by unfold SHIFT63_MASK I64_MAX; omega),
          by decide, by decide⟩

end ZedVerify.LowerBitmaskNoOverflowSound

/-! Zero-Trust Axiom Audit: every major theorem must depend ONLY on Lean core axioms
    (zero `sorryAx`, zero `Lean.ofReduceBool`, zero custom axioms). -/

/--
info: 'ZedVerify.LowerBitmaskNoOverflowSound.intBitAnd_mod64_invariant' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.LowerBitmaskNoOverflowSound.intBitAnd_mod64_invariant

/--
info: 'ZedVerify.LowerBitmaskNoOverflowSound.machShl32Shr32_eq_intBitAnd_u32Mask' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.LowerBitmaskNoOverflowSound.machShl32Shr32_eq_intBitAnd_u32Mask

/--
info: 'ZedVerify.LowerBitmaskNoOverflowSound.machShl_roundtrip_iff_inI64' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.LowerBitmaskNoOverflowSound.machShl_roundtrip_iff_inI64

/--
info: 'ZedVerify.LowerBitmaskNoOverflowSound.rcBalanced_alloc_fresh' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.LowerBitmaskNoOverflowSound.rcBalanced_alloc_fresh

/--
info: 'ZedVerify.LowerBitmaskNoOverflowSound.rcBalanced_drop_clear' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.LowerBitmaskNoOverflowSound.rcBalanced_drop_clear

/--
info: 'ZedVerify.LowerBitmaskNoOverflowSound.stepStmt_checked_exact_and_wf' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.LowerBitmaskNoOverflowSound.stepStmt_checked_exact_and_wf

/--
info: 'ZedVerify.LowerBitmaskNoOverflowSound.absEvalOp_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.LowerBitmaskNoOverflowSound.absEvalOp_sound

/--
info: 'ZedVerify.LowerBitmaskNoOverflowSound.lowerBlock_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.LowerBitmaskNoOverflowSound.lowerBlock_sound

/--
info: 'ZedVerify.LowerBitmaskNoOverflowSound.mod64_chain_masked_exact' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.LowerBitmaskNoOverflowSound.mod64_chain_masked_exact

/--
info: 'ZedVerify.LowerBitmaskNoOverflowSound.lower_bitmask_no_overflow_master_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.LowerBitmaskNoOverflowSound.lower_bitmask_no_overflow_master_sound

/--
info: 'ZedVerify.LowerBitmaskNoOverflowSound.neg_ctrl_u32_mul_u32_overflows_signed_i64' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.LowerBitmaskNoOverflowSound.neg_ctrl_u32_mul_u32_overflows_signed_i64

/--
info: 'ZedVerify.LowerBitmaskNoOverflowSound.neg_ctrl_elide_rc_drop_on_bigint_leaks_heap' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.LowerBitmaskNoOverflowSound.neg_ctrl_elide_rc_drop_on_bigint_leaks_heap
