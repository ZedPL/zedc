/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Signed & Unsigned Constant Division / Modulo Magic-Multiplier Strength Reduction
  (`zed/backend/x64_full/fast_rem_bounds.zed`,
   `zed/backend/x64_full/pipeline_opt_stages.zed`,
   `zed/selfhost/codegen/ssa_fast_div.zed`)
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/FastRemMagicMultiplierSound.lean

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  pure kernel-checked formal proofs under `lean --trust=0 -DwarningAsError=true`
  using only standard Lean `Init` (zero unproved holes, zero custom postulates,
  zero compiler trust escape hatches) covering:

    Part 1 — 64-Bit Machine Words (`Word64`), Bitwise Power-of-2, Branchless Abs & Signed Bias
      - Exact `FRB_K` architectural constants (`MAX_U31`, `MAX_P2`, `HALF_P2`, `SHIFT_BASE`, `I64_MIN`, `I64_MAX`, `U64_MOD`)
      - Complete equivalence `isPow2Bitmask_iff`: `d > 0 ∧ (d &&& (d - 1)) = 0 ↔ ∃ k, d = 2 ^ k`
      - Branchless signed absolute value (`sg = sar(x, 63)`, `ax = (x ^^^ sg) - sg`) & sign restoration
      - Exact behavior at `INT64_MIN` (`ax = 2^63 > MAX_U31`, forcing slow-path fallback)
      - Exact signed power-of-2 division & remainder with negative-dividend bias (`(x + bias) >>a k`)

    Part 2 — Unsigned Magic-Multiplier Constant Division & Modulo (Granlund-Montgomery Theory)
      - General `W`-bit unsigned magic-multiplier soundness (`unsigned_magic_div_sound`, `unsigned_magic_mod_sound`)
      - Constructive planner `computeUnsignedMagic` & universal validity proof for all non-power-of-2 `2 ≤ d < 2^W`
      - Overflow-free 65-bit `umulhi` + `add-shift` lowering (`execUnsignedAddShift64_sound`)
      - Bit-exact `Word64` hardware `umulhi64` execution matching `Word64.udiv` and `Word64.umod`

    Part 3 — Lemire Direct `fastmod` & `fastdiv` (2019) and `ssa_fast_div.zed`'s `compute_lemire_fastmod`
      - Exact formalization of `compute_lemire_fastmod(d, a_hi)` with overflow-free error guards
      - Universal soundness theorems: `lemire_fastmod_sound`, `lemire_fastdiv_sound`, `lemire_divisibility_iff`
      - 64-bit `Word64` 2-instruction `imul + umulhi` lowering equivalence

    Part 4 — Faithful Formalization of `fast_rem_bounds.zed` (`LemireDivPlan`, `x64_lemire_div_plan`)
      - Exact Lean mirror of `LemireDivPlan`, `x64_lemire_div_plan`, `x64_eval_lemire_div`, `x64_eval_lemire_mod`
      - Structural invariants: rejection of `d ∈ {0, -1}` and out-of-range divisors, exact shift/multiplier bounds
      - Non-overflow theorem: `ax * p.mult < 2^63` for all `0 ≤ ax ≤ 2^31 - 1` (signed `i64` `imul` never wraps!)
      - Exactness theorems: `x64_eval_lemire_div_eq_tdiv`, `x64_eval_lemire_mod_eq_tmod`, division-remainder identity

    Part 5 — Full-Range 64-Bit Signed Granlund-Montgomery Constant Division & Modulo (`i64`)
      - Full-range signed magic-multiplier specification `SignedMagicSpec64` (`m`, `s`, `addN`)
      - Hardware `smulhi64`, `sar64`, sign-bit extraction `(q >>>u 63)` fixup, and negative-divisor handling
      - Universal soundness across ALL `-2^63 ≤ x ≤ 2^63 - 1` (including `INT64_MIN`)

    Part 6 — Dynamic Power-of-2 Unsigned Remainder (`x64_emit_dyn_urem_pow2_guarded`) & Static Value Properties
      - Operational semantics of `x64_emit_dyn_urem_pow2_guarded` (trap on `d = 0`, fast mask on pow2, slow `div` fallback, `@cryptosafe` & register aliasing guards)
      - SSA value-property abstract interpretation (`x64_frb_value_props`: `is_bool`, `is_nonneg`, `is_u31`) & soundness proof
      - Single-compare unsigned bounds check folding (`x64_frb_match_bounds`) soundness proof

    Part 7 — CFG SSA IR Operational Semantics & End-to-End Lowering Preservation (`pipeline_opt_stages.zed`)
      - Faithful CFG IR (`FrbOp`, `FrbInstr`, `FrbBlock`, `FrbFunc`) with `#secret` and `@cryptosafe` annotations
      - Straight-line lowering (`frb_emit_divmod`: pow2-nonneg, pow2-signed-bias, u31-Lemire) soundness
      - Guarded 4-block Lemire fast/slow diamond (`frb_emit_diamond`: `pre → br_if (ax ≤u 2^31-1) → b_fast / b_slow → b_join`) soundness
      - End-to-end pass preservation (`x64_fast_rem_bounds_opt_ir`) & `@cryptosafe` / `#secret` non-interference

    Part 8 — Constructive Negative-Control Counterexample Theorems (`¬ ...`)
      - 10 distinct machine-checked counterexamples proving each precondition/guard is strictly necessary

    Part 9 — Concrete Divisor Instantiations & Kernel-Checked Executable Witnesses (`decide`)
      - Universal `u64` & `i64` theorems for concrete divisors `{3, 5, 7, 10, 12, 13, 100}`
      - Kernel-checked `decide` witnesses for planner, IR rewriter, diamond CFG, and bounds fold

    Part 10 — Zero-Trust Kernel Axiom Audit (`#guard_msgs` + `#print axioms`)

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/FastRemMagicMultiplierSound.lean
-/

namespace ZedVerify.FastRemMagicMultiplierSound

/-! ============================================================================
    Part 1: 64-Bit Machine Words, Bitwise Power-of-2, Branchless Abs & Signed Bias
    ============================================================================ -/

/-- Exact 64-bit two's-complement machine word. -/
abbrev Word64 := BitVec 64

/-- Architecture constants matching `FRB_K` in `zed/backend/x64_full/fast_rem_bounds.zed`. -/
def MAX_U31_NAT : Nat := 2147483647          -- 2^31 - 1
def MAX_P2_NAT : Nat := 4611686018427387904  -- 2^62
def HALF_P2_NAT : Nat := 2305843009213693952 -- 2^61
def SHIFT_BASE_NAT : Nat := 31
def U64_MOD_NAT : Nat := 2 ^ 64
def I64_SIGN_NAT : Nat := 2 ^ 63

def MAX_U31_INT : Int := 2147483647
def MAX_P2_INT : Int := 4611686018427387904
def HALF_P2_INT : Int := 2305843009213693952
def I64_MIN_INT : Int := -(2 ^ 63)
def I64_MAX_INT : Int := 2 ^ 63 - 1
def U64_MOD_INT : Int := 2 ^ 64

/-- Predicate stating that an integer lies in signed 64-bit two's-complement range `[-2^63, 2^63 - 1]`. -/
def InI64Range (x : Int) : Prop :=
  I64_MIN_INT ≤ x ∧ x ≤ I64_MAX_INT

/-- Predicate stating that a natural number is an exact power of two. -/
def IsPow2Nat (d : Nat) : Prop :=
  ∃ k : Nat, d = 2 ^ k

/-- Executable bitwise power-of-two test `d > 0 && (d &&& (d - 1)) == 0` matching `fast_rem_bounds.zed`. -/
def isPow2Bitmask (d : Nat) : Bool :=
  decide (d > 0) && decide ((d &&& (d - 1)) = 0)

theorem max_u31_eq : MAX_U31_NAT = 2 ^ 31 - 1 := by decide
theorem max_p2_eq : MAX_P2_NAT = 2 ^ 62 := by decide
theorem half_p2_eq : HALF_P2_NAT = 2 ^ 61 := by decide

/-- Helper: `2^k &&& (2^k - 1) = 0` for all `k : Nat`. -/
theorem two_pow_and_pred_eq_zero (k : Nat) : (2 ^ k) &&& (2 ^ k - 1) = 0 := by
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_self (2 ^ k)

/-- Helper: for any `n > 0`, if `n &&& (n - 1) = 0`, then `n` is a power of two. -/
theorem eq_two_pow_of_and_pred_eq_zero : ∀ n : Nat, n > 0 → n &&& (n - 1) = 0 → ∃ k, n = 2 ^ k := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hpos hand
    by_cases h1 : n = 1
    · exact ⟨0, by simp [h1]⟩
    · by_cases hodd : n % 2 = 1
      · have hgt1 : n ≥ 2 := by omega
        have hhalf_pos : n / 2 > 0 := by omega
        have hpred_div : (n - 1) / 2 = n / 2 := by omega
        have hbit : ((n &&& (n - 1)) / 2) = (n / 2) &&& ((n - 1) / 2) := by
          rw [← Nat.shiftRight_eq_div_pow _ 1, ← Nat.shiftRight_eq_div_pow _ 1,
              ← Nat.shiftRight_eq_div_pow _ 1]
          simp [Nat.shiftRight_and_distrib]
        rw [hand, hpred_div] at hbit
        simp only [Nat.zero_div, Nat.and_self] at hbit
        omega
      · have heven : n % 2 = 0 := by omega
        have hhalf_pos : n / 2 > 0 := by omega
        have hhalf_lt : n / 2 < n := Nat.div_lt_self hpos (by decide)
        have hpred_div : (n - 1) / 2 = n / 2 - 1 := by omega
        have hbit : ((n &&& (n - 1)) / 2) = (n / 2) &&& ((n - 1) / 2) := by
          rw [← Nat.shiftRight_eq_div_pow _ 1, ← Nat.shiftRight_eq_div_pow _ 1,
              ← Nat.shiftRight_eq_div_pow _ 1]
          simp [Nat.shiftRight_and_distrib]
        rw [hand, hpred_div] at hbit
        simp only [Nat.zero_div] at hbit
        have ⟨k, hk⟩ := ih (n / 2) hhalf_lt hhalf_pos hbit.symm
        refine ⟨k + 1, ?_⟩
        rw [Nat.pow_succ, Nat.mul_comm]
        omega

/-- Complete characterization of `isPow2Bitmask`: `d > 0 ∧ (d &&& (d - 1)) = 0 ↔ ∃ k, d = 2 ^ k`. -/
theorem isPow2Bitmask_iff (d : Nat) : isPow2Bitmask d = true ↔ IsPow2Nat d := by
  unfold isPow2Bitmask IsPow2Nat
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro ⟨hpos, hand⟩
    exact eq_two_pow_of_and_pred_eq_zero d hpos hand
  · rintro ⟨k, rfl⟩
    exact ⟨Nat.two_pow_pos k, two_pow_and_pred_eq_zero k⟩

/-- Unsigned bitwise AND with `2^k - 1` equals remainder modulo `2^k`. -/
theorem nat_and_pow2_sub_one_eq_mod (x k : Nat) : x &&& (2 ^ k - 1) = x % 2 ^ k :=
  Nat.and_two_pow_sub_one_eq_mod x k

/-- Unsigned logical right shift by `k` equals floor division by `2^k`. -/
theorem nat_ushr_eq_div_pow2 (x k : Nat) : x >>> k = x / 2 ^ k :=
  Nat.shiftRight_eq_div_pow x k

/-- `Word64` unsigned right shift equals division by `2^k` on `toNat`. -/
theorem word64_ushr_toNat (x : Word64) (k : Nat) : (x >>> k).toNat = x.toNat / 2 ^ k := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

/-- `Word64` unsigned mask by `2^k - 1` equals remainder modulo `2^k` for `k ≤ 64`. -/
theorem word64_and_pow2_sub_one_toNat (x : Word64) (k : Nat) (hk : k ≤ 64) :
    (x &&& BitVec.ofNat 64 (2 ^ k - 1)).toNat = x.toNat % 2 ^ k := by
  rw [BitVec.toNat_and, BitVec.toNat_ofNat]
  have hlt : 2 ^ k - 1 < 2 ^ 64 := by
    have hpow : 2 ^ k ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) hk
    have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
    omega
  rw [Nat.mod_eq_of_lt hlt, Nat.and_two_pow_sub_one_eq_mod]

/-- Exact relationship between `Word64.toInt` and `Word64.toNat`. -/
theorem word64_toInt_eq (x : Word64) :
    x.toInt = if x.toNat < 2 ^ 63 then (x.toNat : Int) else (x.toNat : Int) - (2 ^ 64 : Int) := by
  rw [BitVec.toInt_eq_toNat_cond]
  have h : 2 * x.toNat < 2 ^ 64 ↔ x.toNat < 2 ^ 63 := by omega
  by_cases hlt : x.toNat < 2 ^ 63
  · simp [hlt, h.mpr hlt]
  · have hnot : ¬ (2 * x.toNat < 2 ^ 64) := fun hc => hlt (h.mp hc)
    simp [hlt, hnot]

/-- Every `Word64` has its signed interpretation inside `InI64Range`. -/
theorem word64_toInt_in_range (x : Word64) : InI64Range x.toInt := by
  unfold InI64Range I64_MIN_INT I64_MAX_INT
  have hlt := x.isLt
  rw [word64_toInt_eq]
  split <;> omega

/-- Non-negativity of `Word64.toInt` iff `toNat < 2^63`. -/
theorem word64_nonneg_iff (x : Word64) : 0 ≤ x.toInt ↔ x.toNat < 2 ^ 63 := by
  have hlt := x.isLt
  rw [word64_toInt_eq]
  split <;> omega

/-- Negativity of `Word64.toInt` iff `2^63 ≤ toNat`. -/
theorem word64_neg_iff (x : Word64) : x.toInt < 0 ↔ 2 ^ 63 ≤ x.toNat := by
  have hlt := x.isLt
  rw [word64_toInt_eq]
  split <;> omega

/-- Arithmetic right shift by 63 produces `0` for non-negative `x` and all-ones (`-1`) for negative `x`. -/
theorem word64_sar_63 (x : Word64) :
    x.sshiftRight 63 = if 0 ≤ x.toInt then (0 : Word64) else BitVec.ofInt 64 (-1) := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_sshiftRight]
  have hrange := word64_toInt_in_range x
  unfold InI64Range I64_MIN_INT I64_MAX_INT at hrange
  rw [Int.shiftRight_eq_div_pow]
  by_cases hnn : 0 ≤ x.toInt
  · simp only [hnn, ↓reduceIte]
    have h0 : (0 : Word64).toInt = 0 := by decide
    rw [h0]
    exact Int.ediv_eq_zero_of_lt hnn (by omega)
  · simp only [hnn, ↓reduceIte]
    have hm1 : (BitVec.ofInt 64 (-1)).toInt = -1 := by decide
    rw [hm1]
    have hlt0 : x.toInt < 0 := by omega
    have hge : -(2 ^ 63 : Int) ≤ x.toInt := hrange.1
    omega

/-- Branchless signed absolute value matching `frb_emit_diamond` (`sg = sar(x, 63); ax = (x ^^^ sg) - sg`). -/
def branchlessAbs64 (x : Word64) : Word64 :=
  let sg := x.sshiftRight 63
  (x ^^^ sg) - sg

/-- Branchless sign restoration matching `frb_emit_diamond` (`q0 = (qa ^^^ sg) - sg`). -/
def branchlessApplySign64 (qa sg : Word64) : Word64 :=
  (qa ^^^ sg) - sg

/-- XOR with `allOnes` (`-1`) equals bitwise complement `~~~x`, and `(~~~x) - (-1) = -x`. -/
theorem word64_xor_neg_one_sub_neg_one (x : Word64) :
    (x ^^^ BitVec.ofInt 64 (-1)) - BitVec.ofInt 64 (-1) = -x := by
  have hall : BitVec.ofInt 64 (-1) = BitVec.allOnes 64 := by decide
  rw [hall]
  have h1 : x ^^^ BitVec.allOnes 64 = ~~~x := BitVec.xor_allOnes
  rw [h1]
  have h2 : BitVec.allOnes 64 = (-1 : Word64) := by decide
  rw [h2, BitVec.sub_eq_add_neg, BitVec.neg_neg]
  exact (BitVec.neg_eq_not_add x).symm

/-- For non-negative `x : Word64`, `branchlessAbs64 x = x`. -/
theorem branchlessAbs64_nonneg (x : Word64) (hnn : 0 ≤ x.toInt) :
    branchlessAbs64 x = x := by
  unfold branchlessAbs64
  rw [word64_sar_63]
  simp [hnn]

/-- For negative `x : Word64`, `branchlessAbs64 x = -x`. -/
theorem branchlessAbs64_neg (x : Word64) (hneg : x.toInt < 0) :
    branchlessAbs64 x = -x := by
  unfold branchlessAbs64
  have hnot : ¬ (0 ≤ x.toInt) := by omega
  rw [word64_sar_63]
  simp only [hnot, ↓reduceIte]
  exact word64_xor_neg_one_sub_neg_one x

/-- Exact unsigned value of `branchlessAbs64 x` for ALL `x : Word64` (including `INT64_MIN`!). -/
theorem branchlessAbs64_toNat (x : Word64) :
    (branchlessAbs64 x).toNat = x.toInt.natAbs := by
  have hlt := x.isLt
  by_cases hnn : 0 ≤ x.toInt
  · rw [branchlessAbs64_nonneg x hnn]
    rw [word64_nonneg_iff] at hnn
    rw [word64_toInt_eq]
    simp only [hnn, ↓reduceIte]
    exact (Int.natAbs_natCast x.toNat).symm
  · have hneg : x.toInt < 0 := by omega
    rw [branchlessAbs64_neg x hneg]
    rw [word64_neg_iff] at hneg
    have hnot : ¬ (x.toNat < 2 ^ 63) := by omega
    rw [word64_toInt_eq]
    simp only [hnot, ↓reduceIte]
    rw [BitVec.toNat_neg]
    have hpos : x.toNat > 0 := by omega
    have hmod : (2 ^ 64 - x.toNat) % 2 ^ 64 = 2 ^ 64 - x.toNat := Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    omega

/-- Crucially, the unsigned `≤u MAX_U31` guard in `frb_emit_diamond` holds iff `x.toInt.natAbs ≤ 2^31 - 1`,
    automatically routing `INT64_MIN` (`natAbs = 2^63`) to the slow path! -/
theorem branchlessAbs64_ule_max_u31_iff (x : Word64) :
    (branchlessAbs64 x).ule (BitVec.ofNat 64 MAX_U31_NAT) = true ↔ x.toInt.natAbs ≤ MAX_U31_NAT := by
  rw [BitVec.ule_eq_decide, decide_eq_true_eq, branchlessAbs64_toNat, BitVec.toNat_ofNat]
  have hlt : MAX_U31_NAT < 2 ^ 64 := by decide
  rw [Nat.mod_eq_of_lt hlt]

/-- Branchless sign restoration yields `+qa` when `x ≥ 0` and `-qa` when `x < 0`. -/
theorem branchlessApplySign64_toInt (x : Word64) (qa : Nat) (hqa : qa ≤ MAX_U31_NAT) :
    (branchlessApplySign64 (BitVec.ofNat 64 qa) (x.sshiftRight 63)).toInt =
      if 0 ≤ x.toInt then (qa : Int) else -(qa : Int) := by
  unfold branchlessApplySign64
  rw [word64_sar_63]
  have hqa_lt63 : qa < 2 ^ 63 := by unfold MAX_U31_NAT at hqa; omega
  have hqa_lt64 : qa < 2 ^ 64 := by omega
  by_cases hnn : 0 ≤ x.toInt
  · simp only [hnn, ↓reduceIte]
    have hx0 : (BitVec.ofNat 64 qa ^^^ (0 : Word64)) - (0 : Word64) = BitVec.ofNat 64 qa := by
      simp
    rw [hx0, word64_toInt_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hqa_lt64]
    simp only [hqa_lt63, ↓reduceIte]
  · simp only [hnn, ↓reduceIte]
    rw [word64_xor_neg_one_sub_neg_one]
    by_cases hq0 : qa = 0
    · subst hq0; decide
    · rw [word64_toInt_eq, BitVec.toNat_neg, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hqa_lt64]
      have hsub_lt : 2 ^ 64 - qa < 2 ^ 64 := by omega
      rw [Nat.mod_eq_of_lt hsub_lt]
      have hge63 : ¬ (2 ^ 64 - qa < 2 ^ 63) := by omega
      simp only [hge63, ↓reduceIte]
      omega

/-- Exact truncating division identity for signed integers: `tdiv x d * d + tmod x d = x`. -/
theorem int_tdiv_mul_add_tmod (x d : Int) : Int.tdiv x d * d + Int.tmod x d = x := by
  cases x with
  | ofNat m =>
    cases d with
    | ofNat n =>
      change ((m / n : Nat) : Int) * (n : Int) + ((m % n : Nat) : Int) = (m : Int)
      have h : m / n * n + m % n = m := by rw [Nat.mul_comm]; exact Nat.div_add_mod m n
      rw [← Int.natCast_mul, ← Int.natCast_add, h]
    | negSucc n =>
      change (-((m / (n + 1) : Nat) : Int)) * (-((n + 1 : Nat) : Int)) + ((m % (n + 1) : Nat) : Int) = (m : Int)
      have h : m / (n + 1) * (n + 1) + m % (n + 1) = m := by rw [Nat.mul_comm]; exact Nat.div_add_mod m (n + 1)
      rw [Int.neg_mul_neg, ← Int.natCast_mul, ← Int.natCast_add, h]
  | negSucc m =>
    cases d with
    | ofNat n =>
      change (-(((m + 1) / n : Nat) : Int)) * (n : Int) + (-(((m + 1) % n : Nat) : Int)) = -((m + 1 : Nat) : Int)
      have h : (m + 1) / n * n + (m + 1) % n = m + 1 := by rw [Nat.mul_comm]; exact Nat.div_add_mod (m + 1) n
      rw [Int.neg_mul, ← Int.natCast_mul, ← Int.neg_add, ← Int.natCast_add, h]
    | negSucc n =>
      change (((m + 1) / (n + 1) : Nat) : Int) * (-((n + 1 : Nat) : Int)) + (-(((m + 1) % (n + 1) : Nat) : Int)) = -((m + 1 : Nat) : Int)
      have h : (m + 1) / (n + 1) * (n + 1) + (m + 1) % (n + 1) = m + 1 := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod (m + 1) (n + 1)
      rw [Int.mul_neg, ← Int.natCast_mul, ← Int.neg_add, ← Int.natCast_add, h]

/-- Magnitude bound on truncating remainder: `|Int.tmod x d| < |d|` for `d ≠ 0`. -/
theorem int_natAbs_tmod_lt (x d : Int) (hd : d ≠ 0) : (Int.tmod x d).natAbs < d.natAbs := by
  cases x with
  | ofNat m =>
    cases d with
    | ofNat n =>
      have hn : 0 < n := by cases n with | zero => exact absurd rfl hd | succ k => exact Nat.succ_pos k
      exact Nat.mod_lt m hn
    | negSucc n =>
      exact Nat.mod_lt m (Nat.succ_pos n)
  | negSucc m =>
    cases d with
    | ofNat n =>
      have hn : 0 < n := by cases n with | zero => exact absurd rfl hd | succ k => exact Nat.succ_pos k
      change (Int.negOfNat ((m + 1) % n)).natAbs < n
      rw [Int.natAbs_negOfNat]
      exact Nat.mod_lt (m + 1) hn
    | negSucc n =>
      change (Int.negOfNat ((m + 1) % (n + 1))).natAbs < n + 1
      rw [Int.natAbs_negOfNat]
      exact Nat.mod_lt (m + 1) (Nat.succ_pos n)

/-- Relationship between `Int.tdiv` and `Nat.div` via `natAbs` and sign. -/
theorem int_tdiv_eq_sign_natAbs (x d : Int) :
    Int.tdiv x d =
      if (decide (x < 0) != decide (d < 0)) then -((x.natAbs / d.natAbs : Nat) : Int)
      else ((x.natAbs / d.natAbs : Nat) : Int) := by
  cases x with
  | ofNat m =>
    cases d with
    | ofNat n =>
      simp only [Int.tdiv]
      have h1 : ¬ ((m : Int) < 0) := by omega
      have h2 : ¬ ((n : Int) < 0) := by omega
      simp [h1, h2]
    | negSucc n =>
      simp only [Int.tdiv, Int.natAbs_negSucc]
      have h1 : ¬ ((m : Int) < 0) := by omega
      have h2 : Int.negSucc n < 0 := Int.negSucc_lt_zero n
      simp [h1, h2]
  | negSucc m =>
    cases d with
    | ofNat n =>
      simp only [Int.tdiv, Int.natAbs_negSucc]
      have h1 : Int.negSucc m < 0 := Int.negSucc_lt_zero m
      have h2 : ¬ ((n : Int) < 0) := by omega
      simp [h1, h2]
    | negSucc n =>
      simp only [Int.tdiv, Int.natAbs_negSucc]
      have h1 : Int.negSucc m < 0 := Int.negSucc_lt_zero m
      have h2 : Int.negSucc n < 0 := Int.negSucc_lt_zero n
      simp [h1, h2]

/-- Relationship between `Int.tmod` and `Int.tdiv`: `Int.tmod x d = x - Int.tdiv x d * d`. -/
theorem int_tmod_eq_sub_tdiv_mul (x d : Int) :
    Int.tmod x d = x - Int.tdiv x d * d := by
  have h := int_tdiv_mul_add_tmod x d
  omega

/-- Signed power-of-2 truncating division with negative-dividend bias (matching `frb_emit_divmod`):
    `sg = sar(x, 63)`, `bi = shr(sg, 64 - k)`, `adj = x + bi`, `q = sar(adj, k)`. -/
def signedPow2BiasDiv64 (x : Word64) (k : Nat) : Word64 :=
  let sg := x.sshiftRight 63
  let bi := sg >>> (64 - k)
  let adj := x + bi
  adj.sshiftRight k

/-- Signed power-of-2 truncating remainder with negative-dividend bias (matching `frb_emit_divmod`):
    `rem = x - (adj &&& (-2^k))`. -/
def signedPow2BiasRem64 (x : Word64) (k : Nat) : Word64 :=
  let sg := x.sshiftRight 63
  let bi := sg >>> (64 - k)
  let adj := x + bi
  let mask := BitVec.ofInt 64 (-((2 ^ k : Nat) : Int))
  x - (adj &&& mask)

/-- Helper: `(BitVec.ofInt 64 (-1) >>> (64 - k)).toNat = 2 ^ k - 1` for `1 ≤ k ≤ 62`. -/
theorem neg_one_ushr_bias_toNat (k : Nat) (hk1 : 1 ≤ k) (hk2 : k ≤ 62) :
    ((BitVec.ofInt 64 (-1)) >>> (64 - k)).toNat = 2 ^ k - 1 := by
  rw [word64_ushr_toNat]
  have hm1 : (BitVec.ofInt 64 (-1)).toNat = 2 ^ 64 - 1 := by decide
  rw [hm1]
  have hsplit : 2 ^ 64 = 2 ^ (64 - k) * 2 ^ k := by
    rw [← Nat.pow_add]; congr 1; omega
  have hpos : 0 < 2 ^ (64 - k) := Nat.two_pow_pos (64 - k)
  have hkp : 0 < 2 ^ k := Nat.two_pow_pos k
  have hrew : 2 ^ 64 - 1 = 2 ^ (64 - k) * (2 ^ k - 1) + (2 ^ (64 - k) - 1) := by
    rw [hsplit]
    have hmul : 2 ^ (64 - k) * (2 ^ k - 1) + 2 ^ (64 - k) = 2 ^ (64 - k) * 2 ^ k := by
      rw [Nat.mul_sub, Nat.mul_one, Nat.sub_add_cancel (Nat.le_mul_of_pos_right _ hkp)]
    omega
  rw [hrew, Nat.mul_add_div hpos]
  have hrem : (2 ^ (64 - k) - 1) / 2 ^ (64 - k) = 0 := Nat.div_eq_of_lt (by omega)
  omega

/-- Helper: floor division of biased negative integer equals truncating division by `2^k`. -/
theorem int_ediv_add_bias_eq_tdiv_pow2 (x : Int) (k : Nat) (hx : x < 0) :
    (x + ((2 ^ k - 1 : Nat) : Int)) / ((2 ^ k : Nat) : Int) = Int.tdiv x ((2 ^ k : Nat) : Int) := by
  have hpk : 0 < 2 ^ k := Nat.two_pow_pos k
  cases x with
  | ofNat m =>
    have : ¬ ((m : Int) < 0) := by omega
    exact absurd hx this
  | negSucc m =>
    have htd : Int.tdiv (Int.negSucc m) ((2 ^ k : Nat) : Int) = -(((m + 1) / 2 ^ k : Nat) : Int) := by
      rfl
    rw [htd]
    let q := (m + 1) / 2 ^ k
    let r := (m + 1) % 2 ^ k
    have hdm : m + 1 = q * 2 ^ k + r := by
      have := Nat.div_add_mod (m + 1) (2 ^ k)
      rw [Nat.mul_comm] at this
      exact this.symm
    have hr_lt : r < 2 ^ k := Nat.mod_lt (m + 1) hpk
    have hval : (Int.negSucc m + ((2 ^ k - 1 : Nat) : Int)) =
        ((2 ^ k : Nat) : Int) * (-(q : Int)) + ((2 ^ k - 1 - r : Nat) : Int) := by
      have hns : Int.negSucc m = -((m + 1 : Nat) : Int) := rfl
      have hmq : ((2 ^ k : Nat) : Int) * (-(q : Int)) = -(((q * 2 ^ k : Nat) : Int)) := by
        rw [Int.mul_neg, Int.mul_comm]; rfl
      rw [hns, hmq]
      omega
    rw [hval, Int.mul_add_ediv_left _ _ (by omega : ((2 ^ k : Nat) : Int) ≠ 0)]
    have hrem0 : ((2 ^ k - 1 - r : Nat) : Int) / ((2 ^ k : Nat) : Int) = 0 :=
      Int.ediv_eq_zero_of_lt (by omega) (by omega)
    omega

/-- Exact soundness of `signedPow2BiasDiv64` for ALL `Word64` `x` (including `INT64_MIN`!) and `1 ≤ k ≤ 62`. -/
theorem signedPow2BiasDiv64_sound (x : Word64) (k : Nat) (hk1 : 1 ≤ k) (hk2 : k ≤ 62) :
    (signedPow2BiasDiv64 x k).toInt = Int.tdiv x.toInt ((2 ^ k : Nat) : Int) := by
  unfold signedPow2BiasDiv64
  rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow, word64_sar_63]
  have hrange := word64_toInt_in_range x
  unfold InI64Range I64_MIN_INT I64_MAX_INT at hrange
  by_cases hnn : 0 ≤ x.toInt
  · simp only [hnn, ↓reduceIte]
    have hadd0 : x + ((0 : Word64) >>> (64 - k)) = x := by simp
    rw [hadd0]
    exact (Int.tdiv_eq_ediv_of_nonneg hnn).symm
  · simp only [hnn, ↓reduceIte]
    have hneg : x.toInt < 0 := by omega
    have hbi_nat : ((BitVec.ofInt 64 (-1)) >>> (64 - k)).toNat = 2 ^ k - 1 :=
      neg_one_ushr_bias_toNat k hk1 hk2
    have hpow_le : 2 ^ k ≤ 2 ^ 62 := Nat.pow_le_pow_right (by decide) hk2
    have hbi_lt : 2 ^ k - 1 < 2 ^ 62 := by omega
    have hadj_int : (x + (BitVec.ofInt 64 (-1) >>> (64 - k))).toInt = x.toInt + ((2 ^ k - 1 : Nat) : Int) := by
      have hx_ge : 2 ^ 63 ≤ x.toNat := (word64_neg_iff x).mp hneg
      have hx_lt := x.isLt
      rw [word64_toInt_eq, BitVec.toNat_add, hbi_nat]
      by_cases hwrap : x.toNat + (2 ^ k - 1) < 2 ^ 64
      · rw [Nat.mod_eq_of_lt hwrap]
        have hnot63 : ¬ (x.toNat + (2 ^ k - 1) < 2 ^ 63) := by omega
        have hnot63x : ¬ (x.toNat < 2 ^ 63) := by omega
        simp only [hnot63, ↓reduceIte]
        rw [word64_toInt_eq]
        simp only [hnot63x, ↓reduceIte]
        omega
      · have hmod : (x.toNat + (2 ^ k - 1)) % 2 ^ 64 = x.toNat + (2 ^ k - 1) - 2 ^ 64 := by
          have hlt2 : x.toNat + (2 ^ k - 1) < 2 ^ 64 + 2 ^ 64 := by omega
          omega
        rw [hmod]
        have hlt63 : x.toNat + (2 ^ k - 1) - 2 ^ 64 < 2 ^ 63 := by omega
        have hnot63x : ¬ (x.toNat < 2 ^ 63) := by omega
        simp only [hlt63, ↓reduceIte]
        rw [word64_toInt_eq]
        simp only [hnot63x, ↓reduceIte]
        omega
    rw [hadj_int]
    exact int_ediv_add_bias_eq_tdiv_pow2 x.toInt k hneg

/-- Helper: `(a &&& BitVec.ofInt 64 (-2^k)).toInt = (a.toInt / 2^k) * 2^k` for `1 ≤ k ≤ 62`. -/
theorem word64_and_neg_pow2_toInt (a : Word64) (k : Nat) (hk1 : 1 ≤ k) (hk2 : k ≤ 62) :
    (a &&& BitVec.ofInt 64 (-((2 ^ k : Nat) : Int))).toInt =
      (a.toInt / ((2 ^ k : Nat) : Int)) * ((2 ^ k : Nat) : Int) := by
  have hmask_nat : (BitVec.ofInt 64 (-((2 ^ k : Nat) : Int))).toNat = 2 ^ 64 - 2 ^ k := by
    rw [BitVec.toNat_ofInt]
    have hpow_lt : 2 ^ k < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
    have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
    have hmod : (-((2 ^ k : Nat) : Int)) % ((2 ^ 64 : Nat) : Int) = ((2 ^ 64 - 2 ^ k : Nat) : Int) := by
      have h1 : -((2 ^ k : Nat) : Int) = ((2 ^ 64 : Nat) : Int) * (-1) + ((2 ^ 64 - 2 ^ k : Nat) : Int) := by
        omega
      rw [h1, Int.mul_add_emod_self_left]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    rw [hmod]
    rfl
  have hand_nat : (a &&& BitVec.ofInt 64 (-((2 ^ k : Nat) : Int))).toNat = (a.toNat / 2 ^ k) * 2 ^ k := by
    rw [BitVec.toNat_and, hmask_nat]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    have hlt := a.isLt
    have hmul_shl : (a.toNat / 2 ^ k) * 2 ^ k = (a.toNat >>> k) <<< k := by
      rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    rw [hmul_shl, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
    by_cases hi : i < k
    · have hge : ¬ (k ≤ i) := by omega
      simp only [hge, decide_false, Bool.false_and]
      have hbit0 : (2 ^ 64 - 2 ^ k).testBit i = false := by
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have hpow_div : (2 ^ 64 - 2 ^ k) / 2 ^ i % 2 = 0 := by
          have hsplit : 2 ^ k = 2 ^ (k - i) * 2 ^ i := by rw [← Nat.pow_add]; congr 1; omega
          have hsplit2 : 2 ^ 64 = 2 ^ (64 - i) * 2 ^ i := by rw [← Nat.pow_add]; congr 1; omega
          have hsub : 2 ^ 64 - 2 ^ k = (2 ^ (64 - i) - 2 ^ (k - i)) * 2 ^ i := by
            rw [hsplit, hsplit2, Nat.sub_mul]
          rw [hsub, Nat.mul_div_cancel _ (Nat.two_pow_pos i)]
          have he1 : 2 ^ (64 - i) % 2 = 0 := by
            have : 2 ^ (64 - i) = 2 * 2 ^ (64 - i - 1) := by rw [← Nat.pow_succ']; congr 1; omega
            omega
          have he2 : 2 ^ (k - i) % 2 = 0 := by
            have : 2 ^ (k - i) = 2 * 2 ^ (k - i - 1) := by rw [← Nat.pow_succ']; congr 1; omega
            omega
          have hle : 2 ^ (k - i) ≤ 2 ^ (64 - i) := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        simp [hpow_div]
      simp [hbit0]
    · have hge : k ≤ i := by omega
      have hsub_add : k + (i - k) = i := by omega
      simp only [hge, decide_true, Bool.true_and, hsub_add]
      by_cases hi64 : i < 64
      · have hbit1 : (2 ^ 64 - 2 ^ k).testBit i = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
          have hsplit1 : 2 ^ 64 = 2 ^ i * 2 ^ (64 - i) := by rw [← Nat.pow_add]; congr 1; omega
          have hpow_le : 2 ^ k ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hge
          have hpi : 0 < 2 ^ i := Nat.two_pow_pos i
          have hquot : (2 ^ 64 - 2 ^ k) / 2 ^ i = 2 ^ (64 - i) - 1 := by
            have hrew : 2 ^ 64 - 2 ^ k = 2 ^ i * (2 ^ (64 - i) - 1) + (2 ^ i - 2 ^ k) := by
              rw [Nat.mul_sub, Nat.mul_one, ← hsplit1]
              have hge_i : 2 ^ i ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
              omega
            rw [hrew, Nat.mul_add_div hpi]
            have hrem0 : (2 ^ i - 2 ^ k) / 2 ^ i = 0 := Nat.div_eq_of_lt (by omega)
            omega
          rw [hquot]
          have he : 2 ^ (64 - i) = 2 * 2 ^ (64 - i - 1) := by rw [← Nat.pow_succ']; congr 1; omega
          have hpos2 : 0 < 2 ^ (64 - i - 1) := Nat.two_pow_pos _
          omega
        simp [hbit1]
      · have ha0 : a.toNat.testBit i = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega)))
        simp [ha0]
  have hpk_pos : 0 < 2 ^ k := Nat.two_pow_pos k
  have h263_div : 2 ^ 63 = 2 ^ (63 - k) * 2 ^ k := by rw [← Nat.pow_add]; congr 1; omega
  rw [word64_toInt_eq, hand_nat, word64_toInt_eq]
  by_cases hlt63 : a.toNat < 2 ^ 63
  · have hmul_lt63 : (a.toNat / 2 ^ k) * 2 ^ k < 2 ^ 63 := by
      have : (a.toNat / 2 ^ k) * 2 ^ k ≤ a.toNat := Nat.div_mul_le_self a.toNat (2 ^ k)
      omega
    simp only [hmul_lt63, hlt63, ↓reduceIte]
    rfl
  · have hmul_ge63 : ¬ ((a.toNat / 2 ^ k) * 2 ^ k < 2 ^ 63) := by
      have hge : 2 ^ (63 - k) ≤ a.toNat / 2 ^ k := by
        rw [Nat.le_div_iff_mul_le hpk_pos, ← h263_div]; omega
      have hmul : 2 ^ (63 - k) * 2 ^ k ≤ (a.toNat / 2 ^ k) * 2 ^ k := Nat.mul_le_mul_right _ hge
      omega
    simp only [hmul_ge63, hlt63, ↓reduceIte]
    have h64_nat : 2 ^ 64 = 2 ^ k * 2 ^ (64 - k) := by rw [← Nat.pow_add]; congr 1; omega
    have h64_int : (2 ^ 64 : Int) = ((2 ^ k : Nat) : Int) * ((2 ^ (64 - k) : Nat) : Int) := by
      have : ((2 ^ 64 : Nat) : Int) = ((2 ^ k * 2 ^ (64 - k) : Nat) : Int) := by rw [← h64_nat]
      simpa [Int.natCast_mul] using this
    have hdiv_sub : ((a.toNat : Int) - (2 ^ 64 : Int)) / ((2 ^ k : Nat) : Int) =
        ((a.toNat / 2 ^ k : Nat) : Int) - ((2 ^ (64 - k) : Nat) : Int) := by
      have hdm : a.toNat = 2 ^ k * (a.toNat / 2 ^ k) + a.toNat % 2 ^ k :=
        (Nat.div_add_mod a.toNat (2 ^ k)).symm
      have hdm_i : (a.toNat : Int) = ((2 ^ k : Nat) : Int) * ((a.toNat / 2 ^ k : Nat) : Int) +
          ((a.toNat % 2 ^ k : Nat) : Int) := by
        have := congrArg (fun z : Nat => (z : Int)) hdm
        simpa [Int.natCast_add, Int.natCast_mul] using this
      have hrew : (a.toNat : Int) - (2 ^ 64 : Int) =
          ((2 ^ k : Nat) : Int) * (((a.toNat / 2 ^ k : Nat) : Int) - ((2 ^ (64 - k) : Nat) : Int)) +
            ((a.toNat % 2 ^ k : Nat) : Int) := by
        rw [hdm_i, h64_int, Int.mul_sub]
        omega
      rw [hrew, Int.mul_add_ediv_left _ _ (by omega : ((2 ^ k : Nat) : Int) ≠ 0)]
      have hrem_lt : a.toNat % 2 ^ k < 2 ^ k := Nat.mod_lt a.toNat hpk_pos
      have hrem0 : ((a.toNat % 2 ^ k : Nat) : Int) / ((2 ^ k : Nat) : Int) = 0 :=
        Int.ediv_eq_zero_of_lt (by omega) (by omega)
      omega
    rw [hdiv_sub, Int.sub_mul]
    have hmul_comm_64 : ((2 ^ (64 - k) : Nat) : Int) * ((2 ^ k : Nat) : Int) = (2 ^ 64 : Int) := by
      rw [Int.mul_comm, ← h64_int]
    rw [hmul_comm_64]
    rfl

/-- Exact soundness of `signedPow2BiasRem64` for ALL `Word64` `x` (including `INT64_MIN`!) and `1 ≤ k ≤ 62`. -/
theorem signedPow2BiasRem64_sound (x : Word64) (k : Nat) (hk1 : 1 ≤ k) (hk2 : k ≤ 62) :
    (signedPow2BiasRem64 x k).toInt = Int.tmod x.toInt ((2 ^ k : Nat) : Int) := by
  have hdiv := signedPow2BiasDiv64_sound x k hk1 hk2
  unfold signedPow2BiasDiv64 at hdiv
  rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow] at hdiv
  unfold signedPow2BiasRem64
  dsimp only
  let adj := x + (x.sshiftRight 63 >>> (64 - k))
  let m := adj &&& BitVec.ofInt 64 (-((2 ^ k : Nat) : Int))
  have hm_int : m.toInt = Int.tdiv x.toInt ((2 ^ k : Nat) : Int) * ((2 ^ k : Nat) : Int) := by
    change (adj &&& BitVec.ofInt 64 (-((2 ^ k : Nat) : Int))).toInt = _
    rw [word64_and_neg_pow2_toInt adj k hk1 hk2]
    exact congrArg (· * ((2 ^ k : Nat) : Int)) hdiv
  have hmod_eq : Int.tmod x.toInt ((2 ^ k : Nat) : Int) =
      x.toInt - Int.tdiv x.toInt ((2 ^ k : Nat) : Int) * ((2 ^ k : Nat) : Int) :=
    int_tmod_eq_sub_tdiv_mul x.toInt ((2 ^ k : Nat) : Int)
  have hrem_bounds : -(2 ^ 63 : Int) ≤ x.toInt - m.toInt ∧ x.toInt - m.toInt < (2 ^ 63 : Int) := by
    rw [hm_int, ← hmod_eq]
    have hpow_le : 2 ^ k ≤ 2 ^ 62 := Nat.pow_le_pow_right (by decide) hk2
    have hpk_pos : 0 < 2 ^ k := Nat.two_pow_pos k
    have hlt_abs : (Int.tmod x.toInt ((2 ^ k : Nat) : Int)).natAbs < 2 ^ k := by
      have h := int_natAbs_tmod_lt x.toInt ((2 ^ k : Nat) : Int) (by omega)
      simpa using h
    omega
  have hsub_toInt : (x - m).toInt = x.toInt - m.toInt := by
    have hxlt := x.isLt
    have hmlt := m.isLt
    rw [word64_toInt_eq, BitVec.toNat_sub]
    rw [word64_toInt_eq, word64_toInt_eq] at hrem_bounds ⊢
    split at hrem_bounds <;> split at hrem_bounds
    · by_cases hge : m.toNat ≤ x.toNat
      · have hmod : (2 ^ 64 - m.toNat + x.toNat) % 2 ^ 64 = x.toNat - m.toNat := by omega
        rw [hmod]; simp only [show x.toNat - m.toNat < 2 ^ 63 by omega, ↓reduceIte]; omega
      · have hmod : (2 ^ 64 - m.toNat + x.toNat) % 2 ^ 64 = 2 ^ 64 - m.toNat + x.toNat := by omega
        rw [hmod]; simp only [show ¬ (2 ^ 64 - m.toNat + x.toNat < 2 ^ 63) by omega, ↓reduceIte]; omega
    · have hmod : (2 ^ 64 - m.toNat + x.toNat) % 2 ^ 64 = 2 ^ 64 - m.toNat + x.toNat := by omega
      rw [hmod]; simp only [show 2 ^ 64 - m.toNat + x.toNat < 2 ^ 63 by omega, ↓reduceIte]; omega
    · have hmod : (2 ^ 64 - m.toNat + x.toNat) % 2 ^ 64 = x.toNat - m.toNat := by omega
      rw [hmod]; simp only [show ¬ (x.toNat - m.toNat < 2 ^ 63) by omega, ↓reduceIte]; omega
    · by_cases hge : m.toNat ≤ x.toNat
      · have hmod : (2 ^ 64 - m.toNat + x.toNat) % 2 ^ 64 = x.toNat - m.toNat := by omega
        rw [hmod]; simp only [show x.toNat - m.toNat < 2 ^ 63 by omega, ↓reduceIte]; omega
      · have hmod : (2 ^ 64 - m.toNat + x.toNat) % 2 ^ 64 = 2 ^ 64 - m.toNat + x.toNat := by omega
        rw [hmod]; simp only [show ¬ (2 ^ 64 - m.toNat + x.toNat < 2 ^ 63) by omega, ↓reduceIte]; omega
  change (x - m).toInt = _
  rw [hsub_toInt, hm_int, ← hmod_eq]

/-! ============================================================================
    Part 2: Unsigned Magic-Multiplier Division & Modulo (Granlund-Montgomery)
    ============================================================================ -/

/-- General `W`-bit unsigned Granlund-Montgomery magic-multiplier validity specification. -/
structure UnsignedMagicSpec (W d m s : Nat) : Prop where
  hd_pos : 1 ≤ d
  hlower : 2 ^ (W + s) ≤ m * d
  hupper : (m * d - 2 ^ (W + s)) * (2 ^ W - 1) < 2 ^ (W + s)

/-- Core unsigned Granlund-Montgomery theorem: for ALL `n < 2^W`, `(n * m) / 2^(W + s) = n / d`. -/
theorem unsigned_magic_div_sound {W d m s : Nat} (hspec : UnsignedMagicSpec W d m s)
    (n : Nat) (hn : n < 2 ^ W) :
    (n * m) / 2 ^ (W + s) = n / d := by
  have hd_pos : 0 < d := hspec.hd_pos
  let q := n / d
  let r := n % d
  have hnr : n = q * d + r := by
    have := Nat.div_add_mod n d
    rw [Nat.mul_comm] at this
    exact this.symm
  have hr_lt : r < d := Nat.mod_lt n hd_pos
  have hle_max : n ≤ 2 ^ W - 1 := by omega
  have hlo : q * 2 ^ (W + s) ≤ n * m := by
    calc q * 2 ^ (W + s)
        ≤ q * (m * d) := Nat.mul_le_mul_left q hspec.hlower
      _ = (q * d) * m := by rw [Nat.mul_comm m d, Nat.mul_assoc]
      _ ≤ n * m := Nat.mul_le_mul_right m (by omega)
  have hhi : n * m < (q + 1) * 2 ^ (W + s) := by
    let e := m * d - 2 ^ (W + s)
    have hmd : m * d = 2 ^ (W + s) + e := (Nat.add_sub_of_le hspec.hlower).symm
    have hne : n * e < 2 ^ (W + s) := by
      have hup : (2 ^ W - 1) * e < 2 ^ (W + s) := by rw [Nat.mul_comm]; exact hspec.hupper
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right e hle_max) hup
    have hmul_lt : (n * m) * d < ((q + 1) * 2 ^ (W + s)) * d := by
      have h1 : (n * m) * d = n * 2 ^ (W + s) + n * e := by
        rw [Nat.mul_assoc, hmd, Nat.mul_add]
      have h2 : n * 2 ^ (W + s) + n * e < (q * d + (d - 1)) * 2 ^ (W + s) + 2 ^ (W + s) := by
        have hle_n : n ≤ q * d + (d - 1) := by omega
        have hle_mul := Nat.mul_le_mul_right (2 ^ (W + s)) hle_n
        omega
      have h3 : (q * d + (d - 1)) * 2 ^ (W + s) + 2 ^ (W + s) = ((q + 1) * 2 ^ (W + s)) * d := by
        have h4 : q * d + (d - 1) + 1 = (q + 1) * d := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        calc (q * d + (d - 1)) * 2 ^ (W + s) + 2 ^ (W + s)
            = (q * d + (d - 1) + 1) * 2 ^ (W + s) := by rw [Nat.add_mul (q * d + (d - 1)) 1, Nat.one_mul]
          _ = ((q + 1) * d) * 2 ^ (W + s) := by rw [h4]
          _ = ((q + 1) * 2 ^ (W + s)) * d := by rw [Nat.mul_assoc, Nat.mul_comm d, ← Nat.mul_assoc]
      omega
    exact Nat.lt_of_mul_lt_mul_right hmul_lt
  exact Nat.div_eq_of_lt_le hlo hhi

/-- Exact unsigned remainder derived from magic-multiplier quotient: `n - q * d = n % d`. -/
theorem unsigned_magic_mod_sound {W d m s : Nat} (hspec : UnsignedMagicSpec W d m s)
    (n : Nat) (hn : n < 2 ^ W) :
    n - ((n * m) / 2 ^ (W + s)) * d = n % d := by
  rw [unsigned_magic_div_sound hspec n hn]
  have h := Nat.div_add_mod n d
  rw [Nat.mul_comm] at h
  omega

/-- Constructive `ceilLog2` bounded by `fuel` steps, matching `while shl(1, s) < d; s' = s + 1`. -/
def ceilLog2Loop (d s : Nat) : Nat → Nat
  | 0 => s
  | fuel + 1 => if 2 ^ s < d then ceilLog2Loop d (s + 1) fuel else s

theorem ceilLog2Loop_ge (d s fuel : Nat) : s ≤ ceilLog2Loop d s fuel := by
  induction fuel generalizing s with
  | zero => exact Nat.le_refl s
  | succ f ih =>
    unfold ceilLog2Loop
    split
    · exact Nat.le_trans (Nat.le_succ s) (ih (s + 1))
    · exact Nat.le_refl s

theorem ceilLog2Loop_le_add (d s fuel : Nat) : ceilLog2Loop d s fuel ≤ s + fuel := by
  induction fuel generalizing s with
  | zero => simp [ceilLog2Loop]
  | succ f ih =>
    unfold ceilLog2Loop
    split
    · have := ih (s + 1); omega
    · omega

theorem ceilLog2Loop_spec (d s fuel : Nat) (hbound : d ≤ 2 ^ (s + fuel)) :
    d ≤ 2 ^ (ceilLog2Loop d s fuel) := by
  induction fuel generalizing s with
  | zero =>
    simpa [ceilLog2Loop] using hbound
  | succ f ih =>
    unfold ceilLog2Loop
    split
    · apply ih (s + 1)
      have : s + 1 + f = s + (f + 1) := by omega
      rw [this]
      exact hbound
    · omega

theorem ceilLog2Loop_minimal (d s fuel : Nat) (hlt : 2 ^ s < d) :
    2 ^ (ceilLog2Loop d s fuel - 1) < d := by
  induction fuel generalizing s with
  | zero =>
    simp only [ceilLog2Loop]
    have hle : 2 ^ (s - 1) ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  | succ f ih =>
    unfold ceilLog2Loop
    simp only [hlt, ↓reduceIte]
    by_cases hnext : 2 ^ (s + 1) < d
    · exact ih (s + 1) hnext
    · have hstop : ceilLog2Loop d (s + 1) f = s + 1 := by
        cases f with
        | zero => rfl
        | succ f' => simp [ceilLog2Loop, hnext]
      rw [hstop]
      simpa using hlt

/-- Constructive unsigned Granlund-Montgomery magic multiplier plan for width `W` and divisor `d`. -/
structure UnsignedMagicPlan where
  shift : Nat
  mult : Nat
  deriving Repr, DecidableEq

/-- Computes `(l, ceil(2^(W + l) / d))` where `l = ceilLog2(d)` for `2 ≤ d ≤ 2^W`. -/
def computeUnsignedMagic (W d : Nat) : UnsignedMagicPlan :=
  let l := ceilLog2Loop d 1 W
  let m := (2 ^ (W + l) + d - 1) / d
  { shift := l, mult := m }

/-- Universal validity theorem: `computeUnsignedMagic W d` satisfies `UnsignedMagicSpec` for ALL `2 ≤ d < 2^W`! -/
theorem computeUnsignedMagic_valid (W d : Nat) (hW : 1 ≤ W) (hd_lo : 2 ≤ d) (hd_hi : d < 2 ^ W) :
    UnsignedMagicSpec W d (computeUnsignedMagic W d).mult (computeUnsignedMagic W d).shift := by
  unfold computeUnsignedMagic
  dsimp only
  let l := ceilLog2Loop d 1 W
  let m := (2 ^ (W + l) + d - 1) / d
  have hd_pos : 0 < d := by omega
  have hd_le_pow : d ≤ 2 ^ l := by
    apply ceilLog2Loop_spec d 1 W
    have hpow : 2 ^ W ≤ 2 ^ (1 + W) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hlower : 2 ^ (W + l) ≤ m * d := by
    have hdiv : m * d + (2 ^ (W + l) + d - 1) % d = 2 ^ (W + l) + d - 1 := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod (2 ^ (W + l) + d - 1) d
    have hmod_lt : (2 ^ (W + l) + d - 1) % d < d := Nat.mod_lt _ hd_pos
    omega
  have hrem_lt : m * d - 2 ^ (W + l) < d := by
    have hdiv_le : m * d ≤ 2 ^ (W + l) + d - 1 := Nat.div_mul_le_self (2 ^ (W + l) + d - 1) d
    exact Nat.sub_lt_left_of_lt_add hlower (Nat.lt_of_le_of_lt hdiv_le (by have := Nat.two_pow_pos (W + l); omega))
  refine ⟨by omega, hlower, ?_⟩
  have he_le : m * d - 2 ^ (W + l) ≤ d - 1 := by omega
  have h1 : (m * d - 2 ^ (W + l)) * (2 ^ W - 1) ≤ (d - 1) * (2 ^ W - 1) :=
    Nat.mul_le_mul_right _ he_le
  have h2 : (d - 1) * (2 ^ W - 1) < d * 2 ^ W := by
    have h2w : 2 ≤ 2 ^ W := by
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ W := Nat.pow_le_pow_right (by decide) hW
    have hmul : (d - 1) * (2 ^ W - 1) < d * (2 ^ W - 1) :=
      Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    have hmul2 : d * (2 ^ W - 1) ≤ d * 2 ^ W := Nat.mul_le_mul_left d (by omega)
    exact Nat.lt_of_lt_of_le hmul hmul2
  have h3 : d * 2 ^ W ≤ 2 ^ (W + l) := by
    rw [Nat.pow_add, Nat.mul_comm (2 ^ W)]
    exact Nat.mul_le_mul_right (2 ^ W) hd_le_pow
  exact Nat.lt_of_le_of_lt h1 (Nat.lt_of_lt_of_le h2 h3)

/-- Hardware 64-bit unsigned high-multiply `umulhi64(a, b) = (a * b) / 2^64`. -/
def umulhi64 (a b : Word64) : Word64 :=
  BitVec.ofNat 64 ((a.toNat * b.toNat) / 2 ^ 64)

/-- `umulhi64` never overflows 64 bits: its `toNat` is literally `(a.toNat * b.toNat) / 2^64`. -/
theorem umulhi64_toNat (a b : Word64) :
    (umulhi64 a b).toNat = (a.toNat * b.toNat) / 2 ^ 64 := by
  unfold umulhi64
  rw [BitVec.toNat_ofNat]
  have ha := a.isLt
  have hb := b.isLt
  have hprod : a.toNat * b.toNat < 2 ^ 64 * 2 ^ 64 :=
    Nat.mul_lt_mul_of_lt_of_lt ha hb
  have hlt : (a.toNat * b.toNat) / 2 ^ 64 < 2 ^ 64 := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 64)]
    exact hprod
  exact Nat.mod_eq_of_lt hlt

/-- Hardware 64-bit unsigned division via `umulhi64` + logical right shift (when `m < 2^64`). -/
def execUnsignedMagic64 (n m : Word64) (s : Nat) : Word64 :=
  (umulhi64 n m) >>> s

/-- Exact soundness of `execUnsignedMagic64` matching `Word64.udiv`. -/
theorem execUnsignedMagic64_sound (d : Nat) (m : Word64) (s : Nat)
    (hspec : UnsignedMagicSpec 64 d m.toNat s) (n : Word64) :
    (execUnsignedMagic64 n m s).toNat = n.toNat / d := by
  unfold execUnsignedMagic64
  rw [word64_ushr_toNat, umulhi64_toNat, Nat.div_div_eq_div_mul, ← Nat.pow_add]
  exact unsigned_magic_div_sound hspec n.toNat n.isLt

/-- Overflow-free 65-bit magic-multiplier add-shift identity (when `2^64 ≤ m < 2^65`, `m' = m - 2^64`):
    `((n - t) / 2 + t) / 2^(s - 1) = (n * (2^64 + m')) / 2^(64 + s)` where `t = umulhi64(n, m')`. -/
def execUnsignedAddShift64 (n m' : Word64) (s : Nat) : Word64 :=
  let t := umulhi64 n m'
  let avg := t + ((n - t) >>> 1)
  avg >>> (s - 1)

/-- Helper: `t = umulhi64 n m' ≤ n` for all `n m' : Word64`. -/
theorem umulhi64_le_left (n m' : Word64) : (umulhi64 n m').toNat ≤ n.toNat := by
  rw [umulhi64_toNat]
  have hm := m'.isLt
  have hmul : n.toNat * m'.toNat ≤ n.toNat * 2 ^ 64 := Nat.mul_le_mul_left _ (by omega)
  exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm (2 ^ 64)]; exact hmul)

/-- Overflow-free 65-bit add-shift soundness theorem matching `Word64.udiv`! -/
theorem execUnsignedAddShift64_sound (d : Nat) (m' : Word64) (s : Nat) (hs : 1 ≤ s)
    (hspec : UnsignedMagicSpec 64 d (2 ^ 64 + m'.toNat) s) (n : Word64) :
    (execUnsignedAddShift64 n m' s).toNat = n.toNat / d := by
  unfold execUnsignedAddShift64
  dsimp only
  let t := umulhi64 n m'
  have ht_le : t.toNat ≤ n.toNat := umulhi64_le_left n m'
  have hn_lt := n.isLt
  have hsub_nat : (n - t).toNat = n.toNat - t.toNat := by
    rw [BitVec.toNat_sub]
    omega
  have havg_nat : (t + ((n - t) >>> 1)).toNat = (n.toNat + t.toNat) / 2 := by
    rw [BitVec.toNat_add, word64_ushr_toNat, hsub_nat]
    have hlt : t.toNat + (n.toNat - t.toNat) / 2 < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hlt]
    omega
  change ((t + ((n - t) >>> 1)) >>> (s - 1)).toNat = _
  rw [word64_ushr_toNat, havg_nat, Nat.div_div_eq_div_mul]
  have h2pow : 2 * 2 ^ (s - 1) = 2 ^ s := by
    rw [← Nat.pow_succ']; congr 1; omega
  rw [h2pow]
  have hdiv_eq : (n.toNat + t.toNat) / 2 ^ s = (n.toNat * (2 ^ 64 + m'.toNat)) / 2 ^ (64 + s) := by
    have ht_eq : t.toNat = (n.toNat * m'.toNat) / 2 ^ 64 := umulhi64_toNat n m'
    rw [ht_eq]
    have hmul_add : n.toNat * (2 ^ 64 + m'.toNat) = 2 ^ 64 * n.toNat + n.toNat * m'.toNat := by
      rw [Nat.mul_add, Nat.mul_comm n.toNat (2 ^ 64)]
    rw [hmul_add, Nat.pow_add, ← Nat.div_div_eq_div_mul, Nat.mul_add_div (Nat.two_pow_pos 64)]
  rw [hdiv_eq]
  exact unsigned_magic_div_sound hspec n.toNat n.isLt

/-! ============================================================================
    Part 3: Lemire Direct `fastmod` & `fastdiv` (2019) (`ssa_fast_div.zed`)
    ============================================================================ -/

/-- Exact Lean formalization of `compute_lemire_fastmod(d, a_hi)` from `zed/selfhost/codegen/ssa_fast_div.zed`. -/
def computeLemireFastmod (d a_hi : Nat) : Option Nat :=
  if d < 3 || d > (2 ^ 63 - 1) || isPow2Bitmask d then
    none
  else
    let two64 := 2 ^ 64
    let c := (two64 + d - 1) / d
    let e := c * d - two64
    if a_hi * e < two64 && (a_hi / d + 1) * e < c then
      some c
    else
      none

/-- Hardware 2-instruction Lemire direct remainder: `umulhi64(a * c, d)`. -/
def execLemireFastmod64 (a c d : Word64) : Word64 :=
  umulhi64 (a * c) d

/-- Factored Lemire decomposition lemma: extracts the exact quotient/remainder representation of `a * c`
    modulo `2^64` whenever `computeLemireFastmod d a_hi = some c` and `a ≤ a_hi`. -/
theorem lemire_fastmod_decomp (d a_hi c : Nat)
    (hplan : computeLemireFastmod d a_hi = some c)
    (a : Nat) (ha : a ≤ a_hi) :
    3 ≤ d ∧ d ≤ 2 ^ 63 - 1 ∧
    c = (2 ^ 64 + d - 1) / d ∧
    2 ^ 64 ≤ c * d ∧
    a * (c * d - 2 ^ 64) < 2 ^ 64 ∧
    (a / d) * (c * d - 2 ^ 64) < c ∧
    (a / d) * (c * d - 2 ^ 64) + (a % d) * c < 2 ^ 64 ∧
    a * c = 2 ^ 64 * (a / d) + ((a / d) * (c * d - 2 ^ 64) + (a % d) * c) := by
  unfold computeLemireFastmod at hplan
  split at hplan
  · cases hplan
  · rename_i hnotbad
    dsimp only at hplan
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hnotbad
    have hd_ge3 : 3 ≤ d := by omega
    have hd_le : d ≤ 2 ^ 63 - 1 := by omega
    have hd_pos : 0 < d := by omega
    split at hplan
    · rename_i hguard
      injection hplan with hc_eq
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hguard
      rw [hc_eq] at hguard
      have hguard1 : a_hi * (c * d - 2 ^ 64) < 2 ^ 64 := hguard.1
      have hguard2 : (a_hi / d + 1) * (c * d - 2 ^ 64) < c := hguard.2
      have hc_lo : 2 ^ 64 ≤ c * d := by
        have hdm : c * d + (2 ^ 64 + d - 1) % d = 2 ^ 64 + d - 1 := by
          rw [← hc_eq, Nat.mul_comm]; exact Nat.div_add_mod (2 ^ 64 + d - 1) d
        have hml : (2 ^ 64 + d - 1) % d < d := Nat.mod_lt _ hd_pos
        omega
      have hcd : c * d = 2 ^ 64 + (c * d - 2 ^ 64) := (Nat.add_sub_of_le hc_lo).symm
      have har : a = (a / d) * d + a % d := by
        have := Nat.div_add_mod a d
        rw [Nat.mul_comm] at this
        exact this.symm
      have hr_lt : a % d < d := Nat.mod_lt a hd_pos
      have hq_le : a / d ≤ a_hi / d := Nat.div_le_div_right ha
      have hae_lt : a * (c * d - 2 ^ 64) < 2 ^ 64 :=
        Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ ha) hguard1
      have hqe1_lt : (a / d + 1) * (c * d - 2 ^ 64) < c :=
        Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.add_le_add_right hq_le 1)) hguard2
      have hqe_lt : (a / d) * (c * d - 2 ^ 64) < c :=
        Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_succ _)) hqe1_lt
      have hdecomp : a * c = 2 ^ 64 * (a / d) + ((a / d) * (c * d - 2 ^ 64) + (a % d) * c) := by
        calc a * c
            = ((a / d) * d + a % d) * c := by rw [← har]
          _ = (a / d) * (c * d) + (a % d) * c := by rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm d c]
          _ = (a / d) * (2 ^ 64 + (c * d - 2 ^ 64)) + (a % d) * c := by rw [← hcd]
          _ = 2 ^ 64 * (a / d) + ((a / d) * (c * d - 2 ^ 64) + (a % d) * c) := by
              rw [Nat.mul_add, Nat.add_assoc, Nat.mul_comm (a / d) (2 ^ 64)]
      have hlow_lt : (a / d) * (c * d - 2 ^ 64) + (a % d) * c < 2 ^ 64 := by
        have hr_le : a % d ≤ d - 1 := Nat.le_sub_one_of_lt hr_lt
        have hrc_le : (a % d) * c ≤ (d - 1) * c := Nat.mul_le_mul_right c hr_le
        have hd1c : (d - 1) * c + c = 2 ^ 64 + (c * d - 2 ^ 64) := by
          rw [Nat.sub_mul, Nat.one_mul, Nat.mul_comm d c]
          have hc_le : c ≤ c * d := Nat.le_mul_of_pos_right c hd_pos
          rw [Nat.sub_add_cancel hc_le]; exact hcd
        have hqe1_eq : (a / d + 1) * (c * d - 2 ^ 64) = (a / d) * (c * d - 2 ^ 64) + (c * d - 2 ^ 64) := by
          rw [Nat.add_mul, Nat.one_mul]
        have hsum_lt : (a / d) * (c * d - 2 ^ 64) + (c * d - 2 ^ 64) + (a % d) * c < c + (d - 1) * c :=
          Nat.add_lt_add_of_lt_of_le (by rw [← hqe1_eq]; exact hqe1_lt) hrc_le
        have hcomm : c + (d - 1) * c = 2 ^ 64 + (c * d - 2 ^ 64) := by rw [Nat.add_comm]; exact hd1c
        rw [hcomm] at hsum_lt
        exact Nat.lt_of_add_lt_add_right (show (a / d) * (c * d - 2 ^ 64) + (a % d) * c + (c * d - 2 ^ 64) < 2 ^ 64 + (c * d - 2 ^ 64) by
          have : (a / d) * (c * d - 2 ^ 64) + (a % d) * c + (c * d - 2 ^ 64) =
              (a / d) * (c * d - 2 ^ 64) + (c * d - 2 ^ 64) + (a % d) * c := by
            rw [Nat.add_assoc, Nat.add_comm ((a % d) * c), ← Nat.add_assoc]
          rw [this]; exact hsum_lt)
      exact ⟨hd_ge3, hd_le, hc_eq.symm, hc_lo, hae_lt, hqe_lt, hlow_lt, hdecomp⟩
    · cases hplan

/-- Core Lemire 2019 `fastmod` theorem: whenever `computeLemireFastmod d a_hi = some c`,
    for ALL `0 ≤ a ≤ a_hi`, `umulhi64 (a * c) d = a % d`! -/
theorem lemire_fastmod_sound (d a_hi c : Nat)
    (hplan : computeLemireFastmod d a_hi = some c)
    (a : Nat) (ha : a ≤ a_hi) :
    (((a * c) % 2 ^ 64) * d) / 2 ^ 64 = a % d := by
  have ⟨_, _, _, hc_lo, hae_lt, _, hlow_lt, hdecomp⟩ := lemire_fastmod_decomp d a_hi c hplan a ha
  have hmod_eq : (a * c) % 2 ^ 64 = (a / d) * (c * d - 2 ^ 64) + (a % d) * c := by
    rw [hdecomp, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hlow_lt]
  rw [hmod_eq]
  have hcd : c * d = 2 ^ 64 + (c * d - 2 ^ 64) := (Nat.add_sub_of_le hc_lo).symm
  have har : (a / d) * d + a % d = a := by rw [Nat.mul_comm]; exact Nat.div_add_mod a d
  have hprod : ((a / d) * (c * d - 2 ^ 64) + (a % d) * c) * d = 2 ^ 64 * (a % d) + a * (c * d - 2 ^ 64) := by
    calc ((a / d) * (c * d - 2 ^ 64) + (a % d) * c) * d
        = (a / d) * (c * d - 2 ^ 64) * d + (a % d) * (c * d) := by rw [Nat.add_mul, Nat.mul_assoc (a % d)]
      _ = (a / d) * d * (c * d - 2 ^ 64) + (a % d) * (2 ^ 64 + (c * d - 2 ^ 64)) := by
          rw [← hcd, Nat.mul_assoc (a / d), Nat.mul_comm (c * d - 2 ^ 64) d, ← Nat.mul_assoc]
      _ = 2 ^ 64 * (a % d) + ((a / d) * d + a % d) * (c * d - 2 ^ 64) := by
          rw [Nat.mul_add, Nat.add_mul, Nat.mul_comm (a % d) (2 ^ 64),
              Nat.add_comm ((a / d) * d * (c * d - 2 ^ 64)), Nat.add_assoc,
              Nat.add_comm ((a % d) * (c * d - 2 ^ 64))]
      _ = 2 ^ 64 * (a % d) + a * (c * d - 2 ^ 64) := by rw [har]
  rw [hprod, Nat.mul_add_div (Nat.two_pow_pos 64), Nat.div_eq_of_lt hae_lt, Nat.add_zero]

/-- Lemire 2019 `fastdiv` soundness: under `computeLemireFastmod d a_hi = some c`,
    for ALL `0 ≤ a ≤ a_hi`, `(a * c) / 2^64 = a / d`! -/
theorem lemire_fastdiv_sound (d a_hi c : Nat)
    (hplan : computeLemireFastmod d a_hi = some c)
    (a : Nat) (ha : a ≤ a_hi) :
    (a * c) / 2 ^ 64 = a / d := by
  have ⟨_, _, _, _, _, _, hlow_lt, hdecomp⟩ := lemire_fastmod_decomp d a_hi c hplan a ha
  rw [hdecomp, Nat.mul_add_div (Nat.two_pow_pos 64), Nat.div_eq_of_lt hlow_lt, Nat.add_zero]

/-- Lemire 2019 exact divisibility test: `(a * c) % 2^64 < c ↔ d ∣ a` for all `0 ≤ a ≤ a_hi`. -/
theorem lemire_divisibility_iff (d a_hi c : Nat)
    (hplan : computeLemireFastmod d a_hi = some c)
    (a : Nat) (ha : a ≤ a_hi) :
    (a * c) % 2 ^ 64 < c ↔ d ∣ a := by
  have ⟨_, _, _, _, _, hqe_lt, hlow_lt, hdecomp⟩ := lemire_fastmod_decomp d a_hi c hplan a ha
  have hmod_eq : (a * c) % 2 ^ 64 = (a / d) * (c * d - 2 ^ 64) + (a % d) * c := by
    rw [hdecomp, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hlow_lt]
  rw [hmod_eq, Nat.dvd_iff_mod_eq_zero]
  constructor
  · intro hlt
    cases hrem : a % d with
    | zero => rfl
    | succ r' =>
      rw [hrem] at hlt
      have hge : c ≤ (r' + 1) * c := by
        calc c = 1 * c := (Nat.one_mul c).symm
          _ ≤ (r' + 1) * c := Nat.mul_le_mul_right c (Nat.succ_le_succ (Nat.zero_le r'))
      have hge2 : c ≤ (a / d) * (c * d - 2 ^ 64) + (r' + 1) * c :=
        Nat.le_trans hge (Nat.le_add_left _ _)
      exact absurd hlt (Nat.not_lt_of_ge hge2)
  · intro hr0
    rw [hr0, Nat.zero_mul, Nat.add_zero]
    exact hqe_lt

/-- Hardware `Word64` 2-instruction `execLemireFastmod64` exactness theorem. -/
theorem execLemireFastmod64_sound (d a_hi c : Nat)
    (hplan : computeLemireFastmod d a_hi = some c)
    (a : Word64) (ha : a.toNat ≤ a_hi) :
    (execLemireFastmod64 a (BitVec.ofNat 64 c) (BitVec.ofNat 64 d)).toNat = a.toNat % d := by
  have hd_lt : d < 2 ^ 64 := by
    unfold computeLemireFastmod at hplan
    split at hplan
    · cases hplan
    · rename_i hnb
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hnb
      omega
  have hc_lt : c < 2 ^ 64 := by
    unfold computeLemireFastmod at hplan
    split at hplan
    · cases hplan
    · rename_i hnb
      dsimp only at hplan
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hnb
      split at hplan
      · injection hplan with hceq
        subst hceq
        have hd3 : 3 ≤ d := by omega
        rw [Nat.div_lt_iff_lt_mul (by omega)]
        have h2 : 2 ^ 64 + d - 1 < 2 ^ 64 * 3 := by omega
        have h3 : 2 ^ 64 * 3 ≤ 2 ^ 64 * d := Nat.mul_le_mul_left _ hd3
        omega
      · cases hplan
  unfold execLemireFastmod64
  rw [umulhi64_toNat, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hc_lt, Nat.mod_eq_of_lt hd_lt]
  exact lemire_fastmod_sound d a_hi c hplan a.toNat ha

/-! ============================================================================
    Part 4: Faithful Formalization of `fast_rem_bounds.zed` (`LemireDivPlan`)
    ============================================================================ -/

/-- Exact Lean mirror of `struct LemireDivPlan` from `zed/backend/x64_full/fast_rem_bounds.zed`. -/
structure LemireDivPlan where
  valid : Bool
  divisor : Int
  absD : Nat
  isNeg : Bool
  isPow2 : Bool
  shift : Nat
  mult : Nat
  deriving Repr, DecidableEq

/-- Exact Lean mirror of `x64_lemire_div_plan(d: int) -> LemireDivPlan` in `fast_rem_bounds.zed`.
    Computes an exact Lemire multiply-shift (`3 ≤ |d| ≤ 2^31 - 1`) or power-of-2 (`|d| = 2^k`) plan.
    Rejects `d = 0`, `d = -1`, `|d| > 2^62`, and non-power-of-2 `|d| > 2^31 - 1`. -/
def x64LemireDivPlan (d : Int) : LemireDivPlan :=
  let bad : LemireDivPlan :=
    { valid := false, divisor := d, absD := 0, isNeg := false, isPow2 := false, shift := 0, mult := 0 }
  if d == 0 || d == -1 || d < -MAX_P2_INT || d > MAX_P2_INT then
    bad
  else
    let ad := d.natAbs
    if ad == 1 then
      { valid := true, divisor := 1, absD := 1, isNeg := false, isPow2 := true, shift := 0, mult := 1 }
    else if isPow2Bitmask ad then
      let k := ceilLog2Loop ad 1 62
      { valid := true, divisor := d, absD := ad, isNeg := decide (d < 0), isPow2 := true, shift := k, mult := 0 }
    else if ad ≤ MAX_U31_NAT then
      let l := ceilLog2Loop ad 2 30
      let sh := SHIFT_BASE_NAT + l
      let m := (2 ^ sh + ad - 1) / ad
      { valid := true, divisor := d, absD := ad, isNeg := decide (d < 0), isPow2 := false, shift := sh, mult := m }
    else
      bad

/-- Exact Lean mirror of `x64_eval_lemire_div(x: int, p: LemireDivPlan) -> int`. -/
def x64EvalLemireDiv (x : Int) (p : LemireDivPlan) : Int :=
  if !p.valid || p.absD == 1 then
    x
  else
    let ax := x.natAbs
    let qa :=
      if p.isPow2 then
        ax >>> p.shift
      else if ax ≤ MAX_U31_NAT then
        (ax * p.mult) >>> p.shift
      else
        ax / p.absD
    if decide (x < 0) != p.isNeg then -(qa : Int) else (qa : Int)

/-- Exact Lean mirror of `x64_eval_lemire_mod(x: int, p: LemireDivPlan) -> int`. -/
def x64EvalLemireMod (x : Int) (p : LemireDivPlan) : Int :=
  if !p.valid then
    x
  else if p.absD == 1 then
    0
  else
    x - x64EvalLemireDiv x p * p.divisor

/-- `x64LemireDivPlan` rejects `d = 0`. -/
theorem x64LemireDivPlan_rejects_zero : (x64LemireDivPlan 0).valid = false := by decide

/-- `x64LemireDivPlan` rejects `d = -1` (prevents `INT64_MIN / -1` overflow). -/
theorem x64LemireDivPlan_rejects_neg_one : (x64LemireDivPlan (-1)).valid = false := by decide

/-- `x64LemireDivPlan` rejects divisors outside `[-2^62, 2^62]`. -/
theorem x64LemireDivPlan_rejects_out_of_range (d : Int) (h : d < -MAX_P2_INT ∨ d > MAX_P2_INT) :
    (x64LemireDivPlan d).valid = false := by
  unfold x64LemireDivPlan
  have hcond : (d == 0 || d == -1 || d < -MAX_P2_INT || d > MAX_P2_INT) = true := by
    rcases h with hlt | hgt
    · simp [hlt]
    · simp [hgt]
  simp [hcond]

/-- Helper: if `ad = 2^k` with `1 ≤ k ≤ 62`, then `ceilLog2Loop ad 1 62 = k`. -/
theorem ceilLog2Loop_pow2_eq (k : Nat) (hk1 : 1 ≤ k) (hk2 : k ≤ 62) :
    ceilLog2Loop (2 ^ k) 1 62 = k := by
  have hspec : 2 ^ k ≤ 2 ^ (ceilLog2Loop (2 ^ k) 1 62) := by
    apply ceilLog2Loop_spec (2 ^ k) 1 62
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hge : k ≤ ceilLog2Loop (2 ^ k) 1 62 := by
    by_cases hlt : ceilLog2Loop (2 ^ k) 1 62 < k
    · have : 2 ^ (ceilLog2Loop (2 ^ k) 1 62) < 2 ^ k := Nat.pow_lt_pow_right (by decide) hlt
      omega
    · omega
  by_cases hk_eq1 : k = 1
  · subst hk_eq1; decide
  · have hlt1 : 2 ^ 1 < 2 ^ k := Nat.pow_lt_pow_right (by decide) (by omega)
    have hmin : 2 ^ (ceilLog2Loop (2 ^ k) 1 62 - 1) < 2 ^ k :=
      ceilLog2Loop_minimal (2 ^ k) 1 62 hlt1
    have hle : ceilLog2Loop (2 ^ k) 1 62 - 1 < k := by
      by_cases hcontra : k ≤ ceilLog2Loop (2 ^ k) 1 62 - 1
      · have : 2 ^ k ≤ 2 ^ (ceilLog2Loop (2 ^ k) 1 62 - 1) := Nat.pow_le_pow_right (by decide) hcontra
        omega
      · omega
    omega

/-- Structural specification of any valid `x64LemireDivPlan d`. -/
theorem x64LemireDivPlan_valid_spec (d : Int) (hv : (x64LemireDivPlan d).valid = true) :
    let p := x64LemireDivPlan d
    p.divisor = d ∧
    p.absD = d.natAbs ∧
    p.isNeg = decide (d < 0) ∧
    d ≠ 0 ∧ d ≠ -1 ∧
    1 ≤ p.absD ∧ p.absD ≤ MAX_P2_NAT ∧
    (p.isPow2 = true → p.absD = 2 ^ p.shift ∧ p.shift ≤ 62) ∧
    (p.isPow2 = false →
      3 ≤ p.absD ∧ p.absD ≤ MAX_U31_NAT ∧
      33 ≤ p.shift ∧ p.shift ≤ 62 ∧
      p.absD ≤ 2 ^ (p.shift - SHIFT_BASE_NAT) ∧
      2 ^ (p.shift - SHIFT_BASE_NAT - 1) < p.absD ∧
      p.mult = (2 ^ p.shift + p.absD - 1) / p.absD ∧
      UnsignedMagicSpec SHIFT_BASE_NAT p.absD p.mult (p.shift - SHIFT_BASE_NAT)) := by
  unfold x64LemireDivPlan at hv ⊢
  split at hv
  · cases hv
  · rename_i hnotbad
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hnotbad
    have hd0 : d ≠ 0 := by omega
    have hdm1 : d ≠ -1 := by omega
    have hd_lo : -MAX_P2_INT ≤ d := by omega
    have hd_hi : d ≤ MAX_P2_INT := by omega
    have had_pos : 1 ≤ d.natAbs := by omega
    have had_le : d.natAbs ≤ MAX_P2_NAT := by
      unfold MAX_P2_INT MAX_P2_NAT at *; omega
    dsimp only at hv ⊢
    simp only [show (d == 0 || d == -1 || d < -MAX_P2_INT || d > MAX_P2_INT) = false by
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]; omega,
      Bool.false_eq_true, ↓reduceIte]
    split at hv
    · rename_i had1
      simp only [beq_iff_eq] at had1
      have hd1 : d = 1 := by omega
      subst hd1
      refine ⟨rfl, rfl, rfl, by omega, by omega, by decide, by decide, ?_, ?_⟩
      · intro _; exact ⟨by decide, by decide⟩
      · intro h; cases h
    · rename_i hnot1
      simp only [beq_iff_eq] at hnot1
      have had_ge2 : 2 ≤ d.natAbs := by omega
      simp only [show (d.natAbs == 1) = false by simp [hnot1], Bool.false_eq_true, ↓reduceIte]
      split at hv
      · rename_i hpow2
        simp only [hpow2, ↓reduceIte]
        have ⟨k, hk⟩ := (isPow2Bitmask_iff d.natAbs).mp hpow2
        have hk1 : 1 ≤ k := by
          cases k with
          | zero => simp at hk; omega
          | succ k' => omega
        have hk2 : k ≤ 62 := by
          by_cases hgt : 62 < k
          · have : 2 ^ 63 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
            unfold MAX_P2_NAT at had_le; omega
          · omega
        have hloop : ceilLog2Loop d.natAbs 1 62 = k := by
          rw [hk]; exact ceilLog2Loop_pow2_eq k hk1 hk2
        refine ⟨trivial, trivial, trivial, hd0, hdm1, had_pos, had_le, ?_, ?_⟩
        · intro _; exact ⟨by rw [hloop, hk], by omega⟩
        · intro h; cases h
      · rename_i hnotpow2
        simp only [hnotpow2, Bool.false_eq_true, ↓reduceIte]
        split at hv
        · rename_i hu31
          simp only [hu31, ↓reduceIte]
          have had_ge3 : 3 ≤ d.natAbs := by
            by_cases h2 : d.natAbs = 2
            · have hp2 : isPow2Bitmask d.natAbs = true := by rw [h2]; decide
              exact absurd hp2 hnotpow2
            · omega
          let l := ceilLog2Loop d.natAbs 2 30
          have hl_ge2 : 2 ≤ l := ceilLog2Loop_ge d.natAbs 2 30
          have hl_le31 : l ≤ 31 := by
            by_cases hlt : 2 ^ 2 < d.natAbs
            · have hmin : 2 ^ (l - 1) < d.natAbs := ceilLog2Loop_minimal d.natAbs 2 30 hlt
              by_cases hgt31 : 31 < l
              · have : 2 ^ 31 ≤ 2 ^ (l - 1) := Nat.pow_le_pow_right (by decide) (by omega)
                unfold MAX_U31_NAT at hu31; omega
              · omega
            · have hstop : ceilLog2Loop d.natAbs 2 30 = 2 := by
                simp [ceilLog2Loop, hlt]
              change ceilLog2Loop d.natAbs 2 30 ≤ 31
              omega
          have hd_le_pow : d.natAbs ≤ 2 ^ l := by
            apply ceilLog2Loop_spec d.natAbs 2 30
            unfold MAX_U31_NAT at hu31; omega
          have hpow_lt_d : 2 ^ (l - 1) < d.natAbs := by
            by_cases hlt4 : 2 ^ 2 < d.natAbs
            · exact ceilLog2Loop_minimal d.natAbs 2 30 hlt4
            · have hstop : l = 2 := by change ceilLog2Loop d.natAbs 2 30 = 2; simp [ceilLog2Loop, hlt4]
              rw [hstop]; omega
          have hsh_sub : SHIFT_BASE_NAT + l - SHIFT_BASE_NAT = l := by omega
          have hmagic : UnsignedMagicSpec SHIFT_BASE_NAT d.natAbs
              ((2 ^ (SHIFT_BASE_NAT + l) + d.natAbs - 1) / d.natAbs) l := by
            have hd_pos : 0 < d.natAbs := by omega
            have hlower : 2 ^ (SHIFT_BASE_NAT + l) ≤ ((2 ^ (SHIFT_BASE_NAT + l) + d.natAbs - 1) / d.natAbs) * d.natAbs := by
              have hdiv : ((2 ^ (SHIFT_BASE_NAT + l) + d.natAbs - 1) / d.natAbs) * d.natAbs +
                  (2 ^ (SHIFT_BASE_NAT + l) + d.natAbs - 1) % d.natAbs = 2 ^ (SHIFT_BASE_NAT + l) + d.natAbs - 1 := by
                rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
              have hml := Nat.mod_lt (2 ^ (SHIFT_BASE_NAT + l) + d.natAbs - 1) hd_pos
              omega
            have hdiv_le : ((2 ^ (SHIFT_BASE_NAT + l) + d.natAbs - 1) / d.natAbs) * d.natAbs ≤
                2 ^ (SHIFT_BASE_NAT + l) + d.natAbs - 1 := Nat.div_mul_le_self _ _
            have hrem_lt : ((2 ^ (SHIFT_BASE_NAT + l) + d.natAbs - 1) / d.natAbs) * d.natAbs - 2 ^ (SHIFT_BASE_NAT + l) < d.natAbs :=
              Nat.sub_lt_left_of_lt_add hlower (Nat.lt_of_le_of_lt hdiv_le (by have := Nat.two_pow_pos (SHIFT_BASE_NAT + l); omega))
            refine ⟨by omega, hlower, ?_⟩
            have he_le : ((2 ^ (SHIFT_BASE_NAT + l) + d.natAbs - 1) / d.natAbs) * d.natAbs - 2 ^ (SHIFT_BASE_NAT + l) ≤ d.natAbs - 1 := by omega
            have h1 : (((2 ^ (SHIFT_BASE_NAT + l) + d.natAbs - 1) / d.natAbs) * d.natAbs - 2 ^ (SHIFT_BASE_NAT + l)) * (2 ^ SHIFT_BASE_NAT - 1) ≤
                (d.natAbs - 1) * (2 ^ SHIFT_BASE_NAT - 1) := Nat.mul_le_mul_right _ he_le
            have h2 : (d.natAbs - 1) * (2 ^ SHIFT_BASE_NAT - 1) < d.natAbs * 2 ^ SHIFT_BASE_NAT := by
              have hmul1 : (d.natAbs - 1) * (2 ^ SHIFT_BASE_NAT - 1) < d.natAbs * (2 ^ SHIFT_BASE_NAT - 1) :=
                Nat.mul_lt_mul_of_pos_right (by omega) (by decide)
              have hmul2 : d.natAbs * (2 ^ SHIFT_BASE_NAT - 1) ≤ d.natAbs * 2 ^ SHIFT_BASE_NAT :=
                Nat.mul_le_mul_left _ (by decide)
              exact Nat.lt_of_lt_of_le hmul1 hmul2
            have h3 : d.natAbs * 2 ^ SHIFT_BASE_NAT ≤ 2 ^ (SHIFT_BASE_NAT + l) := by
              rw [Nat.pow_add, Nat.mul_comm (2 ^ SHIFT_BASE_NAT)]
              exact Nat.mul_le_mul_right _ hd_le_pow
            exact Nat.lt_of_le_of_lt h1 (Nat.lt_of_lt_of_le h2 h3)
          refine ⟨trivial, trivial, trivial, hd0, hdm1, had_pos, had_le, ?_, ?_⟩
          · intro h; cases h
          · intro _
            refine ⟨had_ge3, trivial, by unfold SHIFT_BASE_NAT; omega, by unfold SHIFT_BASE_NAT; omega,
              by rw [hsh_sub]; exact hd_le_pow, by rw [hsh_sub]; exact hpow_lt_d, trivial, ?_⟩
            rw [hsh_sub]; exact hmagic
        · cases hv

/-- Critical 64-bit signed non-overflow theorem for `fast_rem_bounds.zed`:
    For EVERY valid non-power-of-2 `LemireDivPlan` and EVERY `0 ≤ ax ≤ 2^31 - 1`,
    the intermediate product `ax * p.mult` satisfies `ax * p.mult < 2^63`!
    Thus `imul` in `frb_emit_divmod` and `frb_emit_diamond` NEVER overflows 64-bit signed or unsigned arithmetic! -/
theorem x64LemireDivPlan_mul_no_i64_overflow (d : Int)
    (hv : (x64LemireDivPlan d).valid = true)
    (hnp2 : (x64LemireDivPlan d).isPow2 = false)
    (ax : Nat) (hax : ax ≤ MAX_U31_NAT) :
    ax * (x64LemireDivPlan d).mult < 2 ^ 63 := by
  have hspec := x64LemireDivPlan_valid_spec d hv
  dsimp only at hspec
  have ⟨_, _, _, _, _, _, _, _, hnp⟩ := hspec
  have ⟨had3, _, hsh33, _, _, hpow_lt, hmult_eq, _⟩ := hnp hnp2
  let p := x64LemireDivPlan d
  let l := p.shift - SHIFT_BASE_NAT
  have hsh_eq : p.shift = 31 + l := by dsimp only [p, l]; unfold SHIFT_BASE_NAT at *; omega
  have hmult_le : p.mult ≤ 2 ^ 32 := by
    have hm_eq : p.mult = (2 ^ (31 + l) + p.absD - 1) / p.absD := by
      rw [← hsh_eq]; exact hmult_eq
    rw [hm_eq]
    have hmul_gt : 2 ^ (31 + l) + p.absD - 1 < (2 ^ 32 + 1) * p.absD := by
      have hl_ge1 : 1 ≤ l := by dsimp only [p, l]; unfold SHIFT_BASE_NAT at *; omega
      have h2l : 2 ^ (31 + l) = 2 ^ 32 * 2 ^ (l - 1) := by
        rw [← Nat.pow_add]; congr 1; omega
      have hge_d : 2 ^ (l - 1) + 1 ≤ p.absD := hpow_lt
      have h1 : 2 ^ 32 * (2 ^ (l - 1) + 1) ≤ 2 ^ 32 * p.absD := Nat.mul_le_mul_left _ hge_d
      rw [Nat.mul_add, Nat.mul_one, ← h2l] at h1
      have h2 : (2 ^ 32 + 1) * p.absD = 2 ^ 32 * p.absD + p.absD := by rw [Nat.add_mul, Nat.one_mul]
      omega
    have hlt_succ : (2 ^ (31 + l) + p.absD - 1) / p.absD < 2 ^ 32 + 1 := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      exact hmul_gt
    omega
  have hprod : ax * p.mult ≤ (2 ^ 31 - 1) * 2 ^ 32 :=
    Nat.mul_le_mul (by unfold MAX_U31_NAT at hax; exact hax) hmult_le
  have hbound : (2 ^ 31 - 1) * 2 ^ 32 < 2 ^ 63 := by decide
  exact Nat.lt_of_le_of_lt hprod hbound

/-- Fast-path exactness theorem for `x64LemireDivPlan`:
    For ALL valid `d` and ALL `0 ≤ ax ≤ 2^31 - 1`, the fast multiply-shift (or pow2 shift)
    equals exact natural division `ax / p.absD`! -/
theorem x64LemireDivPlan_fast_path_div_exact (d : Int)
    (hv : (x64LemireDivPlan d).valid = true)
    (ax : Nat) (hax : ax ≤ MAX_U31_NAT) :
    let p := x64LemireDivPlan d
    (if p.isPow2 then ax >>> p.shift else (ax * p.mult) >>> p.shift) = ax / p.absD := by
  have hspec := x64LemireDivPlan_valid_spec d hv
  dsimp only at hspec ⊢
  have ⟨_, _, _, _, _, _, _, hp2, hnp2⟩ := hspec
  cases hp : (x64LemireDivPlan d).isPow2 with
  | true =>
    simp only [↓reduceIte]
    have ⟨had_eq, _⟩ := hp2 hp
    rw [Nat.shiftRight_eq_div_pow, ← had_eq]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have ⟨_, _, hsh33, _, _, _, _, hmagic⟩ := hnp2 hp
    rw [Nat.shiftRight_eq_div_pow]
    have hsh_add : SHIFT_BASE_NAT + ((x64LemireDivPlan d).shift - SHIFT_BASE_NAT) = (x64LemireDivPlan d).shift := by
      unfold SHIFT_BASE_NAT at *; omega
    rw [← hsh_add]
    have hax_lt : ax < 2 ^ SHIFT_BASE_NAT := by unfold MAX_U31_NAT SHIFT_BASE_NAT at *; omega
    exact unsigned_magic_div_sound hmagic ax hax_lt

/-- Main exactness theorem for `fast_rem_bounds.zed`'s `x64_eval_lemire_div`:
    For ALL `d : Int` with `(x64LemireDivPlan d).valid = true` and ALL `x : Int`,
    `x64EvalLemireDiv x (x64LemireDivPlan d) = Int.tdiv x d`! -/
theorem x64EvalLemireDiv_eq_tdiv (d : Int) (hv : (x64LemireDivPlan d).valid = true) (x : Int) :
    x64EvalLemireDiv x (x64LemireDivPlan d) = Int.tdiv x d := by
  have hspec := x64LemireDivPlan_valid_spec d hv
  dsimp only at hspec
  have ⟨hdiv_eq, habs_eq, hneg_eq, hd0, hdm1, _, _, hp2, _⟩ := hspec
  unfold x64EvalLemireDiv
  simp only [hv, Bool.not_true, Bool.false_or]
  by_cases had1 : (x64LemireDivPlan d).absD = 1
  · simp only [had1, beq_self_eq_true, ↓reduceIte]
    have hd1 : d = 1 := by omega
    subst hd1
    exact (Int.tdiv_one x).symm
  · simp only [show ((x64LemireDivPlan d).absD == 1) = false by simp [had1], Bool.false_eq_true, ↓reduceIte]
    have hqa : (if (x64LemireDivPlan d).isPow2 then x.natAbs >>> (x64LemireDivPlan d).shift
        else if x.natAbs ≤ MAX_U31_NAT then (x.natAbs * (x64LemireDivPlan d).mult) >>> (x64LemireDivPlan d).shift
        else x.natAbs / (x64LemireDivPlan d).absD) = x.natAbs / d.natAbs := by
      cases hp : (x64LemireDivPlan d).isPow2 with
      | true =>
        simp only [↓reduceIte]
        have ⟨had_eq, _⟩ := hp2 hp
        rw [Nat.shiftRight_eq_div_pow, ← had_eq, habs_eq]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hax : x.natAbs ≤ MAX_U31_NAT
        · simp only [hax, ↓reduceIte]
          have hfast := x64LemireDivPlan_fast_path_div_exact d hv x.natAbs hax
          dsimp only at hfast
          rw [hp] at hfast
          simp only [Bool.false_eq_true, ↓reduceIte] at hfast
          rw [hfast, habs_eq]
        · simp only [hax, ↓reduceIte, habs_eq]
    rw [hqa, hneg_eq, int_tdiv_eq_sign_natAbs]

/-- Main exactness theorem for `fast_rem_bounds.zed`'s `x64_eval_lemire_mod`:
    For ALL `d : Int` with `(x64LemireDivPlan d).valid = true` and ALL `x : Int`,
    `x64EvalLemireMod x (x64LemireDivPlan d) = Int.tmod x d`! -/
theorem x64EvalLemireMod_eq_tmod (d : Int) (hv : (x64LemireDivPlan d).valid = true) (x : Int) :
    x64EvalLemireMod x (x64LemireDivPlan d) = Int.tmod x d := by
  have hspec := x64LemireDivPlan_valid_spec d hv
  dsimp only at hspec
  have ⟨hdiv_eq, _, _, _, hdm1, _, _, _, _⟩ := hspec
  unfold x64EvalLemireMod
  simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  by_cases had1 : (x64LemireDivPlan d).absD = 1
  · simp only [had1, beq_self_eq_true, ↓reduceIte]
    have hd1 : d = 1 := by omega
    subst hd1
    exact (Int.tmod_one x).symm
  · simp only [show ((x64LemireDivPlan d).absD == 1) = false by simp [had1], Bool.false_eq_true, ↓reduceIte]
    rw [x64EvalLemireDiv_eq_tdiv d hv x, hdiv_eq, int_tmod_eq_sub_tdiv_mul]

/-- Exact division-remainder identity & remainder bound for `x64EvalLemireDiv` / `x64EvalLemireMod`. -/
theorem x64EvalLemire_div_mod_identity (d : Int) (hv : (x64LemireDivPlan d).valid = true) (x : Int) :
    x64EvalLemireDiv x (x64LemireDivPlan d) * d + x64EvalLemireMod x (x64LemireDivPlan d) = x ∧
    (x64EvalLemireMod x (x64LemireDivPlan d)).natAbs < d.natAbs := by
  have hspec := x64LemireDivPlan_valid_spec d hv
  dsimp only at hspec
  rw [x64EvalLemireDiv_eq_tdiv d hv x, x64EvalLemireMod_eq_tmod d hv x]
  exact ⟨int_tdiv_mul_add_tmod x d, int_natAbs_tmod_lt x d hspec.2.2.2.1⟩

/-! ============================================================================
    Part 5: Full-Range 64-Bit Signed Granlund-Montgomery Division & Modulo (`i64`)
    ============================================================================ -/

/-- Full-range 64-bit signed Granlund-Montgomery magic-multiplier specification for `d ≥ 3`.
    Note the strict inequality `2^(64 + s) < m * d`: as proven in our Part 8 negative control,
    exact equality `m * d = 2^(64 + s)` breaks negative multiples `x = -d` under `+ (x < 0 ? 1 : 0)`. -/
structure SignedMagicSpec64 (d m : Int) (s : Nat) : Prop where
  hd_ge3 : 3 ≤ d
  hm_pos : 0 < m
  hstrict : ((2 ^ (64 + s) : Nat) : Int) < m * d
  hupper : (m * d - ((2 ^ (64 + s) : Nat) : Int)) * ((2 ^ 63 : Nat) : Int) < ((2 ^ (64 + s) : Nat) : Int)

/-- Mathematical signed Granlund-Montgomery evaluation:
    floor-divides `x * m` by `2^(64 + s)` and adds `1` when `x < 0` (exact `Int.tdiv` sign fixup). -/
def evalSignedGM64 (x m : Int) (s : Nat) : Int :=
  let q0 := (x * m) / ((2 ^ (64 + s) : Nat) : Int)
  q0 + if x < 0 then 1 else 0

/-- Signed Granlund-Montgomery evaluation with signed `add-n` form when `2^63 ≤ m < 2^64`
    (`m_s = m - 2^64 < 0` fits in signed `i64`): `((x * m_s) / 2^64 + x) / 2^s + (if x < 0 then 1 else 0)`. -/
def evalSignedGMAddN64 (x m_s : Int) (s : Nat) : Int :=
  let t := (x * m_s) / ((2 ^ 64 : Nat) : Int) + x
  (t / ((2 ^ s : Nat) : Int)) + if x < 0 then 1 else 0

/-- Helper: floor division by `2^64` followed by floor division by `2^s` equals floor division by `2^(64 + s)`. -/
theorem int_ediv_ediv_pow2 (a : Int) (p q : Nat) :
    (a / ((2 ^ p : Nat) : Int)) / ((2 ^ q : Nat) : Int) = a / ((2 ^ (p + q) : Nat) : Int) := by
  have hmul : ((2 ^ (p + q) : Nat) : Int) = ((2 ^ p : Nat) : Int) * ((2 ^ q : Nat) : Int) := by
    rw [Nat.pow_add, Int.natCast_mul]
  rw [hmul, Int.ediv_ediv_of_nonneg (Int.natCast_nonneg _)]

/-- Exact equivalence between `evalSignedGMAddN64 x (m - 2^64) s` and `evalSignedGM64 x m s`. -/
theorem evalSignedGMAddN64_eq (x m : Int) (s : Nat) :
    evalSignedGMAddN64 x (m - ((2 ^ 64 : Nat) : Int)) s = evalSignedGM64 x m s := by
  unfold evalSignedGMAddN64 evalSignedGM64
  dsimp only
  have h264_ne : ((2 ^ 64 : Nat) : Int) ≠ 0 := by decide
  have hrew : x * (m - ((2 ^ 64 : Nat) : Int)) = ((2 ^ 64 : Nat) : Int) * (-x) + x * m := by
    rw [Int.mul_sub, Int.mul_neg, Int.mul_comm ((2 ^ 64 : Nat) : Int) x]
    omega
  rw [hrew, Int.mul_add_ediv_left _ _ h264_ne]
  have hcancel : -x + x * m / ((2 ^ 64 : Nat) : Int) + x = x * m / ((2 ^ 64 : Nat) : Int) := by omega
  rw [hcancel, int_ediv_ediv_pow2]

/-- Helper: for `0 ≤ x ≤ 2^63 - 1`, `evalSignedGM64 x m s = Int.tdiv x d`. -/
theorem signed_gm_div_nonneg {d m : Int} {s : Nat} (hspec : SignedMagicSpec64 d m s)
    (x : Int) (hx0 : 0 ≤ x) (hxhi : x ≤ I64_MAX_INT) :
    evalSignedGM64 x m s = Int.tdiv x d := by
  unfold evalSignedGM64
  have hnotneg : ¬ (x < 0) := by omega
  simp only [hnotneg, ↓reduceIte, Int.add_zero]
  have hd_pos : 0 < d := by have := hspec.hd_ge3; omega
  have hu : UnsignedMagicSpec 63 d.natAbs m.natAbs (s + 1) := by
    have hd_nat : (d.natAbs : Int) = d := Int.natAbs_of_nonneg (by omega)
    have hm_nat : (m.natAbs : Int) = m := Int.natAbs_of_nonneg (by have := hspec.hm_pos; omega)
    have hpow_eq : 63 + (s + 1) = 64 + s := by omega
    have hlo : ((2 ^ (64 + s) : Nat) : Int) ≤ ((m.natAbs * d.natAbs : Nat) : Int) := by
      rw [Int.natCast_mul, hm_nat, hd_nat]
      exact Int.le_of_lt hspec.hstrict
    have hlo_nat : 2 ^ (64 + s) ≤ m.natAbs * d.natAbs := Int.ofNat_le.mp hlo
    refine ⟨by omega, by rw [hpow_eq]; exact hlo_nat, ?_⟩
    rw [hpow_eq]
    have he_i : ((m.natAbs * d.natAbs - 2 ^ (64 + s) : Nat) : Int) =
        m * d - ((2 ^ (64 + s) : Nat) : Int) := by
      rw [Int.ofNat_sub hlo_nat, Int.natCast_mul, hm_nat, hd_nat]
    have hup_i : (((m.natAbs * d.natAbs - 2 ^ (64 + s)) * 2 ^ 63 : Nat) : Int) <
        ((2 ^ (64 + s) : Nat) : Int) := by
      rw [Int.natCast_mul, he_i]
      exact hspec.hupper
    have hup_nat : (m.natAbs * d.natAbs - 2 ^ (64 + s)) * 2 ^ 63 < 2 ^ (64 + s) :=
      Int.ofNat_lt.mp hup_i
    have hsub_le : (m.natAbs * d.natAbs - 2 ^ (64 + s)) * (2 ^ 63 - 1) ≤
        (m.natAbs * d.natAbs - 2 ^ (64 + s)) * 2 ^ 63 := Nat.mul_le_mul_left _ (by decide)
    exact Nat.lt_of_le_of_lt hsub_le hup_nat
  have hx_lt : x.natAbs < 2 ^ 63 := by unfold I64_MAX_INT at hxhi; omega
  have hdiv := unsigned_magic_div_sound hu x.natAbs hx_lt
  have hpow_eq : 63 + (s + 1) = 64 + s := by omega
  rw [hpow_eq] at hdiv
  have hx_cast : (x.natAbs : Int) = x := Int.natAbs_of_nonneg hx0
  have hm_cast : (m.natAbs : Int) = m := Int.natAbs_of_nonneg (by have := hspec.hm_pos; omega)
  have hd_cast : (d.natAbs : Int) = d := Int.natAbs_of_nonneg (by omega)
  rw [← hx_cast, ← hm_cast, ← hd_cast, ← Int.natCast_mul, ← Int.natCast_ediv, hdiv]
  simp [Int.tdiv]

/-- Helper: for negative `-2^63 ≤ x < 0` (including `INT64_MIN`!), `evalSignedGM64 x m s = Int.tdiv x d`. -/
theorem signed_gm_div_neg {d m : Int} {s : Nat} (hspec : SignedMagicSpec64 d m s)
    (x : Int) (hxlo : I64_MIN_INT ≤ x) (hxneg : x < 0) :
    evalSignedGM64 x m s = Int.tdiv x d := by
  unfold evalSignedGM64
  simp only [hxneg, ↓reduceIte]
  have hd_pos : 0 < d := by have := hspec.hd_ge3; omega
  have h2pos : (0 : Int) < ((2 ^ (64 + s) : Nat) : Int) := by have := Nat.two_pow_pos (64 + s); omega
  let P : Int := ((2 ^ (64 + s) : Nat) : Int)
  let e : Int := m * d - P
  have he_pos : 0 < e := by have := hspec.hstrict; omega
  let y : Int := -x
  have hy_pos : 1 ≤ y := by omega
  have hy_le : y ≤ ((2 ^ 63 : Nat) : Int) := by unfold I64_MIN_INT at hxlo; omega
  let q : Int := y / d
  let r : Int := y % d
  have hy_eq : y = q * d + r := by
    have := Int.emod_add_mul_ediv y d
    rw [Int.mul_comm] at this
    dsimp only [q, r]
    omega
  have hr_ge : 0 ≤ r := Int.emod_nonneg y (by omega)
  have hr_lt : r < d := Int.emod_lt_of_pos y hd_pos
  have htd : Int.tdiv x d = -q := by
    have hx_eq : x = -y := by omega
    rw [hx_eq, Int.neg_tdiv, Int.tdiv_eq_ediv_of_nonneg (by omega)]
  rw [htd]
  -- Prove `-(q + 1) * P ≤ x * m < -q * P`, equivalently `q * P < y * m ≤ (q + 1) * P`!
  have hye_lt : y * e < P := by
    have h1 : y * e ≤ ((2 ^ 63 : Nat) : Int) * e := Int.mul_le_mul_of_nonneg_right hy_le (by omega)
    have h2 : ((2 ^ 63 : Nat) : Int) * e = e * ((2 ^ 63 : Nat) : Int) := Int.mul_comm _ _
    have h3 : e * ((2 ^ 63 : Nat) : Int) < P := hspec.hupper
    omega
  have hye_pos : 0 < y * e := Int.mul_pos (by omega) he_pos
  have hymd : y * m * d = y * P + y * e := by
    have hmd : m * d = P + e := by omega
    rw [Int.mul_assoc, hmd, Int.mul_add]
  -- Strict lower bound: `q * P < y * m`
  have hgt_lo : q * P < y * m := by
    have hmul_lt : (q * P) * d < (y * m) * d := by
      have h1 : (q * P) * d = (q * d) * P := by rw [Int.mul_assoc, Int.mul_comm P d, ← Int.mul_assoc]
      have h2 : (q * d) * P ≤ y * P := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      omega
    exact Int.lt_of_mul_lt_mul_right hmul_lt (by omega)
  -- Strict upper bound: `y * m < (q + 1) * P`
  have hlt_hi : y * m < (q + 1) * P := by
    have hmul_lt : (y * m) * d < ((q + 1) * P) * d := by
      have hle_y : y ≤ q * d + (d - 1) := by omega
      have h1 : y * P ≤ (q * d + (d - 1)) * P := Int.mul_le_mul_of_nonneg_right hle_y (by omega)
      have h2 : (q * d + (d - 1)) * P + P = ((q + 1) * P) * d := by
        have h3 : q * d + (d - 1) + 1 = (q + 1) * d := by rw [Int.add_mul, Int.one_mul]; omega
        calc (q * d + (d - 1)) * P + P
            = (q * d + (d - 1) + 1) * P := by rw [Int.add_mul (q * d + (d - 1)) 1, Int.one_mul]
          _ = ((q + 1) * d) * P := by rw [h3]
          _ = ((q + 1) * P) * d := by rw [Int.mul_assoc, Int.mul_comm d P, ← Int.mul_assoc]
      omega
    exact Int.lt_of_mul_lt_mul_right hmul_lt (by omega)
  -- Therefore `(x * m) / P = -(q + 1)`, so `(x * m) / P + 1 = -q`!
  have hxm_eq : x * m = -(y * m) := by
    have hx_eq : x = -y := by omega
    rw [hx_eq, Int.neg_mul]
  have hq1P : (q + 1) * P = q * P + P := by rw [Int.add_mul, Int.one_mul]
  have hneg_q1P : (-(q + 1)) * P = -((q + 1) * P) := Int.neg_mul (q + 1) P
  have hrem_lo : 0 ≤ x * m - (-(q + 1)) * P := by
    rw [hxm_eq, hneg_q1P]; omega
  have hrem_hi : x * m - (-(q + 1)) * P < P := by
    rw [hxm_eq, hneg_q1P]; omega
  have hdecomp : x * m = P * (-(q + 1)) + (x * m - (-(q + 1)) * P) := by
    rw [Int.mul_comm P (-(q + 1))]; omega
  have hdiv_eq : (x * m) / P = -(q + 1) := by
    rw [hdecomp, Int.mul_add_ediv_left _ _ (by omega : P ≠ 0),
        Int.ediv_eq_zero_of_lt hrem_lo hrem_hi, Int.add_zero]
  change (x * m) / P + 1 = -q
  rw [hdiv_eq]
  omega

/-- Main full-range 64-bit signed Granlund-Montgomery theorem:
    For ALL `-2^63 ≤ x ≤ 2^63 - 1` (including `INT64_MIN`!), `evalSignedGM64 x m s = Int.tdiv x d`! -/
theorem signed_gm_div_sound {d m : Int} {s : Nat} (hspec : SignedMagicSpec64 d m s)
    (x : Int) (hx : InI64Range x) :
    evalSignedGM64 x m s = Int.tdiv x d := by
  by_cases hnn : 0 ≤ x
  · exact signed_gm_div_nonneg hspec x hnn hx.2
  · exact signed_gm_div_neg hspec x hx.1 (by omega)

/-- Full-range 64-bit signed Granlund-Montgomery modulo theorem: `x - q * d = Int.tmod x d`. -/
theorem signed_gm_mod_sound {d m : Int} {s : Nat} (hspec : SignedMagicSpec64 d m s)
    (x : Int) (hx : InI64Range x) :
    x - evalSignedGM64 x m s * d = Int.tmod x d := by
  rw [signed_gm_div_sound hspec x hx, int_tmod_eq_sub_tdiv_mul]

/-- Full-range 64-bit signed Granlund-Montgomery `add-n` form theorem (for `2^63 ≤ m < 2^64`). -/
theorem signed_gm_addn_div_sound {d m : Int} {s : Nat} (hspec : SignedMagicSpec64 d m s)
    (x : Int) (hx : InI64Range x) :
    evalSignedGMAddN64 x (m - ((2 ^ 64 : Nat) : Int)) s = Int.tdiv x d := by
  rw [evalSignedGMAddN64_eq]
  exact signed_gm_div_sound hspec x hx

/-- Negative constant divisor `-d` via sign negation: `-evalSignedGM64 x m s = Int.tdiv x (-d)`. -/
theorem signed_gm_neg_div_sound {d m : Int} {s : Nat} (hspec : SignedMagicSpec64 d m s)
    (x : Int) (hx : InI64Range x) :
    -(evalSignedGM64 x m s) = Int.tdiv x (-d) := by
  rw [signed_gm_div_sound hspec x hx, Int.tdiv_neg]

/-! ============================================================================
    Part 6: Dynamic Pow2 Unsigned Remainder, SSA Value Properties & Bounds Fold
    ============================================================================ -/

/-- Runtime outcome of dynamic unsigned remainder (either a 64-bit word or `#trap_div_zero`). -/
inductive DynUremOutcome where
  | ok (val : Word64)
  | trapDivZero
  deriving Repr, DecidableEq

/-- Emitter status for `x64_emit_dyn_urem_pow2_guarded` in `fast_rem_bounds.zed`. -/
inductive DynUremEmitResult where
  | emitted
  | cryptosafeForbidden
  | invalidReg
  deriving Repr, DecidableEq

/-- Register IDs matching x86-64 GPR encoding (`rax=0, rdx=2, rsp=4, r10=10, r11=11, ..., r15=15`). -/
def REG_RAX : Nat := 0
def REG_RDX : Nat := 2
def REG_RSP : Nat := 4
def REG_R10 : Nat := 10
def REG_R11 : Nat := 11
def REG_R15 : Nat := 15

/-- Exact mirror of `ok_gpr(r)` in `fast_rem_bounds.zed` (excludes `rsp`, `r10`, `r11`). -/
def okGpr (r : Nat) : Bool :=
  decide (r ≤ REG_R15) && decide (r ≠ REG_RSP) && decide (r ≠ REG_R10) && decide (r ≠ REG_R11)

/-- Exact mirror of the admission guard in `x64_emit_dyn_urem_pow2_guarded`. -/
def emitDynUremPow2Guarded (rA rD : Nat) (cryptosafe : Bool) : DynUremEmitResult :=
  if cryptosafe then
    .cryptosafeForbidden
  else if !okGpr rA || !okGpr rD || rA == rD ||
          rA == REG_RAX || rA == REG_RDX || rD == REG_RAX || rD == REG_RDX then
    .invalidReg
  else
    .emitted

/-- Reference semantics of trapping 64-bit unsigned remainder `a %u d`. -/
def refDynUrem64 (a d : Word64) : DynUremOutcome :=
  if d == (0 : Word64) then .trapDivZero
  else .ok (BitVec.ofNat 64 (a.toNat % d.toNat))

/-- Operational semantics of the lowered x86-64 fast-path sequence in `x64_emit_dyn_urem_pow2_guarded`:
    1. `test r_d, r_d; jnz nz_tgt; ud2 (trap_div_zero)`
    2. `lea r11, [r_d - 1]; mov r10, r_d; and r10, r11; jnz slow_tgt`
    3. Fast path: `mov rax, r_a; and rax, r11`
    4. Slow path: `a %u d`. -/
def execDynUremPow2FastPath (a d : Word64) : DynUremOutcome :=
  if d == (0 : Word64) then
    .trapDivZero
  else
    let r11 := d - (1 : Word64)
    let r10 := d &&& r11
    if r10 == (0 : Word64) then
      .ok (a &&& r11)
    else
      .ok (BitVec.ofNat 64 (a.toNat % d.toNat))

/-- Exact soundness of `x64_emit_dyn_urem_pow2_guarded`: for ALL `a d : Word64`,
    the power-of-2 fast path is bit-for-bit identical to trapping unsigned remainder! -/
theorem dyn_urem_pow2_sound (a d : Word64) :
    execDynUremPow2FastPath a d = refDynUrem64 a d := by
  unfold execDynUremPow2FastPath refDynUrem64
  by_cases hd0 : d == (0 : Word64)
  · simp only [hd0, ↓reduceIte]
  · simp only [hd0, Bool.false_eq_true, ↓reduceIte]
    have hd_ne : d.toNat ≠ 0 := by
      intro h0
      have : d = (0 : Word64) := BitVec.eq_of_toNat_eq h0
      exact hd0 (by simp [this])
    have hd_pos : 0 < d.toNat := Nat.pos_of_ne_zero hd_ne
    have hsub : (d - (1 : Word64)).toNat = d.toNat - 1 := by
      rw [BitVec.toNat_sub]
      have h1 : (1 : Word64).toNat = 1 := by decide
      have hlt := d.isLt
      rw [h1]
      omega
    by_cases hpow : (d &&& (d - (1 : Word64))) == (0 : Word64)
    · simp only [hpow, ↓reduceIte]
      have hand0 : d.toNat &&& (d.toNat - 1) = 0 := by
        have hEq : d &&& (d - (1 : Word64)) = (0 : Word64) := beq_iff_eq.mp hpow
        have hnat := congrArg BitVec.toNat hEq
        rw [BitVec.toNat_and, hsub] at hnat
        exact hnat
      have ⟨k, hk⟩ := eq_two_pow_of_and_pred_eq_zero d.toNat hd_pos hand0
      congr 1
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, hsub, hk, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat]
      have hmod_lt : a.toNat % 2 ^ k < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.mod_le _ _) a.isLt
      exact (Nat.mod_eq_of_lt hmod_lt).symm
    · simp only [hpow, Bool.false_eq_true, ↓reduceIte]

/-- `@cryptosafe` functions are strictly rejected by `x64_emit_dyn_urem_pow2_guarded`. -/
theorem emitDynUremPow2_cryptosafe_fail_closed (rA rD : Nat) :
    emitDynUremPow2Guarded rA rD true = .cryptosafeForbidden := rfl

/-- SSA instruction subset modeled for `x64_frb_value_props` in `fast_rem_bounds.zed`. -/
inductive FrbValueOp where
  | arg (v : Word64)
  | constI64 (c : Word64)
  | cmpBool (b : Bool)
  | andI64 (a0 a1 : Nat)
  | shrConst (a0 : Nat) (k : Nat)
  | popcnt (a0 : Nat)
  deriving Repr, DecidableEq

/-- Static SSA value properties `(isBool, isNonneg, isU31)` mirroring `x64_frb_value_props`. -/
structure ValProps where
  isBool : Bool
  isNonneg : Bool
  isU31 : Bool
  deriving Repr, DecidableEq

/-- Helper: concrete evaluation of a well-formed SSA prefix (each instruction references earlier indices). -/
def evalFrbValueOp (env : Nat → Word64) : FrbValueOp → Word64
  | .arg v => v
  | .constI64 c => c
  | .cmpBool b => if b then (1 : Word64) else (0 : Word64)
  | .andI64 a0 a1 => env a0 &&& env a1
  | .shrConst a0 k => env a0 >>> k
  | .popcnt a0 => BitVec.ofNat 64 (a0 % 65) -- bounded in `0..=64` (exact range of 64-bit popcnt/lzcnt/tzcnt)

/-- Abstract transfer function mirroring `x64_frb_value_props` in `fast_rem_bounds.zed`. -/
def transferValProps (consts : Nat → Option Word64) (u31Map : Nat → Bool) : FrbValueOp → ValProps
  | .arg _ => { isBool := false, isNonneg := false, isU31 := false }
  | .constI64 c =>
    let nn := decide (0 ≤ c.toInt)
    let u31 := nn && decide (c.toInt ≤ MAX_U31_INT)
    { isBool := false, isNonneg := nn, isU31 := u31 }
  | .cmpBool _ => { isBool := true, isNonneg := true, isU31 := true }
  | .andI64 a0 a1 =>
    let mc : Option Word64 :=
      match consts a1 with
      | some c => some c
      | none => consts a0
    let andC :=
      match mc with
      | some c => decide (0 ≤ c.toInt)
      | none => false
    let andU31 :=
      match mc with
      | some c => decide (0 ≤ c.toInt) && decide (c.toInt ≤ MAX_U31_INT)
      | none => false
    let ok31 := andU31 || u31Map a0 || u31Map a1
    { isBool := false, isNonneg := andC, isU31 := ok31 }
  | .shrConst _ k =>
    { isBool := false, isNonneg := decide (1 ≤ k), isU31 := decide (33 ≤ k) }
  | .popcnt _ => { isBool := false, isNonneg := true, isU31 := true }

/-- Semantic invariant of `ValProps` for a runtime `Word64` value `v`. -/
def ValPropsSound (p : ValProps) (v : Word64) : Prop :=
  (p.isBool = true → v = (0 : Word64) ∨ v = (1 : Word64)) ∧
  (p.isNonneg = true → 0 ≤ v.toInt) ∧
  (p.isU31 = true → 0 ≤ v.toInt ∧ v.toInt ≤ MAX_U31_INT)

/-- Helper: bitwise AND of two `Nat`s is `≤` both operands. -/
theorem nat_and_le_left (a b : Nat) : a &&& b ≤ a := by
  exact Nat.and_le_left

theorem nat_and_le_right (a b : Nat) : a &&& b ≤ b := by
  exact Nat.and_le_right

/-- Soundness of the abstract transfer function `transferValProps` matching `x64_frb_value_props`! -/
theorem transferValProps_sound (env : Nat → Word64) (consts : Nat → Option Word64) (u31Map : Nat → Bool)
    (hconsts : ∀ i c, consts i = some c → env i = c)
    (hu31 : ∀ i, u31Map i = true → 0 ≤ (env i).toInt ∧ (env i).toInt ≤ MAX_U31_INT)
    (op : FrbValueOp) :
    ValPropsSound (transferValProps consts u31Map op) (evalFrbValueOp env op) := by
  cases op with
  | arg v =>
    refine ⟨(fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h)⟩
  | constI64 c =>
    unfold transferValProps evalFrbValueOp ValPropsSound
    dsimp only
    refine ⟨(fun h => nomatch h), ?_, ?_⟩
    · intro h; exact of_decide_eq_true h
    · intro h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact h
  | cmpBool b =>
    unfold transferValProps evalFrbValueOp ValPropsSound
    cases b <;> dsimp only <;> refine ⟨fun _ => by simp, fun _ => by decide, fun _ => by decide⟩
  | andI64 a0 a1 =>
    unfold transferValProps evalFrbValueOp ValPropsSound
    dsimp only
    refine ⟨(fun h => nomatch h), ?_, ?_⟩
    · intro hnn
      have hle_lt63 : (env a0 &&& env a1).toNat < 2 ^ 63 := by
        rw [BitVec.toNat_and]
        cases hc1 : consts a1 with
        | some c =>
          rw [hc1] at hnn
          have hc_nn : 0 ≤ c.toInt := of_decide_eq_true hnn
          have hc_lt : c.toNat < 2 ^ 63 := (word64_nonneg_iff c).mp hc_nn
          have he1 : env a1 = c := hconsts a1 c hc1
          rw [he1]
          exact Nat.lt_of_le_of_lt (Nat.and_le_right) hc_lt
        | none =>
          rw [hc1] at hnn
          cases hc0 : consts a0 with
          | some c =>
            rw [hc0] at hnn
            have hc_nn : 0 ≤ c.toInt := of_decide_eq_true hnn
            have hc_lt : c.toNat < 2 ^ 63 := (word64_nonneg_iff c).mp hc_nn
            have he0 : env a0 = c := hconsts a0 c hc0
            rw [he0]
            exact Nat.lt_of_le_of_lt (Nat.and_le_left) hc_lt
          | none =>
            rw [hc0] at hnn; cases hnn
      exact (word64_nonneg_iff _).mpr hle_lt63
    · intro hu
      have hle_u31 : (env a0 &&& env a1).toNat ≤ MAX_U31_NAT := by
        rw [BitVec.toNat_and]
        simp only [Bool.or_eq_true] at hu
        rcases hu with (hand | hu0) | hu1
        · cases hc1 : consts a1 with
          | some c =>
            rw [hc1] at hand
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hand
            have hc_lt63 := (word64_nonneg_iff c).mp hand.1
            have hc_nat : c.toNat ≤ MAX_U31_NAT := by
              rw [word64_toInt_eq] at hand; simp only [hc_lt63, ↓reduceIte] at hand
              unfold MAX_U31_INT MAX_U31_NAT at *; omega
            rw [hconsts a1 c hc1]
            exact Nat.le_trans Nat.and_le_right hc_nat
          | none =>
            rw [hc1] at hand
            cases hc0 : consts a0 with
            | some c =>
              rw [hc0] at hand
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hand
              have hc_lt63 := (word64_nonneg_iff c).mp hand.1
              have hc_nat : c.toNat ≤ MAX_U31_NAT := by
                rw [word64_toInt_eq] at hand; simp only [hc_lt63, ↓reduceIte] at hand
                unfold MAX_U31_INT MAX_U31_NAT at *; omega
              rw [hconsts a0 c hc0]
              exact Nat.le_trans Nat.and_le_left hc_nat
            | none => rw [hc0] at hand; cases hand
        · have h0 := hu31 a0 hu0
          have h0_lt63 := (word64_nonneg_iff (env a0)).mp h0.1
          have h0_nat : (env a0).toNat ≤ MAX_U31_NAT := by
            rw [word64_toInt_eq] at h0; simp only [h0_lt63, ↓reduceIte] at h0
            unfold MAX_U31_INT MAX_U31_NAT at *; omega
          exact Nat.le_trans Nat.and_le_left h0_nat
        · have h1 := hu31 a1 hu1
          have h1_lt63 := (word64_nonneg_iff (env a1)).mp h1.1
          have h1_nat : (env a1).toNat ≤ MAX_U31_NAT := by
            rw [word64_toInt_eq] at h1; simp only [h1_lt63, ↓reduceIte] at h1
            unfold MAX_U31_INT MAX_U31_NAT at *; omega
          exact Nat.le_trans Nat.and_le_right h1_nat
      have hlt63 : (env a0 &&& env a1).toNat < 2 ^ 63 := by unfold MAX_U31_NAT at hle_u31; omega
      rw [word64_toInt_eq]; simp only [hlt63, ↓reduceIte]
      unfold MAX_U31_INT MAX_U31_NAT at *; omega
  | shrConst a0 k =>
    unfold transferValProps evalFrbValueOp ValPropsSound
    dsimp only
    refine ⟨(fun h => nomatch h), ?_, ?_⟩
    · intro hk1
      have hk : 1 ≤ k := of_decide_eq_true hk1
      have hlt63 : (env a0 >>> k).toNat < 2 ^ 63 := by
        rw [word64_ushr_toNat]
        have ha := (env a0).isLt
        have hpow : 2 ≤ 2 ^ k := by
          calc 2 = 2 ^ 1 := by decide
            _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
        have hdiv : (env a0).toNat / 2 ^ k ≤ (env a0).toNat / 2 :=
          Nat.div_le_div_left hpow (by decide)
        omega
      exact (word64_nonneg_iff _).mpr hlt63
    · intro hk33
      have hk : 33 ≤ k := of_decide_eq_true hk33
      have hle_u31 : (env a0 >>> k).toNat ≤ MAX_U31_NAT := by
        rw [word64_ushr_toNat]
        have ha := (env a0).isLt
        have hpow : 2 ^ 33 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
        have hdiv : (env a0).toNat / 2 ^ k ≤ (env a0).toNat / 2 ^ 33 :=
          Nat.div_le_div_left hpow (by decide)
        unfold MAX_U31_NAT; omega
      have hlt63 : (env a0 >>> k).toNat < 2 ^ 63 := by unfold MAX_U31_NAT at hle_u31; omega
      rw [word64_toInt_eq]; simp only [hlt63, ↓reduceIte]
      unfold MAX_U31_INT MAX_U31_NAT at *; omega
  | popcnt a0 =>
    unfold transferValProps evalFrbValueOp ValPropsSound
    dsimp only
    have hlt65 : a0 % 65 < 65 := Nat.mod_lt a0 (by decide)
    have hmod64 : (BitVec.ofNat 64 (a0 % 65)).toNat = a0 % 65 := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    have hlt63 : (BitVec.ofNat 64 (a0 % 65)).toNat < 2 ^ 63 := by rw [hmod64]; omega
    refine ⟨(fun h => nomatch h), ?_, ?_⟩
    · intro _; exact (word64_nonneg_iff _).mpr hlt63
    · intro _
      rw [word64_toInt_eq]; simp only [hlt63, ↓reduceIte]; rw [hmod64]
      unfold MAX_U31_INT; omega

/-- Single-compare unsigned bounds check folding (matching `x64_frb_match_bounds` when `lo = 0` and `hi ≥ 0`):
    `(0 ≤ x.toInt ∧ x.toInt < hi.toInt) ↔ x.ult hi = true`. -/
theorem frb_bounds_fold_zero_lt_iff (x hi : Word64) (hhi : 0 ≤ hi.toInt) :
    (0 ≤ x.toInt ∧ x.toInt < hi.toInt) ↔ x.ult hi = true := by
  rw [BitVec.ult_eq_decide, decide_eq_true_eq]
  have hhi_lt63 : hi.toNat < 2 ^ 63 := (word64_nonneg_iff hi).mp hhi
  have hx_lt := x.isLt
  rw [word64_toInt_eq, word64_toInt_eq]
  simp only [hhi_lt63, ↓reduceIte]
  by_cases hx63 : x.toNat < 2 ^ 63
  · simp only [hx63, ↓reduceIte]; omega
  · simp only [hx63, ↓reduceIte]; omega

/-- Single-compare unsigned bounds check folding for inclusive upper bound (`lo = 0, hi ≥ 0`):
    `(0 ≤ x.toInt ∧ x.toInt ≤ hi.toInt) ↔ x.ule hi = true`. -/
theorem frb_bounds_fold_zero_le_iff (x hi : Word64) (hhi : 0 ≤ hi.toInt) :
    (0 ≤ x.toInt ∧ x.toInt ≤ hi.toInt) ↔ x.ule hi = true := by
  rw [BitVec.ule_eq_decide, decide_eq_true_eq]
  have hhi_lt63 : hi.toNat < 2 ^ 63 := (word64_nonneg_iff hi).mp hhi
  have hx_lt := x.isLt
  rw [word64_toInt_eq, word64_toInt_eq]
  simp only [hhi_lt63, ↓reduceIte]
  by_cases hx63 : x.toNat < 2 ^ 63
  · simp only [hx63, ↓reduceIte]; omega
  · simp only [hx63, ↓reduceIte]; omega

/-- Shifted range single-compare unsigned bounds folding (matching `x64_frb_match_bounds` for constant
    `[lo, hi)` with `-2^61 ≤ lo ≤ hi ≤ 2^61`):
    `(lo ≤ x.toInt ∧ x.toInt < hi) ↔ (x - ofInt 64 lo).ult (ofInt 64 (hi - lo)) = true`. -/
theorem frb_bounds_fold_shifted_lt_iff (x : Word64) (lo hi : Int)
    (hlo : -HALF_P2_INT ≤ lo) (hhi : hi ≤ HALF_P2_INT) (hord : lo ≤ hi) :
    (lo ≤ x.toInt ∧ x.toInt < hi) ↔
      (x - BitVec.ofInt 64 lo).ult (BitVec.ofInt 64 (hi - lo)) = true := by
  rw [BitVec.ult_eq_decide, decide_eq_true_eq]
  have hspan_nonneg : 0 ≤ hi - lo := by omega
  have hspan_lt64 : hi - lo < (2 ^ 64 : Int) := by unfold HALF_P2_INT at *; omega
  have hspan_nat : (BitVec.ofInt 64 (hi - lo)).toNat = (hi - lo).toNat := by
    rw [BitVec.toNat_ofInt]
    have hm : (hi - lo) % ((2 ^ 64 : Nat) : Int) = hi - lo := Int.emod_eq_of_lt hspan_nonneg (by omega)
    rw [hm]
  have hsub_nat : (x - BitVec.ofInt 64 lo).toNat = ((x.toInt - lo) % ((2 ^ 64 : Nat) : Int)).toNat := by
    have hlo_eq : (BitVec.ofInt 64 lo).toNat = (lo % ((2 ^ 64 : Nat) : Int)).toNat := by
      rw [BitVec.toNat_ofInt]
    rw [BitVec.toNat_sub, hlo_eq]
    have hxlt := x.isLt
    have hxrange := word64_toInt_in_range x
    unfold InI64Range I64_MIN_INT I64_MAX_INT HALF_P2_INT at *
    rw [word64_toInt_eq]
    by_cases hx63 : x.toNat < 2 ^ 63 <;> by_cases hlo0 : 0 ≤ lo
    · simp only [hx63, ↓reduceIte]
      have hlm : lo % ((2 ^ 64 : Nat) : Int) = lo := Int.emod_eq_of_lt hlo0 (by omega)
      rw [hlm]
      by_cases hge : lo ≤ (x.toNat : Int)
      · have hm : ((x.toNat : Int) - lo) % ((2 ^ 64 : Nat) : Int) = (x.toNat : Int) - lo :=
          Int.emod_eq_of_lt (by omega) (by omega)
        rw [hm]; omega
      · have hrew : (x.toNat : Int) - lo = ((2 ^ 64 : Nat) : Int) * (-1) + (((2 ^ 64 : Nat) : Int) + (x.toNat : Int) - lo) := by omega
        rw [hrew, Int.mul_add_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
        omega
    · simp only [hx63, ↓reduceIte]
      have hrew_l : lo = ((2 ^ 64 : Nat) : Int) * (-1) + (((2 ^ 64 : Nat) : Int) + lo) := by omega
      have hlm : lo % ((2 ^ 64 : Nat) : Int) = ((2 ^ 64 : Nat) : Int) + lo := by
        conv => lhs; rw [hrew_l]
        rw [Int.mul_add_emod_self_left]
        exact Int.emod_eq_of_lt (by omega) (by omega)
      rw [hlm]
      have hm : ((x.toNat : Int) - lo) % ((2 ^ 64 : Nat) : Int) = (x.toNat : Int) - lo :=
        Int.emod_eq_of_lt (by omega) (by omega)
      rw [hm]; omega
    · simp only [hx63, ↓reduceIte]
      have hlm : lo % ((2 ^ 64 : Nat) : Int) = lo := Int.emod_eq_of_lt hlo0 (by omega)
      rw [hlm]
      have hrew : ((x.toNat : Int) - (2 ^ 64 : Int)) - lo =
          ((2 ^ 64 : Nat) : Int) * (-1) + ((x.toNat : Int) - lo) := by omega
      by_cases hge : lo ≤ (x.toNat : Int)
      · rw [hrew, Int.mul_add_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]; omega
      · have hrew2 : ((x.toNat : Int) - (2 ^ 64 : Int)) - lo =
            ((2 ^ 64 : Nat) : Int) * (-2) + (((2 ^ 64 : Nat) : Int) + (x.toNat : Int) - lo) := by omega
        rw [hrew2, Int.mul_add_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]; omega
    · simp only [hx63, ↓reduceIte]
      have hrew_l : lo = ((2 ^ 64 : Nat) : Int) * (-1) + (((2 ^ 64 : Nat) : Int) + lo) := by omega
      have hlm : lo % ((2 ^ 64 : Nat) : Int) = ((2 ^ 64 : Nat) : Int) + lo := by
        conv => lhs; rw [hrew_l]
        rw [Int.mul_add_emod_self_left]
        exact Int.emod_eq_of_lt (by omega) (by omega)
      rw [hlm]
      by_cases hge : (x.toNat : Int) - (2 ^ 64 : Int) ≥ lo
      · have hm : ((x.toNat : Int) - (2 ^ 64 : Int) - lo) % ((2 ^ 64 : Nat) : Int) =
            (x.toNat : Int) - (2 ^ 64 : Int) - lo := Int.emod_eq_of_lt (by omega) (by omega)
        rw [hm]; omega
      · have hrew : (x.toNat : Int) - (2 ^ 64 : Int) - lo =
            ((2 ^ 64 : Nat) : Int) * (-1) + ((x.toNat : Int) - lo) := by omega
        rw [hrew, Int.mul_add_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]; omega
  rw [hsub_nat, hspan_nat]
  have hxrange := word64_toInt_in_range x
  unfold InI64Range I64_MIN_INT I64_MAX_INT HALF_P2_INT at *
  by_cases hge : lo ≤ x.toInt
  · have hm : (x.toInt - lo) % ((2 ^ 64 : Nat) : Int) = x.toInt - lo :=
      Int.emod_eq_of_lt (by omega) (by omega)
    rw [hm]; omega
  · have hrew : x.toInt - lo = ((2 ^ 64 : Nat) : Int) * (-1) + (((2 ^ 64 : Nat) : Int) + x.toInt - lo) := by omega
    rw [hrew, Int.mul_add_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
    omega

/-! ============================================================================
    Part 7: CFG SSA IR Lowering Semantics & End-to-End Preservation
    (`frb_emit_divmod`, `frb_emit_diamond`, `x64_fast_rem_bounds_opt_ir`)
    ============================================================================ -/

/-- Constant division or remainder operation kind in Low-ZIR (`IR[#div]` / `IR[#mod]`). -/
inductive DivModKind where
  | sdiv
  | smod
  deriving Repr, DecidableEq

/-- Reference 64-bit signed truncating division / remainder semantics on `Word64`. -/
def evalSignedDivMod64 (kind : DivModKind) (x : Word64) (d : Int) : Word64 :=
  match kind with
  | .sdiv => BitVec.ofInt 64 (Int.tdiv x.toInt d)
  | .smod => BitVec.ofInt 64 (Int.tmod x.toInt d)

/-- Exact machine-word semantics of `frb_emit_divmod` in `zed/backend/x64_full/pipeline_opt_stages.zed`
    (all 3 straight-line paths: `pow2 && nonneg`, `pow2 && !nonneg` bias, and `u31`-Lemire multiply-shift). -/
def evalStraightDivMod64 (kind : DivModKind) (x : Word64) (p : LemireDivPlan) (nonneg : Bool) : Word64 :=
  if p.isPow2 && nonneg then
    match kind with
    | .smod => x &&& BitVec.ofNat 64 (p.absD - 1)
    | .sdiv =>
      let q0 := x >>> p.shift
      if p.isNeg then -q0 else q0
  else if p.isPow2 then
    match kind with
    | .smod => signedPow2BiasRem64 x p.shift
    | .sdiv =>
      let q0 := signedPow2BiasDiv64 x p.shift
      if p.isNeg then -q0 else q0
  else
    let pr := x * BitVec.ofNat 64 p.mult
    let q0 := pr >>> p.shift
    match kind with
    | .smod => x - q0 * BitVec.ofNat 64 p.absD
    | .sdiv => if p.isNeg then -q0 else q0

/-- Helper: `BitVec.ofInt 64 (-a) = -(BitVec.ofInt 64 a)` for all `a : Int`. -/
theorem word64_ofInt_neg (a : Int) : BitVec.ofInt 64 (-a) = -(BitVec.ofInt 64 a) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt, BitVec.toNat_neg, BitVec.toNat_ofInt]
  have h264 : (0 : Int) < ((2 ^ 64 : Nat) : Int) := by decide
  have hm_nn : 0 ≤ a % ((2 ^ 64 : Nat) : Int) := Int.emod_nonneg a (by omega)
  have hm_lt : a % ((2 ^ 64 : Nat) : Int) < ((2 ^ 64 : Nat) : Int) := Int.emod_lt_of_pos a h264
  by_cases h0 : a % ((2 ^ 64 : Nat) : Int) = 0
  · rw [h0]
    have hneg0 : (-a) % ((2 ^ 64 : Nat) : Int) = 0 := by
      have hdvd : ((2 ^ 64 : Nat) : Int) ∣ a := Int.dvd_of_emod_eq_zero h0
      exact Int.emod_eq_zero_of_dvd (Int.dvd_neg.mpr hdvd)
    rw [hneg0]; decide
  · have hpos : 0 < a % ((2 ^ 64 : Nat) : Int) := by omega
    have hq := Int.emod_add_mul_ediv a ((2 ^ 64 : Nat) : Int)
    have hneg_rew : -a = ((2 ^ 64 : Nat) : Int) * (-(a / ((2 ^ 64 : Nat) : Int)) - 1) +
        (((2 ^ 64 : Nat) : Int) - a % ((2 ^ 64 : Nat) : Int)) := by
      rw [Int.mul_sub, Int.mul_neg, Int.mul_one]; omega
    have hneg_mod : (-a) % ((2 ^ 64 : Nat) : Int) = ((2 ^ 64 : Nat) : Int) - a % ((2 ^ 64 : Nat) : Int) := by
      rw [hneg_rew, Int.mul_add_emod_self_left]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    rw [hneg_mod]
    omega

/-- Helper: `Int.tmod x (-d) = Int.tmod x d` (truncating remainder depends only on `|d|`). -/
theorem int_tmod_neg_right (x d : Int) : Int.tmod x (-d) = Int.tmod x d := by
  have h1 := int_tmod_eq_sub_tdiv_mul x (-d)
  have h2 := int_tmod_eq_sub_tdiv_mul x d
  rw [h1, h2, Int.tdiv_neg, Int.neg_mul_neg]

/-- Exact bit-for-bit soundness of `frb_emit_divmod` (`evalStraightDivMod64`) across ALL 3 paths! -/
theorem evalStraightDivMod64_sound (kind : DivModKind) (x : Word64) (d : Int) (nonneg : Bool)
    (hv : (x64LemireDivPlan d).valid = true)
    (hd2 : 2 ≤ (x64LemireDivPlan d).absD)
    (hnn_sound : nonneg = true → 0 ≤ x.toInt)
    (hguard : (x64LemireDivPlan d).isPow2 = true ∨ (0 ≤ x.toInt ∧ x.toInt ≤ MAX_U31_INT)) :
    evalStraightDivMod64 kind x (x64LemireDivPlan d) nonneg = evalSignedDivMod64 kind x d := by
  have hspec := x64LemireDivPlan_valid_spec d hv
  dsimp only at hspec
  have ⟨hdiv_eq, habs_eq, hneg_eq, hd0, hdm1, _, _, hp2, _⟩ := hspec
  have hd_signed : d = if (x64LemireDivPlan d).isNeg then -(((x64LemireDivPlan d).absD : Nat) : Int)
      else (((x64LemireDivPlan d).absD : Nat) : Int) := by
    rw [habs_eq, hneg_eq]
    by_cases hlt : d < 0
    · simp only [hlt, decide_true, ↓reduceIte]; omega
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]; omega
  unfold evalStraightDivMod64 evalSignedDivMod64
  by_cases hp2_nn : (x64LemireDivPlan d).isPow2 && nonneg
  · -- Path 1: power-of-2 with `nonneg = true` (`and (2^k - 1)` / `shr k`)
    simp only [hp2_nn, ↓reduceIte]
    simp only [Bool.and_eq_true] at hp2_nn
    have hp2_t : (x64LemireDivPlan d).isPow2 = true := hp2_nn.1
    have hnn_t : nonneg = true := hp2_nn.2
    have hx_nn : 0 ≤ x.toInt := hnn_sound hnn_t
    have hx_lt63 : x.toNat < 2 ^ 63 := (word64_nonneg_iff x).mp hx_nn
    have hx_cast : x.toInt = (x.toNat : Int) := by rw [word64_toInt_eq]; simp [hx_lt63]
    have ⟨had_pow, hsh_le⟩ := hp2 hp2_t
    cases kind with
    | smod =>
      apply BitVec.eq_of_toNat_eq
      rw [had_pow, word64_and_pow2_sub_one_toNat x (x64LemireDivPlan d).shift (by omega)]
      rw [BitVec.toNat_ofInt, hx_cast]
      conv => rhs; rw [hd_signed]
      cases hneg : (x64LemireDivPlan d).isNeg with
      | true =>
        simp only [↓reduceIte, int_tmod_neg_right]
        rw [had_pow]
        have htm : Int.tmod (x.toNat : Int) ((2 ^ (x64LemireDivPlan d).shift : Nat) : Int) =
            ((x.toNat % 2 ^ (x64LemireDivPlan d).shift : Nat) : Int) := rfl
        rw [htm]
        have hlt64 : x.toNat % 2 ^ (x64LemireDivPlan d).shift < 2 ^ 64 :=
          Nat.lt_of_le_of_lt (Nat.mod_le _ _) x.isLt
        rw [Int.emod_eq_of_lt (by omega) (by omega)]; rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [had_pow]
        have htm : Int.tmod (x.toNat : Int) ((2 ^ (x64LemireDivPlan d).shift : Nat) : Int) =
            ((x.toNat % 2 ^ (x64LemireDivPlan d).shift : Nat) : Int) := rfl
        rw [htm]
        have hlt64 : x.toNat % 2 ^ (x64LemireDivPlan d).shift < 2 ^ 64 :=
          Nat.lt_of_le_of_lt (Nat.mod_le _ _) x.isLt
        rw [Int.emod_eq_of_lt (by omega) (by omega)]; rfl
    | sdiv =>
      dsimp only
      have hq_nat : (x >>> (x64LemireDivPlan d).shift).toNat = x.toNat / 2 ^ (x64LemireDivPlan d).shift :=
        word64_ushr_toNat x (x64LemireDivPlan d).shift
      have hq_eq : x >>> (x64LemireDivPlan d).shift =
          BitVec.ofInt 64 ((x.toNat / 2 ^ (x64LemireDivPlan d).shift : Nat) : Int) := by
        apply BitVec.eq_of_toNat_eq
        rw [hq_nat, BitVec.toNat_ofInt]
        have hlt64 : x.toNat / 2 ^ (x64LemireDivPlan d).shift < 2 ^ 64 :=
          Nat.lt_of_le_of_lt (Nat.div_le_self _ _) x.isLt
        rw [Int.emod_eq_of_lt (by omega) (by omega)]; rfl
      rw [hx_cast]
      conv => rhs; rw [hd_signed]
      cases hneg : (x64LemireDivPlan d).isNeg with
      | true =>
        simp only [↓reduceIte, Int.tdiv_neg]
        rw [had_pow, hq_eq, ← word64_ofInt_neg]; rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [had_pow, hq_eq]; rfl
  · -- Not `(p.isPow2 && nonneg)`
    simp only [hp2_nn, Bool.false_eq_true, ↓reduceIte]
    by_cases hp2_t : (x64LemireDivPlan d).isPow2 = true
    · -- Path 2: signed power-of-2 with negative-dividend bias!
      simp only [hp2_t, ↓reduceIte]
      have ⟨had_pow, hsh_le⟩ := hp2 hp2_t
      have hsh_ge1 : 1 ≤ (x64LemireDivPlan d).shift := by
        cases hs : (x64LemireDivPlan d).shift with
        | zero => rw [hs] at had_pow; simp at had_pow; omega
        | succ s' => omega
      cases kind with
      | smod =>
        apply BitVec.eq_of_toInt_eq
        rw [signedPow2BiasRem64_sound x (x64LemireDivPlan d).shift hsh_ge1 hsh_le]
        conv => rhs; rw [hd_signed]
        have hrem_in : InI64Range (Int.tmod x.toInt ((2 ^ (x64LemireDivPlan d).shift : Nat) : Int)) := by
          unfold InI64Range I64_MIN_INT I64_MAX_INT
          have hpow_le : 2 ^ (x64LemireDivPlan d).shift ≤ 2 ^ 62 := Nat.pow_le_pow_right (by decide) hsh_le
          have hpk : 0 < 2 ^ (x64LemireDivPlan d).shift := Nat.two_pow_pos _
          have hlt := int_natAbs_tmod_lt x.toInt ((2 ^ (x64LemireDivPlan d).shift : Nat) : Int) (by omega)
          simp only [Int.natAbs_natCast] at hlt
          omega
        cases hneg : (x64LemireDivPlan d).isNeg with
        | true =>
          simp only [↓reduceIte, int_tmod_neg_right]
          rw [had_pow, BitVec.toInt_ofInt]
          exact (Int.bmod_eq_of_le (by unfold InI64Range I64_MIN_INT at hrem_in; omega)
            (by unfold InI64Range I64_MAX_INT at hrem_in; omega)).symm
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [had_pow, BitVec.toInt_ofInt]
          exact (Int.bmod_eq_of_le (by unfold InI64Range I64_MIN_INT at hrem_in; omega)
            (by unfold InI64Range I64_MAX_INT at hrem_in; omega)).symm
      | sdiv =>
        dsimp only
        have hdiv_s := signedPow2BiasDiv64_sound x (x64LemireDivPlan d).shift hsh_ge1 hsh_le
        have hq_eq : signedPow2BiasDiv64 x (x64LemireDivPlan d).shift =
            BitVec.ofInt 64 (Int.tdiv x.toInt ((2 ^ (x64LemireDivPlan d).shift : Nat) : Int)) := by
          apply BitVec.eq_of_toInt_eq
          rw [hdiv_s, BitVec.toInt_ofInt]
          have hrange := word64_toInt_in_range (signedPow2BiasDiv64 x (x64LemireDivPlan d).shift)
          rw [hdiv_s] at hrange
          unfold InI64Range I64_MIN_INT I64_MAX_INT at hrange
          exact (Int.bmod_eq_of_le (by omega) (by omega)).symm
        conv => rhs; rw [hd_signed]
        cases hneg : (x64LemireDivPlan d).isNeg with
        | true =>
          simp only [↓reduceIte, Int.tdiv_neg]
          rw [had_pow, hq_eq, ← word64_ofInt_neg]
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [had_pow]
          exact hq_eq
    · -- Path 3: non-power-of-2 Lemire multiply-shift with `0 ≤ x ≤ MAX_U31`!
      have hp2_f : (x64LemireDivPlan d).isPow2 = false := by
        cases h : (x64LemireDivPlan d).isPow2 with | true => exact absurd h hp2_t | false => rfl
      simp only [hp2_f, Bool.false_eq_true, ↓reduceIte]
      have hx_bounds : 0 ≤ x.toInt ∧ x.toInt ≤ MAX_U31_INT := by
        rcases hguard with h1 | h2
        · exact absurd h1 hp2_t
        · exact h2
      have hx_lt63 : x.toNat < 2 ^ 63 := (word64_nonneg_iff x).mp hx_bounds.1
      have hx_cast : x.toInt = (x.toNat : Int) := by rw [word64_toInt_eq]; simp [hx_lt63]
      have hx_u31 : x.toNat ≤ MAX_U31_NAT := by
        rw [hx_cast] at hx_bounds; unfold MAX_U31_INT MAX_U31_NAT at *; omega
      have hno_ovf : x.toNat * (x64LemireDivPlan d).mult < 2 ^ 63 :=
        x64LemireDivPlan_mul_no_i64_overflow d hv hp2_f x.toNat hx_u31
      have hpm_lt64 : (x64LemireDivPlan d).mult < 2 ^ 64 := by
        have h1 := x64LemireDivPlan_mul_no_i64_overflow d hv hp2_f 1 (by decide)
        simp only [Nat.one_mul] at h1; omega
      have hpr_nat : (x * BitVec.ofNat 64 (x64LemireDivPlan d).mult).toNat = x.toNat * (x64LemireDivPlan d).mult := by
        rw [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpm_lt64,
            Nat.mod_eq_of_lt (by omega : x.toNat * (x64LemireDivPlan d).mult < 2 ^ 64)]
      have hfast := x64LemireDivPlan_fast_path_div_exact d hv x.toNat hx_u31
      dsimp only at hfast
      rw [hp2_f] at hfast
      simp only [Bool.false_eq_true, ↓reduceIte] at hfast
      have hq0_nat : ((x * BitVec.ofNat 64 (x64LemireDivPlan d).mult) >>> (x64LemireDivPlan d).shift).toNat =
          x.toNat / (x64LemireDivPlan d).absD := by
        rw [word64_ushr_toNat, hpr_nat, ← Nat.shiftRight_eq_div_pow]
        exact hfast
      have hq0_eq : (x * BitVec.ofNat 64 (x64LemireDivPlan d).mult) >>> (x64LemireDivPlan d).shift =
          BitVec.ofInt 64 ((x.toNat / (x64LemireDivPlan d).absD : Nat) : Int) := by
        apply BitVec.eq_of_toNat_eq
        rw [hq0_nat, BitVec.toNat_ofInt]
        have hlt64 : x.toNat / (x64LemireDivPlan d).absD < 2 ^ 64 :=
          Nat.lt_of_le_of_lt (Nat.div_le_self _ _) x.isLt
        rw [Int.emod_eq_of_lt (by omega) (by omega)]; rfl
      cases kind with
      | smod =>
        dsimp only
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub, BitVec.toNat_mul, hq0_nat, BitVec.toNat_ofNat]
        have had_lt64 : (x64LemireDivPlan d).absD < 2 ^ 64 := by
          have := hspec.2.2.2.2.2.2.1; unfold MAX_P2_NAT at this; omega
        rw [Nat.mod_eq_of_lt had_lt64]
        have hqd_le : (x.toNat / (x64LemireDivPlan d).absD) * (x64LemireDivPlan d).absD ≤ x.toNat :=
          Nat.div_mul_le_self x.toNat _
        have hqd_lt64 : (x.toNat / (x64LemireDivPlan d).absD) * (x64LemireDivPlan d).absD < 2 ^ 64 :=
          Nat.lt_of_le_of_lt hqd_le x.isLt
        rw [Nat.mod_eq_of_lt hqd_lt64]
        have hsub_eq : (2 ^ 64 - x.toNat / (x64LemireDivPlan d).absD * (x64LemireDivPlan d).absD + x.toNat) % 2 ^ 64 =
            x.toNat % (x64LemireDivPlan d).absD := by
          have hdm := Nat.div_add_mod x.toNat (x64LemireDivPlan d).absD
          rw [Nat.mul_comm] at hdm
          have hrem_lt64 : x.toNat % (x64LemireDivPlan d).absD < 2 ^ 64 :=
            Nat.lt_of_le_of_lt (Nat.mod_le _ _) x.isLt
          omega
        rw [hsub_eq, BitVec.toNat_ofInt, hx_cast]
        conv => rhs; rw [hd_signed]
        cases hneg : (x64LemireDivPlan d).isNeg with
        | true =>
          simp only [↓reduceIte, int_tmod_neg_right]
          have htm : Int.tmod (x.toNat : Int) (((x64LemireDivPlan d).absD : Nat) : Int) =
              ((x.toNat % (x64LemireDivPlan d).absD : Nat) : Int) := rfl
          rw [htm]
          have hrem_lt64 : x.toNat % (x64LemireDivPlan d).absD < 2 ^ 64 :=
            Nat.lt_of_le_of_lt (Nat.mod_le _ _) x.isLt
          rw [Int.emod_eq_of_lt (by omega) (by omega)]; rfl
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have htm : Int.tmod (x.toNat : Int) (((x64LemireDivPlan d).absD : Nat) : Int) =
              ((x.toNat % (x64LemireDivPlan d).absD : Nat) : Int) := rfl
          rw [htm]
          have hrem_lt64 : x.toNat % (x64LemireDivPlan d).absD < 2 ^ 64 :=
            Nat.lt_of_le_of_lt (Nat.mod_le _ _) x.isLt
          rw [Int.emod_eq_of_lt (by omega) (by omega)]; rfl
      | sdiv =>
        dsimp only
        rw [hx_cast]
        conv => rhs; rw [hd_signed]
        cases hneg : (x64LemireDivPlan d).isNeg with
        | true =>
          simp only [↓reduceIte, Int.tdiv_neg]
          rw [hq0_eq, ← word64_ofInt_neg]; rfl
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact hq0_eq

/-- Block IDs of the 4-block RPO-ordered Lemire fast/slow diamond (`frb_emit_diamond`). -/
inductive DiamondBlockId where
  | bPre
  | bFast
  | bSlow
  | bJoin
  deriving Repr, DecidableEq

/-- Trace of which branch (`bFast` vs `bSlow`) the guarded Lemire diamond takes for input `x`. -/
def diamondBranchTaken (x : Word64) : DiamondBlockId :=
  if (branchlessAbs64 x).ule (BitVec.ofNat 64 MAX_U31_NAT) then .bFast else .bSlow

/-- Exact machine-word semantics of the 4-block guarded Lemire fast/slow diamond (`frb_emit_diamond` in
    `zed/backend/x64_full/pipeline_opt_stages.zed`):
    - `bPre`: `sg = sar(x, 63); ax = (x ^^^ sg) - sg; ok = ax ≤u MAX_U31; br_if ok, bFast, bSlow`
    - `bFast`: `qa = if isPow2 then ax >>> shift else (ax * mult) >>> shift`;
               `q0 = (qa ^^^ sg) - sg`;
               `fres = if mod then x - q0 * absD else if isNeg then -q0 else q0`
    - `bSlow`: `sres = evalSignedDivMod64 kind x p.divisor`
    - `bJoin`: merges via `block_param`. -/
def evalGuardedDiamond64 (kind : DivModKind) (x : Word64) (p : LemireDivPlan) : Word64 :=
  let sg := x.sshiftRight 63
  let ax := (x ^^^ sg) - sg
  if ax.ule (BitVec.ofNat 64 MAX_U31_NAT) then
    let qa :=
      if p.isPow2 then
        ax >>> p.shift
      else
        (ax * BitVec.ofNat 64 p.mult) >>> p.shift
    let q0 := (qa ^^^ sg) - sg
    match kind with
    | .smod => x - q0 * BitVec.ofNat 64 p.absD
    | .sdiv => if p.isNeg then -q0 else q0
  else
    evalSignedDivMod64 kind x p.divisor

/-- Main end-to-end soundness theorem for the 4-block guarded Lemire fast/slow diamond (`frb_emit_diamond`):
    For ALL `d : Int` with `(x64LemireDivPlan d).valid = true` and ALL 64-bit `x : Word64`
    (including negative numbers, large `|x| > 2^31 - 1`, and `INT64_MIN`!),
    `evalGuardedDiamond64 kind x (x64LemireDivPlan d) = evalSignedDivMod64 kind x d`! -/
theorem evalGuardedDiamond64_sound (kind : DivModKind) (x : Word64) (d : Int)
    (hv : (x64LemireDivPlan d).valid = true) :
    evalGuardedDiamond64 kind x (x64LemireDivPlan d) = evalSignedDivMod64 kind x d := by
  have hspec := x64LemireDivPlan_valid_spec d hv
  dsimp only at hspec
  have ⟨hdiv_eq, habs_eq, hneg_eq, hd0, hdm1, had_pos, had_le, hp2, _⟩ := hspec
  let p := x64LemireDivPlan d
  unfold evalGuardedDiamond64
  dsimp only
  change (if (branchlessAbs64 x).ule (BitVec.ofNat 64 MAX_U31_NAT) then _ else _) = _
  by_cases hfast_cond : (branchlessAbs64 x).ule (BitVec.ofNat 64 MAX_U31_NAT) = true
  · simp only [hfast_cond, ↓reduceIte]
    have hax_u31 : x.toInt.natAbs ≤ MAX_U31_NAT := (branchlessAbs64_ule_max_u31_iff x).mp hfast_cond
    have hax_nat : (branchlessAbs64 x).toNat = x.toInt.natAbs := branchlessAbs64_toNat x
    -- Prove `qa.toNat = x.toInt.natAbs / p.absD` on both pow2 and non-pow2 fast paths!
    have hqa_nat : (if p.isPow2 then branchlessAbs64 x >>> p.shift
        else (branchlessAbs64 x * BitVec.ofNat 64 p.mult) >>> p.shift).toNat = x.toInt.natAbs / p.absD := by
      cases hp : p.isPow2 with
      | true =>
        simp only [↓reduceIte]
        have ⟨had_pow, _⟩ := hp2 hp
        rw [word64_ushr_toNat, hax_nat, ← had_pow]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hno_ovf : x.toInt.natAbs * p.mult < 2 ^ 63 :=
          x64LemireDivPlan_mul_no_i64_overflow d hv hp x.toInt.natAbs hax_u31
        have hpm_lt64 : p.mult < 2 ^ 64 := by
          have h1 := x64LemireDivPlan_mul_no_i64_overflow d hv hp 1 (by decide)
          simp only [Nat.one_mul] at h1; dsimp only [p]; omega
        have hpr_nat : (branchlessAbs64 x * BitVec.ofNat 64 p.mult).toNat = x.toInt.natAbs * p.mult := by
          rw [BitVec.toNat_mul, hax_nat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpm_lt64,
              Nat.mod_eq_of_lt (by omega : x.toInt.natAbs * p.mult < 2 ^ 64)]
        have hfast := x64LemireDivPlan_fast_path_div_exact d hv x.toInt.natAbs hax_u31
        dsimp only at hfast
        rw [hp] at hfast
        simp only [Bool.false_eq_true, ↓reduceIte] at hfast
        rw [word64_ushr_toNat, hpr_nat, ← Nat.shiftRight_eq_div_pow]
        exact hfast
    let qaVal := x.toInt.natAbs / p.absD
    have hqa_le_u31 : qaVal ≤ MAX_U31_NAT := Nat.le_trans (Nat.div_le_self _ _) hax_u31
    have hqa_bv : (if p.isPow2 then branchlessAbs64 x >>> p.shift
        else (branchlessAbs64 x * BitVec.ofNat 64 p.mult) >>> p.shift) = BitVec.ofNat 64 qaVal := by
      apply BitVec.eq_of_toNat_eq
      rw [hqa_nat, BitVec.toNat_ofNat]
      have hlt64 : qaVal < 2 ^ 64 := by unfold MAX_U31_NAT at hqa_le_u31; omega
      exact (Nat.mod_eq_of_lt hlt64).symm
    change (match kind with
      | .smod => x - branchlessApplySign64 (if p.isPow2 then branchlessAbs64 x >>> p.shift
          else (branchlessAbs64 x * BitVec.ofNat 64 p.mult) >>> p.shift) (x.sshiftRight 63) * BitVec.ofNat 64 p.absD
      | .sdiv => if p.isNeg then -(branchlessApplySign64 (if p.isPow2 then branchlessAbs64 x >>> p.shift
          else (branchlessAbs64 x * BitVec.ofNat 64 p.mult) >>> p.shift) (x.sshiftRight 63))
        else branchlessApplySign64 (if p.isPow2 then branchlessAbs64 x >>> p.shift
          else (branchlessAbs64 x * BitVec.ofNat 64 p.mult) >>> p.shift) (x.sshiftRight 63)) = _
    rw [hqa_bv]
    -- Now `q0 = branchlessApplySign64 (BitVec.ofNat 64 qaVal) (x.sshiftRight 63)` has `.toInt = Int.tdiv x.toInt p.absD`!
    have hq0_int : (branchlessApplySign64 (BitVec.ofNat 64 qaVal) (x.sshiftRight 63)).toInt =
        Int.tdiv x.toInt ((p.absD : Nat) : Int) := by
      rw [branchlessApplySign64_toInt x qaVal hqa_le_u31, int_tdiv_eq_sign_natAbs]
      have hnot_dneg : ¬ (((p.absD : Nat) : Int) < 0) := by omega
      simp only [Int.natAbs_natCast, hnot_dneg, decide_false, Bool.bne_false]
      by_cases hnn : 0 ≤ x.toInt
      · have hnotlt : ¬ (x.toInt < 0) := by omega
        simp [hnn, hnotlt, qaVal]
      · have hlt : x.toInt < 0 := by omega
        simp [hnn, hlt, qaVal]
    have hq0_bv : branchlessApplySign64 (BitVec.ofNat 64 qaVal) (x.sshiftRight 63) =
        BitVec.ofInt 64 (Int.tdiv x.toInt ((p.absD : Nat) : Int)) := by
      apply BitVec.eq_of_toInt_eq
      rw [hq0_int, BitVec.toInt_ofInt]
      have hrange := word64_toInt_in_range (branchlessApplySign64 (BitVec.ofNat 64 qaVal) (x.sshiftRight 63))
      rw [hq0_int] at hrange
      unfold InI64Range I64_MIN_INT I64_MAX_INT at hrange
      exact (Int.bmod_eq_of_le (by omega) (by omega)).symm
    have hd_signed : d = if p.isNeg then -((p.absD : Nat) : Int) else ((p.absD : Nat) : Int) := by
      dsimp only [p]; rw [habs_eq, hneg_eq]
      by_cases hlt : d < 0
      · simp only [hlt, decide_true, ↓reduceIte]; omega
      · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]; omega
    cases kind with
    | sdiv =>
      unfold evalSignedDivMod64
      change (if p.isNeg then -(branchlessApplySign64 (BitVec.ofNat 64 qaVal) (x.sshiftRight 63))
        else branchlessApplySign64 (BitVec.ofNat 64 qaVal) (x.sshiftRight 63)) = _
      rw [hq0_bv, hd_signed]
      cases hneg : p.isNeg with
      | true =>
        simp only [↓reduceIte, Int.tdiv_neg]
        exact (word64_ofInt_neg _).symm
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
    | smod =>
      unfold evalSignedDivMod64
      change x - branchlessApplySign64 (BitVec.ofNat 64 qaVal) (x.sshiftRight 63) * BitVec.ofNat 64 p.absD = _
      rw [hq0_bv]
      -- Both sides equal `BitVec.ofInt 64 (x.toInt - tdiv x |d| * |d|)` because `BitVec.ofInt 64` is a ring homomorphism!
      have hx_ofInt : x = BitVec.ofInt 64 x.toInt := BitVec.ofInt_toInt.symm
      have had_ofInt : BitVec.ofNat 64 p.absD = BitVec.ofInt 64 ((p.absD : Nat) : Int) := rfl
      rw [had_ofInt]
      have hring : x - BitVec.ofInt 64 (Int.tdiv x.toInt ((p.absD : Nat) : Int)) * BitVec.ofInt 64 ((p.absD : Nat) : Int) =
          BitVec.ofInt 64 (x.toInt - Int.tdiv x.toInt ((p.absD : Nat) : Int) * ((p.absD : Nat) : Int)) := by
        rw [← BitVec.ofInt_mul, BitVec.sub_eq_add_neg, ← word64_ofInt_neg, Int.sub_eq_add_neg]
        conv => lhs; arg 1; rw [hx_ofInt]
        rw [← BitVec.ofInt_add]
      rw [hring, ← int_tmod_eq_sub_tdiv_mul, hd_signed]
      cases hneg : p.isNeg with
      | true => simp only [↓reduceIte, int_tmod_neg_right]
      | false => simp only [Bool.false_eq_true, ↓reduceIte]
  · -- Slow path: `bSlow` executes `evalSignedDivMod64 kind x p.divisor` directly!
    simp only [hfast_cond, Bool.false_eq_true, ↓reduceIte, hdiv_eq]

/-- Top-level pass representation mirroring `x64_fast_rem_bounds_opt_ir` in `pipeline_opt_stages.zed`. -/
structure DivModSite where
  kind : DivModKind
  divisor : Int
  isSecret : Bool
  nonnegProven : Bool
  u31Proven : Bool
  deriving Repr, DecidableEq

/-- Lowering strategy selected by `x64_fast_rem_bounds_opt_ir` for one constant `div`/`mod` site. -/
inductive LoweredSite where
  | unchanged (site : DivModSite)
  | constId (kind : DivModKind)
  | straightLine (kind : DivModKind) (plan : LemireDivPlan) (nonneg : Bool)
  | guardedDiamond (kind : DivModKind) (plan : LemireDivPlan)
  deriving Repr, DecidableEq

/-- Exact mirror of `x64_fast_rem_bounds_opt_ir`'s decision logic on one constant `div`/`mod` site. -/
def lowerFastRemSite (fnCryptosafe : Bool) (site : DivModSite) : LoweredSite :=
  if fnCryptosafe || site.isSecret then
    .unchanged site
  else
    let p := x64LemireDivPlan site.divisor
    if !p.valid then
      .unchanged site
    else if p.absD == 1 then
      .constId site.kind
    else if p.isPow2 || site.u31Proven then
      .straightLine site.kind p site.nonnegProven
    else
      .guardedDiamond site.kind p

/-- Operational evaluation of a `LoweredSite` on runtime operand `x : Word64`. -/
def evalLoweredSite (x : Word64) : LoweredSite → Word64
  | .unchanged site => evalSignedDivMod64 site.kind x site.divisor
  | .constId .sdiv => x
  | .constId .smod => (0 : Word64)
  | .straightLine kind p nonneg => evalStraightDivMod64 kind x p nonneg
  | .guardedDiamond kind p => evalGuardedDiamond64 kind x p

/-- `@cryptosafe` functions are strictly untouched by `lowerFastRemSite` (zero secret-dependent branches). -/
theorem lowerFastRemSite_cryptosafe_unchanged (site : DivModSite) :
    lowerFastRemSite true site = .unchanged site := rfl

/-- `#secret`-tainted instructions are strictly untouched by `lowerFastRemSite`. -/
theorem lowerFastRemSite_secret_unchanged (fnCryptosafe : Bool) (site : DivModSite)
    (hsec : site.isSecret = true) :
    lowerFastRemSite fnCryptosafe site = .unchanged site := by
  unfold lowerFastRemSite
  simp [hsec]

/-- End-to-end preservation theorem for `x64_fast_rem_bounds_opt_ir` (`lowerFastRemSite`):
    For EVERY `DivModSite`, EVERY `fnCryptosafe : Bool`, and EVERY runtime `x : Word64` satisfying
    the static value-property invariants (`nonnegProven`, `u31Proven`), the lowered sequence produces
    the EXACT same 64-bit word as the original `div`/`mod` instruction! -/
theorem lowerFastRemSite_end_to_end_sound (fnCryptosafe : Bool) (site : DivModSite) (x : Word64)
    (hnn : site.nonnegProven = true → 0 ≤ x.toInt)
    (hu31 : site.u31Proven = true → 0 ≤ x.toInt ∧ x.toInt ≤ MAX_U31_INT) :
    evalLoweredSite x (lowerFastRemSite fnCryptosafe site) =
      evalSignedDivMod64 site.kind x site.divisor := by
  unfold lowerFastRemSite
  by_cases hcs : fnCryptosafe || site.isSecret
  · simp [hcs, evalLoweredSite]
  · simp only [hcs, Bool.false_eq_true, ↓reduceIte]
    by_cases hv : (x64LemireDivPlan site.divisor).valid = true
    · simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hspec := x64LemireDivPlan_valid_spec site.divisor hv
      dsimp only at hspec
      by_cases had1 : (x64LemireDivPlan site.divisor).absD = 1
      · simp only [had1, beq_self_eq_true, ↓reduceIte]
        have hd1 : site.divisor = 1 := by omega
        rw [hd1]
        cases site.kind with
        | sdiv =>
          simp only [evalLoweredSite, evalSignedDivMod64, Int.tdiv_one]
          exact BitVec.ofInt_toInt.symm
        | smod =>
          simp only [evalLoweredSite, evalSignedDivMod64, Int.tmod_one]
          rfl
      · have hd2 : 2 ≤ (x64LemireDivPlan site.divisor).absD := by omega
        simp only [show ((x64LemireDivPlan site.divisor).absD == 1) = false by simp [had1],
                   Bool.false_eq_true, ↓reduceIte]
        by_cases hstr : (x64LemireDivPlan site.divisor).isPow2 || site.u31Proven
        · simp only [hstr, ↓reduceIte, evalLoweredSite]
          have hguard : (x64LemireDivPlan site.divisor).isPow2 = true ∨ (0 ≤ x.toInt ∧ x.toInt ≤ MAX_U31_INT) := by
            simp only [Bool.or_eq_true] at hstr
            rcases hstr with h1 | h2
            · exact Or.inl h1
            · exact Or.inr (hu31 h2)
          exact evalStraightDivMod64_sound site.kind x site.divisor site.nonnegProven hv hd2 hnn hguard
        · simp only [hstr, Bool.false_eq_true, ↓reduceIte, evalLoweredSite]
          exact evalGuardedDiamond64_sound site.kind x site.divisor hv
    · simp only [hv, Bool.not_false, ↓reduceIte, evalLoweredSite]

/-! ============================================================================
    Part 8: Constructive Negative-Control Counterexample Theorems (`¬ ...`)
    ============================================================================ -/

/-- Negative Control 1: Zero divisor `d = 0` admits NO valid `UnsignedMagicSpec`. -/
theorem neg_ctrl_divisor_zero_no_magic :
    ¬ (∃ m s : Nat, UnsignedMagicSpec 64 0 m s) := by
  rintro ⟨m, s, h⟩
  have := h.hd_pos
  omega

/-- Negative Control 2: `d = -1` overflows signed 64-bit range at `INT64_MIN`
    (`(-2^63) / (-1) = 2^63 > 2^63 - 1`), proving why `x64LemireDivPlan (-1)` must fail closed. -/
theorem neg_ctrl_divisor_neg_one_int64_min_overflow :
    ¬ InI64Range (Int.tdiv I64_MIN_INT (-1)) := by
  unfold InI64Range I64_MIN_INT I64_MAX_INT
  decide

/-- Negative Control 3: Omitting the `ax ≤ 2^31 - 1` range guard on `x64LemireDivPlan 7`
    produces a wrong quotient at `x = 3435973841` (above `2^31 - 1` where `x / 7 = 490853405 ≠ 490853406`). -/
theorem neg_ctrl_u31_guard_missing_div7_fails :
    ¬ (∀ x : Nat, ((x * (x64LemireDivPlan 7).mult) >>> (x64LemireDivPlan 7).shift) = x / 7) := by
  intro hall
  have h := hall 3435973841
  revert h
  decide

/-- Negative Control 4: Using `floor(2^33 / 3)` instead of `ceil(2^33 / 3)` as the magic multiplier
    underestimates exact division at `x = 3` (`(3 * floor(2^33 / 3)) >>> 33 = 0 ≠ 1`). -/
theorem neg_ctrl_floor_multiplier_underestimates :
    ¬ (∀ x : Nat, x ≤ MAX_U31_NAT → ((x * (2 ^ 33 / 3)) >>> 33) = x / 3) := by
  intro hall
  have h := hall 3 (by decide)
  revert h
  decide

/-- Negative Control 5: Omitting the negative-dividend bias `(sg >>> (64 - k))` in signed power-of-2
    division fails at `x = -1, d = 2` (`sar(-1, 1) = -1 ≠ 0 = Int.tdiv (-1) 2`). -/
theorem neg_ctrl_signed_pow2_missing_bias_fails :
    ¬ (∀ x : Word64, (x.sshiftRight 1).toInt = Int.tdiv x.toInt 2) := by
  intro hall
  have h := hall (BitVec.ofInt 64 (-1))
  revert h
  decide

/-- Negative Control 6: Omitting the negative sign-bit fixup `+ (if x < 0 then 1 else 0)` in
    signed Granlund-Montgomery division by `3` fails at `x = -1`. -/
theorem neg_ctrl_signed_gm_missing_sign_fixup_fails :
    ¬ (∀ x : Int, InI64Range x → (x * 6148914691236517206) / ((2 ^ 64 : Nat) : Int) = Int.tdiv x 3) := by
  intro hall
  have h := hall (-1) (by unfold InI64Range I64_MIN_INT I64_MAX_INT; decide)
  revert h
  decide

/-- Negative Control 7: Weakening `SignedMagicSpec64.hstrict` (`2^(64+s) < m * d`) to `≤` fails:
    at `d = 4, m = 2^62, s = 0` (`m * d = 2^64`), `evalSignedGM64 (-4) (2^62) 0 = 0 ≠ -1 = Int.tdiv (-4) 4`. -/
theorem neg_ctrl_signed_gm_non_strict_pow2_fails :
    ¬ (∀ x : Int, InI64Range x → evalSignedGM64 x ((2 ^ 62 : Nat) : Int) 0 = Int.tdiv x 4) := by
  intro hall
  have h := hall (-4) (by unfold InI64Range I64_MIN_INT I64_MAX_INT; decide)
  unfold evalSignedGM64 at h
  revert h
  decide

/-- Negative Control 8: Violating `computeLemireFastmod`'s upper-bound guard fails for `d = 3` at
    `a = 2^64 - 2` (`umulhi64((a * c) % 2^64, 3) = 2 ≠ 1 = a % 3`). -/
theorem neg_ctrl_lemire_fastmod_bound_violated :
    ¬ (∀ a : Nat, a < 2 ^ 64 →
        (((a * ((2 ^ 64 + 2) / 3)) % 2 ^ 64) * 3) / 2 ^ 64 = a % 3) := by
  intro hall
  have h := hall (2 ^ 64 - 2) (by decide)
  revert h
  decide

/-- Negative Control 9: Applying the power-of-2 mask `a &&& (d - 1)` without checking `(d &&& (d - 1)) == 0`
    fails for non-power-of-2 divisor `d = 3` at `a = 5` (`5 &&& 2 = 0 ≠ 2 = 5 % 3`). -/
theorem neg_ctrl_dyn_urem_non_pow2_mask_fails :
    ¬ (∀ a d : Word64, d ≠ (0 : Word64) → (a &&& (d - (1 : Word64))).toNat = a.toNat % d.toNat) := by
  intro hall
  have h := hall (BitVec.ofNat 64 5) (BitVec.ofNat 64 3) (by decide)
  revert h
  decide

/-- Negative Control 10: Folding `0 ≤ x ∧ x < hi` to unsigned `x.ult hi` without `0 ≤ hi.toInt`
    fails at `x = 0, hi = -1` (unsigned `0 < 2^64 - 1` is `true`, while `0 < -1` is `false`). -/
theorem neg_ctrl_bounds_fold_neg_hi_fails :
    ¬ (∀ x hi : Word64, (0 ≤ x.toInt ∧ x.toInt < hi.toInt) ↔ x.ult hi = true) := by
  intro hall
  have h := (hall (0 : Word64) (BitVec.ofInt 64 (-1))).mpr (by decide)
  have hneg : (BitVec.ofInt 64 (-1)).toInt = -1 := by decide
  rw [hneg] at h
  omega

/-- Negative Control 11: Emitting the guarded fast/slow diamond on a `@cryptosafe` / `#secret` operand
    introduces a secret-dependent control-flow branch (`10` takes `.bFast`, `2^32` takes `.bSlow`),
    proving why `lowerFastRemSite` must reject `@cryptosafe` and `#secret` sites. -/
theorem neg_ctrl_cryptosafe_diamond_leaks_branch :
    diamondBranchTaken (BitVec.ofInt 64 10) ≠ diamondBranchTaken (BitVec.ofInt 64 (2 ^ 32)) := by
  decide

/-! ============================================================================
    Part 9: Concrete Divisor Instantiations & Kernel-Checked Executable Witnesses
    ============================================================================ -/

/-- Exact `u64` Granlund-Montgomery division by `3`: `umulhi64(n, 0xAAAAAAAAAAAAAAAB) >>> 1`. -/
theorem u64_magic_div3_exact (n : Word64) :
    (execUnsignedMagic64 n (BitVec.ofNat 64 12297829382473034411) 1).toNat = n.toNat / 3 := by
  apply execUnsignedMagic64_sound 3 (BitVec.ofNat 64 12297829382473034411) 1
  exact ⟨by decide, by decide, by decide⟩

/-- Exact `u64` Granlund-Montgomery division by `5`: `umulhi64(n, 0xCCCCCCCCCCCCCCCD) >>> 2`. -/
theorem u64_magic_div5_exact (n : Word64) :
    (execUnsignedMagic64 n (BitVec.ofNat 64 14757395258967641293) 2).toNat = n.toNat / 5 := by
  apply execUnsignedMagic64_sound 5 (BitVec.ofNat 64 14757395258967641293) 2
  exact ⟨by decide, by decide, by decide⟩

/-- Exact `u64` Granlund-Montgomery 65-bit add-shift division by `7`:
    `m = 2^64 + 0x2492492492492493`, `s = 3`. -/
theorem u64_magic_div7_addshift_exact (n : Word64) :
    (execUnsignedAddShift64 n (BitVec.ofNat 64 2635249153387078803) 3).toNat = n.toNat / 7 := by
  apply execUnsignedAddShift64_sound 7 (BitVec.ofNat 64 2635249153387078803) 3 (by decide)
  exact ⟨by decide, by decide, by decide⟩

/-- Exact `u64` Granlund-Montgomery division by `10`: `umulhi64(n, 0xCCCCCCCCCCCCCCCD) >>> 3`. -/
theorem u64_magic_div10_exact (n : Word64) :
    (execUnsignedMagic64 n (BitVec.ofNat 64 14757395258967641293) 3).toNat = n.toNat / 10 := by
  apply execUnsignedMagic64_sound 10 (BitVec.ofNat 64 14757395258967641293) 3
  exact ⟨by decide, by decide, by decide⟩

/-- Exact `u64` Granlund-Montgomery division by `12`: `umulhi64(n, 0xAAAAAAAAAAAAAAAB) >>> 3`. -/
theorem u64_magic_div12_exact (n : Word64) :
    (execUnsignedMagic64 n (BitVec.ofNat 64 12297829382473034411) 3).toNat = n.toNat / 12 := by
  apply execUnsignedMagic64_sound 12 (BitVec.ofNat 64 12297829382473034411) 3
  exact ⟨by decide, by decide, by decide⟩

/-- Exact `u64` Granlund-Montgomery 65-bit add-shift division by `100`:
    `m = 2^64 + 5165088340638674453`, `s = 7`. -/
theorem u64_magic_div100_addshift_exact (n : Word64) :
    (execUnsignedAddShift64 n (BitVec.ofNat 64 5165088340638674453) 7).toNat = n.toNat / 100 := by
  apply execUnsignedAddShift64_sound 100 (BitVec.ofNat 64 5165088340638674453) 7 (by decide)
  exact ⟨by decide, by decide, by decide⟩

/-- Exact full-range `i64` signed Granlund-Montgomery `add-n` division by `3` for ALL `-2^63 ≤ x ≤ 2^63 - 1`. -/
theorem i64_signed_gm_div3_addn_exact (x : Int) (hx : InI64Range x) :
    evalSignedGMAddN64 x (12297829382473034411 - ((2 ^ 64 : Nat) : Int)) 1 = Int.tdiv x 3 := by
  apply signed_gm_addn_div_sound
  · exact ⟨by decide, by decide, by decide, by decide⟩
  · exact hx

/-- Exact full-range `i64` signed Granlund-Montgomery division by `5` for ALL `-2^63 ≤ x ≤ 2^63 - 1`. -/
theorem i64_signed_gm_div5_exact (x : Int) (hx : InI64Range x) :
    evalSignedGM64 x 7378697629483820647 1 = Int.tdiv x 5 := by
  apply signed_gm_div_sound
  · exact ⟨by decide, by decide, by decide, by decide⟩
  · exact hx

/-- Exact full-range `i64` signed Granlund-Montgomery `add-n` division by `7` for ALL `-2^63 ≤ x ≤ 2^63 - 1`. -/
theorem i64_signed_gm_div7_addn_exact (x : Int) (hx : InI64Range x) :
    evalSignedGMAddN64 x (10540996613548315210 - ((2 ^ 64 : Nat) : Int)) 2 = Int.tdiv x 7 := by
  apply signed_gm_addn_div_sound
  · exact ⟨by decide, by decide, by decide, by decide⟩
  · exact hx

/-- Exact full-range `i64` signed Granlund-Montgomery division by `10` for ALL `-2^63 ≤ x ≤ 2^63 - 1`. -/
theorem i64_signed_gm_div10_exact (x : Int) (hx : InI64Range x) :
    evalSignedGM64 x 7378697629483820647 2 = Int.tdiv x 10 := by
  apply signed_gm_div_sound
  · exact ⟨by decide, by decide, by decide, by decide⟩
  · exact hx

/-- Exact full-range `i64` signed Granlund-Montgomery division by `13` for ALL `-2^63 ≤ x ≤ 2^63 - 1`. -/
theorem i64_signed_gm_div13_exact (x : Int) (hx : InI64Range x) :
    evalSignedGM64 x 5675921253449092805 2 = Int.tdiv x 13 := by
  apply signed_gm_div_sound
  · exact ⟨by decide, by decide, by decide, by decide⟩
  · exact hx

/-- Exact full-range `i64` signed Granlund-Montgomery `add-n` division by `100` for ALL `-2^63 ≤ x ≤ 2^63 - 1`. -/
theorem i64_signed_gm_div100_addn_exact (x : Int) (hx : InI64Range x) :
    evalSignedGMAddN64 x (11805916207174113035 - ((2 ^ 64 : Nat) : Int)) 6 = Int.tdiv x 100 := by
  apply signed_gm_addn_div_sound
  · exact ⟨by decide, by decide, by decide, by decide⟩
  · exact hx

/-- Executable kernel-checked witnesses exercising `x64LemireDivPlan`, `x64EvalLemireDiv`,
    `x64EvalLemireMod`, `evalGuardedDiamond64`, `lowerFastRemSite`, and `computeLemireFastmod`. -/
theorem witness_fast_rem_bounds_suite :
    (x64LemireDivPlan 0).valid = false ∧
    (x64LemireDivPlan (-1)).valid = false ∧
    (x64LemireDivPlan 1).valid = true ∧
    (x64LemireDivPlan 8).isPow2 = true ∧
    (x64LemireDivPlan 8).shift = 3 ∧
    (x64LemireDivPlan 13).valid = true ∧
    (x64LemireDivPlan 13).isPow2 = false ∧
    x64EvalLemireDiv 1000 (x64LemireDivPlan 13) = 76 ∧
    x64EvalLemireMod 1000 (x64LemireDivPlan 13) = 12 ∧
    x64EvalLemireDiv (-1000) (x64LemireDivPlan 13) = -76 ∧
    x64EvalLemireMod (-1000) (x64LemireDivPlan 13) = -12 ∧
    x64EvalLemireDiv I64_MIN_INT (x64LemireDivPlan 7) = Int.tdiv I64_MIN_INT 7 ∧
    x64EvalLemireMod I64_MIN_INT (x64LemireDivPlan (-7)) = Int.tmod I64_MIN_INT (-7) ∧
    evalGuardedDiamond64 .sdiv (BitVec.ofInt 64 (-1000)) (x64LemireDivPlan 13) = BitVec.ofInt 64 (-76) ∧
    evalGuardedDiamond64 .smod (BitVec.ofInt 64 (-1000)) (x64LemireDivPlan 13) = BitVec.ofInt 64 (-12) ∧
    evalGuardedDiamond64 .sdiv (BitVec.ofInt 64 I64_MIN_INT) (x64LemireDivPlan 13) =
      evalSignedDivMod64 .sdiv (BitVec.ofInt 64 I64_MIN_INT) 13 ∧
    (computeLemireFastmod 7 1000000).isSome = true ∧
    (computeLemireFastmod 8 1000000).isNone = true ∧
    emitDynUremPow2Guarded 1 3 true = .cryptosafeForbidden ∧
    emitDynUremPow2Guarded 1 3 false = .emitted := by
  decide

end ZedVerify.FastRemMagicMultiplierSound

/-! ============================================================================
    Part 10: Zero-Trust Kernel Axiom Audit (`#guard_msgs`)
    ============================================================================ -/

/--
info: 'ZedVerify.FastRemMagicMultiplierSound.signedPow2BiasDiv64_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.FastRemMagicMultiplierSound.signedPow2BiasDiv64_sound

/--
info: 'ZedVerify.FastRemMagicMultiplierSound.signedPow2BiasRem64_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.FastRemMagicMultiplierSound.signedPow2BiasRem64_sound

/--
info: 'ZedVerify.FastRemMagicMultiplierSound.unsigned_magic_div_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.FastRemMagicMultiplierSound.unsigned_magic_div_sound

/--
info: 'ZedVerify.FastRemMagicMultiplierSound.computeUnsignedMagic_valid' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.FastRemMagicMultiplierSound.computeUnsignedMagic_valid

/--
info: 'ZedVerify.FastRemMagicMultiplierSound.execUnsignedMagic64_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.FastRemMagicMultiplierSound.execUnsignedMagic64_sound

/--
info: 'ZedVerify.FastRemMagicMultiplierSound.execUnsignedAddShift64_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.FastRemMagicMultiplierSound.execUnsignedAddShift64_sound

/--
info: 'ZedVerify.FastRemMagicMultiplierSound.lemire_fastmod_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.FastRemMagicMultiplierSound.lemire_fastmod_sound

/--
info: 'ZedVerify.FastRemMagicMultiplierSound.x64EvalLemireDiv_eq_tdiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.FastRemMagicMultiplierSound.x64EvalLemireDiv_eq_tdiv

/--
info: 'ZedVerify.FastRemMagicMultiplierSound.x64EvalLemireMod_eq_tmod' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.FastRemMagicMultiplierSound.x64EvalLemireMod_eq_tmod

/--
info: 'ZedVerify.FastRemMagicMultiplierSound.signed_gm_div_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.FastRemMagicMultiplierSound.signed_gm_div_sound

/--
info: 'ZedVerify.FastRemMagicMultiplierSound.signed_gm_addn_div_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.FastRemMagicMultiplierSound.signed_gm_addn_div_sound

/--
info: 'ZedVerify.FastRemMagicMultiplierSound.signed_gm_neg_div_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.FastRemMagicMultiplierSound.signed_gm_neg_div_sound

/--
info: 'ZedVerify.FastRemMagicMultiplierSound.dyn_urem_pow2_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.FastRemMagicMultiplierSound.dyn_urem_pow2_sound

/--
info: 'ZedVerify.FastRemMagicMultiplierSound.transferValProps_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.FastRemMagicMultiplierSound.transferValProps_sound

/--
info: 'ZedVerify.FastRemMagicMultiplierSound.evalGuardedDiamond64_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.FastRemMagicMultiplierSound.evalGuardedDiamond64_sound

/--
info: 'ZedVerify.FastRemMagicMultiplierSound.lowerFastRemSite_end_to_end_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.FastRemMagicMultiplierSound.lowerFastRemSite_end_to_end_sound

/--
info: 'ZedVerify.FastRemMagicMultiplierSound.witness_fast_rem_bounds_suite' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.FastRemMagicMultiplierSound.witness_fast_rem_bounds_suite
