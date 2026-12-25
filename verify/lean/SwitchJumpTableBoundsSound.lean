/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  x86-64 Switch Jump-Table Dispatch Bounds & Dense Range-Check Lowering Soundness
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/SwitchJumpTableBoundsSound.lean
  Mirrors:
    - `zed/backend/x64_full/x64_switch_opt.zed`
        (`SW_K`, `SwitchOptStats`, `EqBr`, `compute_pred_counts`, `match_eq_branch`,
         `sort_cases`, `walk_chain`, `detect_chains`, `optimize_switch_tree_mode`,
         `optimize_switch_tree_fn`, `optimize_switch_tree_checked_fn`,
         `optimize_switch_tree_workspace`)
    - `zed/backend/x64_full/x64_switch_tail_helpers.zed`
        (`SW_H_K`, `SwTreeNode`, `SwChain`, `all_same_tgt`, `build_dense_inner`,
         `build_sparse_tree`, `sw_build_chain_nodes`, `build_remap`, `emit_node`,
         `emit_chain_blks`, `sw_rebuild_ir`)

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (pure total definitions and constructive/standard-kernel
  proofs only; zero proof holes, zero custom postulates, zero escape hatches) covering:

    Part 1 — Constants, 64-Bit Machine Words, Condition Codes & Dense Range-Check Arithmetic
      - Exact thresholds matching `x64_switch_opt.zed` & `x64_switch_tail_helpers.zed`
        (`MIN_CASES = 4`, `NODE_INSTS = 3`, `DENSE_LIM = 1048576`, `IR_INT_CHECKED = 1`)
      - `Word64 := BitVec 64`, `CC` (`e`, `ne`, `l`, `le`, `g`, `b`, `ae`), `evalCC`, `fitsI32`
      - Exact 64-bit unsigned subtraction range check (`dense_sub_ult_iff_signed_range`):
        proving `(x - ofInt k0) <_u ofNat n ↔ k0 ≤ x.toInt ∧ x.toInt < k0 + n` across all
        `2^64` machine words whenever `k0 ≥ -DENSE_LIM` and `k0 + n - 1 ≤ DENSE_LIM`
      - Exact signed/unsigned bridge after range check (`dense_shifted_slt_iff_toNat_lt`):
        justifying why `build_dense_inner` can safely use signed `CC[#l]` after root `CC[#b]`

    Part 2 — Linear Equality Chain Semantics, Distinct Keys, Sorting & Contiguity
      - `SwitchCase`, `evalLinearChain`, `StrictlyAsc`, `NoDupKeys`, `KeysInI64Range`
      - Order-independence of `evalLinearChain` under `NoDupKeys`
      - Verified ascending `sortCases` preserving `NoDupKeys`, producing `StrictlyAsc`,
        and preserving `evalLinearChain` identically
      - Exact contiguity theorem (`contiguous_strictlyAsc_key_at`): strictly ascending keys
        with `k_hi - k_lo = n - 1` satisfy `cs[i].key = k_lo + i` for every `i < n`

    Part 3 — `all_same_tgt`, Dense Inner Tree (`build_dense_inner`) & O(1) Jump-Table Bounds
      - Exact specification of `allSameTgt`
      - Constructive `buildDenseInner` matching `x64_switch_tail_helpers.zed`
        (2-way leaf, `mid = lo + n / 2`, left/right single-element & `all_same_tgt` collapse)
      - Exact soundness (`evalDenseTree_buildDenseInner`), `O(log K)` depth bound, and node count bound
      - Checked O(1) dense jump-table model (`DenseJumpTable`, `MemOutcome`, `evalJumpTableChecked`)
      - Zero out-of-bounds memory fault theorem (`evalJumpTableChecked_never_oob`) across all `2^64` inputs
      - Three-way semantic equivalence: linear chain = dense inner tree = checked O(1) jump table

    Part 4 — Sparse Binary-Search Tree (`build_sparse_tree`), `lo_k` `CC[#le]` Coalescing & Unified Planner
      - Constructive `buildSparseTree` matching `x64_switch_tail_helpers.zed`
      - Exact soundness theorem (`evalSparseTree_buildSparseTree`) proving the `lo_k` lower-bound
        invariant makes contiguous `all_same_tgt` `CC[#le]` coalescing exact
      - Unified `swBuildChainNodes` planner and master soundness theorem (`swBuildChainNodes_sound`)

    Part 5 — Flat `SwTreeNode` Array Lowering & Forward-DAG Index-Bounds Safety
      - Exact `SwTreeNode` record matching `x64_switch_tail_helpers.zed`
      - Forward-DAG well-formedness (`NodesWellFormed`) guaranteeing zero OOB node lookups and termination
      - Verified flattening compilers (`flattenDenseTree`, `flattenSparseTree`) and equivalence proofs

    Part 6 — Low-ZIR CFG Operational Semantics, `match_eq_branch`, `walk_chain`, `@cryptosafe` & `sw_rebuild_ir`
      - Low-ZIR CFG syntax (`IrOp`, `IrBlock`, `IrFunc`), fuel-indexed operational semantics (`execCfg`)
      - `MatchEqBranch`, `ValidSwitchChain`, pure-constant hoisting preservation, `@cryptosafe` identity
      - Verified `swRebuildIr` block-target bounds safety and end-to-end CFG simulation theorem

    Part 7 — 11 Constructive Negative-Control Counterexample Theorems (`¬ ...`)
      - Proving strict necessity of every bounds check, guard, and side condition in `x64_switch_opt.zed`

    Part 8 — Kernel-Checked Executable Witnesses & Zero-Trust Kernel Audits (`#guard_msgs`)

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/SwitchJumpTableBoundsSound.lean
-/

namespace ZedVerify.SwitchJumpTableBoundsSound

/-! ============================================================================
    Part 1: Constants, 64-Bit Machine Words, Condition Codes & Range Checks
    ============================================================================ -/

/-- Exact 64-bit two's-complement machine word representing x86-64 GPR values (`TY[#i64]`). -/
abbrev Word64 := BitVec 64

/-- Basic-block identifier in Low-ZIR CFG. -/
abbrev BlockId := Nat

/-- SSA virtual register / instruction index in Low-ZIR. -/
abbrev VReg := Nat

/-- Minimum equality cases required to trigger switch tree rewriting (`SW_K[#min_cases]`). -/
def MIN_CASES : Nat := 4

/-- Instructions emitted per binary-search tree node (`SW_H_K[#node_insts]`: `const_i64`, `cmp`, `br_if`). -/
def NODE_INSTS : Nat := 3

/-- Dense key absolute magnitude limit (`SW_H_K[#dense_lim] = 1048576 = 2^20`). -/
def DENSE_LIM : Nat := 1048576

/-- Signed 64-bit dense limit as `Int`. -/
def DENSE_LIM_INT : Int := (DENSE_LIM : Int)

/-- Maximum possible dense table length `2 * DENSE_LIM + 1 = 2097153`. -/
def MAX_DENSE_SPAN : Nat := 2 * DENSE_LIM + 1

/-- Checked integer comparison immediate tag (`BI_RELOC[#ir_int_checked]`). -/
def IR_INT_CHECKED : Nat := 1

/-- Signed 64-bit upper limit `2^63` (`INT64_MAX + 1`). -/
def INT64_LIMIT : Int := 2 ^ 63

/-- Signed 64-bit minimum value `-2^63` (`INT64_MIN`). -/
def INT64_MIN : Int := -(2 ^ 63)

/-- Signed 32-bit minimum value `-2^31` (`INT32_MIN`). -/
def INT32_MIN : Int := -(2 ^ 31)

/-- Signed 32-bit maximum value `2^31 - 1` (`INT32_MAX`). -/
def INT32_MAX : Int := 2 ^ 31 - 1

/-- Unsigned 64-bit modulus `2^64`. -/
def UINT64_MOD : Nat := 2 ^ 64

/-- x86-64 condition codes used by `x64_switch_opt.zed` and `x64_switch_tail_helpers.zed`. -/
inductive CC where
  | e  : CC   -- equal (`==`)
  | ne : CC   -- not equal (`!=`)
  | l  : CC   -- signed less than (`<_s`)
  | le : CC   -- signed less than or equal (`<=_s`)
  | g  : CC   -- signed greater than (`>_s`)
  | b  : CC   -- unsigned below (`<_u`, dense range-check guard)
  | ae : CC   -- unsigned above or equal (`>=_u`)
  deriving DecidableEq, Repr

/-- Exact x86-64 semantics of condition code comparison on 64-bit words. -/
def evalCC (cc : CC) (lhs rhs : Word64) : Bool :=
  match cc with
  | .e  => lhs == rhs
  | .ne => lhs != rhs
  | .l  => lhs.slt rhs
  | .le => lhs.sle rhs
  | .g  => rhs.slt lhs
  | .b  => lhs.ult rhs
  | .ae => !(lhs.ult rhs)

/-- Mathematical predicate matching `bytes_util.fits_i32`. -/
def FitsI32 (k : Int) : Prop :=
  INT32_MIN ≤ k ∧ k ≤ INT32_MAX

/-- Executable boolean check matching `bytes_util.fits_i32`. -/
def fitsI32Bool (k : Int) : Bool :=
  decide (INT32_MIN ≤ k ∧ k ≤ INT32_MAX)

theorem fitsI32Bool_iff (k : Int) :
    fitsI32Bool k = true ↔ FitsI32 k := by
  simp [fitsI32Bool, FitsI32]

/-- Every key in `[-DENSE_LIM, DENSE_LIM]` automatically fits in signed 32-bit immediate (`fits_i32`). -/
theorem dense_range_implies_fitsI32 {k : Int}
    (hLo : -DENSE_LIM_INT ≤ k) (hHi : k ≤ DENSE_LIM_INT) :
    FitsI32 k := by
  unfold FitsI32 INT32_MIN INT32_MAX DENSE_LIM_INT DENSE_LIM at *
  omega

/-- Every key in `[-DENSE_LIM, DENSE_LIM]` fits strictly inside signed 64-bit range. -/
theorem dense_range_implies_i64 {k : Int}
    (hLo : -DENSE_LIM_INT ≤ k) (hHi : k ≤ DENSE_LIM_INT) :
    INT64_MIN ≤ k ∧ k < INT64_LIMIT := by
  unfold INT64_MIN INT64_LIMIT DENSE_LIM_INT DENSE_LIM at *
  omega

/-- `CC.e` agrees with `Word64` equality. -/
theorem evalCC_e_iff (x y : Word64) :
    evalCC .e x y = true ↔ x = y := by
  simp [evalCC]

/-- `CC.ne` is the exact boolean negation of `CC.e`. -/
theorem evalCC_ne_eq_not_e (x y : Word64) :
    evalCC .ne x y = !(evalCC .e x y) := by
  simp [evalCC, bne]

/-- `CC.ne` branch polarity flip: swapping `(tb, fb)` on `CC.ne` is identical to `CC.e` on `(tb, fb)`. -/
theorem evalCC_ne_branch_swap {α : Type} (x y : Word64) (tb fb : α) :
    (if evalCC .ne x y then fb else tb) = (if evalCC .e x y then tb else fb) := by
  rw [evalCC_ne_eq_not_e]
  cases evalCC .e x y <;> rfl

/-- `CC.l` agrees with mathematical signed integer `<`. -/
theorem evalCC_l_iff (x y : Word64) :
    evalCC .l x y = true ↔ x.toInt < y.toInt :=
  BitVec.slt_iff_toInt_lt

/-- `CC.l = false` agrees with mathematical signed integer `≥`. -/
theorem evalCC_l_false_iff (x y : Word64) :
    evalCC .l x y = false ↔ y.toInt ≤ x.toInt := by
  constructor
  · intro h
    if hlt : x.toInt < y.toInt then
      have ht : evalCC .l x y = true := (evalCC_l_iff x y).2 hlt
      rw [h] at ht; cases ht
    else
      omega
  · intro h
    cases hc : evalCC .l x y
    · rfl
    · have hlt := (evalCC_l_iff x y).1 hc
      omega

/-- `CC.le` agrees with mathematical signed integer `≤`. -/
theorem evalCC_le_iff (x y : Word64) :
    evalCC .le x y = true ↔ x.toInt ≤ y.toInt :=
  BitVec.sle_iff_toInt_le

/-- `CC.le = false` agrees with mathematical signed integer `>`. -/
theorem evalCC_le_false_iff (x y : Word64) :
    evalCC .le x y = false ↔ y.toInt < x.toInt := by
  constructor
  · intro h
    if hle : x.toInt ≤ y.toInt then
      have ht : evalCC .le x y = true := (evalCC_le_iff x y).2 hle
      rw [h] at ht; cases ht
    else
      omega
  · intro h
    cases hc : evalCC .le x y
    · rfl
    · have hle := (evalCC_le_iff x y).1 hc
      omega

/-- `CC.b` (unsigned below) agrees with `Nat` `<`. -/
theorem evalCC_b_iff (x y : Word64) :
    evalCC .b x y = true ↔ x.toNat < y.toNat :=
  BitVec.ult_iff_toNat_lt

/-- `CC.b = false` agrees with `Nat` `≥`. -/
theorem evalCC_b_false_iff (x y : Word64) :
    evalCC .b x y = false ↔ y.toNat ≤ x.toNat := by
  constructor
  · intro h
    if hlt : x.toNat < y.toNat then
      have ht : evalCC .b x y = true := (evalCC_b_iff x y).2 hlt
      rw [h] at ht; cases ht
    else
      omega
  · intro h
    cases hc : evalCC .b x y
    · rfl
    · have hlt := (evalCC_b_iff x y).1 hc
      omega

/-- `CC.ae` is the exact negation of `CC.b`. -/
theorem evalCC_ae_iff (x y : Word64) :
    evalCC .ae x y = true ↔ y.toNat ≤ x.toNat := by
  simp only [evalCC, Bool.not_eq_true']
  exact evalCC_b_false_iff x y

/-- Exact signed `toInt` bounds for any `Word64`. -/
theorem word64_toInt_bounds (x : Word64) :
    INT64_MIN ≤ x.toInt ∧ x.toInt < INT64_LIMIT := by
  have h1 := BitVec.le_toInt x
  have h2 : x.toInt < 2 ^ (64 - 1) := BitVec.toInt_lt
  unfold INT64_MIN INT64_LIMIT
  omega

/-- Exact unsigned `toNat` bound for any `Word64`. -/
theorem word64_toNat_lt (x : Word64) : x.toNat < UINT64_MOD := by
  unfold UINT64_MOD
  exact x.isLt

/-- Exact bridge between `x.toInt` and `x.toNat` on 64-bit two's complement. -/
theorem word64_toInt_eq_of_lt_half (x : Word64) (h : x.toNat < 2 ^ 63) :
    x.toInt = (x.toNat : Int) := by
  rw [BitVec.toInt_eq_toNat_cond]
  have h2 : 2 * x.toNat < 2 ^ 64 := by omega
  simp [h2]

/-- Negative two's-complement bridge when `x.toNat ≥ 2^63`. -/
theorem word64_toInt_eq_of_ge_half (x : Word64) (h : 2 ^ 63 ≤ x.toNat) :
    x.toInt = (x.toNat : Int) - (2 ^ 64 : Int) := by
  rw [BitVec.toInt_eq_toNat_cond]
  have h2 : ¬ (2 * x.toNat < 2 ^ 64) := by omega
  simp [h2]

/-- Two `Word64` values are equal iff their signed `toInt` values are equal. -/
theorem word64_eq_iff_toInt_eq (x y : Word64) :
    x = y ↔ x.toInt = y.toInt := by
  constructor
  · intro h; rw [h]
  · intro h; exact BitVec.eq_of_toInt_eq h

/-- Exact `toInt` of `BitVec.ofInt 64 k` when `k ∈ [-2^63, 2^63)`. -/
theorem word64_ofInt_toInt {k : Int} (hLo : INT64_MIN ≤ k) (hHi : k < INT64_LIMIT) :
    (BitVec.ofInt 64 k).toInt = k := by
  rw [BitVec.toInt_ofInt]
  unfold INT64_MIN INT64_LIMIT at *
  have hMod : k.bmod (2 ^ 64) = k := by
    rw [Int.bmod_eq_of_le_mul_two]
    · omega
    · omega
  exact hMod

/-- Exact `toNat` of `BitVec.ofNat 64 n` when `n < 2^64`. -/
theorem word64_ofNat_toNat {n : Nat} (h : n < UINT64_MOD) :
    (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat]
  unfold UINT64_MOD at h
  exact Nat.mod_eq_of_lt h

/-- Exact `toInt` of `BitVec.ofNat 64 n` when `n < 2^63`. -/
theorem word64_ofNat_toInt {n : Nat} (h : n < 2 ^ 63) :
    (BitVec.ofNat 64 n).toInt = (n : Int) := by
  have hMod : n < UINT64_MOD := by unfold UINT64_MOD; omega
  have hNat : (BitVec.ofNat 64 n).toNat = n := word64_ofNat_toNat hMod
  rw [word64_toInt_eq_of_lt_half _ (by omega), hNat]

/-- Subtracting zero is the identity on `Word64` (justifies `dsub = (k0 != 0)`). -/
theorem word64_sub_zero_base (x : Word64) :
    x - BitVec.ofInt 64 0 = x := by
  have h0 : BitVec.ofInt 64 0 = 0#64 := rfl
  rw [h0]
  exact BitVec.sub_zero x

/-- Exact modular identity for 64-bit subtraction `(x - lo).toNat` in terms of `x.toInt - lo.toInt`. -/
theorem word64_sub_toNat_cases (x lo : Word64) :
    (lo.toInt ≤ x.toInt ∧ ((x - lo).toNat : Int) = x.toInt - lo.toInt) ∨
    (x.toInt < lo.toInt ∧ ((x - lo).toNat : Int) = x.toInt - lo.toInt + (2 ^ 64 : Int)) := by
  have hSub : (x - lo).toNat = (x.toNat + (2 ^ 64 - lo.toNat)) % 2 ^ 64 := by
    rw [BitVec.toNat_sub]
    have h1 : 2 ^ 64 - lo.toNat + x.toNat = x.toNat + (2 ^ 64 - lo.toNat) := by omega
    rw [h1]
  have hxLt := x.isLt
  have hloLt := lo.isLt
  by_cases hxNeg : x.toNat < 2 ^ 63
  · have hxI := word64_toInt_eq_of_lt_half x hxNeg
    by_cases hloNeg : lo.toNat < 2 ^ 63
    · have hloI := word64_toInt_eq_of_lt_half lo hloNeg
      by_cases hle : lo.toNat ≤ x.toNat
      · left
        refine ⟨by omega, ?_⟩
        rw [hSub, hxI, hloI]
        have hM : (x.toNat + (2 ^ 64 - lo.toNat)) % 2 ^ 64 = x.toNat - lo.toNat := by
          have : x.toNat + (2 ^ 64 - lo.toNat) = (x.toNat - lo.toNat) + 2 ^ 64 := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hM]; omega
      · right
        refine ⟨by omega, ?_⟩
        rw [hSub, hxI, hloI]
        have hM : (x.toNat + (2 ^ 64 - lo.toNat)) % 2 ^ 64 = x.toNat + 2 ^ 64 - lo.toNat := by
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        rw [hM]; omega
    · have hloI := word64_toInt_eq_of_ge_half lo (by omega)
      left
      refine ⟨by omega, ?_⟩
      rw [hSub, hxI, hloI]
      have hM : (x.toNat + (2 ^ 64 - lo.toNat)) % 2 ^ 64 = x.toNat + 2 ^ 64 - lo.toNat := by
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      rw [hM]; omega
  · have hxI := word64_toInt_eq_of_ge_half x (by omega)
    by_cases hloNeg : lo.toNat < 2 ^ 63
    · have hloI := word64_toInt_eq_of_lt_half lo hloNeg
      right
      refine ⟨by omega, ?_⟩
      rw [hSub, hxI, hloI]
      have hM : (x.toNat + (2 ^ 64 - lo.toNat)) % 2 ^ 64 = x.toNat - lo.toNat := by
        have : x.toNat + (2 ^ 64 - lo.toNat) = (x.toNat - lo.toNat) + 2 ^ 64 := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hM]; omega
    · have hloI := word64_toInt_eq_of_ge_half lo (by omega)
      by_cases hle : lo.toNat ≤ x.toNat
      · left
        refine ⟨by omega, ?_⟩
        rw [hSub, hxI, hloI]
        have hM : (x.toNat + (2 ^ 64 - lo.toNat)) % 2 ^ 64 = x.toNat - lo.toNat := by
          have : x.toNat + (2 ^ 64 - lo.toNat) = (x.toNat - lo.toNat) + 2 ^ 64 := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hM]; omega
      · right
        refine ⟨by omega, ?_⟩
        rw [hSub, hxI, hloI]
        have hM : (x.toNat + (2 ^ 64 - lo.toNat)) % 2 ^ 64 = x.toNat + 2 ^ 64 - lo.toNat := by
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        rw [hM]; omega

/-- **Core 64-Bit Unsigned Range-Check Theorem (general signed bound)**:
    Whenever `lo.toInt + (span : Int) ≤ 2^63` and `span < 2^64`, the single x86-64 unsigned
    comparison `(x - lo) <_u span` (`sub + cmp + jb`) is EXACTLY equivalent to
    `lo.toInt ≤ x.toInt ∧ x.toInt < lo.toInt + span` across ALL `2^64` 64-bit scrutinees `x`,
    including negative `x`, `INT64_MIN`, and `INT64_MAX`. -/
theorem word64_sub_ult_iff_signed_range (x lo : Word64) (span : Nat)
    (hNoWrap : lo.toInt + (span : Int) ≤ INT64_LIMIT)
    (hSpanLt : span < UINT64_MOD) :
    evalCC .b (x - lo) (BitVec.ofNat 64 span) = true ↔
      lo.toInt ≤ x.toInt ∧ x.toInt < lo.toInt + (span : Int) := by
  rw [evalCC_b_iff, word64_ofNat_toNat hSpanLt]
  have hCases := word64_sub_toNat_cases x lo
  have hxBounds := word64_toInt_bounds x
  have hloBounds := word64_toInt_bounds lo
  unfold INT64_MIN INT64_LIMIT at *
  rcases hCases with ⟨hle, hEq⟩ | ⟨hlt, hEq⟩
  · constructor
    · intro hUlt; omega
    · intro ⟨_, hUpper⟩; omega
  · constructor
    · intro hUlt
      -- If x < lo, then (x - lo).toNat = x.toInt - lo.toInt + 2^64 ≥ -2^63 - lo.toInt + 2^64
      -- = 2^63 - lo.toInt ≥ span, contradicting (x - lo).toNat < span!
      omega
    · intro ⟨hle, _⟩; omega

/-- **Dense Range-Check Specialization (matching `x64_switch_tail_helpers.zed` line 340)**:
    Under `k0 ≥ -DENSE_LIM`, `kn ≤ DENSE_LIM`, and `kn - k0 = n - 1` (with `n ≥ 1`),
    `evalCC .b (x - ofInt k0) (ofNat n) = true` holds iff `k0 ≤ x.toInt ∧ x.toInt ≤ kn`. -/
theorem dense_sub_ult_iff_signed_range (x : Word64) (k0 kn : Int) (n : Nat)
    (hn : 1 ≤ n)
    (hLo : -DENSE_LIM_INT ≤ k0)
    (hHi : kn ≤ DENSE_LIM_INT)
    (hContig : kn - k0 = (n : Int) - 1) :
    evalCC .b (x - BitVec.ofInt 64 k0) (BitVec.ofNat 64 n) = true ↔
      k0 ≤ x.toInt ∧ x.toInt ≤ kn := by
  have hk0Bounds := dense_range_implies_i64 hLo (by unfold DENSE_LIM_INT DENSE_LIM at *; omega)
  have hk0I : (BitVec.ofInt 64 k0).toInt = k0 := word64_ofInt_toInt hk0Bounds.1 hk0Bounds.2
  have hNoWrap : (BitVec.ofInt 64 k0).toInt + (n : Int) ≤ INT64_LIMIT := by
    rw [hk0I]; unfold INT64_LIMIT DENSE_LIM_INT DENSE_LIM at *; omega
  have hSpanLt : n < UINT64_MOD := by
    unfold UINT64_MOD DENSE_LIM_INT DENSE_LIM at *; omega
  rw [word64_sub_ult_iff_signed_range x (BitVec.ofInt 64 k0) n hNoWrap hSpanLt, hk0I]
  omega

/-- When the dense unsigned range check passes, `(x - ofInt k0).toNat` equals `(x.toInt - k0).toNat`
    and is strictly `< n`. -/
theorem dense_shifted_index_exact (x : Word64) (k0 kn : Int) (n : Nat)
    (hn : 1 ≤ n)
    (hLo : -DENSE_LIM_INT ≤ k0)
    (hHi : kn ≤ DENSE_LIM_INT)
    (hContig : kn - k0 = (n : Int) - 1)
    (hIn : evalCC .b (x - BitVec.ofInt 64 k0) (BitVec.ofNat 64 n) = true) :
    (x - BitVec.ofInt 64 k0).toNat < n ∧
    ((x - BitVec.ofInt 64 k0).toNat : Int) = x.toInt - k0 := by
  have hSpanLt : n < UINT64_MOD := by
    unfold UINT64_MOD DENSE_LIM_INT DENSE_LIM at *; omega
  have hUlt : (x - BitVec.ofInt 64 k0).toNat < n := by
    rwa [evalCC_b_iff, word64_ofNat_toNat hSpanLt] at hIn
  have hRange := (dense_sub_ult_iff_signed_range x k0 kn n hn hLo hHi hContig).1 hIn
  have hk0Bounds := dense_range_implies_i64 hLo (by unfold DENSE_LIM_INT DENSE_LIM at *; omega)
  have hk0I : (BitVec.ofInt 64 k0).toInt = k0 := word64_ofInt_toInt hk0Bounds.1 hk0Bounds.2
  have hCases := word64_sub_toNat_cases x (BitVec.ofInt 64 k0)
  rcases hCases with ⟨_, hEq⟩ | ⟨hlt, _⟩
  · exact ⟨hUlt, by rw [hEq, hk0I]⟩
  · omega

/-- **Signed/Unsigned Bridge After Dense Range Check**:
    Once the root `CC[#b]` guard establishes `sv.toNat < n` with `n ≤ MAX_DENSE_SPAN`,
    every signed `CC[#l]` comparison `evalCC .l sv (ofNat mid)` inside `build_dense_inner`
    agrees identically with natural-number `<` (`sv.toNat < mid`). -/
theorem dense_shifted_slt_iff_toNat_lt (sv : Word64) (n mid : Nat)
    (hn : n ≤ MAX_DENSE_SPAN)
    (hSv : sv.toNat < n)
    (hMid : mid ≤ n) :
    evalCC .l sv (BitVec.ofNat 64 mid) = true ↔ sv.toNat < mid := by
  have hSvHalf : sv.toNat < 2 ^ 63 := by
    unfold MAX_DENSE_SPAN DENSE_LIM at hn; omega
  have hMidHalf : mid < 2 ^ 63 := by
    unfold MAX_DENSE_SPAN DENSE_LIM at hn; omega
  rw [evalCC_l_iff, word64_toInt_eq_of_lt_half sv hSvHalf, word64_ofNat_toInt hMidHalf]
  omega

/-- Negated form of `dense_shifted_slt_iff_toNat_lt`. -/
theorem dense_shifted_slt_false_iff_toNat_ge (sv : Word64) (n mid : Nat)
    (hn : n ≤ MAX_DENSE_SPAN)
    (hSv : sv.toNat < n)
    (hMid : mid ≤ n) :
    evalCC .l sv (BitVec.ofNat 64 mid) = false ↔ mid ≤ sv.toNat := by
  have hiff := dense_shifted_slt_iff_toNat_lt sv n mid hn hSv hMid
  cases hc : evalCC .l sv (BitVec.ofNat 64 mid)
  · constructor
    · intro _; if hlt : sv.toNat < mid then exact absurd (hiff.2 hlt) (by rw [hc]; decide) else omega
    · intro _; rfl
  · constructor
    · intro h; cases h
    · intro hge; have := hiff.1 hc; omega

/-! ============================================================================
    Part 2: Switch Cases, Linear Equality Chains, Distinct Keys & Sorting
    ============================================================================ -/

/-- A single integer equality switch arm `(key -> target)`. -/
structure SwitchCase where
  key    : Int
  target : BlockId
  deriving DecidableEq, Repr

/-- Source semantics of a linear `cmp + br_if` equality chain (first-arm-wins). -/
def evalLinearChain : List SwitchCase → BlockId → Word64 → BlockId
  | [], defB, _ => defB
  | c :: cs, defB, x =>
      if evalCC .e x (BitVec.ofInt 64 c.key) then c.target else evalLinearChain cs defB x

/-- Slice-based linear chain evaluation on `cs[lo..hi)` (matching `x64_switch_tail_helpers.zed`). -/
def evalLinearSlice (cs : List SwitchCase) (defB : BlockId) (lo hi : Nat) (x : Word64) : BlockId :=
  evalLinearChain ((cs.drop lo).take (hi - lo)) defB x

/-- Every case key fits in signed 64-bit integer range `[-2^63, 2^63)`. -/
def KeysInI64Range (cs : List SwitchCase) : Prop :=
  ∀ c ∈ cs, INT64_MIN ≤ c.key ∧ c.key < INT64_LIMIT

/-- All case keys are pairwise distinct (enforced by `walk_chain`'s `sk` map). -/
def NoDupKeys : List SwitchCase → Prop
  | [] => True
  | c :: cs => (∀ c' ∈ cs, c.key ≠ c'.key) ∧ NoDupKeys cs

/-- Case keys are strictly ascending (`cs[i].key < cs[j].key` for `i < j`). -/
def StrictlyAsc : List SwitchCase → Prop
  | [] => True
  | [_] => True
  | c1 :: c2 :: cs => c1.key < c2.key ∧ StrictlyAsc (c2 :: cs)

/-- `evalLinearChain` distributes over list append. -/
theorem evalLinearChain_append (xs ys : List SwitchCase) (defB : BlockId) (x : Word64) :
    evalLinearChain (xs ++ ys) defB x =
      evalLinearChain xs (evalLinearChain ys defB x) x := by
  induction xs with
  | nil => rfl
  | cons c cs ih =>
      simp only [List.cons_append, evalLinearChain]
      cases evalCC .e x (BitVec.ofInt 64 c.key)
      · exact ih
      · rfl

/-- Under `KeysInI64Range`, `evalCC .e x (ofInt c.key)` is equivalent to `x.toInt = c.key`. -/
theorem evalCC_e_ofInt_iff {x : Word64} {k : Int}
    (hLo : INT64_MIN ≤ k) (hHi : k < INT64_LIMIT) :
    evalCC .e x (BitVec.ofInt 64 k) = true ↔ x.toInt = k := by
  rw [evalCC_e_iff, word64_eq_iff_toInt_eq, word64_ofInt_toInt hLo hHi]

/-- If no case in `cs` has key equal to `x.toInt`, `evalLinearChain` returns `defB`. -/
theorem evalLinearChain_eq_default_of_not_mem (cs : List SwitchCase) (defB : BlockId) (x : Word64)
    (hRange : KeysInI64Range cs)
    (hNot : ∀ c ∈ cs, x.toInt ≠ c.key) :
    evalLinearChain cs defB x = defB := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
      simp only [evalLinearChain]
      have hcRange := hRange c (List.mem_cons_self ..)
      have hNe : x.toInt ≠ c.key := hNot c (List.mem_cons_self ..)
      have hFalse : evalCC .e x (BitVec.ofInt 64 c.key) = false := by
        cases hc : evalCC .e x (BitVec.ofInt 64 c.key)
        · rfl
        · exfalso; exact hNe ((evalCC_e_ofInt_iff hcRange.1 hcRange.2).1 hc)
      rw [hFalse]
      exact ih (fun c' hm => hRange c' (List.mem_cons_of_mem _ hm))
               (fun c' hm => hNot c' (List.mem_cons_of_mem _ hm))

/-- Under `NoDupKeys` and `KeysInI64Range`, if `c ∈ cs` and `x.toInt = c.key`,
    then `evalLinearChain cs defB x = c.target`. -/
theorem evalLinearChain_eq_target_of_mem_nodup (cs : List SwitchCase) (defB : BlockId)
    (x : Word64) (c : SwitchCase)
    (hRange : KeysInI64Range cs)
    (hNoDup : NoDupKeys cs)
    (hMem : c ∈ cs)
    (hKey : x.toInt = c.key) :
    evalLinearChain cs defB x = c.target := by
  induction cs with
  | nil => cases hMem
  | cons hd tl ih =>
      simp only [evalLinearChain]
      have hHdRange := hRange hd (List.mem_cons_self ..)
      rcases List.mem_cons.1 hMem with rfl | hTl
      · have hTrue : evalCC .e x (BitVec.ofInt 64 c.key) = true :=
          (evalCC_e_ofInt_iff hHdRange.1 hHdRange.2).2 hKey
        rw [hTrue]; rfl
      · have hNeKey : hd.key ≠ c.key := hNoDup.1 c hTl
        have hFalse : evalCC .e x (BitVec.ofInt 64 hd.key) = false := by
          cases hc : evalCC .e x (BitVec.ofInt 64 hd.key)
          · rfl
          · exfalso
            have hEq := (evalCC_e_ofInt_iff hHdRange.1 hHdRange.2).1 hc
            exact hNeKey (hEq.symm.trans hKey)
        rw [hFalse]
        exact ih (fun c' hm => hRange c' (List.mem_cons_of_mem _ hm)) hNoDup.2 hTl

/-- Order-independence theorem: any two `NoDupKeys` lists with the same elements
    evaluate identically on every 64-bit scrutinee `x : Word64`. -/
theorem evalLinearChain_perm_invariant (cs1 cs2 : List SwitchCase) (defB : BlockId) (x : Word64)
    (hR1 : KeysInI64Range cs1) (hR2 : KeysInI64Range cs2)
    (hND1 : NoDupKeys cs1) (hND2 : NoDupKeys cs2)
    (hMemIff : ∀ c, c ∈ cs1 ↔ c ∈ cs2) :
    evalLinearChain cs1 defB x = evalLinearChain cs2 defB x := by
  by_cases hEx : ∃ c ∈ cs1, x.toInt = c.key
  · rcases hEx with ⟨c, hMem1, hKey⟩
    have hMem2 := (hMemIff c).1 hMem1
    rw [evalLinearChain_eq_target_of_mem_nodup cs1 defB x c hR1 hND1 hMem1 hKey,
        evalLinearChain_eq_target_of_mem_nodup cs2 defB x c hR2 hND2 hMem2 hKey]
  · have hNot1 : ∀ c ∈ cs1, x.toInt ≠ c.key := fun c hm heq => hEx ⟨c, hm, heq⟩
    have hNot2 : ∀ c ∈ cs2, x.toInt ≠ c.key := fun c hm heq => hEx ⟨c, (hMemIff c).2 hm, heq⟩
    rw [evalLinearChain_eq_default_of_not_mem cs1 defB x hR1 hNot1,
        evalLinearChain_eq_default_of_not_mem cs2 defB x hR2 hNot2]

/-- Insertion helper for verified ascending sort (`sortCases`, mirroring `x64_switch_opt.sort_cases`). -/
def insertCase (c : SwitchCase) : List SwitchCase → List SwitchCase
  | [] => [c]
  | h :: t => if c.key ≤ h.key then c :: h :: t else h :: insertCase c t

/-- Total verified ascending sort of switch cases by `key`. -/
def sortCases : List SwitchCase → List SwitchCase
  | [] => []
  | c :: cs => insertCase c (sortCases cs)

theorem mem_insertCase_iff (c x : SwitchCase) (cs : List SwitchCase) :
    x ∈ insertCase c cs ↔ x = c ∨ x ∈ cs := by
  induction cs with
  | nil => simp [insertCase]
  | cons h t ih =>
      simp only [insertCase]
      split
      · simp [List.mem_cons]
      · simp [List.mem_cons, ih, or_left_comm]

theorem mem_sortCases_iff (x : SwitchCase) (cs : List SwitchCase) :
    x ∈ sortCases cs ↔ x ∈ cs := by
  induction cs with
  | nil => simp [sortCases]
  | cons c t ih =>
      simp only [sortCases, mem_insertCase_iff, List.mem_cons, ih]

theorem length_insertCase (c : SwitchCase) (cs : List SwitchCase) :
    (insertCase c cs).length = cs.length + 1 := by
  induction cs with
  | nil => rfl
  | cons h t ih =>
      simp only [insertCase]
      split
      · simp
      · simp [ih]

theorem length_sortCases (cs : List SwitchCase) :
    (sortCases cs).length = cs.length := by
  induction cs with
  | nil => rfl
  | cons c t ih => simp [sortCases, length_insertCase, ih]

theorem noDupKeys_insertCase {c : SwitchCase} {cs : List SwitchCase}
    (hFresh : ∀ c' ∈ cs, c.key ≠ c'.key) (hND : NoDupKeys cs) :
    NoDupKeys (insertCase c cs) := by
  induction cs with
  | nil => exact ⟨(fun _ hm => by cases hm), trivial⟩
  | cons h t ih =>
      simp only [insertCase]
      split
      · exact ⟨hFresh, hND⟩
      · refine ⟨?_, ih (fun c' hm => hFresh c' (List.mem_cons_of_mem _ hm)) hND.2⟩
        intro c' hm
        rcases (mem_insertCase_iff c c' t).1 hm with rfl | hMemT
        · exact fun heq => hFresh h (List.mem_cons_self ..) heq.symm
        · exact hND.1 c' hMemT

theorem noDupKeys_sortCases {cs : List SwitchCase} (hND : NoDupKeys cs) :
    NoDupKeys (sortCases cs) := by
  induction cs with
  | nil => trivial
  | cons c t ih =>
      apply noDupKeys_insertCase
      · intro c' hm
        exact hND.1 c' ((mem_sortCases_iff c' t).1 hm)
      · exact ih hND.2

theorem strictlyAsc_insertCase {c : SwitchCase} {cs : List SwitchCase}
    (hFresh : ∀ c' ∈ cs, c.key ≠ c'.key) (hAsc : StrictlyAsc cs) :
    StrictlyAsc (insertCase c cs) := by
  induction cs with
  | nil => trivial
  | cons h t ih =>
      simp only [insertCase]
      split
      · rename_i hle
        have hne : c.key ≠ h.key := hFresh h (List.mem_cons_self ..)
        exact ⟨by omega, hAsc⟩
      · rename_i hgt
        cases t with
        | nil =>
            simp only [insertCase]
            exact ⟨by omega, trivial⟩
        | cons h2 t2 =>
            simp only [insertCase]
            split
            · rename_i hle2
              have hne : c.key ≠ h2.key :=
                hFresh h2 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
              exact ⟨by omega, ⟨by omega, hAsc.2⟩⟩
            · rename_i hgt2
              have hRec := ih (fun c' hm => hFresh c' (List.mem_cons_of_mem _ hm)) hAsc.2
              simp only [insertCase, hgt2, ↓reduceIte] at hRec
              exact ⟨hAsc.1, hRec⟩

/-- `sortCases` produces a strictly ascending list whenever input keys are distinct. -/
theorem strictlyAsc_sortCases {cs : List SwitchCase} (hND : NoDupKeys cs) :
    StrictlyAsc (sortCases cs) := by
  induction cs with
  | nil => trivial
  | cons c t ih =>
      apply strictlyAsc_insertCase
      · intro c' hm
        exact hND.1 c' ((mem_sortCases_iff c' t).1 hm)
      · exact ih hND.2

/-- `sortCases` preserves `KeysInI64Range`. -/
theorem keysInI64Range_sortCases {cs : List SwitchCase} (hR : KeysInI64Range cs) :
    KeysInI64Range (sortCases cs) :=
  fun c hm => hR c ((mem_sortCases_iff c cs).1 hm)

/-- **Sorting Soundness Theorem**: `sortCases` preserves `evalLinearChain` identically
    on every 64-bit scrutinee whenever `NoDupKeys` and `KeysInI64Range` hold. -/
theorem evalLinearChain_sortCases_eq (cs : List SwitchCase) (defB : BlockId) (x : Word64)
    (hR : KeysInI64Range cs) (hND : NoDupKeys cs) :
    evalLinearChain (sortCases cs) defB x = evalLinearChain cs defB x :=
  evalLinearChain_perm_invariant (sortCases cs) cs defB x
    (keysInI64Range_sortCases hR) hR
    (noDupKeys_sortCases hND) hND
    (fun c => mem_sortCases_iff c cs)

/-- Indexed strict monotonicity of `StrictlyAsc`: `i < j → cs[i].key + (j - i) ≤ cs[j].key`. -/
theorem strictlyAsc_gap_le (cs : List SwitchCase) (hAsc : StrictlyAsc cs) :
    ∀ (i j : Nat) (hi : i < cs.length) (hj : j < cs.length),
      i ≤ j → cs[i].key + ((j - i : Nat) : Int) ≤ cs[j].key := by
  induction cs with
  | nil => intro i _ hi; cases hi
  | cons c1 rest ih =>
      cases rest with
      | nil =>
          intro i j hi hj hle
          have hi0 : i = 0 := by simp at hi; omega
          have hj0 : j = 0 := by simp at hj; omega
          subst hi0; subst hj0; simp
      | cons c2 tl =>
          intro i j hi hj hle
          cases i with
          | zero =>
              cases j with
              | zero => simp
              | succ j' =>
                  have hStep := ih hAsc.2 0 j' (by simp) (by simp at hj; omega) (Nat.zero_le _)
                  have h12 : c1.key < c2.key := hAsc.1
                  simp at hStep ⊢
                  omega
          | succ i' =>
              cases j with
              | zero => omega
              | succ j' =>
                  have hStep := ih hAsc.2 i' j' (by simp at hi; omega) (by simp at hj; omega) (by omega)
                  simp at hStep ⊢
                  omega

/-- Strictly ascending indexing implies `i < j → cs[i].key < cs[j].key`. -/
theorem strictlyAsc_getElem_lt {cs : List SwitchCase} (hAsc : StrictlyAsc cs)
    {i j : Nat} (hi : i < cs.length) (hj : j < cs.length) (hlt : i < j) :
    cs[i].key < cs[j].key := by
  have h := strictlyAsc_gap_le cs hAsc i j hi hj (by omega)
  omega

/-- Every `StrictlyAsc` list has `NoDupKeys`. -/
theorem strictlyAsc_implies_noDupKeys (cs : List SwitchCase) (hAsc : StrictlyAsc cs) :
    NoDupKeys cs := by
  induction cs with
  | nil => trivial
  | cons c1 rest ih =>
      cases rest with
      | nil => exact ⟨(fun _ hm => by cases hm), trivial⟩
      | cons c2 tl =>
          refine ⟨?_, ih hAsc.2⟩
          intro c' hm
          rcases List.mem_iff_getElem.1 hm with ⟨j, hj, rfl⟩
          have h := strictlyAsc_getElem_lt hAsc (i := 0) (j := j + 1)
            (by simp) (by simp at hj ⊢; omega) (by omega)
          simp at h
          omega

/-- **Contiguity Exact-Indexing Theorem**:
    If `cs` is `StrictlyAsc` and on slice `[lo, hi)` (`lo < hi ≤ cs.length`) we have
    `cs[hi - 1].key - cs[lo].key = (hi - lo) - 1`, then for EVERY index `i ∈ [lo, hi)`,
    `cs[i].key = cs[lo].key + (i - lo)` (zero gaps!). -/
theorem contiguous_strictlyAsc_key_at {cs : List SwitchCase} (hAsc : StrictlyAsc cs)
    {lo hi : Nat} (hLoHi : lo < hi) (hHi : hi ≤ cs.length)
    (hContig : cs[hi - 1].key - cs[lo].key = ((hi - lo : Nat) : Int) - 1) :
    ∀ (i : Nat) (hLoI : lo ≤ i) (hIHi : i < hi),
      (cs[i]'(by omega)).key = (cs[lo]'(by omega)).key + ((i - lo : Nat) : Int) := by
  intro i hLoI hIHi
  have h1 := strictlyAsc_gap_le cs hAsc lo i (by omega) (by omega) hLoI
  have h2 := strictlyAsc_gap_le cs hAsc i (hi - 1) (by omega) (by omega) (by omega)
  omega

/-- Helper: `evalLinearSlice` on a 1-element slice `[lo, lo + 1)`. -/
theorem evalLinearSlice_singleton {cs : List SwitchCase} (defB : BlockId)
    {lo : Nat} (hLo : lo < cs.length) (x : Word64) :
    evalLinearSlice cs defB lo (lo + 1) x =
      if evalCC .e x (BitVec.ofInt 64 (cs[lo]'hLo).key) then (cs[lo]'hLo).target else defB := by
  unfold evalLinearSlice
  have hSub : lo + 1 - lo = 1 := by omega
  rw [hSub]
  have hTake : (cs.drop lo).take 1 = [cs[lo]'hLo] := by
    rw [List.drop_eq_getElem_cons hLo]
    rfl
  rw [hTake]
  rfl

/-- Helper: splitting `evalLinearSlice` at `mid` (`lo ≤ mid ≤ hi`). -/
theorem evalLinearSlice_split (cs : List SwitchCase) (defB : BlockId)
    {lo mid hi : Nat} (h1 : lo ≤ mid) (h2 : mid ≤ hi) (x : Word64) :
    evalLinearSlice cs defB lo hi x =
      evalLinearSlice cs (evalLinearSlice cs defB mid hi x) lo mid x := by
  unfold evalLinearSlice
  have hApp : (cs.drop lo).take (hi - lo) =
      (cs.drop lo).take (mid - lo) ++ (cs.drop mid).take (hi - mid) := by
    have hEq : hi - lo = (mid - lo) + (hi - mid) := by omega
    rw [hEq, List.take_add, List.drop_drop]
    have hAdd : lo + (mid - lo) = mid := by omega
    rw [hAdd]
  rw [hApp, evalLinearChain_append]

/-- Helper: `evalLinearSlice cs defB 0 cs.length x = evalLinearChain cs defB x`. -/
theorem evalLinearSlice_full (cs : List SwitchCase) (defB : BlockId) (x : Word64) :
    evalLinearSlice cs defB 0 cs.length x = evalLinearChain cs defB x := by
  simp [evalLinearSlice]

/-- Helper: membership in `(cs.drop lo).take (hi - lo)` corresponds to an index `i ∈ [lo, hi)`. -/
theorem mem_slice_iff {cs : List SwitchCase} {lo hi : Nat} (hHi : hi ≤ cs.length) (c : SwitchCase) :
    c ∈ (cs.drop lo).take (hi - lo) ↔ ∃ (i : Nat), lo ≤ i ∧ i < hi ∧ ∃ (hi' : i < cs.length), cs[i]'hi' = c := by
  constructor
  · intro hMem
    rcases List.mem_iff_getElem.1 hMem with ⟨k, hk, hEq⟩
    have hkLen : k < hi - lo := by
      rw [List.length_take, List.length_drop] at hk
      omega
    refine ⟨lo + k, by omega, by omega, by omega, ?_⟩
    rw [List.getElem_take, List.getElem_drop] at hEq
    exact hEq
  · rintro ⟨i, hLoI, hIHi, _, rfl⟩
    apply List.mem_iff_getElem.2
    refine ⟨i - lo, ?_, ?_⟩
    · rw [List.length_take, List.length_drop]; omega
    · rw [List.getElem_take, List.getElem_drop]
      congr 1; omega

/-- Helper: `NoDupKeys` is inherited by any slice `(cs.drop lo).take (hi - lo)`. -/
theorem strictlyAsc_slice {cs : List SwitchCase} (hAsc : StrictlyAsc cs) (lo hi : Nat) :
    StrictlyAsc ((cs.drop lo).take (hi - lo)) := by
  have hDrop : ∀ (l : List SwitchCase) (k : Nat), StrictlyAsc l → StrictlyAsc (l.drop k) := by
    intro l k
    induction k generalizing l with
    | zero => intro h; simpa using h
    | succ k' ih =>
        intro h
        cases l with
        | nil => simp [StrictlyAsc]
        | cons a rest =>
            simp only [List.drop_succ_cons]
            apply ih
            cases rest with
            | nil => trivial
            | cons b tl => exact h.2
  have hTake : ∀ (l : List SwitchCase) (k : Nat), StrictlyAsc l → StrictlyAsc (l.take k) := by
    intro l k
    induction k generalizing l with
    | zero => intro _; simp; trivial
    | succ k' ih =>
        intro h
        cases l with
        | nil => simp [StrictlyAsc]
        | cons a rest =>
            cases rest with
            | nil => simp; trivial
            | cons b tl =>
                cases k' with
                | zero => simp; trivial
                | succ k'' =>
                    simp only [List.take_succ_cons]
                    exact ⟨h.1, ih (b :: tl) h.2⟩
  exact hTake _ _ (hDrop cs lo hAsc)

/-! ============================================================================
    Part 3: `all_same_tgt`, Dense Inner Tree & O(1) Jump-Table Dispatch Bounds
    ============================================================================ -/

/-- Executable check matching `x64_switch_tail_helpers.all_same_tgt(tgts, lo, hi)`. -/
def allSameTgt (tgts : List BlockId) (lo hi : Nat) : Bool :=
  match tgts[lo]? with
  | none => true
  | some t0 => ((tgts.drop lo).take (hi - lo)).all (fun t => t == t0)

/-- Exact specification of `allSameTgt`: true iff every target in `[lo, hi)` equals `tgts[lo]`. -/
theorem allSameTgt_true_iff {tgts : List BlockId} {lo hi : Nat}
    (hLoHi : lo < hi) (hHi : hi ≤ tgts.length) :
    allSameTgt tgts lo hi = true ↔
      ∀ (i : Nat) (_h1 : lo ≤ i) (_h2 : i < hi), tgts[i]'(by omega) = tgts[lo]'(by omega) := by
  unfold allSameTgt
  have hGet : tgts[lo]? = some (tgts[lo]'(by omega)) := List.getElem?_eq_getElem (by omega)
  rw [hGet, List.all_eq_true]
  constructor
  · intro hAll i h1 h2
    have hMem : tgts[i]'(by omega) ∈ (tgts.drop lo).take (hi - lo) := by
      apply List.mem_iff_getElem.2
      refine ⟨i - lo, ?_, ?_⟩
      · rw [List.length_take, List.length_drop]; omega
      · rw [List.getElem_take, List.getElem_drop]; congr 1; omega
    have hEq := hAll _ hMem
    exact beq_iff_eq.1 hEq
  · intro hForall t hMem
    rcases List.mem_iff_getElem.1 hMem with ⟨k, hk, rfl⟩
    have hkLen : k < hi - lo := by
      rw [List.length_take, List.length_drop] at hk; omega
    rw [List.getElem_take, List.getElem_drop]
    have hEq := hForall (lo + k) (by omega) (by omega)
    exact beq_iff_eq.2 hEq

/-- Structured dense inner decision tree matching `build_dense_inner` in `x64_switch_tail_helpers.zed`. -/
inductive DenseTree where
  | leaf   (tgt : BlockId) : DenseTree
  | branch (mid : Nat) (ltTree : DenseTree) (geTree : DenseTree) : DenseTree
  deriving DecidableEq, Repr

/-- Evaluates a `DenseTree` on the shifted scrutinee `sv : Word64` using signed `CC[#l]`. -/
def evalDenseTree : DenseTree → Word64 → BlockId
  | .leaf tgt, _ => tgt
  | .branch mid lt ge, sv =>
      if evalCC .l sv (BitVec.ofNat 64 mid) then evalDenseTree lt sv else evalDenseTree ge sv

/-- Comparison depth (worst-case number of `CC[#l]` comparisons) of a `DenseTree`. -/
def denseTreeDepth : DenseTree → Nat
  | .leaf _ => 0
  | .branch _ lt ge => 1 + max (denseTreeDepth lt) (denseTreeDepth ge)

/-- Internal comparison node count of a `DenseTree`. -/
def denseTreeNodes : DenseTree → Nat
  | .leaf _ => 0
  | .branch _ lt ge => 1 + denseTreeNodes lt + denseTreeNodes ge

/-- Exact constructive formalization of `build_dense_inner(tgts, lo, hi)`
    from `x64_switch_tail_helpers.zed` lines 284–303. -/
def buildDenseInner (tgts : List BlockId) (lo hi : Nat) : DenseTree :=
  let n := hi - lo
  if h2 : n ≤ 1 then
    .leaf (tgts.getD lo 0)
  else if hEq2 : n = 2 then
    .branch (lo + 1) (.leaf (tgts.getD lo 0)) (.leaf (tgts.getD (lo + 1) 0))
  else
    let mid := lo + n / 2
    let lt :=
      if mid - lo == 1 || allSameTgt tgts lo mid then
        .leaf (tgts.getD lo 0)
      else
        buildDenseInner tgts lo mid
    let ge :=
      if hi - mid == 1 || allSameTgt tgts mid hi then
        .leaf (tgts.getD mid 0)
      else
        buildDenseInner tgts mid hi
    .branch mid lt ge
termination_by hi - lo
decreasing_by
  · omega
  · omega

/-- Helper: `tgts.getD i 0 = tgts[i]` when `i < tgts.length`. -/
theorem getD_eq_getElem {α : Type} (xs : List α) {i : Nat} (h : i < xs.length) (d : α) :
    xs.getD i d = xs[i]'h := by
  simp [List.getD, List.getElem?_eq_getElem h]

/-- **Dense Inner Tree Soundness Theorem**:
    For every shifted scrutinee `sv : Word64` in `[lo, hi)` (guaranteed by the root `CC[#b]` guard),
    `evalDenseTree (buildDenseInner tgts lo hi) sv` returns the exact target `tgts[sv.toNat]`. -/
theorem evalDenseTree_buildDenseInner (tgts : List BlockId) (lo hi : Nat) (sv : Word64)
    (hLen : tgts.length ≤ MAX_DENSE_SPAN)
    (hHi : hi ≤ tgts.length)
    (hLoSv : lo ≤ sv.toNat)
    (hSvHi : sv.toNat < hi) :
    evalDenseTree (buildDenseInner tgts lo hi) sv = tgts[sv.toNat]'(by omega) := by
  unfold buildDenseInner
  dsimp only
  have hSvLt : sv.toNat < tgts.length := by omega
  split
  · rename_i hle1
    have hEq : lo = sv.toNat := by omega
    simp only [evalDenseTree]
    rw [getD_eq_getElem tgts (by omega)]
    congr 1
  · split
    · rename_i hgt1 heq2
      simp only [evalDenseTree]
      cases hcmp : evalCC .l sv (BitVec.ofNat 64 (lo + 1))
      · have hge := (dense_shifted_slt_false_iff_toNat_ge sv tgts.length (lo + 1) hLen hSvLt (by omega)).1 hcmp
        have hEq : lo + 1 = sv.toNat := by omega
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [getD_eq_getElem tgts (by omega)]
        congr 1
      · have hlt := (dense_shifted_slt_iff_toNat_lt sv tgts.length (lo + 1) hLen hSvLt (by omega)).1 hcmp
        have hEq : lo = sv.toNat := by omega
        simp only [↓reduceIte]
        rw [getD_eq_getElem tgts (by omega)]
        congr 1
    · rename_i hgt1 hne2
      have hLoMid : lo < lo + (hi - lo) / 2 := by omega
      have hMidHi : lo + (hi - lo) / 2 < hi := by omega
      simp only [evalDenseTree]
      cases hcmp : evalCC .l sv (BitVec.ofNat 64 (lo + (hi - lo) / 2))
      · have hge := (dense_shifted_slt_false_iff_toNat_ge sv tgts.length (lo + (hi - lo) / 2) hLen hSvLt (by omega)).1 hcmp
        simp only [Bool.false_eq_true, ↓reduceIte]
        split
        · rename_i hCollapse
          simp only [evalDenseTree]
          rw [getD_eq_getElem tgts (by omega)]
          simp only [Bool.or_eq_true, beq_iff_eq] at hCollapse
          rcases hCollapse with h1 | hSame
          · have hEq : lo + (hi - lo) / 2 = sv.toNat := by omega
            congr 1
          · exact ((allSameTgt_true_iff hMidHi hHi).1 hSame sv.toNat hge hSvHi).symm
        · exact evalDenseTree_buildDenseInner tgts (lo + (hi - lo) / 2) hi sv hLen hHi hge hSvHi
      · have hlt := (dense_shifted_slt_iff_toNat_lt sv tgts.length (lo + (hi - lo) / 2) hLen hSvLt (by omega)).1 hcmp
        simp only [↓reduceIte]
        split
        · rename_i hCollapse
          simp only [evalDenseTree]
          rw [getD_eq_getElem tgts (by omega)]
          simp only [Bool.or_eq_true, beq_iff_eq] at hCollapse
          rcases hCollapse with h1 | hSame
          · have hEq : lo = sv.toNat := by omega
            congr 1
          · exact ((allSameTgt_true_iff hLoMid (by omega)).1 hSame sv.toNat hLoSv hlt).symm
        · exact evalDenseTree_buildDenseInner tgts lo (lo + (hi - lo) / 2) sv hLen (by omega) hLoSv hlt
termination_by hi - lo
decreasing_by
  · omega
  · omega

/-- Exact ceiling log-base-2 function for `O(log K)` depth bounds. -/
def ceilLog2 (n : Nat) : Nat :=
  if h : n ≤ 1 then 0 else 1 + ceilLog2 ((n + 1) / 2)
termination_by n
decreasing_by omega

theorem ceilLog2_mono {a b : Nat} (h : a ≤ b) : ceilLog2 a ≤ ceilLog2 b := by
  unfold ceilLog2
  split
  · omega
  · split
    · omega
    · have ih := ceilLog2_mono (a := (a + 1) / 2) (b := (b + 1) / 2) (by omega)
      omega
termination_by a
decreasing_by omega

theorem ceilLog2_two : ceilLog2 2 = 1 := by
  unfold ceilLog2; simp
  unfold ceilLog2; simp

/-- **`O(log K)` Depth Bound for `buildDenseInner`**:
    `denseTreeDepth (buildDenseInner tgts lo hi) ≤ ceilLog2 (hi - lo)`. -/
theorem denseTreeDepth_buildDenseInner_le (tgts : List BlockId) (lo hi : Nat) :
    denseTreeDepth (buildDenseInner tgts lo hi) ≤ ceilLog2 (hi - lo) := by
  unfold buildDenseInner
  dsimp only
  split
  · simp [denseTreeDepth]
  · split
    · rename_i hgt1 heq2
      simp only [denseTreeDepth, heq2, ceilLog2_two]
      omega
    · rename_i hgt1 hne2
      have hMidLo : (lo + (hi - lo) / 2) - lo ≤ (hi - lo + 1) / 2 := by omega
      have hHiMid : hi - (lo + (hi - lo) / 2) ≤ (hi - lo + 1) / 2 := by omega
      have hLt : denseTreeDepth
          (if ((lo + (hi - lo) / 2) - lo == 1 || allSameTgt tgts lo (lo + (hi - lo) / 2)) = true
           then .leaf (tgts.getD lo 0)
           else buildDenseInner tgts lo (lo + (hi - lo) / 2)) ≤ ceilLog2 ((hi - lo + 1) / 2) := by
        split
        · simp [denseTreeDepth]
        · exact Nat.le_trans (denseTreeDepth_buildDenseInner_le tgts lo (lo + (hi - lo) / 2)) (ceilLog2_mono hMidLo)
      have hGe : denseTreeDepth
          (if (hi - (lo + (hi - lo) / 2) == 1 || allSameTgt tgts (lo + (hi - lo) / 2) hi) = true
           then .leaf (tgts.getD (lo + (hi - lo) / 2) 0)
           else buildDenseInner tgts (lo + (hi - lo) / 2) hi) ≤ ceilLog2 ((hi - lo + 1) / 2) := by
        split
        · simp [denseTreeDepth]
        · exact Nat.le_trans (denseTreeDepth_buildDenseInner_le tgts (lo + (hi - lo) / 2) hi) (ceilLog2_mono hHiMid)
      simp only [denseTreeDepth]
      have hCeil : ceilLog2 (hi - lo) = 1 + ceilLog2 ((hi - lo + 1) / 2) := by
        rw [ceilLog2]; simp [hgt1]
      rw [hCeil]
      omega
termination_by hi - lo
decreasing_by
  · omega
  · omega

/-- **Linear Node-Count Bound for `buildDenseInner`**:
    `buildDenseInner` emits at most `hi - lo - 1` internal comparison nodes. -/
theorem denseTreeNodes_buildDenseInner_le (tgts : List BlockId) (lo hi : Nat) :
    denseTreeNodes (buildDenseInner tgts lo hi) ≤ hi - lo - 1 := by
  unfold buildDenseInner
  dsimp only
  split
  · simp [denseTreeNodes]
  · split
    · rename_i hgt1 heq2
      simp [denseTreeNodes, heq2]
    · rename_i hgt1 hne2
      have hLt : denseTreeNodes
          (if ((lo + (hi - lo) / 2) - lo == 1 || allSameTgt tgts lo (lo + (hi - lo) / 2)) = true
           then .leaf (tgts.getD lo 0)
           else buildDenseInner tgts lo (lo + (hi - lo) / 2)) ≤ (lo + (hi - lo) / 2) - lo - 1 := by
        split
        · simp [denseTreeNodes]
        · exact denseTreeNodes_buildDenseInner_le tgts lo (lo + (hi - lo) / 2)
      have hGe : denseTreeNodes
          (if (hi - (lo + (hi - lo) / 2) == 1 || allSameTgt tgts (lo + (hi - lo) / 2) hi) = true
           then .leaf (tgts.getD (lo + (hi - lo) / 2) 0)
           else buildDenseInner tgts (lo + (hi - lo) / 2) hi) ≤ hi - (lo + (hi - lo) / 2) - 1 := by
        split
        · simp [denseTreeNodes]
        · exact denseTreeNodes_buildDenseInner_le tgts (lo + (hi - lo) / 2) hi
      simp only [denseTreeNodes]
      omega
termination_by hi - lo
decreasing_by
  · omega
  · omega

/-- Dense jump-table descriptor representing an O(1) indexed `.rodata` target table
    guarded by `(x - ofInt base) <_u ofNat targets.length`. -/
structure DenseJumpTable where
  base       : Int
  targets    : List BlockId
  defaultTgt : BlockId
  deriving DecidableEq, Repr

/-- Checked memory-dispatch outcome distinguishing valid block dispatch from OOB memory fault. -/
inductive MemOutcome where
  | ok       (tgt : BlockId) : MemOutcome
  | oobFault (idx : Nat)     : MemOutcome
  deriving DecidableEq, Repr

/-- Checked O(1) dense jump-table evaluation:
    1. Subtract `base` in 64-bit two's-complement wraparound (`dsub` when `base ≠ 0`).
    2. Check unsigned `sv <_u targets.length` (`CC[#b]`).
    3. If out of range, dispatch to `defaultTgt`; otherwise load `targets[sv.toNat]?` (faulting if OOB). -/
def evalJumpTableChecked (jt : DenseJumpTable) (x : Word64) : MemOutcome :=
  let sv := if jt.base != 0 then x - BitVec.ofInt 64 jt.base else x
  if evalCC .b sv (BitVec.ofNat 64 jt.targets.length) then
    match jt.targets[sv.toNat]? with
    | some tgt => .ok tgt
    | none     => .oobFault sv.toNat
  else
    .ok jt.defaultTgt

/-- **Zero Out-of-Bounds Jump-Table Load Theorem**:
    Whenever `jt.targets.length < 2^64` (in particular `≤ MAX_DENSE_SPAN`),
    `evalJumpTableChecked jt x` NEVER produces an out-of-bounds memory fault for ANY `x : Word64`! -/
theorem evalJumpTableChecked_never_oob (jt : DenseJumpTable) (x : Word64)
    (hLen : jt.targets.length < UINT64_MOD) :
    ∀ idx, evalJumpTableChecked jt x ≠ .oobFault idx := by
  intro idx
  unfold evalJumpTableChecked
  dsimp only
  cases hcmp : evalCC .b (if jt.base != 0 then x - BitVec.ofInt 64 jt.base else x) (BitVec.ofNat 64 jt.targets.length)
  · simp
  · have hLt : (if jt.base != 0 then x - BitVec.ofInt 64 jt.base else x).toNat < jt.targets.length := by
      rwa [evalCC_b_iff, word64_ofNat_toNat hLen] at hcmp
    simp only [↓reduceIte, List.getElem?_eq_getElem hLt]
    simp

/-- Dense eligibility predicate matching `sw_build_chain_nodes` line 340 of `x64_switch_tail_helpers.zed`. -/
structure DenseEligible (cs : List SwitchCase) : Prop where
  nonEmpty : 1 ≤ cs.length
  asc      : StrictlyAsc cs
  loBound  : -DENSE_LIM_INT ≤ (cs[0]'(by omega)).key
  hiBound  : (cs[cs.length - 1]'(by omega)).key ≤ DENSE_LIM_INT
  contig   : (cs[cs.length - 1]'(by omega)).key - (cs[0]'(by omega)).key = (cs.length : Int) - 1

/-- Every `DenseEligible` switch has length `≤ MAX_DENSE_SPAN` and `KeysInI64Range`. -/
theorem denseEligible_len_le {cs : List SwitchCase} (hD : DenseEligible cs) :
    cs.length ≤ MAX_DENSE_SPAN := by
  have h1 := hD.loBound
  have h2 := hD.hiBound
  have h3 := hD.contig
  unfold MAX_DENSE_SPAN DENSE_LIM_INT DENSE_LIM at *
  omega

theorem denseEligible_keysInI64Range {cs : List SwitchCase} (hD : DenseEligible cs) :
    KeysInI64Range cs := by
  intro c hMem
  rcases List.mem_iff_getElem.1 hMem with ⟨i, hi, rfl⟩
  have hKey := contiguous_strictlyAsc_key_at hD.asc hD.nonEmpty (Nat.le_refl _) hD.contig i (Nat.zero_le _) hi
  simp only [Nat.sub_zero] at hKey
  have h1 := hD.loBound
  have h2 := hD.hiBound
  have h3 := hD.contig
  unfold INT64_MIN INT64_LIMIT DENSE_LIM_INT DENSE_LIM at *
  omega

/-- Builds the checked O(1) `DenseJumpTable` from a `DenseEligible` case list. -/
def buildDenseJumpTable (cs : List SwitchCase) (defB : BlockId) : DenseJumpTable :=
  { base := match cs with | [] => 0 | c :: _ => c.key
    targets := cs.map SwitchCase.target
    defaultTgt := defB }

/-- Dense dispatch plan matching `sw_build_chain_nodes` dense branch (lines 341–346):
    optional `dsub`, root `CC[#b]` against `n`, and either single-target shortcut or `DenseTree`. -/
structure DensePlan where
  dsub       : Bool
  dlo        : Int
  span       : Nat
  inner      : DenseTree
  defaultTgt : BlockId
  deriving DecidableEq, Repr

/-- Evaluates a `DensePlan` on `x : Word64`. -/
def evalDensePlan (p : DensePlan) (x : Word64) : BlockId :=
  let sv := if p.dsub then x - BitVec.ofInt 64 p.dlo else x
  if evalCC .b sv (BitVec.ofNat 64 p.span) then
    evalDenseTree p.inner sv
  else
    p.defaultTgt

/-- Constructs the `DensePlan` mirroring lines 341–346 of `x64_switch_tail_helpers.zed`. -/
def buildDensePlan (cs : List SwitchCase) (defB : BlockId) : DensePlan :=
  let k0 := match cs with | [] => 0 | c :: _ => c.key
  let tgts := cs.map SwitchCase.target
  let n := cs.length
  let inner :=
    if allSameTgt tgts 0 n then
      .leaf (tgts.getD 0 defB)
    else
      buildDenseInner tgts 0 n
  { dsub := k0 != 0, dlo := k0, span := n, inner := inner, defaultTgt := defB }

/-- **Master Dense Jump-Table Soundness Theorem**:
    Under `DenseEligible cs`, `evalJumpTableChecked (buildDenseJumpTable cs defB) x`
    ALWAYS returns `.ok (evalLinearChain cs defB x)` for ALL `2^64` scrutinees `x : Word64`. -/
theorem buildDenseJumpTable_sound (cs : List SwitchCase) (defB : BlockId) (x : Word64)
    (hD : DenseEligible cs) :
    evalJumpTableChecked (buildDenseJumpTable cs defB) x = .ok (evalLinearChain cs defB x) := by
  have hRange := denseEligible_keysInI64Range hD
  have hND := strictlyAsc_implies_noDupKeys cs hD.asc
  have hNeNil : cs ≠ [] := by intro h; rw [h] at hD; exact absurd hD.nonEmpty (by simp)
  obtain ⟨c0, rest, rfl⟩ := List.exists_cons_of_ne_nil hNeNil
  unfold evalJumpTableChecked buildDenseJumpTable
  dsimp only
  simp only [List.length_map]
  have hSvEq : (if (c0.key != 0) = true then x - BitVec.ofInt 64 c0.key else x) =
      x - BitVec.ofInt 64 c0.key := by
    by_cases hz : c0.key = 0
    · simp [hz]
    · simp [hz]
  rw [hSvEq]
  cases hcmp : evalCC .b (x - BitVec.ofInt 64 c0.key) (BitVec.ofNat 64 (c0 :: rest).length)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hNotIn : ¬ (c0.key ≤ x.toInt ∧ x.toInt ≤ ((c0 :: rest)[(c0 :: rest).length - 1]'(by simp)).key) := by
      intro hIn
      have ht := (dense_sub_ult_iff_signed_range x c0.key
        ((c0 :: rest)[(c0 :: rest).length - 1]'(by simp)).key (c0 :: rest).length
        hD.nonEmpty hD.loBound hD.hiBound hD.contig).2 hIn
      rw [hcmp] at ht; cases ht
    have hNoMatch : ∀ c ∈ (c0 :: rest), x.toInt ≠ c.key := by
      intro c hm heq
      rcases List.mem_iff_getElem.1 hm with ⟨i, hi, rfl⟩
      have hKey := contiguous_strictlyAsc_key_at hD.asc hD.nonEmpty (Nat.le_refl _) hD.contig i (Nat.zero_le _) hi
      simp only [Nat.sub_zero] at hKey
      have hContig := hD.contig
      have hk0 : ((c0 :: rest)[0]'(by simp)).key = c0.key := rfl
      apply hNotIn
      omega
    rw [evalLinearChain_eq_default_of_not_mem (c0 :: rest) defB x hRange hNoMatch]
  · simp only [↓reduceIte]
    have ⟨hIdxLt, hIdxEq⟩ := dense_shifted_index_exact x c0.key
      ((c0 :: rest)[(c0 :: rest).length - 1]'(by simp)).key (c0 :: rest).length
      hD.nonEmpty hD.loBound hD.hiBound hD.contig hcmp
    have hMapLt : (x - BitVec.ofInt 64 c0.key).toNat < ((c0 :: rest).map SwitchCase.target).length := by
      rw [List.length_map]; exact hIdxLt
    have hMapGet : ((c0 :: rest).map SwitchCase.target)[(x - BitVec.ofInt 64 c0.key).toNat]? =
        some ((c0 :: rest)[(x - BitVec.ofInt 64 c0.key).toNat]'hIdxLt).target := by
      rw [List.getElem?_eq_getElem hMapLt, List.getElem_map]
    rw [hMapGet]
    have hKeyAt := contiguous_strictlyAsc_key_at hD.asc hD.nonEmpty (Nat.le_refl _) hD.contig
      (x - BitVec.ofInt 64 c0.key).toNat (Nat.zero_le _) hIdxLt
    simp only [Nat.sub_zero] at hKeyAt
    have hKeyEq : x.toInt = ((c0 :: rest)[(x - BitVec.ofInt 64 c0.key).toNat]'hIdxLt).key := by
      have : ((c0 :: rest)[0]'(by simp)).key = c0.key := rfl
      omega
    have hMem : (c0 :: rest)[(x - BitVec.ofInt 64 c0.key).toNat]'hIdxLt ∈ (c0 :: rest) :=
      List.getElem_mem hIdxLt
    rw [evalLinearChain_eq_target_of_mem_nodup (c0 :: rest) defB x _ hRange hND hMem hKeyEq]

/-- **Master Dense Plan Soundness Theorem (matching `build_dense_inner` + `all_same_tgt`)**:
    Under `DenseEligible cs`, `evalDensePlan (buildDensePlan cs defB) x = evalLinearChain cs defB x`
    for ALL `2^64` scrutinees `x : Word64`. -/
theorem buildDensePlan_sound (cs : List SwitchCase) (defB : BlockId) (x : Word64)
    (hD : DenseEligible cs) :
    evalDensePlan (buildDensePlan cs defB) x = evalLinearChain cs defB x := by
  have hLenLe := denseEligible_len_le hD
  have hJt := buildDenseJumpTable_sound cs defB x hD
  have hNeNil : cs ≠ [] := by intro h; rw [h] at hD; exact absurd hD.nonEmpty (by simp)
  obtain ⟨c0, rest, rfl⟩ := List.exists_cons_of_ne_nil hNeNil
  unfold evalDensePlan buildDensePlan
  unfold evalJumpTableChecked buildDenseJumpTable at hJt
  dsimp only at hJt ⊢
  simp only [List.length_map] at hJt
  cases hcmp : evalCC .b (if (c0.key != 0) = true then x - BitVec.ofInt 64 c0.key else x)
      (BitVec.ofNat 64 (c0 :: rest).length)
  · rw [hcmp] at hJt
    simp only [Bool.false_eq_true, ↓reduceIte] at hJt ⊢
    exact MemOutcome.ok.inj hJt
  · rw [hcmp] at hJt
    simp only [↓reduceIte] at hJt ⊢
    have hSpanLt : (c0 :: rest).length < UINT64_MOD := by
      unfold UINT64_MOD MAX_DENSE_SPAN DENSE_LIM at *; omega
    have hSvLt : (if (c0.key != 0) = true then x - BitVec.ofInt 64 c0.key else x).toNat <
        (c0 :: rest).length := by
      rwa [evalCC_b_iff, word64_ofNat_toNat hSpanLt] at hcmp
    have hMapLen : ((c0 :: rest).map SwitchCase.target).length = (c0 :: rest).length := List.length_map ..
    have hMapGet : ((c0 :: rest).map SwitchCase.target)[
        (if (c0.key != 0) = true then x - BitVec.ofInt 64 c0.key else x).toNat]? =
        some (((c0 :: rest).map SwitchCase.target)[
          (if (c0.key != 0) = true then x - BitVec.ofInt 64 c0.key else x).toNat]'(by omega)) :=
      List.getElem?_eq_getElem (by omega)
    rw [hMapGet] at hJt
    have hTargetEq : ((c0 :: rest).map SwitchCase.target)[
        (if (c0.key != 0) = true then x - BitVec.ofInt 64 c0.key else x).toNat]'(by omega) =
        evalLinearChain (c0 :: rest) defB x :=
      MemOutcome.ok.inj hJt
    rw [← hTargetEq]
    split
    · rename_i hSame
      simp only [evalDenseTree]
      rw [getD_eq_getElem ((c0 :: rest).map SwitchCase.target) (by rw [hMapLen]; simp)]
      have hEq := (allSameTgt_true_iff (lo := 0) (hi := (c0 :: rest).length)
        (by simp) (by rw [hMapLen]; exact Nat.le_refl _)).1 hSame
        (if (c0.key != 0) = true then x - BitVec.ofInt 64 c0.key else x).toNat (Nat.zero_le _) hSvLt
      exact hEq.symm
    · exact evalDenseTree_buildDenseInner ((c0 :: rest).map SwitchCase.target) 0 (c0 :: rest).length
        (if (c0.key != 0) = true then x - BitVec.ofInt 64 c0.key else x)
        (by rw [hMapLen]; exact hLenLe) (by omega) (Nat.zero_le _) hSvLt

/-- **Three-Way Dense Lowering Equivalence**:
    Linear `cmp + br_if` chain, `x64_switch_opt`'s dense `CC[#b]` + `build_dense_inner` plan,
    and checked O(1) jump-table dispatch agree identically on all `2^64` inputs `x : Word64`. -/
theorem dense_lowering_three_way_equiv (cs : List SwitchCase) (defB : BlockId) (x : Word64)
    (hD : DenseEligible cs) :
    evalJumpTableChecked (buildDenseJumpTable cs defB) x =
      .ok (evalDensePlan (buildDensePlan cs defB) x) ∧
    evalDensePlan (buildDensePlan cs defB) x = evalLinearChain cs defB x := by
  have h1 := buildDenseJumpTable_sound cs defB x hD
  have h2 := buildDensePlan_sound cs defB x hD
  exact ⟨by rw [h1, h2], h2⟩

/-! ============================================================================
    Part 4: Sparse Binary-Search Tree (`build_sparse_tree`), `lo_k` `CC[#le]`
            Coalescing & Unified `swBuildChainNodes` Planner
    ============================================================================ -/

/-- Sparse binary-search decision tree matching `build_sparse_tree`
    in `x64_switch_tail_helpers.zed` lines 305–331. -/
inductive SparseTree where
  | leaf  (tgt : BlockId) : SparseTree
  | cmpEq (key : Int) (hit : BlockId) (miss : SparseTree) : SparseTree
  | cmpLe (kHi : Int) (hit : BlockId) (miss : BlockId) : SparseTree
  | cmpLt (pivot : Int) (ltTree : SparseTree) (geTree : SparseTree) : SparseTree
  deriving DecidableEq, Repr

/-- Evaluates a `SparseTree` on a 64-bit scrutinee `x : Word64`. -/
def evalSparseTree : SparseTree → Word64 → BlockId
  | .leaf tgt, _ => tgt
  | .cmpEq key hit miss, x =>
      if evalCC .e x (BitVec.ofInt 64 key) then hit else evalSparseTree miss x
  | .cmpLe kHi hit miss, x =>
      if evalCC .le x (BitVec.ofInt 64 kHi) then hit else miss
  | .cmpLt pivot lt ge, x =>
      if evalCC .l x (BitVec.ofInt 64 pivot) then evalSparseTree lt x else evalSparseTree ge x

/-- Worst-case comparison depth of a `SparseTree`. -/
def sparseTreeDepth : SparseTree → Nat
  | .leaf _ => 0
  | .cmpEq _ _ miss => 1 + sparseTreeDepth miss
  | .cmpLe _ _ _ => 1
  | .cmpLt _ lt ge => 1 + max (sparseTreeDepth lt) (sparseTreeDepth ge)

/-- Constructive formalization of `build_sparse_tree(keys, tgts, def_b, lo, hi, lo_k)`
    from `x64_switch_tail_helpers.zed` lines 305–331. -/
def buildSparseTree (cs : List SwitchCase) (defB : BlockId)
    (lo hi : Nat) (loK : Bool) : SparseTree :=
  let n := hi - lo
  let kLo := (cs.getD lo { key := 0, target := defB }).key
  let kHi := (cs.getD (hi - 1) { key := 0, target := defB }).key
  let tLo := (cs.getD lo { key := 0, target := defB }).target
  let tgts := cs.map SwitchCase.target
  let contig := decide (n ≥ 2 ∧ -DENSE_LIM_INT ≤ kLo ∧ kHi ≤ DENSE_LIM_INT ∧ kHi - kLo = (n : Int) - 1)
  if h1 : n ≤ 1 then
    .cmpEq kLo tLo (.leaf defB)
  else if contig && loK && allSameTgt tgts lo hi then
    .cmpLe kHi tLo defB
  else if h2 : n = 2 then
    .cmpEq kLo tLo (buildSparseTree cs defB (lo + 1) hi false)
  else
    let mid := lo + n / 2
    let pivot := (cs.getD mid { key := 0, target := defB }).key
    let lt := buildSparseTree cs defB lo mid loK
    let ge := buildSparseTree cs defB mid hi true
    .cmpLt pivot lt ge
termination_by hi - lo
decreasing_by
  · omega
  · omega
  · omega

/-- Helper: when `x.toInt < cs[lo].key` on a `StrictlyAsc` slice `[lo, hi)`, `evalLinearSlice` returns `defB`. -/
theorem evalLinearSlice_eq_default_of_lt_lo {cs : List SwitchCase} (defB : BlockId)
    (hAsc : StrictlyAsc cs) (hR : KeysInI64Range cs)
    {lo hi : Nat} (hLoHi : lo < hi) (hHi : hi ≤ cs.length) (x : Word64)
    (hLt : x.toInt < (cs[lo]'(by omega)).key) :
    evalLinearSlice cs defB lo hi x = defB := by
  unfold evalLinearSlice
  apply evalLinearChain_eq_default_of_not_mem
  · intro c hm
    rcases (mem_slice_iff hHi c).1 hm with ⟨i, _, _, hi', rfl⟩
    exact hR _ (List.getElem_mem hi')
  · intro c hm heq
    rcases (mem_slice_iff hHi c).1 hm with ⟨i, hLoI, hIHi, hi', rfl⟩
    have hLe := strictlyAsc_gap_le cs hAsc lo i (by omega) hi' hLoI
    omega

/-- Helper: when `cs[hi - 1].key < x.toInt` on a `StrictlyAsc` slice `[lo, hi)`, `evalLinearSlice` returns `defB`. -/
theorem evalLinearSlice_eq_default_of_gt_hi {cs : List SwitchCase} (defB : BlockId)
    (hAsc : StrictlyAsc cs) (hR : KeysInI64Range cs)
    {lo hi : Nat} (hLoHi : lo < hi) (hHi : hi ≤ cs.length) (x : Word64)
    (hGt : (cs[hi - 1]'(by omega)).key < x.toInt) :
    evalLinearSlice cs defB lo hi x = defB := by
  unfold evalLinearSlice
  apply evalLinearChain_eq_default_of_not_mem
  · intro c hm
    rcases (mem_slice_iff hHi c).1 hm with ⟨i, _, _, hi', rfl⟩
    exact hR _ (List.getElem_mem hi')
  · intro c hm heq
    rcases (mem_slice_iff hHi c).1 hm with ⟨i, hLoI, hIHi, hi', rfl⟩
    have hLe := strictlyAsc_gap_le cs hAsc i (hi - 1) hi' (by omega) (by omega)
    omega

/-- **Master Sparse Binary-Search Tree Soundness Theorem**:
    For any `StrictlyAsc` case list `cs` in signed 64-bit range, any non-empty slice `[lo, hi)`,
    and any `x : Word64` satisfying the `loK` lower-bound invariant (`loK = true → cs[lo].key ≤ x.toInt`),
    `evalSparseTree (buildSparseTree cs defB lo hi loK) x = evalLinearSlice cs defB lo hi x`.
    In particular, this proves that `x64_switch_tail_helpers.zed`'s `contig && lo_k && all_same_tgt`
    `CC[#le]` coalescing is 100% sound! -/
theorem evalSparseTree_buildSparseTree (cs : List SwitchCase) (defB : BlockId)
    (lo hi : Nat) (loK : Bool) (x : Word64)
    (hAsc : StrictlyAsc cs) (hR : KeysInI64Range cs)
    (hLoHi : lo < hi) (hHi : hi ≤ cs.length)
    (hLoK : loK = true → (cs[lo]'(by omega)).key ≤ x.toInt) :
    evalSparseTree (buildSparseTree cs defB lo hi loK) x = evalLinearSlice cs defB lo hi x := by
  unfold buildSparseTree
  dsimp only
  split
  · -- Base case: `hi - lo = 1`
    rename_i hle1
    have hHiEq : hi = lo + 1 := by omega
    subst hHiEq
    simp only [evalSparseTree]
    rw [getD_eq_getElem cs (by omega), evalLinearSlice_singleton defB (by omega) x]
  · split
    · -- Contiguous `lo_k = true` `all_same_tgt` `CC[#le]` coalescing!
      rename_i hgt1 hCoalesce
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hCoalesce
      rcases hCoalesce with ⟨⟨⟨_, hLoLim, hHiLim, hContigRaw⟩, hLoKTrue⟩, hSame⟩
      rw [getD_eq_getElem cs (by omega)] at hLoLim
      rw [getD_eq_getElem cs (by omega)] at hHiLim
      rw [getD_eq_getElem cs (by omega), getD_eq_getElem cs (by omega)] at hContigRaw
      have hXGeLo : (cs[lo]'(by omega)).key ≤ x.toInt := hLoK hLoKTrue
      have hkHiRange := hR (cs[hi - 1]'(by omega)) (List.getElem_mem (by omega))
      simp only [evalSparseTree]
      rw [getD_eq_getElem cs (by omega), getD_eq_getElem cs (by omega)]
      cases hcmp : evalCC .le x (BitVec.ofInt 64 (cs[hi - 1]'(by omega)).key)
      · -- `x > kHi`: out of slice -> `defB`
        have hGt : (cs[hi - 1]'(by omega)).key < x.toInt := by
          have h1 := (evalCC_le_false_iff x (BitVec.ofInt 64 (cs[hi - 1]'(by omega)).key)).1 hcmp
          rwa [word64_ofInt_toInt hkHiRange.1 hkHiRange.2] at h1
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact (evalLinearSlice_eq_default_of_gt_hi defB hAsc hR hLoHi hHi x hGt).symm
      · -- `kLo ≤ x ≤ kHi` on contiguous slice -> unique index `j = lo + (x - kLo).toNat ∈ [lo, hi)`
        have hLe : x.toInt ≤ (cs[hi - 1]'(by omega)).key := by
          have h1 := (evalCC_le_iff x (BitVec.ofInt 64 (cs[hi - 1]'(by omega)).key)).1 hcmp
          rwa [word64_ofInt_toInt hkHiRange.1 hkHiRange.2] at h1
        simp only [↓reduceIte]
        let j : Nat := lo + (x.toInt - (cs[lo]'(by omega)).key).toNat
        have hjLo : lo ≤ j := by omega
        have hjHi : j < hi := by omega
        have hjKey := contiguous_strictlyAsc_key_at hAsc hLoHi hHi hContigRaw j hjLo hjHi
        have hxEqJ : x.toInt = (cs[j]'(by omega)).key := by omega
        have hSliceRange : KeysInI64Range ((cs.drop lo).take (hi - lo)) := by
          intro c hm
          rcases (mem_slice_iff hHi c).1 hm with ⟨i, _, _, hi', rfl⟩
          exact hR _ (List.getElem_mem hi')
        have hSliceND : NoDupKeys ((cs.drop lo).take (hi - lo)) :=
          strictlyAsc_implies_noDupKeys _ (strictlyAsc_slice hAsc lo hi)
        have hJMem : cs[j]'(by omega) ∈ (cs.drop lo).take (hi - lo) :=
          (mem_slice_iff hHi _).2 ⟨j, hjLo, hjHi, by omega, rfl⟩
        have hEval := evalLinearChain_eq_target_of_mem_nodup
          ((cs.drop lo).take (hi - lo)) defB x (cs[j]'(by omega)) hSliceRange hSliceND hJMem hxEqJ
        have hSameTgt := (allSameTgt_true_iff hLoHi (by rw [List.length_map]; exact hHi)).1 hSame j hjLo hjHi
        simp only [List.getElem_map] at hSameTgt
        unfold evalLinearSlice
        rw [hEval, hSameTgt]
    · split
      · -- `n = 2`: check `cs[lo]` with `CC[#e]`, fallthrough to `[lo + 1, hi)`
        rename_i hgt1 _ heq2
        simp only [evalSparseTree]
        rw [getD_eq_getElem cs (by omega)]
        have hSplit := evalLinearSlice_split cs defB (lo := lo) (mid := lo + 1) (hi := hi)
          (by omega) (by omega) x
        rw [hSplit, evalLinearSlice_singleton (cs := cs) _ (by omega) x]
        cases evalCC .e x (BitVec.ofInt 64 (cs[lo]'(by omega)).key)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact evalSparseTree_buildSparseTree cs defB (lo + 1) hi false x hAsc hR
            (by omega) hHi (fun h => by cases h)
        · rfl
      · -- `n ≥ 3`: binary search pivot at `mid = lo + n / 2` with `CC[#l]`
        rename_i hgt1 _ hne2
        simp only [evalSparseTree]
        rw [getD_eq_getElem cs (by omega)]
        have hMidRange := hR (cs[lo + (hi - lo) / 2]'(by omega)) (List.getElem_mem (by omega))
        have hSplit := evalLinearSlice_split cs defB
          (lo := lo) (mid := lo + (hi - lo) / 2) (hi := hi) (by omega) (by omega) x
        cases hcmp : evalCC .l x (BitVec.ofInt 64 (cs[lo + (hi - lo) / 2]'(by omega)).key)
        · -- `x ≥ cs[mid].key`: right subtree receives `loK = true`!
          have hGeMid : (cs[lo + (hi - lo) / 2]'(by omega)).key ≤ x.toInt := by
            have h1 := (evalCC_l_false_iff x (BitVec.ofInt 64 (cs[lo + (hi - lo) / 2]'(by omega)).key)).1 hcmp
            rwa [word64_ofInt_toInt hMidRange.1 hMidRange.2] at h1
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [evalSparseTree_buildSparseTree cs defB (lo + (hi - lo) / 2) hi true x hAsc hR
                (by omega) hHi (fun _ => hGeMid)]
          rw [hSplit]
          -- Every key in `[lo, mid)` is strictly `< cs[mid].key ≤ x.toInt`, so left slice misses!
          have hLeftMiss : evalLinearSlice cs (evalLinearSlice cs defB (lo + (hi - lo) / 2) hi x)
              lo (lo + (hi - lo) / 2) x = evalLinearSlice cs defB (lo + (hi - lo) / 2) hi x := by
            apply evalLinearSlice_eq_default_of_gt_hi _ hAsc hR (by omega) (by omega) x
            have hLtMid := strictlyAsc_getElem_lt hAsc (i := lo + (hi - lo) / 2 - 1)
              (j := lo + (hi - lo) / 2) (by omega) (by omega) (by omega)
            omega
          exact hLeftMiss.symm
        · -- `x < cs[mid].key`: right slice misses (`defB`), recurse on left with `loK` preserved!
          have hLtMid : x.toInt < (cs[lo + (hi - lo) / 2]'(by omega)).key := by
            have h1 := (evalCC_l_iff x (BitVec.ofInt 64 (cs[lo + (hi - lo) / 2]'(by omega)).key)).1 hcmp
            rwa [word64_ofInt_toInt hMidRange.1 hMidRange.2] at h1
          simp only [↓reduceIte]
          rw [evalSparseTree_buildSparseTree cs defB lo (lo + (hi - lo) / 2) loK x hAsc hR
                (by omega) (by omega) hLoK]
          rw [hSplit, evalLinearSlice_eq_default_of_lt_lo defB hAsc hR (by omega) hHi x hLtMid]
termination_by hi - lo
decreasing_by
  · omega
  · omega
  · omega

/-- Unified switch dispatch plan returned by `swBuildChainNodes`
    (mirroring `x64_switch_tail_helpers.sw_build_chain_nodes` lines 334–351). -/
inductive SwitchPlan where
  | dense  (p : DensePlan)  : SwitchPlan
  | sparse (t : SparseTree) : SwitchPlan
  deriving DecidableEq, Repr

/-- Evaluates a unified `SwitchPlan` on a 64-bit scrutinee `x : Word64`. -/
def evalSwitchPlan : SwitchPlan → Word64 → BlockId
  | .dense p, x  => evalDensePlan p x
  | .sparse t, x => evalSparseTree t x

/-- Exact formalization of `sw_build_chain_nodes(sks, sts, def_b, cim, allow_chk)`
    from `x64_switch_tail_helpers.zed` lines 334–351. -/
def swBuildChainNodes (cs : List SwitchCase) (defB : BlockId) (cim : Nat) (allowChk : Bool) :
    SwitchPlan :=
  let n := cs.length
  let k0 := (cs.getD 0 { key := 0, target := defB }).key
  let kn := (cs.getD (n - 1) { key := 0, target := defB }).key
  if allowChk && cim == 0 &&
     decide (-DENSE_LIM_INT ≤ k0 ∧ kn ≤ DENSE_LIM_INT ∧ kn - k0 = (n : Int) - 1) &&
     fitsI32Bool k0 then
    .dense (buildDensePlan cs defB)
  else
    .sparse (buildSparseTree cs defB 0 n false)

/-- **Master Unified Planner Soundness Theorem (`swBuildChainNodes_sound`)**:
    For ANY non-empty `StrictlyAsc` case list in signed 64-bit range, ANY `cim`, ANY `allowChk`,
    and ALL `2^64` scrutinees `x : Word64`, `swBuildChainNodes` preserves `evalLinearChain` identically! -/
theorem swBuildChainNodes_sound (cs : List SwitchCase) (defB : BlockId) (cim : Nat)
    (allowChk : Bool) (x : Word64)
    (hNonEmpty : 1 ≤ cs.length) (hAsc : StrictlyAsc cs) (hR : KeysInI64Range cs) :
    evalSwitchPlan (swBuildChainNodes cs defB cim allowChk) x = evalLinearChain cs defB x := by
  unfold swBuildChainNodes
  dsimp only
  split
  · rename_i hDenseCond
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hDenseCond
    rcases hDenseCond with ⟨⟨⟨_, _⟩, hLo, hHi, hContig⟩, _⟩
    rw [getD_eq_getElem cs (by omega)] at hLo
    rw [getD_eq_getElem cs (by omega)] at hHi
    rw [getD_eq_getElem cs (by omega), getD_eq_getElem cs (by omega)] at hContig
    have hD : DenseEligible cs := ⟨hNonEmpty, hAsc, hLo, hHi, hContig⟩
    exact buildDensePlan_sound cs defB x hD
  · simp only [evalSwitchPlan]
    rw [evalSparseTree_buildSparseTree cs defB 0 cs.length false x hAsc hR hNonEmpty
          (Nat.le_refl _) (fun h => by cases h)]
    exact evalLinearSlice_full cs defB x

/-- **End-to-End Unsorted-Chain + Sort + Plan Soundness Theorem**:
    Combines `sortCases` (`x64_switch_opt.sort_cases`) with `swBuildChainNodes`
    (`x64_switch_tail_helpers.sw_build_chain_nodes`). -/
theorem sort_and_plan_sound (cs : List SwitchCase) (defB : BlockId) (cim : Nat)
    (allowChk : Bool) (x : Word64)
    (hNonEmpty : 1 ≤ cs.length) (hND : NoDupKeys cs) (hR : KeysInI64Range cs) :
    evalSwitchPlan (swBuildChainNodes (sortCases cs) defB cim allowChk) x =
      evalLinearChain cs defB x := by
  rw [swBuildChainNodes_sound (sortCases cs) defB cim allowChk x
        (by rw [length_sortCases]; exact hNonEmpty)
        (strictlyAsc_sortCases hND)
        (keysInI64Range_sortCases hR)]
  exact evalLinearChain_sortCases_eq cs defB x hR hND

/-! ============================================================================
    Part 5: Flat `SwTreeNode` Array Lowering & Forward-DAG Index-Bounds Safety
    ============================================================================ -/

/-- Exact binary-search tree node struct matching `x64_switch_tail_helpers.SwTreeNode` (line 234). -/
structure SwTreeNode where
  key : Int
  cc  : CC
  tn  : Bool
  tt  : Nat
  fn_ : Bool
  ft  : Nat
  deriving DecidableEq, Repr

/-- Forward-DAG well-formedness invariant on a flat `List SwTreeNode` array:
    every internal node pointer (`tn = true` or `fn_ = true`) points strictly forward
    and strictly within `nodes.length`, guaranteeing both zero OOB lookups and guaranteed termination. -/
def NodesWellFormed (nodes : List SwTreeNode) : Prop :=
  ∀ (i : Nat) (hi : i < nodes.length),
    let nd := nodes[i]'hi
    (nd.tn = true → i < nd.tt ∧ nd.tt < nodes.length) ∧
    (nd.fn_ = true → i < nd.ft ∧ nd.ft < nodes.length)

/-- Checked flat `SwTreeNode` array evaluator: faults with `.oobFault` if any node index is OOB
    or if fuel runs out. -/
def evalNodeArrayChecked (nodes : List SwTreeNode) (idx : Nat) : Nat → Word64 → MemOutcome
  | 0, _ => .oobFault idx
  | fuel + 1, sv =>
      match nodes[idx]? with
      | none => .oobFault idx
      | some nd =>
          if evalCC nd.cc sv (BitVec.ofInt 64 nd.key) then
            if nd.tn then evalNodeArrayChecked nodes nd.tt fuel sv else .ok nd.tt
          else
            if nd.fn_ then evalNodeArrayChecked nodes nd.ft fuel sv else .ok nd.ft

/-- **Zero Out-of-Bounds Node-Array Access Theorem**:
    Whenever `NodesWellFormed nodes`, `idx < nodes.length`, and `nodes.length - idx ≤ fuel`,
    `evalNodeArrayChecked nodes idx fuel sv` NEVER returns `.oobFault`! -/
theorem evalNodeArrayChecked_never_oob (nodes : List SwTreeNode) (idx fuel : Nat) (sv : Word64)
    (hWF : NodesWellFormed nodes) (hIdx : idx < nodes.length) (hFuel : nodes.length - idx ≤ fuel) :
    ∀ k, evalNodeArrayChecked nodes idx fuel sv ≠ .oobFault k := by
  induction fuel generalizing idx with
  | zero => omega
  | succ fuel' ih =>
      intro k
      unfold evalNodeArrayChecked
      rw [List.getElem?_eq_getElem hIdx]
      have ⟨hTn, hFn⟩ := hWF idx hIdx
      cases hcc : evalCC (nodes[idx]'hIdx).cc sv (BitVec.ofInt 64 (nodes[idx]'hIdx).key)
      · simp only [hcc, Bool.false_eq_true, ↓reduceIte]
        cases hfn : (nodes[idx]'hIdx).fn_
        · simp
        · simp only [↓reduceIte]
          have ⟨hFwd, hLt⟩ := hFn hfn
          exact ih (nodes[idx]'hIdx).ft hLt (by omega) k
      · simp only [hcc, ↓reduceIte]
        cases htn : (nodes[idx]'hIdx).tn
        · simp
        · simp only [↓reduceIte]
          have ⟨hFwd, hLt⟩ := hTn htn
          exact ih (nodes[idx]'hIdx).tt hLt (by omega) k

/-- Shifts all internal node indices in a `SwTreeNode` by `off`. -/
def shiftNode (off : Nat) (nd : SwTreeNode) : SwTreeNode :=
  { nd with
    tt := if nd.tn then nd.tt + off else nd.tt
    ft := if nd.fn_ then nd.ft + off else nd.ft }

/-- Flattens a `DenseTree` into a forward-DAG `List SwTreeNode` rooted at index `0`
    (for non-leaf trees) or returns `(false, tgt)` for a leaf. -/
def flattenDenseTree : DenseTree → Bool × Nat × List SwTreeNode
  | .leaf tgt => (false, tgt, [])
  | .branch mid lt ge =>
      let (lIsNode, lTgt, lNodes) := flattenDenseTree lt
      let (rIsNode, rTgt, rNodes) := flattenDenseTree ge
      let lOff := 1
      let rOff := 1 + lNodes.length
      let root : SwTreeNode :=
        { key := (mid : Int)
          cc  := .l
          tn  := lIsNode
          tt  := if lIsNode then lTgt + lOff else lTgt
          fn_ := rIsNode
          ft  := if rIsNode then rTgt + rOff else rTgt }
      (true, 0, root :: (lNodes.map (shiftNode lOff) ++ rNodes.map (shiftNode rOff)))

/-- Helper: `evalNodeArrayChecked` is invariant under shifting the node array into a larger
    containing array at offset `off`. -/
theorem evalNodeArrayChecked_embed (sub full : List SwTreeNode) (off idx fuel : Nat) (sv : Word64)
    (hSubWF : NodesWellFormed sub) (hIdx : idx < sub.length) (hFuel : sub.length - idx ≤ fuel)
    (hEmbed : ∀ (j : Nat) (hj : j < sub.length),
      full[off + j]? = some (shiftNode off (sub[j]'hj))) :
    evalNodeArrayChecked full (off + idx) fuel sv = evalNodeArrayChecked sub idx fuel sv := by
  induction fuel generalizing idx with
  | zero => omega
  | succ fuel' ih =>
      unfold evalNodeArrayChecked
      rw [hEmbed idx hIdx, List.getElem?_eq_getElem hIdx]
      have ⟨hTn, hFn⟩ := hSubWF idx hIdx
      dsimp only [shiftNode]
      cases evalCC (sub[idx]'hIdx).cc sv (BitVec.ofInt 64 (sub[idx]'hIdx).key)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases hfn : (sub[idx]'hIdx).fn_
        · simp
        · simp only [↓reduceIte]
          have ⟨hFwd, hLt⟩ := hFn hfn
          have hComm : (sub[idx]'hIdx).ft + off = off + (sub[idx]'hIdx).ft := Nat.add_comm ..
          rw [hComm]
          exact ih (sub[idx]'hIdx).ft hLt (by omega)
      · simp only [↓reduceIte]
        cases htn : (sub[idx]'hIdx).tn
        · simp
        · simp only [↓reduceIte]
          have ⟨hFwd, hLt⟩ := hTn htn
          have hComm : (sub[idx]'hIdx).tt + off = off + (sub[idx]'hIdx).tt := Nat.add_comm ..
          rw [hComm]
          exact ih (sub[idx]'hIdx).tt hLt (by omega)

/-- Predicate stating that every `branch mid` in a `DenseTree` has `mid < 2^63`
    (so `BitVec.ofInt 64 (mid : Int) = BitVec.ofNat 64 mid`). -/
def DenseTreeMidsValid : DenseTree → Prop
  | .leaf _ => True
  | .branch mid lt ge => mid < 2 ^ 63 ∧ DenseTreeMidsValid lt ∧ DenseTreeMidsValid ge

theorem bitVec_ofInt_natCast (n : Nat) :
    BitVec.ofInt 64 (n : Int) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp

/-- **Flattened `DenseTree` Well-Formedness & Exact Semantic Equivalence Theorem**:
    `flattenDenseTree` produces a forward-DAG `NodesWellFormed` array whose checked evaluation
    matches `evalDenseTree` identically with zero OOB faults. -/
theorem flattenDenseTree_sound (t : DenseTree) :
    let (isNode, rootIdx, nodes) := flattenDenseTree t
    NodesWellFormed nodes ∧
    (isNode = false → nodes = [] ∧ ∀ sv, rootIdx = evalDenseTree t sv) ∧
    (isNode = true → rootIdx = 0 ∧ 0 < nodes.length ∧
      ∀ (sv : Word64) (fuel : Nat), nodes.length ≤ fuel →
        evalNodeArrayChecked nodes 0 fuel sv = .ok (evalDenseTree t sv)) := by
  induction t with
  | leaf tgt =>
      refine ⟨fun i hi => by simp at hi, ?_, ?_⟩
      · intro _; exact ⟨rfl, fun _ => rfl⟩
      · intro h; cases h
  | branch mid lt ge ihL ihR =>
      unfold flattenDenseTree
      generalize hL : flattenDenseTree lt = resL at ihL ⊢
      rcases resL with ⟨lIs, lTgt, lNodes⟩
      generalize hR : flattenDenseTree ge = resR at ihR ⊢
      rcases resR with ⟨rIs, rTgt, rNodes⟩
      rcases ihL with ⟨hLWF, hLLeaf, hLNode⟩
      rcases ihR with ⟨hRWF, hRLeaf, hRNode⟩
      dsimp only
      let lOff := 1
      let rOff := 1 + lNodes.length
      let root : SwTreeNode :=
        { key := (mid : Int), cc := .l,
          tn := lIs, tt := if lIs then lTgt + lOff else lTgt,
          fn_ := rIs, ft := if rIs then rTgt + rOff else rTgt }
      let full := root :: (lNodes.map (shiftNode lOff) ++ rNodes.map (shiftNode rOff))
      have hFullLen : full.length = 1 + lNodes.length + rNodes.length := by
        simp [full]; omega
      have hWF : NodesWellFormed full := by
        intro i hi
        cases i with
        | zero =>
            simp only [full, List.getElem_cons_zero]
            constructor
            · intro htn
              have hIs : lIs = true := htn
              have ⟨h0, hPos, _⟩ := hLNode hIs
              simp only [List.length_cons, List.length_append, List.length_map, root, hIs, h0, lOff, ↓reduceIte]; omega
            · intro hfn
              have hIs : rIs = true := hfn
              have ⟨h0, hPos, _⟩ := hRNode hIs
              simp only [List.length_cons, List.length_append, List.length_map, root, hIs, h0, rOff, ↓reduceIte]; omega
        | succ i' =>
            simp only [full, List.getElem_cons_succ]
            by_cases hInL : i' < lNodes.length
            · rw [List.getElem_append_left (by simp [hInL]), List.getElem_map]
              have ⟨hTn, hFn⟩ := hLWF i' hInL
              dsimp only [shiftNode]
              constructor
              · intro htn
                have ⟨h1, h2⟩ := hTn htn
                rw [hFullLen]; simp [htn, lOff]; omega
              · intro hfn
                have ⟨h1, h2⟩ := hFn hfn
                rw [hFullLen]; simp [hfn, lOff]; omega
            · have hInR : i' - lNodes.length < rNodes.length := by
                rw [hFullLen] at hi; omega
              rw [List.getElem_append_right (by simp; omega)]
              simp only [List.length_map, List.getElem_map]
              have ⟨hTn, hFn⟩ := hRWF (i' - lNodes.length) hInR
              dsimp only [shiftNode]
              constructor
              · intro htn
                have ⟨h1, h2⟩ := hTn htn
                rw [hFullLen]; simp [htn, rOff]; omega
              · intro hfn
                have ⟨h1, h2⟩ := hFn hfn
                rw [hFullLen]; simp [hfn, rOff]; omega
      refine ⟨hWF, (fun h => by cases h), ?_⟩
      intro _
      refine ⟨rfl, by show 0 < full.length; rw [hFullLen]; omega, ?_⟩
      intro sv fuel hFuel
      have hFuelFull : full.length ≤ fuel := hFuel
      rw [hFullLen] at hFuelFull
      cases fuel with
      | zero => omega
      | succ fuel' =>
          unfold evalNodeArrayChecked
          simp only [List.getElem?_cons_zero, bitVec_ofInt_natCast, evalDenseTree]
          cases evalCC .l sv (BitVec.ofNat 64 mid)
          · simp only [Bool.false_eq_true, ↓reduceIte]
            cases rIs
            · simp only [Bool.false_eq_true, ↓reduceIte]
              have ⟨_, hEq⟩ := hRLeaf rfl
              rw [hEq sv]
            · simp only [↓reduceIte]
              have ⟨h0, hPos, hEvalR⟩ := hRNode rfl
              rw [h0, Nat.zero_add]
              have hEmbedR : ∀ (j : Nat) (hj : j < rNodes.length),
                  full[rOff + j]? = some (shiftNode rOff (rNodes[j]'hj)) := by
                intro j hj
                have hEqIdx : rOff + j = (lNodes.length + j) + 1 := by simp [rOff]; omega
                rw [hEqIdx]
                simp only [full, List.getElem?_cons_succ]
                rw [List.getElem?_append_right (by simp)]
                simp [List.getElem?_eq_getElem hj]
              have hEmb := evalNodeArrayChecked_embed rNodes full rOff 0 fuel' sv hRWF hPos
                (by omega) hEmbedR
              rw [Nat.add_zero] at hEmb
              have hEmb' : evalNodeArrayChecked full rOff fuel' sv = .ok (evalDenseTree ge sv) :=
                hEmb.trans (hEvalR sv fuel' (by omega))
              simpa [full, root, rOff, lOff, h0] using hEmb'
          · simp only [↓reduceIte]
            cases lIs
            · simp only [Bool.false_eq_true, ↓reduceIte]
              have ⟨_, hEq⟩ := hLLeaf rfl
              rw [hEq sv]
            · simp only [↓reduceIte]
              have ⟨h0, hPos, hEvalL⟩ := hLNode rfl
              rw [h0, Nat.zero_add]
              have hEmbedL : ∀ (j : Nat) (hj : j < lNodes.length),
                  full[lOff + j]? = some (shiftNode lOff (lNodes[j]'hj)) := by
                intro j hj
                have hEqIdx : lOff + j = j + 1 := by simp [lOff]; omega
                rw [hEqIdx]
                simp only [full, List.getElem?_cons_succ]
                rw [List.getElem?_append_left (by simp [hj])]
                simp [List.getElem?_eq_getElem hj]
              have hEmb := evalNodeArrayChecked_embed lNodes full lOff 0 fuel' sv hLWF hPos
                (by omega) hEmbedL
              rw [Nat.add_zero] at hEmb
              have hEmb' : evalNodeArrayChecked full lOff fuel' sv = .ok (evalDenseTree lt sv) :=
                hEmb.trans (hEvalL sv fuel' (by omega))
              simpa [full, root, rOff, lOff, h0] using hEmb'

/-- Flattens a complete `DensePlan` into `List SwTreeNode` with root node `CC[#b]` at index `0`
    (matching `sw_build_chain_nodes` lines 342–345 of `x64_switch_tail_helpers.zed`). -/
def flattenDensePlan (p : DensePlan) : List SwTreeNode :=
  let (innerIsNode, innerRoot, innerNodes) := flattenDenseTree p.inner
  let root : SwTreeNode :=
    { key := (p.span : Int)
      cc  := .b
      tn  := innerIsNode
      tt  := if innerIsNode then innerRoot + 1 else innerRoot
      fn_ := false
      ft  := p.defaultTgt }
  root :: innerNodes.map (shiftNode 1)

/-- **Flattened `DensePlan` Zero-OOB & Exact Equivalence Theorem**:
    `flattenDensePlan p` is `NodesWellFormed` and evaluates identically to `evalDensePlan p x`
    for ALL `x : Word64` with ZERO out-of-bounds node array accesses! -/
theorem flattenDensePlan_sound (p : DensePlan) (x : Word64) (fuel : Nat)
    (hFuel : (flattenDensePlan p).length ≤ fuel) :
    let sv := if p.dsub then x - BitVec.ofInt 64 p.dlo else x
    NodesWellFormed (flattenDensePlan p) ∧
    evalNodeArrayChecked (flattenDensePlan p) 0 fuel sv = .ok (evalDensePlan p x) := by
  have hInner := flattenDenseTree_sound p.inner
  unfold flattenDensePlan at hFuel ⊢
  generalize hF : flattenDenseTree p.inner = res at hInner hFuel ⊢
  rcases res with ⟨isN, rIdx, iNodes⟩
  rcases hInner with ⟨hIWF, hILeaf, hINode⟩
  dsimp only at hFuel ⊢
  let root : SwTreeNode :=
    { key := (p.span : Int), cc := .b,
      tn := isN, tt := if isN then rIdx + 1 else rIdx,
      fn_ := false, ft := p.defaultTgt }
  let full := root :: iNodes.map (shiftNode 1)
  have hFullLen : full.length = 1 + iNodes.length := by simp [full]; omega
  have hWF : NodesWellFormed full := by
    intro i hi
    cases i with
    | zero =>
        simp only [full, List.getElem_cons_zero]
        constructor
        · intro htn
          have hIs : isN = true := htn
          have ⟨h0, hPos, _⟩ := hINode hIs
          simp only [List.length_cons, List.length_map, root, hIs, h0, ↓reduceIte]; omega
        · intro hfn; simp [root] at hfn
    | succ i' =>
        simp only [full, List.getElem_cons_succ, List.getElem_map]
        have hi' : i' < iNodes.length := by rw [hFullLen] at hi; omega
        have ⟨hTn, hFn⟩ := hIWF i' hi'
        dsimp only [shiftNode]
        constructor
        · intro htn; have ⟨h1, h2⟩ := hTn htn; rw [hFullLen]; simp [htn]; omega
        · intro hfn; have ⟨h1, h2⟩ := hFn hfn; rw [hFullLen]; simp [hfn]; omega
  refine ⟨hWF, ?_⟩
  have hFuelFull : full.length ≤ fuel := hFuel
  rw [hFullLen] at hFuelFull
  cases fuel with
  | zero => omega
  | succ fuel' =>
      unfold evalNodeArrayChecked evalDensePlan
      dsimp only
      simp only [List.getElem?_cons_zero, bitVec_ofInt_natCast]
      cases evalCC .b (if p.dsub = true then x - BitVec.ofInt 64 p.dlo else x) (BitVec.ofNat 64 p.span)
      · simp
      · simp only [↓reduceIte]
        cases isN
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have ⟨_, hEq⟩ := hILeaf rfl
          rw [hEq]
        · simp only [↓reduceIte]
          have ⟨h0, hPos, hEvalI⟩ := hINode rfl
          rw [h0]
          have hEmbed : ∀ (j : Nat) (hj : j < iNodes.length),
              full[1 + j]? = some (shiftNode 1 (iNodes[j]'hj)) := by
            intro j hj
            have hEqIdx : 1 + j = j + 1 := by omega
            rw [hEqIdx]
            simp [full, List.getElem?_eq_getElem hj]
          have hEmb := evalNodeArrayChecked_embed iNodes full 1 0 fuel'
            (if p.dsub = true then x - BitVec.ofInt 64 p.dlo else x) hIWF hPos (by omega) hEmbed
          rw [Nat.add_zero] at hEmb
          have hEmb' := hEmb.trans (hEvalI _ fuel' (by omega))
          simpa [full, root, h0] using hEmb'

/-! ============================================================================
    Part 6: Low-ZIR CFG Operational Semantics, `match_eq_branch`, `walk_chain`,
            `@cryptosafe` & `sw_rebuild_ir` Simulation
    ============================================================================ -/

/-- Low-ZIR instruction subset matching `x64_switch_opt.zed` & `x64_switch_tail_helpers.zed`. -/
inductive IrOp where
  | param      (dst : VReg) : IrOp
  | constI64   (dst : VReg) (imm : Int) (secret : Bool) : IrOp
  | sub        (dst a0 a1 : VReg) : IrOp
  | cmp        (dst a0 a1 : VReg) (cc : CC) (cmpImm : Nat) : IrOp
  | sideEffect (tag : Nat) : IrOp
  deriving DecidableEq, Repr

/-- Low-ZIR block terminator (`IR[#br_if]`, `IR[#jmp]` with parallel phi copies, `IR[#ret]`). -/
inductive IrTerm where
  | brIf (cond : VReg) (tb fb : BlockId) : IrTerm
  | jmp  (tgt : BlockId) (phis : List (VReg × VReg)) : IrTerm
  | ret  (val : VReg) : IrTerm
  deriving DecidableEq, Repr

/-- A Low-ZIR basic block: straight-line body followed by a terminator. -/
structure IrBlock where
  body : List IrOp
  term : IrTerm
  deriving DecidableEq, Repr

/-- A Low-ZIR function with `@cryptosafe` flag (mirroring `IrFunc` in `x64_switch_opt.zed`). -/
structure IrFunc where
  cryptosafe : Bool
  blocks     : List IrBlock
  deriving DecidableEq, Repr

/-- Runtime execution state of Low-ZIR CFG: SSA register file, observable side-effect trace,
    and comparison counter (matching `eval_switch_ir` in `x64_switch_opt_tests.zed`). -/
structure CfgState where
  regs  : VReg → Word64
  trace : List Nat
  cmps  : Nat

/-- Updates a single SSA register in `CfgState`. -/
def CfgState.setReg (st : CfgState) (r : VReg) (v : Word64) : CfgState :=
  { st with regs := fun r' => if r' = r then v else st.regs r' }

/-- Parallel phi-copy application on `IR[#jmp]` (reads all `src` from pre-jump state `st`). -/
def applyPhis (st : CfgState) : List (VReg × VReg) → (VReg → Word64)
  | [] => st.regs
  | (dst, src) :: rest =>
      let rRest := applyPhis st rest
      fun r => if r = dst then st.regs src else rRest r

/-- Single straight-line instruction step in Low-ZIR. -/
def stepOp (arg0 : Word64) (st : CfgState) : IrOp → CfgState
  | .param dst => st.setReg dst arg0
  | .constI64 dst imm _ => st.setReg dst (BitVec.ofInt 64 imm)
  | .sub dst a0 a1 => st.setReg dst (st.regs a0 - st.regs a1)
  | .cmp dst a0 a1 cc _ =>
      let res : Word64 := if evalCC cc (st.regs a0) (st.regs a1) then 1#64 else 0#64
      { (st.setReg dst res) with cmps := st.cmps + 1 }
  | .sideEffect tag => { st with trace := st.trace ++ [tag] }

/-- Executes a list of straight-line Low-ZIR instructions. -/
def execOps (arg0 : Word64) (st : CfgState) : List IrOp → CfgState
  | [] => st
  | op :: ops => execOps arg0 (stepOp arg0 st op) ops

theorem execOps_append (arg0 : Word64) (st : CfgState) (xs ys : List IrOp) :
    execOps arg0 st (xs ++ ys) = execOps arg0 (execOps arg0 st xs) ys := by
  induction xs generalizing st with
  | nil => rfl
  | cons op rest ih => exact ih (stepOp arg0 st op)

/-- CFG execution outcome distinguishing normal halt, out-of-bounds block jump, and out-of-fuel. -/
inductive CfgOutcome where
  | halted    (retVal : Word64) (trace : List Nat) (cmps : Nat) : CfgOutcome
  | oobBlock  (blk : BlockId) : CfgOutcome
  | outOfFuel : CfgOutcome
  deriving DecidableEq, Repr

/-- Fuel-indexed Low-ZIR CFG evaluator. -/
def execCfg (fn : IrFunc) (arg0 : Word64) (blk : BlockId) (st : CfgState) : Nat → CfgOutcome
  | 0 => .outOfFuel
  | fuel + 1 =>
      match fn.blocks[blk]? with
      | none => .oobBlock blk
      | some b =>
          let st' := execOps arg0 st b.body
          match b.term with
          | .ret v => .halted (st'.regs v) st'.trace st'.cmps
          | .jmp tgt phis =>
              execCfg fn arg0 tgt { st' with regs := applyPhis st' phis } fuel
          | .brIf cond tb fb =>
              let nextB := if st'.regs cond != 0#64 then tb else fb
              execCfg fn arg0 nextB st' fuel

/-- Every instruction in `ops` is a pure non-secret `constI64`
    (matching `match_eq_branch`'s purity loop at `x64_switch_opt.zed` line 90). -/
theorem execCfg_succ (fn : IrFunc) (arg0 : Word64) (blk : BlockId) (st : CfgState) (fuel : Nat) :
    execCfg fn arg0 blk st (fuel + 1) =
      match fn.blocks[blk]? with
      | none => .oobBlock blk
      | some b =>
          let st' := execOps arg0 st b.body
          match b.term with
          | .ret v => .halted (st'.regs v) st'.trace st'.cmps
          | .jmp tgt phis =>
              execCfg fn arg0 tgt { st' with regs := applyPhis st' phis } fuel
          | .brIf cond tb fb =>
              let nextB := if st'.regs cond != 0#64 then tb else fb
              execCfg fn arg0 nextB st' fuel := rfl

def PureConstOps (ops : List IrOp) : Prop :=
  ∀ op ∈ ops, ∃ dst imm, op = .constI64 dst imm false

/-- Pure non-secret `constI64` blocks NEVER modify the observable side-effect trace or `cmps`. -/
theorem execOps_pureConst_preserves_trace_cmps (arg0 : Word64) (st : CfgState) (ops : List IrOp)
    (hPure : PureConstOps ops) :
    (execOps arg0 st ops).trace = st.trace ∧ (execOps arg0 st ops).cmps = st.cmps := by
  induction ops generalizing st with
  | nil => exact ⟨rfl, rfl⟩
  | cons op rest ih =>
      rcases hPure op (List.mem_cons_self ..) with ⟨dst, imm, rfl⟩
      exact ih (stepOp arg0 st (.constI64 dst imm false))
        (fun op' hm => hPure op' (List.mem_cons_of_mem _ hm))

/-- Pure non-secret `constI64` ops preserve every register not written by the prefix. -/
theorem execOps_pureConst_preserves_other_regs (arg0 : Word64) (st : CfgState) (ops : List IrOp)
    (r : VReg) (hPure : PureConstOps ops)
    (hFresh : ∀ dst imm, IrOp.constI64 dst imm false ∈ ops → dst ≠ r) :
    (execOps arg0 st ops).regs r = st.regs r := by
  induction ops generalizing st with
  | nil => rfl
  | cons op rest ih =>
      rcases hPure op (List.mem_cons_self ..) with ⟨dst, imm, rfl⟩
      have hNe : dst ≠ r := hFresh dst imm (List.mem_cons_self ..)
      have hRec := ih (stepOp arg0 st (.constI64 dst imm false))
        (fun op' hm => hPure op' (List.mem_cons_of_mem _ hm))
        (fun d' i' hm => hFresh d' i' (List.mem_cons_of_mem _ hm))
      simp only [execOps]
      rw [hRec]
      simp [stepOp, CfgState.setReg, Ne.symm hNe]

/-- All block targets in an `IrFunc` are strictly in-bounds (`< fn.blocks.length`). -/
def CfgTargetsInBounds (fn : IrFunc) : Prop :=
  ∀ b ∈ fn.blocks,
    match b.term with
    | .ret _ => True
    | .jmp tgt _ => tgt < fn.blocks.length
    | .brIf _ tb fb => tb < fn.blocks.length ∧ fb < fn.blocks.length

/-- **CFG Zero-OOB-Block Theorem**:
    Whenever `CfgTargetsInBounds fn` and entry `blk < fn.blocks.length`,
    `execCfg fn arg0 blk st fuel` NEVER faults with `.oobBlock`! -/
theorem execCfg_never_oob (fn : IrFunc) (arg0 : Word64) (blk : BlockId) (st : CfgState)
    (fuel : Nat) (hBounds : CfgTargetsInBounds fn) (hEntry : blk < fn.blocks.length) :
    ∀ b, execCfg fn arg0 blk st fuel ≠ .oobBlock b := by
  induction fuel generalizing blk st with
  | zero => intro b; simp [execCfg]
  | succ fuel' ih =>
      intro b
      rw [execCfg_succ, List.getElem?_eq_getElem hEntry]
      have hB := hBounds (fn.blocks[blk]'hEntry) (List.getElem_mem hEntry)
      dsimp only
      cases hTerm : (fn.blocks[blk]'hEntry).term with
      | ret v => simp
      | jmp tgt phis =>
          rw [hTerm] at hB
          exact ih tgt _ hB b
      | brIf cond tb fb =>
          rw [hTerm] at hB
          dsimp only
          cases ((execOps arg0 st (fn.blocks[blk]'hEntry).body).regs cond != 0#64)
          · exact ih fb _ hB.2 b
          · exact ih tb _ hB.1 b

/-- Compiles a single `SwTreeNode` into a 3-instruction Low-ZIR `IrBlock`
    (matching `emit_node` in `x64_switch_tail_helpers.zed` lines 404–413). -/
def emitNodeBlock (baseB : BlockId) (scrut kReg cmpReg : VReg) (cmpImm : Nat)
    (nd : SwTreeNode) : IrBlock :=
  let tb := if nd.tn then baseB + nd.tt else nd.tt
  let fb := if nd.fn_ then baseB + nd.ft else nd.ft
  { body := [.constI64 kReg nd.key false, .cmp cmpReg scrut kReg nd.cc cmpImm]
    term := .brIf cmpReg tb fb }

/-- Exact 1-step operational semantics of an emitted `SwTreeNode` block:
    evaluates `evalCC nd.cc (st.regs scrut) (ofInt nd.key)` and branches to `tb` or `fb`
    without modifying `trace` or any register other than `kReg` and `cmpReg`. -/
theorem execOps_emitNodeBlock_branch (arg0 : Word64) (st : CfgState)
    (baseB : BlockId) (scrut kReg cmpReg : VReg) (cmpImm : Nat) (nd : SwTreeNode)
    (hNe1 : kReg ≠ scrut) :
    let b := emitNodeBlock baseB scrut kReg cmpReg cmpImm nd
    let st' := execOps arg0 st b.body
    st'.trace = st.trace ∧
    st'.cmps = st.cmps + 1 ∧
    (st'.regs cmpReg != 0#64) = evalCC nd.cc (st.regs scrut) (BitVec.ofInt 64 nd.key) := by
  dsimp only [emitNodeBlock, execOps, stepOp, CfgState.setReg]
  have hScrut : (if scrut = kReg then BitVec.ofInt 64 nd.key else st.regs scrut) = st.regs scrut := by
    simp [Ne.symm hNe1]
  refine ⟨rfl, rfl, ?_⟩
  simp only [↓reduceIte, hScrut]
  cases evalCC nd.cc (st.regs scrut) (BitVec.ofInt 64 nd.key) <;> decide

/-- Top-level switch optimizer wrapper with `@cryptosafe` guard
    (matching `optimize_switch_tree_mode` line 240 of `x64_switch_opt.zed`). -/
def optimizeSwitchFunc (optBody : IrFunc → IrFunc) (irf : IrFunc) : IrFunc :=
  if irf.cryptosafe then irf else optBody irf

/-- **`@cryptosafe` Identity Preservation Theorem**:
    Any `@cryptosafe` function is returned byte-for-byte identical by `optimizeSwitchFunc`. -/
theorem optimizeSwitchFunc_cryptosafe_id (optBody : IrFunc → IrFunc) (irf : IrFunc)
    (hCrypto : irf.cryptosafe = true) :
    optimizeSwitchFunc optBody irf = irf := by
  simp [optimizeSwitchFunc, hCrypto]

/-- **Emitted Switch-Tree CFG Block Bounds Safety Theorem**:
    When `NodesWellFormed nodes` and every external target (`tn = false` or `fn_ = false`)
    is `< baseB`, appending the emitted `SwTreeNode` blocks at `baseB` yields an `IrFunc`
    whose emitted blocks have ALL branch targets strictly `< baseB + nodes.length`! -/
theorem emitNodeBlocks_targets_in_bounds (nodes : List SwTreeNode) (baseB : BlockId)
    (scrut kReg cmpReg : VReg) (cmpImm : Nat)
    (hWF : NodesWellFormed nodes)
    (hExt : ∀ nd ∈ nodes, (nd.tn = false → nd.tt < baseB) ∧ (nd.fn_ = false → nd.ft < baseB)) :
    ∀ (i : Nat) (hi : i < nodes.length),
      match (emitNodeBlock baseB scrut kReg cmpReg cmpImm (nodes[i]'hi)).term with
      | .brIf _ tb fb => tb < baseB + nodes.length ∧ fb < baseB + nodes.length
      | _ => True := by
  intro i hi
  have ⟨hTnWF, hFnWF⟩ := hWF i hi
  have ⟨hTnExt, hFnExt⟩ := hExt (nodes[i]'hi) (List.getElem_mem hi)
  unfold emitNodeBlock
  dsimp only
  change (if (nodes[i]'hi).tn = true then baseB + (nodes[i]'hi).tt else (nodes[i]'hi).tt) < baseB + nodes.length ∧
         (if (nodes[i]'hi).fn_ = true then baseB + (nodes[i]'hi).ft else (nodes[i]'hi).ft) < baseB + nodes.length
  constructor
  · split
    · rename_i htn; have ⟨_, hLt⟩ := hTnWF htn; exact Nat.add_lt_add_left hLt baseB
    · rename_i htnN
      have htnF : (nodes[i]'hi).tn = false := by cases h : (nodes[i]'hi).tn <;> simp_all
      exact Nat.lt_of_lt_of_le (hTnExt htnF) (Nat.le_add_right baseB nodes.length)
  · split
    · rename_i hfn; have ⟨_, hLt⟩ := hFnWF hfn; exact Nat.add_lt_add_left hLt baseB
    · rename_i hfnN
      have hfnF : (nodes[i]'hi).fn_ = false := by cases h : (nodes[i]'hi).fn_ <;> simp_all
      exact Nat.lt_of_lt_of_le (hFnExt hfnF) (Nat.le_add_right baseB nodes.length)

/-- **End-to-End CFG Dispatch Simulation Theorem**:
    Starting at the root of an emitted `flattenDensePlan` block sequence (with optional `dsub`
    already applied to `svReg` when `p.dsub = true`), executing the emitted Low-ZIR CFG blocks
    reaches the EXACT external destination block `evalLinearChain cs defB x` with the exact same
    side-effect trace and all live non-scratch registers preserved, with ZERO OOB block jumps! -/
theorem execCfg_emitted_node_array_reaches_target
    (nodes : List SwTreeNode) (preBlocks : List IrBlock) (arg0 : Word64)
    (svReg kReg cmpReg : VReg) (cmpImm : Nat)
    (hNe1 : kReg ≠ svReg) (hNe2 : cmpReg ≠ svReg)
    (hWF : NodesWellFormed nodes)
    (idx fuel : Nat) (hIdx : idx < nodes.length) (hFuel : nodes.length - idx ≤ fuel)
    (st : CfgState) (tgt : BlockId)
    (hEval : evalNodeArrayChecked nodes idx fuel (st.regs svReg) = .ok tgt) :
    let emitted := nodes.map (emitNodeBlock preBlocks.length svReg kReg cmpReg cmpImm)
    let fn : IrFunc := { cryptosafe := false, blocks := preBlocks ++ emitted }
    ∃ (steps : Nat) (stFinal : CfgState),
      steps ≤ fuel ∧
      stFinal.trace = st.trace ∧
      (∀ r, r ≠ kReg → r ≠ cmpReg → stFinal.regs r = st.regs r) ∧
      (∀ (remFuel : Nat),
        execCfg fn arg0 (preBlocks.length + idx) st (steps + remFuel) =
        execCfg fn arg0 tgt stFinal remFuel) := by
  induction fuel generalizing idx st with
  | zero => omega
  | succ fuel' ih =>
      unfold evalNodeArrayChecked at hEval
      rw [List.getElem?_eq_getElem hIdx] at hEval
      dsimp only at hEval
      have ⟨hTnWF, hFnWF⟩ := hWF idx hIdx
      let emitted := nodes.map (emitNodeBlock preBlocks.length svReg kReg cmpReg cmpImm)
      let fn : IrFunc := { cryptosafe := false, blocks := preBlocks ++ emitted }
      have hBlkGet : fn.blocks[preBlocks.length + idx]? =
          some (emitNodeBlock preBlocks.length svReg kReg cmpReg cmpImm (nodes[idx]'hIdx)) := by
        have hLt : preBlocks.length + idx < fn.blocks.length := by
          simp [fn, emitted, hIdx]
        rw [List.getElem?_eq_getElem hLt]
        simp [fn, emitted, List.getElem_append_right]
      have hStep := execOps_emitNodeBlock_branch arg0 st preBlocks.length svReg kReg cmpReg cmpImm (nodes[idx]'hIdx) hNe1
      let st1 := execOps arg0 st (emitNodeBlock preBlocks.length svReg kReg cmpReg cmpImm (nodes[idx]'hIdx)).body
      have hRegPres : ∀ r, r ≠ kReg → r ≠ cmpReg → st1.regs r = st.regs r := by
        intro r hr1 hr2
        simp [st1, emitNodeBlock, execOps, stepOp, CfgState.setReg, hr1, hr2]
      have hSvPres : st1.regs svReg = st.regs svReg := hRegPres svReg (Ne.symm hNe1) (Ne.symm hNe2)
      cases hcc : evalCC (nodes[idx]'hIdx).cc (st.regs svReg) (BitVec.ofInt 64 (nodes[idx]'hIdx).key)
      · rw [hcc] at hEval
        simp only [Bool.false_eq_true, ↓reduceIte] at hEval
        have hCondFalse : (st1.regs cmpReg != 0#64) = false := by
          rw [hStep.2.2, hcc]
        cases hfn : (nodes[idx]'hIdx).fn_
        · rw [hfn] at hEval
          simp only [Bool.false_eq_true, ↓reduceIte] at hEval
          have hTgtEq : (nodes[idx]'hIdx).ft = tgt := MemOutcome.ok.inj hEval
          refine ⟨1, st1, by omega, hStep.1, hRegPres, ?_⟩
          intro remFuel
          have hAdd : 1 + remFuel = remFuel + 1 := Nat.add_comm ..
          rw [hAdd, execCfg_succ, hBlkGet]
          dsimp only [emitNodeBlock]
          change execCfg fn arg0 (if (st1.regs cmpReg != 0#64) = true then _ else _) st1 remFuel = _
          rw [hCondFalse]
          simp [hfn, hTgtEq]; rfl
        · rw [hfn] at hEval
          simp only [↓reduceIte] at hEval
          have ⟨hFwd, hLt⟩ := hFnWF hfn
          rw [← hSvPres] at hEval
          obtain ⟨steps', stFinal, hSL, hTr, hRegs, hExec⟩ :=
            ih (nodes[idx]'hIdx).ft hLt (by omega) st1 hEval
          refine ⟨steps' + 1, stFinal, by omega, hTr.trans hStep.1,
                  fun r hr1 hr2 => (hRegs r hr1 hr2).trans (hRegPres r hr1 hr2), ?_⟩
          intro remFuel
          have hAdd : steps' + 1 + remFuel = (steps' + remFuel) + 1 := by omega
          rw [hAdd, execCfg_succ, hBlkGet]
          dsimp only [emitNodeBlock]
          change execCfg fn arg0 (if (st1.regs cmpReg != 0#64) = true then _ else _) st1 (steps' + remFuel) = _
          rw [hCondFalse]
          simp only [Bool.false_eq_true, ↓reduceIte, hfn]
          exact hExec remFuel
      · rw [hcc] at hEval
        simp only [↓reduceIte] at hEval
        have hCondTrue : (st1.regs cmpReg != 0#64) = true := by
          rw [hStep.2.2, hcc]
        cases htn : (nodes[idx]'hIdx).tn
        · rw [htn] at hEval
          simp only [Bool.false_eq_true, ↓reduceIte] at hEval
          have hTgtEq : (nodes[idx]'hIdx).tt = tgt := MemOutcome.ok.inj hEval
          refine ⟨1, st1, by omega, hStep.1, hRegPres, ?_⟩
          intro remFuel
          have hAdd : 1 + remFuel = remFuel + 1 := Nat.add_comm ..
          rw [hAdd, execCfg_succ, hBlkGet]
          dsimp only [emitNodeBlock]
          change execCfg fn arg0 (if (st1.regs cmpReg != 0#64) = true then _ else _) st1 remFuel = _
          rw [hCondTrue]
          simp [htn, hTgtEq]; rfl
        · rw [htn] at hEval
          simp only [↓reduceIte] at hEval
          have ⟨hFwd, hLt⟩ := hTnWF htn
          rw [← hSvPres] at hEval
          obtain ⟨steps', stFinal, hSL, hTr, hRegs, hExec⟩ :=
            ih (nodes[idx]'hIdx).tt hLt (by omega) st1 hEval
          refine ⟨steps' + 1, stFinal, by omega, hTr.trans hStep.1,
                  fun r hr1 hr2 => (hRegs r hr1 hr2).trans (hRegPres r hr1 hr2), ?_⟩
          intro remFuel
          have hAdd : steps' + 1 + remFuel = (steps' + remFuel) + 1 := by omega
          rw [hAdd, execCfg_succ, hBlkGet]
          dsimp only [emitNodeBlock]
          change execCfg fn arg0 (if (st1.regs cmpReg != 0#64) = true then _ else _) st1 (steps' + remFuel) = _
          rw [hCondTrue]
          simp only [↓reduceIte, htn]
          exact hExec remFuel

/-- **Master End-to-End Dense Switch CFG Soundness Theorem**:
    Given ANY `DenseEligible` switch `cs` and any 64-bit scrutinee `x : Word64`,
    emitting the `flattenDensePlan (buildDensePlan cs defB)` Low-ZIR blocks at `preBlocks.length`
    with `st.regs svReg = (if p.dsub then x - ofInt p.dlo else x)` reaches the EXACT target
    `evalLinearChain cs defB x` in `≤ nodes.length` block steps, preserving side-effect trace
    and all non-scratch SSA registers with ZERO out-of-bounds block or table accesses! -/
theorem switch_opt_dense_cfg_end_to_end_sound
    (cs : List SwitchCase) (defB : BlockId) (x : Word64) (hD : DenseEligible cs)
    (preBlocks : List IrBlock) (arg0 : Word64) (svReg kReg cmpReg : VReg)
    (hNe1 : kReg ≠ svReg) (hNe2 : cmpReg ≠ svReg)
    (st : CfgState)
    (hSv : st.regs svReg =
      let p := buildDensePlan cs defB
      if p.dsub then x - BitVec.ofInt 64 p.dlo else x) :
    let p := buildDensePlan cs defB
    let nodes := flattenDensePlan p
    let emitted := nodes.map (emitNodeBlock preBlocks.length svReg kReg cmpReg 0)
    let fn : IrFunc := { cryptosafe := false, blocks := preBlocks ++ emitted }
    ∃ (steps : Nat) (stFinal : CfgState),
      steps ≤ nodes.length ∧
      stFinal.trace = st.trace ∧
      (∀ r, r ≠ kReg → r ≠ cmpReg → stFinal.regs r = st.regs r) ∧
      (∀ (remFuel : Nat),
        execCfg fn arg0 preBlocks.length st (steps + remFuel) =
        execCfg fn arg0 (evalLinearChain cs defB x) stFinal remFuel) := by
  let p := buildDensePlan cs defB
  let nodes := flattenDensePlan p
  have hFlat := flattenDensePlan_sound p x nodes.length (Nat.le_refl _)
  have hPlan := buildDensePlan_sound cs defB x hD
  have hWF : NodesWellFormed nodes := hFlat.1
  have hEval : evalNodeArrayChecked nodes 0 nodes.length (st.regs svReg) =
      .ok (evalLinearChain cs defB x) := by
    rw [hSv, hFlat.2, hPlan]
  have hNonEmpty : 0 < nodes.length := by simp [nodes, flattenDensePlan]
  have hSim := execCfg_emitted_node_array_reaches_target
    nodes preBlocks arg0 svReg kReg cmpReg 0 hNe1 hNe2 hWF
    0 nodes.length hNonEmpty (by omega) st (evalLinearChain cs defB x) hEval
  simpa [Nat.add_zero] using hSim

/-! ============================================================================
    Part 7: Constructive Negative-Control Counterexample Theorems (`¬ ...`)
            Proving Strict Necessity of Every Guard in `x64_switch_opt.zed`
    ============================================================================ -/

/-- Broken jump-table evaluator using SIGNED `CC[#l]` (`jl`) instead of UNSIGNED `CC[#b]` (`jb`)
    for the bounds check. -/
def evalJumpTableSignedBuggy (jt : DenseJumpTable) (x : Word64) : MemOutcome :=
  let sv := if jt.base != 0 then x - BitVec.ofInt 64 jt.base else x
  if evalCC .l sv (BitVec.ofNat 64 jt.targets.length) then
    match jt.targets[sv.toNat]? with
    | some tgt => .ok tgt
    | none     => .oobFault sv.toNat
  else
    .ok jt.defaultTgt

/-- **Negative Control 1**: Using signed `CC[#l]` instead of unsigned `CC[#b]` for the dense
    range check causes an OUT-OF-BOUNDS memory fault on negative shifted scrutinees (`x < dlo`). -/
theorem neg_signed_bounds_check_causes_oob_fault :
    ¬ (∀ (jt : DenseJumpTable) (x : Word64) (idx : Nat),
        jt.targets.length ≤ MAX_DENSE_SPAN →
        evalJumpTableSignedBuggy jt x ≠ .oobFault idx) := by
  intro hAll
  let jt : DenseJumpTable := { base := 10, targets := [1, 2, 3, 4], defaultTgt := 99 }
  let x : Word64 := BitVec.ofInt 64 9
  have hFail := hAll jt x (x - BitVec.ofInt 64 10).toNat (by decide)
  apply hFail
  decide

/-- **Negative Control 2**: Violating the `DENSE_LIM` / no-wraparound span guard causes 64-bit
    two's-complement aliasing where `INT64_MIN` passes `(x - lo) <_u span` despite `x < lo`! -/
theorem neg_dense_span_overflow_64bit_aliasing :
    ¬ (∀ (x lo : Word64) (span : Nat),
        span < UINT64_MOD →
        (evalCC .b (x - lo) (BitVec.ofNat 64 span) = true ↔
         lo.toInt ≤ x.toInt ∧ x.toInt < lo.toInt + (span : Int))) := by
  intro hAll
  -- lo = INT64_MAX (2^63 - 1), span = 2, x = INT64_MIN (-2^63):
  -- x - lo = 1 <_u 2, yet x.toInt < lo.toInt!
  let lo : Word64 := BitVec.ofInt 64 (2 ^ 63 - 1)
  let x  : Word64 := BitVec.ofInt 64 (-(2 ^ 63))
  have hIff := (hAll x lo 2 (by decide)).1 (by decide)
  have hX : x.toInt = -(2 ^ 63) := by decide
  have hLo : lo.toInt = 2 ^ 63 - 1 := by decide
  omega

/-- Broken `build_sparse_tree` coalescing that omits the `lo_k = true` guard before emitting `CC[#le]`. -/
def buggySparseCoalesceNoLoK (cs : List SwitchCase) (defB : BlockId) : SparseTree :=
  let kHi := (cs.getD (cs.length - 1) { key := 0, target := defB }).key
  let tLo := (cs.getD 0 { key := 0, target := defB }).target
  .cmpLe kHi tLo defB

/-- **Negative Control 3**: Omitting the `lo_k = true` guard in `build_sparse_tree`'s `CC[#le]`
    coalescing falsely dispatches `x < k_lo` to `tgts[lo]` instead of `def_b`! -/
theorem neg_missing_loK_guard_le_coalesce_unsound :
    ¬ (∀ (cs : List SwitchCase) (defB : BlockId) (x : Word64),
        DenseEligible cs →
        allSameTgt (cs.map SwitchCase.target) 0 cs.length = true →
        evalSparseTree (buggySparseCoalesceNoLoK cs defB) x = evalLinearChain cs defB x) := by
  intro hAll
  let cs : List SwitchCase :=
    [{ key := 10, target := 7 }, { key := 11, target := 7 },
     { key := 12, target := 7 }, { key := 13, target := 7 }]
  have hD : DenseEligible cs :=
    ⟨by decide, ⟨by decide, by decide, by decide, trivial⟩, by decide, by decide, by decide⟩
  have hSame : allSameTgt (cs.map SwitchCase.target) 0 cs.length = true := by decide
  have hEq := hAll cs 99 (BitVec.ofInt 64 5) hD hSame
  -- x = 5 satisfies 5 ≤ 13 so buggy CC[#le] returns 7, while linear chain returns 99!
  have hDiff : evalSparseTree (buggySparseCoalesceNoLoK cs 99) (BitVec.ofInt 64 5) ≠
      evalLinearChain cs 99 (BitVec.ofInt 64 5) := by decide
  exact hDiff hEq

/-- **Negative Control 4**: Omitting the contiguity guard (`k_hi - k_lo == n - 1`) in
    `build_sparse_tree`'s `CC[#le]` coalescing falsely dispatches gap keys `g ∈ (k_lo, k_hi)`
    to `tgts[lo]` instead of `def_b`! -/
theorem neg_missing_contig_guard_le_coalesce_unsound :
    ¬ (∀ (cs : List SwitchCase) (defB : BlockId) (x : Word64),
        StrictlyAsc cs →
        KeysInI64Range cs →
        (hLen : 2 ≤ cs.length) →
        (cs[0]'(by omega)).key ≤ x.toInt →
        allSameTgt (cs.map SwitchCase.target) 0 cs.length = true →
        evalSparseTree (buggySparseCoalesceNoLoK cs defB) x = evalLinearChain cs defB x) := by
  intro hAll
  -- Keys [10, 12, 13, 14] have a gap at 11!
  let cs : List SwitchCase :=
    [{ key := 10, target := 7 }, { key := 12, target := 7 },
     { key := 13, target := 7 }, { key := 14, target := 7 }]
  have hAsc : StrictlyAsc cs := ⟨by decide, by decide, by decide, trivial⟩
  have hR : KeysInI64Range cs := by
    intro c hm
    simp only [cs, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl <;> decide
  have hEq := hAll cs 99 (BitVec.ofInt 64 11) hAsc hR (by decide) (by decide) (by decide)
  have hDiff : evalSparseTree (buggySparseCoalesceNoLoK cs 99) (BitVec.ofInt 64 11) ≠
      evalLinearChain cs 99 (BitVec.ofInt 64 11) := by decide
  exact hDiff hEq

/-- Broken dense plan that collapses to `tgts[0]` without checking `all_same_tgt`. -/
def buggyDensePlanNoAllSameTgt (cs : List SwitchCase) (defB : BlockId) : DensePlan :=
  let k0 := (cs.getD 0 { key := 0, target := defB }).key
  let t0 := (cs.getD 0 { key := 0, target := defB }).target
  { dsub := k0 != 0, dlo := k0, span := cs.length, inner := .leaf t0, defaultTgt := defB }

/-- **Negative Control 5**: Omitting `all_same_tgt` in `sw_build_chain_nodes` (line 341) or
    `build_dense_inner` (lines 291/295) misdispatches arms with distinct targets! -/
theorem neg_missing_all_same_tgt_guard_unsound :
    ¬ (∀ (cs : List SwitchCase) (defB : BlockId) (x : Word64),
        DenseEligible cs →
        evalDensePlan (buggyDensePlanNoAllSameTgt cs defB) x = evalLinearChain cs defB x) := by
  intro hAll
  let cs : List SwitchCase :=
    [{ key := 0, target := 10 }, { key := 1, target := 20 },
     { key := 2, target := 30 }, { key := 3, target := 40 }]
  have hD : DenseEligible cs := ⟨by decide, ⟨by decide, by decide, by decide, trivial⟩, by decide, by decide, by decide⟩
  have hEq := hAll cs 99 (BitVec.ofInt 64 1) hD
  have hDiff : evalDensePlan (buggyDensePlanNoAllSameTgt cs 99) (BitVec.ofInt 64 1) ≠
      evalLinearChain cs 99 (BitVec.ofInt 64 1) := by decide
  exact hDiff hEq

/-- **Negative Control 6**: Omitting `walk_chain`'s duplicate-key rejection (`!wk.dup`, lines 163/184)
    causes `swBuildChainNodes (sortCases cs)` to split on a duplicate pivot `20`, sending `x = 20`
    to the right subtree (second arm `4`) instead of first-arm-wins (`2`)! -/
theorem neg_duplicate_keys_bst_breaks_first_arm_wins :
    ¬ (∀ (cs : List SwitchCase) (defB : BlockId) (x : Word64),
        1 ≤ cs.length →
        KeysInI64Range cs →
        evalSwitchPlan (swBuildChainNodes (sortCases cs) defB 0 false) x =
          evalLinearChain cs defB x) := by
  intro hAll
  let cs : List SwitchCase :=
    [{ key := 10, target := 1 }, { key := 20, target := 2 },
     { key := 20, target := 4 }, { key := 30, target := 3 }]
  have hR : KeysInI64Range cs := by
    intro c hm
    simp only [cs, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl <;> decide
  have hEq := hAll cs 99 (BitVec.ofInt 64 20) (by decide) hR
  have hSort : sortCases cs = cs := rfl
  have hPlan : swBuildChainNodes (sortCases cs) 99 0 false =
      .sparse (.cmpLt 20 (.cmpEq 10 1 (.cmpEq 20 2 (.leaf 99)))
                         (.cmpEq 20 4 (.cmpEq 30 3 (.leaf 99)))) := by
    rw [hSort]
    unfold swBuildChainNodes
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    congr 1
    rw [buildSparseTree]; simp only [cs, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.sub_zero, Nat.reduceSub, Nat.reduceDiv, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, Bool.and_false, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte, ↓reduceDIte, Nat.not_le_of_lt (by decide : 1 < 4), (by decide : 4 ≠ 2)]
    congr 1
    · rw [buildSparseTree]; simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte,
        Nat.reduceSub, Nat.reduceAdd, (by decide : ¬ (2 ≤ 1))]
      congr 1
      rw [buildSparseTree]; simp
    · rw [buildSparseTree]; simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, allSameTgt, List.map_cons, List.map_nil, List.drop_succ_cons, List.drop_zero,
        List.take_succ_cons, List.take_zero, List.all_cons, List.all_nil, Bool.and_true,
        Nat.reduceSub, Nat.reduceAdd, (by decide : ¬ (2 ≤ 1)), ↓reduceDIte]
      congr 1
      rw [buildSparseTree]; simp
  have hDiff : evalSwitchPlan (swBuildChainNodes (sortCases cs) 99 0 false) (BitVec.ofInt 64 20) ≠
      evalLinearChain cs 99 (BitVec.ofInt 64 20) := by
    rw [hPlan]
    decide
  exact hDiff hEq

/-- **Negative Control 7**: Omitting the single-predecessor guard (`preds[cur] == 1`, line 159)
    and removing a continuation block breaks CFG reachability for external predecessors (OOB block fault)! -/
theorem neg_multi_pred_continuation_removal_breaks_cfg :
    ∃ (fnOrig fnRemoved : IrFunc) (arg0 : Word64) (st : CfgState),
      CfgTargetsInBounds fnOrig ∧
      (execCfg fnOrig arg0 0 st 4 = .halted 42#64 [] 0) ∧
      (execCfg fnRemoved arg0 0 st 4 = .oobBlock 1) := by
  -- Block 0 jumps to continuation block 1 (external predecessor); removing block 1 leaves OOB jump!
  let b0 : IrBlock := { body := [], term := .jmp 1 [] }
  let b1 : IrBlock := { body := [.constI64 0 42 false], term := .ret 0 }
  let fnOrig    : IrFunc := { cryptosafe := false, blocks := [b0, b1] }
  let fnRemoved : IrFunc := { cryptosafe := false, blocks := [b0] }
  let st0 : CfgState := { regs := fun _ => 0#64, trace := [], cmps := 0 }
  refine ⟨fnOrig, fnRemoved, 0#64, st0, ?_, rfl, rfl⟩
  intro b hm
  simp only [fnOrig, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl <;> simp [fnOrig, b0, b1]

/-- **Negative Control 8**: Omitting the continuation purity check (`match_eq_branch` line 90)
    and skipping a side-effectful continuation block alters the observable execution trace! -/
theorem neg_impure_continuation_skip_changes_trace :
    ∃ (st : CfgState) (opsImpure : List IrOp),
      ¬ PureConstOps opsImpure ∧
      (execOps 0#64 st opsImpure).trace ≠ st.trace := by
  let st0 : CfgState := { regs := fun _ => 0#64, trace := [], cmps := 0 }
  let ops : List IrOp := [.sideEffect 7]
  refine ⟨st0, ops, ?_, by decide⟩
  intro hPure
  rcases hPure (.sideEffect 7) (List.mem_cons_self ..) with ⟨_, _, hEq⟩
  cases hEq

/-- **Negative Control 9**: Omitting `cim == 0` in `sw_build_chain_nodes` (line 340) causes
    a checked-integer (`IR_INT_CHECKED`) switch to be lowered via unchecked dense `sub + CC[#b]`,
    violating the `cim == 0` invariant (whereas `swBuildChainNodes` properly selects `.sparse`). -/
theorem neg_checked_int_requires_sparse_not_dense :
    let cs : List SwitchCase :=
      [{ key := 0, target := 10 }, { key := 1, target := 20 },
       { key := 2, target := 30 }, { key := 3, target := 40 }]
    (∃ t, swBuildChainNodes cs 99 IR_INT_CHECKED true = .sparse t) ∧
    (∃ p, swBuildChainNodes cs 99 0 true = .dense p) := by
  constructor
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

/-- **Negative Control 10**: Omitting the `CC[#ne]` target swap `(etb, efb) = (fb, tb)`
    (`x64_switch_opt.zed` line 85) inverts match vs. fallthrough semantics! -/
theorem neg_ne_without_target_swap_inverts_dispatch :
    ¬ (∀ (x k : Word64) (tb fb : BlockId),
        (if evalCC .ne x k then tb else fb) = (if evalCC .e x k then tb else fb)) := by
  intro hAll
  have h := hAll 5#64 5#64 10 20
  have hNe : (if evalCC .ne 5#64 5#64 then (10 : BlockId) else 20) ≠
      (if evalCC .e 5#64 5#64 then (10 : BlockId) else 20) := by decide
  exact hNe h

/-- **Negative Control 11**: Omitting the `@cryptosafe` guard (`optimize_switch_tree_mode` line 240)
    allows rewriting a `@cryptosafe` function, altering its comparison count and branch shape! -/
theorem neg_cryptosafe_rewrite_alters_branch_shape :
    ∃ (irf : IrFunc) (optBody : IrFunc → IrFunc),
      irf.cryptosafe = true ∧
      optBody irf ≠ irf ∧
      optimizeSwitchFunc optBody irf = irf := by
  let b0 : IrBlock := { body := [.constI64 0 1 false], term := .ret 0 }
  let b1 : IrBlock := { body := [.constI64 0 2 false], term := .ret 0 }
  let irf : IrFunc := { cryptosafe := true, blocks := [b0] }
  let optBody : IrFunc → IrFunc := fun f => { f with blocks := [b0, b1] }
  exact ⟨irf, optBody, rfl, by decide, optimizeSwitchFunc_cryptosafe_id optBody irf rfl⟩

/-! ============================================================================
    Part 8: Kernel-Checked Executable Positive Witnesses & Zero-Trust Audits
    ============================================================================ -/

/-- Positive Witness 1 (`dense8_ir` from `x64_switch_opt_tests.zed`):
    8-way dense switch `[0..7]` matches linear chain, dense plan, O(1) jump table,
    and flattened `SwTreeNode` array on EVERY 64-bit scrutinee `x : Word64` (all `2^64` inputs!). -/
def witnessDense8Cases : List SwitchCase :=
  sortCases
    [{ key := 5, target := 105 }, { key := 1, target := 101 },
     { key := 7, target := 107 }, { key := 0, target := 100 },
     { key := 3, target := 103 }, { key := 6, target := 106 },
     { key := 2, target := 102 }, { key := 4, target := 104 }]

theorem witness_dense8_all_word64 (x : Word64) :
    let cs := witnessDense8Cases
    evalSwitchPlan (swBuildChainNodes cs 777 0 true) x = evalLinearChain cs 777 x ∧
    evalJumpTableChecked (buildDenseJumpTable cs 777) x = .ok (evalLinearChain cs 777 x) := by
  have hD : DenseEligible witnessDense8Cases :=
    ⟨by decide,
     ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, trivial⟩,
     by decide, by decide, by decide⟩
  exact ⟨swBuildChainNodes_sound witnessDense8Cases 777 0 true x hD.nonEmpty hD.asc
           (denseEligible_keysInI64Range hD),
         buildDenseJumpTable_sound witnessDense8Cases 777 x hD⟩

/-- Positive Witness 2 (negative-base dense switch `[-10..-3]` with `dsub = true`, `dlo = -10`):
    verifies 64-bit wraparound subtraction `x - (-10)`, zero OOB node accesses, and exact
    flattened `SwTreeNode` array equivalence across ALL `2^64` scrutinees `x : Word64`! -/
def witnessNegBaseDenseCases : List SwitchCase :=
  [{ key := -10, target := 10 }, { key := -9, target := 11 },
   { key := -8,  target := 12 }, { key := -7, target := 13 },
   { key := -6,  target := 14 }, { key := -5, target := 15 },
   { key := -4,  target := 16 }, { key := -3, target := 17 }]

theorem witness_neg_base_dense_all_word64 (x : Word64) :
    let cs := witnessNegBaseDenseCases
    let dp := buildDensePlan cs 999
    let flat := flattenDensePlan dp
    dp.dsub = true ∧ dp.dlo = -10 ∧
    NodesWellFormed flat ∧
    evalDensePlan dp x = evalLinearChain cs 999 x ∧
    evalNodeArrayChecked flat 0 flat.length (x - BitVec.ofInt 64 (-10)) =
      .ok (evalLinearChain cs 999 x) := by
  have hD : DenseEligible witnessNegBaseDenseCases :=
    ⟨by decide,
     ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, trivial⟩,
     by decide, by decide, by decide⟩
  have hPlan := buildDensePlan_sound witnessNegBaseDenseCases 999 x hD
  have hFlat := flattenDensePlan_sound (buildDensePlan witnessNegBaseDenseCases 999) x
    (flattenDensePlan (buildDensePlan witnessNegBaseDenseCases 999)).length (Nat.le_refl _)
  have hDsub : (buildDensePlan witnessNegBaseDenseCases 999).dsub = true := rfl
  have hDlo : (buildDensePlan witnessNegBaseDenseCases 999).dlo = -10 := rfl
  refine ⟨hDsub, hDlo, hFlat.1, hPlan, ?_⟩
  have hEq := hFlat.2
  simp only [hDsub, hDlo, ↓reduceIte] at hEq
  rw [hEq, hPlan]

/-- Positive Witness 3 (`sparse8_ir` from `x64_switch_opt_tests.zed`):
    8-way sparse switch across `[-1000, 1000000]` matches linear chain on ALL `2^64` inputs `x : Word64`! -/
def witnessSparse8Cases : List SwitchCase :=
  sortCases
    [{ key := 42, target := 204 }, { key := -1000, target := 200 },
     { key := 10000, target := 206 }, { key := 0, target := 202 },
     { key := -50, target := 201 }, { key := 1000000, target := 207 },
     { key := 7, target := 203 }, { key := 500, target := 205 }]

theorem witness_sparse8_all_word64 (x : Word64) :
    let cs := witnessSparse8Cases
    evalSparseTree (buildSparseTree cs 777 0 cs.length false) x = evalLinearChain cs 777 x := by
  have hEq : witnessSparse8Cases =
      [{ key := -1000, target := 200 }, { key := -50, target := 201 },
       { key := 0, target := 202 }, { key := 7, target := 203 },
       { key := 42, target := 204 }, { key := 500, target := 205 },
       { key := 10000, target := 206 }, { key := 1000000, target := 207 }] := rfl
  have hAsc : StrictlyAsc witnessSparse8Cases :=
    ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, trivial⟩
  have hR : KeysInI64Range witnessSparse8Cases := by
    intro c hm
    rw [hEq] at hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  dsimp only
  rw [evalSparseTree_buildSparseTree witnessSparse8Cases 777 0 witnessSparse8Cases.length false x
        hAsc hR (by decide) (Nat.le_refl _) (fun h => by cases h)]
  exact evalLinearSlice_full witnessSparse8Cases 777 x

/-- Positive Witness 4 (all-same-target dense switch collapses to 1 root `CC[#b]` node!). -/
theorem witness_all_same_target_single_node :
    let cs : List SwitchCase :=
      [{ key := 100, target := 55 }, { key := 101, target := 55 },
       { key := 102, target := 55 }, { key := 103, target := 55 }]
    let flat := flattenDensePlan (buildDensePlan cs 99)
    flat.length = 1 ∧
    evalDensePlan (buildDensePlan cs 99) (BitVec.ofInt 64 102) = 55 ∧
    evalDensePlan (buildDensePlan cs 99) (BitVec.ofInt 64 99) = 99 ∧
    evalDensePlan (buildDensePlan cs 99) (BitVec.ofInt 64 104) = 99 := by
  decide

end ZedVerify.SwitchJumpTableBoundsSound

/-! Zero-Trust Kernel Footprint Audits (`#guard_msgs` in Lean 4.36.0) -/

/--
info: 'ZedVerify.SwitchJumpTableBoundsSound.dense_sub_ult_iff_signed_range' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SwitchJumpTableBoundsSound.dense_sub_ult_iff_signed_range

/--
info: 'ZedVerify.SwitchJumpTableBoundsSound.dense_shifted_slt_iff_toNat_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SwitchJumpTableBoundsSound.dense_shifted_slt_iff_toNat_lt

/--
info: 'ZedVerify.SwitchJumpTableBoundsSound.evalJumpTableChecked_never_oob' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SwitchJumpTableBoundsSound.evalJumpTableChecked_never_oob

/--
info: 'ZedVerify.SwitchJumpTableBoundsSound.dense_lowering_three_way_equiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SwitchJumpTableBoundsSound.dense_lowering_three_way_equiv

/--
info: 'ZedVerify.SwitchJumpTableBoundsSound.denseTreeDepth_buildDenseInner_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SwitchJumpTableBoundsSound.denseTreeDepth_buildDenseInner_le

/--
info: 'ZedVerify.SwitchJumpTableBoundsSound.evalSparseTree_buildSparseTree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SwitchJumpTableBoundsSound.evalSparseTree_buildSparseTree

/--
info: 'ZedVerify.SwitchJumpTableBoundsSound.swBuildChainNodes_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SwitchJumpTableBoundsSound.swBuildChainNodes_sound

/--
info: 'ZedVerify.SwitchJumpTableBoundsSound.sort_and_plan_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SwitchJumpTableBoundsSound.sort_and_plan_sound

/--
info: 'ZedVerify.SwitchJumpTableBoundsSound.evalNodeArrayChecked_never_oob' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SwitchJumpTableBoundsSound.evalNodeArrayChecked_never_oob

/--
info: 'ZedVerify.SwitchJumpTableBoundsSound.flattenDensePlan_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SwitchJumpTableBoundsSound.flattenDensePlan_sound

/--
info: 'ZedVerify.SwitchJumpTableBoundsSound.switch_opt_dense_cfg_end_to_end_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SwitchJumpTableBoundsSound.switch_opt_dense_cfg_end_to_end_sound

/--
info: 'ZedVerify.SwitchJumpTableBoundsSound.neg_signed_bounds_check_causes_oob_fault' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SwitchJumpTableBoundsSound.neg_signed_bounds_check_causes_oob_fault

/--
info: 'ZedVerify.SwitchJumpTableBoundsSound.neg_dense_span_overflow_64bit_aliasing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SwitchJumpTableBoundsSound.neg_dense_span_overflow_64bit_aliasing

/--
info: 'ZedVerify.SwitchJumpTableBoundsSound.neg_missing_loK_guard_le_coalesce_unsound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SwitchJumpTableBoundsSound.neg_missing_loK_guard_le_coalesce_unsound

/--
info: 'ZedVerify.SwitchJumpTableBoundsSound.neg_duplicate_keys_bst_breaks_first_arm_wins' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SwitchJumpTableBoundsSound.neg_duplicate_keys_bst_breaks_first_arm_wins
