/-
  Wave 72 — Zero-Trust Lean 4.36.0 Formal Soundness Proof
  Repository: ZedPL/zedc
  Module: verify/lean/OptGpuWarpShuffleSubgroupReduceSound.lean

  GPU Warp / Subgroup Balanced Butterfly Tree Reduction Soundness
  (PTX `shfl.sync.bfly.b32` & SPIR-V `OpGroupNonUniformShuffleXor` Lowering):

    1. **Warp / Subgroup Geometry & Bitwise XOR Butterfly Partner Involution**:
       - Parameterized power-of-two subgroup width `W = 2^k` (covering PTX 32-lane warps
         `k = 5`, AMD 64-lane wavefronts `k = 6`, and general SPIR-V subgroups `1 ≤ k ≤ 6`).
       - Bitwise XOR partner `partner i s = i ^^^ 2^s` proved closed on `< 2^k`,
         strictly involutive (`partner (partner i s) s = i`), and irreflexive (`partner i s ≠ i`).

    2. **Uniform Full-Mask Active Lanes & Divergence Hazard Characterization**:
       - Concrete hardware `membermask` model (`fullMask k = 2^(2^k) - 1`, `laneActive mask i`).
       - Hardware shuffle semantics (`ShuffleVal α`: `.val v` vs `.poison` on inactive partner).
       - Sufficiency: under `mask = fullMask k`, every lane `i < 2^k` and stage `s < k` has an
         active partner (`fullMask_partner_active`), guaranteeing zero-poison execution across
         all `k` butterfly stages (`execButterfly_fullMask_poisonFree`).
       - Strict Necessity (Hypercube Connectivity Theorem, `partial_mask_has_divergent_partner`):
         any non-empty, non-full active mask has a stage `s < k` and an active lane `i < 2^k`
         whose XOR butterfly partner is inactive, proving full-mask uniformity cannot be weakened.

    3. **Canonical Balanced Binary Tree, Canonical Float Trees & Associative Monoids**:
       - Canonical balanced tree reduction `canonicalTree op k base f`.
       - Structural AST model `FloatTree α` for non-associative, non-commutative IEEE-754
         floating-point reductions (`evalFloatTree`).
       - Exact structural tree equivalence for:
         (a) Ordered bottom-up butterfly on ALL `2^k` lanes for ANY binary op (no associativity
             or commutativity required — exact `FloatTree` AST equality!).
         (b) Standard unordered bottom-up butterfly (`offset = 1, 2, 4, 8, 16`) on lane `0`
             for ANY binary op (exact `FloatTree` AST equality on lane `0`!).
       - Exact linear-fold equivalence (`canonicalTree_eq_rangeReduce`) for any `AssocMonoid α`.
       - Full-warp all-lane equivalence for BOTH bottom-up (`1, 2, ..., 2^(k-1)`) and top-down
         (`2^(k-1), ..., 2, 1`) unordered butterfly schedules on any `CommAssocMonoid α`.

    4. **Dual PTX (`shfl.sync.bfly.b32`) / SPIR-V (`OpGroupNonUniformShuffleXor`) Lowering Gate
       & Fail-Closed Divergence Rejection**:
       - Concrete decidable compiler gate `canLowerWarpButterflyReduce` and dual-target lowering
         `lowerWarpButterflyReduce` emitting exact PTX / SPIR-V shuffle sequences.
       - Fail-closed rejection theorems under divergent control flow (`divergent_control_flow_rejected`),
         partial active masks (`partial_mask_rejected`), invalid PTX warp width, missing subgroup
         shuffle capability, and incompatible non-commutative / strict-float schedules.
       - Master End-to-End Soundness Theorem (`opt_gpu_warp_shuffle_subgroup_reduce_sound`).

    5. **Four Constructive Negative-Control Counterexamples (CE1–CE4)**:
       - CE1: Divergent control flow / partial mask (`0b0111`) causes gate rejection and
         hardware `.poison` when bypassed.
       - CE2: Top-down unordered butterfly (`offset = 2, 1`) breaks canonical float tree
         structure (`FloatTree` inequality + concrete non-associative numeric witness).
       - CE3: Unordered bottom-up butterfly on non-commutative associative monoid (`List Nat`)
         disagrees on lane `1` (`[1, 0, 3, 2] ≠ [0, 1, 2, 3]`), proving `.lane0Only` guard.
       - CE4: PTX 64-lane width mismatch and missing SPIR-V `GroupNonUniformShuffle` capability
         are rejected fail-closed.

  Pure Lean 4.36.0 core (`Init` only), zero external imports, zero-trust kernel-checked.

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/OptGpuWarpShuffleSubgroupReduceSound.lean
    bash scripts/check_lean_proofs.sh verify/lean/OptGpuWarpShuffleSubgroupReduceSound.lean
-/

namespace ZedVerify.OptGpuWarpShuffleSubgroupReduceSound

/-! ============================================================================
    Section 1: Warp / Subgroup Geometry & Bitwise XOR Butterfly Partner Involution
    ============================================================================ -/

/-- Number of lanes in a warp/subgroup of log2-width `k` (`2^k`). -/
def warpWidth (k : Nat) : Nat := 2 ^ k

/-- Full active-lane bitmask for a `2^k`-lane warp (`2^(2^k) - 1`).
    For NVIDIA PTX (`k = 5`, 32 lanes), `fullMask 5 = 0xFFFFFFFF`. -/
def fullMask (k : Nat) : Nat := 2 ^ (warpWidth k) - 1

/-- Whether lane `i` is active under hardware bitmask `mask`. -/
def laneActive (mask i : Nat) : Bool := mask.testBit i

/-- Bitwise XOR butterfly partner of lane `i` at stage `s` (offset `2^s`). -/
def partner (i s : Nat) : Nat := i ^^^ (2 ^ s)

/-- Base lane index of the aligned `2^s`-lane butterfly block containing `i`. -/
def blockBase (i s : Nat) : Nat := (i / 2 ^ s) * 2 ^ s

theorem warpWidth_pos (k : Nat) : 0 < warpWidth k := by
  unfold warpWidth
  exact Nat.two_pow_pos k

theorem ptx_warpWidth_eq_32 : warpWidth 5 = 32 := by decide

theorem ptx_fullMask_eq_u32max : fullMask 5 = 4294967295 := by decide

/-- For any `s < k`, `2^s < 2^k`. -/
theorem two_pow_lt_two_pow_of_lt {s k : Nat} (h : s < k) : 2 ^ s < 2 ^ k := by
  exact Nat.pow_lt_pow_right (by omega : 1 < 2) h

/-- Butterfly partner stays strictly inside `[0, 2^k)` whenever `i < 2^k` and `s < k`. -/
theorem partner_lt_warpWidth {k i s : Nat} (hi : i < warpWidth k) (hs : s < k) :
    partner i s < warpWidth k := by
  unfold partner warpWidth at *
  exact Nat.xor_lt_two_pow hi (two_pow_lt_two_pow_of_lt hs)

/-- Butterfly XOR pairing is a strict involution: `partner (partner i s) s = i`. -/
theorem partner_involutive (i s : Nat) : partner (partner i s) s = i := by
  unfold partner
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

/-- No lane is its own butterfly partner at any stage `s`. -/
theorem partner_ne_self (i s : Nat) : partner i s ≠ i := by
  intro h
  have hbit := congrArg (fun x => x.testBit s) h
  unfold partner at hbit
  rw [Nat.testBit_xor, Nat.testBit_two_pow] at hbit
  simp only [decide_true, Bool.xor_true] at hbit
  cases hbi : i.testBit s <;> simp [hbi] at hbit

/-- Bit `j` of `partner i s` flips iff `j = s`. -/
theorem partner_testBit (i s j : Nat) :
    (partner i s).testBit j = (i.testBit j ^^ decide (s = j)) := by
  unfold partner
  rw [Nat.testBit_xor, Nat.testBit_two_pow]

/-- Bit `s` of `partner i s` is the exact negation of bit `s` of `i`. -/
theorem partner_testBit_self (i s : Nat) :
    (partner i s).testBit s = !i.testBit s := by
  rw [partner_testBit]
  simp

/-- Helper: `q ^^^ 1` on even `q` equals `q + 1`, and on odd `q` equals `q - 1`. -/
theorem xor_one_of_mod_two_eq_zero {q : Nat} (h : q % 2 = 0) : q ^^^ 1 = q + 1 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor]
  have hq0 : q.testBit 0 = false := by
    rw [Nat.testBit_zero]
    simp [h]
  have hq : q = 2 * (q / 2) := by omega
  cases j with
  | zero =>
    have hadd : (q + 1) % 2 = 1 := by omega
    simp [Nat.testBit_zero, h, hadd]
  | succ j' =>
    have h1 : (1 : Nat).testBit (j' + 1) = false := by
      have hlt : 1 < 2 ^ (j' + 1) := by
        have := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 1 ≤ j' + 1)
        omega
      exact Nat.testBit_lt_two_pow hlt
    rw [h1, Bool.xor_false]
    have hdiv : (q + 1) / 2 = q / 2 := by omega
    rw [Nat.testBit_succ, Nat.testBit_succ, hdiv]

theorem xor_one_of_mod_two_eq_one {q : Nat} (h : q % 2 = 1) : q ^^^ 1 = q - 1 := by
  have hsub : (q - 1) % 2 = 0 := by omega
  have h1 := xor_one_of_mod_two_eq_zero hsub
  have h2 : (q - 1) + 1 = q := by omega
  rw [h2] at h1
  calc
    q ^^^ 1 = ((q - 1) ^^^ 1) ^^^ 1 := congrArg (· ^^^ 1) h1.symm
    _ = (q - 1) ^^^ (1 ^^^ 1) := Nat.xor_assoc _ _ _
    _ = q - 1 := by rw [Nat.xor_self, Nat.xor_zero]

/-- Shifting `partner i s` right by `2^s` flips the LSB of `i / 2^s`. -/
theorem partner_div_two_pow (i s : Nat) :
    partner i s / 2 ^ s = (i / 2 ^ s) ^^^ 1 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_div_two_pow, partner_testBit, Nat.testBit_xor, Nat.testBit_div_two_pow]
  have h1 : (1 : Nat).testBit j = decide (0 = j) := by
    have hpow : (1 : Nat) = 2 ^ 0 := rfl
    rw [hpow, Nat.testBit_two_pow]
  rw [h1]
  have hdec : decide (s = j + s) = decide (0 = j) := by
    by_cases hj : j = 0
    · subst hj; simp
    · have hne2 : (0 : Nat) ≠ j := by omega
      simp [hne2, hj]
  rw [hdec]

/-- Relating `i.testBit s` to `(i / 2^s) % 2`. -/
theorem testBit_eq_div_mod_two (i s : Nat) :
    i.testBit s = decide ((i / 2 ^ s) % 2 = 1) := by
  have h := Nat.testBit_div_two_pow (n := s) i 0
  simp only [Nat.zero_add] at h
  rw [← h, Nat.testBit_zero]

/-- Exact block-base transition when bit `s` of `i` is `0`:
    `blockBase i s = blockBase i (s + 1)` and
    `blockBase (partner i s) s = blockBase i (s + 1) + 2^s`. -/
theorem blockBase_step_bit_false {i s : Nat} (hb : i.testBit s = false) :
    blockBase i s = blockBase i (s + 1) ∧
    blockBase (partner i s) s = blockBase i (s + 1) + 2 ^ s := by
  have hmod : (i / 2 ^ s) % 2 = 0 := by
    rw [testBit_eq_div_mod_two] at hb
    have hne : (i / 2 ^ s) % 2 ≠ 1 := by simpa using hb
    omega
  have hdiv : i / 2 ^ (s + 1) = (i / 2 ^ s) / 2 := by
    rw [Nat.pow_succ, Nat.div_div_eq_div_mul]
  have hq : i / 2 ^ s = 2 * (i / 2 ^ (s + 1)) := by omega
  have hleft : blockBase i s = blockBase i (s + 1) := by
    unfold blockBase
    rw [hq, Nat.pow_succ, Nat.mul_comm 2 (i / (2 ^ s * 2)), Nat.mul_assoc, Nat.mul_comm 2 (2 ^ s)]
  have hright : blockBase (partner i s) s = blockBase i (s + 1) + 2 ^ s := by
    unfold blockBase
    rw [partner_div_two_pow, xor_one_of_mod_two_eq_zero hmod, Nat.add_mul, Nat.one_mul]
    rw [show (i / 2 ^ s) * 2 ^ s = (i / 2 ^ (s + 1)) * 2 ^ (s + 1) from hleft]
  exact ⟨hleft, hright⟩

/-- Exact block-base transition when bit `s` of `i` is `1`:
    `blockBase i s = blockBase i (s + 1) + 2^s` and
    `blockBase (partner i s) s = blockBase i (s + 1)`. -/
theorem blockBase_step_bit_true {i s : Nat} (hb : i.testBit s = true) :
    blockBase i s = blockBase i (s + 1) + 2 ^ s ∧
    blockBase (partner i s) s = blockBase i (s + 1) := by
  have hmod : (i / 2 ^ s) % 2 = 1 := by
    rw [testBit_eq_div_mod_two] at hb
    simpa using hb
  have hdiv : i / 2 ^ (s + 1) = (i / 2 ^ s) / 2 := by
    rw [Nat.pow_succ, Nat.div_div_eq_div_mul]
  have hq : i / 2 ^ s = 2 * (i / 2 ^ (s + 1)) + 1 := by omega
  have hsub : i / 2 ^ s - 1 = 2 * (i / 2 ^ (s + 1)) := by omega
  have hbase : (2 * (i / 2 ^ (s + 1))) * 2 ^ s = (i / 2 ^ (s + 1)) * 2 ^ (s + 1) := by
    rw [Nat.pow_succ, Nat.mul_comm 2 (i / (2 ^ s * 2)), Nat.mul_assoc, Nat.mul_comm 2 (2 ^ s)]
  have hleft : blockBase i s = blockBase i (s + 1) + 2 ^ s := by
    unfold blockBase
    rw [hq, Nat.add_mul, Nat.one_mul, hbase]
  have hright : blockBase (partner i s) s = blockBase i (s + 1) := by
    unfold blockBase
    rw [partner_div_two_pow, xor_one_of_mod_two_eq_one hmod, hsub, hbase]
  exact ⟨hleft, hright⟩

/-- For any lane `i < 2^k`, `blockBase i k = 0`. -/
theorem blockBase_eq_zero_of_lt {i k : Nat} (hi : i < 2 ^ k) : blockBase i k = 0 := by
  unfold blockBase
  rw [Nat.div_eq_of_lt hi, Nat.zero_mul]

/-- For `i < 2^k`, `partner i k = i + 2^k`. -/
theorem partner_eq_add_of_lt {i k : Nat} (hi : i < 2 ^ k) : partner i k = i + 2 ^ k := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [partner_testBit]
  have hmod : (i + 2 ^ k).testBit j =
      if j < k then i.testBit j else if j = k then true else false := by
    by_cases hjk : j < k
    · have hlt : i + 2 ^ k < 2 ^ (k + 1) := by
        rw [Nat.pow_succ]; omega
      have hdiv : (i + 2 ^ k) % 2 ^ k = i := by
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt hi]
      have htb := Nat.testBit_mod_two_pow (i + 2 ^ k) k j
      rw [hdiv] at htb
      simp [hjk] at htb ⊢
      exact htb.symm
    · by_cases hjeq : j = k
      · subst hjeq
        have hdiv : (i + 2 ^ j) / 2 ^ j = 1 := by
          have hpos : 0 < 2 ^ j := Nat.two_pow_pos j
          rw [Nat.add_div_right i hpos, Nat.div_eq_of_lt hi]
        rw [testBit_eq_div_mod_two, hdiv]
        simp
      · have hgt : k < j := by omega
        have hge : k + 1 ≤ j := by omega
        have hlt : i + 2 ^ k < 2 ^ j := by
          have h1 : i + 2 ^ k < 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
          have h2 : 2 ^ (k + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by omega : 0 < 2) hge
          omega
        simp [hjk, hjeq, Nat.testBit_lt_two_pow hlt]
  rw [hmod]
  by_cases hjk : j < k
  · have hne : k ≠ j := by omega
    simp [hjk, hne]
  · by_cases hjeq : j = k
    · subst hjeq
      simp [Nat.testBit_lt_two_pow hi]
    · have hgt : k < j := by omega
      have hlt : i < 2 ^ j :=
        Nat.lt_of_lt_of_le hi (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega))
      have hne : k ≠ j := by omega
      simp [hjk, hjeq, hne, Nat.testBit_lt_two_pow hlt]

/-- For `i < 2^k`, `partner (i + 2^k) k = i`. -/
theorem partner_add_eq_of_lt {i k : Nat} (hi : i < 2 ^ k) : partner (i + 2 ^ k) k = i := by
  rw [← partner_eq_add_of_lt hi, partner_involutive]

/-! ============================================================================
    Section 2: Active-Lane Masks, Shuffle Poison Semantics & Hypercube Necessity
    ============================================================================ -/

/-- Result of a masked hardware warp shuffle operation on a single lane. -/
inductive ShuffleVal (α : Type) where
  | val (v : α)
  | inactive
  | poison
  deriving DecidableEq, Repr

/-- Under `fullMask k`, every lane `i < 2^k` is active. -/
theorem fullMask_laneActive {k i : Nat} (hi : i < warpWidth k) :
    laneActive (fullMask k) i = true := by
  unfold laneActive fullMask
  rw [Nat.testBit_two_pow_sub_one]
  exact decide_eq_true hi

/-- Under `fullMask k`, every lane's butterfly partner at stage `s < k` is active. -/
theorem fullMask_partner_active {k i s : Nat} (hi : i < warpWidth k) (hs : s < k) :
    laneActive (fullMask k) (partner i s) = true :=
  fullMask_laneActive (partner_lt_warpWidth hi hs)

/-- Decidable check that all `2^k` lanes in `mask` are active. -/
def isFullActiveMask (k mask : Nat) : Bool :=
  (List.range (warpWidth k)).all (fun i => laneActive mask i)

theorem isFullActiveMask_eq_true_iff (k mask : Nat) :
    isFullActiveMask k mask = true ↔ ∀ i, i < warpWidth k → laneActive mask i = true := by
  unfold isFullActiveMask
  simp only [List.all_eq_true, List.mem_range]

theorem isFullActiveMask_fullMask (k : Nat) :
    isFullActiveMask k (fullMask k) = true := by
  rw [isFullActiveMask_eq_true_iff]
  intro i hi
  exact fullMask_laneActive hi

/-- Single hardware masked butterfly shuffle-and-combine step on lane state `st`.
    If lane `i` is active and its XOR partner `j = partner i s` is active, both
    lanes hold valid values and combine; if `j` is inactive (divergent warp!),
    the hardware shuffle yields `.poison`. -/
def hwShuffleStep (op : α → α → α) (ordered : Bool) (mask s : Nat)
    (st : Nat → ShuffleVal α) (i : Nat) : ShuffleVal α :=
  if laneActive mask i then
    let j := partner i s
    if laneActive mask j then
      match st i, st j with
      | .val vi, .val vj =>
        if ordered && i.testBit s then .val (op vj vi) else .val (op vi vj)
      | _, _ => .poison
    else
      .poison
  else
    .inactive

/-- Execute `t` bottom-up hardware shuffle stages `s = 0, 1, ..., t - 1`. -/
def execHwBottomUp (op : α → α → α) (ordered : Bool) (mask : Nat) :
    Nat → (Nat → ShuffleVal α) → (Nat → ShuffleVal α)
  | 0, st => st
  | t + 1, st => hwShuffleStep op ordered mask t (execHwBottomUp op ordered mask t st)

/-- Execute `k` top-down hardware shuffle stages `s = k - 1, ..., 0`. -/
def execHwTopDown (op : α → α → α) (ordered : Bool) (mask : Nat) :
    Nat → (Nat → ShuffleVal α) → (Nat → ShuffleVal α)
  | 0, st => st
  | k + 1, st => execHwTopDown op ordered mask k (hwShuffleStep op ordered mask k st)

/-- Pure (unmasked) butterfly step assuming uniform active lanes. -/
def pureStep (op : α → α → α) (ordered : Bool) (s : Nat) (f : Nat → α) (i : Nat) : α :=
  if ordered && i.testBit s then op (f (partner i s)) (f i) else op (f i) (f (partner i s))

/-- Pure bottom-up butterfly reduction for `t` stages (`s = 0, ..., t - 1`). -/
def pureBottomUp (op : α → α → α) (ordered : Bool) : Nat → (Nat → α) → (Nat → α)
  | 0, f => f
  | t + 1, f => pureStep op ordered t (pureBottomUp op ordered t f)

/-- Pure top-down butterfly reduction for `k` stages (`s = k - 1, ..., 0`). -/
def pureTopDown (op : α → α → α) (ordered : Bool) : Nat → (Nat → α) → (Nat → α)
  | 0, f => f
  | k + 1, f => pureTopDown op ordered k (pureStep op ordered k f)

/-- Initial hardware lane state from a total lane value function `f` under `mask`. -/
def initHwState (mask : Nat) (f : Nat → α) (i : Nat) : ShuffleVal α :=
  if laneActive mask i then .val (f i) else .inactive

/-- Under `fullMask k`, `execHwBottomUp` is completely poison-free on all `2^k` lanes
    and matches `pureBottomUp` identically for every stage count `t ≤ k`. -/
theorem execHwBottomUp_fullMask_eq (op : α → α → α) (ordered : Bool) (k : Nat) (f : Nat → α) :
    ∀ t, t ≤ k → ∀ i, i < warpWidth k →
      execHwBottomUp op ordered (fullMask k) t (initHwState (fullMask k) f) i =
      .val (pureBottomUp op ordered t f i)
  | 0, _, i, hi => by
      simp [execHwBottomUp, pureBottomUp, initHwState, fullMask_laneActive hi]
  | t + 1, htk, i, hi => by
      have ht : t < k := by omega
      have htle : t ≤ k := by omega
      have hactI := fullMask_laneActive hi
      have hactJ := fullMask_partner_active hi ht
      have hjlt := partner_lt_warpWidth hi ht
      have ihI := execHwBottomUp_fullMask_eq op ordered k f t htle i hi
      have ihJ := execHwBottomUp_fullMask_eq op ordered k f t htle (partner i t) hjlt
      simp only [execHwBottomUp, hwShuffleStep, pureBottomUp, pureStep, hactI, hactJ, ↓reduceIte,
        ihI, ihJ]
      split <;> rfl

/-- Under `fullMask k`, `execHwTopDown` is completely poison-free on all `2^k` lanes
    and matches `pureTopDown` identically. -/
theorem execHwTopDown_fullMask_eq_aux (op : α → α → α) (ordered : Bool) (k : Nat) :
    ∀ m, m ≤ k → ∀ (f : Nat → α) (st : Nat → ShuffleVal α),
      (∀ i, i < warpWidth k → st i = .val (f i)) →
      ∀ i, i < warpWidth k →
        execHwTopDown op ordered (fullMask k) m st i = .val (pureTopDown op ordered m f i)
  | 0, _, f, st, hst, i, hi => by
      simp [execHwTopDown, pureTopDown, hst i hi]
  | m + 1, hmk, f, st, hst, i, hi => by
      have hm : m < k := by omega
      have hmle : m ≤ k := by omega
      apply execHwTopDown_fullMask_eq_aux op ordered k m hmle (pureStep op ordered m f)
        (hwShuffleStep op ordered (fullMask k) m st)
      · intro j hj
        have hactJ := fullMask_laneActive hj
        have hactP := fullMask_partner_active hj hm
        have hplt := partner_lt_warpWidth hj hm
        simp only [hwShuffleStep, pureStep, hactJ, hactP, ↓reduceIte, hst j hj, hst (partner j m) hplt]
        split <;> rfl
      · exact hi

theorem execHwTopDown_fullMask_eq (op : α → α → α) (ordered : Bool) (k : Nat) (f : Nat → α)
    {i : Nat} (hi : i < warpWidth k) :
    execHwTopDown op ordered (fullMask k) k (initHwState (fullMask k) f) i =
    .val (pureTopDown op ordered k f i) := by
  apply execHwTopDown_fullMask_eq_aux op ordered k k (Nat.le_refl k) f
  · intro j hj
    simp [initHwState, fullMask_laneActive hj]
  · exact hi

/-- **Hypercube Connectivity / Strict Necessity of Full-Mask Uniformity**:
    If a `2^k`-lane mask has at least one active lane `a < 2^k` and at least one
    inactive lane `b < 2^k`, then there exists a stage `s < k` and an active lane
    `i < 2^k` whose butterfly partner `partner i s` is inactive (a divergence hazard!). -/
theorem hypercube_walk_hazard (k mask : Nat) :
    ∀ d, d ≤ k → ∀ a b, a < 2 ^ k → b < 2 ^ k →
      (∀ j, d ≤ j → a.testBit j = b.testBit j) →
      laneActive mask a = true → laneActive mask b = false →
      ∃ s i, s < k ∧ i < 2 ^ k ∧ laneActive mask i = true ∧ laneActive mask (partner i s) = false
  | 0, _, a, b, _, _, heq, ha, hb => by
      have hab : a = b := Nat.eq_of_testBit_eq (fun j => heq j (Nat.zero_le j))
      subst hab
      rw [ha] at hb
      exact absurd hb (by decide)
  | d + 1, hdk, a, b, ha_lt, hb_lt, heq, ha, hb => by
      by_cases hbit : a.testBit d = b.testBit d
      · apply hypercube_walk_hazard k mask d (by omega) a b ha_lt hb_lt
        · intro j hj
          by_cases hjd : j = d
          · subst hjd; exact hbit
          · exact heq j (by omega)
        · exact ha
        · exact hb
      · let a' := partner a d
        have hd_lt : d < k := by omega
        have ha'_lt : a' < 2 ^ k := partner_lt_warpWidth ha_lt hd_lt
        cases hact : laneActive mask a' with
        | false =>
          exact ⟨d, a, hd_lt, ha_lt, ha, hact⟩
        | true =>
          apply hypercube_walk_hazard k mask d (by omega) a' b ha'_lt hb_lt
          · intro j hj
            by_cases hjd : j = d
            · rw [hjd]
              change (partner a d).testBit d = b.testBit d
              rw [partner_testBit_self]
              cases hba : a.testBit d <;> cases hbb : b.testBit d <;> simp_all
            · change (partner a d).testBit j = b.testBit j
              rw [partner_testBit]
              have hne : d ≠ j := by omega
              simp only [hne, decide_false, Bool.xor_false]
              exact heq j (by omega)
          · exact hact
          · exact hb

theorem partial_mask_has_divergent_partner {k mask a b : Nat}
    (ha_lt : a < warpWidth k) (hb_lt : b < warpWidth k)
    (ha : laneActive mask a = true) (hb : laneActive mask b = false) :
    ∃ s i, s < k ∧ i < warpWidth k ∧
      laneActive mask i = true ∧ laneActive mask (partner i s) = false := by
  apply hypercube_walk_hazard k mask k (Nat.le_refl k) a b ha_lt hb_lt
  · intro j hj
    have hpow : 2 ^ k ≤ 2 ^ j := Nat.pow_le_pow_right (by omega : 0 < 2) hj
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha_lt hpow),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb_lt hpow)]
  · exact ha
  · exact hb

/-! ============================================================================
    Section 3: Canonical Balanced Tree, Canonical Float Trees & Associative Monoids
    ============================================================================ -/

/-- Canonical balanced binary reduction tree of depth `k` starting at lane `base`:
    splits `[base, base + 2^(k+1))` into left half `[base, base + 2^k)` and
    right half `[base + 2^k, base + 2^(k+1))`. -/
def canonicalTree (op : α → α → α) : Nat → Nat → (Nat → α) → α
  | 0, base, f => f base
  | k + 1, base, f => op (canonicalTree op k base f) (canonicalTree op k (base + 2 ^ k) f)

/-- Exact AST of a binary floating-point reduction tree (captures exact rounding
    association without assuming associativity or commutativity of IEEE-754 ops). -/
inductive FloatTree (α : Type) where
  | leaf (v : α)
  | node (left right : FloatTree α)
  deriving DecidableEq, Repr

/-- Evaluate a `FloatTree` under any concrete (possibly non-associative) binary op. -/
def evalFloatTree (op : α → α → α) : FloatTree α → α
  | .leaf v => v
  | .node l r => op (evalFloatTree op l) (evalFloatTree op r)

/-- Canonical balanced `FloatTree` over `2^k` lanes starting at `base`. -/
def canonicalFloatTree (k base : Nat) (f : Nat → α) : FloatTree α :=
  canonicalTree FloatTree.node k base (fun i => FloatTree.leaf (f i))

/-- Evaluating `canonicalFloatTree` with `op` equals `canonicalTree op`. -/
theorem evalFloatTree_canonical (op : α → α → α) :
    ∀ k base (f : Nat → α),
      evalFloatTree op (canonicalFloatTree k base f) = canonicalTree op k base f
  | 0, _, _ => rfl
  | k + 1, base, f => by
      simp only [canonicalFloatTree, canonicalTree, evalFloatTree]
      rw [← canonicalFloatTree, ← canonicalFloatTree,
          evalFloatTree_canonical op k base f,
          evalFloatTree_canonical op k (base + 2 ^ k) f]

/-- **Core Invariant 1 (Ordered Bottom-Up Butterfly — Arbitrary Non-Associative Op)**:
    After `s` ordered bottom-up butterfly stages, EVERY lane `i` holds the exact
    `canonicalTree op s (blockBase i s) f` — with ZERO algebraic assumptions on `op`! -/
theorem pureBottomUp_ordered_invariant (op : α → α → α) (f : Nat → α) :
    ∀ s i, pureBottomUp op true s f i = canonicalTree op s (blockBase i s) f
  | 0, i => by
      simp [pureBottomUp, canonicalTree, blockBase]
  | s + 1, i => by
      simp only [pureBottomUp, pureStep, Bool.true_and]
      rw [pureBottomUp_ordered_invariant op f s i,
          pureBottomUp_ordered_invariant op f s (partner i s)]
      cases hb : i.testBit s with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have ⟨hL, hR⟩ := blockBase_step_bit_false hb
        rw [hL, hR]
        rfl
      | true =>
        simp only [↓reduceIte]
        have ⟨hR, hL⟩ := blockBase_step_bit_true hb
        rw [hL, hR]
        rfl

/-- Every lane `i < 2^k` in ordered bottom-up butterfly equals `canonicalTree op k 0 f`
    for ANY binary operation `op` (including non-associative, non-commutative floats). -/
theorem pureBottomUp_ordered_allLanes_eq (op : α → α → α) (k : Nat) (f : Nat → α)
    {i : Nat} (hi : i < warpWidth k) :
    pureBottomUp op true k f i = canonicalTree op k 0 f := by
  rw [pureBottomUp_ordered_invariant, blockBase_eq_zero_of_lt hi]

/-- Structural `FloatTree` equality: ordered bottom-up butterfly builds the EXACT same
    canonical balanced binary AST on every lane `i < 2^k`. -/
theorem pureBottomUp_ordered_floatTree_eq (k : Nat) (f : Nat → α)
    {i : Nat} (hi : i < warpWidth k) :
    pureBottomUp FloatTree.node true k (fun j => FloatTree.leaf (f j)) i =
    canonicalFloatTree k 0 f :=
  pureBottomUp_ordered_allLanes_eq FloatTree.node k (fun j => FloatTree.leaf (f j)) hi

/-- **Core Invariant 2 (Unordered Bottom-Up Butterfly — Lane 0 / Aligned Lanes)**:
    In standard hardware unordered bottom-up butterfly (`val = op(val, shfl_xor(val, 2^s))`),
    every `2^s`-aligned lane (`i % 2^s = 0`, in particular lane `0` for all `s`) holds
    the exact `canonicalTree op s i f` — with ZERO algebraic assumptions on `op`! -/
theorem pureBottomUp_unordered_aligned_invariant (op : α → α → α) (f : Nat → α) :
    ∀ s i, i % 2 ^ s = 0 → pureBottomUp op false s f i = canonicalTree op s i f
  | 0, i, _ => by
      simp [pureBottomUp, canonicalTree]
  | s + 1, i, hmod => by
      have hdiv : i % 2 ^ s = 0 := by
        rw [Nat.pow_succ] at hmod
        have hmul : 2 ^ s ∣ i := Nat.dvd_trans ⟨2, rfl⟩ (Nat.dvd_of_mod_eq_zero hmod)
        exact Nat.mod_eq_zero_of_dvd hmul
      have hbit : i.testBit s = false := by
        rw [testBit_eq_div_mod_two]
        have hq : (i / 2 ^ s) % 2 = 0 := by
          have h1 : (i / 2 ^ (s + 1)) * 2 ^ (s + 1) = i := by
            have := Nat.div_add_mod i (2 ^ (s + 1))
            rw [hmod, Nat.add_zero, Nat.mul_comm] at this
            exact this
          have h2 : i / 2 ^ s = (i / 2 ^ (s + 1)) * 2 := by
            conv => lhs; rw [← h1]
            rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm (i / (2 ^ s * 2)) (2 ^ s),
                Nat.mul_assoc, Nat.mul_comm (2 ^ s) _, Nat.mul_div_cancel _ (Nat.two_pow_pos s)]
          omega
        simp [hq]
      have hpartner : partner i s = i + 2 ^ s := by
        have hbb1 : blockBase i s = i := by
          unfold blockBase
          have := Nat.div_add_mod i (2 ^ s)
          rw [hdiv, Nat.add_zero, Nat.mul_comm] at this
          exact this
        have hbb2 : blockBase (partner i s) s = i + 2 ^ s := by
          have ⟨hL, hR⟩ := blockBase_step_bit_false hbit
          rw [hR, ← hL, hbb1]
        have hlow : (partner i s) % 2 ^ s = 0 := by
          apply Nat.eq_of_testBit_eq
          intro j
          rw [Nat.testBit_mod_two_pow, Nat.zero_testBit]
          by_cases hjs : j < s
          · have hne : s ≠ j := by omega
            have hi_bit : i.testBit j = false := by
              have htb := Nat.testBit_mod_two_pow i s j
              rw [hdiv, Nat.zero_testBit] at htb
              simp [hjs] at htb
              exact htb
            rw [partner_testBit]
            simp [hjs, hne, hi_bit]
          · simp [hjs]
        have hdecomp := Nat.div_add_mod (partner i s) (2 ^ s)
        rw [hlow, Nat.add_zero, Nat.mul_comm] at hdecomp
        unfold blockBase at hbb2
        rw [← hdecomp, hbb2]
      have hmodP : (i + 2 ^ s) % 2 ^ s = 0 := by
        rw [Nat.add_mod_right, hdiv]
      simp only [pureBottomUp, pureStep, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hpartner]
      rw [pureBottomUp_unordered_aligned_invariant op f s i hdiv,
          pureBottomUp_unordered_aligned_invariant op f s (i + 2 ^ s) hmodP]
      rfl

/-- Lane `0` of standard unordered bottom-up `shfl.sync.bfly.b32` computes the EXACT
    `canonicalTree op k 0 f` for ANY binary op `op` (even non-associative floats). -/
theorem pureBottomUp_unordered_lane0_eq (op : α → α → α) (k : Nat) (f : Nat → α) :
    pureBottomUp op false k f 0 = canonicalTree op k 0 f :=
  pureBottomUp_unordered_aligned_invariant op f k 0 (Nat.zero_mod _)

/-- Structural `FloatTree` equality on lane `0` of unordered bottom-up butterfly. -/
theorem pureBottomUp_unordered_lane0_floatTree_eq (k : Nat) (f : Nat → α) :
    pureBottomUp FloatTree.node false k (fun j => FloatTree.leaf (f j)) 0 =
    canonicalFloatTree k 0 f :=
  pureBottomUp_unordered_lane0_eq FloatTree.node k (fun j => FloatTree.leaf (f j))

/-! ### Algebraic Structures: Associative Monoid & Commutative Associative Monoid -/

/-- An associative monoid `(α, op, empty)`. -/
structure AssocMonoid (α : Type) where
  op : α → α → α
  empty : α
  op_assoc : ∀ a b c, op (op a b) c = op a (op b c)
  empty_op : ∀ a, op empty a = a
  op_empty : ∀ a, op a empty = a

/-- A commutative associative monoid `(α, op, empty)` (e.g., integer `+`, `*`, `min`, `max`,
    bitwise `&`, `|`, `^`). -/
structure CommAssocMonoid (α : Type) extends AssocMonoid α where
  op_comm : ∀ a b, op a b = op b a

/-- Canonical left-to-right linear reduction of lanes `[base, base + len)`. -/
def rangeReduce (M : AssocMonoid α) (base : Nat) : Nat → (Nat → α) → α
  | 0, _ => M.empty
  | n + 1, f => M.op (rangeReduce M base n f) (f (base + n))

theorem rangeReduce_add (M : AssocMonoid α) (base m : Nat) (f : Nat → α) :
    ∀ n, rangeReduce M base (m + n) f =
      M.op (rangeReduce M base m f) (rangeReduce M (base + m) n f)
  | 0 => by
      simp [rangeReduce, M.op_empty]
  | n + 1 => by
      rw [Nat.add_succ]
      simp only [rangeReduce]
      rw [rangeReduce_add M base m f n, M.op_assoc, Nat.add_assoc]

theorem rangeReduce_one (M : AssocMonoid α) (base : Nat) (f : Nat → α) :
    rangeReduce M base 1 f = f base := by
  simp [rangeReduce, M.empty_op]

/-- **Associative Monoid Tree Equivalence**:
    For any `AssocMonoid α`, `canonicalTree M.op k base f` equals the sequential
    left-to-right linear reduction `rangeReduce M base (2^k) f`. -/
theorem canonicalTree_eq_rangeReduce (M : AssocMonoid α) :
    ∀ k base (f : Nat → α),
      canonicalTree M.op k base f = rangeReduce M base (2 ^ k) f
  | 0, base, f => by
      simp [canonicalTree, rangeReduce_one]
  | k + 1, base, f => by
      simp only [canonicalTree]
      rw [canonicalTree_eq_rangeReduce M k base f,
          canonicalTree_eq_rangeReduce M k (base + 2 ^ k) f]
      have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
      rw [hpow, rangeReduce_add]

/-- Corollary: Ordered bottom-up butterfly on ANY lane `i < 2^k` equals `rangeReduce`
    for every `AssocMonoid`. -/
theorem pureBottomUp_ordered_eq_rangeReduce (M : AssocMonoid α) (k : Nat) (f : Nat → α)
    {i : Nat} (hi : i < warpWidth k) :
    pureBottomUp M.op true k f i = rangeReduce M 0 (warpWidth k) f := by
  rw [pureBottomUp_ordered_allLanes_eq M.op k f hi, canonicalTree_eq_rangeReduce]
  rfl

/-- Corollary: Lane `0` of unordered bottom-up butterfly equals `rangeReduce`
    for every `AssocMonoid`. -/
theorem pureBottomUp_unordered_lane0_eq_rangeReduce (M : AssocMonoid α) (k : Nat) (f : Nat → α) :
    pureBottomUp M.op false k f 0 = rangeReduce M 0 (warpWidth k) f := by
  rw [pureBottomUp_unordered_lane0_eq M.op k f, canonicalTree_eq_rangeReduce]
  rfl

/-- **Commutative Associative Monoid — Unordered Bottom-Up All-Lanes Equivalence**:
    For a `CommAssocMonoid`, `pureStep` with `ordered = false` equals `pureStep` with
    `ordered = true`, so ALL `2^k` lanes in standard unordered bottom-up butterfly
    compute `canonicalTree M.op k 0 f = rangeReduce M.toAssocMonoid 0 (2^k) f`! -/
theorem pureStep_comm_eq (M : CommAssocMonoid α) (s : Nat) (f : Nat → α) (i : Nat) :
    pureStep M.op false s f i = pureStep M.op true s f i := by
  unfold pureStep
  cases hb : i.testBit s
  · simp
  · simp [M.op_comm]

theorem pureBottomUp_comm_unordered_eq_ordered (M : CommAssocMonoid α) (f : Nat → α) :
    ∀ t i, pureBottomUp M.op false t f i = pureBottomUp M.op true t f i
  | 0, _ => rfl
  | t + 1, i => by
      simp only [pureBottomUp]
      have hfun : pureBottomUp M.op false t f = pureBottomUp M.op true t f :=
        funext (pureBottomUp_comm_unordered_eq_ordered M f t)
      rw [hfun, pureStep_comm_eq]

theorem pureBottomUp_comm_allLanes_eq (M : CommAssocMonoid α) (k : Nat) (f : Nat → α)
    {i : Nat} (hi : i < warpWidth k) :
    pureBottomUp M.op false k f i = canonicalTree M.op k 0 f ∧
    pureBottomUp M.op false k f i = rangeReduce M.toAssocMonoid 0 (warpWidth k) f := by
  rw [pureBottomUp_comm_unordered_eq_ordered]
  exact ⟨pureBottomUp_ordered_allLanes_eq M.op k f hi,
         pureBottomUp_ordered_eq_rangeReduce M.toAssocMonoid k f hi⟩

/-- **Commutative Associative Monoid — Unordered Top-Down All-Lanes Equivalence**:
    Standard GPU top-down butterfly (`offset = 2^(k-1), ..., 2, 1`, e.g., PTX `16, 8, 4, 2, 1`)
    produces the exact `canonicalTree` and `rangeReduce` on ALL `2^k` lanes. -/
theorem canonicalTree_pointwise_op (M : CommAssocMonoid α) :
    ∀ k base (f g : Nat → α),
      canonicalTree M.op k base (fun j => M.op (f j) (g j)) =
      M.op (canonicalTree M.op k base f) (canonicalTree M.op k base g)
  | 0, _, _, _ => rfl
  | k + 1, base, f, g => by
      simp only [canonicalTree]
      rw [canonicalTree_pointwise_op M k base f g,
          canonicalTree_pointwise_op M k (base + 2 ^ k) f g]
      let a := canonicalTree M.op k base f
      let b := canonicalTree M.op k base g
      let c := canonicalTree M.op k (base + 2 ^ k) f
      let d := canonicalTree M.op k (base + 2 ^ k) g
      change M.op (M.op a b) (M.op c d) = M.op (M.op a c) (M.op b d)
      calc
        M.op (M.op a b) (M.op c d)
            = M.op a (M.op b (M.op c d)) := M.op_assoc a b (M.op c d)
        _   = M.op a (M.op (M.op b c) d) := by rw [← M.op_assoc b c d]
        _   = M.op a (M.op (M.op c b) d) := by rw [M.op_comm b c]
        _   = M.op a (M.op c (M.op b d)) := by rw [M.op_assoc c b d]
        _   = M.op (M.op a c) (M.op b d) := by rw [← M.op_assoc a c (M.op b d)]

theorem canonicalTree_congr (op : α → α → α) :
    ∀ k base (f g : Nat → α),
      (∀ j, base ≤ j → j < base + 2 ^ k → f j = g j) →
      canonicalTree op k base f = canonicalTree op k base g
  | 0, base, f, g, h => h base (Nat.le_refl _) (by omega)
  | k + 1, base, f, g, h => by
      simp only [canonicalTree]
      have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
      rw [canonicalTree_congr op k base f g (fun j hj1 hj2 => h j hj1 (by omega)),
          canonicalTree_congr op k (base + 2 ^ k) f g (fun j hj1 hj2 => h j (by omega) (by omega))]

theorem canonicalTree_shift (op : α → α → α) :
    ∀ k base shift (f : Nat → α),
      canonicalTree op k base (fun j => f (j + shift)) = canonicalTree op k (base + shift) f
  | 0, _, _, _ => rfl
  | k + 1, base, shift, f => by
      simp only [canonicalTree]
      rw [canonicalTree_shift op k base shift f,
          canonicalTree_shift op k (base + 2 ^ k) shift f,
          Nat.add_right_comm]

/-- For `j < 2^k` and `s < k`, `partner (j + 2^k) s = partner j s + 2^k`. -/
theorem partner_add_two_pow_eq {k j s : Nat} (hj : j < 2 ^ k) (hs : s < k) :
    partner (j + 2 ^ k) s = partner j s + 2 ^ k := by
  have h1 := partner_eq_add_of_lt hj
  have h2 := partner_eq_add_of_lt (partner_lt_warpWidth hj hs)
  rw [← h1, ← h2]
  unfold partner
  rw [Nat.xor_assoc, Nat.xor_comm (2 ^ k) (2 ^ s), ← Nat.xor_assoc]

/-- If `g` is `2^k`-periodic on `[0, 2^(k+1))`, then `pureTopDown` on `i + 2^k` equals `i`. -/
theorem pureTopDown_shift_two_pow (op : α → α → α) :
    ∀ k (g : Nat → α),
      (∀ j, j < 2 ^ k → g (j + 2 ^ k) = g j) →
      ∀ m, m ≤ k → ∀ i, i < 2 ^ k →
        pureTopDown op false m g (i + 2 ^ k) = pureTopDown op false m g i
  | _, _, hper, 0, _, i, hi => hper i hi
  | k, g, hper, m + 1, hmk, i, hi => by
      have hm : m < k := by omega
      have hmle : m ≤ k := by omega
      simp only [pureTopDown]
      apply pureTopDown_shift_two_pow op k (pureStep op false m g)
      · intro j hj
        simp only [pureStep, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        rw [partner_add_two_pow_eq hj hm, hper j hj, hper (partner j m) (partner_lt_warpWidth hj hm)]
      · exact hmle
      · exact hi

theorem pureTopDown_comm_allLanes_eq (M : CommAssocMonoid α) :
    ∀ k (f : Nat → α) (i : Nat), i < warpWidth k →
      pureTopDown M.op false k f i = canonicalTree M.op k 0 f
  | 0, f, i, hi => by
      have hi0 : i = 0 := by unfold warpWidth at hi; omega
      subst hi0
      rfl
  | k + 1, f, i, hi => by
      simp only [pureTopDown]
      let g := pureStep M.op false k f
      have hg_per : ∀ j, j < 2 ^ k → g (j + 2 ^ k) = g j := by
        intro j hj
        change pureStep M.op false k f (j + 2 ^ k) = pureStep M.op false k f j
        simp only [pureStep, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        rw [partner_eq_add_of_lt hj, partner_add_eq_of_lt hj, M.op_comm]
      have hred : pureTopDown M.op false k g i = canonicalTree M.op k 0 g := by
        by_cases hlt : i < 2 ^ k
        · exact pureTopDown_comm_allLanes_eq M k g i hlt
        · have hi' : i - 2 ^ k < 2 ^ k := by unfold warpWidth at hi; rw [Nat.pow_succ] at hi; omega
          have heq : i = (i - 2 ^ k) + 2 ^ k := by omega
          rw [heq, pureTopDown_shift_two_pow M.op k g hg_per k (Nat.le_refl k) (i - 2 ^ k) hi']
          exact pureTopDown_comm_allLanes_eq M k g (i - 2 ^ k) hi'
      rw [hred]
      have hg_eq : canonicalTree M.op k 0 g =
          canonicalTree M.op k 0 (fun j => M.op (f j) (f (j + 2 ^ k))) := by
        apply canonicalTree_congr
        intro j _ hj2
        simp only [Nat.zero_add] at hj2
        change pureStep M.op false k f j = M.op (f j) (f (j + 2 ^ k))
        simp only [pureStep, Bool.false_and, Bool.false_eq_true, ↓reduceIte, partner_eq_add_of_lt hj2]
      rw [hg_eq, canonicalTree_pointwise_op M k 0 f (fun j => f (j + 2 ^ k)),
          canonicalTree_shift M.op k 0 (2 ^ k) f, Nat.zero_add]
      simp only [canonicalTree, Nat.zero_add]

theorem pureTopDown_comm_allLanes_eq_rangeReduce (M : CommAssocMonoid α) (k : Nat) (f : Nat → α)
    {i : Nat} (hi : i < warpWidth k) :
    pureTopDown M.op false k f i = rangeReduce M.toAssocMonoid 0 (warpWidth k) f := by
  rw [pureTopDown_comm_allLanes_eq M k f i hi, canonicalTree_eq_rangeReduce]
  rfl

/-! ============================================================================
    Section 4: Dual PTX / SPIR-V Lowering Gate & Fail-Closed Divergence Rejection
    ============================================================================ -/

/-- GPU codegen backend target. -/
inductive GpuTarget where
  | ptx
  | spirv
  deriving DecidableEq, Repr

/-- Algebraic classification of the reduction operator. -/
inductive ReduceOpKind where
  | commAssoc
  | assocMonoid
  | strictFloat
  deriving DecidableEq, Repr

/-- Butterfly stage schedule emitted by the lowering pass. -/
inductive ButterflySchedule where
  | bottomUpOrdered
  | bottomUpUnordered
  | topDownUnordered
  deriving DecidableEq, Repr

/-- Which lanes observe the final reduced value. -/
inductive ResultConsumer where
  | lane0Only
  | allLanes
  deriving DecidableEq, Repr

/-- Static & runtime-guarded reduction site descriptor inspected by the compiler pass. -/
structure ReduceSite where
  target : GpuTarget
  warpLog2 : Nat
  activeMask : Nat
  inDivergentBranch : Bool
  reconverged : Bool
  hasSubgroupShuffleCap : Bool
  opKind : ReduceOpKind
  schedule : ButterflySchedule
  consumer : ResultConsumer
  deriving DecidableEq, Repr

/-- Emitted target-specific hardware butterfly shuffle instruction. -/
inductive TargetShuffleInstr where
  | ptxShflSyncBflyB32 (memberMask : Nat) (xorOffset : Nat) (clamp : Nat) (ordered : Bool)
  | spirvOpGroupNonUniformShuffleXor (subgroupScope : Nat) (xorOffset : Nat) (ordered : Bool)
  deriving DecidableEq, Repr

/-- Fail-closed rejection reason when butterfly lowering is unsound. -/
inductive RejectReason where
  | invalidWarpWidth
  | missingSubgroupCapability
  | divergentControlFlow
  | partialActiveMask
  | incompatibleScheduleOrOp
  deriving DecidableEq, Repr

/-- Outcome of the warp/subgroup butterfly reduction lowering pass. -/
inductive LoweringResult where
  | lowered (instrs : List TargetShuffleInstr)
  | rejected (reason : RejectReason)
  deriving DecidableEq, Repr

/-- Valid subgroup log2-width check: PTX strictly requires 32-lane warps (`k = 5`);
    SPIR-V supports power-of-two subgroups with `1 ≤ k ≤ 6` (2..64 lanes). -/
def validWarpLog2 (target : GpuTarget) (k : Nat) : Bool :=
  match target with
  | .ptx => decide (k = 5)
  | .spirv => decide (1 ≤ k ∧ k ≤ 6)

/-- Uniform control-flow predicate: either not inside a divergent branch or
    explicitly reconverged at a structured merge point. -/
def isUniformControlFlow (site : ReduceSite) : Bool :=
  !site.inDivergentBranch || site.reconverged

/-- Schedule-and-algebra compatibility guard:
    - `.commAssoc`: all schedules sound on all lanes.
    - `.assocMonoid` / `.strictFloat`: `.bottomUpOrdered` is sound on all lanes;
      `.bottomUpUnordered` is sound ONLY for `.lane0Only`; `.topDownUnordered` is rejected. -/
def scheduleCompatible (opKind : ReduceOpKind) (sched : ButterflySchedule)
    (consumer : ResultConsumer) : Bool :=
  match opKind with
  | .commAssoc => true
  | .assocMonoid | .strictFloat =>
    match sched with
    | .bottomUpOrdered => true
    | .bottomUpUnordered => decide (consumer = .lane0Only)
    | .topDownUnordered => false

/-- Decidable fail-closed compiler gate for GPU warp/subgroup butterfly reduction. -/
def canLowerWarpButterflyReduce (site : ReduceSite) : Bool :=
  validWarpLog2 site.target site.warpLog2 &&
  site.hasSubgroupShuffleCap &&
  isUniformControlFlow site &&
  decide (site.activeMask = fullMask site.warpLog2) &&
  scheduleCompatible site.opKind site.schedule site.consumer

/-- Ordered list of stage indices `s` for a given butterfly schedule. -/
def scheduleStages (sched : ButterflySchedule) (k : Nat) : List Nat :=
  match sched with
  | .bottomUpOrdered | .bottomUpUnordered => List.range k
  | .topDownUnordered => (List.range k).reverse

/-- Emit one hardware shuffle instruction for stage `s`. -/
def emitStageInstr (site : ReduceSite) (s : Nat) : TargetShuffleInstr :=
  let ordered := decide (site.schedule = .bottomUpOrdered)
  match site.target with
  | .ptx => .ptxShflSyncBflyB32 (fullMask site.warpLog2) (2 ^ s) (warpWidth site.warpLog2 - 1) ordered
  | .spirv => .spirvOpGroupNonUniformShuffleXor 3 (2 ^ s) ordered  -- Scope.Subgroup = 3

/-- Fail-closed lowering pass: returns `.lowered instrs` iff every safety guard holds,
    otherwise `.rejected reason` (falling back to safe scalar/shared reduction). -/
def lowerWarpButterflyReduce (site : ReduceSite) : LoweringResult :=
  if !validWarpLog2 site.target site.warpLog2 then
    .rejected .invalidWarpWidth
  else if !site.hasSubgroupShuffleCap then
    .rejected .missingSubgroupCapability
  else if !isUniformControlFlow site then
    .rejected .divergentControlFlow
  else if site.activeMask != fullMask site.warpLog2 then
    .rejected .partialActiveMask
  else if !scheduleCompatible site.opKind site.schedule site.consumer then
    .rejected .incompatibleScheduleOrOp
  else
    .lowered ((scheduleStages site.schedule site.warpLog2).map (emitStageInstr site))

/-- Exact equivalence between `canLowerWarpButterflyReduce` and `.lowered` outcome. -/
theorem lowerWarpButterflyReduce_eq_lowered_iff (site : ReduceSite) :
    (∃ instrs, lowerWarpButterflyReduce site = .lowered instrs) ↔
    canLowerWarpButterflyReduce site = true := by
  unfold lowerWarpButterflyReduce canLowerWarpButterflyReduce
  cases hv : validWarpLog2 site.target site.warpLog2 <;>
  cases hc : site.hasSubgroupShuffleCap <;>
  cases hu : isUniformControlFlow site <;>
  cases hm : (site.activeMask == fullMask site.warpLog2) <;>
  cases hs : scheduleCompatible site.opKind site.schedule site.consumer <;>
  simp_all

/-- **Fail-Closed Divergence Rejection Theorem**:
    If the reduction site is inside a divergent branch without structured reconvergence,
    the gate returns `false` and lowering rejects the site with `.divergentControlFlow`
    (assuming prior width/capability checks pass, and ALWAYS returns `.rejected _` in general). -/
theorem divergent_control_flow_gate_false (site : ReduceSite)
    (hdiv : site.inDivergentBranch = true) (hnorec : site.reconverged = false) :
    canLowerWarpButterflyReduce site = false := by
  unfold canLowerWarpButterflyReduce isUniformControlFlow
  simp [hdiv, hnorec]

theorem divergent_control_flow_rejected (site : ReduceSite)
    (hdiv : site.inDivergentBranch = true) (hnorec : site.reconverged = false) :
    ∃ r, lowerWarpButterflyReduce site = .rejected r := by
  unfold lowerWarpButterflyReduce isUniformControlFlow
  simp only [hdiv, hnorec, Bool.not_true, Bool.or_self, Bool.not_false, ↓reduceIte]
  split
  · exact ⟨_, rfl⟩
  · split
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩

/-- **Fail-Closed Partial Active-Mask Rejection Theorem**:
    Any site whose `activeMask ≠ fullMask site.warpLog2` is strictly rejected. -/
theorem partial_mask_gate_false (site : ReduceSite)
    (hpart : site.activeMask ≠ fullMask site.warpLog2) :
    canLowerWarpButterflyReduce site = false := by
  unfold canLowerWarpButterflyReduce
  simp [hpart]

/-- Every lowered instruction sequence has exact length `site.warpLog2` (log2(W) stages). -/
theorem lowered_instrs_length {site : ReduceSite} {instrs : List TargetShuffleInstr}
    (h : lowerWarpButterflyReduce site = .lowered instrs) :
    instrs.length = site.warpLog2 := by
  unfold lowerWarpButterflyReduce at h
  split at h; · exact nomatch h
  split at h; · exact nomatch h
  split at h; · exact nomatch h
  split at h; · exact nomatch h
  split at h; · exact nomatch h
  injection h with hinstrs
  subst hinstrs
  unfold scheduleStages
  cases site.schedule <;> simp

/-- Every lowered site satisfies uniform control flow, full active mask, valid warp width,
    capability support, and schedule compatibility. -/
theorem lowered_guarantees_invariants {site : ReduceSite} {instrs : List TargetShuffleInstr}
    (h : lowerWarpButterflyReduce site = .lowered instrs) :
    validWarpLog2 site.target site.warpLog2 = true ∧
    site.hasSubgroupShuffleCap = true ∧
    isUniformControlFlow site = true ∧
    site.activeMask = fullMask site.warpLog2 ∧
    isFullActiveMask site.warpLog2 site.activeMask = true ∧
    scheduleCompatible site.opKind site.schedule site.consumer = true := by
  have hgate : canLowerWarpButterflyReduce site = true :=
    (lowerWarpButterflyReduce_eq_lowered_iff site).mp ⟨instrs, h⟩
  unfold canLowerWarpButterflyReduce at hgate
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hgate
  obtain ⟨⟨⟨⟨hv, hc⟩, hu⟩, hm⟩, hs⟩ := hgate
  refine ⟨hv, hc, hu, hm, ?_, hs⟩
  rw [hm]
  exact isFullActiveMask_fullMask site.warpLog2

/-- Execute the hardware semantics corresponding to a `ButterflySchedule`. -/
def execScheduleHw (op : α → α → α) (site : ReduceSite) (f : Nat → α) : Nat → ShuffleVal α :=
  let init := initHwState site.activeMask f
  match site.schedule with
  | .bottomUpOrdered => execHwBottomUp op true site.activeMask site.warpLog2 init
  | .bottomUpUnordered => execHwBottomUp op false site.activeMask site.warpLog2 init
  | .topDownUnordered => execHwTopDown op false site.activeMask site.warpLog2 init

/-! ============================================================================
    Section 5: Master End-to-End Soundness Theorem
    ============================================================================ -/

/-- **Master Soundness Theorem (`opt_gpu_warp_shuffle_subgroup_reduce_sound`)**:
    Whenever `lowerWarpButterflyReduce site = .lowered instrs`:
      1. Control flow is uniform, all `2^k` lanes are active (`site.activeMask = fullMask k`),
         and `instrs.length = k`.
      2. **Canonical Float Tree / Arbitrary Op Soundness**:
         - Under `.bottomUpOrdered`, EVERY lane `i < 2^k` executes poison-free and produces the
           exact canonical `FloatTree` AST `canonicalFloatTree k 0 f` (and exact `canonicalTree op k 0 f`
           for any non-associative `op`).
         - Under `.bottomUpUnordered` with `.lane0Only`, lane `0` executes poison-free and
           produces the exact canonical `FloatTree` AST `canonicalFloatTree k 0 f` and
           `canonicalTree op k 0 f`.
      3. **Associative Monoid Soundness**:
         - If `site.opKind = .assocMonoid`, every observed lane (all lanes for `.bottomUpOrdered`,
           lane `0` for `.bottomUpUnordered`) executes poison-free and equals `rangeReduce M 0 (2^k) f`.
      4. **Commutative Associative Monoid Soundness**:
         - If `site.opKind = .commAssoc`, ALL `2^k` lanes under ANY schedule (bottom-up ordered,
           bottom-up unordered, or top-down unordered) execute poison-free and equal both
           `canonicalTree M.op k 0 f` and `rangeReduce M.toAssocMonoid 0 (2^k) f`. -/
theorem opt_gpu_warp_shuffle_subgroup_reduce_sound
    {site : ReduceSite} {instrs : List TargetShuffleInstr}
    (hlow : lowerWarpButterflyReduce site = .lowered instrs) :
    -- (1) Uniformity, full mask, and instruction count
    (isUniformControlFlow site = true ∧
     site.activeMask = fullMask site.warpLog2 ∧
     instrs.length = site.warpLog2) ∧
    -- (2) Arbitrary / non-associative FloatTree soundness
    (∀ {α : Type} (f : Nat → α),
      (site.schedule = .bottomUpOrdered →
        ∀ i, i < warpWidth site.warpLog2 →
          execScheduleHw FloatTree.node site (fun j => FloatTree.leaf (f j)) i =
          .val (canonicalFloatTree site.warpLog2 0 f)) ∧
      (site.schedule = .bottomUpUnordered →
        execScheduleHw FloatTree.node site (fun j => FloatTree.leaf (f j)) 0 =
        .val (canonicalFloatTree site.warpLog2 0 f))) ∧
    -- (3) Associative monoid soundness (for all observed consumer lanes)
    (site.opKind = .assocMonoid →
      ∀ {α : Type} (M : AssocMonoid α) (f : Nat → α) (i : Nat),
        i < warpWidth site.warpLog2 →
        (site.consumer = .allLanes ∨ i = 0) →
        execScheduleHw M.op site f i = .val (rangeReduce M 0 (warpWidth site.warpLog2) f)) ∧
    -- (4) Commutative associative monoid soundness (all schedules, all lanes)
    (site.opKind = .commAssoc →
      ∀ {α : Type} (M : CommAssocMonoid α) (f : Nat → α) (i : Nat),
        i < warpWidth site.warpLog2 →
        execScheduleHw M.op site f i = .val (canonicalTree M.op site.warpLog2 0 f) ∧
        execScheduleHw M.op site f i = .val (rangeReduce M.toAssocMonoid 0 (warpWidth site.warpLog2) f)) := by
  have ⟨_, _, hu, hmask, _, hsched⟩ := lowered_guarantees_invariants hlow
  have hlen := lowered_instrs_length hlow
  refine ⟨⟨hu, hmask, hlen⟩, ?_, ?_, ?_⟩
  · -- Part 2: FloatTree soundness
    intro α f
    refine ⟨?_, ?_⟩
    · intro hso i hi
      unfold execScheduleHw
      rw [hso, hmask]
      dsimp only
      rw [execHwBottomUp_fullMask_eq FloatTree.node true site.warpLog2 _ site.warpLog2 (Nat.le_refl _) i hi]
      rw [pureBottomUp_ordered_floatTree_eq site.warpLog2 f hi]
    · intro hsu
      unfold execScheduleHw
      rw [hsu, hmask]
      dsimp only
      have h0 : 0 < warpWidth site.warpLog2 := warpWidth_pos site.warpLog2
      rw [execHwBottomUp_fullMask_eq FloatTree.node false site.warpLog2 _ site.warpLog2 (Nat.le_refl _) 0 h0]
      rw [pureBottomUp_unordered_lane0_floatTree_eq site.warpLog2 f]
  · -- Part 3: Associative monoid soundness
    intro hop α M f i hi hobs
    rw [hop] at hsched
    cases hsc : site.schedule with
    | bottomUpOrdered =>
      unfold execScheduleHw
      rw [hsc, hmask]
      dsimp only
      rw [execHwBottomUp_fullMask_eq M.op true site.warpLog2 f site.warpLog2 (Nat.le_refl _) i hi]
      rw [pureBottomUp_ordered_eq_rangeReduce M site.warpLog2 f hi]
    | bottomUpUnordered =>
      rw [hsc] at hsched
      simp only [scheduleCompatible, decide_eq_true_eq] at hsched
      have hi0 : i = 0 := by
        rcases hobs with hall | h0
        · rw [hsched] at hall; exact nomatch hall
        · exact h0
      subst hi0
      unfold execScheduleHw
      rw [hsc, hmask]
      dsimp only
      rw [execHwBottomUp_fullMask_eq M.op false site.warpLog2 f site.warpLog2 (Nat.le_refl _) 0 hi]
      rw [pureBottomUp_unordered_lane0_eq_rangeReduce M site.warpLog2 f]
    | topDownUnordered =>
      rw [hsc] at hsched
      simp only [scheduleCompatible] at hsched
      exact absurd hsched (by decide)
  · -- Part 4: Commutative associative monoid soundness
    intro _ α M f i hi
    cases hsc : site.schedule with
    | bottomUpOrdered =>
      unfold execScheduleHw
      rw [hsc, hmask]
      dsimp only
      rw [execHwBottomUp_fullMask_eq M.op true site.warpLog2 f site.warpLog2 (Nat.le_refl _) i hi]
      exact ⟨congrArg ShuffleVal.val (pureBottomUp_ordered_allLanes_eq M.op site.warpLog2 f hi),
             congrArg ShuffleVal.val (pureBottomUp_ordered_eq_rangeReduce M.toAssocMonoid site.warpLog2 f hi)⟩
    | bottomUpUnordered =>
      unfold execScheduleHw
      rw [hsc, hmask]
      dsimp only
      rw [execHwBottomUp_fullMask_eq M.op false site.warpLog2 f site.warpLog2 (Nat.le_refl _) i hi]
      have ⟨h1, h2⟩ := pureBottomUp_comm_allLanes_eq M site.warpLog2 f hi
      exact ⟨congrArg ShuffleVal.val h1, congrArg ShuffleVal.val h2⟩
    | topDownUnordered =>
      unfold execScheduleHw
      rw [hsc, hmask]
      dsimp only
      rw [execHwTopDown_fullMask_eq M.op false site.warpLog2 f hi]
      exact ⟨congrArg ShuffleVal.val (pureTopDown_comm_allLanes_eq M site.warpLog2 f i hi),
             congrArg ShuffleVal.val (pureTopDown_comm_allLanes_eq_rangeReduce M site.warpLog2 f hi)⟩

/-! ============================================================================
    Section 6: Four Constructive Negative-Control Counterexamples (CE1–CE4)
    ============================================================================ -/

/-- **CE1 (Divergent Control Flow / Partial Mask Poison)**:
    In a 4-lane SPIR-V subgroup (`k = 2`, `fullMask 2 = 15 = 0b1111`), a divergent branch
    masks off lane 3 (`activeMask = 7 = 0b0111`).
    - The fail-closed compiler gate strictly rejects lowering (`lowerWarpButterflyReduce = .rejected .divergentControlFlow`).
    - If the guard were weakened and hardware shuffle executed anyway, active lane 2 reads
      inactive partner lane 3 (`partner 2 0 = 3`) and produces `.poison`! -/
def ce1DivergentSite : ReduceSite :=
  { target := .spirv
    warpLog2 := 2
    activeMask := 7        -- 0b0111: lane 3 masked off!
    inDivergentBranch := true
    reconverged := false
    hasSubgroupShuffleCap := true
    opKind := .commAssoc
    schedule := .bottomUpUnordered
    consumer := .allLanes }

theorem ce1_divergent_partial_mask_rejected_and_poisons :
    canLowerWarpButterflyReduce ce1DivergentSite = false ∧
    lowerWarpButterflyReduce ce1DivergentSite = .rejected .divergentControlFlow ∧
    execScheduleHw Nat.add ce1DivergentSite (fun i => i + 1) 2 = .poison := by
  decide

/-- **CE2 (Non-Associative Float Tree Mismatch Under Top-Down Unordered Butterfly)**:
    Even with full active mask on a 4-lane subgroup (`k = 2`), top-down unordered butterfly
    (`offset = 2, 1`) builds `node (node a c) (node b d)` on lane 0 instead of the canonical
    balanced tree `node (node a b) (node c d)`.
    We prove BOTH:
    (a) Structural `FloatTree` inequality on `[0, 1, 2, 3]`,
    (b) Concrete numeric divergence under the non-associative quantized rounding operator
        `roundAvg x y = (x + y) / 2` on lanes `[0, 2, 1, 1]`: canonical balanced tree gives
        `((0 + 2)/2 + (1 + 1)/2)/2 = (1 + 1)/2 = 1`, whereas top-down unordered butterfly
        gives `((0 + 1)/2 + (2 + 1)/2)/2 = (0 + 1)/2 = 0` (`0 ≠ 1`).
    (c) The compiler gate rejects `.strictFloat` + `.topDownUnordered` fail-closed. -/
def roundAvg (x y : Nat) : Nat := (x + y) / 2

def ce2FloatInputs (i : Nat) : Nat :=
  match i with
  | 0 => 0
  | 1 => 2
  | 2 => 1
  | _ => 1

def ce2TopDownFloatSite : ReduceSite :=
  { target := .spirv
    warpLog2 := 2
    activeMask := fullMask 2
    inDivergentBranch := false
    reconverged := false
    hasSubgroupShuffleCap := true
    opKind := .strictFloat
    schedule := .topDownUnordered
    consumer := .lane0Only }

theorem ce2_topDown_breaks_canonical_float_tree :
    canLowerWarpButterflyReduce ce2TopDownFloatSite = false ∧
    lowerWarpButterflyReduce ce2TopDownFloatSite = .rejected .incompatibleScheduleOrOp ∧
    pureTopDown FloatTree.node false 2 (fun j => FloatTree.leaf j) 0 ≠
      canonicalFloatTree 2 0 (fun j => j) ∧
    pureTopDown roundAvg false 2 ce2FloatInputs 0 ≠
      canonicalTree roundAvg 2 0 ce2FloatInputs := by
  decide

/-- **CE3 (Non-Commutative Associative Monoid Disagreement on Non-Zero Lane)**:
    For the non-commutative associative monoid `(List Nat, ++, [])` on 4 lanes
    `[[0], [1], [2], [3]]`, unordered bottom-up butterfly produces `[0, 1, 2, 3]` on lane 0,
    but produces `[1, 0, 3, 2] ≠ [0, 1, 2, 3]` on lane 1!
    Hence the compiler gate MUST reject `.assocMonoid` + `.bottomUpUnordered` + `.allLanes`. -/
def ce3AssocAllLanesSite : ReduceSite :=
  { target := .spirv
    warpLog2 := 2
    activeMask := fullMask 2
    inDivergentBranch := false
    reconverged := false
    hasSubgroupShuffleCap := true
    opKind := .assocMonoid
    schedule := .bottomUpUnordered
    consumer := .allLanes }

theorem ce3_noncomm_unordered_lane1_mismatch :
    canLowerWarpButterflyReduce ce3AssocAllLanesSite = false ∧
    lowerWarpButterflyReduce ce3AssocAllLanesSite = .rejected .incompatibleScheduleOrOp ∧
    pureBottomUp List.append false 2 (fun i => [i]) 0 = [0, 1, 2, 3] ∧
    pureBottomUp List.append false 2 (fun i => [i]) 1 = [1, 0, 3, 2] ∧
    pureBottomUp List.append false 2 (fun i => [i]) 1 ≠
      canonicalTree List.append 2 0 (fun i => [i]) := by
  decide

/-- **CE4 (PTX Warp-Width Mismatch & Missing SPIR-V Subgroup Capability Rejected Fail-Closed)**:
    - A PTX site requesting `warpLog2 = 6` (64 lanes instead of PTX's 32-lane warp) is rejected
      with `.invalidWarpWidth`.
    - A SPIR-V site lacking `GroupNonUniformShuffle` capability is rejected with
      `.missingSubgroupCapability`. -/
def ce4BadPtxWidthSite : ReduceSite :=
  { target := .ptx
    warpLog2 := 6
    activeMask := fullMask 6
    inDivergentBranch := false
    reconverged := false
    hasSubgroupShuffleCap := true
    opKind := .commAssoc
    schedule := .topDownUnordered
    consumer := .allLanes }

def ce4NoSpirvCapSite : ReduceSite :=
  { target := .spirv
    warpLog2 := 5
    activeMask := fullMask 5
    inDivergentBranch := false
    reconverged := false
    hasSubgroupShuffleCap := false
    opKind := .commAssoc
    schedule := .bottomUpOrdered
    consumer := .allLanes }

theorem ce4_ptx_width_and_spirv_cap_rejected :
    lowerWarpButterflyReduce ce4BadPtxWidthSite = .rejected .invalidWarpWidth ∧
    lowerWarpButterflyReduce ce4NoSpirvCapSite = .rejected .missingSubgroupCapability := by
  decide

end ZedVerify.OptGpuWarpShuffleSubgroupReduceSound
