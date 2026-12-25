/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Bit-Exact Equivalence of Lowering Masked 32-Bit & 64-Bit Shift-Or Idioms
  `(x << k) | (x >>> (w - k))` into x86-64 `rol` / BMI2 `rorx` Instructions
  Across All Bit Widths and Shift Counts `k`
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/RotateIdiomRolRorxSound.lean

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (zero `sorry`, zero custom `axiom`, zero `admit`,
  zero `native_decide`, zero `Lean.ofReduceBool`, zero `unsafe`, zero `implemented_by`,
  zero `extern`, zero `partial`) establishing that:

    1. For every positive bit width `w > 0` and every shift count `k : Nat` (including
       `k = 0`, `k = w`, and `k > w`), the masked shift-or idiom
         `(x <<< (k % w)) ||| (x >>> ((w - k % w) % w))`
       and its commuted counterpart are bit-exact equal to `BitVec.rotateLeft x k` and
       to `BitVec.rotateRight x ((w - k % w) % w)`. For `XOR` and `ADD` combiners,
       bit-exact equivalence holds for all `k` with `k % w ≠ 0` (via disjoint bit
       supports), while `k % w = 0` is provably unsound for non-zero `x`.
    2. Exact Intel SDM Vol. 2B x86-64 architectural semantics for 32-bit and 64-bit
       `rol r32/r64, imm8` and BMI2 3-operand flag-preserving `rorx r32/r64, r32/r64, imm8`
       — including count masking (`k % 32`, `k % 64`), 32-bit zero-extension into 64-bit
       GPRs (`& 0xFFFFFFFF`), RFLAGS update vs preservation, and `imm8` complement encoding
       `rorxImm(w, k) = (w - k % w) % w` — are bit-exact equivalent to the masked
       32-bit and 64-bit shift-or idioms across all inputs and shift counts.
    3. Under a hybrid 16-GPR x86-64 + RFLAGS + Perceus RC heap machine model with
       inductive small-step (`Step`) and multi-step (`Exec`) operational semantics,
       every type-safe instruction preserves heap well-formedness (`rc + drops = 1 + dups`,
       `live ↔ rc > 0`), no-dangling-pointers, and exact global Perceus reference
       conservation (`∀ a < heap.length, refsInRegs regs a = heap[a].rc`).
    4. The feature-gated fail-closed lowering pass (`lowerBlock`) selects BMI2 3-operand
       `rorx` when `hasBmi2 = true` and legacy 2-operand `rol` (or `mov + rol`) when
       `hasBmi2 = false` and flags are dead, satisfying inductive single-step, basic-block,
       and multi-iteration loop observational simulation with exact Perceus heap identity.
    5. BMI2 `rorx` flag preservation additionally justifies flag-live scheduling across
       `cmpEq` / `cmovZ` boundaries without clobbering `ZF`/`CF`.
    6. Seven concrete negative-control counterexample theorems (`¬ ...`) prove that
       dropping any safety precondition (`XOR`/`ADD` at `k % w = 0`, arithmetic `sar`
       instead of logical `shr`, missing 32-bit input mask, missing 32-bit output mask,
       `rol` clobbering live flags, or overwriting an undropped Perceus pointer) breaks
       soundness.

  Structure:
    Part 1 — General-Width (`w > 0`) Masked Shift-Or Algebra & Bit-Exact Equivalence
    Part 2 — Exact Intel SDM x86-64 `rol` & BMI2 `rorx` (32-Bit & 64-Bit) Semantics
    Part 3 — Hybrid 16-GPR x86-64 + RFLAGS + Perceus Heap Model & Operational Semantics
    Part 4 — Inductive Perceus RC Conservation & Memory Safety Invariants
    Part 5 — Feature-Gated Fail-Closed Lowering Pass (`rol` / `rorx`) & Flag-Live Scheduling
    Part 6 — Single-Step, Basic-Block & Multi-Iteration Loop Observational Simulation
    Part 7 — Explicit Negative-Control Counterexample Theorems (`¬ ...`)
    Part 8 — Kernel-Checked Executable Boundary Witnesses (`decide`) & Axiom Audit

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/RotateIdiomRolRorxSound.lean
-/

namespace ZedVerify.RotateIdiomRolRorxSound

/-! ============================================================================
    Part 1: General-Width (`w > 0`) Masked Shift-Or Algebra & Bit-Exact Equivalence
    ============================================================================ -/

/-- Complementary masked shift count `(w - k % w) % w`.
    For `0 < k % w < w`, this equals `w - k % w`; for `k % w = 0`, this equals `0`. -/
def compShift (w k : Nat) : Nat :=
  (w - k % w) % w

/-- Masked left-rotate idiom using bitwise OR:
    `(x <<< (k % w)) ||| (x >>> ((w - k % w) % w))`. -/
def maskedRolOr {w : Nat} (x : BitVec w) (k : Nat) : BitVec w :=
  (x <<< (k % w)) ||| (x >>> compShift w k)

/-- Commuted masked left-rotate idiom using bitwise OR:
    `(x >>> ((w - k % w) % w)) ||| (x <<< (k % w))`. -/
def maskedRolOrComm {w : Nat} (x : BitVec w) (k : Nat) : BitVec w :=
  (x >>> compShift w k) ||| (x <<< (k % w))

/-- Masked left-rotate idiom using bitwise XOR:
    `(x <<< (k % w)) ^^^ (x >>> ((w - k % w) % w))`. -/
def maskedRolXor {w : Nat} (x : BitVec w) (k : Nat) : BitVec w :=
  (x <<< (k % w)) ^^^ (x >>> compShift w k)

/-- Masked left-rotate idiom using wrapping addition:
    `(x <<< (k % w)) + (x >>> ((w - k % w) % w))`. -/
def maskedRolAdd {w : Nat} (x : BitVec w) (k : Nat) : BitVec w :=
  (x <<< (k % w)) + (x >>> compShift w k)

/-- Masked right-rotate idiom using bitwise OR:
    `(x >>> (k % w)) ||| (x <<< ((w - k % w) % w))`. -/
def maskedRorOr {w : Nat} (x : BitVec w) (k : Nat) : BitVec w :=
  (x >>> (k % w)) ||| (x <<< compShift w k)

/-- Commuted masked right-rotate idiom using bitwise OR:
    `(x <<< ((w - k % w) % w)) ||| (x >>> (k % w))`. -/
def maskedRorOrComm {w : Nat} (x : BitVec w) (k : Nat) : BitVec w :=
  (x <<< compShift w k) ||| (x >>> (k % w))

/-- Masked right-rotate idiom using bitwise XOR:
    `(x >>> (k % w)) ^^^ (x <<< ((w - k % w) % w))`. -/
def maskedRorXor {w : Nat} (x : BitVec w) (k : Nat) : BitVec w :=
  (x >>> (k % w)) ^^^ (x <<< compShift w k)

/-- Masked right-rotate idiom using wrapping addition:
    `(x >>> (k % w)) + (x <<< ((w - k % w) % w))`. -/
def maskedRorAdd {w : Nat} (x : BitVec w) (k : Nat) : BitVec w :=
  (x >>> (k % w)) + (x <<< compShift w k)

/-- Unmasked-complement left-rotate idiom `(x <<< k) ||| (x >>> (w - k))`. -/
def unmaskedRolOr {w : Nat} (x : BitVec w) (k : Nat) : BitVec w :=
  (x <<< k) ||| (x >>> (w - k))

/-- Unmasked-complement right-rotate idiom `(x >>> k) ||| (x <<< (w - k))`. -/
def unmaskedRorOr {w : Nat} (x : BitVec w) (k : Nat) : BitVec w :=
  (x >>> k) ||| (x <<< (w - k))

/-- Misused arithmetic-right-shift (`sar`) left-rotate idiom (negative-control subject). -/
def arithRolOr {w : Nat} (x : BitVec w) (k : Nat) : BitVec w :=
  (x <<< (k % w)) ||| (x.sshiftRight (compShift w k))

/-- Misused arithmetic-right-shift (`sar`) right-rotate idiom (negative-control subject). -/
def arithRorOr {w : Nat} (x : BitVec w) (k : Nat) : BitVec w :=
  (x.sshiftRight (k % w)) ||| (x <<< compShift w k)

/-! ### Arithmetic Lemmas on `compShift` and Modular Indices -/

theorem compShift_lt {w k : Nat} (hw : 0 < w) : compShift w k < w := by
  unfold compShift
  exact Nat.mod_lt _ hw

theorem compShift_zero {w k : Nat} (h0 : k % w = 0) : compShift w k = 0 := by
  unfold compShift
  rw [h0, Nat.sub_zero, Nat.mod_self]

theorem compShift_eq_sub {w k : Nat} (hw : 0 < w) (hne : k % w ≠ 0) :
    compShift w k = w - k % w := by
  unfold compShift
  have hlt : k % w < w := Nat.mod_lt k hw
  have hsub : w - k % w < w := by omega
  exact Nat.mod_eq_of_lt hsub

theorem compShift_compShift {w k : Nat} (hw : 0 < w) :
    compShift w (compShift w k) = k % w := by
  by_cases h0 : k % w = 0
  · rw [compShift_zero h0, h0]
    unfold compShift
    simp [Nat.zero_mod, Nat.sub_zero, Nat.mod_self]
  · have h1 : compShift w k = w - k % w := compShift_eq_sub hw h0
    have hlt : k % w < w := Nat.mod_lt k hw
    have hsub_lt : w - k % w < w := by omega
    have hsub_ne : (w - k % w) % w ≠ 0 := by
      rw [Nat.mod_eq_of_lt hsub_lt]
      omega
    rw [h1, compShift_eq_sub hw hsub_ne, Nat.mod_eq_of_lt hsub_lt]
    omega

theorem compShift_mod_self {w k : Nat} : compShift w (k % w) = compShift w k := by
  unfold compShift
  rw [Nat.mod_mod]

theorem compShift_add_mod {w k : Nat} (hw : 0 < w) :
    (k % w + compShift w k) % w = 0 := by
  by_cases h0 : k % w = 0
  · rw [h0, compShift_zero h0, Nat.add_zero, Nat.zero_mod]
  · rw [compShift_eq_sub hw h0]
    have hlt : k % w < w := Nat.mod_lt k hw
    have hsum : k % w + (w - k % w) = w := by omega
    rw [hsum, Nat.mod_self]

/-! ### Bit-Level Helpers & Disjoint Support Lemmas -/

theorem getLsbD_ge_false {w i : Nat} (x : BitVec w) (hi : w ≤ i) :
    x.getLsbD i = false := by
  exact BitVec.getLsbD_of_ge x i hi

theorem shiftLeft_and_ushiftRight_zero {w s : Nat} (x : BitVec w)
    (hsw : s < w) :
    (x <<< s) &&& (x >>> (w - s)) = 0#w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_zero]
  by_cases his : i < s
  · simp [his]
  · have hge : w ≤ (w - s) + i := by omega
    rw [getLsbD_ge_false x hge]
    simp

theorem ushiftRight_and_shiftLeft_zero {w s : Nat} (x : BitVec w)
    (hsw : s < w) :
    (x >>> s) &&& (x <<< (w - s)) = 0#w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_zero]
  by_cases his : i < w - s
  · simp [his]
  · have hge : w ≤ s + i := by omega
    rw [getLsbD_ge_false x hge]
    simp

theorem xor_eq_or_of_and_eq_zero {w : Nat} (a b : BitVec w) (h : a &&& b = 0#w) :
    a ^^^ b = a ||| b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hbi : (a &&& b).getLsbD i = false := by
    rw [h]; simp
  rw [BitVec.getLsbD_and] at hbi
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_or]
  cases ha : a.getLsbD i <;> cases hb : b.getLsbD i <;> simp_all

/-! ### Main General-Width (`w > 0`, All `k : Nat`) Bit-Exact Equivalence Theorems -/

/-- Core theorem: For any width `w > 0` and ANY shift count `k : Nat`,
    `(x <<< (k % w)) ||| (x >>> ((w - k % w) % w)) = BitVec.rotateLeft x k`. -/
theorem maskedRolOr_eq_rotateLeft {w : Nat} (hw : 0 < w) (x : BitVec w) (k : Nat) :
    maskedRolOr x k = BitVec.rotateLeft x k := by
  unfold maskedRolOr
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_rotateLeft]
  by_cases h0 : k % w = 0
  · rw [h0, compShift_zero h0]
    have hnotlt : ¬ (i < 0) := Nat.not_lt_zero i
    simp [hi, hnotlt]
  · rw [compShift_eq_sub hw h0]
    have hkm : k % w < w := Nat.mod_lt k hw
    by_cases hik : i < k % w
    · simp only [hi, hik, decide_true, Bool.true_and, Bool.not_true, Bool.false_and,
        Bool.false_or, ite_true]
    · have hge : w ≤ (w - k % w) + i := by omega
      rw [getLsbD_ge_false x hge]
      simp [hi, hik]

/-- Commuted masked shift-or left-rotate equivalence for all `w > 0` and all `k : Nat`. -/
theorem maskedRolOrComm_eq_rotateLeft {w : Nat} (hw : 0 < w) (x : BitVec w) (k : Nat) :
    maskedRolOrComm x k = BitVec.rotateLeft x k := by
  unfold maskedRolOrComm
  rw [BitVec.or_comm]
  exact maskedRolOr_eq_rotateLeft hw x k

/-- Core theorem: For any width `w > 0` and ANY shift count `k : Nat`,
    `(x >>> (k % w)) ||| (x <<< ((w - k % w) % w)) = BitVec.rotateRight x k`. -/
theorem maskedRorOr_eq_rotateRight {w : Nat} (hw : 0 < w) (x : BitVec w) (k : Nat) :
    maskedRorOr x k = BitVec.rotateRight x k := by
  unfold maskedRorOr
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_rotateRight]
  by_cases h0 : k % w = 0
  · rw [h0, compShift_zero h0, Nat.sub_zero]
    simp [hi]
  · rw [compShift_eq_sub hw h0]
    have hkm : k % w < w := Nat.mod_lt k hw
    by_cases hik : i < w - k % w
    · simp [hi, hik]
    · have hge : w ≤ k % w + i := by omega
      rw [getLsbD_ge_false x hge]
      simp [hi, hik]

/-- Commuted masked shift-or right-rotate equivalence for all `w > 0` and all `k : Nat`. -/
theorem maskedRorOrComm_eq_rotateRight {w : Nat} (hw : 0 < w) (x : BitVec w) (k : Nat) :
    maskedRorOrComm x k = BitVec.rotateRight x k := by
  unfold maskedRorOrComm
  rw [BitVec.or_comm]
  exact maskedRorOr_eq_rotateRight hw x k

/-- Masked XOR left-rotate equivalence when `k % w ≠ 0`. -/
theorem maskedRolXor_eq_rotateLeft {w : Nat} (hw : 0 < w) (x : BitVec w) (k : Nat)
    (hne : k % w ≠ 0) :
    maskedRolXor x k = BitVec.rotateLeft x k := by
  unfold maskedRolXor
  rw [compShift_eq_sub hw hne]
  have hlt : k % w < w := Nat.mod_lt k hw
  have hdisj := shiftLeft_and_ushiftRight_zero x hlt
  rw [xor_eq_or_of_and_eq_zero _ _ hdisj, ← compShift_eq_sub hw hne]
  exact maskedRolOr_eq_rotateLeft hw x k

/-- Masked ADD left-rotate equivalence when `k % w ≠ 0`. -/
theorem maskedRolAdd_eq_rotateLeft {w : Nat} (hw : 0 < w) (x : BitVec w) (k : Nat)
    (hne : k % w ≠ 0) :
    maskedRolAdd x k = BitVec.rotateLeft x k := by
  unfold maskedRolAdd
  rw [compShift_eq_sub hw hne]
  have hlt : k % w < w := Nat.mod_lt k hw
  have hdisj := shiftLeft_and_ushiftRight_zero x hlt
  rw [BitVec.add_eq_or_of_and_eq_zero _ _ hdisj, ← compShift_eq_sub hw hne]
  exact maskedRolOr_eq_rotateLeft hw x k

/-- Masked XOR right-rotate equivalence when `k % w ≠ 0`. -/
theorem maskedRorXor_eq_rotateRight {w : Nat} (hw : 0 < w) (x : BitVec w) (k : Nat)
    (hne : k % w ≠ 0) :
    maskedRorXor x k = BitVec.rotateRight x k := by
  unfold maskedRorXor
  rw [compShift_eq_sub hw hne]
  have hlt : k % w < w := Nat.mod_lt k hw
  have hdisj := ushiftRight_and_shiftLeft_zero x hlt
  rw [xor_eq_or_of_and_eq_zero _ _ hdisj, ← compShift_eq_sub hw hne]
  exact maskedRorOr_eq_rotateRight hw x k

/-- Masked ADD right-rotate equivalence when `k % w ≠ 0`. -/
theorem maskedRorAdd_eq_rotateRight {w : Nat} (hw : 0 < w) (x : BitVec w) (k : Nat)
    (hne : k % w ≠ 0) :
    maskedRorAdd x k = BitVec.rotateRight x k := by
  unfold maskedRorAdd
  rw [compShift_eq_sub hw hne]
  have hlt : k % w < w := Nat.mod_lt k hw
  have hdisj := ushiftRight_and_shiftLeft_zero x hlt
  rw [BitVec.add_eq_or_of_and_eq_zero _ _ hdisj, ← compShift_eq_sub hw hne]
  exact maskedRorOr_eq_rotateRight hw x k

/-- Unmasked-complement `(x <<< k) ||| (x >>> (w - k))` equals `rotateLeft x k` for `k ≤ w`. -/
theorem unmaskedRolOr_eq_rotateLeft {w : Nat} (hw : 0 < w) (x : BitVec w) (k : Nat)
    (hkw : k ≤ w) :
    unmaskedRolOr x k = BitVec.rotateLeft x k := by
  unfold unmaskedRolOr
  by_cases h0 : k = 0
  · subst h0
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_rotateLeft]
    have hge : w ≤ w - 0 + i := by omega
    rw [getLsbD_ge_false x hge]
    simp [hi]
  · by_cases heq : k = w
    · subst heq
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      rw [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
        BitVec.getLsbD_rotateLeft]
      simp [hi, Nat.mod_self]
    · have hlt : k < w := by omega
      have hmod : k % w = k := Nat.mod_eq_of_lt hlt
      have hcomp : compShift w k = w - k := by
        rw [compShift_eq_sub hw (by omega), hmod]
      have h := maskedRolOr_eq_rotateLeft hw x k
      unfold maskedRolOr at h
      rw [hmod, hcomp] at h
      exact h

/-- Unmasked-complement `(x >>> k) ||| (x <<< (w - k))` equals `rotateRight x k` for `k ≤ w`. -/
theorem unmaskedRorOr_eq_rotateRight {w : Nat} (hw : 0 < w) (x : BitVec w) (k : Nat)
    (hkw : k ≤ w) :
    unmaskedRorOr x k = BitVec.rotateRight x k := by
  unfold unmaskedRorOr
  by_cases h0 : k = 0
  · subst h0
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_rotateRight]
    simp [hi]
  · by_cases heq : k = w
    · rw [heq]
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      rw [BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
        BitVec.getLsbD_rotateRight]
      have hge : w ≤ w + i := by omega
      rw [getLsbD_ge_false x hge]
      simp [hi, Nat.mod_self]
    · have hlt : k < w := by omega
      have hmod : k % w = k := Nat.mod_eq_of_lt hlt
      have hcomp : compShift w k = w - k := by
        rw [compShift_eq_sub hw (by omega), hmod]
      have h := maskedRorOr_eq_rotateRight hw x k
      unfold maskedRorOr at h
      rw [hmod, hcomp] at h
      exact h

/-! ### Exact Duality Between `rotateLeft` (`rol`) and `rotateRight` (`rorx`) -/

/-- Key `rol`-to-`rorx` duality theorem for all `w > 0` and all `k : Nat`:
    rotating left by `k` is bit-exact identical to rotating right by `compShift w k`. -/
theorem rotateLeft_eq_rotateRight_compShift {w : Nat} (hw : 0 < w) (x : BitVec w) (k : Nat) :
    BitVec.rotateLeft x k = BitVec.rotateRight x (compShift w k) := by
  rw [← maskedRolOr_eq_rotateLeft hw x k, ← maskedRorOr_eq_rotateRight hw x (compShift w k)]
  unfold maskedRolOr maskedRorOr
  rw [Nat.mod_eq_of_lt (compShift_lt hw), compShift_compShift hw, BitVec.or_comm]

/-- Symmetric `rorx`-to-`rol` duality theorem for all `w > 0` and all `k : Nat`. -/
theorem rotateRight_eq_rotateLeft_compShift {w : Nat} (hw : 0 < w) (x : BitVec w) (k : Nat) :
    BitVec.rotateRight x k = BitVec.rotateLeft x (compShift w k) := by
  rw [rotateLeft_eq_rotateRight_compShift hw x (compShift w k), compShift_compShift hw]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.getLsbD_rotateRight]

/-- Direct masked shift-or to `rotateRight` (`rorx`) equivalence for all `w > 0` and all `k`. -/
theorem maskedRolOr_eq_rotateRight_compShift {w : Nat} (hw : 0 < w) (x : BitVec w) (k : Nat) :
    maskedRolOr x k = BitVec.rotateRight x (compShift w k) := by
  rw [maskedRolOr_eq_rotateLeft hw x k, rotateLeft_eq_rotateRight_compShift hw x k]

/-- Modulo reduction of `rotateLeft` shift count. -/
theorem rotateLeft_mod_eq {w : Nat} (x : BitVec w) (k : Nat) :
    BitVec.rotateLeft x (k % w) = BitVec.rotateLeft x k := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.getLsbD_rotateLeft]

/-- Modulo reduction of `rotateRight` shift count. -/
theorem rotateRight_mod_eq {w : Nat} (x : BitVec w) (k : Nat) :
    BitVec.rotateRight x (k % w) = BitVec.rotateRight x k := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.getLsbD_rotateRight]

/-- Rotation by `0` is identity. -/
theorem rotateLeft_zero_eq {w : Nat} (x : BitVec w) :
    BitVec.rotateLeft x 0 = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [hi]

/-- Rotation right by `0` is identity. -/
theorem rotateRight_zero_eq {w : Nat} (x : BitVec w) :
    BitVec.rotateRight x 0 = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [hi]

/-- Cancellation: `rotateRight (rotateLeft x k) k = x`. -/
theorem rotateRight_rotateLeft_cancel {w : Nat} (hw : 0 < w) (x : BitVec w) (k : Nat) :
    BitVec.rotateRight (BitVec.rotateLeft x k) k = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_rotateRight]
  have hkm : k % w < w := Nat.mod_lt k hw
  by_cases h1 : i < w - k % w
  · simp only [h1, ite_true, BitVec.getLsbD_rotateLeft]
    have hnot : ¬ (k % w + i < k % w) := by omega
    have hlt : k % w + i < w := by omega
    have hsub : k % w + i - k % w = i := by omega
    simp [hnot, hlt, hsub]
  · simp only [h1, ite_false, hi, decide_true, Bool.true_and, BitVec.getLsbD_rotateLeft]
    have hlt : i - (w - k % w) < k % w := by omega
    have hadd : w - k % w + (i - (w - k % w)) = i := by omega
    simp [hlt, hadd]

/-- Cancellation: `rotateLeft (rotateRight x k) k = x`. -/
theorem rotateLeft_rotateRight_cancel {w : Nat} (hw : 0 < w) (x : BitVec w) (k : Nat) :
    BitVec.rotateLeft (BitVec.rotateRight x k) k = x := by
  rw [rotateRight_eq_rotateLeft_compShift hw x k]
  rw [rotateLeft_eq_rotateRight_compShift hw _ k]
  exact rotateRight_rotateLeft_cancel hw x (compShift w k)

/-- Composition of left rotations: `rotateLeft (rotateLeft x a) b = rotateLeft x (a + b)`. -/
theorem rotateLeft_compose {w : Nat} (hw : 0 < w) (x : BitVec w) (a b : Nat) :
    BitVec.rotateLeft (BitVec.rotateLeft x a) b = BitVec.rotateLeft x (a + b) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have ha : a % w < w := Nat.mod_lt a hw
  have hb : b % w < w := Nat.mod_lt b hw
  have hab : (a + b) % w = (a % w + b % w) % w := Nat.add_mod a b w
  rw [BitVec.getLsbD_rotateLeft, BitVec.getLsbD_rotateLeft]
  by_cases h1 : i < b % w
  · simp only [h1, ite_true, BitVec.getLsbD_rotateLeft]
    by_cases h2 : w - b % w + i < a % w
    · have hsum_ge : w ≤ a % w + b % w := by omega
      have hmod_ab : (a + b) % w = a % w + b % w - w := by
        rw [hab]
        have hlt2 : a % w + b % w - w < w := by omega
        have hrew : a % w + b % w = (a % w + b % w - w) + w := by omega
        calc (a % w + b % w) % w
            = ((a % w + b % w - w) + w) % w := by rw [← hrew]
          _ = (a % w + b % w - w) % w := Nat.add_mod_right _ _
          _ = a % w + b % w - w := Nat.mod_eq_of_lt hlt2
      have h3 : i < (a + b) % w := by omega
      have hidx : w - a % w + (w - b % w + i) = w - (a + b) % w + i := by omega
      simp [h2, h3, hidx]
    · by_cases hsum : a % w + b % w < w
      · have hmod_ab : (a + b) % w = a % w + b % w := by
          rw [hab, Nat.mod_eq_of_lt hsum]
        have h3 : i < (a + b) % w := by omega
        have hltw : w - b % w + i < w := by omega
        have hidx : w - b % w + i - a % w = w - (a + b) % w + i := by omega
        simp [h2, h3, hltw, hidx]
      · have hmod_ab : (a + b) % w = a % w + b % w - w := by
          rw [hab]
          have hlt2 : a % w + b % w - w < w := by omega
          have hrew : a % w + b % w = (a % w + b % w - w) + w := by omega
          calc (a % w + b % w) % w
              = ((a % w + b % w - w) + w) % w := by rw [← hrew]
            _ = (a % w + b % w - w) % w := Nat.add_mod_right _ _
            _ = a % w + b % w - w := Nat.mod_eq_of_lt hlt2
        have h3 : ¬ (i < (a + b) % w) := by omega
        have hltw : w - b % w + i < w := by omega
        have hidx : w - b % w + i - a % w = i - (a + b) % w := by omega
        simp [h2, h3, hltw, hi, hidx]
  · simp only [h1, ite_false, hi, decide_true, Bool.true_and, BitVec.getLsbD_rotateLeft]
    by_cases h2 : i - b % w < a % w
    · have hsum_lt : a % w + b % w < w ∨ w ≤ a % w + b % w := Nat.lt_or_ge _ _
      rcases hsum_lt with hsum | hsum
      · have hmod_ab : (a + b) % w = a % w + b % w := by
          rw [hab, Nat.mod_eq_of_lt hsum]
        have h3 : i < (a + b) % w := by omega
        have hidx : w - a % w + (i - b % w) = w - (a + b) % w + i := by omega
        simp [h2, h3, hidx]
      · have hmod_ab : (a + b) % w = a % w + b % w - w := by
          rw [hab]
          have hlt2 : a % w + b % w - w < w := by omega
          have hrew : a % w + b % w = (a % w + b % w - w) + w := by omega
          calc (a % w + b % w) % w
              = ((a % w + b % w - w) + w) % w := by rw [← hrew]
            _ = (a % w + b % w - w) % w := Nat.add_mod_right _ _
            _ = a % w + b % w - w := Nat.mod_eq_of_lt hlt2
        have h3 : ¬ (i < (a + b) % w) := by omega
        have hidx : w - a % w + (i - b % w) = i - (a + b) % w := by omega
        simp [h2, h3, hidx]
    · have hsum_lt : a % w + b % w < w := by omega
      have hmod_ab : (a + b) % w = a % w + b % w := by
        rw [hab, Nat.mod_eq_of_lt hsum_lt]
      have h3 : ¬ (i < (a + b) % w) := by omega
      have hltw : i - b % w < w := by omega
      have hidx : i - b % w - a % w = i - (a + b) % w := by omega
      simp [h2, h3, hltw, hidx]

/-- Arithmetic right shift agrees with logical right shift iff the sign bit (`msb`) is false. -/
theorem arithRolOr_eq_rotateLeft_of_msb_false {w : Nat} (hw : 0 < w) (x : BitVec w) (k : Nat)
    (hmsb : x.msb = false) :
    arithRolOr x k = BitVec.rotateLeft x k := by
  rw [← maskedRolOr_eq_rotateLeft hw x k]
  unfold arithRolOr maskedRolOr
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_or, BitVec.getLsbD_or, BitVec.getLsbD_sshiftRight,
    BitVec.getLsbD_ushiftRight]
  have hnotle : ¬ (w ≤ i) := by omega
  simp only [hnotle, decide_false, Bool.not_false, Bool.true_and]
  by_cases hlt : compShift w k + i < w
  · simp [hlt]
  · have hge : w ≤ compShift w k + i := by omega
    rw [getLsbD_ge_false x hge, hmsb]
    simp [hlt]

/-! ============================================================================
    Part 2: Exact Intel SDM x86-64 `rol` & BMI2 `rorx` (32-Bit & 64-Bit) Semantics
    ============================================================================ -/

/-- Supported x86-64 integer operand widths for rotate lowering. -/
inductive Width where
  | w32
  | w64
  deriving DecidableEq, Repr

/-- Bit width in bits (`32` or `64`). -/
def Width.bits : Width → Nat
  | .w32 => 32
  | .w64 => 64

/-- Shift-count hardware mask (`31 = 0x1F` for 32-bit, `63 = 0x3F` for 64-bit). -/
def Width.countMask : Width → Nat
  | .w32 => 31
  | .w64 => 63

theorem Width.bits_pos (w : Width) : 0 < w.bits := by
  cases w <;> decide

/-- Combiner operator recognized in source shift-or rotate idioms. -/
inductive CombineOp where
  | opOr
  | opOrComm
  | opXor
  | opAdd
  deriving DecidableEq, Repr

/-- Extract the low 32 bits of a 64-bit GPR. -/
def trunc32 (v : BitVec 64) : BitVec 32 :=
  BitVec.setWidth 32 v

/-- Zero-extend a 32-bit architectural result into a 64-bit GPR
    (exact x86-64 rule: writing a 32-bit GPR clears bits `63:32`). -/
def zeroExt32 (v : BitVec 32) : BitVec 64 :=
  BitVec.setWidth 64 v

/-- Low-32-bit mask `0x0000_0000_FFFF_FFFF` in a 64-bit GPR. -/
def mask32 : BitVec 64 := 0xFFFFFFFF#64

/-- Architectural 64-bit view of a masked 32-bit shift-combine idiom executed in 64-bit GPRs:
    inputs are masked with `0xFFFFFFFF`, left shift is masked with `0xFFFFFFFF`,
    and the two halves are combined via `opOr` / `opOrComm` / `opXor` / `opAdd` (masked to 32 bits). -/
def idiom32In64 (comb : CombineOp) (x : BitVec 64) (k : Nat) : BitVec 64 :=
  let lo := x &&& mask32
  let lhs := (lo <<< (k % 32)) &&& mask32
  let rhs := lo >>> compShift 32 k
  match comb with
  | .opOr     => lhs ||| rhs
  | .opOrComm => rhs ||| lhs
  | .opXor    => lhs ^^^ rhs
  | .opAdd    => (lhs + rhs) &&& mask32

/-- Architectural 64-bit view of a masked 64-bit shift-combine idiom executed in 64-bit GPRs. -/
def idiom64 (comb : CombineOp) (x : BitVec 64) (k : Nat) : BitVec 64 :=
  let lhs := x <<< (k % 64)
  let rhs := x >>> compShift 64 k
  match comb with
  | .opOr     => lhs ||| rhs
  | .opOrComm => rhs ||| lhs
  | .opXor    => lhs ^^^ rhs
  | .opAdd    => lhs + rhs

/-- Unified architectural 64-bit GPR result of a masked shift-combine idiom at width `w`. -/
def evalIdiomGpr (w : Width) (comb : CombineOp) (x : BitVec 64) (k : Nat) : BitVec 64 :=
  match w with
  | .w32 => idiom32In64 comb x k
  | .w64 => idiom64 comb x k

/-- Exact Intel SDM Vol. 2B x86-64 `rol r32, imm8/cl` result in a 64-bit GPR
    (count masked mod 32, 32-bit result zero-extended to 64 bits). -/
def x64Rol32 (x : BitVec 64) (k : Nat) : BitVec 64 :=
  zeroExt32 (BitVec.rotateLeft (trunc32 x) (k % 32))

/-- Exact Intel SDM Vol. 2B x86-64 `rol r64, imm8/cl` result in a 64-bit GPR
    (count masked mod 64). -/
def x64Rol64 (x : BitVec 64) (k : Nat) : BitVec 64 :=
  BitVec.rotateLeft x (k % 64)

/-- Unified x86-64 `rol` result at width `w`. -/
def x64Rol (w : Width) (x : BitVec 64) (k : Nat) : BitVec 64 :=
  match w with
  | .w32 => x64Rol32 x k
  | .w64 => x64Rol64 x k

/-- Exact Intel SDM Vol. 2B BMI2 `rorx r32, r32, imm8` result in a 64-bit GPR
    (count masked mod 32, 32-bit result zero-extended to 64 bits; RFLAGS untouched). -/
def x64Rorx32 (x : BitVec 64) (imm8 : Nat) : BitVec 64 :=
  zeroExt32 (BitVec.rotateRight (trunc32 x) (imm8 % 32))

/-- Exact Intel SDM Vol. 2B BMI2 `rorx r64, r64, imm8` result in a 64-bit GPR
    (count masked mod 64; RFLAGS untouched). -/
def x64Rorx64 (x : BitVec 64) (imm8 : Nat) : BitVec 64 :=
  BitVec.rotateRight x (imm8 % 64)

/-- Unified BMI2 `rorx` result at width `w`. -/
def x64Rorx (w : Width) (x : BitVec 64) (imm8 : Nat) : BitVec 64 :=
  match w with
  | .w32 => x64Rorx32 x imm8
  | .w64 => x64Rorx64 x imm8

/-- Exact `imm8` operand chosen when lowering left-rotate by `k` to BMI2 `rorx`:
    `compShift w.bits k = (w.bits - k % w.bits) % w.bits`. -/
def rorxImmForRol (w : Width) (k : Nat) : Nat :=
  compShift w.bits k

theorem rorxImmForRol_lt_256 (w : Width) (k : Nat) : rorxImmForRol w k < 256 := by
  unfold rorxImmForRol
  have h := compShift_lt (k := k) (Width.bits_pos w)
  cases w <;> simp [Width.bits] at h ⊢ <;> omega

theorem rorxImmForRol_mod_bits (w : Width) (k : Nat) :
    rorxImmForRol w k % w.bits = compShift w.bits k := by
  unfold rorxImmForRol
  exact Nat.mod_eq_of_lt (compShift_lt (Width.bits_pos w))

/-! ### Bit-Exact 32-Bit-in-64-Bit Bridge Lemmas -/

theorem getLsbD_mask32 (i : Nat) :
    mask32.getLsbD i = decide (i < 32) := by
  by_cases hi : i < 64
  · revert i
    decide
  · have hge : 64 ≤ i := by omega
    have hnot : ¬ (i < 32) := by omega
    rw [getLsbD_ge_false mask32 hge]
    simp [hnot]

theorem and_mask32_eq_zeroExt32_trunc32 (x : BitVec 64) :
    x &&& mask32 = zeroExt32 (trunc32 x) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, getLsbD_mask32]
  unfold zeroExt32 trunc32
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth]
  simp [hi, Bool.and_comm]

theorem zeroExt32_shiftLeft_eq (x : BitVec 64) (s : Nat) :
    ((x &&& mask32) <<< s) &&& mask32 = zeroExt32 ((trunc32 x) <<< s) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and,
    getLsbD_mask32, getLsbD_mask32]
  unfold zeroExt32 trunc32
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
  by_cases h32 : i < 32
  · by_cases hs : i < s
    · simp [hi, h32, hs]
    · have hsub : i - s < 32 := by omega
      simp [hi, h32, hs, hsub]
  · simp [hi, h32]

theorem zeroExt32_ushiftRight_eq (x : BitVec 64) (s : Nat) :
    (x &&& mask32) >>> s = zeroExt32 ((trunc32 x) >>> s) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_and, getLsbD_mask32]
  unfold zeroExt32 trunc32
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth]
  by_cases hsi : s + i < 32
  · simp [hi, hsi]
  · simp [hi, hsi]

theorem zeroExt32_or (a b : BitVec 32) :
    zeroExt32 a ||| zeroExt32 b = zeroExt32 (a ||| b) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  unfold zeroExt32
  simp [hi]

theorem zeroExt32_xor (a b : BitVec 32) :
    zeroExt32 a ^^^ zeroExt32 b = zeroExt32 (a ^^^ b) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  unfold zeroExt32
  simp [hi]

theorem zeroExt32_add_mask32 (a b : BitVec 32) :
    (zeroExt32 a + zeroExt32 b) &&& mask32 = zeroExt32 (a + b) := by
  rw [and_mask32_eq_zeroExt32_trunc32]
  congr 1
  unfold trunc32 zeroExt32
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add]
  have ha : a.toNat < 2 ^ 32 := a.isLt
  have hb : b.toNat < 2 ^ 32 := b.isLt
  have h1 : a.toNat % 2 ^ 64 = a.toNat := Nat.mod_eq_of_lt (by omega)
  have h2 : b.toNat % 2 ^ 64 = b.toNat := Nat.mod_eq_of_lt (by omega)
  rw [h1, h2]
  have hsum : a.toNat + b.toNat < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hsum]

/-- Upper 32 bits of any `zeroExt32` result are always zero. -/
theorem zeroExt32_upper_bits_zero (v : BitVec 32) (i : Nat) (hi : 32 ≤ i) :
    (zeroExt32 v).getLsbD i = false := by
  unfold zeroExt32
  rw [BitVec.getLsbD_setWidth]
  rw [getLsbD_ge_false v hi]
  simp

/-! ### Exact Equivalence: 32-Bit & 64-Bit Idioms vs `x64Rol` & `x64Rorx` -/

/-- Exact 32-bit `rol` vs BMI2 `rorx` equivalence for all `x : BitVec 64` and all `k : Nat`. -/
theorem x64Rol32_eq_x64Rorx32 (x : BitVec 64) (k : Nat) :
    x64Rol32 x k = x64Rorx32 x (rorxImmForRol .w32 k) := by
  unfold x64Rol32 x64Rorx32 rorxImmForRol Width.bits
  rw [rotateLeft_mod_eq, Nat.mod_eq_of_lt (compShift_lt (by decide : 0 < 32))]
  rw [rotateLeft_eq_rotateRight_compShift (by decide : 0 < 32)]

/-- Exact 64-bit `rol` vs BMI2 `rorx` equivalence for all `x : BitVec 64` and all `k : Nat`. -/
theorem x64Rol64_eq_x64Rorx64 (x : BitVec 64) (k : Nat) :
    x64Rol64 x k = x64Rorx64 x (rorxImmForRol .w64 k) := by
  unfold x64Rol64 x64Rorx64 rorxImmForRol Width.bits
  rw [rotateLeft_mod_eq, Nat.mod_eq_of_lt (compShift_lt (by decide : 0 < 64))]
  rw [rotateLeft_eq_rotateRight_compShift (by decide : 0 < 64)]

/-- Unified `x64Rol` vs BMI2 `x64Rorx` equivalence across both 32-bit and 64-bit widths. -/
theorem x64Rol_eq_x64Rorx (w : Width) (x : BitVec 64) (k : Nat) :
    x64Rol w x k = x64Rorx w x (rorxImmForRol w k) := by
  cases w with
  | w32 => exact x64Rol32_eq_x64Rorx32 x k
  | w64 => exact x64Rol64_eq_x64Rorx64 x k

/-- Guard predicate under which a `CombineOp` at width `w` and shift `k` is sound:
    `OR` and commuted `OR` are unconditionally sound for ALL `k : Nat` (including `k = 0`);
    `XOR` and `ADD` require `k % w.bits ≠ 0`. -/
def CombineOp.isSoundFor (w : Width) (k : Nat) : CombineOp → Bool
  | .opOr     => true
  | .opOrComm => true
  | .opXor    => decide (k % w.bits ≠ 0)
  | .opAdd    => decide (k % w.bits ≠ 0)

/-- 32-bit masked shift-combine idiom in 64-bit GPRs equals `x64Rol32` for all `x` and `k`
    satisfying `comb.isSoundFor .w32 k = true`. -/
theorem idiom32In64_eq_x64Rol32 (comb : CombineOp) (x : BitVec 64) (k : Nat)
    (hsound : comb.isSoundFor .w32 k = true) :
    idiom32In64 comb x k = x64Rol32 x k := by
  unfold idiom32In64 x64Rol32
  dsimp only
  rw [zeroExt32_shiftLeft_eq, zeroExt32_ushiftRight_eq, rotateLeft_mod_eq]
  cases comb with
  | opOr =>
    dsimp only
    rw [zeroExt32_or]
    congr 1
    exact maskedRolOr_eq_rotateLeft (by decide : 0 < 32) (trunc32 x) k
  | opOrComm =>
    dsimp only
    rw [zeroExt32_or]
    congr 1
    exact maskedRolOrComm_eq_rotateLeft (by decide : 0 < 32) (trunc32 x) k
  | opXor =>
    dsimp only
    have hne : k % 32 ≠ 0 := by
      simp [CombineOp.isSoundFor, Width.bits] at hsound
      exact of_decide_eq_true hsound
    rw [zeroExt32_xor]
    congr 1
    exact maskedRolXor_eq_rotateLeft (by decide : 0 < 32) (trunc32 x) k hne
  | opAdd =>
    dsimp only
    have hne : k % 32 ≠ 0 := by
      simp [CombineOp.isSoundFor, Width.bits] at hsound
      exact of_decide_eq_true hsound
    rw [zeroExt32_add_mask32]
    congr 1
    exact maskedRolAdd_eq_rotateLeft (by decide : 0 < 32) (trunc32 x) k hne

/-- 64-bit masked shift-combine idiom equals `x64Rol64` for all `x` and `k`
    satisfying `comb.isSoundFor .w64 k = true`. -/
theorem idiom64_eq_x64Rol64 (comb : CombineOp) (x : BitVec 64) (k : Nat)
    (hsound : comb.isSoundFor .w64 k = true) :
    idiom64 comb x k = x64Rol64 x k := by
  unfold idiom64 x64Rol64
  dsimp only
  rw [rotateLeft_mod_eq]
  cases comb with
  | opOr =>
    exact maskedRolOr_eq_rotateLeft (by decide : 0 < 64) x k
  | opOrComm =>
    exact maskedRolOrComm_eq_rotateLeft (by decide : 0 < 64) x k
  | opXor =>
    have hne : k % 64 ≠ 0 := by
      simp [CombineOp.isSoundFor, Width.bits] at hsound
      exact of_decide_eq_true hsound
    exact maskedRolXor_eq_rotateLeft (by decide : 0 < 64) x k hne
  | opAdd =>
    have hne : k % 64 ≠ 0 := by
      simp [CombineOp.isSoundFor, Width.bits] at hsound
      exact of_decide_eq_true hsound
    exact maskedRolAdd_eq_rotateLeft (by decide : 0 < 64) x k hne

/-- Unified bit-exact equivalence: `evalIdiomGpr w comb x k = x64Rol w x k`. -/
theorem evalIdiomGpr_eq_x64Rol (w : Width) (comb : CombineOp) (x : BitVec 64) (k : Nat)
    (hsound : comb.isSoundFor w k = true) :
    evalIdiomGpr w comb x k = x64Rol w x k := by
  cases w with
  | w32 => exact idiom32In64_eq_x64Rol32 comb x k hsound
  | w64 => exact idiom64_eq_x64Rol64 comb x k hsound

/-- Unified bit-exact equivalence: `evalIdiomGpr w comb x k = x64Rorx w x (rorxImmForRol w k)`. -/
theorem evalIdiomGpr_eq_x64Rorx (w : Width) (comb : CombineOp) (x : BitVec 64) (k : Nat)
    (hsound : comb.isSoundFor w k = true) :
    evalIdiomGpr w comb x k = x64Rorx w x (rorxImmForRol w k) := by
  rw [evalIdiomGpr_eq_x64Rol w comb x k hsound, x64Rol_eq_x64Rorx w x k]

/-- Exact 32-bit zero-extension invariant: `evalIdiomGpr .w32`, `x64Rol32`, and `x64Rorx32`
    all clear bits `63:32` of the 64-bit destination register. -/
theorem x64Rol32_upper32_zero (x : BitVec 64) (k i : Nat) (hi : 32 ≤ i) :
    (x64Rol32 x k).getLsbD i = false :=
  zeroExt32_upper_bits_zero _ i hi

theorem x64Rorx32_upper32_zero (x : BitVec 64) (imm8 i : Nat) (hi : 32 ≤ i) :
    (x64Rorx32 x imm8).getLsbD i = false :=
  zeroExt32_upper_bits_zero _ i hi

/-! ============================================================================
    Part 3: Hybrid 16-GPR x86-64 + RFLAGS + Perceus Heap Model & Semantics
    ============================================================================ -/

/-- Architectural x86-64 general-purpose register identifier (`RAX`..`R15`). -/
abbrev Reg := Fin 16

/-- Perceus heap object address (0-indexed into the Perceus heap store). -/
abbrev Addr := Nat

/-- Tagged machine register value: either an unboxed 64-bit word or a Perceus heap pointer. -/
inductive MVal where
  | bits (v : BitVec 64)
  | ptr (a : Addr)
  deriving DecidableEq, Repr

/-- Returns `true` iff the register value is an unboxed scalar (zero RC ownership). -/
def MVal.isScalar : MVal → Bool
  | .bits _ => true
  | .ptr _  => false

/-- Extracts raw 64-bit payload from a scalar register value (defaults to `0` on pointers). -/
def MVal.asBits : MVal → BitVec 64
  | .bits v => v
  | .ptr _  => 0#64

/-- Reference-count contribution of a single register value toward heap address `a`. -/
def MVal.ptrWeight (a : Addr) : MVal → Nat
  | .bits _ => 0
  | .ptr b  => if b = a then 1 else 0

/-- 16-register x86-64 general-purpose register file. -/
abbrev RegFile := Reg → MVal

/-- Functional single-register update. -/
def RegFile.set (rf : RegFile) (r : Reg) (v : MVal) : RegFile :=
  fun r' => if r' = r then v else rf r'

theorem RegFile.set_eq (rf : RegFile) (r : Reg) (v : MVal) :
    (rf.set r v) r = v := by
  simp [RegFile.set]

theorem RegFile.set_ne (rf : RegFile) (r r' : Reg) (v : MVal) (h : r' ≠ r) :
    (rf.set r v) r' = rf r' := by
  simp [RegFile.set, h]

/-- Canonical list of all 16 x86-64 GPRs (duplicate-free, exhaustive). -/
def allRegs : List Reg := List.finRange 16

/-- Sum of `ptrWeight a` over a list of registers. -/
def refsInList (rs : List Reg) (rf : RegFile) (a : Addr) : Nat :=
  match rs with
  | []      => 0
  | r :: tl => (rf r).ptrWeight a + refsInList tl rf a

/-- Total number of live references to heap address `a` across all 16 GPRs. -/
def refsInRegs (rf : RegFile) (a : Addr) : Nat :=
  refsInList allRegs rf a

/-- Architectural x86-64 RFLAGS subset relevant to shifts, rotates, and conditional moves. -/
structure RFlags where
  cf : Bool
  of : Bool
  zf : Bool
  sf : Bool
  pf : Bool
  deriving DecidableEq, Repr

/-- Default cleared RFLAGS state. -/
def RFlags.zero : RFlags :=
  { cf := false, of := false, zf := false, sf := false, pf := false }

/-- Flag liveness mask tracking which RFLAGS bits are observed downstream. -/
structure FlagLive where
  cfLive : Bool
  ofLive : Bool
  zfLive : Bool
  sfLive : Bool
  pfLive : Bool
  deriving DecidableEq, Repr

/-- All RFLAGS dead (e.g., overwritten before next read). -/
def FlagLive.allDead : FlagLive :=
  { cfLive := false, ofLive := false, zfLive := false, sfLive := false, pfLive := false }

/-- All RFLAGS live (e.g., immediately before a conditional branch or `cmov`/`adc`). -/
def FlagLive.allLive : FlagLive :=
  { cfLive := true, ofLive := true, zfLive := true, sfLive := true, pfLive := true }

/-- Returns `true` iff no RFLAGS bit is live. -/
def FlagLive.noneLive (fl : FlagLive) : Bool :=
  !fl.cfLive && !fl.ofLive && !fl.zfLive && !fl.sfLive && !fl.pfLive

/-- Observational equality of two `RFlags` states restricted to live flags in `fl`. -/
def RFlags.eqOn (fl : FlagLive) (f1 f2 : RFlags) : Prop :=
  (fl.cfLive = true → f1.cf = f2.cf) ∧
  (fl.ofLive = true → f1.of = f2.of) ∧
  (fl.zfLive = true → f1.zf = f2.zf) ∧
  (fl.sfLive = true → f1.sf = f2.sf) ∧
  (fl.pfLive = true → f1.pf = f2.pf)

theorem RFlags.eqOn_refl (fl : FlagLive) (f : RFlags) : RFlags.eqOn fl f f :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

theorem RFlags.eqOn_of_noneLive {fl : FlagLive} (h : fl.noneLive = true) (f1 f2 : RFlags) :
    RFlags.eqOn fl f1 f2 := by
  cases fl with
  | mk cf of zf sf pf =>
    simp [FlagLive.noneLive] at h
    rcases h with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
    simp [RFlags.eqOn, h1, h2, h3, h4, h5]

/-- Target CPU ISA feature flags (BMI2 enables non-destructive flag-preserving `rorx`). -/
structure CpuFeatures where
  hasBmi2 : Bool
  deriving DecidableEq, Repr

/-- Perceus reference-counted heap object with exact RC lifecycle accounting. -/
structure HeapObj where
  rc      : Nat
  payload : BitVec 64
  live    : Bool
  dups    : Nat
  drops   : Nat
  deriving DecidableEq, Repr

/-- Freshly allocated Perceus object (`rc = 1`, `dups = 0`, `drops = 0`, `live = true`). -/
def HeapObj.fresh (payload : BitVec 64) : HeapObj :=
  { rc := 1, payload := payload, live := true, dups := 0, drops := 0 }

/-- Perceus per-object well-formedness invariant:
    exact RC conservation `rc + drops = 1 + dups` and liveness `live = true ↔ rc > 0`. -/
def HeapObj.wf (obj : HeapObj) : Prop :=
  obj.rc + obj.drops = 1 + obj.dups ∧ (obj.live = true ↔ obj.rc > 0)

/-- Increment reference count on a live Perceus object (`dup`). -/
def HeapObj.incRc (obj : HeapObj) : HeapObj :=
  { obj with rc := obj.rc + 1, live := true, dups := obj.dups + 1 }

/-- Decrement reference count on a live Perceus object (`drop`). -/
def HeapObj.decRc (obj : HeapObj) : HeapObj :=
  { obj with rc := obj.rc - 1, live := decide (obj.rc - 1 > 0), drops := obj.drops + 1 }

theorem HeapObj.fresh_wf (payload : BitVec 64) : (HeapObj.fresh payload).wf := by
  simp [HeapObj.fresh, HeapObj.wf]

theorem HeapObj.incRc_wf {obj : HeapObj} (hwf : obj.wf) : obj.incRc.wf := by
  rcases hwf with ⟨hbal, _⟩
  constructor
  · simp [HeapObj.incRc]; omega
  · simp [HeapObj.incRc]

theorem HeapObj.decRc_wf {obj : HeapObj} (hwf : obj.wf) (hpos : obj.rc > 0) :
    obj.decRc.wf := by
  rcases hwf with ⟨hbal, _⟩
  constructor
  · simp [HeapObj.decRc]; omega
  · simp [HeapObj.decRc]

/-- Linear Perceus heap store. -/
abbrev Heap := List HeapObj

/-- Complete hybrid x86-64 + Perceus machine state. -/
structure MachState where
  regs  : RegFile
  flags : RFlags
  heap  : Heap

/-- Even parity of the low 8 bits of a 64-bit value (x86-64 `PF`). -/
def parity8 (v : BitVec 64) : Bool :=
  !(v.getLsbD 0 ^^ v.getLsbD 1 ^^ v.getLsbD 2 ^^ v.getLsbD 3 ^^
    v.getLsbD 4 ^^ v.getLsbD 5 ^^ v.getLsbD 6 ^^ v.getLsbD 7)

/-- RFLAGS produced by a shift-combine idiom (`or`/`xor`/`add` clears `CF`/`OF` and sets
    `ZF`, `SF`, `PF` from the result). -/
def idiomFlags (w : Width) (res : BitVec 64) : RFlags :=
  { cf := false
    of := false
    zf := res == 0#64
    sf := res.getLsbD (w.bits - 1)
    pf := parity8 res }

/-- Exact Intel SDM Vol. 2B RFLAGS update for `rol r32/r64, imm8/cl`:
    - `k % w = 0`: no flags modified.
    - `k % w ≠ 0`: `CF := bit 0 of result`, `OF := msb(result) ^^ CF`, `ZF/SF/PF` preserved. -/
def rolFlags (w : Width) (k : Nat) (res : BitVec 64) (old : RFlags) : RFlags :=
  if k % w.bits = 0 then old
  else
    let newCf := res.getLsbD 0
    { old with
      cf := newCf
      of := res.getLsbD (w.bits - 1) ^^ newCf }

/-- RFLAGS update for `cmp r1, r2` (sets `ZF := (a == b)`, `CF := a.toNat < b.toNat`, etc.). -/
def cmpEqFlags (a b : BitVec 64) : RFlags :=
  let diff := a - b
  { cf := decide (a.toNat < b.toNat)
    of := false
    zf := a == b
    sf := diff.getLsbD 63
    pf := parity8 diff }

/-- LowZIR / x86-64 instruction set with Perceus RC ops, shift-or idioms, `rol`, BMI2 `rorx`,
    and flag-dependent `cmpEq`/`cmovZ`. -/
inductive X64Instr where
  | movScalar (dst src : Reg)
  | dupPtr (dst src : Reg)
  | dropPtr (r : Reg)
  | shiftOrRotIdiom (w : Width) (comb : CombineOp) (dst src scratch : Reg) (k : Nat)
  | rolImm (w : Width) (dst : Reg) (k : Nat)
  | rorxImm (w : Width) (dst src : Reg) (imm8 : Nat)
  | cmpEq (r1 r2 : Reg)
  | cmovZ (dst src : Reg)
  deriving DecidableEq, Repr

/-- Type- and RC-safety precondition ensuring scalar ops never clobber an undropped Perceus
    pointer and Perceus `dup`/`drop` ops reference live heap addresses. -/
def InstrSafe (s : MachState) : X64Instr → Prop
  | .movScalar dst src =>
      (s.regs dst).isScalar = true ∧ (s.regs src).isScalar = true
  | .dupPtr dst src =>
      (s.regs dst).isScalar = true ∧
      ∃ a, s.regs src = .ptr a ∧ a < s.heap.length
  | .dropPtr r =>
      ∃ a, s.regs r = .ptr a ∧ a < s.heap.length
  | .shiftOrRotIdiom _ _ dst src scratch _ =>
      (s.regs dst).isScalar = true ∧
      (s.regs src).isScalar = true ∧
      (s.regs scratch).isScalar = true
  | .rolImm _ dst _ =>
      (s.regs dst).isScalar = true
  | .rorxImm _ dst src _ =>
      (s.regs dst).isScalar = true ∧ (s.regs src).isScalar = true
  | .cmpEq r1 r2 =>
      (s.regs r1).isScalar = true ∧ (s.regs r2).isScalar = true
  | .cmovZ dst src =>
      (s.regs dst).isScalar = true ∧ (s.regs src).isScalar = true

/-- Deterministic single-step operational semantics of `X64Instr`.
    Note: `rorxImm` executes on BMI2 CPUs (`feat.hasBmi2 = true`) and preserves `s.flags`
    unmodified; if invoked without BMI2, it fails closed as a no-op trap state. -/
def stepInstr (feat : CpuFeatures) (s : MachState) : X64Instr → MachState
  | .movScalar dst src =>
      { s with regs := s.regs.set dst (.bits (s.regs src).asBits) }
  | .dupPtr dst src =>
      match s.regs src with
      | .ptr a =>
        match s.heap[a]? with
        | some obj =>
          { s with
            regs := s.regs.set dst (.ptr a)
            heap := s.heap.set a obj.incRc }
        | none => s
      | .bits _ => s
  | .dropPtr r =>
      match s.regs r with
      | .ptr a =>
        match s.heap[a]? with
        | some obj =>
          { s with
            regs := s.regs.set r (.bits 0#64)
            heap := s.heap.set a obj.decRc }
        | none => s
      | .bits _ => s
  | .shiftOrRotIdiom w comb dst src scratch k =>
      let x := (s.regs src).asBits
      let rhsVal :=
        match w with
        | .w32 => (x &&& mask32) >>> compShift 32 k
        | .w64 => x >>> compShift 64 k
      let res := evalIdiomGpr w comb x k
      let regs1 := s.regs.set scratch (.bits rhsVal)
      let regs2 := regs1.set dst (.bits res)
      { s with
        regs := regs2
        flags := idiomFlags w res }
  | .rolImm w dst k =>
      let res := x64Rol w (s.regs dst).asBits k
      { s with
        regs := s.regs.set dst (.bits res)
        flags := rolFlags w k res s.flags }
  | .rorxImm w dst src imm8 =>
      if feat.hasBmi2 then
        let res := x64Rorx w (s.regs src).asBits imm8
        { s with regs := s.regs.set dst (.bits res) }
      else
        s
  | .cmpEq r1 r2 =>
      { s with flags := cmpEqFlags (s.regs r1).asBits (s.regs r2).asBits }
  | .cmovZ dst src =>
      if s.flags.zf then
        { s with regs := s.regs.set dst (.bits (s.regs src).asBits) }
      else
        s

/-- Multi-step deterministic execution of an instruction list. -/
def execProg (feat : CpuFeatures) (s : MachState) : List X64Instr → MachState
  | []      => s
  | i :: is => execProg feat (stepInstr feat s i) is

/-- Inductive small-step operational semantics relation. -/
inductive Step (feat : CpuFeatures) : MachState → X64Instr → MachState → Prop where
  | mk (s : MachState) (i : X64Instr) :
      Step feat s i (stepInstr feat s i)

/-- Inductive multi-step operational semantics relation (reflexive-transitive over `List X64Instr`). -/
inductive Exec (feat : CpuFeatures) : MachState → List X64Instr → MachState → Prop where
  | nil (s : MachState) :
      Exec feat s [] s
  | cons {s1 s2 s3 : MachState} {i : X64Instr} {is : List X64Instr} :
      Step feat s1 i s2 → Exec feat s2 is s3 → Exec feat s1 (i :: is) s3

theorem exec_iff_execProg (feat : CpuFeatures) (s s' : MachState) (prog : List X64Instr) :
    Exec feat s prog s' ↔ execProg feat s prog = s' := by
  constructor
  · intro h
    induction h with
    | nil _ => rfl
    | cons hstep _ ih =>
      cases hstep
      exact ih
  · intro h
    induction prog generalizing s with
    | nil =>
      simp [execProg] at h
      subst h
      exact .nil s
    | cons i is ih =>
      simp [execProg] at h
      exact .cons (.mk s i) (ih (stepInstr feat s i) h)

theorem execProg_append (feat : CpuFeatures) (s : MachState) (p1 p2 : List X64Instr) :
    execProg feat s (p1 ++ p2) = execProg feat (execProg feat s p1) p2 := by
  induction p1 generalizing s with
  | nil => rfl
  | cons i is ih => exact ih (stepInstr feat s i)

theorem Exec.append {feat : CpuFeatures} {s1 s2 s3 : MachState} {p1 p2 : List X64Instr}
    (h1 : Exec feat s1 p1 s2) (h2 : Exec feat s2 p2 s3) :
    Exec feat s1 (p1 ++ p2) s3 := by
  rw [exec_iff_execProg] at h1 h2 ⊢
  rw [execProg_append, h1, h2]

/-- Safety predicate lifted across a program execution trace. -/
def ProgSafe (feat : CpuFeatures) (s : MachState) : List X64Instr → Prop
  | []      => True
  | i :: is => InstrSafe s i ∧ ProgSafe feat (stepInstr feat s i) is

/-! ============================================================================
    Part 4: Inductive Perceus RC Conservation & Memory Safety Invariants
    ============================================================================ -/

/-- Every object in the Perceus heap satisfies `HeapObj.wf`. -/
def HeapWf (h : Heap) : Prop :=
  ∀ a (ha : a < h.length), (h[a]'ha).wf

/-- No register holds a dangling or dead heap pointer. -/
def NoDangling (s : MachState) : Prop :=
  ∀ r a, s.regs r = .ptr a → ∃ (ha : a < s.heap.length), (s.heap[a]'ha).live = true

/-- Exact global Perceus reference conservation: for every heap address `a`,
    the number of registers pointing to `a` equals `heap[a].rc`. -/
def RcBalanced (s : MachState) : Prop :=
  ∀ a (ha : a < s.heap.length), refsInRegs s.regs a = (s.heap[a]'ha).rc

/-- Complete machine memory-safety and Perceus RC invariant. -/
def MachInv (s : MachState) : Prop :=
  HeapWf s.heap ∧ NoDangling s ∧ RcBalanced s

/-! ### `refsInList` / `refsInRegs` Algebraic Update Lemmas -/

theorem refsInList_set_not_mem {rs : List Reg} {rf : RegFile} {r : Reg} {v : MVal} {a : Addr}
    (hnot : r ∉ rs) :
    refsInList rs (rf.set r v) a = refsInList rs rf a := by
  induction rs with
  | nil => rfl
  | cons hd tl ih =>
    have hne : hd ≠ r := fun heq => hnot (by simp [heq])
    have hnot_tl : r ∉ tl := fun hmem => hnot (by simp [hmem])
    simp only [refsInList, RegFile.set_ne rf r hd v hne, ih hnot_tl]

theorem refsInList_set_mem_nodup {rs : List Reg} {rf : RegFile} {r : Reg} {v : MVal} {a : Addr}
    (hnd : rs.Nodup) (hmem : r ∈ rs) :
    refsInList rs (rf.set r v) a + (rf r).ptrWeight a =
      refsInList rs rf a + v.ptrWeight a := by
  induction rs with
  | nil => cases hmem
  | cons hd tl ih =>
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨hnot_hd, hnd_tl⟩
    simp only [List.mem_cons] at hmem
    rcases hmem with rfl | hmem_tl
    · simp only [refsInList, RegFile.set_eq]
      rw [refsInList_set_not_mem hnot_hd]
      omega
    · have hne : hd ≠ r := fun heq => hnot_hd (heq ▸ hmem_tl)
      simp only [refsInList, RegFile.set_ne rf r hd v hne]
      have hrec := ih hnd_tl hmem_tl
      omega

theorem allRegs_nodup : allRegs.Nodup :=
  List.nodup_finRange 16

theorem allRegs_mem (r : Reg) : r ∈ allRegs :=
  List.mem_finRange r

theorem refsInRegs_set_balance (rf : RegFile) (r : Reg) (v : MVal) (a : Addr) :
    refsInRegs (rf.set r v) a + (rf r).ptrWeight a =
      refsInRegs rf a + v.ptrWeight a :=
  refsInList_set_mem_nodup allRegs_nodup (allRegs_mem r)

theorem MVal.ptrWeight_eq_zero_of_isScalar {v : MVal} (hs : v.isScalar = true) (a : Addr) :
    v.ptrWeight a = 0 := by
  cases v with
  | bits _ => rfl
  | ptr _ => simp [MVal.isScalar] at hs

theorem refsInRegs_set_scalar_over_scalar {rf : RegFile} {r : Reg} {v : BitVec 64}
    (hs : (rf r).isScalar = true) (a : Addr) :
    refsInRegs (rf.set r (.bits v)) a = refsInRegs rf a := by
  have h := refsInRegs_set_balance rf r (.bits v) a
  have h0 := MVal.ptrWeight_eq_zero_of_isScalar hs a
  rw [h0] at h
  simp only [MVal.ptrWeight, Nat.add_zero] at h
  exact h

theorem refsInRegs_set_ptr_over_scalar {rf : RegFile} {r : Reg} {b : Addr}
    (hs : (rf r).isScalar = true) (a : Addr) :
    refsInRegs (rf.set r (.ptr b)) a =
      if b = a then refsInRegs rf a + 1 else refsInRegs rf a := by
  have h := refsInRegs_set_balance rf r (.ptr b) a
  have h0 := MVal.ptrWeight_eq_zero_of_isScalar hs a
  rw [h0, Nat.add_zero] at h
  simp only [MVal.ptrWeight] at h
  by_cases hba : b = a <;> simp only [hba, ite_true, ite_false] at h ⊢ <;> omega

theorem refsInRegs_set_scalar_over_ptr {rf : RegFile} {r : Reg} {b : Addr} {v : BitVec 64}
    (hp : rf r = .ptr b) (a : Addr) :
    refsInRegs (rf.set r (.bits v)) a + (if b = a then 1 else 0) = refsInRegs rf a := by
  have h := refsInRegs_set_balance rf r (.bits v) a
  rw [hp] at h
  simp only [MVal.ptrWeight, Nat.add_zero] at h
  exact h

theorem refsInRegs_pos_of_ptr {rf : RegFile} {r : Reg} {a : Addr} (hp : rf r = .ptr a) :
    0 < refsInRegs rf a := by
  have h := refsInRegs_set_scalar_over_ptr (v := 0#64) hp a
  simp only [ite_true] at h
  omega

/-- Generic lemma: updating a scalar register with a scalar value (leaving `heap` unchanged)
    preserves `MachInv`. -/
theorem machInv_set_scalar {s : MachState} {r : Reg} {v : BitVec 64} {fl : RFlags}
    (hinv : MachInv s) (hs : (s.regs r).isScalar = true) :
    MachInv { regs := s.regs.set r (.bits v), flags := fl, heap := s.heap } := by
  rcases hinv with ⟨hwf, hnd, hrc⟩
  refine ⟨hwf, ?_, ?_⟩
  · intro r' a hptr
    dsimp only at hptr
    by_cases heq : r' = r
    · subst heq; simp [RegFile.set] at hptr
    · rw [RegFile.set_ne s.regs r r' (.bits v) heq] at hptr
      exact hnd r' a hptr
  · intro a ha
    dsimp only
    rw [refsInRegs_set_scalar_over_scalar hs a]
    exact hrc a ha

/-! ### Single-Step & Multi-Step Preservation of `MachInv` -/

/-- Every type-safe `X64Instr` preserves `MachInv` (`HeapWf ∧ NoDangling ∧ RcBalanced`). -/
theorem stepInstr_preserves_machInv (feat : CpuFeatures) (s : MachState) (i : X64Instr)
    (hinv : MachInv s) (hsafe : InstrSafe s i) :
    MachInv (stepInstr feat s i) := by
  cases i with
  | movScalar dst src =>
    exact machInv_set_scalar hinv hsafe.1
  | dupPtr dst src =>
    rcases hsafe with ⟨hdst_sc, a, hsrc_ptr, ha_lt⟩
    rcases hinv with ⟨hwf, hnd, hrc⟩
    have hget : s.heap[a]? = some (s.heap[a]'ha_lt) := List.getElem?_eq_getElem ha_lt
    simp only [stepInstr, hsrc_ptr, hget]
    refine ⟨?_, ?_, ?_⟩
    · intro b hb
      have hb_len : b < s.heap.length := by simpa [List.length_set] using hb
      by_cases hba : b = a
      · subst hba
        rw [List.getElem_set_self]
        exact HeapObj.incRc_wf (hwf b hb_len)
      · rw [List.getElem_set_ne (Ne.symm hba)]
        exact hwf b hb_len
    · intro r' b hptr
      dsimp only at hptr
      by_cases hrd : r' = dst
      · subst hrd
        rw [RegFile.set_eq] at hptr
        cases hptr
        refine ⟨by simpa [List.length_set] using ha_lt, ?_⟩
        rw [List.getElem_set_self]
        rfl
      · rw [RegFile.set_ne s.regs dst r' (.ptr a) hrd] at hptr
        rcases hnd r' b hptr with ⟨hb_lt, hlive⟩
        refine ⟨by simpa [List.length_set] using hb_lt, ?_⟩
        by_cases hba : b = a
        · subst hba
          rw [List.getElem_set_self]
          rfl
        · rw [List.getElem_set_ne (Ne.symm hba)]
          exact hlive
    · intro b hb
      dsimp only
      have hb_len : b < s.heap.length := by simpa [List.length_set] using hb
      rw [refsInRegs_set_ptr_over_scalar hdst_sc b]
      by_cases hab : a = b
      · subst hab
        simp only [ite_true]
        rw [List.getElem_set_self]
        simp only [HeapObj.incRc]
        rw [hrc a ha_lt]
      · simp only [hab, ite_false]
        rw [List.getElem_set_ne hab]
        exact hrc b hb_len
  | dropPtr r =>
    rcases hsafe with ⟨a, hr_ptr, ha_lt⟩
    rcases hinv with ⟨hwf, hnd, hrc⟩
    have hget : s.heap[a]? = some (s.heap[a]'ha_lt) := List.getElem?_eq_getElem ha_lt
    simp only [stepInstr, hr_ptr, hget]
    have hrc_pos : (s.heap[a]'ha_lt).rc > 0 := by
      have hpos := refsInRegs_pos_of_ptr hr_ptr
      rw [hrc a ha_lt] at hpos
      exact hpos
    refine ⟨?_, ?_, ?_⟩
    · intro b hb
      have hb_len : b < s.heap.length := by simpa [List.length_set] using hb
      by_cases hba : b = a
      · subst hba
        rw [List.getElem_set_self]
        exact HeapObj.decRc_wf (hwf b hb_len) hrc_pos
      · rw [List.getElem_set_ne (Ne.symm hba)]
        exact hwf b hb_len
    · intro r' b hptr
      dsimp only at hptr
      by_cases hrr : r' = r
      · subst hrr
        rw [RegFile.set_eq] at hptr
        cases hptr
      · rw [RegFile.set_ne s.regs r r' (.bits 0#64) hrr] at hptr
        rcases hnd r' b hptr with ⟨hb_lt, hlive⟩
        refine ⟨by simpa [List.length_set] using hb_lt, ?_⟩
        by_cases hba : b = a
        · subst hba
          rw [List.getElem_set_self]
          have hpos_after : 0 < refsInRegs (s.regs.set r (.bits 0#64)) b :=
            refsInRegs_pos_of_ptr (by rw [RegFile.set_ne s.regs r r' _ hrr]; exact hptr)
          have hbal := refsInRegs_set_scalar_over_ptr (v := 0#64) hr_ptr b
          simp only [ite_true] at hbal
          rw [hrc b ha_lt] at hbal
          simp only [HeapObj.decRc]
          exact decide_eq_true (by omega)
        · rw [List.getElem_set_ne (Ne.symm hba)]
          exact hlive
    · intro b hb
      dsimp only
      have hb_len : b < s.heap.length := by simpa [List.length_set] using hb
      have hbal := refsInRegs_set_scalar_over_ptr (v := 0#64) hr_ptr b
      by_cases hab : a = b
      · subst hab
        simp only [ite_true] at hbal
        rw [List.getElem_set_self]
        simp only [HeapObj.decRc]
        rw [hrc a ha_lt] at hbal
        omega
      · simp only [hab, ite_false, Nat.add_zero] at hbal
        rw [List.getElem_set_ne hab, hbal]
        exact hrc b hb_len
  | shiftOrRotIdiom w comb dst src scratch k =>
    rcases hsafe with ⟨hdst_sc, _, hscr_sc⟩
    dsimp only [stepInstr]
    let x := (s.regs src).asBits
    let rhsVal : BitVec 64 :=
      match w with
      | .w32 => (x &&& mask32) >>> compShift 32 k
      | .w64 => x >>> compShift 64 k
    have h1 : MachInv { regs := s.regs.set scratch (.bits rhsVal), flags := s.flags, heap := s.heap } :=
      machInv_set_scalar hinv hscr_sc
    have hdst_sc1 : ((s.regs.set scratch (.bits rhsVal)) dst).isScalar = true := by
      by_cases hds : dst = scratch
      · subst hds; simp [RegFile.set, MVal.isScalar]
      · rw [RegFile.set_ne _ _ _ _ hds]; exact hdst_sc
    exact machInv_set_scalar h1 hdst_sc1
  | rolImm w dst k =>
    exact machInv_set_scalar hinv hsafe
  | rorxImm w dst src imm8 =>
    simp only [stepInstr]
    split
    · exact machInv_set_scalar hinv hsafe.1
    · exact hinv
  | cmpEq r1 r2 =>
    rcases hinv with ⟨hwf, hnd, hrc⟩
    exact ⟨hwf, hnd, hrc⟩
  | cmovZ dst src =>
    simp only [stepInstr]
    split
    · exact machInv_set_scalar hinv hsafe.1
    · exact hinv

/-- Inductive multi-step preservation of `MachInv` across any safe program execution. -/
theorem exec_preserves_machInv {feat : CpuFeatures} {s s' : MachState} {prog : List X64Instr}
    (hexec : Exec feat s prog s') (hinv : MachInv s) (hsafe : ProgSafe feat s prog) :
    MachInv s' := by
  induction hexec with
  | nil _ => exact hinv
  | cons hstep _ ih =>
    cases hstep
    exact ih (stepInstr_preserves_machInv feat _ _ hinv hsafe.1) hsafe.2

/-- Pure scalar / rotate / flag instructions never mutate the Perceus heap. -/
theorem stepInstr_heap_unchanged_of_scalar (feat : CpuFeatures) (s : MachState) :
    (∀ dst src, (stepInstr feat s (.movScalar dst src)).heap = s.heap) ∧
    (∀ w comb dst src scratch k,
      (stepInstr feat s (.shiftOrRotIdiom w comb dst src scratch k)).heap = s.heap) ∧
    (∀ w dst k, (stepInstr feat s (.rolImm w dst k)).heap = s.heap) ∧
    (∀ w dst src imm8, (stepInstr feat s (.rorxImm w dst src imm8)).heap = s.heap) ∧
    (∀ r1 r2, (stepInstr feat s (.cmpEq r1 r2)).heap = s.heap) ∧
    (∀ dst src, (stepInstr feat s (.cmovZ dst src)).heap = s.heap) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro dst src; rfl
  · intro w comb dst src scratch k; rfl
  · intro w dst k; rfl
  · intro w dst src imm8; simp only [stepInstr]; split <;> rfl
  · intro r1 r2; rfl
  · intro dst src; simp only [stepInstr]; split <;> rfl

/-! ============================================================================
    Part 5: Feature-Gated Fail-Closed Lowering Pass & BMI2 Flag-Live Scheduling
    ============================================================================ -/

/-- Lowering configuration capturing CPU ISA features, downstream flag liveness,
    and dead-scratch register metadata from liveness analysis. -/
structure LowerCfg where
  feat        : CpuFeatures
  flagsLive   : FlagLive
  scratchDead : Reg → Bool

/-- Fail-closed eligibility guard for lowering a `shiftOrRotIdiom` into `rol` / `rorx`:
    1. Combiner is sound for `(w, k)` (`OR` always; `XOR`/`ADD` require `k % w ≠ 0`).
    2. `scratch` is distinct from both `dst` and `src`.
    3. `scratch` is dead after the idiom (`scratchDead scratch = true`).
    4. RFLAGS are dead after the idiom (`flagsLive.noneLive = true`). -/
def canLowerIdiom (cfg : LowerCfg) (w : Width) (comb : CombineOp)
    (dst src scratch : Reg) (k : Nat) : Bool :=
  comb.isSoundFor w k &&
  decide (dst ≠ scratch) &&
  decide (src ≠ scratch) &&
  cfg.scratchDead scratch &&
  cfg.flagsLive.noneLive

/-- Feature-gated fail-closed single-instruction lowering:
    - When `canLowerIdiom` holds and `hasBmi2 = true`: emits single 3-operand BMI2 `rorx`.
    - When `canLowerIdiom` holds and `hasBmi2 = false`:
        - if `dst = src`: emits single 2-operand `rol`.
        - if `dst ≠ src`: emits `movScalar dst src; rolImm w dst (k % w.bits)`.
    - Otherwise: fails closed and preserves `[i]` verbatim. -/
def lowerInstr (cfg : LowerCfg) (i : X64Instr) : List X64Instr :=
  match i with
  | .shiftOrRotIdiom w comb dst src scratch k =>
      if canLowerIdiom cfg w comb dst src scratch k then
        if cfg.feat.hasBmi2 then
          [.rorxImm w dst src (rorxImmForRol w k)]
        else if dst == src then
          [.rolImm w dst (k % w.bits)]
        else
          [.movScalar dst src, .rolImm w dst (k % w.bits)]
      else
        [i]
  | other => [other]

/-- Lift `lowerInstr` across a basic block of instructions. -/
def lowerBlock (cfg : LowerCfg) (prog : List X64Instr) : List X64Instr :=
  prog.flatMap (lowerInstr cfg)

theorem lowerBlock_nil (cfg : LowerCfg) : lowerBlock cfg [] = [] := rfl

theorem lowerBlock_cons (cfg : LowerCfg) (i : X64Instr) (is : List X64Instr) :
    lowerBlock cfg (i :: is) = lowerInstr cfg i ++ lowerBlock cfg is := rfl

theorem lowerBlock_append (cfg : LowerCfg) (p1 p2 : List X64Instr) :
    lowerBlock cfg (p1 ++ p2) = lowerBlock cfg p1 ++ lowerBlock cfg p2 := by
  simp [lowerBlock, List.flatMap_append]

/-- BMI2 `rorx` preserves ALL RFLAGS unconditionally (even when `hasBmi2 = false`). -/
theorem rorxImm_preserves_flags (feat : CpuFeatures) (s : MachState)
    (w : Width) (dst src : Reg) (imm8 : Nat) :
    (stepInstr feat s (.rorxImm w dst src imm8)).flags = s.flags := by
  simp only [stepInstr]
  split <;> rfl

/-- BMI2 Flag-Live Scheduling Soundness:
    On BMI2 CPUs (`feat.hasBmi2 = true`), a `rorx` instruction can be freely scheduled
    between `cmpEq a b` and `cmovZ out alt` without corrupting `ZF` or any other flag,
    provided `dst` does not alias `a` or `b`. -/
theorem bmi2_rorx_commutes_with_cmp_cmovZ (feat : CpuFeatures) (hbmi : feat.hasBmi2 = true)
    (s : MachState) (w : Width) (dst src a b out alt : Reg) (imm8 : Nat)
    (hda : dst ≠ a) (hdb : dst ≠ b) :
    execProg feat s [.cmpEq a b, .rorxImm w dst src imm8, .cmovZ out alt] =
    execProg feat s [.rorxImm w dst src imm8, .cmpEq a b, .cmovZ out alt] := by
  simp only [execProg, stepInstr, hbmi, ite_true]
  rw [RegFile.set_ne s.regs dst a _ (Ne.symm hda)]
  rw [RegFile.set_ne s.regs dst b _ (Ne.symm hdb)]

/-! ============================================================================
    Part 6: Single-Step, Basic-Block & Multi-Iteration Loop Simulation
    ============================================================================ -/

/-- Observational equivalence between source and lowered machine states:
    - Live registers are bit-identical (`MVal` equality, including pointers & scalars).
    - Live RFLAGS match according to `fl`.
    - Perceus heaps are completely identical (`rc`, `dups`, `drops`, `live`, `payload`). -/
def ObsEq (liveReg : Reg → Bool) (fl : FlagLive) (s1 s2 : MachState) : Prop :=
  (∀ r, liveReg r = true → s1.regs r = s2.regs r) ∧
  RFlags.eqOn fl s1.flags s2.flags ∧
  s1.heap = s2.heap

theorem ObsEq.refl (liveReg : Reg → Bool) (fl : FlagLive) (s : MachState) :
    ObsEq liveReg fl s s :=
  ⟨fun _ _ => rfl, RFlags.eqOn_refl fl s.flags, rfl⟩

theorem ObsEq.symm {liveReg : Reg → Bool} {fl : FlagLive} {s1 s2 : MachState}
    (h : ObsEq liveReg fl s1 s2) : ObsEq liveReg fl s2 s1 := by
  rcases h with ⟨hr, ⟨hcf, hof, hzf, hsf, hpf⟩, hh⟩
  exact ⟨fun r hl => (hr r hl).symm,
    ⟨fun h => (hcf h).symm, fun h => (hof h).symm, fun h => (hzf h).symm,
     fun h => (hsf h).symm, fun h => (hpf h).symm⟩,
    hh.symm⟩

theorem ObsEq.trans {liveReg : Reg → Bool} {fl : FlagLive} {s1 s2 s3 : MachState}
    (h12 : ObsEq liveReg fl s1 s2) (h23 : ObsEq liveReg fl s2 s3) :
    ObsEq liveReg fl s1 s3 := by
  rcases h12 with ⟨hr12, ⟨hcf1, hof1, hzf1, hsf1, hpf1⟩, hh12⟩
  rcases h23 with ⟨hr23, ⟨hcf2, hof2, hzf2, hsf2, hpf2⟩, hh23⟩
  exact ⟨fun r hl => (hr12 r hl).trans (hr23 r hl),
    ⟨fun h => (hcf1 h).trans (hcf2 h), fun h => (hof1 h).trans (hof2 h),
     fun h => (hzf1 h).trans (hzf2 h), fun h => (hsf1 h).trans (hsf2 h),
     fun h => (hpf1 h).trans (hpf2 h)⟩,
    hh12.trans hh23⟩

/-- Instruction read-liveness discipline: every register read by `i` is live in `liveReg`,
    and flag-reading `cmovZ` requires `fl.zfLive = true`. -/
def ReadsLive (liveReg : Reg → Bool) (fl : FlagLive) : X64Instr → Prop
  | .movScalar _ src             => liveReg src = true
  | .dupPtr _ src                => liveReg src = true
  | .dropPtr r                   => liveReg r = true
  | .shiftOrRotIdiom _ _ _ src _ _ => liveReg src = true
  | .rolImm _ dst _              => liveReg dst = true
  | .rorxImm _ _ src _           => liveReg src = true
  | .cmpEq r1 r2                 => liveReg r1 = true ∧ liveReg r2 = true
  | .cmovZ _ src                 => liveReg src = true ∧ fl.zfLive = true

/-- Consistency between `cfg.scratchDead` and `liveReg`: any dead scratch register
    is not observed as live. -/
def DeadScratchDisjoint (cfg : LowerCfg) (liveReg : Reg → Bool) : Prop :=
  ∀ r, cfg.scratchDead r = true → liveReg r = false

/-- Helper: stepping any instruction `i` verbatim on two observationally equivalent states
    preserves `ObsEq`. -/
theorem stepInstr_preserves_obsEq (feat : CpuFeatures) (liveReg : Reg → Bool) (fl : FlagLive)
    {s1 s2 : MachState} (hobs : ObsEq liveReg fl s1 s2) (i : X64Instr)
    (hread : ReadsLive liveReg fl i) :
    ObsEq liveReg fl (stepInstr feat s1 i) (stepInstr feat s2 i) := by
  rcases hobs with ⟨hreg, hfl, hheap⟩
  cases i with
  | movScalar dst src =>
    have hs := hreg src hread
    refine ⟨?_, hfl, hheap⟩
    intro r hl
    dsimp only [stepInstr]
    by_cases hrd : r = dst
    · subst hrd; simp [RegFile.set, hs]
    · simp [RegFile.set_ne, hrd, hreg r hl]
  | dupPtr dst src =>
    have hs := hreg src hread
    simp only [stepInstr, hs, hheap]
    cases hsrc : s2.regs src with
    | bits _ => exact ⟨hreg, hfl, hheap⟩
    | ptr a =>
      dsimp only
      cases hget : s2.heap[a]? with
      | none => exact ⟨hreg, hfl, hheap⟩
      | some obj =>
        refine ⟨?_, hfl, rfl⟩
        intro r hl
        by_cases hrd : r = dst
        · subst hrd; simp [RegFile.set]
        · simp [RegFile.set_ne, hrd, hreg r hl]
  | dropPtr r0 =>
    have hs := hreg r0 hread
    simp only [stepInstr, hs, hheap]
    cases hr0 : s2.regs r0 with
    | bits _ => exact ⟨hreg, hfl, hheap⟩
    | ptr a =>
      dsimp only
      cases hget : s2.heap[a]? with
      | none => exact ⟨hreg, hfl, hheap⟩
      | some obj =>
        refine ⟨?_, hfl, rfl⟩
        intro r hl
        by_cases hrr : r = r0
        · subst hrr; simp [RegFile.set]
        · simp [RegFile.set_ne, hrr, hreg r hl]
  | shiftOrRotIdiom w comb dst src scratch k =>
    have hs := hreg src hread
    refine ⟨?_, ?_, hheap⟩
    · intro r hl
      dsimp only [stepInstr]
      by_cases hrd : r = dst
      · subst hrd; simp [RegFile.set, hs]
      · by_cases hrs : r = scratch
        · subst hrs; simp [hrd, RegFile.set, hs]
        · simp [RegFile.set_ne, hrd, hrs, hreg r hl]
    · simp only [stepInstr, hs]
      exact RFlags.eqOn_refl fl _
  | rolImm w dst k =>
    have hs := hreg dst hread
    refine ⟨?_, ?_, hheap⟩
    · intro r hl
      dsimp only [stepInstr]
      by_cases hrd : r = dst
      · subst hrd; simp [RegFile.set, hs]
      · simp [RegFile.set_ne, hrd, hreg r hl]
    · simp only [stepInstr, hs, rolFlags]
      split
      · exact hfl
      · rcases hfl with ⟨_, _, hzf, hsf, hpf⟩
        exact ⟨fun _ => rfl, fun _ => rfl, hzf, hsf, hpf⟩
  | rorxImm w dst src imm8 =>
    have hs := hreg src hread
    simp only [stepInstr]
    split
    · refine ⟨?_, hfl, hheap⟩
      intro r hl
      by_cases hrd : r = dst
      · subst hrd; simp [RegFile.set, hs]
      · simp [RegFile.set_ne, hrd, hreg r hl]
    · exact ⟨hreg, hfl, hheap⟩
  | cmpEq r1 r2 =>
    have h1 := hreg r1 hread.1
    have h2 := hreg r2 hread.2
    refine ⟨hreg, ?_, hheap⟩
    simp only [stepInstr, h1, h2]
    exact RFlags.eqOn_refl fl _
  | cmovZ dst src =>
    have hs := hreg src hread.1
    have hzf : s1.flags.zf = s2.flags.zf := hfl.2.2.1 hread.2
    simp only [stepInstr, hzf]
    split
    · refine ⟨?_, hfl, hheap⟩
      intro r hl
      by_cases hrd : r = dst
      · subst hrd; simp [RegFile.set, hs]
      · simp [RegFile.set_ne, hrd, hreg r hl]
    · exact ⟨hreg, hfl, hheap⟩

/-- Single-instruction lowering soundness theorem:
    For every instruction `i`, lowering via `lowerInstr cfg i` produces a sequence
    that is observationally equivalent (`ObsEq`) to `stepInstr cfg.feat s1 i`,
    produces the exact same Perceus heap, and preserves `ProgSafe`. -/
theorem lowerInstr_sound (cfg : LowerCfg) (liveReg : Reg → Bool)
    (hdisj : DeadScratchDisjoint cfg liveReg)
    {s1 s2 : MachState} (hobs : ObsEq liveReg cfg.flagsLive s1 s2)
    (i : X64Instr) (hread : ReadsLive liveReg cfg.flagsLive i)
    (hsafe2 : InstrSafe s2 i) :
    ObsEq liveReg cfg.flagsLive (stepInstr cfg.feat s1 i)
      (execProg cfg.feat s2 (lowerInstr cfg i)) ∧
    ProgSafe cfg.feat s2 (lowerInstr cfg i) := by
  cases i with
  | shiftOrRotIdiom w comb dst src scratch k =>
    unfold lowerInstr
    by_cases hcan : canLowerIdiom cfg w comb dst src scratch k = true
    · simp only [hcan, ite_true]
      -- Unpack all 5 conjuncts of `canLowerIdiom`
      unfold canLowerIdiom at hcan
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcan
      rcases hcan with ⟨⟨⟨⟨hsound, _hdst_scr⟩, _hsrc_scr⟩, hscr_dead⟩, hfl_none⟩
      have hscr_not_live : liveReg scratch = false := hdisj scratch hscr_dead
      have hsrc_eq : s1.regs src = s2.regs src := hobs.1 src hread
      have hbit_rol : evalIdiomGpr w comb (s1.regs src).asBits k =
          x64Rol w (s2.regs src).asBits k := by
        rw [hsrc_eq]
        exact evalIdiomGpr_eq_x64Rol w comb (s2.regs src).asBits k hsound
      have hbit_rorx : evalIdiomGpr w comb (s1.regs src).asBits k =
          x64Rorx w (s2.regs src).asBits (rorxImmForRol w k) := by
        rw [hsrc_eq]
        exact evalIdiomGpr_eq_x64Rorx w comb (s2.regs src).asBits k hsound
      cases hbmi : cfg.feat.hasBmi2 with
      | true =>
        -- Case 1: BMI2 `rorx` 3-operand lowering
        simp only [hbmi, ite_true, execProg, stepInstr]
        refine ⟨⟨?_, RFlags.eqOn_of_noneLive hfl_none _ _, hobs.2.2⟩, ⟨⟨hsafe2.1, hsafe2.2.1⟩, trivial⟩⟩
        intro r hl
        dsimp only
        by_cases hrd : r = dst
        · subst hrd
          simp only [RegFile.set_eq, hbit_rorx]
        · have hrs : r ≠ scratch := by
            intro heq; subst heq; rw [hscr_not_live] at hl; cases hl
          rw [RegFile.set_ne _ dst r _ hrd, RegFile.set_ne _ scratch r _ hrs]
          rw [RegFile.set_ne _ dst r _ hrd]
          exact hobs.1 r hl
      | false =>
        -- Case 2: Legacy x86-64 without BMI2
        cases hds : (dst == src) with
        | true =>
          -- Subcase 2a: `dst = src` -> single `rolImm w dst (k % w.bits)`
          have hdseq : dst = src := eq_of_beq hds
          simp only [Bool.false_eq_true, ite_false, ite_true, execProg, stepInstr]
          have hmod_rol : x64Rol w (s2.regs dst).asBits (k % w.bits) =
              x64Rol w (s2.regs src).asBits k := by
            rw [hdseq]
            cases w <;> simp [x64Rol, x64Rol32, x64Rol64, Width.bits]
          refine ⟨⟨?_, RFlags.eqOn_of_noneLive hfl_none _ _, hobs.2.2⟩, ⟨hsafe2.1, trivial⟩⟩
          intro r hl
          dsimp only
          by_cases hrd : r = dst
          · subst hrd
            simp only [RegFile.set_eq, hbit_rol, hmod_rol]
          · have hrs : r ≠ scratch := by
              intro heq; subst heq; rw [hscr_not_live] at hl; cases hl
            rw [RegFile.set_ne _ dst r _ hrd, RegFile.set_ne _ scratch r _ hrs]
            rw [RegFile.set_ne _ dst r _ hrd]
            exact hobs.1 r hl
        | false =>
          -- Subcase 2b: `dst ≠ src` -> `movScalar dst src; rolImm w dst (k % w.bits)`
          simp only [Bool.false_eq_true, ite_false, execProg, stepInstr]
          have hmod_rol : x64Rol w (s2.regs src).asBits (k % w.bits) =
              x64Rol w (s2.regs src).asBits k := by
            cases w <;> simp [x64Rol, x64Rol32, x64Rol64, Width.bits]
          refine ⟨⟨?_, RFlags.eqOn_of_noneLive hfl_none _ _, hobs.2.2⟩, ?_⟩
          · intro r hl
            dsimp only
            by_cases hrd : r = dst
            · subst hrd
              simp only [RegFile.set_eq]
              exact congrArg MVal.bits (hbit_rol.trans hmod_rol.symm)
            · have hrs : r ≠ scratch := by
                intro heq; subst heq; rw [hscr_not_live] at hl; cases hl
              rw [RegFile.set_ne _ dst r _ hrd, RegFile.set_ne _ scratch r _ hrs]
              rw [RegFile.set_ne _ dst r _ hrd, RegFile.set_ne _ dst r _ hrd]
              exact hobs.1 r hl
          · refine ⟨⟨hsafe2.1, hsafe2.2.1⟩, ?_, trivial⟩
            simp [InstrSafe, stepInstr, RegFile.set_eq, MVal.isScalar]
    · -- Fail-closed passthrough
      have hcanf : canLowerIdiom cfg w comb dst src scratch k = false :=
        Bool.eq_false_iff.mpr hcan
      simp only [hcanf, Bool.false_eq_true, ite_false, execProg]
      exact ⟨stepInstr_preserves_obsEq cfg.feat liveReg cfg.flagsLive hobs _ hread,
             ⟨hsafe2, trivial⟩⟩
  | movScalar dst src =>
    simp only [lowerInstr, execProg]
    exact ⟨stepInstr_preserves_obsEq cfg.feat liveReg cfg.flagsLive hobs _ hread,
           ⟨hsafe2, trivial⟩⟩
  | dupPtr dst src =>
    simp only [lowerInstr, execProg]
    exact ⟨stepInstr_preserves_obsEq cfg.feat liveReg cfg.flagsLive hobs _ hread,
           ⟨hsafe2, trivial⟩⟩
  | dropPtr r =>
    simp only [lowerInstr, execProg]
    exact ⟨stepInstr_preserves_obsEq cfg.feat liveReg cfg.flagsLive hobs _ hread,
           ⟨hsafe2, trivial⟩⟩
  | rolImm w dst k =>
    simp only [lowerInstr, execProg]
    exact ⟨stepInstr_preserves_obsEq cfg.feat liveReg cfg.flagsLive hobs _ hread,
           ⟨hsafe2, trivial⟩⟩
  | rorxImm w dst src imm8 =>
    simp only [lowerInstr, execProg]
    exact ⟨stepInstr_preserves_obsEq cfg.feat liveReg cfg.flagsLive hobs _ hread,
           ⟨hsafe2, trivial⟩⟩
  | cmpEq r1 r2 =>
    simp only [lowerInstr, execProg]
    exact ⟨stepInstr_preserves_obsEq cfg.feat liveReg cfg.flagsLive hobs _ hread,
           ⟨hsafe2, trivial⟩⟩
  | cmovZ dst src =>
    simp only [lowerInstr, execProg]
    exact ⟨stepInstr_preserves_obsEq cfg.feat liveReg cfg.flagsLive hobs _ hread,
           ⟨hsafe2, trivial⟩⟩

/-- Program-level liveness discipline: every instruction in `prog` obeys `ReadsLive`. -/
def ProgReadsLive (liveReg : Reg → Bool) (fl : FlagLive) : List X64Instr → Prop
  | []      => True
  | i :: is => ReadsLive liveReg fl i ∧ ProgReadsLive liveReg fl is

/-- Program-level scalar-target discipline: every instruction in `prog` is safe on any state
    whose live/scratch registers satisfy the scalar/pointer typing of `s1`.
    Specifically, we track `ProgSafeMirror` so lowered states inherit safety at each step. -/
def InstrWritesLive (liveReg : Reg → Bool) : X64Instr → Prop
  | .movScalar dst _               => liveReg dst = true
  | .dupPtr dst _                  => liveReg dst = true
  | .dropPtr r                     => liveReg r = true
  | .shiftOrRotIdiom _ _ dst _ _ _ => liveReg dst = true
  | .rolImm _ dst _                => liveReg dst = true
  | .rorxImm _ dst _ _             => liveReg dst = true
  | .cmpEq _ _                     => True
  | .cmovZ dst _                   => liveReg dst = true

/-- Helper: if `ObsEq liveReg fl s1 s2`, `InstrSafe s1 i`, `ReadsLive liveReg fl i`,
    `InstrWritesLive liveReg i`, and every dead scratch register in `s2` holds a scalar,
    then `InstrSafe s2 i`. -/
def DeadScratchScalar (cfg : LowerCfg) (s : MachState) : Prop :=
  ∀ r, cfg.scratchDead r = true → (s.regs r).isScalar = true

theorem deadScratchScalar_stepInstr_lower (cfg : LowerCfg) (liveReg : Reg → Bool)
    (hdisj : DeadScratchDisjoint cfg liveReg)
    (s : MachState) (i : X64Instr) (hw : InstrWritesLive liveReg i)
    (hds : DeadScratchScalar cfg s) :
    DeadScratchScalar cfg (execProg cfg.feat s (lowerInstr cfg i)) := by
  intro r hr_dead
  have hr_not_live : liveReg r = false := hdisj r hr_dead
  cases i with
  | movScalar dst src =>
    have hne : r ≠ dst := fun heq => by subst heq; rw [hw] at hr_not_live; cases hr_not_live
    simp only [lowerInstr, execProg, stepInstr, RegFile.set_ne _ dst r _ hne]
    exact hds r hr_dead
  | dupPtr dst src =>
    have hne : r ≠ dst := fun heq => by subst heq; rw [hw] at hr_not_live; cases hr_not_live
    simp only [lowerInstr, execProg, stepInstr]
    cases hsrc : s.regs src with
    | bits _ => exact hds r hr_dead
    | ptr a =>
      dsimp only
      cases hget : s.heap[a]? with
      | none => exact hds r hr_dead
      | some _ =>
        dsimp only
        rw [RegFile.set_ne _ dst r _ hne]
        exact hds r hr_dead
  | dropPtr r0 =>
    have hne : r ≠ r0 := fun heq => by subst heq; rw [hw] at hr_not_live; cases hr_not_live
    simp only [lowerInstr, execProg, stepInstr]
    cases hr0 : s.regs r0 with
    | bits _ => exact hds r hr_dead
    | ptr a =>
      dsimp only
      cases hget : s.heap[a]? with
      | none => exact hds r hr_dead
      | some _ =>
        dsimp only
        rw [RegFile.set_ne _ r0 r _ hne]
        exact hds r hr_dead
  | shiftOrRotIdiom w comb dst src scratch k =>
    have hne : r ≠ dst := fun heq => by subst heq; rw [hw] at hr_not_live; cases hr_not_live
    dsimp only [lowerInstr]
    cases canLowerIdiom cfg w comb dst src scratch k with
    | true =>
      cases hbmi : cfg.feat.hasBmi2 with
      | true =>
        simp only [hbmi, ite_true, execProg, stepInstr, RegFile.set_ne _ dst r _ hne]
        exact hds r hr_dead
      | false =>
        cases (dst == src) with
        | true =>
          simp only [Bool.false_eq_true, ite_false, ite_true, execProg, stepInstr,
            RegFile.set_ne _ dst r _ hne]
          exact hds r hr_dead
        | false =>
          simp only [Bool.false_eq_true, ite_false, ite_true, execProg, stepInstr,
            RegFile.set_ne _ dst r _ hne]
          exact hds r hr_dead
    | false =>
      simp only [Bool.false_eq_true, ite_false, execProg, stepInstr]
      rw [RegFile.set_ne _ dst r _ hne]
      by_cases hrs : r = scratch
      · subst hrs; simp [RegFile.set_eq, MVal.isScalar]
      · rw [RegFile.set_ne _ scratch r _ hrs]; exact hds r hr_dead
  | rolImm w dst k =>
    have hne : r ≠ dst := fun heq => by subst heq; rw [hw] at hr_not_live; cases hr_not_live
    simp only [lowerInstr, execProg, stepInstr, RegFile.set_ne _ dst r _ hne]
    exact hds r hr_dead
  | rorxImm w dst src imm8 =>
    have hne : r ≠ dst := fun heq => by subst heq; rw [hw] at hr_not_live; cases hr_not_live
    simp only [lowerInstr, execProg, stepInstr]
    split
    · dsimp only; rw [RegFile.set_ne _ dst r _ hne]; exact hds r hr_dead
    · exact hds r hr_dead
  | cmpEq r1 r2 =>
    exact hds r hr_dead
  | cmovZ dst src =>
    have hne : r ≠ dst := fun heq => by subst heq; rw [hw] at hr_not_live; cases hr_not_live
    simp only [lowerInstr, execProg, stepInstr]
    split
    · dsimp only; rw [RegFile.set_ne _ dst r _ hne]; exact hds r hr_dead
    · exact hds r hr_dead

/-- Transfer `InstrSafe` from source state `s1` to lowered state `s2` when `ObsEq` holds
    and dead scratch registers hold scalars. -/
theorem instrSafe_transfer (cfg : LowerCfg) (liveReg : Reg → Bool)
    {s1 s2 : MachState} (hobs : ObsEq liveReg cfg.flagsLive s1 s2)
    (hds2 : DeadScratchScalar cfg s2)
    (i : X64Instr) (hread : ReadsLive liveReg cfg.flagsLive i)
    (hwrite : InstrWritesLive liveReg i) (hsafe1 : InstrSafe s1 i)
    (hscr_ok : ∀ w comb dst src scratch k,
      i = .shiftOrRotIdiom w comb dst src scratch k →
      cfg.scratchDead scratch = true ∨ liveReg scratch = true) :
    InstrSafe s2 i := by
  cases i with
  | movScalar dst src =>
    rw [InstrSafe, ← hobs.1 dst hwrite, ← hobs.1 src hread]
    exact hsafe1
  | dupPtr dst src =>
    rcases hsafe1 with ⟨hdst, a, hsrc, halt⟩
    refine ⟨?_, a, ?_, ?_⟩
    · rw [← hobs.1 dst hwrite]; exact hdst
    · rw [← hobs.1 src hread]; exact hsrc
    · rw [← hobs.2.2]; exact halt
  | dropPtr r =>
    rcases hsafe1 with ⟨a, hr, halt⟩
    refine ⟨a, ?_, ?_⟩
    · rw [← hobs.1 r hread]; exact hr
    · rw [← hobs.2.2]; exact halt
  | shiftOrRotIdiom w comb dst src scratch k =>
    rcases hsafe1 with ⟨hdst, hsrc, hscr⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [← hobs.1 dst hwrite]; exact hdst
    · rw [← hobs.1 src hread]; exact hsrc
    · rcases hscr_ok w comb dst src scratch k rfl with hdead | hlive
      · exact hds2 scratch hdead
      · rw [← hobs.1 scratch hlive]; exact hscr
  | rolImm w dst k =>
    rw [InstrSafe, ← hobs.1 dst hwrite]; exact hsafe1
  | rorxImm w dst src imm8 =>
    rw [InstrSafe, ← hobs.1 dst hwrite, ← hobs.1 src hread]; exact hsafe1
  | cmpEq r1 r2 =>
    rw [InstrSafe, ← hobs.1 r1 hread.1, ← hobs.1 r2 hread.2]; exact hsafe1
  | cmovZ dst src =>
    rw [InstrSafe, ← hobs.1 dst hwrite, ← hobs.1 src hread.1]; exact hsafe1

/-- Well-scoped basic block predicate bundling read/write liveness and scratch discipline. -/
def BlockWellScoped (cfg : LowerCfg) (liveReg : Reg → Bool) : List X64Instr → Prop
  | []      => True
  | i :: is =>
      ReadsLive liveReg cfg.flagsLive i ∧
      InstrWritesLive liveReg i ∧
      (∀ w comb dst src scratch k,
        i = .shiftOrRotIdiom w comb dst src scratch k →
        cfg.scratchDead scratch = true ∨ liveReg scratch = true) ∧
      BlockWellScoped cfg liveReg is

/-- Helper: `ProgSafe` distributes over `List.append`. -/
theorem progSafe_append {feat : CpuFeatures} {s : MachState} {p1 p2 : List X64Instr}
    (h1 : ProgSafe feat s p1) (h2 : ProgSafe feat (execProg feat s p1) p2) :
    ProgSafe feat s (p1 ++ p2) := by
  induction p1 generalizing s with
  | nil => exact h2
  | cons i is ih => exact ⟨h1.1, ih h1.2 h2⟩

/-- End-to-End Basic-Block Lowering Soundness Theorem:
    Lowering any well-scoped, safe basic block via `lowerBlock cfg prog` preserves:
    1. Exact observational equivalence (`ObsEq`) on all live registers, live RFLAGS, and Perceus heap.
    2. Exact `ProgSafe` on the lowered instruction stream.
    3. Exact `DeadScratchScalar` invariant.
    4. Exact Perceus `MachInv` (`HeapWf ∧ NoDangling ∧ RcBalanced`) on the final lowered state! -/
theorem lowerBlock_sound (cfg : LowerCfg) (liveReg : Reg → Bool)
    (hdisj : DeadScratchDisjoint cfg liveReg)
    (prog : List X64Instr) (hws : BlockWellScoped cfg liveReg prog) :
    ∀ {s1 s2 : MachState},
      ObsEq liveReg cfg.flagsLive s1 s2 →
      ProgSafe cfg.feat s1 prog →
      DeadScratchScalar cfg s2 →
      ObsEq liveReg cfg.flagsLive (execProg cfg.feat s1 prog)
        (execProg cfg.feat s2 (lowerBlock cfg prog)) ∧
      ProgSafe cfg.feat s2 (lowerBlock cfg prog) ∧
      DeadScratchScalar cfg (execProg cfg.feat s2 (lowerBlock cfg prog)) := by
  induction prog with
  | nil =>
    intro s1 s2 hobs _ hds2
    exact ⟨hobs, trivial, hds2⟩
  | cons i is ih =>
    intro s1 s2 hobs hsafe1 hds2
    rcases hws with ⟨hread, hwrite, hscr_ok, hws_tl⟩
    have hsafe2_i : InstrSafe s2 i :=
      instrSafe_transfer cfg liveReg hobs hds2 i hread hwrite hsafe1.1 hscr_ok
    rcases lowerInstr_sound cfg liveReg hdisj hobs i hread hsafe2_i with ⟨hobs1, hsafe_lo1⟩
    have hds2' : DeadScratchScalar cfg (execProg cfg.feat s2 (lowerInstr cfg i)) :=
      deadScratchScalar_stepInstr_lower cfg liveReg hdisj s2 i hwrite hds2
    rcases ih hws_tl hobs1 hsafe1.2 hds2' with ⟨hobs_fin, hsafe_lo_tl, hds_fin⟩
    rw [lowerBlock_cons, execProg_append]
    exact ⟨hobs_fin, progSafe_append hsafe_lo1 hsafe_lo_tl, hds_fin⟩

/-- Corollary: Lowering a safe basic block preserves full Perceus `MachInv` and heap identity. -/
theorem lowerBlock_preserves_machInv_and_heap (cfg : LowerCfg) (liveReg : Reg → Bool)
    (hdisj : DeadScratchDisjoint cfg liveReg)
    (prog : List X64Instr) (hws : BlockWellScoped cfg liveReg prog)
    {s : MachState} (hinv : MachInv s) (hsafe : ProgSafe cfg.feat s prog)
    (hds : DeadScratchScalar cfg s) :
    MachInv (execProg cfg.feat s (lowerBlock cfg prog)) ∧
    (execProg cfg.feat s (lowerBlock cfg prog)).heap = (execProg cfg.feat s prog).heap := by
  rcases lowerBlock_sound cfg liveReg hdisj prog hws (ObsEq.refl liveReg cfg.flagsLive s)
      hsafe hds with ⟨hobs, hsafe_lo, _⟩
  have hexec : Exec cfg.feat s (lowerBlock cfg prog) (execProg cfg.feat s (lowerBlock cfg prog)) :=
    (exec_iff_execProg cfg.feat s _ _).2 rfl
  exact ⟨exec_preserves_machInv hexec hinv hsafe_lo, hobs.2.2.symm⟩

/-- Multi-iteration loop execution (e.g., cryptographic round loop such as ChaCha20 / Blake3). -/
def execLoop (feat : CpuFeatures) (body : List X64Instr) : Nat → MachState → MachState
  | 0,     s => s
  | n + 1, s => execLoop feat body n (execProg feat s body)

/-- Safety across `n` loop iterations. -/
def LoopSafe (feat : CpuFeatures) (body : List X64Instr) : Nat → MachState → Prop
  | 0,     _ => True
  | n + 1, s => ProgSafe feat s body ∧ LoopSafe feat body n (execProg feat s body)

/-- End-to-End Multi-Iteration Loop Lowering Soundness Theorem:
    Lowering the loop body with `lowerBlock` preserves exact observational equivalence,
    Perceus `MachInv`, and heap identity across ALL `n : Nat` iterations. -/
theorem lowerLoop_sound (cfg : LowerCfg) (liveReg : Reg → Bool)
    (hdisj : DeadScratchDisjoint cfg liveReg)
    (body : List X64Instr) (hws : BlockWellScoped cfg liveReg body)
    (n : Nat) :
    ∀ {s1 s2 : MachState},
      ObsEq liveReg cfg.flagsLive s1 s2 →
      LoopSafe cfg.feat body n s1 →
      MachInv s2 →
      DeadScratchScalar cfg s2 →
      ObsEq liveReg cfg.flagsLive (execLoop cfg.feat body n s1)
        (execLoop cfg.feat (lowerBlock cfg body) n s2) ∧
      MachInv (execLoop cfg.feat (lowerBlock cfg body) n s2) := by
  induction n with
  | zero =>
    intro s1 s2 hobs _ hinv2 _
    exact ⟨hobs, hinv2⟩
  | succ k ih =>
    intro s1 s2 hobs hls hinv2 hds2
    rcases lowerBlock_sound cfg liveReg hdisj body hws hobs hls.1 hds2 with
      ⟨hobs1, hsafe_lo, hds2'⟩
    have hexec : Exec cfg.feat s2 (lowerBlock cfg body)
        (execProg cfg.feat s2 (lowerBlock cfg body)) :=
      (exec_iff_execProg cfg.feat s2 _ _).2 rfl
    have hinv2' : MachInv (execProg cfg.feat s2 (lowerBlock cfg body)) :=
      exec_preserves_machInv hexec hinv2 hsafe_lo
    exact ih hobs1 hls.2 hinv2' hds2'

/-! ============================================================================
    Part 7: Explicit Negative-Control Counterexample Theorems (`¬ ...`)
    ============================================================================ -/

/-- Negative Control 1 (32-bit): `XOR` combiner is UNSOUND at `k = 0` (and `k = 32`),
    because `x ^^^ x = 0 ≠ x` on non-zero inputs (`x = 1`). -/
theorem neg_ctrl_xor_zero_shift_unsound_32 :
    ¬ (∀ (x : BitVec 64) (k : Nat), idiom32In64 .opXor x k = x64Rol32 x k) := by
  intro h
  have h0 := h 1#64 0
  revert h0
  decide

/-- Negative Control 1b (64-bit): `XOR` combiner is UNSOUND at `k = 64` (masked to `0`). -/
theorem neg_ctrl_xor_zero_shift_unsound_64 :
    ¬ (∀ (x : BitVec 64) (k : Nat), idiom64 .opXor x k = x64Rol64 x k) := by
  intro h
  have h64 := h 1#64 64
  revert h64
  decide

/-- Negative Control 2 (32-bit): `ADD` combiner is UNSOUND at `k = 32` (masked to `0`),
    because `x + x = 2x ≠ x` on `x = 1`. -/
theorem neg_ctrl_add_zero_shift_unsound_32 :
    ¬ (∀ (x : BitVec 64) (k : Nat), idiom32In64 .opAdd x k = x64Rol32 x k) := by
  intro h
  have h32 := h 1#64 32
  revert h32
  decide

/-- Negative Control 2b (64-bit): `ADD` combiner is UNSOUND at `k = 0`. -/
theorem neg_ctrl_add_zero_shift_unsound_64 :
    ¬ (∀ (x : BitVec 64) (k : Nat), idiom64 .opAdd x k = x64Rol64 x k) := by
  intro h
  have h0 := h 1#64 0
  revert h0
  decide

/-- Negative Control 3 (32-bit & 64-bit): Misusing arithmetic right shift (`sar`) instead of
    logical right shift (`shr`) corrupts MSB-set inputs (`0x80000000#32`, `0x8000000000000000#64`). -/
theorem neg_ctrl_arith_shr_unsound_32 :
    ¬ (∀ (x : BitVec 32) (k : Nat), arithRolOr x k = BitVec.rotateLeft x k) := by
  intro h
  have h1 := h 0x80000000#32 1
  revert h1
  decide

theorem neg_ctrl_arith_shr_unsound_64 :
    ¬ (∀ (x : BitVec 64) (k : Nat), arithRolOr x k = BitVec.rotateLeft x k) := by
  intro h
  have h1 := h 0x8000000000000000#64 1
  revert h1
  decide

/-- Negative Control 4: Omitting the `& 0xFFFFFFFF` input mask before right-shifting in a
    32-bit idiom inside a 64-bit GPR leaks bit 32 into the rotated result! -/
def unmaskedInputIdiom32In64 (x : BitVec 64) (k : Nat) : BitVec 64 :=
  ((x <<< (k % 32)) &&& mask32) ||| (x >>> compShift 32 k)

theorem neg_ctrl_unmasked_32in64_input_leaks :
    ¬ (∀ (x : BitVec 64) (k : Nat), unmaskedInputIdiom32In64 x k = x64Rol32 x k) := by
  intro h
  have h1 := h 0x0000000100000000#64 1
  revert h1
  decide

/-- Negative Control 5: Omitting the `& 0xFFFFFFFF` output mask on the left shift in a
    32-bit idiom inside a 64-bit GPR violates x86-64 32-bit zero-extension (`bit 32` stays 1). -/
def unmaskedOutputIdiom32In64 (x : BitVec 64) (k : Nat) : BitVec 64 :=
  let lo := x &&& mask32
  (lo <<< (k % 32)) ||| (lo >>> compShift 32 k)

theorem neg_ctrl_unmasked_32in64_output_breaks_zext :
    ¬ (∀ (x : BitVec 64) (k : Nat), unmaskedOutputIdiom32In64 x k = x64Rol32 x k) := by
  intro h
  have h1 := h 0x0000000080000000#64 1
  revert h1
  decide

/-- Negative Control 6: Legacy `rol` clobbers live `CF` unlike BMI2 `rorx`!
    Executing `rolImm .w64 r0 1` on `0x8000000000000000#64` flips `CF` from `false` to `true`,
    breaking `ObsEq` when `flagsLive = FlagLive.allLive`. -/
theorem neg_ctrl_rol_clobbers_live_cf_unlike_rorx :
    let feat : CpuFeatures := { hasBmi2 := true }
    let r0 : Reg := ⟨0, by decide⟩
    let s0 : MachState :=
      { regs  := fun r => if r = r0 then .bits 0x8000000000000000#64 else .bits 0#64
        flags := RFlags.zero
        heap  := [] }
    ¬ ObsEq (fun _ => true) FlagLive.allLive
        (stepInstr feat s0 (.rorxImm .w64 r0 r0 (rorxImmForRol .w64 1)))
        (stepInstr feat s0 (.rolImm .w64 r0 1)) := by
  intro feat r0 s0 hobs
  have hcf := hobs.2.1.1 rfl
  revert hcf
  decide

/-- Negative Control 7: Overwriting an undropped Perceus heap pointer register with a rotate
    instruction (violating `InstrSafe`) breaks `RcBalanced` (leaks the reference count). -/
theorem neg_ctrl_overwriting_ptr_breaks_rc_balance :
    let feat : CpuFeatures := { hasBmi2 := true }
    let r0 : Reg := ⟨0, by decide⟩
    let s0 : MachState :=
      { regs  := fun r => if r = r0 then .ptr 0 else .bits 0#64
        flags := RFlags.zero
        heap  := [HeapObj.fresh 0xCAFEBABE#64] }
    MachInv s0 ∧ ¬ RcBalanced (stepInstr feat s0 (.rolImm .w64 r0 7)) := by
  intro feat r0 s0
  constructor
  · refine ⟨?_, ?_, ?_⟩
    · intro a ha
      have ha0 : a = 0 := by simp [s0] at ha; omega
      subst ha0
      exact HeapObj.fresh_wf _
    · intro r a hptr
      by_cases hr : r = r0
      · subst hr
        simp [s0] at hptr
        subst hptr
        exact ⟨by decide, rfl⟩
      · simp [s0, hr] at hptr
    · intro a ha
      have ha0 : a = 0 := by simp [s0] at ha; omega
      subst ha0
      decide +revert
  · intro hrc
    have h0 := hrc 0 (by decide)
    revert h0
    decide

/-! ============================================================================
    Part 8: Kernel-Checked Executable Boundary Witnesses (`decide`) & Axiom Audit
    ============================================================================ -/

/-- Boundary shift counts spanning zero, edges, wraparound (`32`, `64`), and `> 128`. -/
def boundaryCounts : List Nat :=
  [0, 1, 7, 13, 15, 16, 17, 31, 32, 33, 47, 63, 64, 65, 95, 127, 128, 255]

/-- Kernel-checked 32-bit boundary witness: masked OR idiom equals both `rol` and BMI2 `rorx`
    across all boundary shift counts on SHA-256 / ChaCha20 / Blake3 test words. -/
theorem witness_32_rol_rorx_boundaries :
    ([0x0000000000000000#64, 0x0000000000000001#64, 0x0000000080000000#64,
      0xFFFFFFFFDEADBEEF#64, 0x123456786A09E667#64].all fun x =>
      boundaryCounts.all fun k =>
        (idiom32In64 .opOr x k == x64Rol32 x k) &&
        (idiom32In64 .opOrComm x k == x64Rorx32 x (rorxImmForRol .w32 k)) &&
        (x64Rol32 x k == x64Rorx32 x (rorxImmForRol .w32 k))) = true := by
  decide

/-- Kernel-checked 64-bit boundary witness: masked OR idiom equals both `rol` and BMI2 `rorx`
    across all boundary shift counts on SHA-512 / FNV-1a / Blake2b test words. -/
theorem witness_64_rol_rorx_boundaries :
    ([0x0000000000000000#64, 0x0000000000000001#64, 0x8000000000000000#64,
      0x6A09E667F3BCC908#64, 0xCBF29CE484222325#64, 0xFFFFFFFFFFFFFFFF#64].all fun x =>
      boundaryCounts.all fun k =>
        (idiom64 .opOr x k == x64Rol64 x k) &&
        (idiom64 .opOrComm x k == x64Rorx64 x (rorxImmForRol .w64 k)) &&
        (x64Rol64 x k == x64Rorx64 x (rorxImmForRol .w64 k))) = true := by
  decide

/-- Kernel-checked BMI2 `rorx` flag-live scheduling witness across `cmpEq` + `cmovZ`. -/
theorem witness_bmi2_rorx_flag_live_sched :
    let feat : CpuFeatures := { hasBmi2 := true }
    let r0 : Reg := ⟨0, by decide⟩
    let r1 : Reg := ⟨1, by decide⟩
    let r2 : Reg := ⟨2, by decide⟩
    let r3 : Reg := ⟨3, by decide⟩
    let r4 : Reg := ⟨4, by decide⟩
    let s0 : MachState :=
      { regs := fun r =>
          if r = r0 then .bits 0x6A09E667F3BCC908#64
          else if r = r1 then .bits 0x6A09E667F3BCC908#64
          else if r = r2 then .bits 0x1111111122222222#64
          else if r = r3 then .bits 0xAAAAAAAA55555555#64
          else .bits 0#64
        flags := RFlags.zero
        heap := [] }
    let sA := execProg feat s0 [.cmpEq r0 r1, .rorxImm .w64 r4 r2 19, .cmovZ r2 r3]
    let sB := execProg feat s0 [.rorxImm .w64 r4 r2 19, .cmpEq r0 r1, .cmovZ r2 r3]
    (sA.regs r2 == sB.regs r2) && (sA.regs r4 == sB.regs r4) &&
    (sA.flags == sB.flags) && (sA.regs r2 == .bits 0xAAAAAAAA55555555#64) = true := by
  decide

end ZedVerify.RotateIdiomRolRorxSound

/-! ### Zero-Trust Axiom Audit (`#guard_msgs` + `#print axioms`) -/

/--
info: 'ZedVerify.RotateIdiomRolRorxSound.maskedRolOr_eq_rotateLeft' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RotateIdiomRolRorxSound.maskedRolOr_eq_rotateLeft

/--
info: 'ZedVerify.RotateIdiomRolRorxSound.maskedRorOr_eq_rotateRight' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RotateIdiomRolRorxSound.maskedRorOr_eq_rotateRight

/--
info: 'ZedVerify.RotateIdiomRolRorxSound.rotateLeft_eq_rotateRight_compShift' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RotateIdiomRolRorxSound.rotateLeft_eq_rotateRight_compShift

/--
info: 'ZedVerify.RotateIdiomRolRorxSound.evalIdiomGpr_eq_x64Rol' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RotateIdiomRolRorxSound.evalIdiomGpr_eq_x64Rol

/--
info: 'ZedVerify.RotateIdiomRolRorxSound.evalIdiomGpr_eq_x64Rorx' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RotateIdiomRolRorxSound.evalIdiomGpr_eq_x64Rorx

/--
info: 'ZedVerify.RotateIdiomRolRorxSound.stepInstr_preserves_machInv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RotateIdiomRolRorxSound.stepInstr_preserves_machInv

/--
info: 'ZedVerify.RotateIdiomRolRorxSound.exec_preserves_machInv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RotateIdiomRolRorxSound.exec_preserves_machInv

/--
info: 'ZedVerify.RotateIdiomRolRorxSound.bmi2_rorx_commutes_with_cmp_cmovZ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RotateIdiomRolRorxSound.bmi2_rorx_commutes_with_cmp_cmovZ

/--
info: 'ZedVerify.RotateIdiomRolRorxSound.lowerInstr_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RotateIdiomRolRorxSound.lowerInstr_sound

/--
info: 'ZedVerify.RotateIdiomRolRorxSound.lowerBlock_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RotateIdiomRolRorxSound.lowerBlock_sound

/--
info: 'ZedVerify.RotateIdiomRolRorxSound.lowerBlock_preserves_machInv_and_heap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RotateIdiomRolRorxSound.lowerBlock_preserves_machInv_and_heap

/--
info: 'ZedVerify.RotateIdiomRolRorxSound.lowerLoop_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RotateIdiomRolRorxSound.lowerLoop_sound

/--
info: 'ZedVerify.RotateIdiomRolRorxSound.neg_ctrl_xor_zero_shift_unsound_32' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RotateIdiomRolRorxSound.neg_ctrl_xor_zero_shift_unsound_32

/--
info: 'ZedVerify.RotateIdiomRolRorxSound.neg_ctrl_add_zero_shift_unsound_32' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RotateIdiomRolRorxSound.neg_ctrl_add_zero_shift_unsound_32

/--
info: 'ZedVerify.RotateIdiomRolRorxSound.neg_ctrl_arith_shr_unsound_64' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RotateIdiomRolRorxSound.neg_ctrl_arith_shr_unsound_64

/--
info: 'ZedVerify.RotateIdiomRolRorxSound.neg_ctrl_unmasked_32in64_input_leaks' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RotateIdiomRolRorxSound.neg_ctrl_unmasked_32in64_input_leaks

/--
info: 'ZedVerify.RotateIdiomRolRorxSound.neg_ctrl_rol_clobbers_live_cf_unlike_rorx' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RotateIdiomRolRorxSound.neg_ctrl_rol_clobbers_live_cf_unlike_rorx

/--
info: 'ZedVerify.RotateIdiomRolRorxSound.neg_ctrl_overwriting_ptr_breaks_rc_balance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RotateIdiomRolRorxSound.neg_ctrl_overwriting_ptr_breaks_rc_balance

/--
info: 'ZedVerify.RotateIdiomRolRorxSound.witness_32_rol_rorx_boundaries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RotateIdiomRolRorxSound.witness_32_rol_rorx_boundaries

/--
info: 'ZedVerify.RotateIdiomRolRorxSound.witness_64_rol_rorx_boundaries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.RotateIdiomRolRorxSound.witness_64_rol_rorx_boundaries
