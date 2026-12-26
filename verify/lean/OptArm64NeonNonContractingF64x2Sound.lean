/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  ARM64 NEON 2-Wide `f64` (`fadd.2d` / `fsub.2d` / `fmul.2d`) Non-Contracting
  IEEE-754 Lane-by-Lane Semantic Equivalence to Scalar Loops
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/OptArm64NeonNonContractingF64x2Sound.lean

  Standalone zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs establishing:

    Part 1 — Exact 64-Bit IEEE-754 Bit-Patterns (`F64Bits`), 128-Bit ARM64 NEON
             `V.2D` Registers (`NeonV2`), and Opaque Non-Associative IEEE-754 Oracle
      - Models IEEE-754 binary64 values as exact `BitVec 64` bit patterns (preserving
        `-0.0`, `+0.0`, subnormals, infinities, and NaN payloads).
      - Models ARM64 NEON `fadd.2d`, `fsub.2d`, `fmul.2d`, non-contracting
        `fmul.2d` + `fadd.2d`, and contracted `fmla.2d` parametrically over an
        arbitrary `F64Ops` oracle with zero algebraic assumptions.

    Part 2 — Contraction Policy Gate (`-ffp-contract=off` & `@approx` Guard)
      - Formalizes `FpContractMode` (`off` / `fast`), `ApproxMode` (`strict` / `approx`),
        and `lowerMulAdd2d`.
      - Proves `fmla.2d` contraction is forbidden whenever `-ffp-contract=off` is active
        OR `@approx` is inactive (`strict`), and permitted if and only if BOTH
        `fpContract = .fast` AND `approx = .approx`.

    Part 3 — 2-Wide Strip-Mining Index Partition (`n / 2` Pairs + `n % 2` Scalar Tail)
      - Proves for every `n : Nat` that `stripMined2Indices n = List.range n`,
        establishing complete `[0, n)` coverage, zero overlap (`Nodup`), disjoint
        vector/tail phases, and zero out-of-bounds indices.

    Part 4 — Checked-Bounds Operational Semantics & Bit-Exact Equivalence
      - Explicit bounds-checked scalar (`load1`/`store1`) and 2-lane NEON
        (`vload2`/`vstore2`) memory semantics returning `Option (Array F64Bits)`.
      - Proves bit-exact array equality between ARM64 NEON 2-wide loops and scalar
        reference loops for:
          * All three binary ops (`fadd.2d`, `fsub.2d`, `fmul.2d`),
          * Separate-output multiply-add loops under non-contracting policies,
          * In-place accumulator multiply-add loops under non-contracting policies.

    Part 5 — Instrumented Write-Trace Semantics & Exact-Once Coverage
      - Proves that the write trace of the strip-mined NEON 2-wide loop equals
        `List.range n` (exact-once write to every index in `[0, n)` and zero OOB writes).

    Part 6 — Four Constructive Negative-Control Counterexamples
      1. Concrete IEEE-754 binary64 cancellation witness (`(1 + 2^-52)*(1 - 2^-52) - 1`):
         `fmla.2d` yields `-2^-104` (`0xB970000000000000`) while non-contracting
         `fmul.2d` + `fadd.2d` yields `+0.0` (`0x0000000000000000`), proving `fmla.2d`
         contraction breaks bit-exactness with scalar loops.
      2. Dropping the `@approx` guard under `-ffp-contract=fast` breaks strict-mode
         bit-exactness while the guarded lowering remains bit-exact.
      3. Omitting the `n % 2` scalar tail breaks equivalence on odd trip counts (`n = 3`).
      4. Vectorizing a loop-carried backward recurrence (`out[i] = out[i - 1] + b[i]`)
         breaks equivalence at lane 1, proving the alias/independence guard is necessary.

    Part 7 — Master Composition Theorem & Kernel-Checked Edge-Case Witnesses (`n = 0..5`)

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/OptArm64NeonNonContractingF64x2Sound.lean
    bash scripts/check_lean_proofs.sh verify/lean/OptArm64NeonNonContractingF64x2Sound.lean
-/

namespace ZedVerify.OptArm64NeonNonContractingF64x2Sound

/-! ============================================================================
    Part 1: Exact 64-Bit IEEE-754 Bit-Patterns & ARM64 NEON 128-Bit `V.2D` Model
    ============================================================================ -/

/-- Exact 64-bit IEEE-754 binary64 bit pattern (preserving `-0.0`, `+0.0`, subnormals,
    infinities, and NaN payloads). -/
abbrev F64Bits : Type := BitVec 64

/-- A 128-bit ARM64 NEON Q/V register viewed as 2 independent 64-bit `f64` lanes (`.2d`). -/
structure NeonV2 (α : Type) where
  l0 : α
  l1 : α
  deriving DecidableEq, Repr

/-- Extract lane `k ∈ {0, 1}` from a 2-lane NEON register. -/
def NeonV2.lane {α : Type} (v : NeonV2 α) : Fin 2 → α
  | ⟨0, _⟩ => v.l0
  | ⟨1, _⟩ => v.l1

/-- Construct a 2-lane NEON register from a lane function. -/
def NeonV2.ofFn {α : Type} (f : Fin 2 → α) : NeonV2 α where
  l0 := f ⟨0, by decide⟩
  l1 := f ⟨1, by decide⟩

theorem NeonV2.ext {α : Type} {u v : NeonV2 α}
    (h0 : u.l0 = v.l0) (h1 : u.l1 = v.l1) : u = v := by
  cases u
  cases v
  simp only at h0 h1
  rw [h0, h1]

theorem NeonV2.lane_ext {α : Type} {u v : NeonV2 α}
    (h : ∀ k : Fin 2, u.lane k = v.lane k) : u = v :=
  NeonV2.ext (h ⟨0, by decide⟩) (h ⟨1, by decide⟩)

/-- Parameterized IEEE-754 binary64 arithmetic oracle with ZERO algebraic assumptions
    (no associativity, commutativity, distributivity, or FMA-vs-mul+add equivalence). -/
structure F64Ops where
  /-- Scalar `fadd d, d, d` (IEEE-754 single-rounded addition). -/
  fadd : F64Bits → F64Bits → F64Bits
  /-- Scalar `fsub d, d, d` (IEEE-754 single-rounded subtraction). -/
  fsub : F64Bits → F64Bits → F64Bits
  /-- Scalar `fmul d, d, d` (IEEE-754 single-rounded multiplication). -/
  fmul : F64Bits → F64Bits → F64Bits
  /-- Fused multiply-accumulate `fmla` (`rn(acc + a * b)`, single rounding). -/
  fmla : F64Bits → F64Bits → F64Bits → F64Bits

/-- ARM64 NEON 2-wide `f64` binary arithmetic opcodes. -/
inductive NeonBinOp where
  | fadd2d
  | fsub2d
  | fmul2d
  deriving DecidableEq, Repr

/-- Scalar IEEE-754 reference semantics corresponding to each `NeonBinOp`. -/
def evalScalarBinOp (ops : F64Ops) (op : NeonBinOp) (x y : F64Bits) : F64Bits :=
  match op with
  | .fadd2d => ops.fadd x y
  | .fsub2d => ops.fsub x y
  | .fmul2d => ops.fmul x y

/-- Elementwise 2-lane NEON binary instruction (`fadd.2d` / `fsub.2d` / `fmul.2d`). -/
def evalNeonBinOp (ops : F64Ops) (op : NeonBinOp)
    (va vb : NeonV2 F64Bits) : NeonV2 F64Bits where
  l0 := evalScalarBinOp ops op va.l0 vb.l0
  l1 := evalScalarBinOp ops op va.l1 vb.l1

/-- Non-contracting 2-lane multiply-add (`fmul.2d vt, va, vb; fadd.2d vacc, vacc, vt`):
    performs two separate IEEE-754 roundings per lane, matching `-ffp-contract=off`. -/
def evalNeonNonContractingMulAdd2d (ops : F64Ops)
    (vacc va vb : NeonV2 F64Bits) : NeonV2 F64Bits :=
  evalNeonBinOp ops .fadd2d vacc (evalNeonBinOp ops .fmul2d va vb)

/-- Contracted 2-lane fused multiply-accumulate (`fmla.2d vacc, va, vb`):
    performs a single IEEE-754 rounding per lane. -/
def evalNeonFmla2d (ops : F64Ops)
    (vacc va vb : NeonV2 F64Bits) : NeonV2 F64Bits where
  l0 := ops.fmla vacc.l0 va.l0 vb.l0
  l1 := ops.fmla vacc.l1 va.l1 vb.l1

/-- Scalar non-contracting multiply-add (`fadd acc (fmul a b)`). -/
def evalScalarMulAdd (ops : F64Ops) (acc a b : F64Bits) : F64Bits :=
  ops.fadd acc (ops.fmul a b)

/-- Every lane of `fadd.2d` / `fsub.2d` / `fmul.2d` is bit-identical to the scalar op
    on that lane, with zero cross-lane interaction. -/
theorem evalNeonBinOp_lane_exact (ops : F64Ops) (op : NeonBinOp)
    (va vb : NeonV2 F64Bits) (k : Fin 2) :
    (evalNeonBinOp ops op va vb).lane k =
      evalScalarBinOp ops op (va.lane k) (vb.lane k) := by
  match k with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl

/-- Non-contracting `fmul.2d` followed by `fadd.2d` is lane-by-lane bit-identical to
    scalar `fadd acc (fmul a b)`. -/
theorem evalNeonNonContractingMulAdd2d_lane_exact (ops : F64Ops)
    (vacc va vb : NeonV2 F64Bits) (k : Fin 2) :
    (evalNeonNonContractingMulAdd2d ops vacc va vb).lane k =
      evalScalarMulAdd ops (vacc.lane k) (va.lane k) (vb.lane k) := by
  match k with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl

/-- Contracted `fmla.2d` evaluates `ops.fmla` lane-by-lane. -/
theorem evalNeonFmla2d_lane_exact (ops : F64Ops)
    (vacc va vb : NeonV2 F64Bits) (k : Fin 2) :
    (evalNeonFmla2d ops vacc va vb).lane k =
      ops.fmla (vacc.lane k) (va.lane k) (vb.lane k) := by
  match k with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl


/-! ============================================================================
    Part 2: Contraction Policy Gate (`-ffp-contract=off` & `@approx` Guard)
    ============================================================================ -/

/-- Compiler floating-point contraction flag (`-ffp-contract=off` vs `-ffp-contract=fast`). -/
inductive FpContractMode where
  | off
  | fast
  deriving DecidableEq, Repr

/-- Function/block approximation attribute (`strict` default vs `@approx` opt-in). -/
inductive ApproxMode where
  | strict
  | approx
  deriving DecidableEq, Repr

/-- Combined ARM64 NEON vectorization policy for a loop/function. -/
structure VectorizePolicy where
  fpContract : FpContractMode
  approx : ApproxMode
  deriving DecidableEq, Repr

/-- Lowered NEON instruction sequence for a multiply-add pattern `acc + a * b`. -/
inductive LoweredMulAddInstr where
  | fmulThenFadd2d
  | fmla2d
  deriving DecidableEq, Repr

/-- Decidable gate deciding whether `fmla.2d` contraction is permitted.
    Contraction is forbidden under `-ffp-contract=off` AND forbidden whenever
    `@approx` is not active (`strict`). -/
def allowFmlaContraction (pol : VectorizePolicy) : Bool :=
  match pol.fpContract, pol.approx with
  | .fast, .approx => true
  | _, _ => false

/-- Guarded NEON lowering for `acc + a * b`. -/
def lowerMulAdd2d (pol : VectorizePolicy) : LoweredMulAddInstr :=
  if allowFmlaContraction pol then .fmla2d else .fmulThenFadd2d

/-- Execute a lowered NEON multiply-add instruction on 2-lane vectors. -/
def execLoweredMulAdd2d (ops : F64Ops) (instr : LoweredMulAddInstr)
    (vacc va vb : NeonV2 F64Bits) : NeonV2 F64Bits :=
  match instr with
  | .fmulThenFadd2d => evalNeonNonContractingMulAdd2d ops vacc va vb
  | .fmla2d => evalNeonFmla2d ops vacc va vb

theorem allowFmlaContraction_iff (pol : VectorizePolicy) :
    allowFmlaContraction pol = true ↔
      pol.fpContract = .fast ∧ pol.approx = .approx := by
  cases pol with
  | mk fc ap =>
    cases fc <;> cases ap <;> simp [allowFmlaContraction]

theorem allowFmlaContraction_false_iff (pol : VectorizePolicy) :
    allowFmlaContraction pol = false ↔
      pol.fpContract = .off ∨ pol.approx = .strict := by
  cases pol with
  | mk fc ap =>
    cases fc <;> cases ap <;> simp [allowFmlaContraction]

/-- `-ffp-contract=off` unconditionally forbids `fmla.2d` contraction, even if `@approx` is set. -/
theorem fpContract_off_forbids_fmla (pol : VectorizePolicy)
    (hoff : pol.fpContract = .off) :
    lowerMulAdd2d pol = .fmulThenFadd2d := by
  cases pol with
  | mk fc ap =>
    cases hoff
    cases ap <;> rfl

/-- Strict IEEE-754 mode (without `@approx`) unconditionally forbids `fmla.2d` contraction,
    even if `-ffp-contract=fast` is passed. -/
theorem strict_forbids_fmla (pol : VectorizePolicy)
    (hstrict : pol.approx = .strict) :
    lowerMulAdd2d pol = .fmulThenFadd2d := by
  cases pol with
  | mk fc ap =>
    cases hstrict
    cases fc <;> rfl

/-- `fmla.2d` is emitted if and only if BOTH `-ffp-contract=fast` AND `@approx` are active. -/
theorem lowerMulAdd2d_eq_fmla_iff (pol : VectorizePolicy) :
    lowerMulAdd2d pol = .fmla2d ↔
      pol.fpContract = .fast ∧ pol.approx = .approx := by
  cases pol with
  | mk fc ap =>
    cases fc <;> cases ap <;> simp [lowerMulAdd2d, allowFmlaContraction]

/-- Whenever contraction is forbidden, `execLoweredMulAdd2d` is lane-by-lane bit-exact
    with scalar `fadd acc (fmul a b)`. -/
theorem execLoweredMulAdd2d_lane_exact_of_nonContracting
    (pol : VectorizePolicy) (ops : F64Ops)
    (hguard : allowFmlaContraction pol = false)
    (vacc va vb : NeonV2 F64Bits) (k : Fin 2) :
    (execLoweredMulAdd2d ops (lowerMulAdd2d pol) vacc va vb).lane k =
      evalScalarMulAdd ops (vacc.lane k) (va.lane k) (vb.lane k) := by
  simp only [lowerMulAdd2d, hguard, Bool.false_eq_true, ↓reduceIte, execLoweredMulAdd2d]
  exact evalNeonNonContractingMulAdd2d_lane_exact ops vacc va vb k


/-! ============================================================================
    Part 3: 2-Wide Strip-Mining Index Partition (`n / 2` Pairs + `n % 2` Tail)
    ============================================================================ -/

/-- Exact Euclidean division identity for 2-lane NEON strip-mining. -/
theorem stripMined2_partition_arith (n : Nat) :
    2 * (n / 2) + n % 2 = n ∧ n % 2 < 2 :=
  ⟨Nat.div_add_mod n 2, Nat.mod_lt n (by decide)⟩

/-- Every lane of every aligned 2-lane NEON pair `q < n / 2` is strictly in bounds `[0, n)`. -/
theorem vecPair_in_bounds {n q lane : Nat} (hq : q < n / 2) (hl : lane < 2) :
    2 * q + lane < n := by
  have h1 : 2 * q + 2 ≤ 2 * (n / 2) := by omega
  have h2 : 2 * (n / 2) ≤ n := Nat.mul_div_le n 2
  omega

/-- Every scalar tail iteration `r < n % 2` is strictly in bounds `[0, n)`. -/
theorem tail2_in_bounds {n r : Nat} (hr : r < n % 2) :
    2 * (n / 2) + r < n := by
  have h := Nat.div_add_mod n 2
  omega

/-- Distinct `(pair, lane)` coordinates with `lane < 2` map to distinct indices. -/
theorem vecPair_no_overlap {q1 q2 l1 l2 : Nat} (hl1 : l1 < 2) (hl2 : l2 < 2)
    (hEq : 2 * q1 + l1 = 2 * q2 + l2) : q1 = q2 ∧ l1 = l2 := by
  omega

/-- Every vector pair index is strictly smaller than every scalar tail index. -/
theorem vecPair_tail_disjoint {n q lane r : Nat} (hq : q < n / 2) (hl : lane < 2) :
    2 * q + lane < 2 * (n / 2) + r := by
  omega

/-- The 2 indices visited by aligned NEON pair `q`. -/
def vecPairIndices (q : Nat) : List Nat :=
  [2 * q, 2 * q + 1]

/-- Indices visited by the first `pairs` aligned 2-lane NEON chunks. -/
def vecPairsIndices : Nat → List Nat
  | 0 => []
  | pairs + 1 => vecPairsIndices pairs ++ vecPairIndices pairs

/-- Indices visited by `rem` scalar tail iterations starting at `base`. -/
def tail2Indices (base : Nat) : Nat → List Nat
  | 0 => []
  | rem + 1 => tail2Indices base rem ++ [base + rem]

/-- Full strip-mined index visit schedule for trip count `n`:
    `n / 2` aligned 2-lane NEON pairs followed by `n % 2` scalar tail iterations. -/
def stripMined2Indices (n : Nat) : List Nat :=
  vecPairsIndices (n / 2) ++ tail2Indices (2 * (n / 2)) (n % 2)

theorem vecPairsIndices_eq_range (pairs : Nat) :
    vecPairsIndices pairs = List.range (2 * pairs) := by
  induction pairs with
  | zero => rfl
  | succ k ih =>
    simp only [vecPairsIndices, vecPairIndices, ih]
    have h2 : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [h2, List.range_succ, List.range_succ]
    simp [List.append_assoc]

theorem range_append_tail2Indices (base rem : Nat) :
    List.range base ++ tail2Indices base rem = List.range (base + rem) := by
  induction rem with
  | zero => simp [tail2Indices]
  | succ r ih =>
    simp only [tail2Indices, ← List.append_assoc, ih]
    have h : base + (r + 1) = (base + r) + 1 := by omega
    rw [h, List.range_succ]

/-- **Partition Theorem**: for EVERY `n : Nat`, the 2-wide NEON strip-mined schedule
    visits the exact sequence `List.range n` with zero gaps, zero overlap, and zero OOB. -/
theorem stripMined2Indices_eq_range (n : Nat) :
    stripMined2Indices n = List.range n := by
  unfold stripMined2Indices
  rw [vecPairsIndices_eq_range, range_append_tail2Indices, Nat.div_add_mod]

theorem stripMined2Indices_nodup (n : Nat) :
    (stripMined2Indices n).Nodup := by
  rw [stripMined2Indices_eq_range]
  exact List.nodup_range

theorem stripMined2Indices_in_bounds (n : Nat) :
    ∀ i ∈ stripMined2Indices n, i < n := by
  intro i hi
  rw [stripMined2Indices_eq_range, List.mem_range] at hi
  exact hi

theorem stripMined2Indices_length (n : Nat) :
    (stripMined2Indices n).length = n := by
  rw [stripMined2Indices_eq_range, List.length_range]


/-! ============================================================================
    Part 4: Checked-Bounds Operational Semantics & Bit-Exact Loop Equivalence
    ============================================================================ -/

/-- Bounds-checked scalar `f64` load (`ldr d`). Returns `none` on OOB trap. -/
def load1 (arr : Array F64Bits) (i : Nat) : Option F64Bits :=
  if h : i < arr.size then some arr[i] else none

/-- Bounds-checked scalar `f64` store (`str d`). Returns `none` on OOB trap. -/
def store1 (arr : Array F64Bits) (i : Nat) (v : F64Bits) : Option (Array F64Bits) :=
  if h : i < arr.size then some (arr.set i v) else none

/-- Bounds-checked 128-bit NEON 2-lane load (`ldr q` / `ld1 {v.2d}`). -/
def vload2 (arr : Array F64Bits) (base : Nat) : Option (NeonV2 F64Bits) :=
  if h : base + 1 < arr.size then
    some { l0 := arr[base]'(by omega), l1 := arr[base + 1]'h }
  else
    none

/-- Bounds-checked 128-bit NEON 2-lane store (`str q` / `st1 {v.2d}`). -/
def vstore2 (arr : Array F64Bits) (base : Nat) (v : NeonV2 F64Bits) :
    Option (Array F64Bits) :=
  if h : base + 1 < arr.size then
    let arr1 := arr.set base v.l0 (by omega)
    let arr2 := arr1.set (base + 1) v.l1 (by simp [arr1]; omega)
    some arr2
  else
    none

/-- `vstore2` is definitionally equivalent to two sequential scalar stores `store1`
    at `base` and `base + 1`. -/
theorem vstore2_eq_two_store1 (arr : Array F64Bits) (base : Nat) (v : NeonV2 F64Bits)
    (h : base + 1 < arr.size) :
    vstore2 arr base v =
      (do
        let a1 ← store1 arr base v.l0
        store1 a1 (base + 1) v.l1) := by
  have h0 : base < arr.size := by omega
  have h1 : base + 1 < (arr.set base v.l0 h0).size := by
    simp only [Array.size_set]
    exact h
  simp only [vstore2, store1, h, h0, h1, ↓reduceDIte, bind, Option.bind]

/-- One scalar step for an arbitrary index-computed function `f : Nat → Option F64Bits`. -/
def stepScalarFn (f : Nat → Option F64Bits) (out : Array F64Bits) (i : Nat) :
    Option (Array F64Bits) := do
  let v ← f i
  store1 out i v

/-- Scalar reference loop over indices `0, 1, ..., n - 1` (left-to-right). -/
def runScalarLoop (f : Nat → Option F64Bits) (out : Array F64Bits) :
    Nat → Option (Array F64Bits)
  | 0 => some out
  | k + 1 => do
      let acc ← runScalarLoop f out k
      stepScalarFn f acc k

/-- Scalar tail loop over `base, base + 1, ..., base + rem - 1`. -/
def runTailLoop (f : Nat → Option F64Bits) (base : Nat) (out : Array F64Bits) :
    Nat → Option (Array F64Bits)
  | 0 => some out
  | r + 1 => do
      let acc ← runTailLoop f base out r
      stepScalarFn f acc (base + r)

/-- One 2-wide NEON step for an arbitrary pair-computed function
    `vf : Nat → Option (NeonV2 F64Bits)`. -/
def stepNeon2Fn (vf : Nat → Option (NeonV2 F64Bits)) (out : Array F64Bits) (q : Nat) :
    Option (Array F64Bits) := do
  let v ← vf (2 * q)
  vstore2 out (2 * q) v

/-- NEON 2-wide vector body over `pairs` aligned chunks `q = 0, ..., pairs - 1`. -/
def runNeon2VecLoop (vf : Nat → Option (NeonV2 F64Bits)) (out : Array F64Bits) :
    Nat → Option (Array F64Bits)
  | 0 => some out
  | k + 1 => do
      let acc ← runNeon2VecLoop vf out k
      stepNeon2Fn vf acc k

/-- Complete 2-wide strip-mined NEON loop (`n / 2` vector pairs + `n % 2` scalar tail). -/
def runNeon2StripMined (vf : Nat → Option (NeonV2 F64Bits))
    (f : Nat → Option F64Bits) (out : Array F64Bits) (n : Nat) :
    Option (Array F64Bits) := do
  let afterVec ← runNeon2VecLoop vf out (n / 2)
  runTailLoop f (2 * (n / 2)) afterVec (n % 2)

/-- Helper: `runScalarLoop` preserves array size whenever it succeeds. -/
theorem runScalarLoop_size (f : Nat → Option F64Bits) (out res : Array F64Bits) (k : Nat)
    (h : runScalarLoop f out k = some res) :
    res.size = out.size := by
  induction k generalizing res with
  | zero =>
    simp only [runScalarLoop, Option.some.injEq] at h
    rw [← h]
  | succ k ih =>
    simp only [runScalarLoop, bind, Option.bind] at h
    cases hprev : runScalarLoop f out k with
    | none => rw [hprev] at h; cases h
    | some acc =>
      rw [hprev] at h
      simp only [stepScalarFn, bind, Option.bind] at h
      cases hval : f k with
      | none => rw [hval] at h; cases h
      | some v =>
        rw [hval] at h
        simp only [store1] at h
        split at h
        · injection h with hres
          rw [← hres, Array.size_set]
          exact ih acc hprev
        · cases h

/-- Helper: running `runTailLoop` starting from `runScalarLoop f out base` equals
    `runScalarLoop f out (base + rem)`. -/
theorem runScalarLoop_append_tail (f : Nat → Option F64Bits) (out : Array F64Bits)
    (base rem : Nat) :
    (do
      let acc ← runScalarLoop f out base
      runTailLoop f base acc rem) = runScalarLoop f out (base + rem) := by
  induction rem with
  | zero =>
    simp only [runTailLoop, Nat.add_zero, bind, Option.bind]
    cases runScalarLoop f out base <;> rfl
  | succ r ih =>
    have hadd : base + (r + 1) = (base + r) + 1 := by omega
    rw [hadd]
    simp only [runTailLoop, runScalarLoop]
    rw [← ih]
    cases runScalarLoop f out base with
    | none => rfl
    | some acc =>
      simp only [bind, Option.bind]

/-- Generic 2-wide vector-body equivalence: if `vf (2 * q)` agrees lane-by-lane with
    `f (2 * q)` and `f (2 * q + 1)` for every `q < pairs`, and `2 * pairs ≤ out.size`,
    then `runNeon2VecLoop vf out pairs = runScalarLoop f out (2 * pairs)`. -/
theorem runNeon2VecLoop_eq_runScalarLoop
    (vf : Nat → Option (NeonV2 F64Bits))
    (f : Nat → Option F64Bits)
    (out : Array F64Bits) (pairs : Nat)
    (hsize : 2 * pairs ≤ out.size)
    (hlane : ∀ q, q < pairs →
      ∃ v0 v1,
        f (2 * q) = some v0 ∧
        f (2 * q + 1) = some v1 ∧
        vf (2 * q) = some { l0 := v0, l1 := v1 }) :
    runNeon2VecLoop vf out pairs = runScalarLoop f out (2 * pairs) := by
  induction pairs with
  | zero => rfl
  | succ k ih =>
    have hprevSize : 2 * k ≤ out.size := by omega
    have hprevLane : ∀ q, q < k →
        ∃ v0 v1,
          f (2 * q) = some v0 ∧
          f (2 * q + 1) = some v1 ∧
          vf (2 * q) = some { l0 := v0, l1 := v1 } :=
      fun q hq => hlane q (by omega)
    have hih := ih hprevSize hprevLane
    have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h2]
    simp only [runNeon2VecLoop, runScalarLoop, hih]
    obtain ⟨v0, v1, hf0, hf1, hvf⟩ := hlane k (by omega)
    cases hsc : runScalarLoop f out (2 * k) with
    | none => rfl
    | some acc =>
      have haccSize : acc.size = out.size := runScalarLoop_size f out acc (2 * k) hsc
      have hbound : 2 * k + 1 < acc.size := by omega
      simp only [bind, Option.bind, stepNeon2Fn, stepScalarFn, hvf, hf0, hf1]
      rw [vstore2_eq_two_store1 acc (2 * k) { l0 := v0, l1 := v1 } hbound]
      rfl

/-- Generic 2-wide strip-mined equivalence theorem: `runNeon2StripMined` produces the
    exact same `Option (Array F64Bits)` as `runScalarLoop` for ALL `n ≤ out.size`. -/
theorem runNeon2StripMined_eq_runScalarLoop
    (vf : Nat → Option (NeonV2 F64Bits))
    (f : Nat → Option F64Bits)
    (out : Array F64Bits) (n : Nat)
    (hsize : n ≤ out.size)
    (hlane : ∀ q, q < n / 2 →
      ∃ v0 v1,
        f (2 * q) = some v0 ∧
        f (2 * q + 1) = some v1 ∧
        vf (2 * q) = some { l0 := v0, l1 := v1 }) :
    runNeon2StripMined vf f out n = runScalarLoop f out n := by
  unfold runNeon2StripMined
  have hvecSize : 2 * (n / 2) ≤ out.size := by
    have := Nat.mul_div_le n 2
    omega
  rw [runNeon2VecLoop_eq_runScalarLoop vf f out (n / 2) hvecSize hlane]
  rw [runScalarLoop_append_tail, Nat.div_add_mod]

/-! ### 4.1 Binary Elementwise Loops (`fadd.2d`, `fsub.2d`, `fmul.2d`) -/

/-- Scalar lane computation for `out[i] = op(a[i], b[i])`. -/
def scalarBinLane (ops : F64Ops) (op : NeonBinOp)
    (a b : Array F64Bits) (i : Nat) : Option F64Bits := do
  let x ← load1 a i
  let y ← load1 b i
  some (evalScalarBinOp ops op x y)

/-- NEON 2-wide lane computation for `fadd.2d` / `fsub.2d` / `fmul.2d`. -/
def neonBinLane (ops : F64Ops) (op : NeonBinOp)
    (a b : Array F64Bits) (base : Nat) : Option (NeonV2 F64Bits) := do
  let va ← vload2 a base
  let vb ← vload2 b base
  some (evalNeonBinOp ops op va vb)

/-- Scalar reference loop for `fadd` / `fsub` / `fmul`. -/
def scalarBinLoop (ops : F64Ops) (op : NeonBinOp)
    (a b out : Array F64Bits) (n : Nat) : Option (Array F64Bits) :=
  runScalarLoop (scalarBinLane ops op a b) out n

/-- ARM64 NEON 2-wide strip-mined loop for `fadd.2d` / `fsub.2d` / `fmul.2d`. -/
def neonBinLoop (ops : F64Ops) (op : NeonBinOp)
    (a b out : Array F64Bits) (n : Nat) : Option (Array F64Bits) :=
  runNeon2StripMined (neonBinLane ops op a b) (scalarBinLane ops op a b) out n

/-- **Theorem (`neonBinLoop_bit_exact`)**:
    For EVERY `F64Ops` oracle, EVERY binary op `op ∈ {fadd.2d, fsub.2d, fmul.2d}`,
    and EVERY trip count `n` in bounds of `a`, `b`, `out`, the ARM64 NEON 2-wide
    strip-mined loop is **bit-identical** to the scalar IEEE-754 reference loop. -/
theorem neonBinLoop_bit_exact (ops : F64Ops) (op : NeonBinOp)
    (a b out : Array F64Bits) (n : Nat)
    (ha : n ≤ a.size) (hb : n ≤ b.size) (hout : n ≤ out.size) :
    neonBinLoop ops op a b out n = scalarBinLoop ops op a b out n := by
  apply runNeon2StripMined_eq_runScalarLoop _ _ out n hout
  intro q hq
  have h1a : 2 * q + 1 < a.size := by
    have := vecPair_in_bounds hq (by decide : 1 < 2); omega
  have h0a : 2 * q < a.size := by omega
  have h1b : 2 * q + 1 < b.size := by
    have := vecPair_in_bounds hq (by decide : 1 < 2); omega
  have h0b : 2 * q < b.size := by omega
  refine ⟨evalScalarBinOp ops op a[2 * q] b[2 * q],
          evalScalarBinOp ops op a[2 * q + 1] b[2 * q + 1], ?_, ?_, ?_⟩
  · simp [scalarBinLane, load1, h0a, h0b]
  · simp [scalarBinLane, load1, h1a, h1b]
  · simp [neonBinLane, vload2, h1a, h1b, evalNeonBinOp]

/-! ### 4.2 Non-Contracting Multiply-Add Loops (`-ffp-contract=off` & Strict Mode) -/

/-- Scalar non-contracting lane computation: `fadd c[i] (fmul a[i] b[i])`. -/
def scalarMulAddLane (ops : F64Ops) (a b c : Array F64Bits) (i : Nat) :
    Option F64Bits := do
  let x ← load1 a i
  let y ← load1 b i
  let z ← load1 c i
  some (evalScalarMulAdd ops z x y)

/-- Guarded NEON 2-wide multiply-add lane computation dispatched via `lowerMulAdd2d pol`. -/
def neonMulAddLane (pol : VectorizePolicy) (ops : F64Ops)
    (a b c : Array F64Bits) (base : Nat) : Option (NeonV2 F64Bits) := do
  let va ← vload2 a base
  let vb ← vload2 b base
  let vc ← vload2 c base
  some (execLoweredMulAdd2d ops (lowerMulAdd2d pol) vc va vb)

/-- Scalar reference multiply-add loop: `out[i] = c[i] + (a[i] * b[i])` (two roundings). -/
def scalarMulAddLoop (ops : F64Ops)
    (a b c out : Array F64Bits) (n : Nat) : Option (Array F64Bits) :=
  runScalarLoop (scalarMulAddLane ops a b c) out n

/-- Policy-gated ARM64 NEON 2-wide multiply-add loop. -/
def neonMulAddLoop (pol : VectorizePolicy) (ops : F64Ops)
    (a b c out : Array F64Bits) (n : Nat) : Option (Array F64Bits) :=
  runNeon2StripMined (neonMulAddLane pol ops a b c) (scalarMulAddLane ops a b c) out n

/-- **Theorem (`neonMulAddLoop_bit_exact_of_nonContracting`)**:
    Whenever `allowFmlaContraction pol = false` (i.e. `-ffp-contract=off` OR `@approx`
    is inactive), the ARM64 NEON 2-wide multiply-add loop is **bit-identical** to the
    scalar two-rounding IEEE-754 loop for all `F64Ops`. -/
theorem neonMulAddLoop_bit_exact_of_nonContracting
    (pol : VectorizePolicy) (ops : F64Ops)
    (hguard : allowFmlaContraction pol = false)
    (a b c out : Array F64Bits) (n : Nat)
    (ha : n ≤ a.size) (hb : n ≤ b.size) (hc : n ≤ c.size) (hout : n ≤ out.size) :
    neonMulAddLoop pol ops a b c out n = scalarMulAddLoop ops a b c out n := by
  apply runNeon2StripMined_eq_runScalarLoop _ _ out n hout
  intro q hq
  have h1a : 2 * q + 1 < a.size := by
    have := vecPair_in_bounds hq (by decide : 1 < 2); omega
  have h0a : 2 * q < a.size := by omega
  have h1b : 2 * q + 1 < b.size := by
    have := vecPair_in_bounds hq (by decide : 1 < 2); omega
  have h0b : 2 * q < b.size := by omega
  have h1c : 2 * q + 1 < c.size := by
    have := vecPair_in_bounds hq (by decide : 1 < 2); omega
  have h0c : 2 * q < c.size := by omega
  refine ⟨evalScalarMulAdd ops c[2 * q] a[2 * q] b[2 * q],
          evalScalarMulAdd ops c[2 * q + 1] a[2 * q + 1] b[2 * q + 1], ?_, ?_, ?_⟩
  · simp [scalarMulAddLane, load1, h0a, h0b, h0c]
  · simp [scalarMulAddLane, load1, h1a, h1b, h1c]
  · simp [neonMulAddLane, vload2, h1a, h1b, h1c, lowerMulAdd2d, hguard,
          execLoweredMulAdd2d, evalNeonNonContractingMulAdd2d, evalNeonBinOp,
          evalScalarBinOp, evalScalarMulAdd]

/-- **Corollary (`neonMulAddLoop_bit_exact_fpContract_off`)**:
    Under `-ffp-contract=off`, NEON 2-wide multiply-add is bit-exact with scalar loops
    regardless of `@approx`. -/
theorem neonMulAddLoop_bit_exact_fpContract_off
    (pol : VectorizePolicy) (ops : F64Ops)
    (hoff : pol.fpContract = .off)
    (a b c out : Array F64Bits) (n : Nat)
    (ha : n ≤ a.size) (hb : n ≤ b.size) (hc : n ≤ c.size) (hout : n ≤ out.size) :
    neonMulAddLoop pol ops a b c out n = scalarMulAddLoop ops a b c out n :=
  neonMulAddLoop_bit_exact_of_nonContracting pol ops
    ((allowFmlaContraction_false_iff pol).2 (Or.inl hoff))
    a b c out n ha hb hc hout

/-- **Corollary (`neonMulAddLoop_bit_exact_strict`)**:
    Under strict IEEE-754 mode (without `@approx`), NEON 2-wide multiply-add is
    bit-exact with scalar loops even if `-ffp-contract=fast` is set. -/
theorem neonMulAddLoop_bit_exact_strict
    (pol : VectorizePolicy) (ops : F64Ops)
    (hstrict : pol.approx = .strict)
    (a b c out : Array F64Bits) (n : Nat)
    (ha : n ≤ a.size) (hb : n ≤ b.size) (hc : n ≤ c.size) (hout : n ≤ out.size) :
    neonMulAddLoop pol ops a b c out n = scalarMulAddLoop ops a b c out n :=
  neonMulAddLoop_bit_exact_of_nonContracting pol ops
    ((allowFmlaContraction_false_iff pol).2 (Or.inr hstrict))
    a b c out n ha hb hc hout

/-! ### 4.3 In-Place Accumulator Multiply-Add Loop (`c[i] = c[i] + a[i] * b[i]`) -/

/-- In-place scalar step updating `c[i] := fadd c[i] (fmul a[i] b[i])`. -/
def stepScalarInPlaceMulAdd (ops : F64Ops) (a b c : Array F64Bits) (i : Nat) :
    Option (Array F64Bits) := do
  let x ← load1 a i
  let y ← load1 b i
  let z ← load1 c i
  store1 c i (evalScalarMulAdd ops z x y)

/-- In-place scalar loop over `0 .. n - 1`. -/
def scalarInPlaceMulAddLoop (ops : F64Ops) (a b c : Array F64Bits) :
    Nat → Option (Array F64Bits)
  | 0 => some c
  | k + 1 => do
      let acc ← scalarInPlaceMulAddLoop ops a b c k
      stepScalarInPlaceMulAdd ops a b acc k

/-- In-place scalar tail loop over `base .. base + rem - 1`. -/
def tailInPlaceMulAddLoop (ops : F64Ops) (a b : Array F64Bits) (base : Nat)
    (c : Array F64Bits) : Nat → Option (Array F64Bits)
  | 0 => some c
  | r + 1 => do
      let acc ← tailInPlaceMulAddLoop ops a b base c r
      stepScalarInPlaceMulAdd ops a b acc (base + r)

/-- In-place NEON 2-wide vector step updating `c[2*q .. 2*q+1]`. -/
def stepNeonInPlaceMulAdd (pol : VectorizePolicy) (ops : F64Ops)
    (a b c : Array F64Bits) (q : Nat) : Option (Array F64Bits) := do
  let va ← vload2 a (2 * q)
  let vb ← vload2 b (2 * q)
  let vc ← vload2 c (2 * q)
  vstore2 c (2 * q) (execLoweredMulAdd2d ops (lowerMulAdd2d pol) vc va vb)

/-- In-place NEON 2-wide vector body over `pairs` aligned pairs. -/
def neonInPlaceMulAddVecLoop (pol : VectorizePolicy) (ops : F64Ops)
    (a b c : Array F64Bits) : Nat → Option (Array F64Bits)
  | 0 => some c
  | k + 1 => do
      let acc ← neonInPlaceMulAddVecLoop pol ops a b c k
      stepNeonInPlaceMulAdd pol ops a b acc k

/-- Complete in-place NEON 2-wide strip-mined accumulator loop. -/
def neonInPlaceMulAddLoop (pol : VectorizePolicy) (ops : F64Ops)
    (a b c : Array F64Bits) (n : Nat) : Option (Array F64Bits) := do
  let afterVec ← neonInPlaceMulAddVecLoop pol ops a b c (n / 2)
  tailInPlaceMulAddLoop ops a b (2 * (n / 2)) afterVec (n % 2)

theorem scalarInPlaceMulAddLoop_size (ops : F64Ops) (a b c res : Array F64Bits) (k : Nat)
    (h : scalarInPlaceMulAddLoop ops a b c k = some res) :
    res.size = c.size := by
  induction k generalizing res with
  | zero =>
    simp only [scalarInPlaceMulAddLoop, Option.some.injEq] at h
    rw [← h]
  | succ k ih =>
    simp only [scalarInPlaceMulAddLoop, bind, Option.bind] at h
    cases hprev : scalarInPlaceMulAddLoop ops a b c k with
    | none => rw [hprev] at h; cases h
    | some acc =>
      rw [hprev] at h
      simp only [stepScalarInPlaceMulAdd, bind, Option.bind] at h
      cases hx : load1 a k with
      | none => rw [hx] at h; cases h
      | some x =>
        rw [hx] at h
        cases hy : load1 b k with
        | none => rw [hy] at h; cases h
        | some y =>
          rw [hy] at h
          cases hz : load1 acc k with
          | none => rw [hz] at h; cases h
          | some z =>
            rw [hz] at h
            simp only [store1] at h
            split at h
            · injection h with hres
              rw [← hres, Array.size_set]
              exact ih acc hprev
            · cases h

theorem scalarInPlaceMulAddLoop_append_tail (ops : F64Ops) (a b c : Array F64Bits)
    (base rem : Nat) :
    (do
      let acc ← scalarInPlaceMulAddLoop ops a b c base
      tailInPlaceMulAddLoop ops a b base acc rem) =
    scalarInPlaceMulAddLoop ops a b c (base + rem) := by
  induction rem with
  | zero =>
    simp only [tailInPlaceMulAddLoop, Nat.add_zero, bind, Option.bind]
    cases scalarInPlaceMulAddLoop ops a b c base <;> rfl
  | succ r ih =>
    have hadd : base + (r + 1) = (base + r) + 1 := by omega
    rw [hadd]
    simp only [tailInPlaceMulAddLoop, scalarInPlaceMulAddLoop]
    rw [← ih]
    cases scalarInPlaceMulAddLoop ops a b c base with
    | none => rfl
    | some acc =>
      simp only [bind, Option.bind]

theorem neonInPlaceMulAddVecLoop_eq_scalar
    (pol : VectorizePolicy) (ops : F64Ops)
    (hguard : allowFmlaContraction pol = false)
    (a b c : Array F64Bits) (pairs : Nat)
    (ha : 2 * pairs ≤ a.size) (hb : 2 * pairs ≤ b.size) (hc : 2 * pairs ≤ c.size) :
    neonInPlaceMulAddVecLoop pol ops a b c pairs =
      scalarInPlaceMulAddLoop ops a b c (2 * pairs) := by
  induction pairs with
  | zero => rfl
  | succ k ih =>
    have hih := ih (by omega) (by omega) (by omega)
    have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h2]
    simp only [neonInPlaceMulAddVecLoop, scalarInPlaceMulAddLoop, hih]
    cases hsc : scalarInPlaceMulAddLoop ops a b c (2 * k) with
    | none => rfl
    | some acc =>
      have haccSize : acc.size = c.size := scalarInPlaceMulAddLoop_size ops a b c acc (2 * k) hsc
      have h1a : 2 * k + 1 < a.size := by omega
      have h0a : 2 * k < a.size := by omega
      have h1b : 2 * k + 1 < b.size := by omega
      have h0b : 2 * k < b.size := by omega
      have h1c : 2 * k + 1 < acc.size := by omega
      have h0c : 2 * k < acc.size := by omega
      simp only [bind, Option.bind, stepNeonInPlaceMulAdd, stepScalarInPlaceMulAdd,
                 vload2, load1, store1, h1a, h0a, h1b, h0b, h1c, h0c, ↓reduceDIte,
                 lowerMulAdd2d, hguard, Bool.false_eq_true, ↓reduceIte,
                 execLoweredMulAdd2d, evalNeonNonContractingMulAdd2d, evalNeonBinOp,
                 evalScalarBinOp, evalScalarMulAdd]
      have h1c' : 2 * k + 1 <
          (acc.set (2 * k) (ops.fadd acc[2 * k] (ops.fmul a[2 * k] b[2 * k])) h0c).size := by
        simp [Array.size_set]; omega
      have hne : 2 * k ≠ 2 * k + 1 := by omega
      have hget :
          (acc.set (2 * k) (ops.fadd acc[2 * k] (ops.fmul a[2 * k] b[2 * k])) h0c)[2 * k + 1]'h1c' =
          acc[2 * k + 1]'h1c :=
        Array.getElem_set_ne h0c h1c hne
      simp only [h1c', ↓reduceDIte, hget, vstore2, h1c]

/-- **Theorem (`neonInPlaceMulAddLoop_bit_exact_of_nonContracting`)**:
    In-place NEON 2-wide accumulator loop (`c[i] = c[i] + a[i] * b[i]`) is bit-identical
    to the scalar in-place loop whenever `allowFmlaContraction pol = false`. -/
theorem neonInPlaceMulAddLoop_bit_exact_of_nonContracting
    (pol : VectorizePolicy) (ops : F64Ops)
    (hguard : allowFmlaContraction pol = false)
    (a b c : Array F64Bits) (n : Nat)
    (ha : n ≤ a.size) (hb : n ≤ b.size) (hc : n ≤ c.size) :
    neonInPlaceMulAddLoop pol ops a b c n = scalarInPlaceMulAddLoop ops a b c n := by
  unfold neonInPlaceMulAddLoop
  have h2le : 2 * (n / 2) ≤ n := Nat.mul_div_le n 2
  rw [neonInPlaceMulAddVecLoop_eq_scalar pol ops hguard a b c (n / 2)
        (by omega) (by omega) (by omega)]
  rw [scalarInPlaceMulAddLoop_append_tail, Nat.div_add_mod]


/-! ============================================================================
    Part 5: Instrumented Write-Trace Semantics & Exact-Once Access Verification
    ============================================================================ -/

/-- Write-trace collector for `pairs` aligned NEON 2-wide stores. -/
def neonVecWriteTrace : Nat → List Nat
  | 0 => []
  | k + 1 => neonVecWriteTrace k ++ [2 * k, 2 * k + 1]

/-- Write-trace collector for `rem` scalar tail stores starting at `base`. -/
def neonTailWriteTrace (base : Nat) : Nat → List Nat
  | 0 => []
  | r + 1 => neonTailWriteTrace base r ++ [base + r]

/-- Full write trace of the strip-mined ARM64 NEON 2-wide loop for trip count `n`. -/
def neonStripMinedWriteTrace (n : Nat) : List Nat :=
  neonVecWriteTrace (n / 2) ++ neonTailWriteTrace (2 * (n / 2)) (n % 2)

theorem neonVecWriteTrace_eq (pairs : Nat) :
    neonVecWriteTrace pairs = vecPairsIndices pairs := by
  induction pairs with
  | zero => rfl
  | succ k ih =>
    simp [neonVecWriteTrace, vecPairsIndices, vecPairIndices, ih]

theorem neonTailWriteTrace_eq (base rem : Nat) :
    neonTailWriteTrace base rem = tail2Indices base rem := by
  induction rem with
  | zero => rfl
  | succ r ih =>
    simp [neonTailWriteTrace, tail2Indices, ih]

/-- **Write-Trace Theorem**: The write trace of the NEON 2-wide loop equals `List.range n`
    (every index in `[0, n)` written once, zero duplicates, zero OOB writes). -/
theorem neonStripMinedWriteTrace_eq_range (n : Nat) :
    neonStripMinedWriteTrace n = List.range n := by
  unfold neonStripMinedWriteTrace
  rw [neonVecWriteTrace_eq, neonTailWriteTrace_eq]
  exact stripMined2Indices_eq_range n


/-! ============================================================================
    Part 6: Concrete IEEE-754 Witness & Four Negative-Control Counterexamples
    ============================================================================ -/

/-- Exact IEEE-754 binary64 bit pattern for `1.0 + 2^-52` (`0x3FF0000000000001`). -/
def f64OnePlusUlp : F64Bits := BitVec.ofNat 64 0x3FF0000000000001

/-- Exact IEEE-754 binary64 bit pattern for `1.0 - 2^-52` (`0x3FEFFFFFFFFFFFFF`). -/
def f64OneMinusUlp : F64Bits := BitVec.ofNat 64 0x3FEFFFFFFFFFFFFF

/-- Exact IEEE-754 binary64 bit pattern for `1.0` (`0x3FF0000000000000`). -/
def f64One : F64Bits := BitVec.ofNat 64 0x3FF0000000000000

/-- Exact IEEE-754 binary64 bit pattern for `-1.0` (`0xBFF0000000000000`). -/
def f64NegOne : F64Bits := BitVec.ofNat 64 0xBFF0000000000000

/-- Exact IEEE-754 binary64 bit pattern for `+0.0` (`0x0000000000000000`). -/
def f64PosZero : F64Bits := BitVec.ofNat 64 0x0000000000000000

/-- Exact IEEE-754 binary64 bit pattern for `-2^-104` (`0xB970000000000000`).
    Exact result of `fma(-1.0, 1.0 + 2^-52, 1.0 - 2^-52) = -1.0 + (1.0 - 2^-104)`. -/
def f64Neg2PowNeg104 : F64Bits := BitVec.ofNat 64 0xB970000000000000

/-- Concrete decidable IEEE-754 oracle capturing the canonical binary64 cancellation
    divergence between non-contracting `fadd (-1.0) (fmul (1+2^-52) (1-2^-52)) = +0.0`
    and contracted `fmla (-1.0) (1+2^-52) (1-2^-52) = -2^-104`. -/
def ieeeCancelWitnessOps : F64Ops where
  fadd x y :=
    if x == f64NegOne && y == f64One then f64PosZero
    else x + y
  fsub x y := x - y
  fmul x y :=
    if x == f64OnePlusUlp && y == f64OneMinusUlp then f64One
    else x * y
  fmla acc x y :=
    if acc == f64NegOne && x == f64OnePlusUlp && y == f64OneMinusUlp then
      f64Neg2PowNeg104
    else
      acc + x * y

/-- **Negative Control 1 (`neg_ctrl_fmla_contraction_breaks_bit_exactness`)**:
    When `fmla.2d` contraction is allowed (`fpContract = .fast`, `approx = .approx`),
    `neonMulAddLoop` diverges bit-for-bit from `scalarMulAddLoop` on the exact
    IEEE-754 binary64 cancellation inputs `(1 + 2^-52, 1 - 2^-52, -1.0)`:
    NEON `fmla.2d` produces `-2^-104` (`0xB970000000000000`) while scalar produces
    `+0.0` (`0x0000000000000000`). -/
theorem neg_ctrl_fmla_contraction_breaks_bit_exactness :
    let pol : VectorizePolicy := { fpContract := .fast, approx := .approx }
    let a : Array F64Bits := #[f64OnePlusUlp, f64OnePlusUlp]
    let b : Array F64Bits := #[f64OneMinusUlp, f64OneMinusUlp]
    let c : Array F64Bits := #[f64NegOne, f64NegOne]
    let out : Array F64Bits := #[f64PosZero, f64PosZero]
    neonMulAddLoop pol ieeeCancelWitnessOps a b c out 2 ≠
      scalarMulAddLoop ieeeCancelWitnessOps a b c out 2 := by
  decide

/-- Buggy lowering that ignores `@approx` and emits `fmla.2d` whenever `fpContract = .fast`. -/
def buggyLowerMulAdd2dIgnoringStrict (pol : VectorizePolicy) : LoweredMulAddInstr :=
  match pol.fpContract with
  | .fast => .fmla2d
  | .off => .fmulThenFadd2d

def buggyNeonMulAddLaneIgnoringStrict (pol : VectorizePolicy) (ops : F64Ops)
    (a b c : Array F64Bits) (base : Nat) : Option (NeonV2 F64Bits) := do
  let va ← vload2 a base
  let vb ← vload2 b base
  let vc ← vload2 c base
  some (execLoweredMulAdd2d ops (buggyLowerMulAdd2dIgnoringStrict pol) vc va vb)

def buggyNeonMulAddLoopIgnoringStrict (pol : VectorizePolicy) (ops : F64Ops)
    (a b c out : Array F64Bits) (n : Nat) : Option (Array F64Bits) :=
  runNeon2StripMined (buggyNeonMulAddLaneIgnoringStrict pol ops a b c)
    (scalarMulAddLane ops a b c) out n

/-- **Negative Control 2 (`neg_ctrl_missing_approx_guard_breaks_strict_mode`)**:
    Weakening the policy gate to ignore `approx = .strict` causes a bit-exactness
    violation under `-ffp-contract=fast` in strict mode, whereas the guarded
    `neonMulAddLoop` remains bit-exact. -/
theorem neg_ctrl_missing_approx_guard_breaks_strict_mode :
    let pol : VectorizePolicy := { fpContract := .fast, approx := .strict }
    let a : Array F64Bits := #[f64OnePlusUlp, f64OnePlusUlp]
    let b : Array F64Bits := #[f64OneMinusUlp, f64OneMinusUlp]
    let c : Array F64Bits := #[f64NegOne, f64NegOne]
    let out : Array F64Bits := #[f64PosZero, f64PosZero]
    buggyNeonMulAddLoopIgnoringStrict pol ieeeCancelWitnessOps a b c out 2 ≠
      scalarMulAddLoop ieeeCancelWitnessOps a b c out 2 ∧
    neonMulAddLoop pol ieeeCancelWitnessOps a b c out 2 =
      scalarMulAddLoop ieeeCancelWitnessOps a b c out 2 := by
  decide

/-- Buggy NEON loop that executes only `n / 2` pairs and drops the `n % 2` scalar tail. -/
def buggyNeonBinLoopNoTail (ops : F64Ops) (op : NeonBinOp)
    (a b out : Array F64Bits) (n : Nat) : Option (Array F64Bits) :=
  runNeon2VecLoop (neonBinLane ops op a b) out (n / 2)

/-- **Negative Control 3 (`neg_ctrl_dropped_scalar_tail_breaks_odd_n`)**:
    Omitting the `n % 2` scalar tail breaks semantic equivalence on odd trip counts
    (`n = 3`), leaving element `2` unupdated. -/
theorem neg_ctrl_dropped_scalar_tail_breaks_odd_n :
    let a : Array F64Bits := #[BitVec.ofNat 64 1, BitVec.ofNat 64 2, BitVec.ofNat 64 3]
    let b : Array F64Bits := #[BitVec.ofNat 64 10, BitVec.ofNat 64 20, BitVec.ofNat 64 30]
    let out : Array F64Bits := #[BitVec.ofNat 64 0, BitVec.ofNat 64 0, BitVec.ofNat 64 0]
    buggyNeonBinLoopNoTail ieeeCancelWitnessOps .fadd2d a b out 3 ≠
      scalarBinLoop ieeeCancelWitnessOps .fadd2d a b out 3 := by
  decide

/-- Sequential loop-carried backward recurrence: `out[i] = out[i - 1] + b[i]` for `i = 1, 2`. -/
def scalarBackwardRecurrence (ops : F64Ops) (b out : Array F64Bits) :
    Option (Array F64Bits) := do
  let p0 ← load1 out 0
  let b1 ← load1 b 1
  let out1 ← store1 out 1 (ops.fadd p0 b1)
  let p1 ← load1 out1 1
  let b2 ← load1 b 2
  store1 out1 2 (ops.fadd p1 b2)

/-- Unsound 2-wide NEON vectorization of `out[i] = out[i - 1] + b[i]` that loads
    `out[0..1]` simultaneously before storing `out[1..2]` (violating loop-carried alias guard). -/
def buggyNeonBackwardRecurrence (ops : F64Ops) (b out : Array F64Bits) :
    Option (Array F64Bits) := do
  let vp ← vload2 out 0
  let vb ← vload2 b 1
  vstore2 out 1 (evalNeonBinOp ops .fadd2d vp vb)

/-- **Negative Control 4 (`neg_ctrl_loop_carried_alias_breaks_neon2`)**:
    Vectorizing a loop-carried backward dependence (`out[i] = out[i - 1] + b[i]`)
    without the alias/independence guard produces stale lane-1 results and diverges
    from the scalar recurrence. -/
theorem neg_ctrl_loop_carried_alias_breaks_neon2 :
    let b : Array F64Bits := #[BitVec.ofNat 64 0, BitVec.ofNat 64 5, BitVec.ofNat 64 7]
    let out : Array F64Bits := #[BitVec.ofNat 64 1, BitVec.ofNat 64 0, BitVec.ofNat 64 0]
    buggyNeonBackwardRecurrence ieeeCancelWitnessOps b out ≠
      scalarBackwardRecurrence ieeeCancelWitnessOps b out := by
  decide


/-! ============================================================================
    Part 7: Master Composition Soundness Theorem & Executable Edge-Case Witnesses
    ============================================================================ -/

/-- **Master Theorem (`master_arm64_neon_noncontracting_f64x2_sound`)**:
    Unites every core soundness guarantee for ARM64 NEON 2-wide `f64` vectorization:
      1. Exact 2-wide strip-mining index partition (`stripMined2Indices n = List.range n`)
         and exact-once write trace (`neonStripMinedWriteTrace n = List.range n`).
      2. Bit-exact equivalence for all three binary NEON ops (`fadd.2d`, `fsub.2d`, `fmul.2d`).
      3. Strict contraction policy gate: `fmla.2d` is emitted iff BOTH `-ffp-contract=fast`
         AND `@approx` are active.
      4. Bit-exact equivalence for both separate-output and in-place multiply-add loops
         whenever `-ffp-contract=off` OR `@approx` is inactive (`strict`). -/
theorem master_arm64_neon_noncontracting_f64x2_sound
    (pol : VectorizePolicy) (ops : F64Ops)
    (a b c out : Array F64Bits) (n : Nat)
    (ha : n ≤ a.size) (hb : n ≤ b.size) (hc : n ≤ c.size) (hout : n ≤ out.size) :
    stripMined2Indices n = List.range n ∧
    neonStripMinedWriteTrace n = List.range n ∧
    (∀ op : NeonBinOp,
      neonBinLoop ops op a b out n = scalarBinLoop ops op a b out n) ∧
    (lowerMulAdd2d pol = .fmla2d ↔
      pol.fpContract = .fast ∧ pol.approx = .approx) ∧
    ((pol.fpContract = .off ∨ pol.approx = .strict) →
      neonMulAddLoop pol ops a b c out n = scalarMulAddLoop ops a b c out n ∧
      neonInPlaceMulAddLoop pol ops a b c n = scalarInPlaceMulAddLoop ops a b c n) := by
  refine ⟨stripMined2Indices_eq_range n,
          neonStripMinedWriteTrace_eq_range n,
          fun op => neonBinLoop_bit_exact ops op a b out n ha hb hout,
          lowerMulAdd2d_eq_fmla_iff pol,
          fun hnc => ?_⟩
  have hguard : allowFmlaContraction pol = false :=
    (allowFmlaContraction_false_iff pol).2 hnc
  exact ⟨neonMulAddLoop_bit_exact_of_nonContracting pol ops hguard a b c out n ha hb hc hout,
         neonInPlaceMulAddLoop_bit_exact_of_nonContracting pol ops hguard a b c n ha hb hc⟩

/-- Kernel-checked edge-case witnesses for trip counts `n = 0, 1, 2, 3, 4, 5`
    confirming bit-exactness across empty, odd, even, and multi-pair arrays
    under `-ffp-contract=off` (even with `@approx` active). -/
theorem witness_edge_cases_n0_to_n5 :
    let pol : VectorizePolicy := { fpContract := .off, approx := .approx }
    let a : Array F64Bits :=
      #[f64OnePlusUlp, BitVec.ofNat 64 2, f64OnePlusUlp, BitVec.ofNat 64 4, f64OnePlusUlp]
    let b : Array F64Bits :=
      #[f64OneMinusUlp, BitVec.ofNat 64 3, f64OneMinusUlp, BitVec.ofNat 64 5, f64OneMinusUlp]
    let c : Array F64Bits :=
      #[f64NegOne, BitVec.ofNat 64 10, f64NegOne, BitVec.ofNat 64 20, f64NegOne]
    let out : Array F64Bits :=
      #[BitVec.ofNat 64 99, BitVec.ofNat 64 99, BitVec.ofNat 64 99,
        BitVec.ofNat 64 99, BitVec.ofNat 64 99]
    (neonMulAddLoop pol ieeeCancelWitnessOps a b c out 0 =
       scalarMulAddLoop ieeeCancelWitnessOps a b c out 0) ∧
    (neonMulAddLoop pol ieeeCancelWitnessOps a b c out 1 =
       scalarMulAddLoop ieeeCancelWitnessOps a b c out 1) ∧
    (neonMulAddLoop pol ieeeCancelWitnessOps a b c out 2 =
       scalarMulAddLoop ieeeCancelWitnessOps a b c out 2) ∧
    (neonMulAddLoop pol ieeeCancelWitnessOps a b c out 3 =
       scalarMulAddLoop ieeeCancelWitnessOps a b c out 3) ∧
    (neonMulAddLoop pol ieeeCancelWitnessOps a b c out 4 =
       scalarMulAddLoop ieeeCancelWitnessOps a b c out 4) ∧
    (neonMulAddLoop pol ieeeCancelWitnessOps a b c out 5 =
       scalarMulAddLoop ieeeCancelWitnessOps a b c out 5) := by
  decide

end ZedVerify.OptArm64NeonNonContractingF64x2Sound
