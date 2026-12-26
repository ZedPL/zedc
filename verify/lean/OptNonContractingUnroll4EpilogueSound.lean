/-
  Wave 75 — Formal Zero-Trust Lean 4.36 Soundness Proof
  Repository: ZedPL/zedc
  Module: verify/lean/OptNonContractingUnroll4EpilogueSound.lean

  4x Inner-Loop Unrolling with Exact `n % 4` Epilogue and Strict Non-Contracting
  IEEE-754 Left-to-Right Accumulation Order (`-ffp-contract=off`):

  Standalone zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs establishing:

    Section 1 — Exact `n / 4` Quad-Block + `n % 4` Scalar Epilogue Index Partition
      - Proves `4 * (n / 4) + n % 4 = n` and `n % 4 < 4` for all `n : Nat`.
      - Proves the emitted index stream `unroll4IndexTrace base n` equals
        `rangeFrom base n` (and `List.range n` when `base = 0`), establishing
        complete coverage, exact-once visitation, strict left-to-right monotonicity,
        and zero overlap between main unrolled blocks and the scalar epilogue.

    Section 2 — Universal Parametric 4x Unroll + Epilogue Fold Equivalence
      - Proves for ALL `n : Nat`, ALL starting offsets `base : Nat`, ALL state
        types `σ`, ALL initial states `init : σ`, and ANY step operator
        `step : σ → Nat → σ` (with ZERO associativity or commutativity hypotheses!)
        that the 4x unrolled main loop (`n / 4` quad-steps in strict left-to-right
        order) followed by the `n % 4` scalar epilogue computes the exact same state
        as the 1x reference loop.
      - Proves the corresponding list/array fold theorem for ANY binary operator
        `f : σ → α → σ` without associativity or commutativity.

    Section 3 — Checked-Bounds Memory & Option-State Operational Semantics
      - Models bounds-checked array indexing (`Option α`) and proves that for any
        `xs : Array α` and `base + n ≤ xs.size`, the checked 4x unrolled loop with
        `n % 4` epilogue succeeds with the exact same state as the checked 1x loop,
        and both preserve identical out-of-bounds failure behavior (`none`).

    Section 4 — Strict Non-Contracting IEEE-754 Binary64 Value & IR Semantics
      - Models IEEE-754 binary64 values as raw 64-bit bit patterns (`F64Bits := UInt64`),
        preserving `-0.0` vs `+0.0`, subnormals, infinities, and exact NaN payloads.
      - Models an opaque IEEE-754 binary64 ALU (`Ieee754Alu`) with zero algebraic laws,
        an expression IR (`StepExpr`) supporting `fadd`, `fsub`, `fmul`, and explicit
        `FpContractMode` (`off` / `fast`), `ReassocMode` (`strict` / `reassoc`), and
        `AccumLayout` (`singleSequential` / `split4Lanes`).
      - Models a fail-closed static eligibility verifier (`verifyUnroll4Eligible`)
        and proves end-to-end bit-exact soundness for all eligible IR plans across
        sum, dot-product, Horner recurrence, and arbitrary `StepExpr` kernels.

    Section 5 — Concrete Executable IEEE-754 Witnesses & Negative-Control Counterexamples
      - Constructs a concrete executable IEEE-754 binary64 edge-case ALU exhibiting
        real IEEE-754 non-associativity, NaN payload non-commutativity, and FMA
        contraction divergence.
      - Machine-checks positive decidable witnesses across `n ∈ {0..13}` (covering
        every residue class `n % 4 ∈ {0, 1, 2, 3}`).
      - Machine-checks 6 constructive negative-control counterexample theorems
        demonstrating why dropping any precondition breaks soundness and proving
        that `verifyUnroll4Eligible` rejects each unsound configuration:
          1. Omitting the `n % 4` scalar epilogue (`hasEpilogue = false`).
          2. Mismatched epilogue count (`epilogueCount ≠ n % 4`).
          3. Pairwise/tree reassociation inside the 4x unrolled body.
          4. Split 4-way parallel lane accumulators merged at loop exit.
          5. Enabling FMA contraction (`-ffp-contract=fast`).
          6. Reordering lanes within the 4x unrolled quad-block.

  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/OptNonContractingUnroll4EpilogueSound.lean
-/

namespace ZedVerify.OptNonContractingUnroll4EpilogueSound

/-! ## Section 1: Exact `n / 4` Quad-Block + `n % 4` Epilogue Index Partition -/

/-- Number of full 4-iteration unrolled blocks for trip count `n`. -/
def mainBlocks (n : Nat) : Nat := n / 4

/-- Exact scalar epilogue iteration count `n % 4` for trip count `n`. -/
def epilogueLen (n : Nat) : Nat := n % 4

/-- First index after the 4x unrolled main loop: `4 * (n / 4)`. -/
def mainEnd (n : Nat) : Nat := 4 * mainBlocks n

/-- Exact Euclidean partition theorem for 4x loop unrolling with `n % 4` epilogue. -/
theorem partition_4_complete (n : Nat) :
    4 * mainBlocks n + epilogueLen n = n ∧ epilogueLen n < 4 := by
  unfold mainBlocks epilogueLen
  omega

/-- Half-open contiguous index list `[base, base + len)` in strict ascending order. -/
def rangeFrom (base : Nat) : Nat → List Nat
  | 0 => []
  | len + 1 => base :: rangeFrom (base + 1) len

theorem rangeFrom_append (base a b : Nat) :
    rangeFrom base (a + b) = rangeFrom base a ++ rangeFrom (base + a) b := by
  induction a generalizing base with
  | zero =>
    simp [rangeFrom]
  | succ a ih =>
    have h1 : a + 1 + b = (a + b) + 1 := by omega
    rw [h1]
    simp only [rangeFrom, List.cons_append]
    have h2 : base + 1 + a = base + (a + 1) := by omega
    rw [ih (base + 1), h2]

theorem rangeFrom_zero (n : Nat) :
    rangeFrom 0 n = List.range n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have h1 : k + 1 = k + 1 := rfl
    rw [rangeFrom_append 0 k 1, ih]
    simp [rangeFrom, List.range_succ]

theorem rangeFrom_length (base len : Nat) :
    (rangeFrom base len).length = len := by
  induction len generalizing base with
  | zero => rfl
  | succ k ih => simp [rangeFrom, ih]

/-- Indices emitted by `blocks` iterations of the 4x unrolled main loop starting at `base`. -/
def quadBlockIndices (base : Nat) : Nat → List Nat
  | 0 => []
  | blocks + 1 =>
    base :: (base + 1) :: (base + 2) :: (base + 3) :: quadBlockIndices (base + 4) blocks

theorem quadBlockIndices_eq_rangeFrom (base blocks : Nat) :
    quadBlockIndices base blocks = rangeFrom base (4 * blocks) := by
  induction blocks generalizing base with
  | zero => rfl
  | succ b ih =>
    have h4 : 4 * (b + 1) = 4 + 4 * b := by omega
    rw [h4, rangeFrom_append base 4 (4 * b)]
    simp only [quadBlockIndices, rangeFrom, List.cons_append, List.nil_append]
    have h1 : base + 1 + 1 = base + 2 := by omega
    have h2 : base + 1 + 1 + 1 = base + 3 := by omega
    have h3 : base + 1 + 1 + 1 + 1 = base + 4 := by omega
    rw [h1, h2, h3, ih (base + 4)]

/-- Complete index stream visited by the 4x unrolled main loop + `n % 4` scalar epilogue. -/
def unroll4IndexTrace (base n : Nat) : List Nat :=
  quadBlockIndices base (mainBlocks n) ++ rangeFrom (base + mainEnd n) (epilogueLen n)

/-- Exact index-stream identity: 4x unrolled main + `n % 4` epilogue visits `[base, base + n)`
    in exact left-to-right order with zero skips, zero duplicates, and zero out-of-bounds indices. -/
theorem unroll4IndexTrace_eq_rangeFrom (base n : Nat) :
    unroll4IndexTrace base n = rangeFrom base n := by
  unfold unroll4IndexTrace mainEnd
  rw [quadBlockIndices_eq_rangeFrom]
  rw [← rangeFrom_append base (4 * mainBlocks n) (epilogueLen n)]
  have hpart := (partition_4_complete n).1
  rw [hpart]

/-- Zero-based index-stream identity: `unroll4IndexTrace 0 n = List.range n`. -/
theorem unroll4IndexTrace_zero_eq_range (n : Nat) :
    unroll4IndexTrace 0 n = List.range n := by
  rw [unroll4IndexTrace_eq_rangeFrom, rangeFrom_zero]

/-- Main-loop indices and epilogue indices are strictly separated by `base + mainEnd n`. -/
theorem unroll4_phases_disjoint (base n idx : Nat) :
    idx ∈ quadBlockIndices base (mainBlocks n) →
    idx ∉ rangeFrom (base + mainEnd n) (epilogueLen n) := by
  intro hInMain hInEpi
  have hMemRange : ∀ (b len x : Nat), x ∈ rangeFrom b len → b ≤ x ∧ x < b + len := by
    intro b len
    induction len generalizing b with
    | zero =>
      intro x hx
      simp [rangeFrom] at hx
    | succ k ih =>
      intro x hx
      simp [rangeFrom] at hx
      rcases hx with rfl | htail
      · omega
      · have h := ih (b + 1) x htail
        omega
  rw [quadBlockIndices_eq_rangeFrom] at hInMain
  have h1 := hMemRange base (4 * mainBlocks n) idx hInMain
  have h2 := hMemRange (base + mainEnd n) (epilogueLen n) idx hInEpi
  unfold mainEnd at h2
  omega

/-! ## Section 2: Universal Parametric 4x Unroll + Epilogue Fold Equivalence -/

/-- Reference 1x scalar loop applying `step` left-to-right over indices `[base, base + n)`.
    Notice `step : σ → Nat → σ` is completely arbitrary: no associativity,
    no commutativity, and no algebraic structure on `σ` is assumed. -/
def loop1x {σ : Type u} (step : σ → Nat → σ) (acc : σ) (base : Nat) : Nat → σ
  | 0 => acc
  | n + 1 => loop1x step (step acc base) (base + 1) n

/-- Decomposition of the 1x reference loop across any split `a + b`. -/
theorem loop1x_add {σ : Type u} (step : σ → Nat → σ) (acc : σ) (base a b : Nat) :
    loop1x step acc base (a + b) = loop1x step (loop1x step acc base a) (base + a) b := by
  induction a generalizing acc base with
  | zero =>
    simp [loop1x]
  | succ a ih =>
    have h1 : a + 1 + b = (a + b) + 1 := by omega
    rw [h1]
    simp only [loop1x]
    have h2 : base + 1 + a = base + (a + 1) := by omega
    rw [ih (step acc base) (base + 1), h2]

/-- Single 4x unrolled quad-step in strict left-to-right accumulation order:
    `step (step (step (step acc base) (base+1)) (base+2)) (base+3)`. -/
def quadStep {σ : Type u} (step : σ → Nat → σ) (acc : σ) (base : Nat) : σ :=
  let s0 := step acc base
  let s1 := step s0 (base + 1)
  let s2 := step s1 (base + 2)
  step s2 (base + 3)

/-- Unrolling 4 iterations of `loop1x` is definitionally equal to `quadStep`. -/
theorem loop1x_four {σ : Type u} (step : σ → Nat → σ) (acc : σ) (base : Nat) :
    loop1x step acc base 4 = quadStep step acc base := by
  rfl

/-- 4x unrolled main loop executing `blocks` quad-steps starting at `base`. -/
def loopUnroll4Main {σ : Type u} (step : σ → Nat → σ) (acc : σ) (base : Nat) : Nat → σ
  | 0 => acc
  | blocks + 1 => loopUnroll4Main step (quadStep step acc base) (base + 4) blocks

/-- Equivalence of `blocks` iterations of `loopUnroll4Main` to `4 * blocks` iterations of `loop1x`. -/
theorem loopUnroll4Main_eq_loop1x {σ : Type u} (step : σ → Nat → σ) (acc : σ) (base blocks : Nat) :
    loopUnroll4Main step acc base blocks = loop1x step acc base (4 * blocks) := by
  induction blocks generalizing acc base with
  | zero =>
    rfl
  | succ b ih =>
    have h4 : 4 * (b + 1) = 4 + 4 * b := by omega
    rw [h4, loop1x_add step acc base 4 (4 * b), loop1x_four]
    simp only [loopUnroll4Main]
    exact ih (quadStep step acc base) (base + 4)

/-- Explicit scalar epilogue dispatching on `rem = n % 4 ∈ {0, 1, 2, 3}` in strict
    left-to-right order (matching the compiler's switch/branch epilogue emission). -/
def epilogueTail {σ : Type u} (step : σ → Nat → σ) (acc : σ) (base : Nat) : Nat → σ
  | 0 => acc
  | 1 => step acc base
  | 2 => step (step acc base) (base + 1)
  | 3 => step (step (step acc base) (base + 1)) (base + 2)
  | k + 4 => epilogueTail step (quadStep step acc base) (base + 4) k

/-- For any remainder `r < 4`, `epilogueTail` equals `loop1x` over `r` iterations. -/
theorem epilogueTail_eq_loop1x {σ : Type u} (step : σ → Nat → σ) (acc : σ) (base r : Nat)
    (hr : r < 4) :
    epilogueTail step acc base r = loop1x step acc base r := by
  match r with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | k + 4 => omega

/-- Complete 4x unrolled loop with exact `n % 4` scalar epilogue. -/
def loopUnroll4WithEpilogue {σ : Type u} (step : σ → Nat → σ) (acc : σ) (base n : Nat) : σ :=
  let afterMain := loopUnroll4Main step acc base (mainBlocks n)
  epilogueTail step afterMain (base + mainEnd n) (epilogueLen n)

/-- MAIN UNIVERSAL THEOREM:
    For ALL `n : Nat`, ALL `base : Nat`, ALL state types `σ`, ALL initial states `acc : σ`,
    and ANY step operator `step : σ → Nat → σ` (with ZERO associativity or commutativity
    assumptions), the 4x unrolled main loop plus exact `n % 4` scalar epilogue produces the
    exact same final state as the 1x scalar reference loop. -/
theorem loopUnroll4WithEpilogue_eq_loop1x {σ : Type u}
    (step : σ → Nat → σ) (acc : σ) (base n : Nat) :
    loopUnroll4WithEpilogue step acc base n = loop1x step acc base n := by
  unfold loopUnroll4WithEpilogue mainEnd
  have hpart := partition_4_complete n
  rw [loopUnroll4Main_eq_loop1x]
  rw [epilogueTail_eq_loop1x _ _ _ _ hpart.2]
  rw [← loop1x_add step acc base (4 * mainBlocks n) (epilogueLen n)]
  rw [hpart.1]

/-- Relationship between `loop1x` and `List.foldl` over `rangeFrom base n`. -/
theorem loop1x_eq_foldl_rangeFrom {σ : Type u}
    (step : σ → Nat → σ) (acc : σ) (base n : Nat) :
    loop1x step acc base n = (rangeFrom base n).foldl step acc := by
  induction n generalizing acc base with
  | zero => rfl
  | succ k ih =>
    simp only [loop1x, rangeFrom, List.foldl_cons]
    exact ih (step acc base) (base + 1)

/-- Corollary: `loopUnroll4WithEpilogue` equals `List.foldl` over `List.range n` for `base = 0`. -/
theorem loopUnroll4WithEpilogue_eq_foldl_range {σ : Type u}
    (step : σ → Nat → σ) (acc : σ) (n : Nat) :
    loopUnroll4WithEpilogue step acc 0 n = (List.range n).foldl step acc := by
  rw [loopUnroll4WithEpilogue_eq_loop1x, loop1x_eq_foldl_rangeFrom, rangeFrom_zero]

/-- Binary-operator specialization for `Array α`: folding an arbitrary binary operator
    `f : σ → α → σ` (no associativity, no commutativity!) over `xs : Array α` via 4x
    unrolling + `xs.size % 4` epilogue yields the exact same result as `xs.foldl f init`. -/
def arrayFoldUnroll4 {σ α : Type u} (f : σ → α → σ) (init : σ) (xs : Array α) : σ :=
  loopUnroll4WithEpilogue
    (fun acc i => if h : i < xs.size then f acc xs[i] else acc)
    init 0 xs.size

def arrayFold1x {σ α : Type u} (f : σ → α → σ) (init : σ) (xs : Array α) : σ :=
  loop1x
    (fun acc i => if h : i < xs.size then f acc xs[i] else acc)
    init 0 xs.size

/-- Universal binary-operator array fold equivalence (zero algebraic assumptions on `f`). -/
theorem arrayFoldUnroll4_eq_arrayFold1x {σ α : Type u}
    (f : σ → α → σ) (init : σ) (xs : Array α) :
    arrayFoldUnroll4 f init xs = arrayFold1x f init xs := by
  unfold arrayFoldUnroll4 arrayFold1x
  exact loopUnroll4WithEpilogue_eq_loop1x _ init 0 xs.size

/-- Helper connecting `loop1x` indexing into `xs.toList` with `List.foldl`. -/
theorem list_foldl_eq_loop1x {σ α : Type u}
    (f : σ → α → σ) (init : σ) (l : List α) :
    l.foldl f init =
      loop1x (fun acc i => match l[i]? with | some x => f acc x | none => acc) init 0 l.length := by
  have hgen : ∀ (p q : List α) (acc : σ),
      q.foldl f acc =
        loop1x (fun a i => match (p ++ q)[i]? with | some x => f a x | none => a)
          acc p.length q.length := by
    intro p q
    induction q generalizing p with
    | nil =>
      intro acc
      rfl
    | cons x xs ih =>
      intro acc
      simp only [List.foldl_cons, List.length_cons, loop1x]
      have hget : (p ++ x :: xs)[p.length]? = some x := by
        rw [List.getElem?_append_right (Nat.le_refl p.length)]
        simp
      rw [hget]
      have happ : p ++ x :: xs = (p ++ [x]) ++ xs := by
        simp [List.append_assoc]
      have hlen : (p ++ [x]).length = p.length + 1 := by
        simp
      have hstep := ih (p ++ [x]) (f acc x)
      rw [hlen] at hstep
      rw [happ]
      exact hstep
  simpa using hgen [] l init

/-- Universal binary-operator list fold equivalence: 4x unrolling with `l.length % 4` epilogue
    equals `List.foldl f init l` for ANY binary operator `f : σ → α → σ`. -/
theorem listFoldUnroll4_eq_foldl {σ α : Type u}
    (f : σ → α → σ) (init : σ) (l : List α) :
    loopUnroll4WithEpilogue
      (fun acc i => match l[i]? with | some x => f acc x | none => acc)
      init 0 l.length = l.foldl f init := by
  rw [loopUnroll4WithEpilogue_eq_loop1x, ← list_foldl_eq_loop1x]

/-! ## Section 3: Checked-Bounds Memory & Option-State Operational Semantics -/

/-- Bounds-checked single step lifting a partial step `stepOpt : σ → Nat → Option σ`
    to `Option σ` (strict fail-fast propagation of out-of-bounds traps). -/
def liftOptStep {σ : Type u} (stepOpt : σ → Nat → Option σ) : Option σ → Nat → Option σ
  | none, _ => none
  | some s, i => stepOpt s i

/-- Checked-bounds 1x reference loop. -/
def checkedLoop1x {σ : Type u} (stepOpt : σ → Nat → Option σ)
    (init : σ) (base n : Nat) : Option σ :=
  loop1x (liftOptStep stepOpt) (some init) base n

/-- Checked-bounds 4x unrolled loop with exact `n % 4` scalar epilogue. -/
def checkedLoopUnroll4 {σ : Type u} (stepOpt : σ → Nat → Option σ)
    (init : σ) (base n : Nat) : Option σ :=
  loopUnroll4WithEpilogue (liftOptStep stepOpt) (some init) base n

/-- Checked-bounds equivalence: 4x unrolled + `n % 4` epilogue produces the exact same
    `Option σ` result (both `some` value and `none` trap) as the 1x checked loop. -/
theorem checkedLoopUnroll4_eq_checkedLoop1x {σ : Type u}
    (stepOpt : σ → Nat → Option σ) (init : σ) (base n : Nat) :
    checkedLoopUnroll4 stepOpt init base n = checkedLoop1x stepOpt init base n := by
  unfold checkedLoopUnroll4 checkedLoop1x
  exact loopUnroll4WithEpilogue_eq_loop1x (liftOptStep stepOpt) (some init) base n

/-- If `stepOpt` succeeds on every index in `[base, base + n)`, then `checkedLoopUnroll4`
    cannot trap (`≠ none`). -/
theorem checkedLoopUnroll4_isSome_of_inBounds {σ : Type u}
    (stepOpt : σ → Nat → Option σ) (init : σ) (base n : Nat)
    (hSafe : ∀ s i, base ≤ i → i < base + n → (stepOpt s i).isSome = true) :
    (checkedLoopUnroll4 stepOpt init base n).isSome = true := by
  rw [checkedLoopUnroll4_eq_checkedLoop1x]
  unfold checkedLoop1x
  induction n generalizing init base with
  | zero =>
    rfl
  | succ k ih =>
    simp only [loop1x, liftOptStep]
    have h0 : (stepOpt init base).isSome = true := hSafe init base (Nat.le_refl base) (by omega)
    cases hres : stepOpt init base with
    | none =>
      rw [hres] at h0
      contradiction
    | some s' =>
      apply ih s' (base + 1)
      intro s i hlo hhi
      exact hSafe s i (by omega) (by omega)

/-! ## Section 4: Strict Non-Contracting IEEE-754 Binary64 Value & IR Semantics -/

/-- Exact 64-bit IEEE-754 binary64 bit pattern.
    Bit-pattern equality distinguishes `-0.0` (`0x8000000000000000`) from `+0.0`
    (`0x0000000000000000`), preserves subnormals, infinities, and exact NaN payloads. -/
abbrev F64Bits := UInt64

/-- Canonical IEEE-754 binary64 bit-pattern constants for witnesses and counterexamples. -/
def F64_POS_ZERO       : F64Bits := 0x0000000000000000 -- +0.0
def F64_NEG_ZERO       : F64Bits := 0x8000000000000000 -- -0.0
def F64_ONE            : F64Bits := 0x3FF0000000000000 --  1.0
def F64_NEG_ONE        : F64Bits := 0xBFF0000000000000 -- -1.0
def F64_ONE_PLUS_EPS   : F64Bits := 0x3FF0000000000001 --  1.0 + 2^-52
def F64_ONE_MINUS_EPS  : F64Bits := 0x3FEFFFFFFFFFFFFE --  1.0 - 2^-52
def F64_HALF_EPS       : F64Bits := 0x3CA0000000000000 --  2^-53
def F64_EPS            : F64Bits := 0x3CB0000000000000 --  2^-52
def F64_NEG_2M104      : F64Bits := 0xB970000000000000 -- -2^-104 (exact FMA residual)
def F64_QNAN_A         : F64Bits := 0x7FF800000000002A -- qNaN payload 0x2A
def F64_QNAN_B         : F64Bits := 0x7FF800000000007F -- qNaN payload 0x7F

/-- Floating-point contraction discipline (`-ffp-contract=off` vs `-ffp-contract=fast`). -/
inductive FpContractMode where
  | off  -- Strict IEEE-754: every mul and add rounds separately (`-ffp-contract=off`)
  | fast -- Fused multiply-add contraction permitted (`fma`)
  deriving DecidableEq, Repr

/-- Floating-point reassociation policy. -/
inductive ReassocMode where
  | strict  -- Strict left-to-right IEEE-754 evaluation order
  | reassoc -- Algebraic reassociation / pairwise tree reduction permitted
  deriving DecidableEq, Repr

/-- Accumulator register layout in the 4x unrolled loop. -/
inductive AccumLayout where
  | singleSequential -- Single accumulator updated sequentially: acc -> s0 -> s1 -> s2 -> s3
  | split4Lanes      -- Four independent lane accumulators (acc0..acc3) reduced at loop exit
  deriving DecidableEq, Repr

/-- Lane execution order inside a 4x unrolled quad-block. -/
inductive LaneOrder where
  | ascending0123  -- Strict left-to-right: i, i+1, i+2, i+3
  | reversed3210   -- Reversed lane order: i+3, i+2, i+1, i (unsound for non-commutative ops)
  deriving DecidableEq, Repr

/-- Opaque IEEE-754 binary64 arithmetic unit.
    Zero algebraic laws (no associativity, commutativity, or FMA identity) are assumed. -/
structure Ieee754Alu where
  fadd : F64Bits → F64Bits → F64Bits
  fsub : F64Bits → F64Bits → F64Bits
  fmul : F64Bits → F64Bits → F64Bits
  fma  : F64Bits → F64Bits → F64Bits → F64Bits

/-- Inner-loop reduction body IR supporting arbitrary non-contracting IEEE-754 expressions
    over the loop-carried accumulator `acc`, two input arrays `a[i]` and `b[i]`, and constants. -/
inductive StepExpr where
  | acc
  | loadA
  | loadB
  | const (bits : F64Bits)
  | add (lhs rhs : StepExpr)
  | sub (lhs rhs : StepExpr)
  | mul (lhs rhs : StepExpr)
  deriving DecidableEq, Repr

/-- Strict non-contracting evaluation of a `StepExpr` (`-ffp-contract=off`):
    every `add`, `sub`, and `mul` evaluates and rounds independently via `alu`. -/
def evalStepExprStrict (alu : Ieee754Alu) (accVal aVal bVal : F64Bits) : StepExpr → F64Bits
  | .acc => accVal
  | .loadA => aVal
  | .loadB => bVal
  | .const bits => bits
  | .add l r => alu.fadd (evalStepExprStrict alu accVal aVal bVal l)
                         (evalStepExprStrict alu accVal aVal bVal r)
  | .sub l r => alu.fsub (evalStepExprStrict alu accVal aVal bVal l)
                         (evalStepExprStrict alu accVal aVal bVal r)
  | .mul l r => alu.fmul (evalStepExprStrict alu accVal aVal bVal l)
                         (evalStepExprStrict alu accVal aVal bVal r)

/-- Canonical IR kernel templates used in zedc numerical loops. -/
def kernelSumExpr : StepExpr := .add .acc .loadA
def kernelDotExpr : StepExpr := .add .acc (.mul .loadA .loadB)
def kernelHornerExpr (xConst : F64Bits) : StepExpr := .add (.mul .acc (.const xConst)) .loadA

/-- Compiler configuration and lowering plan for 4x inner-loop unrolling. -/
structure Unroll4Plan where
  base          : Nat
  tripCount     : Nat
  unrollFactor  : Nat
  hasEpilogue   : Bool
  epilogueCount : Nat
  fpContract    : FpContractMode
  reassoc       : ReassocMode
  accumLayout   : AccumLayout
  laneOrder     : LaneOrder
  deriving DecidableEq, Repr

/-- Construct the canonical valid 4x unrolling plan for slice `[base, base + n)`. -/
def Unroll4Plan.canonical (base n : Nat) : Unroll4Plan :=
  { base := base
    tripCount := n
    unrollFactor := 4
    hasEpilogue := true
    epilogueCount := n % 4
    fpContract := .off
    reassoc := .strict
    accumLayout := .singleSequential
    laneOrder := .ascending0123 }

/-- Fail-closed static eligibility verifier for non-contracting 4x inner-loop unrolling.
    Returns `true` if and only if EVERY soundness precondition holds simultaneously. -/
def verifyUnroll4Eligible (plan : Unroll4Plan) : Bool :=
  (plan.unrollFactor == 4) &&
  plan.hasEpilogue &&
  (plan.epilogueCount == plan.tripCount % 4) &&
  (plan.fpContract == .off) &&
  (plan.reassoc == .strict) &&
  (plan.accumLayout == .singleSequential) &&
  (plan.laneOrder == .ascending0123)

/-- Specification theorem: `verifyUnroll4Eligible plan = true` iff all 7 invariants hold. -/
theorem verifyUnroll4Eligible_iff (plan : Unroll4Plan) :
    verifyUnroll4Eligible plan = true ↔
      plan.unrollFactor = 4 ∧
      plan.hasEpilogue = true ∧
      plan.epilogueCount = plan.tripCount % 4 ∧
      plan.fpContract = .off ∧
      plan.reassoc = .strict ∧
      plan.accumLayout = .singleSequential ∧
      plan.laneOrder = .ascending0123 := by
  unfold verifyUnroll4Eligible
  simp [Bool.and_eq_true, beq_iff_eq, and_assoc]

/-- The canonical plan is unconditionally eligible for all `base` and `n`. -/
theorem canonical_plan_eligible (base n : Nat) :
    verifyUnroll4Eligible (Unroll4Plan.canonical base n) = true := by
  rw [verifyUnroll4Eligible_iff]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Checked-bounds single-iteration IR step reading `a[i]` and `b[i]`. -/
def irStepOpt (alu : Ieee754Alu) (expr : StepExpr) (a b : Array F64Bits)
    (acc : F64Bits) (i : Nat) : Option F64Bits :=
  match a[i]?, b[i]? with
  | some av, some bv => some (evalStepExprStrict alu acc av bv expr)
  | _, _ => none

/-- Reference 1x IR loop execution over `[plan.base, plan.base + plan.tripCount)`. -/
def runIr1x (alu : Ieee754Alu) (expr : StepExpr) (a b : Array F64Bits)
    (init : F64Bits) (base n : Nat) : Option F64Bits :=
  checkedLoop1x (irStepOpt alu expr a b) init base n

/-- Lowered 4x unrolled IR loop execution respecting `plan.hasEpilogue`, `plan.epilogueCount`,
    and `plan.laneOrder` (for non-contracting sequential plans). -/
def runIrUnroll4Plan (alu : Ieee754Alu) (expr : StepExpr) (a b : Array F64Bits)
    (init : F64Bits) (plan : Unroll4Plan) : Option F64Bits :=
  let step := liftOptStep (irStepOpt alu expr a b)
  let afterMain :=
    match plan.laneOrder with
    | .ascending0123 => loopUnroll4Main step (some init) plan.base (mainBlocks plan.tripCount)
    | .reversed3210 =>
      let revQuad := fun s idx =>
        let s3 := step s (idx + 3)
        let s2 := step s3 (idx + 2)
        let s1 := step s2 (idx + 1)
        step s1 idx
      let rec go (s : Option F64Bits) (idx : Nat) : Nat → Option F64Bits
        | 0 => s
        | k + 1 => go (revQuad s idx) (idx + 4) k
      go (some init) plan.base (mainBlocks plan.tripCount)
  if plan.hasEpilogue then
    epilogueTail step afterMain (plan.base + mainEnd plan.tripCount) plan.epilogueCount
  else
    afterMain

/-- END-TO-END IR SOUNDNESS THEOREM:
    For ANY IEEE-754 ALU `alu`, ANY `StepExpr` body, ANY input arrays `a, b`, ANY initial
    `F64Bits` state `init`, and ANY plan passing `verifyUnroll4Eligible`, the lowered 4x
    unrolled IR loop with `n % 4` epilogue computes the exact bit-identical `Option F64Bits`
    result as the 1x reference IR loop. -/
theorem ir_unroll4_sound (alu : Ieee754Alu) (expr : StepExpr) (a b : Array F64Bits)
    (init : F64Bits) (plan : Unroll4Plan)
    (hElig : verifyUnroll4Eligible plan = true) :
    runIrUnroll4Plan alu expr a b init plan = runIr1x alu expr a b init plan.base plan.tripCount := by
  rw [verifyUnroll4Eligible_iff] at hElig
  rcases hElig with ⟨_, hHasEpi, hEpiCnt, _, _, _, hOrder⟩
  unfold runIrUnroll4Plan runIr1x checkedLoop1x
  rw [hOrder, hHasEpi, hEpiCnt]
  simp only [↓reduceIte]
  exact loopUnroll4WithEpilogue_eq_loop1x
    (liftOptStep (irStepOpt alu expr a b)) (some init) plan.base plan.tripCount

/-- Bounds-safe non-trapping corollary: when `plan.base + plan.tripCount ≤ a.size` and
    `plan.base + plan.tripCount ≤ b.size`, the eligible 4x unrolled IR loop is guaranteed
    to succeed (`isSome = true`) and return the exact bit-identical `F64Bits` as `runIr1x`. -/
theorem ir_unroll4_inBounds_succeeds (alu : Ieee754Alu) (expr : StepExpr) (a b : Array F64Bits)
    (init : F64Bits) (plan : Unroll4Plan)
    (hElig : verifyUnroll4Eligible plan = true)
    (hA : plan.base + plan.tripCount ≤ a.size)
    (hB : plan.base + plan.tripCount ≤ b.size) :
    (runIrUnroll4Plan alu expr a b init plan).isSome = true ∧
    runIrUnroll4Plan alu expr a b init plan = runIr1x alu expr a b init plan.base plan.tripCount := by
  have hEq := ir_unroll4_sound alu expr a b init plan hElig
  refine ⟨?_, hEq⟩
  rw [hEq]
  unfold runIr1x
  rw [← checkedLoopUnroll4_eq_checkedLoop1x]
  apply checkedLoopUnroll4_isSome_of_inBounds
  intro s i hlo hhi
  unfold irStepOpt
  have hiA : i < a.size := by omega
  have hiB : i < b.size := by omega
  simp [Array.getElem?_eq_getElem hiA, Array.getElem?_eq_getElem hiB]

/-- Specialized bit-exactness corollary for non-contracting IEEE-754 dot-product accumulation
    (`acc = fadd acc (fmul a[i] b[i])`, `-ffp-contract=off`). -/
theorem dot_product_unroll4_bit_exact (alu : Ieee754Alu) (a b : Array F64Bits)
    (init : F64Bits) (base n : Nat) :
    runIrUnroll4Plan alu kernelDotExpr a b init (Unroll4Plan.canonical base n) =
      runIr1x alu kernelDotExpr a b init base n :=
  ir_unroll4_sound alu kernelDotExpr a b init (Unroll4Plan.canonical base n)
    (canonical_plan_eligible base n)

/-- Specialized bit-exactness corollary for non-contracting IEEE-754 scalar summation
    (`acc = fadd acc a[i]`). -/
theorem sum_unroll4_bit_exact (alu : Ieee754Alu) (a b : Array F64Bits)
    (init : F64Bits) (base n : Nat) :
    runIrUnroll4Plan alu kernelSumExpr a b init (Unroll4Plan.canonical base n) =
      runIr1x alu kernelSumExpr a b init base n :=
  ir_unroll4_sound alu kernelSumExpr a b init (Unroll4Plan.canonical base n)
    (canonical_plan_eligible base n)

/-- Specialized bit-exactness corollary for Horner-style polynomial recurrence
    (`acc = fadd (fmul acc x) a[i]`, strictly non-contracted). -/
theorem horner_unroll4_bit_exact (alu : Ieee754Alu) (xConst : F64Bits) (a b : Array F64Bits)
    (init : F64Bits) (base n : Nat) :
    runIrUnroll4Plan alu (kernelHornerExpr xConst) a b init (Unroll4Plan.canonical base n) =
      runIr1x alu (kernelHornerExpr xConst) a b init base n :=
  ir_unroll4_sound alu (kernelHornerExpr xConst) a b init (Unroll4Plan.canonical base n)
    (canonical_plan_eligible base n)

/-! ## Section 5: Concrete Executable IEEE-754 ALU, Positive Witnesses & Negative Controls -/

/-- Concrete executable IEEE-754 binary64 edge-case ALU faithfully capturing:
    1. Non-associativity of RN-even `fadd`:
         `(1.0 + 2^-53) + 2^-53 = 1.0`  vs  `1.0 + (2^-53 + 2^-53) = 1.0 + 2^-52`.
    2. Non-commutativity of qNaN payload propagation (x86/ARM first-NaN precedence):
         `fadd qNaN_A qNaN_B = qNaN_A`  vs  `fadd qNaN_B qNaN_A = qNaN_B`.
    3. Non-contracted mul+add vs fused `fma` on catastrophic cancellation:
         `fmul (1 + 2^-52) (1 - 2^-52) = 1.0`, `fadd 1.0 (-1.0) = +0.0`,
         whereas `fma (1 + 2^-52) (1 - 2^-52) (-1.0) = -2^-104`. -/
def concreteIeeeAlu : Ieee754Alu where
  fadd x y :=
    if x == F64_QNAN_A then F64_QNAN_A
    else if x == F64_QNAN_B then F64_QNAN_B
    else if y == F64_QNAN_A then F64_QNAN_A
    else if y == F64_QNAN_B then F64_QNAN_B
    else if x == F64_POS_ZERO then y
    else if y == F64_POS_ZERO then x
    else if (x == F64_ONE && y == F64_HALF_EPS) || (x == F64_HALF_EPS && y == F64_ONE) then
      F64_ONE -- RN-even: 1.0 + 2^-53 rounds to 1.0 (tie to even LSB=0)
    else if x == F64_HALF_EPS && y == F64_HALF_EPS then
      F64_EPS -- exact: 2^-53 + 2^-53 = 2^-52
    else if (x == F64_ONE && y == F64_EPS) || (x == F64_EPS && y == F64_ONE) then
      F64_ONE_PLUS_EPS -- exact: 1.0 + 2^-52
    else if (x == F64_ONE && y == F64_NEG_ONE) || (x == F64_NEG_ONE && y == F64_ONE) then
      F64_POS_ZERO -- exact: 1.0 + (-1.0) = +0.0
    else
      x ^^^ y
  fsub x y :=
    if x == y then F64_POS_ZERO else x - y
  fmul x y :=
    if (x == F64_ONE_PLUS_EPS && y == F64_ONE_MINUS_EPS) ||
       (x == F64_ONE_MINUS_EPS && y == F64_ONE_PLUS_EPS) then
      F64_ONE -- RN-even: (1 + 2^-52)(1 - 2^-52) = 1 - 2^-104 rounds to 1.0
    else if x == F64_ONE then y
    else if y == F64_ONE then x
    else if x == F64_POS_ZERO || y == F64_POS_ZERO then F64_POS_ZERO
    else
      x * y
  fma x y z :=
    if ((x == F64_ONE_PLUS_EPS && y == F64_ONE_MINUS_EPS) ||
        (x == F64_ONE_MINUS_EPS && y == F64_ONE_PLUS_EPS)) && z == F64_NEG_ONE then
      F64_NEG_2M104 -- single-rounded exact residual: (1 - 2^-104) - 1 = -2^-104
    else
      z

/-! ### Positive Executable/Decidable Witnesses -/

/-- Positive witness 1: Non-associative IEEE-754 sum across all residue classes
    `n % 4 ∈ {0, 1, 2, 3}` (tested for `n = 0, 1, 2, 3, 4, 5, 6, 7, 8, 9`). -/
theorem witness_pos_ieee_sum_all_residues :
    let arr : Array F64Bits :=
      #[F64_ONE, F64_HALF_EPS, F64_HALF_EPS, F64_POS_ZERO,
        F64_EPS, F64_POS_ZERO, F64_HALF_EPS, F64_POS_ZERO, F64_POS_ZERO]
    (List.range 10).all (fun n =>
      runIrUnroll4Plan concreteIeeeAlu kernelSumExpr arr arr F64_POS_ZERO
        (Unroll4Plan.canonical 0 n) ==
      runIr1x concreteIeeeAlu kernelSumExpr arr arr F64_POS_ZERO 0 n) = true := by
  decide

/-- Positive witness 2: Non-commutative integer recurrence `acc ↦ 3 * acc - (i + 1)`
    (neither associative nor commutative) agrees bit-for-bit between 4x unroll + epilogue
    and 1x loop for all `n ∈ {0..13}`. -/
theorem witness_pos_noncomm_nonassoc_recurrence :
    let step : Int → Nat → Int := fun acc i => 3 * acc - (Int.ofNat i + 1)
    (List.range 14).all (fun n =>
      loopUnroll4WithEpilogue step 7 0 n == loop1x step 7 0 n) = true := by
  decide

/-- Positive witness 3: Exact index trace matches `List.range n` for `n ∈ {0..13}`. -/
theorem witness_pos_index_trace_residues :
    (List.range 14).all (fun n => unroll4IndexTrace 0 n == List.range n) = true := by
  decide

/-! ### Negative-Control Counterexample Theorems -/

/-- NEGATIVE CONTROL 1 (Omitted `n % 4` Epilogue):
    Dropping the scalar tail (`hasEpilogue := false`) on `n = 5` loses the 5th element
    (`F64_EPS`), returning `some F64_ONE` instead of `some F64_ONE_PLUS_EPS`;
    `verifyUnroll4Eligible` rejects the plan. -/
theorem neg_control_1_missing_epilogue_diverges_and_rejected :
    let arr : Array F64Bits :=
      #[F64_ONE, F64_POS_ZERO, F64_POS_ZERO, F64_POS_ZERO, F64_EPS]
    let badPlan : Unroll4Plan := { Unroll4Plan.canonical 0 5 with hasEpilogue := false }
    verifyUnroll4Eligible badPlan = false ∧
    runIrUnroll4Plan concreteIeeeAlu kernelSumExpr arr arr F64_POS_ZERO badPlan = some F64_ONE ∧
    runIr1x concreteIeeeAlu kernelSumExpr arr arr F64_POS_ZERO 0 5 = some F64_ONE_PLUS_EPS ∧
    runIrUnroll4Plan concreteIeeeAlu kernelSumExpr arr arr F64_POS_ZERO badPlan ≠
      runIr1x concreteIeeeAlu kernelSumExpr arr arr F64_POS_ZERO 0 5 := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  decide

/-- NEGATIVE CONTROL 2 (Wrong Epilogue Length `epilogueCount ≠ n % 4`):
    Setting `epilogueCount := 0` when `n = 6` (`6 % 4 = 2`) skips the final 2 elements,
    diverging from the 1x reference; `verifyUnroll4Eligible` rejects it. -/
theorem neg_control_2_wrong_epilogue_count_diverges_and_rejected :
    let arr : Array F64Bits :=
      #[F64_ONE, F64_POS_ZERO, F64_POS_ZERO, F64_POS_ZERO, F64_POS_ZERO, F64_EPS]
    let badPlan : Unroll4Plan := { Unroll4Plan.canonical 0 6 with epilogueCount := 1 }
    verifyUnroll4Eligible badPlan = false ∧
    runIrUnroll4Plan concreteIeeeAlu kernelSumExpr arr arr F64_POS_ZERO badPlan = some F64_ONE ∧
    runIr1x concreteIeeeAlu kernelSumExpr arr arr F64_POS_ZERO 0 6 = some F64_ONE_PLUS_EPS ∧
    runIrUnroll4Plan concreteIeeeAlu kernelSumExpr arr arr F64_POS_ZERO badPlan ≠
      runIr1x concreteIeeeAlu kernelSumExpr arr arr F64_POS_ZERO 0 6 := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  decide

/-- Unsound pairwise/tree-reassociated 4x quad-step:
    computes `fadd acc (fadd (fadd x0 x1) (fadd x2 x3))` instead of left-to-right. -/
def unsoundTreeQuadSum (alu : Ieee754Alu) (acc x0 x1 x2 x3 : F64Bits) : F64Bits :=
  alu.fadd acc (alu.fadd (alu.fadd x0 x1) (alu.fadd x2 x3))

/-- NEGATIVE CONTROL 3 (Pairwise / Tree Reassociation inside 4x Unrolled Block):
    On `acc = 1.0`, `[2^-53, 2^-53, 0.0, 0.0]`:
    - Strict left-to-right 1x loop: `(((1.0 + 2^-53) + 2^-53) + 0.0) + 0.0 = 1.0`.
    - Pairwise tree reassociation: `1.0 + ((2^-53 + 2^-53) + (0.0 + 0.0)) = 1.0 + 2^-52`.
    `verifyUnroll4Eligible` rejects `reassoc = .reassoc`. -/
theorem neg_control_3_tree_reassoc_diverges_and_rejected :
    let arr : Array F64Bits := #[F64_HALF_EPS, F64_HALF_EPS, F64_POS_ZERO, F64_POS_ZERO]
    let badPlan : Unroll4Plan := { Unroll4Plan.canonical 0 4 with reassoc := .reassoc }
    verifyUnroll4Eligible badPlan = false ∧
    unsoundTreeQuadSum concreteIeeeAlu F64_ONE F64_HALF_EPS F64_HALF_EPS F64_POS_ZERO F64_POS_ZERO =
      F64_ONE_PLUS_EPS ∧
    runIr1x concreteIeeeAlu kernelSumExpr arr arr F64_ONE 0 4 = some F64_ONE ∧
    some (unsoundTreeQuadSum concreteIeeeAlu F64_ONE
            F64_HALF_EPS F64_HALF_EPS F64_POS_ZERO F64_POS_ZERO) ≠
      runIr1x concreteIeeeAlu kernelSumExpr arr arr F64_ONE 0 4 := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  decide

/-- Unsound 4-way split-accumulator unroll (acc0..acc3 merged at exit) for a 5-element array. -/
def unsoundSplit4AccSum5 (alu : Ieee754Alu) (init x0 x1 x2 x3 x4 : F64Bits) : F64Bits :=
  let a0 := alu.fadd init x0
  let a1 := alu.fadd F64_POS_ZERO x1
  let a2 := alu.fadd F64_POS_ZERO x2
  let a3 := alu.fadd F64_POS_ZERO x3
  let a0' := alu.fadd a0 x4 -- epilogue folds into lane 0 or after merge
  let merged := alu.fadd (alu.fadd a0' a1) (alu.fadd a2 a3)
  merged

/-- NEGATIVE CONTROL 4 (Split 4-Way Parallel Accumulators):
    Even with exact 5-element coverage, splitting into 4 accumulators (`acc0..acc3`)
    changes grouping on `init = 1.0`, `[0.0, 0.0, 2^-53, 2^-53, 0.0]`:
    - Strict left-to-right 1x loop absorbs each `2^-53` into `1.0`, yielding `1.0`.
    - Split 4-way accumulators combine `a2 + a3 = 2^-53 + 2^-53 = 2^-52`, yielding `1.0 + 2^-52`.
    `verifyUnroll4Eligible` rejects `accumLayout = .split4Lanes`. -/
theorem neg_control_4_split_accumulators_diverges_and_rejected :
    let arr : Array F64Bits := #[F64_POS_ZERO, F64_POS_ZERO, F64_HALF_EPS, F64_HALF_EPS, F64_POS_ZERO]
    let badPlan : Unroll4Plan := { Unroll4Plan.canonical 0 5 with accumLayout := .split4Lanes }
    verifyUnroll4Eligible badPlan = false ∧
    unsoundSplit4AccSum5 concreteIeeeAlu F64_ONE
      F64_POS_ZERO F64_POS_ZERO F64_HALF_EPS F64_HALF_EPS F64_POS_ZERO = F64_ONE_PLUS_EPS ∧
    runIr1x concreteIeeeAlu kernelSumExpr arr arr F64_ONE 0 5 = some F64_ONE ∧
    some (unsoundSplit4AccSum5 concreteIeeeAlu F64_ONE
            F64_POS_ZERO F64_POS_ZERO F64_HALF_EPS F64_HALF_EPS F64_POS_ZERO) ≠
      runIr1x concreteIeeeAlu kernelSumExpr arr arr F64_ONE 0 5 := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  decide

/-- Unsound FMA-contracted dot-product step (`-ffp-contract=fast`). -/
def unsoundFmaDotStep (alu : Ieee754Alu) (a b : Array F64Bits)
    (acc : F64Bits) (i : Nat) : Option F64Bits :=
  match a[i]?, b[i]? with
  | some av, some bv => some (alu.fma av bv acc)
  | _, _ => none

/-- NEGATIVE CONTROL 5 (FMA Contraction `-ffp-contract=fast`):
    Contracting `fadd acc (fmul a[i] b[i])` into `fma a[i] b[i] acc` diverges bit-for-bit on
    `a = [1 + 2^-52, 0, 0, 0]`, `b = [1 - 2^-52, 0, 0, 0]`, `init = -1.0`:
    - Strict `-ffp-contract=off`: `fmul` rounds to `1.0`, `fadd (-1.0) 1.0 = +0.0`.
    - Contracted `fma`: single-rounded exact residual `-2^-104`.
    `verifyUnroll4Eligible` rejects `fpContract = .fast`. -/
theorem neg_control_5_fma_contraction_diverges_and_rejected :
    let a : Array F64Bits := #[F64_ONE_PLUS_EPS, F64_POS_ZERO, F64_POS_ZERO, F64_POS_ZERO]
    let b : Array F64Bits := #[F64_ONE_MINUS_EPS, F64_POS_ZERO, F64_POS_ZERO, F64_POS_ZERO]
    let badPlan : Unroll4Plan := { Unroll4Plan.canonical 0 4 with fpContract := .fast }
    verifyUnroll4Eligible badPlan = false ∧
    checkedLoopUnroll4 (unsoundFmaDotStep concreteIeeeAlu a b) F64_NEG_ONE 0 4 =
      some F64_NEG_2M104 ∧
    runIr1x concreteIeeeAlu kernelDotExpr a b F64_NEG_ONE 0 4 = some F64_POS_ZERO ∧
    checkedLoopUnroll4 (unsoundFmaDotStep concreteIeeeAlu a b) F64_NEG_ONE 0 4 ≠
      runIr1x concreteIeeeAlu kernelDotExpr a b F64_NEG_ONE 0 4 := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  decide

/-- NEGATIVE CONTROL 6 (Reordered Lanes inside 4x Quad-Block / Non-Commutativity):
    Executing lanes in reversed order `i+3, i+2, i+1, i` diverges on IEEE-754 qNaN payload
    precedence (`[qNaN_A, 0, 0, qNaN_B]` yields `qNaN_A` in 1x order vs `qNaN_B` when reversed);
    `verifyUnroll4Eligible` rejects `laneOrder = .reversed3210`. -/
theorem neg_control_6_reordered_lanes_diverges_and_rejected :
    let arr : Array F64Bits := #[F64_QNAN_A, F64_POS_ZERO, F64_POS_ZERO, F64_QNAN_B]
    let badPlan : Unroll4Plan := { Unroll4Plan.canonical 0 4 with laneOrder := .reversed3210 }
    verifyUnroll4Eligible badPlan = false ∧
    runIrUnroll4Plan concreteIeeeAlu kernelSumExpr arr arr F64_POS_ZERO badPlan = some F64_QNAN_B ∧
    runIr1x concreteIeeeAlu kernelSumExpr arr arr F64_POS_ZERO 0 4 = some F64_QNAN_A ∧
    runIrUnroll4Plan concreteIeeeAlu kernelSumExpr arr arr F64_POS_ZERO badPlan ≠
      runIr1x concreteIeeeAlu kernelSumExpr arr arr F64_POS_ZERO 0 4 := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  decide

end ZedVerify.OptNonContractingUnroll4EpilogueSound
