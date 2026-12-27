/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  O(n^3) Matrix-Chain Dynamic Programming Parenthesization, <= 50-Window
  Hierarchical Chunking, Associative Matrix Product Preservation, Carrier-Aware
  Reassociation Policy, and Linear O(N) Scheduling Cost

  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/MatrixChainDpChunk50Sound.lean
  Mirrors:
    - `zed/lib/math/matrix_chain.zed`
        (`MAX_CHAIN_WINDOW = 50`, `ChainNode`, `ChainPlan`, `IntMat`,
         `left_to_right_chain_ops`, `solve_window_dp`,
         `build_window_tree`, `reduce_one_level`, `plan_matrix_chain_windowed`,
         `plan_matrix_chain`, `mat_mul_chain_i64`;
         former helpers dims_valid, mul_i64_pair, eval_i64_node were moved/refactored)
    - `zed/selfhost/opt/matrix_chain_opt.zed`
        (`AlgebraicCarrier`, `OptChainNode`, `OptChainPlan`,
         `MatrixChainOptDecision`, `plan_matmul_chain_opt`)

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (pure total definitions and constructive/standard-kernel
  proofs only; zero proof holes, zero custom postulates, zero escape hatches) covering:

    Part 1 — Associative Ring/Semiring Carriers (`RingOps`), Exact `Int`/`Nat`/`ZMod m`
             Instances, Finite Summation Algebra (`sumFin`), Dimensioned Matrices
             (`DMat`), and Full Matrix Multiplication Associativity (`dmatMul_assoc`)
    Part 2 — Parenthesization Trees (`PTree`), Span Coverage, Multiplication Count,
             Exact Cost Model, Associative Product Invariance (`ptree_eval_eq_slice`),
             and Flat Arena IR (`ChainNode`, `ChainPlan`) Soundness
    Part 3 — Exact `O(m^3)` Interval Dynamic Programming (`optCost`, `dpSolveRange`,
             Bottom-Up Flat `m * m` Table `solveWindowDp`), Global Optimality
             (`optCost_le_ptree_cost`), Achievability, LTR Dominance, and Exact
             Cubic Work Identity (`6 * windowDpWork m = m * (m - 1) * (m + 1)`)
    Part 4 — `<= 50`-Window Contiguous Chunk Partitioning, Multi-Level Hierarchical
             Reduction (`reduceOneLevel`, `planMatrixChainWindowed`), Termination,
             End-to-End Associative Product Preservation, Single-Window Global
             Optimality, and Tight Linear `O(N)` Scheduling Cost Bound
             (`totalChunkedDpWork n 50 <= 425 * (n - 1)`)
    Part 5 — Carrier-Aware Compiler Optimization Policy (`AlgebraicCarrier`,
             `MatrixChainOptDecision`, `planMatmulChainOpt`), Strict IEEE-754 &
             `@cryptosafe` Protection, and Exact-Carrier Soundness
    Part 6 — Row-Major Flat `IntMat` Refinement (`FlatIntMat`, `mulFlatIntMat`) and
             End-to-End Bit-Exact `matMulChainInt` Soundness
    Part 7 — Constructive Negative-Control Counterexamples (Non-Associative Float
             Rounding, Matrix Non-Commutativity, LTR Suboptimality, Window/Dim/Modulus
             Rejections, Chunk-vs-Global Trade-off, Cubic-vs-Linear Work Separation)
    Part 8 — Kernel-Checked Executable Positive Witnesses (`decide`) &
             Zero-Trust Axiom Verification Audit (`#guard_msgs`)

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/MatrixChainDpChunk50Sound.lean
-/

namespace ZedVerify.MatrixChainDpChunk50Sound

/-! ============================================================================
    Part 1: Associative Ring/Semiring Carriers (`RingOps`), Finite Summation
            Algebra, Dimensioned Matrices (`DMat`), and `dmatMul_assoc`
    ============================================================================ -/

/-- Semiring/ring operations required for associative matrix multiplication.
    Notice commutativity of multiplication is NOT required — only associativity
    and distributivity of multiplication over commutative-monoid addition. -/
structure RingOps (α : Type) where
  zero : α
  one : α
  add : α → α → α
  mul : α → α → α
  add_assoc : ∀ a b c : α, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : α, add a b = add b a
  zero_add : ∀ a : α, add zero a = a
  add_zero : ∀ a : α, add a zero = a
  mul_assoc : ∀ a b c : α, mul (mul a b) c = mul a (mul b c)
  zero_mul : ∀ a : α, mul zero a = zero
  mul_zero : ∀ a : α, mul a zero = zero
  left_distrib : ∀ a b c : α, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c : α, mul (add a b) c = add (mul a c) (mul b c)

/-- Exact integer carrier (`Int`), mirroring `#exactInt` and `IntMat` in `zedc`. -/
def IntRingOps : RingOps Int where
  zero := 0
  one := 1
  add := Int.add
  mul := Int.mul
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  mul_assoc := Int.mul_assoc
  zero_mul := Int.zero_mul
  mul_zero := Int.mul_zero
  left_distrib := Int.mul_add
  right_distrib := Int.add_mul

/-- Exact natural-number semiring carrier (`Nat`). -/
def NatRingOps : RingOps Nat where
  zero := 0
  one := 1
  add := Nat.add
  mul := Nat.mul
  add_assoc := Nat.add_assoc
  add_comm := Nat.add_comm
  zero_add := Nat.zero_add
  add_zero := Nat.add_zero
  mul_assoc := Nat.mul_assoc
  zero_mul := Nat.zero_mul
  mul_zero := Nat.mul_zero
  left_distrib := Nat.mul_add
  right_distrib := Nat.add_mul

/-- Residue ring `Z / mZ` represented canonically as `{ val : Nat // val < m }`,
    mirroring `#modRing(m)` with `m >= 2` in `zed/selfhost/opt/matrix_chain_opt.zed`. -/
structure ZMod (m : Nat) where
  val : Nat
  isLt : val < m
  deriving DecidableEq

theorem ZMod.ext {m : Nat} {a b : ZMod m} (h : a.val = b.val) : a = b := by
  cases a
  cases b
  simp only [ZMod.mk.injEq]
  exact h

def ZMod.zero (m : Nat) (hm : m ≥ 2) : ZMod m :=
  ⟨0, by omega⟩

def ZMod.one (m : Nat) (hm : m ≥ 2) : ZMod m :=
  ⟨1, by omega⟩

def ZMod.add {m : Nat} (hm : m ≥ 2) (a b : ZMod m) : ZMod m :=
  ⟨(a.val + b.val) % m, Nat.mod_lt _ (by omega)⟩

def ZMod.mul {m : Nat} (hm : m ≥ 2) (a b : ZMod m) : ZMod m :=
  ⟨(a.val * b.val) % m, Nat.mod_lt _ (by omega)⟩

def ZMod.ofNat (m : Nat) (hm : m ≥ 2) (n : Nat) : ZMod m :=
  ⟨n % m, Nat.mod_lt _ (by omega)⟩

/-- Modular residue ring `ZMod m` satisfies all `RingOps` laws for any `m >= 2`. -/
def ModRingOps (m : Nat) (hm : m ≥ 2) : RingOps (ZMod m) where
  zero := ZMod.zero m hm
  one := ZMod.one m hm
  add := ZMod.add hm
  mul := ZMod.mul hm
  add_assoc a b c := by
    apply ZMod.ext
    simp only [ZMod.add]
    rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  add_comm a b := by
    apply ZMod.ext
    simp only [ZMod.add]
    rw [Nat.add_comm]
  zero_add a := by
    apply ZMod.ext
    simp only [ZMod.zero, ZMod.add, Nat.zero_add]
    exact Nat.mod_eq_of_lt a.isLt
  add_zero a := by
    apply ZMod.ext
    simp only [ZMod.zero, ZMod.add, Nat.add_zero]
    exact Nat.mod_eq_of_lt a.isLt
  mul_assoc a b c := by
    apply ZMod.ext
    simp only [ZMod.mul]
    rw [Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_assoc]
  zero_mul a := by
    apply ZMod.ext
    simp only [ZMod.zero, ZMod.mul, Nat.zero_mul, Nat.zero_mod]
  mul_zero a := by
    apply ZMod.ext
    simp only [ZMod.zero, ZMod.mul, Nat.mul_zero, Nat.zero_mod]
  left_distrib a b c := by
    apply ZMod.ext
    simp only [ZMod.add, ZMod.mul]
    rw [Nat.mul_mod_mod, Nat.mul_add, Nat.add_mod]
  right_distrib a b c := by
    apply ZMod.ext
    simp only [ZMod.add, ZMod.mul]
    rw [Nat.mod_mul_mod, Nat.add_mul, Nat.add_mod]

/-! ### Finite Summation Algebra (`sumFin`) -/

/-- Finite sum `f 0 + f 1 + ... + f (n - 1)` in an arbitrary `RingOps α`. -/
def sumFin {α : Type} (R : RingOps α) : Nat → (Nat → α) → α
  | 0, _ => R.zero
  | n + 1, f => R.add (sumFin R n f) (f n)

theorem sumFin_zero {α : Type} (R : RingOps α) (f : Nat → α) :
    sumFin R 0 f = R.zero := rfl

theorem sumFin_succ {α : Type} (R : RingOps α) (n : Nat) (f : Nat → α) :
    sumFin R (n + 1) f = R.add (sumFin R n f) (f n) := rfl

theorem sumFin_congr {α : Type} (R : RingOps α) (n : Nat) (f g : Nat → α)
    (h : ∀ k, k < n → f k = g k) :
    sumFin R n f = sumFin R n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin_succ]
    rw [ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h n (Nat.lt_succ_self n)]

theorem sumFin_all_zero {α : Type} (R : RingOps α) (n : Nat) :
    sumFin R n (fun _ => R.zero) = R.zero := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin_succ, ih, R.add_zero]

theorem sumFin_add {α : Type} (R : RingOps α) (n : Nat) (f g : Nat → α) :
    sumFin R n (fun k => R.add (f k) (g k)) = R.add (sumFin R n f) (sumFin R n g) := by
  induction n with
  | zero =>
    simp only [sumFin_zero, R.zero_add]
  | succ n ih =>
    simp only [sumFin_succ, ih]
    rw [R.add_assoc, R.add_assoc]
    congr 1
    rw [← R.add_assoc, R.add_comm (sumFin R n g) (f n), R.add_assoc]

theorem sumFin_mul_left {α : Type} (R : RingOps α) (c : α) (n : Nat) (f : Nat → α) :
    R.mul c (sumFin R n f) = sumFin R n (fun k => R.mul c (f k)) := by
  induction n with
  | zero =>
    simp only [sumFin_zero, R.mul_zero]
  | succ n ih =>
    simp only [sumFin_succ, R.left_distrib, ih]

theorem sumFin_mul_right {α : Type} (R : RingOps α) (n : Nat) (f : Nat → α) (c : α) :
    R.mul (sumFin R n f) c = sumFin R n (fun k => R.mul (f k) c) := by
  induction n with
  | zero =>
    simp only [sumFin_zero, R.zero_mul]
  | succ n ih =>
    simp only [sumFin_succ, R.right_distrib, ih]

/-- Fubini / double-sum swap for `sumFin` over any `RingOps α`. -/
theorem sumFin_swap {α : Type} (R : RingOps α) (m n : Nat) (f : Nat → Nat → α) :
    sumFin R m (fun i => sumFin R n (fun j => f i j)) =
    sumFin R n (fun j => sumFin R m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [sumFin_zero]
    symm
    exact sumFin_all_zero R n
  | succ m ih =>
    simp only [sumFin_succ, ih]
    rw [← sumFin_add]

/-! ### Dimensioned Matrices (`DMat`) and Associativity of Matrix Multiplication -/

/-- Dimensioned matrix over carrier `α` with explicit row/column dimensions
    and total entry accessor `entry r c`. -/
structure DMat (α : Type) where
  rows : Nat
  cols : Nat
  entry : Nat → Nat → α

/-- Extensional equality of dimensioned matrices on their active `[0, rows) × [0, cols)`
    rectangle. -/
def MatEq {α : Type} (A B : DMat α) : Prop :=
  A.rows = B.rows ∧ A.cols = B.cols ∧
  ∀ i j, i < A.rows → j < A.cols → A.entry i j = B.entry i j

theorem MatEq.refl {α : Type} (A : DMat α) : MatEq A A :=
  ⟨rfl, rfl, fun _ _ _ _ => rfl⟩

theorem MatEq.symm {α : Type} {A B : DMat α} (h : MatEq A B) : MatEq B A := by
  rcases h with ⟨hr, hc, he⟩
  refine ⟨hr.symm, hc.symm, fun i j hi hj => ?_⟩
  rw [← hr] at hi
  rw [← hc] at hj
  exact (he i j hi hj).symm

theorem MatEq.trans {α : Type} {A B C : DMat α}
    (h1 : MatEq A B) (h2 : MatEq B C) : MatEq A C := by
  rcases h1 with ⟨hr1, hc1, he1⟩
  rcases h2 with ⟨hr2, hc2, he2⟩
  refine ⟨hr1.trans hr2, hc1.trans hc2, fun i j hi hj => ?_⟩
  have he1' := he1 i j hi hj
  rw [hr1] at hi
  rw [hc1] at hj
  exact he1'.trans (he2 i j hi hj)

/-- Standard matrix multiplication `A * B` over `R : RingOps α`.
    Well-defined on dimensions `A.rows × B.cols` when `A.cols = B.rows`. -/
def dmatMul {α : Type} (R : RingOps α) (A B : DMat α) : DMat α where
  rows := A.rows
  cols := B.cols
  entry i j := sumFin R A.cols (fun k => R.mul (A.entry i k) (B.entry k j))

theorem dmatMul_rows {α : Type} (R : RingOps α) (A B : DMat α) :
    (dmatMul R A B).rows = A.rows := rfl

theorem dmatMul_cols {α : Type} (R : RingOps α) (A B : DMat α) :
    (dmatMul R A B).cols = B.cols := rfl

theorem dmatMul_congr {α : Type} (R : RingOps α)
    {A A' B B' : DMat α}
    (hA : MatEq A A') (hB : MatEq B B') (hCompat : A.cols = B.rows) :
    MatEq (dmatMul R A B) (dmatMul R A' B') := by
  rcases hA with ⟨hAr, hAc, hAe⟩
  rcases hB with ⟨hBr, hBc, hBe⟩
  refine ⟨hAr, hBc, fun i j hi hj => ?_⟩
  simp only [dmatMul] at hi hj ⊢
  rw [← hAc]
  apply sumFin_congr
  intro k hk
  have hkB : k < B.rows := hCompat ▸ hk
  rw [hAe i k hi hk, hBe k j hkB hj]

/-- Fundamental Theorem of Matrix Multiplication Associativity over any `RingOps α`:
    for dimension-compatible `A : r × k`, `B : k × l`, `C : l × c`,
    `(A * B) * C = A * (B * C)` entry-for-entry. -/
theorem dmatMul_assoc {α : Type} (R : RingOps α) (A B C : DMat α)
    (hAB : A.cols = B.rows) (hBC : B.cols = C.rows) :
    MatEq (dmatMul R (dmatMul R A B) C) (dmatMul R A (dmatMul R B C)) := by
  refine ⟨rfl, rfl, fun i j _ _ => ?_⟩
  simp only [dmatMul]
  have h1 :
      sumFin R B.cols
        (fun l => R.mul (sumFin R A.cols (fun k => R.mul (A.entry i k) (B.entry k l))) (C.entry l j)) =
      sumFin R B.cols
        (fun l => sumFin R A.cols (fun k => R.mul (R.mul (A.entry i k) (B.entry k l)) (C.entry l j))) := by
    apply sumFin_congr
    intro l _
    exact sumFin_mul_right R A.cols _ (C.entry l j)
  rw [h1, sumFin_swap]
  apply sumFin_congr
  intro k _
  have h2 :
      sumFin R B.cols (fun l => R.mul (R.mul (A.entry i k) (B.entry k l)) (C.entry l j)) =
      sumFin R B.cols (fun l => R.mul (A.entry i k) (R.mul (B.entry k l) (C.entry l j))) := by
    apply sumFin_congr
    intro l _
    exact R.mul_assoc (A.entry i k) (B.entry k l) (C.entry l j)
  have _ := hAB
  have _ := hBC
  rw [h2, ← sumFin_mul_left]

/-- Canonical zero-filled dummy matrix used only for total out-of-bounds defaults. -/
def dmatEmpty {α : Type} (R : RingOps α) : DMat α :=
  ⟨0, 0, fun _ _ => R.zero⟩

/-- Safe list indexing for matrices with total default. -/
def getMat {α : Type} (R : RingOps α) (mats : List (DMat α)) (idx : Nat) : DMat α :=
  mats.getD idx (dmatEmpty R)

/-- Dimension vector validity predicate mirroring `dims_valid` in `zed/lib/math/matrix_chain_dp.zed`:
    at least 2 dimensions (`>= 1` matrix) and every dimension strictly positive. -/
def dimsValid (dims : List Nat) : Prop :=
  dims.length ≥ 2 ∧ ∀ i, i < dims.length → dims.getD i 0 > 0

/-- Decidable Boolean checker for `dimsValid`. -/
def dimsValidBool (dims : List Nat) : Bool :=
  (dims.length ≥ 2) && dims.all (fun d => decide (d > 0))

theorem list_all_iff_getD {α : Type} (xs : List α) (p : α → Bool) (d : α) :
    xs.all p = true ↔ ∀ i, i < xs.length → p (xs.getD i d) = true := by
  induction xs with
  | nil =>
    simp
  | cons x xs ih =>
    constructor
    · intro h i hi
      simp only [List.all_cons, Bool.and_eq_true] at h
      cases i with
      | zero =>
        simpa [List.getD] using h.1
      | succ i =>
        simp only [List.length_cons] at hi
        have hi' : i < xs.length := Nat.lt_of_succ_lt_succ hi
        simpa [List.getD] using ih.mp h.2 i hi'
    · intro h
      simp only [List.all_cons, Bool.and_eq_true]
      constructor
      · have h0 := h 0 (Nat.zero_lt_succ xs.length)
        simpa [List.getD] using h0
      · apply ih.mpr
        intro i hi
        have hs := h (i + 1) (Nat.succ_lt_succ hi)
        simpa [List.getD] using hs

theorem dimsValidBool_iff (dims : List Nat) :
    dimsValidBool dims = true ↔ dimsValid dims := by
  simp only [dimsValidBool, dimsValid, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hlen, hall⟩
    refine ⟨hlen, fun i hi => ?_⟩
    have h := (list_all_iff_getD dims (fun d => decide (d > 0)) 0).mp hall i hi
    exact of_decide_eq_true h
  · rintro ⟨hlen, hall⟩
    refine ⟨hlen, (list_all_iff_getD dims (fun d => decide (d > 0)) 0).mpr ?_⟩
    intro i hi
    exact decide_eq_true (hall i hi)

/-- Matrix chain compatibility against a dimension vector `dims` of length `n + 1`:
    `mats.length + 1 = dims.length`, and every `mats[i]` has shape `dims[i] × dims[i+1]`. -/
def ChainMatchesDims {α : Type} (R : RingOps α) (mats : List (DMat α)) (dims : List Nat) : Prop :=
  dimsValid dims ∧
  mats.length + 1 = dims.length ∧
  ∀ i, i < mats.length →
    (getMat R mats i).rows = dims.getD i 0 ∧
    (getMat R mats i).cols = dims.getD (i + 1) 0

/-- Canonical left-to-right product of contiguous slice `mats[i ..= j]` (for `i <= j`). -/
def evalSlice {α : Type} (R : RingOps α) (mats : List (DMat α)) (i j : Nat) : DMat α :=
  if h : i < j then
    dmatMul R (evalSlice R mats i (j - 1)) (getMat R mats j)
  else
    getMat R mats i
termination_by j - i

theorem evalSlice_single {α : Type} (R : RingOps α) (mats : List (DMat α)) (i : Nat) :
    evalSlice R mats i i = getMat R mats i := by
  rw [evalSlice]
  simp

theorem evalSlice_step {α : Type} (R : RingOps α) (mats : List (DMat α))
    (i j : Nat) (h : i ≤ j) :
    evalSlice R mats i (j + 1) = dmatMul R (evalSlice R mats i j) (getMat R mats (j + 1)) := by
  rw [evalSlice]
  have hlt : i < j + 1 := Nat.lt_succ_of_le h
  simp [hlt]

theorem evalSlice_shape {α : Type} (R : RingOps α) (mats : List (DMat α)) (dims : List Nat)
    (hMatch : ChainMatchesDims R mats dims) (i j : Nat)
    (hij : i ≤ j) (hj : j < mats.length) :
    (evalSlice R mats i j).rows = dims.getD i 0 ∧
    (evalSlice R mats i j).cols = dims.getD (j + 1) 0 := by
  induction j with
  | zero =>
    have hi : i = 0 := Nat.le_zero.mp hij
    subst hi
    rw [evalSlice_single]
    exact hMatch.2.2 0 hj
  | succ j ih =>
    by_cases hEq : i = j + 1
    · subst hEq
      rw [evalSlice_single]
      exact hMatch.2.2 (j + 1) hj
    · have hij' : i ≤ j := by omega
      have hj' : j < mats.length := by omega
      rw [evalSlice_step R mats i j hij']
      have hPrev := ih hij' hj'
      have hCur := hMatch.2.2 (j + 1) hj
      exact ⟨hPrev.1, hCur.2⟩

/-- Splitting a contiguous slice `[i, j]` at any midpoint `k` (`i <= k < j`) preserves
    the exact associative matrix product:
    `evalSlice[i..j] = evalSlice[i..k] * evalSlice[k+1..j]`. -/
theorem evalSlice_split {α : Type} (R : RingOps α) (mats : List (DMat α)) (dims : List Nat)
    (hMatch : ChainMatchesDims R mats dims) (i k j : Nat)
    (hik : i ≤ k) (hkj : k < j) (hj : j < mats.length) :
    MatEq (evalSlice R mats i j)
          (dmatMul R (evalSlice R mats i k) (evalSlice R mats (k + 1) j)) := by
  induction j with
  | zero =>
    omega
  | succ j ih =>
    by_cases hk : k = j
    · subst hk
      rw [evalSlice_step R mats i k hik, evalSlice_single]
      exact MatEq.refl _
    · have hkj' : k < j := by omega
      have hj' : j < mats.length := by omega
      have hikj : i ≤ j := by omega
      have hk1j : k + 1 ≤ j := by omega
      rw [evalSlice_step R mats i j hikj]
      rw [evalSlice_step R mats (k + 1) j hk1j]
      have hIH := ih hkj' hj'
      have hLeftShape := evalSlice_shape R mats dims hMatch i k hik (by omega)
      have hMidShape := evalSlice_shape R mats dims hMatch (k + 1) j hk1j hj'
      have hRightShape := hMatch.2.2 (j + 1) hj
      have h1 : MatEq
          (dmatMul R (evalSlice R mats i j) (getMat R mats (j + 1)))
          (dmatMul R (dmatMul R (evalSlice R mats i k) (evalSlice R mats (k + 1) j))
                     (getMat R mats (j + 1))) := by
        apply dmatMul_congr R hIH (MatEq.refl _)
        have hShapeIJ := evalSlice_shape R mats dims hMatch i j hikj hj'
        rw [hShapeIJ.2, hRightShape.1]
      have h2 := dmatMul_assoc R
        (evalSlice R mats i k) (evalSlice R mats (k + 1) j) (getMat R mats (j + 1))
        (by rw [hLeftShape.2, hMidShape.1])
        (by rw [hMidShape.2, hRightShape.1])
      exact MatEq.trans h1 h2

/-! ============================================================================
    Part 2: Parenthesization Trees (`PTree`), Span Coverage, Cost Model,
            Associative Product Invariance, and Flat Arena IR Soundness
    ============================================================================ -/

/-- Closed integer range `[lo, lo+1, ..., hi]` when `lo <= hi`. -/
def rangeClosed (lo hi : Nat) : List Nat :=
  List.range' lo (hi - lo + 1)

theorem rangeClosed_single (i : Nat) : rangeClosed i i = [i] := by
  simp [rangeClosed]

theorem rangeClosed_split (i k j : Nat) (hik : i ≤ k) (hkj : k < j) :
    rangeClosed i j = rangeClosed i k ++ rangeClosed (k + 1) j := by
  simp only [rangeClosed]
  have hlen : j - i + 1 = (k - i + 1) + (j - (k + 1) + 1) := by omega
  have hstart : i + 1 * (k - i + 1) = k + 1 := by omega
  rw [hlen, ← hstart, ← List.range'_append]

/-- Binary parenthesization tree over matrix indices `0 .. n - 1`. -/
inductive PTree : Type where
  | leaf (idx : Nat) : PTree
  | node (left right : PTree) : PTree
  deriving Repr, DecidableEq

/-- Left-to-right sequence of leaf matrix indices in a `PTree`. -/
def PTree.fringe : PTree → List Nat
  | .leaf i => [i]
  | .node l r => l.fringe ++ r.fringe

/-- Number of binary matrix multiplications (internal nodes) in a `PTree`. -/
def PTree.mulCount : PTree → Nat
  | .leaf _ => 0
  | .node l r => l.mulCount + r.mulCount + 1

/-- Total node count (leaves + internal nodes) in a `PTree`. -/
def PTree.nodeCount : PTree → Nat
  | .leaf _ => 1
  | .node l r => l.nodeCount + r.nodeCount + 1

theorem PTree.fringe_length_eq_mulCount_succ (t : PTree) :
    t.fringe.length = t.mulCount + 1 := by
  induction t with
  | leaf _ => rfl
  | node l r ihl ihr =>
    simp only [PTree.fringe, PTree.mulCount, List.length_append, ihl, ihr]
    omega

theorem PTree.nodeCount_eq_two_mulCount_succ (t : PTree) :
    t.nodeCount = 2 * t.mulCount + 1 := by
  induction t with
  | leaf _ => rfl
  | node l r ihl ihr =>
    simp only [PTree.nodeCount, PTree.mulCount, ihl, ihr]
    omega

/-- Leftmost matrix index of a `PTree`. -/
def PTree.leftmost : PTree → Nat
  | .leaf i => i
  | .node l _ => l.leftmost

/-- Rightmost matrix index of a `PTree`. -/
def PTree.rightmost : PTree → Nat
  | .leaf i => i
  | .node _ r => r.rightmost

/-- Inductive well-formedness predicate: `t` is a valid parenthesization of the
    contiguous matrix slice `[lo, hi]` (with `lo <= hi`). -/
inductive PTree.Covers : PTree → Nat → Nat → Prop where
  | leaf (i : Nat) : PTree.Covers (.leaf i) i i
  | node {l r : PTree} {lo k hi : Nat}
      (hl : PTree.Covers l lo k)
      (hr : PTree.Covers r (k + 1) hi) :
      PTree.Covers (.node l r) lo hi

theorem PTree.Covers.le {t : PTree} {lo hi : Nat} (h : t.Covers lo hi) : lo ≤ hi := by
  induction h with
  | leaf _ => exact Nat.le_refl _
  | node _ _ ihl ihr => omega

theorem PTree.Covers.leftmost_eq {t : PTree} {lo hi : Nat} (h : t.Covers lo hi) :
    t.leftmost = lo := by
  induction h with
  | leaf _ => rfl
  | node _ _ ihl _ => exact ihl

theorem PTree.Covers.rightmost_eq {t : PTree} {lo hi : Nat} (h : t.Covers lo hi) :
    t.rightmost = hi := by
  induction h with
  | leaf _ => rfl
  | node _ _ _ ihr => exact ihr

theorem PTree.Covers.fringe_eq {t : PTree} {lo hi : Nat} (h : t.Covers lo hi) :
    t.fringe = rangeClosed lo hi := by
  induction h with
  | leaf i => exact (rangeClosed_single i).symm
  | node hl hr ihl ihr =>
    rename_i l r lo k hi
    simp only [PTree.fringe, ihl, ihr]
    have h1 := hl.le
    have h2 := hr.le
    exact (rangeClosed_split lo k hi h1 (by omega)).symm

theorem PTree.Covers.mulCount_eq {t : PTree} {lo hi : Nat} (h : t.Covers lo hi) :
    t.mulCount = hi - lo := by
  have hf := h.fringe_eq
  have hl := t.fringe_length_eq_mulCount_succ
  rw [hf] at hl
  simp only [rangeClosed, List.length_range'] at hl
  omega

/-- Exact scalar multiply-add cost of evaluating `t` against dimension vector `dims`. -/
def PTree.cost (dims : List Nat) : PTree → Nat
  | .leaf _ => 0
  | .node l r =>
    l.cost dims + r.cost dims +
    dims.getD l.leftmost 0 * dims.getD (l.rightmost + 1) 0 * dims.getD (r.rightmost + 1) 0

/-- Evaluates a `PTree` over any `RingOps α` and matrix list `mats`. -/
def PTree.eval {α : Type} (R : RingOps α) (mats : List (DMat α)) : PTree → DMat α
  | .leaf i => getMat R mats i
  | .node l r => dmatMul R (l.eval R mats) (r.eval R mats)

/-- Shape preservation for any covering `PTree`. -/
theorem PTree.eval_shape {α : Type} (R : RingOps α) (mats : List (DMat α)) (dims : List Nat)
    (hMatch : ChainMatchesDims R mats dims) {t : PTree} {lo hi : Nat}
    (hCov : t.Covers lo hi) (hHi : hi < mats.length) :
    (t.eval R mats).rows = dims.getD lo 0 ∧
    (t.eval R mats).cols = dims.getD (hi + 1) 0 := by
  induction hCov with
  | leaf i =>
    exact hMatch.2.2 i hHi
  | node hl hr ihl ihr =>
    have hk : _ < mats.length := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_succ _) hr.le) hHi
    exact ⟨(ihl hk).1, (ihr hHi).2⟩

/-- Core Associativity Soundness Theorem for Parenthesization Trees:
    EVERY valid parenthesization tree `t` covering `[lo, hi]` evaluates to the
    exact same matrix (entry-for-entry) as the canonical left-to-right product
    `evalSlice R mats lo hi` over any `RingOps α`! -/
theorem PTree.eval_eq_evalSlice {α : Type} (R : RingOps α) (mats : List (DMat α))
    (dims : List Nat) (hMatch : ChainMatchesDims R mats dims)
    {t : PTree} {lo hi : Nat} (hCov : t.Covers lo hi) (hHi : hi < mats.length) :
    MatEq (t.eval R mats) (evalSlice R mats lo hi) := by
  induction hCov with
  | leaf i =>
    rw [PTree.eval, evalSlice_single]
    exact MatEq.refl _
  | node hl hr ihl ihr =>
    rename_i l r lo k hi
    have hkLt : k < mats.length := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_succ _) hr.le) hHi
    have hL := ihl hkLt
    have hR := ihr hHi
    have hLShape := PTree.eval_shape R mats dims hMatch hl hkLt
    have hRShape := PTree.eval_shape R mats dims hMatch hr hHi
    have hCompat : (l.eval R mats).cols = (r.eval R mats).rows := by
      rw [hLShape.2, hRShape.1]
    have hMul := dmatMul_congr R hL hR hCompat
    have hrLe := hr.le
    have hSplit := evalSlice_split R mats dims hMatch lo k hi hl.le (by omega) hHi
    exact MatEq.trans hMul (MatEq.symm hSplit)

/-- Canonical left-to-right comb tree `((M_lo * M_{lo+1}) * ...) * M_hi`. -/
def ltrTree (lo hi : Nat) : PTree :=
  if _ : lo < hi then
    .node (ltrTree lo (hi - 1)) (.leaf hi)
  else
    .leaf lo
termination_by hi - lo

theorem ltrTree_single (i : Nat) : ltrTree i i = .leaf i := by
  rw [ltrTree]
  simp

theorem ltrTree_step (lo hi : Nat) (h : lo ≤ hi) :
    ltrTree lo (hi + 1) = .node (ltrTree lo hi) (.leaf (hi + 1)) := by
  rw [ltrTree]
  have hlt : lo < hi + 1 := Nat.lt_succ_of_le h
  simp [hlt]

theorem ltrTree_covers (lo hi : Nat) (h : lo ≤ hi) : (ltrTree lo hi).Covers lo hi := by
  induction hi with
  | zero =>
    have h0 : lo = 0 := Nat.le_zero.mp h
    subst h0
    rw [ltrTree_single]
    exact .leaf 0
  | succ hi ih =>
    by_cases hEq : lo = hi + 1
    · subst hEq
      rw [ltrTree_single]
      exact .leaf (hi + 1)
    · have hle : lo ≤ hi := by omega
      rw [ltrTree_step lo hi hle]
      exact .node (ih hle) (.leaf (hi + 1))

/-- Left-to-right scalar multiply-add count mirroring `left_to_right_chain_ops`
    in `zed/lib/math/matrix_chain.zed`. -/
def leftToRightOpsAux (dims : List Nat) (d0 : Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => leftToRightOpsAux dims d0 i + d0 * dims.getD (i + 1) 0 * dims.getD (i + 2) 0

def leftToRightOps (dims : List Nat) : Nat :=
  if dims.length < 2 then 0
  else leftToRightOpsAux dims (dims.getD 0 0) (dims.length - 2)

theorem ltrTree_cost_eq_leftToRightOpsAux (dims : List Nat) (k : Nat) :
    (ltrTree 0 k).cost dims = leftToRightOpsAux dims (dims.getD 0 0) k := by
  induction k with
  | zero =>
    rw [ltrTree_single]
    rfl
  | succ k ih =>
    rw [ltrTree_step 0 k (Nat.zero_le k)]
    simp only [PTree.cost, leftToRightOpsAux, ih]
    have hCov := ltrTree_covers 0 k (Nat.zero_le k)
    rw [hCov.leftmost_eq, hCov.rightmost_eq]
    simp [PTree.rightmost]

theorem ltrTree_cost_eq_leftToRightOps (dims : List Nat) (hValid : dimsValid dims) :
    (ltrTree 0 (dims.length - 2)).cost dims = leftToRightOps dims := by
  have hge : ¬ dims.length < 2 := by have := hValid.1; omega
  simp only [leftToRightOps, hge, ↓reduceIte]
  exact ltrTree_cost_eq_leftToRightOpsAux dims (dims.length - 2)

/-! ### Flat Arena IR (`ChainNode`, `ChainPlan`) Mirroring `zed/lib/math/matrix_chain.zed` -/

/-- Flat binary tree node mirroring `struct ChainNode` in `zed/lib/math/matrix_chain.zed`
    and `struct OptChainNode` in `zed/selfhost/opt/matrix_chain_opt.zed`. -/
structure ChainNode where
  isLeaf : Bool
  matIdx : Nat
  left : Nat
  right : Nat
  rows : Nat
  mid : Nat
  cols : Nat
  ops : Nat
  deriving Repr, DecidableEq

/-- Flat parenthesization plan mirroring `struct ChainPlan` / `struct OptChainPlan`. -/
structure ChainPlan where
  nodes : List ChainNode
  root : Nat
  totalOps : Nat
  leftToRightOps : Nat
  windowLimit : Nat
  chunkCount : Nat
  deriving Repr, DecidableEq

def dummyChainNode : ChainNode :=
  ⟨true, 0, 0, 0, 0, 0, 0, 0⟩

def getNode (nodes : List ChainNode) (idx : Nat) : ChainNode :=
  nodes.getD idx dummyChainNode

/-- Inductive soundness witness linking a flat arena node `idx` to a `PTree t`
    covering `[lo, hi]` with exact dimensions and multiplication cost. -/
inductive ArenaCovers (nodes : List ChainNode) (dims : List Nat) :
    Nat → PTree → Nat → Nat → Prop where
  | leaf (idx i : Nat)
      (hBound : idx < nodes.length)
      (hNd : getNode nodes idx =
        ⟨true, i, 0, 0, dims.getD i 0, 0, dims.getD (i + 1) 0, 0⟩) :
      ArenaCovers nodes dims idx (.leaf i) i i
  | node (idx lIdx rIdx : Nat) (l r : PTree) (lo k hi : Nat)
      (hBound : idx < nodes.length)
      (hLlt : lIdx < idx)
      (hRlt : rIdx < idx)
      (hL : ArenaCovers nodes dims lIdx l lo k)
      (hR : ArenaCovers nodes dims rIdx r (k + 1) hi)
      (hNd : getNode nodes idx =
        ⟨false, 0, lIdx, rIdx,
         dims.getD lo 0, dims.getD (k + 1) 0, dims.getD (hi + 1) 0,
         dims.getD lo 0 * dims.getD (k + 1) 0 * dims.getD (hi + 1) 0⟩) :
      ArenaCovers nodes dims idx (.node l r) lo hi

theorem ArenaCovers.toPTreeCovers {nodes : List ChainNode} {dims : List Nat}
    {idx lo hi : Nat} {t : PTree} (h : ArenaCovers nodes dims idx t lo hi) :
    t.Covers lo hi := by
  induction h with
  | leaf _ i _ _ => exact .leaf i
  | node _ _ _ _ _ _ _ _ _ _ _ _ _ _ ihl ihr => exact .node ihl ihr

theorem ArenaCovers.bound {nodes : List ChainNode} {dims : List Nat}
    {idx lo hi : Nat} {t : PTree} (h : ArenaCovers nodes dims idx t lo hi) :
    idx < nodes.length := by
  cases h with
  | leaf _ _ hb _ => exact hb
  | node _ _ _ _ _ _ _ _ hb _ _ _ _ _ => exact hb

theorem ArenaCovers.rows_cols {nodes : List ChainNode} {dims : List Nat}
    {idx lo hi : Nat} {t : PTree} (h : ArenaCovers nodes dims idx t lo hi) :
    (getNode nodes idx).rows = dims.getD lo 0 ∧
    (getNode nodes idx).cols = dims.getD (hi + 1) 0 := by
  cases h with
  | leaf _ _ _ hNd => rw [hNd]; exact ⟨rfl, rfl⟩
  | node _ _ _ _ _ _ _ _ _ _ _ _ _ hNd => rw [hNd]; exact ⟨rfl, rfl⟩

/-- Monotonicity of `ArenaCovers` under arena append (`nodes ++ extra`):
    appending new parent nodes never invalidates existing node indices! -/
theorem ArenaCovers.weaken_append {nodes extra : List ChainNode} {dims : List Nat}
    {idx lo hi : Nat} {t : PTree} (h : ArenaCovers nodes dims idx t lo hi) :
    ArenaCovers (nodes ++ extra) dims idx t lo hi := by
  induction h with
  | leaf idx i hB hNd =>
    have hGet : getNode (nodes ++ extra) idx = getNode nodes idx := by
      simp only [getNode, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left hB]
    exact .leaf idx i (by simp only [List.length_append]; omega) (hGet.trans hNd)
  | node idx lIdx rIdx l r lo k hi hB hLlt hRlt _ _ hNd ihl ihr =>
    have hGet : getNode (nodes ++ extra) idx = getNode nodes idx := by
      simp only [getNode, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left hB]
    exact .node idx lIdx rIdx l r lo k hi
      (by simp only [List.length_append]; omega) hLlt hRlt ihl ihr (hGet.trans hNd)

/-- Total fuel-indexed arena evaluator mirroring `eval_i64_node` / `eval_f64_node`. -/
def evalArena {α : Type} (R : RingOps α) (nodes : List ChainNode)
    (mats : List (DMat α)) : Nat → Nat → DMat α
  | 0, _ => dmatEmpty R
  | fuel + 1, idx =>
    let nd := getNode nodes idx
    if nd.isLeaf then getMat R mats nd.matIdx
    else dmatMul R (evalArena R nodes mats fuel nd.left) (evalArena R nodes mats fuel nd.right)

/-- Total fuel-indexed arena cost accumulator summing `nd.ops` over a subtree. -/
def arenaSubtreeOps (nodes : List ChainNode) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, idx =>
    let nd := getNode nodes idx
    if nd.isLeaf then 0
    else arenaSubtreeOps nodes fuel nd.left + arenaSubtreeOps nodes fuel nd.right + nd.ops

/-- Fuel-sufficiency theorem: any `ArenaCovers` node at `idx` evaluates identically
    to its underlying `PTree` for any `fuel > idx`. -/
theorem evalArena_eq_ptree_eval {α : Type} (R : RingOps α) (nodes : List ChainNode)
    (dims : List Nat) (mats : List (DMat α))
    {idx lo hi : Nat} {t : PTree}
    (hCov : ArenaCovers nodes dims idx t lo hi)
    (fuel : Nat) (hFuel : idx < fuel) :
    evalArena R nodes mats fuel idx = t.eval R mats := by
  induction hCov generalizing fuel with
  | leaf idx i _ hNd =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      simp only [evalArena, hNd, ↓reduceIte, PTree.eval]
  | node idx lIdx rIdx l r lo k hi _ hLlt hRlt _ _ hNd ihl ihr =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      simp only [evalArena, hNd, Bool.false_eq_true, ↓reduceIte, PTree.eval]
      rw [ihl fuel (by omega), ihr fuel (by omega)]

/-- Exact arena cost theorem: `arenaSubtreeOps` equals `t.cost dims` for any `fuel > idx`. -/
theorem arenaSubtreeOps_eq_ptree_cost {nodes : List ChainNode} {dims : List Nat}
    {idx lo hi : Nat} {t : PTree}
    (hCov : ArenaCovers nodes dims idx t lo hi)
    (fuel : Nat) (hFuel : idx < fuel) :
    arenaSubtreeOps nodes fuel idx = t.cost dims := by
  induction hCov generalizing fuel with
  | leaf idx i _ hNd =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      simp only [arenaSubtreeOps, hNd, ↓reduceIte, PTree.cost]
  | node idx lIdx rIdx l r lo k hi _ hLlt hRlt hL hR hNd ihl ihr =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      simp only [arenaSubtreeOps, hNd, Bool.false_eq_true, ↓reduceIte, PTree.cost]
      rw [ihl fuel (by omega), ihr fuel (by omega)]
      rw [hL.toPTreeCovers.leftmost_eq, hL.toPTreeCovers.rightmost_eq, hR.toPTreeCovers.rightmost_eq]

/-- End-to-end Arena Execution Soundness: evaluating any `ArenaCovers` node over
    dimension-compatible matrices yields the exact associative matrix product! -/
theorem evalArena_sound {α : Type} (R : RingOps α) (nodes : List ChainNode)
    (dims : List Nat) (mats : List (DMat α))
    (hMatch : ChainMatchesDims R mats dims)
    {idx lo hi : Nat} {t : PTree}
    (hCov : ArenaCovers nodes dims idx t lo hi)
    (hHi : hi < mats.length) :
    MatEq (evalArena R nodes mats (idx + 1) idx) (evalSlice R mats lo hi) := by
  rw [evalArena_eq_ptree_eval R nodes dims mats hCov (idx + 1) (Nat.lt_succ_self idx)]
  exact PTree.eval_eq_evalSlice R mats dims hMatch hCov.toPTreeCovers hHi


/-! ============================================================================
    Part 3: Exact `O(m^3)` Interval Dynamic Programming — Global Optimality,
            Achievability, LTR Dominance, Flat Table DP, and Exact Cubic Work
    ============================================================================ -/

/-- Scalar multiply-add cost of multiplying an `(i..k)` product by a `(k+1..j)` product. -/
def splitCost (dims : List Nat) (i k j : Nat) : Nat :=
  dims.getD i 0 * dims.getD (k + 1) 0 * dims.getD (j + 1) 0

/-- Minimum of `f k` over the non-empty integer interval `k ∈ [lo, lo + cnt]`. -/
def minOverSplits (f : Nat → Nat) (lo : Nat) : Nat → Nat
  | 0 => f lo
  | cnt + 1 => Nat.min (minOverSplits f lo cnt) (f (lo + cnt + 1))

/-- Leftmost minimizing split index `k ∈ [lo, lo + cnt]` using strict `<` tie-breaking,
    matching `if q < best_cost` in `solve_window_dp` (`zed/lib/math/matrix_chain.zed`). -/
def argminOverSplits (f : Nat → Nat) (lo : Nat) : Nat → Nat
  | 0 => lo
  | cnt + 1 =>
    let bestPrev := argminOverSplits f lo cnt
    let cand := lo + cnt + 1
    if f cand < f bestPrev then cand else bestPrev

theorem minOverSplits_le (f : Nat → Nat) (lo cnt k : Nat)
    (hLo : lo ≤ k) (hHi : k ≤ lo + cnt) :
    minOverSplits f lo cnt ≤ f k := by
  induction cnt with
  | zero =>
    have hk : k = lo := by omega
    subst hk
    exact Nat.le_refl _
  | succ cnt ih =>
    simp only [minOverSplits]
    by_cases hEq : k = lo + cnt + 1
    · subst hEq
      exact Nat.min_le_right _ _
    · have hHi' : k ≤ lo + cnt := by omega
      exact Nat.le_trans (Nat.min_le_left _ _) (ih hHi')

theorem argminOverSplits_bounds (f : Nat → Nat) (lo cnt : Nat) :
    lo ≤ argminOverSplits f lo cnt ∧ argminOverSplits f lo cnt ≤ lo + cnt := by
  induction cnt with
  | zero =>
    simp [argminOverSplits]
  | succ cnt ih =>
    simp only [argminOverSplits]
    split
    · omega
    · omega

theorem argminOverSplits_eq_min (f : Nat → Nat) (lo cnt : Nat) :
    f (argminOverSplits f lo cnt) = minOverSplits f lo cnt := by
  induction cnt with
  | zero => rfl
  | succ cnt ih =>
    simp only [argminOverSplits, minOverSplits]
    split
    · rename_i hlt
      rw [ih] at hlt
      exact (Nat.min_eq_right (Nat.le_of_lt hlt)).symm
    · rename_i hge
      rw [ih] at hge ⊢
      have hle : minOverSplits f lo cnt ≤ f (lo + cnt + 1) := Nat.not_lt.mp hge
      exact (Nat.min_eq_left hle).symm

/-- Mathematical specification of the exact minimum matrix-chain multiplication cost
    for subchain `[i, j]` (`optCost dims i j`). -/
def optCost (dims : List Nat) (i j : Nat) : Nat :=
  if _ : i < j then
    minOverSplits
      (fun k =>
        if _ : i ≤ k ∧ k < j then
          optCost dims i k + optCost dims (k + 1) j + splitCost dims i k j
        else 0)
      i (j - i - 1)
  else
    0
termination_by j - i

theorem optCost_diag (dims : List Nat) (i : Nat) : optCost dims i i = 0 := by
  rw [optCost]
  simp

theorem optCost_le_split (dims : List Nat) (i k j : Nat)
    (hik : i ≤ k) (hkj : k < j) :
    optCost dims i j ≤ optCost dims i k + optCost dims (k + 1) j + splitCost dims i k j := by
  rw [optCost]
  have hij : i < j := by omega
  simp only [hij, ↓reduceDIte]
  have hLe := minOverSplits_le
    (fun k' =>
      if _ : i ≤ k' ∧ k' < j then
        optCost dims i k' + optCost dims (k' + 1) j + splitCost dims i k' j
      else 0)
    i (j - i - 1) k hik (by omega)
  have hCond : i ≤ k ∧ k < j := ⟨hik, hkj⟩
  simp only [hCond] at hLe
  exact hLe

/-- Global Optimality of Interval DP: for EVERY valid parenthesization tree `t`
    covering `[lo, hi]`, `optCost dims lo hi ≤ t.cost dims`. -/
theorem optCost_le_ptree_cost (dims : List Nat) {t : PTree} {lo hi : Nat}
    (hCov : t.Covers lo hi) :
    optCost dims lo hi ≤ t.cost dims := by
  induction hCov with
  | leaf i =>
    rw [optCost_diag]
    exact Nat.zero_le _
  | node hl hr ihl ihr =>
    rename_i l r lo k hi
    have hlo : lo ≤ k := hl.le
    have hhi : k < hi := by have := hr.le; omega
    have hStep := optCost_le_split dims lo k hi hlo hhi
    simp only [PTree.cost, hl.leftmost_eq, hl.rightmost_eq, hr.rightmost_eq]
    simp only [splitCost] at hStep
    omega

/-- Optimal parenthesization tree reconstructed from the exact DP recurrence. -/
def dpOptTree (dims : List Nat) (i j : Nat) : PTree :=
  if _ : i < j then
    let f : Nat → Nat := fun k =>
      if _ : i ≤ k ∧ k < j then
        optCost dims i k + optCost dims (k + 1) j + splitCost dims i k j
      else 0
    let k := argminOverSplits f i (j - i - 1)
    if hK : i ≤ k ∧ k < j then
      have _ : k - i < j - i := by omega
      have _ : j - (k + 1) < j - i := by omega
      .node (dpOptTree dims i k) (dpOptTree dims (k + 1) j)
    else
      .leaf i
  else
    .leaf i
termination_by j - i

/-- Achievability & Coverage Theorem for `dpOptTree`: for any `i <= j`,
    `dpOptTree dims i j` covers `[i, j]` AND achieves the exact optimal cost `optCost dims i j`. -/
theorem dpOptTree_spec (dims : List Nat) (i j : Nat) (hij : i ≤ j) :
    (dpOptTree dims i j).Covers i j ∧ (dpOptTree dims i j).cost dims = optCost dims i j := by
  suffices h : ∀ d i j, j - i = d → i ≤ j →
      (dpOptTree dims i j).Covers i j ∧ (dpOptTree dims i j).cost dims = optCost dims i j by
    exact h (j - i) i j rfl hij
  intro d
  refine Nat.strongRecOn d ?_
  intro d ih i j hDiff hij
  by_cases hlt : i < j
  · rw [dpOptTree]
    simp only [hlt, ↓reduceDIte]
    let f : Nat → Nat := fun k =>
      if _ : i ≤ k ∧ k < j then
        optCost dims i k + optCost dims (k + 1) j + splitCost dims i k j
      else 0
    have hB := argminOverSplits_bounds f i (j - i - 1)
    have hMin := argminOverSplits_eq_min f i (j - i - 1)
    generalize hk : argminOverSplits f i (j - i - 1) = k at hB hMin ⊢
    have hCond : i ≤ k ∧ k < j := ⟨hB.1, by omega⟩
    simp only [hCond, and_self, ↓reduceDIte]
    have hL := ih (k - i) (by omega) i k rfl hCond.1
    have hR := ih (j - (k + 1)) (by omega) (k + 1) j rfl (by omega)
    constructor
    · exact .node hL.1 hR.1
    · simp only [PTree.cost]
      rw [hL.1.leftmost_eq, hL.1.rightmost_eq, hR.1.rightmost_eq, hL.2, hR.2]
      have hfk : f k = optCost dims i k + optCost dims (k + 1) j + splitCost dims i k j := by
        simp [f, hCond]
      have hOpt : optCost dims i j = minOverSplits f i (j - i - 1) := by
        rw [optCost]
        simp only [hlt, ↓reduceDIte]
        rfl
      rw [hOpt, ← hMin, hfk]
      rfl
  · have hEq : i = j := by omega
    subst hEq
    rw [dpOptTree, optCost_diag]
    simp only [Nat.lt_irrefl, ↓reduceDIte]
    exact ⟨.leaf i, rfl⟩

theorem dpOptTree_covers (dims : List Nat) (i j : Nat) (hij : i ≤ j) :
    (dpOptTree dims i j).Covers i j :=
  (dpOptTree_spec dims i j hij).1

theorem dpOptTree_cost_eq (dims : List Nat) (i j : Nat) (hij : i ≤ j) :
    (dpOptTree dims i j).cost dims = optCost dims i j :=
  (dpOptTree_spec dims i j hij).2

/-- Dominance over Left-to-Right Parenthesization: exact DP cost never exceeds
    naive left-to-right cost `leftToRightOps dims`. -/
theorem optCost_le_leftToRightOps (dims : List Nat) (hValid : dimsValid dims) :
    optCost dims 0 (dims.length - 2) ≤ leftToRightOps dims := by
  rw [← ltrTree_cost_eq_leftToRightOps dims hValid]
  exact optCost_le_ptree_cost dims (ltrTree_covers 0 (dims.length - 2) (Nat.zero_le _))

/-! ### Executable Bottom-Up Flat `m * m` Table DP Mirroring `solve_window_dp` -/

/-- Total list update `xs[i] := v` (matching former helper set_i (refactored/removed from `zed/lib/math/matrix_chain.zed`)). -/
def setNat (xs : List Nat) (i v : Nat) : List Nat :=
  xs.set i v

theorem setNat_length (xs : List Nat) (i v : Nat) :
    (setNat xs i v).length = xs.length := by
  simp [setNat]

theorem getD_setNat_same (xs : List Nat) (i v d : Nat) (hi : i < xs.length) :
    (setNat xs i v).getD i d = v := by
  simp [setNat, List.getD_eq_getElem?_getD, List.getElem?_set_self hi]

theorem getD_setNat_ne (xs : List Nat) (i j v d : Nat) (hne : i ≠ j) :
    (setNat xs i v).getD j d = xs.getD j d := by
  simp [setNat, List.getD_eq_getElem?_getD, List.getElem?_set_ne hne]

/-- Result of bottom-up flat-table `O(m^3)` window DP (`solve_window_dp`). -/
structure DpTable where
  cost : List Nat
  split : List Nat
  m : Nat
  deriving Repr, DecidableEq

/-- Inner `k`-loop of `solve_window_dp` scanning `k ∈ [i, i + kLen]` for interval `[i, j]`,
    tracking `(bestCost, bestK)` with strict `<` tie-breaking. -/
def dpBestSplitAux (d : List Nat) (c : List Nat) (m i j : Nat) :
    Nat → Nat → Nat → Nat × Nat
  | 0, bestCost, bestK => (bestCost, bestK)
  | rem + 1, bestCost, bestK =>
    let k := j - (rem + 1)
    let q := c.getD (i * m + k) 0 + c.getD ((k + 1) * m + j) 0 +
             d.getD i 0 * d.getD (k + 1) 0 * d.getD (j + 1) 0
    let (bc', bk') := if q < bestCost then (q, k) else (bestCost, bestK)
    dpBestSplitAux d c m i j rem bc' bk'

/-- Computes `(bestCost, bestK)` over all splits `i <= k < j` initialized at `k = i`. -/
def dpBestSplit (d : List Nat) (c : List Nat) (m i j : Nat) : Nat × Nat :=
  let q0 := c.getD (i * m + i) 0 + c.getD ((i + 1) * m + j) 0 +
            d.getD i 0 * d.getD (i + 1) 0 * d.getD (j + 1) 0
  if j > i + 1 then
    dpBestSplitAux d c m i j (j - i - 1) q0 i
  else
    (q0, i)

theorem dpBestSplitAux_bounds (d c : List Nat) (m i j rem bc bk : Nat)
    (hRem : rem ≤ j - i) (hBk : i ≤ bk ∧ bk < j) :
    i ≤ (dpBestSplitAux d c m i j rem bc bk).2 ∧
    (dpBestSplitAux d c m i j rem bc bk).2 < j := by
  induction rem generalizing bc bk with
  | zero => exact hBk
  | succ rem ih =>
    simp only [dpBestSplitAux]
    split
    · exact ih _ _ (by omega) (by omega)
    · exact ih _ _ (by omega) hBk

theorem dpBestSplit_bounds (d c : List Nat) (m i j : Nat) (hij : i < j) :
    i ≤ (dpBestSplit d c m i j).2 ∧ (dpBestSplit d c m i j).2 < j := by
  simp only [dpBestSplit]
  split
  · exact dpBestSplitAux_bounds d c m i j (j - i - 1) _ i (by omega) ⟨Nat.le_refl i, hij⟩
  · exact ⟨Nat.le_refl i, hij⟩

/-- Middle `i`-loop of `solve_window_dp` for a fixed `span`, iterating `i = 0 .. m - span`. -/
def dpFillSpan (d : List Nat) (m span : Nat) :
    Nat → List Nat → List Nat → List Nat × List Nat
  | 0, c, s => (c, s)
  | cnt + 1, c, s =>
    let (c1, s1) := dpFillSpan d m span cnt c s
    let i := cnt
    let j := i + span - 1
    let (bc, bk) := dpBestSplit d c1 m i j
    let idx := i * m + j
    (setNat c1 idx bc, setNat s1 idx bk)

/-- Outer `span`-loop of `solve_window_dp` for `span = 2 .. m`. -/
def dpFillAllSpans (d : List Nat) (m : Nat) :
    Nat → List Nat → List Nat → List Nat × List Nat
  | 0, c, s => (c, s)
  | k + 1, c, s =>
    let (c1, s1) := dpFillAllSpans d m k c s
    let span := k + 2
    dpFillSpan d m span (m + 1 - span) c1 s1

/-- Bottom-up `O(m^3)` flat-table DP solver mirroring `solve_window_dp` in `matrix_chain.zed`. -/
def solveWindowDp (d : List Nat) : DpTable :=
  let m := d.length - 1
  let sz := m * m
  let initC := List.replicate sz 0
  let initS := List.replicate sz 0
  let (c, s) := if m ≤ 1 then (initC, initS) else dpFillAllSpans d m (m - 1) initC initS
  ⟨c, s, m⟩

/-- Validity invariant for a flat `m * m` split table: every off-diagonal entry `(i, j)`
    with `i < j < m` stores a valid split point `i <= k < j`. -/
def SplitTableValid (s : List Nat) (m : Nat) : Prop :=
  s.length = m * m ∧
  ∀ i j, i < j → j < m → i ≤ s.getD (i * m + j) 0 ∧ s.getD (i * m + j) 0 < j

/-- Partial validity invariant for all intervals of width `<= maxSpan`. -/
def SplitTableValidUpTo (s : List Nat) (m maxSpan : Nat) : Prop :=
  s.length = m * m ∧
  ∀ i j, i < j → j < m → j - i + 1 ≤ maxSpan →
    i ≤ s.getD (i * m + j) 0 ∧ s.getD (i * m + j) 0 < j

theorem flat_idx_lt (m i j : Nat) (hi : i < m) (hj : j < m) : i * m + j < m * m := by
  have h1 : i + 1 ≤ m := hi
  have h2 : (i + 1) * m ≤ m * m := Nat.mul_le_mul_right m h1
  rw [Nat.add_mul, Nat.one_mul] at h2
  omega

theorem flat_idx_inj (m i1 j1 i2 j2 : Nat) (hj1 : j1 < m) (hj2 : j2 < m)
    (hEq : i1 * m + j1 = i2 * m + j2) : i1 = i2 ∧ j1 = j2 := by
  have hm : m > 0 := by omega
  have hDiv : (i1 * m + j1) / m = (i2 * m + j2) / m := congrArg (· / m) hEq
  have hMod : (i1 * m + j1) % m = (i2 * m + j2) % m := congrArg (· % m) hEq
  rw [Nat.mul_comm i1 m, Nat.mul_comm i2 m] at hDiv hMod
  rw [Nat.mul_add_div hm, Nat.mul_add_div hm, Nat.div_eq_of_lt hj1, Nat.div_eq_of_lt hj2,
      Nat.add_zero, Nat.add_zero] at hDiv
  rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hj1, Nat.mod_eq_of_lt hj2] at hMod
  exact ⟨hDiv, hMod⟩

theorem dpFillSpan_valid (d : List Nat) (m span cnt : Nat)
    (c s : List Nat)
    (hSpanLo : 2 ≤ span) (hSpanHi : span ≤ m) (hCnt : cnt ≤ m + 1 - span)
    (hPrev : SplitTableValidUpTo s m (span - 1)) :
    (dpFillSpan d m span cnt c s).2.length = m * m ∧
    (∀ i j, i < j → j < m → j - i + 1 ≤ span - 1 →
      i ≤ (dpFillSpan d m span cnt c s).2.getD (i * m + j) 0 ∧
      (dpFillSpan d m span cnt c s).2.getD (i * m + j) 0 < j) ∧
    (∀ i, i < cnt →
      let j := i + span - 1
      i ≤ (dpFillSpan d m span cnt c s).2.getD (i * m + j) 0 ∧
      (dpFillSpan d m span cnt c s).2.getD (i * m + j) 0 < j) := by
  induction cnt with
  | zero =>
    refine ⟨hPrev.1, hPrev.2, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ cnt ih =>
    have ih' := ih (by omega)
    rcases ih' with ⟨hLen1, hOld1, hNew1⟩
    simp only [dpFillSpan]
    let res1 := dpFillSpan d m span cnt c s
    let c1 := res1.1
    let s1 := res1.2
    let jCur := cnt + span - 1
    have hjCurLt : jCur < m := by omega
    have hCntLtJ : cnt < jCur := by omega
    have hCntLtM : cnt < m := by omega
    have hIdxLt : cnt * m + jCur < s1.length := by
      rw [hLen1]
      exact flat_idx_lt m cnt jCur hCntLtM hjCurLt
    have hBest := dpBestSplit_bounds d c1 m cnt jCur hCntLtJ
    refine ⟨by rw [setNat_length, hLen1], ?_, ?_⟩
    · intro i j hij hj hW
      have hNe : cnt * m + jCur ≠ i * m + j := by
        intro hEq
        have ⟨hI, hJ⟩ := flat_idx_inj m cnt jCur i j hjCurLt hj hEq
        omega
      rw [getD_setNat_ne _ _ _ _ _ hNe]
      exact hOld1 i j hij hj hW
    · intro i hi
      by_cases hEqI : i = cnt
      · subst hEqI
        rw [getD_setNat_same _ _ _ _ hIdxLt]
        exact hBest
      · have hi' : i < cnt := by omega
        have hjLt : i + span - 1 < m := by omega
        have hNe : cnt * m + jCur ≠ i * m + (i + span - 1) := by
          intro hEq
          have ⟨hI, _⟩ := flat_idx_inj m cnt jCur i (i + span - 1) hjCurLt hjLt hEq
          exact hEqI hI.symm
        rw [getD_setNat_ne _ _ _ _ _ hNe]
        exact hNew1 i hi'

theorem dpFillAllSpans_valid (d : List Nat) (m k : Nat) (c s : List Nat)
    (hk : k + 1 ≤ m) (hInit : SplitTableValidUpTo s m 1) :
    SplitTableValidUpTo (dpFillAllSpans d m k c s).2 m (k + 1) := by
  induction k with
  | zero =>
    exact hInit
  | succ k ih =>
    have hPrev := ih (by omega)
    simp only [dpFillAllSpans]
    have hStep := dpFillSpan_valid d m (k + 2) (m + 1 - (k + 2))
      (dpFillAllSpans d m k c s).1 (dpFillAllSpans d m k c s).2
      (by omega) (by omega) (Nat.le_refl _) hPrev
    refine ⟨hStep.1, fun i j hij hj hW => ?_⟩
    by_cases hEq : j - i + 1 = k + 2
    · have hI : i < m + 1 - (k + 2) := by omega
      have hJ : i + (k + 2) - 1 = j := by omega
      have hRes := hStep.2.2 i hI
      simpa only [hJ] using hRes
    · exact hStep.2.1 i j hij hj (by omega)

/-- Every split entry computed by `solveWindowDp` lies strictly inside `[i, j)`. -/
theorem solveWindowDp_split_valid (d : List Nat) :
    SplitTableValid (solveWindowDp d).split (solveWindowDp d).m := by
  simp only [solveWindowDp]
  by_cases hm : d.length - 1 ≤ 1
  · simp only [hm, ↓reduceIte]
    refine ⟨by simp, fun i j hij hj => by omega⟩
  · simp only [hm, ↓reduceIte]
    let m := d.length - 1
    have hInit : SplitTableValidUpTo (List.replicate (m * m) 0) m 1 := by
      refine ⟨by simp, fun i j hij hj hW => by omega⟩
    have hAll := dpFillAllSpans_valid d m (m - 1) (List.replicate (m * m) 0)
      (List.replicate (m * m) 0) (by omega) hInit
    refine ⟨hAll.1, fun i j hij hj => hAll.2 i j hij hj (by omega)⟩

/-- Reconstructs a `PTree` from a flat `m * m` split table `s` for subrange `[i, j]`. -/
def reconstructFromSplit (s : List Nat) (m i j : Nat) : PTree :=
  if _ : i < j then
    let k := s.getD (i * m + j) i
    if hK : i ≤ k ∧ k < j then
      have _ : k - i < j - i := by omega
      have _ : j - (k + 1) < j - i := by omega
      .node (reconstructFromSplit s m i k) (reconstructFromSplit s m (k + 1) j)
    else
      .leaf i
  else
    .leaf i
termination_by j - i

/-- Any valid split table reconstructs a well-formed `PTree` covering `[i, j]`. -/
theorem reconstructFromSplit_covers (s : List Nat) (m : Nat)
    (hValid : SplitTableValid s m) (i j : Nat) (hij : i ≤ j) (hj : j < m) :
    (reconstructFromSplit s m i j).Covers i j := by
  suffices h : ∀ d i j, j - i = d → i ≤ j → j < m →
      (reconstructFromSplit s m i j).Covers i j by
    exact h (j - i) i j rfl hij hj
  intro d
  refine Nat.strongRecOn d ?_
  intro d ih i j hDiff hij hj
  by_cases hlt : i < j
  · rw [reconstructFromSplit]
    simp only [hlt, ↓reduceDIte]
    have hIdx : i * m + j < s.length := by
      rw [hValid.1]
      exact flat_idx_lt m i j (by omega) hj
    have hGet : s.getD (i * m + j) i = s.getD (i * m + j) 0 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hIdx]
    have hSplit := hValid.2 i j hlt hj
    rw [← hGet] at hSplit
    let k := s.getD (i * m + j) i
    simp only [hSplit]
    exact .node (ih (k - i) (by omega) i k rfl hSplit.1 (by omega))
                (ih (j - (k + 1)) (by omega) (k + 1) j rfl (by omega) hj)
  · have hEq : i = j := by omega
    subst hEq
    rw [reconstructFromSplit]
    simp only [Nat.lt_irrefl, ↓reduceDIte]
    exact .leaf i

/-- Arena builder mirroring `build_window_tree` in `zed/lib/math/matrix_chain.zed`,
    emitting flat `ChainNode` records into `nodes` and returning `(nodes', rootIdx, ops)`. -/
def buildWindowArena (active : List Nat) (d s : List Nat) (m i j : Nat)
    (nodes : List ChainNode) : List ChainNode × Nat × Nat :=
  if _ : i < j then
    let k := s.getD (i * m + j) i
    if hK : i ≤ k ∧ k < j then
      have _ : k - i < j - i := by omega
      have _ : j - (k + 1) < j - i := by omega
      let (nodes1, lRoot, lOps) := buildWindowArena active d s m i k nodes
      let (nodes2, rRoot, rOps) := buildWindowArena active d s m (k + 1) j nodes1
      let rDim := d.getD i 0
      let mDim := d.getD (k + 1) 0
      let cDim := d.getD (j + 1) 0
      let mulOps := rDim * mDim * cDim
      let nd : ChainNode := ⟨false, 0, lRoot, rRoot, rDim, mDim, cDim, mulOps⟩
      let newIdx := nodes2.length
      (nodes2 ++ [nd], newIdx, lOps + rOps + mulOps)
    else
      (nodes, active.getD i 0, 0)
  else
    (nodes, active.getD i 0, 0)
termination_by j - i

/-! ### Exact `O(m^3)` Inner-Loop Work Identity (`windowDpWork`) -/

/-- Exact cumulative inner `k`-loop iteration count of `solve_window_dp` for
    spans `2 .. k + 1` on a window of `m` matrices:
    `∑_{s=1}^{k} (m - s) * s`. -/
def windowDpWorkAux (m : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => windowDpWorkAux m k + (m - (k + 1)) * (k + 1)

/-- Exact total inner `k`-loop iteration count of `solve_window_dp` for a window of `m` matrices. -/
def windowDpWork (m : Nat) : Nat :=
  if m ≤ 1 then 0 else windowDpWorkAux m (m - 1)

/-- Subtraction-free exact algebraic identity for `windowDpWorkAux`:
    `6 * windowDpWorkAux m k + k * (k + 1) * (2 * k + 1) = 3 * m * k * (k + 1)`. -/
theorem windowDpWorkAux_identity (m k : Nat) (hk : k ≤ m) :
    6 * windowDpWorkAux m k + k * (k + 1) * (2 * k + 1) = 3 * m * k * (k + 1) := by
  induction k with
  | zero => simp [windowDpWorkAux]
  | succ k ih =>
    have hk' : k ≤ m := by omega
    have hIH := ih hk'
    simp only [windowDpWorkAux]
    have hSub : (m - (k + 1)) * (k + 1) + (k + 1) * (k + 1) = m * (k + 1) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hk]
    have h6 : 6 * (m - (k + 1)) * (k + 1) + 6 * ((k + 1) * (k + 1)) = 6 * (m * (k + 1)) := by
      calc 6 * (m - (k + 1)) * (k + 1) + 6 * ((k + 1) * (k + 1))
          = 6 * ((m - (k + 1)) * (k + 1)) + 6 * ((k + 1) * (k + 1)) := by rw [Nat.mul_assoc]
        _ = 6 * ((m - (k + 1)) * (k + 1) + (k + 1) * (k + 1)) := by rw [← Nat.mul_add]
        _ = 6 * (m * (k + 1)) := by rw [hSub]
    have hExpand :
        6 * (windowDpWorkAux m k + (m - (k + 1)) * (k + 1)) =
        6 * windowDpWorkAux m k + 6 * (m - (k + 1)) * (k + 1) := by
      rw [Nat.mul_add, Nat.mul_assoc]
    rw [hExpand]
    -- Pure polynomial identity in `k` and `m`:
    have hPoly1 :
        (k + 1) * (k + 2) * (2 * (k + 1) + 1) =
        k * (k + 1) * (2 * k + 1) + 6 * ((k + 1) * (k + 1)) := by
      have h1 : (k + 1) * (k + 2) * (2 * (k + 1) + 1) =
          (k + 1) * ((k + 2) * (2 * k + 3)) := by
        have ht : 2 * (k + 1) + 1 = 2 * k + 3 := by omega
        rw [ht, Nat.mul_assoc]
      have h2 : (k + 2) * (2 * k + 3) = k * (2 * k + 1) + 6 * (k + 1) := by
        calc (k + 2) * (2 * k + 3)
            = k * (2 * k + 3) + 2 * (2 * k + 3) := Nat.add_mul k 2 (2 * k + 3)
          _ = k * (2 * k) + k * 3 + (2 * (2 * k) + 2 * 3) := by
              rw [Nat.mul_add, Nat.mul_add]
          _ = k * (2 * k) + k * 1 + 6 * k + 6 := by omega
          _ = k * (2 * k + 1) + 6 * (k + 1) := by
              rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
              omega
      rw [h1, h2, Nat.mul_add]
      have h3 : (k + 1) * (k * (2 * k + 1)) = k * (k + 1) * (2 * k + 1) := by
        rw [← Nat.mul_assoc, Nat.mul_comm (k + 1) k]
      have h4 : (k + 1) * (6 * (k + 1)) = 6 * ((k + 1) * (k + 1)) := by
        rw [Nat.mul_left_comm]
      rw [h3, h4]
    have hPoly2 :
        3 * m * (k + 1) * (k + 2) = 3 * m * k * (k + 1) + 6 * (m * (k + 1)) := by
      calc 3 * m * (k + 1) * (k + 2)
          = 3 * m * (k + 1) * k + 3 * m * (k + 1) * 2 := Nat.mul_add _ k 2
        _ = 3 * m * k * (k + 1) + 6 * (m * (k + 1)) := by
            have ha : 3 * m * (k + 1) * k = 3 * m * k * (k + 1) := by
              rw [Nat.mul_assoc, Nat.mul_comm (k + 1) k, ← Nat.mul_assoc]
            have hb : 3 * m * (k + 1) * 2 = 6 * (m * (k + 1)) := by
              have hc : 3 * m * (k + 1) = 3 * (m * (k + 1)) := Nat.mul_assoc 3 m (k + 1)
              rw [hc, Nat.mul_comm _ 2, ← Nat.mul_assoc]
            rw [ha, hb]
    rw [hPoly1, hPoly2]
    omega

/-- Exact Closed-Form Cubic Work Theorem:
    `6 * windowDpWork m = m * (m - 1) * (m + 1)` for all `m : Nat`! -/
theorem windowDpWork_closed_form (m : Nat) :
    6 * windowDpWork m = m * (m - 1) * (m + 1) := by
  unfold windowDpWork
  by_cases hm : m ≤ 1
  · simp only [hm, ↓reduceIte]
    have h0 : m - 1 = 0 := by omega
    rw [h0]
    simp
  · simp only [hm, ↓reduceIte]
    have hId := windowDpWorkAux_identity m (m - 1) (by omega)
    have hm1 : m - 1 + 1 = m := by omega
    rw [hm1] at hId
    have hDiff : 3 * m * (m - 1) * m =
        m * (m - 1) * (m + 1) + (m - 1) * m * (2 * (m - 1) + 1) := by
      have h1 : 3 * m * (m - 1) * m = (m - 1) * m * (3 * m) := by ac_rfl
      have h2 : m * (m - 1) * (m + 1) = (m - 1) * m * (m + 1) := by
        rw [Nat.mul_comm m (m - 1)]
      have h3 : m + 1 + (2 * (m - 1) + 1) = 3 * m := by omega
      rw [h1, h2, ← Nat.mul_add, h3]
    omega

/-- Exact `O(m^3)` upper bound: `windowDpWork m ≤ m^3` for all `m`. -/
theorem windowDpWork_le_cube (m : Nat) :
    windowDpWork m ≤ m * m * m := by
  have hClosed := windowDpWork_closed_form m
  cases m with
  | zero =>
    simp [windowDpWork]
  | succ m =>
    have h1 : (m + 1) * m * (m + 2) ≤ 6 * ((m + 1) * (m + 1) * (m + 1)) := by
      have ha : m ≤ m + 1 := Nat.le_succ m
      have hb : m + 2 ≤ 6 * (m + 1) := by omega
      have hc : (m + 1) * m ≤ (m + 1) * (m + 1) := Nat.mul_le_mul_left (m + 1) ha
      have hd := Nat.mul_le_mul hc hb
      have he : (m + 1) * (m + 1) * (6 * (m + 1)) = 6 * ((m + 1) * (m + 1) * (m + 1)) := by
        ac_rfl
      omega
    simp only [Nat.add_sub_cancel] at hClosed
    have hm2 : m + 1 + 1 = m + 2 := rfl
    rw [hm2] at hClosed
    omega

/-- Telescoping Potential Bound for any single DP chunk of size `m <= w`:
    `6 * windowDpWork m <= (m - 1) * w * (w + 1)`.
    Crucially, for `m = 0` or `m = 1` both sides are `0`; for `2 <= m <= w`,
    it is sharp at `m = w`! -/
theorem windowDpWork_potential_bound (m w : Nat) (hmw : m ≤ w) :
    6 * windowDpWork m ≤ (m - 1) * w * (w + 1) := by
  rw [windowDpWork_closed_form]
  have h1 : m * (m - 1) * (m + 1) = (m - 1) * (m * (m + 1)) := by ac_rfl
  have h2 : (m - 1) * w * (w + 1) = (m - 1) * (w * (w + 1)) := by ac_rfl
  rw [h1, h2]
  exact Nat.mul_le_mul_left (m - 1) (Nat.mul_le_mul hmw (Nat.add_le_add_right hmw 1))


/-! ============================================================================
    Part 4: `<= 50`-Window Chunk Partitioning, Multi-Level Hierarchical
            Reduction, Associative Product Preservation, Single-Window
            Global Optimality, and Tight Linear `O(N)` Scheduling Cost
    ============================================================================ -/

/-- Default maximum DP window size (`MAX_CHAIN_WINDOW = 50`) from
    `zed/lib/math/matrix_chain.zed` and `zed/selfhost/opt/matrix_chain_opt.zed`. -/
def MAX_CHAIN_WINDOW : Nat := 50

/-- Window validity predicate matching `plan_matrix_chain_windowed` (`2 <= w <= 50`). -/
def windowValid (w : Nat) : Prop :=
  2 ≤ w ∧ w ≤ MAX_CHAIN_WINDOW

def windowValidBool (w : Nat) : Bool :=
  decide (2 ≤ w) && decide (w ≤ MAX_CHAIN_WINDOW)

theorem windowValidBool_iff (w : Nat) : windowValidBool w = true ↔ windowValid w := by
  simp [windowValidBool, windowValid]

/-- Contiguous chunking of `xs` into non-empty runs of length at most `w` (for `w >= 1`). -/
def chunkList {α : Type} (xs : List α) (w : Nat) : List (List α) :=
  if h : w ≥ 1 ∧ xs.length > 0 then
    have _ : (xs.drop w).length < xs.length := by
      simp only [List.length_drop]
      omega
    xs.take w :: chunkList (xs.drop w) w
  else
    []
termination_by xs.length

theorem chunkList_nil {α : Type} (w : Nat) : chunkList ([] : List α) w = [] := by
  rw [chunkList]
  simp

theorem chunkList_nonempty_eq {α : Type} (xs : List α) (w : Nat)
    (hw : w ≥ 1) (hxs : xs.length > 0) :
    chunkList xs w = xs.take w :: chunkList (xs.drop w) w := by
  rw [chunkList]
  have hCond : w ≥ 1 ∧ xs.length > 0 := ⟨hw, hxs⟩
  simp only [hCond, and_self, ↓reduceDIte]

/-- Chunking preserves the exact element order: `(chunkList xs w).flatten = xs`. -/
theorem chunkList_flatten {α : Type} (xs : List α) (w : Nat) (hw : w ≥ 1) :
    (chunkList xs w).flatten = xs := by
  suffices h : ∀ n (xs : List α), xs.length = n → (chunkList xs w).flatten = xs by
    exact h xs.length xs rfl
  intro n
  refine Nat.strongRecOn n ?_
  intro n ih xs hlen
  by_cases h0 : xs.length > 0
  · rw [chunkList_nonempty_eq xs w hw h0, List.flatten_cons]
    have hDropLt : (xs.drop w).length < n := by
      simp only [List.length_drop]
      omega
    rw [ih (xs.drop w).length hDropLt (xs.drop w) rfl, List.take_append_drop]
  · have hEmpty : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hEmpty
    rw [chunkList_nil]
    rfl

/-- Every chunk in `chunkList xs w` has length in `[1, w]`. -/
theorem chunkList_bounds {α : Type} (xs : List α) (w : Nat) (hw : w ≥ 1) :
    ∀ c ∈ chunkList xs w, 1 ≤ c.length ∧ c.length ≤ w := by
  suffices h : ∀ n (xs : List α), xs.length = n →
      ∀ c ∈ chunkList xs w, 1 ≤ c.length ∧ c.length ≤ w by
    exact h xs.length xs rfl
  intro n
  refine Nat.strongRecOn n ?_
  intro n ih xs hlen c hc
  by_cases h0 : xs.length > 0
  · rw [chunkList_nonempty_eq xs w hw h0] at hc
    cases hc with
    | head _ =>
      simp only [List.length_take]
      omega
    | tail _ hTail =>
      have hDropLt : (xs.drop w).length < n := by
        simp only [List.length_drop]
        omega
      exact ih (xs.drop w).length hDropLt (xs.drop w) rfl c hTail
  · have hEmpty : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hEmpty
    rw [chunkList_nil] at hc
    cases hc

/-- Exact ceiling-division formula for chunk count:
    `(chunkList xs w).length = (xs.length + w - 1) / w`. -/
theorem chunkList_length {α : Type} (xs : List α) (w : Nat) (hw : w ≥ 1) :
    (chunkList xs w).length = (xs.length + w - 1) / w := by
  suffices h : ∀ n (xs : List α), xs.length = n →
      (chunkList xs w).length = (n + w - 1) / w by
    exact h xs.length xs rfl
  intro n
  refine Nat.strongRecOn n ?_
  intro n ih xs hlen
  by_cases h0 : n = 0
  · subst h0
    have hEmpty : xs = [] := List.eq_nil_of_length_eq_zero hlen
    subst hEmpty
    rw [chunkList_nil]
    simp only [List.length_nil]
    have hlt : 0 + w - 1 < w := by omega
    exact (Nat.div_eq_of_lt hlt).symm
  · have hPos : xs.length > 0 := by omega
    rw [chunkList_nonempty_eq xs w hw hPos, List.length_cons]
    by_cases hLe : n ≤ w
    · have hDropNil : xs.drop w = [] := List.drop_eq_nil_of_le (by omega)
      rw [hDropNil, chunkList_nil, List.length_nil]
      have hLo : w ≤ n + w - 1 := by omega
      have hHi : n + w - 1 < w + w := by omega
      have hDiv : (n + w - 1) / w = 1 := by
        have hSub : n + w - 1 = (n - 1) + w := by omega
        rw [hSub, Nat.add_div_right _ (by omega), Nat.div_eq_of_lt (by omega)]
      omega
    · have hDropLen : (xs.drop w).length = n - w := by
        simp only [List.length_drop, hlen]
      have hDropLt : n - w < n := by omega
      rw [ih (n - w) hDropLt (xs.drop w) hDropLen]
      have hStep : n + w - 1 = (n - w + w - 1) + w := by omega
      rw [hStep, Nat.add_div_right _ (by omega)]

/-- Ceiling division strictly decreases any `n >= 2` when `w >= 2`:
    `(n + w - 1) / w < n` and `(n + w - 1) / w >= 1`. -/
theorem ceil_div_strict_decrease (n w : Nat) (hn : n ≥ 2) (hw : w ≥ 2) :
    1 ≤ (n + w - 1) / w ∧ (n + w - 1) / w < n := by
  constructor
  · have h1 : w ≤ n + w - 1 := by omega
    have h2 : w / w ≤ (n + w - 1) / w := Nat.div_le_div_right h1
    rw [Nat.div_self (by omega)] at h2
    exact h2
  · have hMul : n + w - 1 < n * w := by
      have h1 : 2 * n ≤ n * w := by
        have := Nat.mul_le_mul_left n hw
        rw [Nat.mul_comm] at this
        omega
      have h2 : w ≤ (n - 1) * w := by
        have : 1 ≤ n - 1 := by omega
        have := Nat.mul_le_mul_right w this
        simpa using this
      have h3 : n * w = (n - 1) * w + w := by
        have : n = (n - 1) + 1 := by omega
        conv => lhs; rw [this]
        rw [Nat.add_mul, Nat.one_mul]
      have h4 : n - 1 ≤ (n - 1) * w - 1 := by
        have : (n - 1) * 2 ≤ (n - 1) * w := Nat.mul_le_mul_left (n - 1) hw
        omega
      omega
    exact (Nat.div_lt_iff_lt_mul (by omega)).mpr hMul

/-! ### Active Frontier Invariant & Hierarchical Chunked DP Planner -/

/-- Inductive invariant for an active frontier `active : List PTree` during multi-level
    chunked matrix-chain reduction: the subtrees in `active` partition `[lo, hi]`
    into contiguous non-overlapping spans in exact left-to-right order. -/
inductive ActiveCovers : List PTree → Nat → Nat → Prop where
  | single {t : PTree} {lo hi : Nat} (h : t.Covers lo hi) :
      ActiveCovers [t] lo hi
  | cons {t : PTree} {rest : List PTree} {lo k hi : Nat}
      (ht : t.Covers lo k)
      (hrest : ActiveCovers rest (k + 1) hi) :
      ActiveCovers (t :: rest) lo hi

theorem ActiveCovers.nonempty {xs : List PTree} {lo hi : Nat} (h : ActiveCovers xs lo hi) :
    xs ≠ [] := by
  cases h <;> simp

theorem ActiveCovers.le {xs : List PTree} {lo hi : Nat} (h : ActiveCovers xs lo hi) :
    lo ≤ hi := by
  induction h with
  | single ht => exact ht.le
  | cons ht _ ih => have := ht.le; omega

theorem ActiveCovers.append {xs ys : List PTree} {lo k hi : Nat}
    (hx : ActiveCovers xs lo k) (hy : ActiveCovers ys (k + 1) hi) :
    ActiveCovers (xs ++ ys) lo hi := by
  induction hx with
  | single ht =>
    exact .cons ht hy
  | cons ht _ ih =>
    exact .cons ht (ih hy)

theorem ActiveCovers.split_append {xs ys : List PTree} {lo hi : Nat}
    (h : ActiveCovers (xs ++ ys) lo hi) (hx : xs ≠ []) (hy : ys ≠ []) :
    ∃ k, ActiveCovers xs lo k ∧ ActiveCovers ys (k + 1) hi := by
  induction xs generalizing lo with
  | nil => exact absurd rfl hx
  | cons x rest ih =>
    cases rest with
    | nil =>
      simp only [List.cons_append, List.nil_append] at h
      cases h with
      | single _ =>
        exact absurd rfl hy
      | cons ht hrest =>
        rename_i k
        exact ⟨k, .single ht, hrest⟩
    | cons y rest' =>
      simp only [List.cons_append] at h
      cases h with
      | cons ht hrest =>
        rename_i k1
        have hNe : (y :: rest') ≠ [] := by simp
        obtain ⟨k2, hL, hR⟩ := ih hrest hNe
        exact ⟨k2, .cons ht hL, hR⟩

/-- Composes a non-empty list of active subtrees `chunk` according to a parenthesization
    tree `shape` whose leaves index positions `0 .. chunk.length - 1` inside `chunk`. -/
def composeChunkTrees (chunk : List PTree) : PTree → PTree
  | .leaf i => chunk.getD i (.leaf 0)
  | .node l r => .node (composeChunkTrees chunk l) (composeChunkTrees chunk r)

/-- Helper: boundary spans of `ActiveCovers` slice `[i, j]` inside `chunk`. -/
theorem ActiveCovers_slice_exists {chunk : List PTree} {lo hi : Nat}
    (h : ActiveCovers chunk lo hi) (i j : Nat)
    (hij : i ≤ j) (hj : j < chunk.length) :
    ∃ a b, ActiveCovers ((chunk.drop i).take (j - i + 1)) a b ∧
      a = (chunk.getD i (.leaf 0)).leftmost ∧
      b = (chunk.getD j (.leaf 0)).rightmost := by
  induction h generalizing i j with
  | single ht =>
    rename_i t lo hi
    simp only [List.length_singleton] at hj
    have hi0 : i = 0 := by omega
    have hj0 : j = 0 := by omega
    subst hi0 hj0
    refine ⟨lo, hi, ?_, ?_, ?_⟩
    · simpa using ActiveCovers.single ht
    · simp [List.getD, ht.leftmost_eq]
    · simp [List.getD, ht.rightmost_eq]
  | cons ht hrest ih =>
    rename_i t rest lo k hi
    cases i with
    | zero =>
      cases j with
      | zero =>
        refine ⟨lo, k, ?_, ?_, ?_⟩
        · simpa using ActiveCovers.single ht
        · simp [List.getD, ht.leftmost_eq]
        · simp [List.getD, ht.rightmost_eq]
      | succ j =>
        simp only [List.length_cons] at hj
        have hj' : j < rest.length := Nat.lt_of_succ_lt_succ hj
        obtain ⟨a, b, hSub, ha, hb⟩ := ih 0 j (Nat.zero_le j) hj'
        have hFirst : a = k + 1 := by
          cases hrest with
          | single hs =>
            rw [ha]; simp [List.getD, hs.leftmost_eq]
          | cons hs _ =>
            rw [ha]; simp [List.getD, hs.leftmost_eq]
        subst hFirst
        refine ⟨lo, b, ?_, ?_, ?_⟩
        · simp only [List.drop_zero, Nat.sub_zero, List.take_succ_cons]
          have hSub' : ActiveCovers (rest.take (j + 1)) (k + 1) b := by
            simpa only [List.drop_zero, Nat.sub_zero] using hSub
          exact .cons ht hSub'
        · simp [List.getD, ht.leftmost_eq]
        · simpa [List.getD] using hb
    | succ i =>
      cases j with
      | zero => omega
      | succ j =>
        simp only [List.length_cons] at hj
        have hij' : i ≤ j := Nat.le_of_succ_le_succ hij
        have hj' : j < rest.length := Nat.lt_of_succ_lt_succ hj
        obtain ⟨a, b, hSub, ha, hb⟩ := ih i j hij' hj'
        refine ⟨a, b, ?_, ?_, ?_⟩
        · have hSubEq : (j + 1) - (i + 1) + 1 = j - i + 1 := by omega
          simpa only [List.drop_succ_cons, hSubEq] using hSub
        · simpa [List.getD] using ha
        · simpa [List.getD] using hb

theorem ActiveCovers_head_leftmost {chunk : List PTree} {lo hi : Nat}
    (h : ActiveCovers chunk lo hi) :
    (chunk.getD 0 (.leaf 0)).leftmost = lo := by
  cases h with
  | single ht => simp [List.getD, ht.leftmost_eq]
  | cons ht _ => simp [List.getD, ht.leftmost_eq]

theorem ActiveCovers_last_rightmost {chunk : List PTree} {lo hi : Nat}
    (h : ActiveCovers chunk lo hi) :
    (chunk.getD (chunk.length - 1) (.leaf 0)).rightmost = hi := by
  induction h with
  | single ht => simp [List.getD, ht.rightmost_eq]
  | cons _ hrest ih =>
    cases hrest with
    | single hr =>
      simpa [List.getD] using ih
    | cons _ _ =>
      simp only [List.length_cons, Nat.add_sub_cancel] at ih ⊢
      simpa [List.getD] using ih

theorem ActiveCovers_adj_boundary {chunk : List PTree} {lo hi : Nat}
    (h : ActiveCovers chunk lo hi) (k : Nat) (hk : k + 1 < chunk.length) :
    (chunk.getD (k + 1) (.leaf 0)).leftmost = (chunk.getD k (.leaf 0)).rightmost + 1 := by
  induction h generalizing k with
  | single _ =>
    simp only [List.length_singleton] at hk
    omega
  | cons ht hrest ih =>
    rename_i t rest lo m hi
    cases k with
    | zero =>
      have hHead := ActiveCovers_head_leftmost hrest
      simp only [List.getD, Nat.zero_add, List.getElem?_cons_succ, List.getElem?_cons_zero,
                 Option.getD_some] at hHead ⊢
      rw [hHead, ht.rightmost_eq]
    | succ k =>
      simp only [List.length_cons] at hk
      exact ih k (Nat.lt_of_succ_lt_succ hk)

/-- Composing a chunk `ActiveCovers chunk lo hi` using ANY valid `PTree shape` covering
    `[0, chunk.length - 1]` produces a single `PTree` covering `[lo, hi]`! -/
theorem composeChunkTrees_covers {chunk : List PTree} {lo hi : Nat}
    (hChunk : ActiveCovers chunk lo hi) {shape : PTree} {i j : Nat}
    (hShape : shape.Covers i j) (hj : j < chunk.length) :
    (composeChunkTrees chunk shape).Covers
      (chunk.getD i (.leaf 0)).leftmost
      (chunk.getD j (.leaf 0)).rightmost := by
  induction hShape with
  | leaf idx =>
    simp only [composeChunkTrees]
    obtain ⟨a, b, hSub, ha, hb⟩ := ActiveCovers_slice_exists hChunk idx idx (Nat.le_refl idx) hj
    have hTake : (chunk.drop idx).take 1 = [chunk.getD idx (.leaf 0)] := by
      have hElem : chunk[idx]? = some (chunk.getD idx (.leaf 0)) := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
      cases hDrop : chunk.drop idx with
      | nil =>
        have : (chunk.drop idx).length = 0 := by rw [hDrop]; rfl
        simp only [List.length_drop] at this
        omega
      | cons x xs =>
        have hx : x = chunk.getD idx (.leaf 0) := by
          have h0 : (chunk.drop idx)[0]? = some x := by rw [hDrop]; rfl
          rw [List.getElem?_drop, Nat.add_zero, hElem] at h0
          injection h0 with hEq
          exact hEq.symm
        simp [hx]
    have hSub' : ActiveCovers [chunk.getD idx (.leaf 0)] a b := by
      have h1 : idx - idx + 1 = 1 := by omega
      rw [h1, hTake] at hSub
      exact hSub
    cases hSub' with
    | single hCov =>
      rw [← ha, ← hb]
      exact hCov
    | cons _ hNil =>
      exact absurd rfl hNil.nonempty
  | node hl hr ihl ihr =>
    rename_i l r i k j
    have hkLt : k < chunk.length := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_succ _) hr.le) hj
    have hk1Lt : k + 1 < chunk.length := Nat.lt_of_le_of_lt hr.le hj
    have hL := ihl hkLt
    have hR := ihr hj
    have hAdj := ActiveCovers_adj_boundary hChunk k hk1Lt
    rw [hAdj] at hR
    exact .node hL hR

/-- Extracts the `chunk.length + 1` boundary dimensions of an active chunk
    (mirroring `sub_dims` in `reduce_one_level` of `zed/lib/math/matrix_chain.zed`). -/
def chunkDims (dims : List Nat) (chunk : List PTree) : List Nat :=
  match chunk with
  | [] => []
  | t :: rest =>
    dims.getD t.leftmost 0 ::
      (rest.map (fun u => dims.getD u.leftmost 0)) ++
      [dims.getD ((chunk.getD (chunk.length - 1) (.leaf 0)).rightmost + 1) 0]

/-- Reduces a single non-empty chunk of active subtrees via `O(m^3)` DP into one `PTree`. -/
def reduceChunk (dims : List Nat) (chunk : List PTree) : PTree :=
  match chunk with
  | [] => .leaf 0
  | [t] => t
  | t :: rest =>
    let c := t :: rest
    let cd := chunkDims dims c
    let shape := dpOptTree cd 0 (c.length - 1)
    composeChunkTrees c shape

/-- Every `reduceChunk` collapses a chunk covering `[lo, hi]` into a single `PTree`
    covering the exact same span `[lo, hi]`. -/
theorem reduceChunk_covers (dims : List Nat) {chunk : List PTree} {lo hi : Nat}
    (hChunk : ActiveCovers chunk lo hi) :
    (reduceChunk dims chunk).Covers lo hi := by
  cases chunk with
  | nil => exact absurd rfl hChunk.nonempty
  | cons t rest =>
    cases rest with
    | nil =>
      cases hChunk with
      | single ht => exact ht
      | cons _ hNil => exact absurd rfl hNil.nonempty
    | cons t2 rest2 =>
      simp only [reduceChunk]
      let c := t :: t2 :: rest2
      have hLenPos : c.length - 1 < c.length := by simp [c]
      have hShape := dpOptTree_covers (chunkDims dims c) 0 (c.length - 1) (Nat.zero_le _)
      have hComp := composeChunkTrees_covers hChunk hShape hLenPos
      rw [ActiveCovers_head_leftmost hChunk, ActiveCovers_last_rightmost hChunk] at hComp
      exact hComp

/-- Reduces one full level of `active` subtrees in contiguous chunks of size `<= w`,
    mirroring `reduce_one_level` in `zed/lib/math/matrix_chain.zed`. -/
def reduceOneLevelTree (dims : List Nat) (w : Nat) (active : List PTree) : List PTree :=
  (chunkList active w).map (reduceChunk dims)

theorem reduceOneLevelTree_length (dims : List Nat) (w : Nat) (active : List PTree)
    (hw : w ≥ 1) :
    (reduceOneLevelTree dims w active).length = (active.length + w - 1) / w := by
  simp only [reduceOneLevelTree, List.length_map]
  exact chunkList_length active w hw

/-- Level Invariant Preservation: `reduceOneLevelTree` maps any `ActiveCovers active lo hi`
    to `ActiveCovers (reduceOneLevelTree dims w active) lo hi`. -/
theorem reduceOneLevelTree_preserves_covers (dims : List Nat) (w : Nat) (hw : w ≥ 1)
    {active : List PTree} {lo hi : Nat} (hAct : ActiveCovers active lo hi) :
    ActiveCovers (reduceOneLevelTree dims w active) lo hi := by
  have hFlat := chunkList_flatten active w hw
  have hBnd := chunkList_bounds active w hw
  simp only [reduceOneLevelTree]
  generalize chunkList active w = cs at hFlat hBnd ⊢
  induction cs generalizing active lo with
  | nil =>
    simp only [List.flatten_nil] at hFlat
    exact absurd hFlat.symm hAct.nonempty
  | cons c rest ih =>
    simp only [List.flatten_cons] at hFlat
    cases rest with
    | nil =>
      simp only [List.flatten_nil, List.append_nil] at hFlat
      subst hFlat
      simp only [List.map_cons, List.map_nil]
      exact .single (reduceChunk_covers dims hAct)
    | cons c2 rest2 =>
      have hcNe : c ≠ [] := by
        have h1 := (hBnd c (List.mem_cons_self ..)).1
        intro hNil
        subst hNil
        simp at h1
      have hRestNe : (c2 :: rest2).flatten ≠ [] := by
        have h2 := (hBnd c2 (List.mem_cons_of_mem c (List.mem_cons_self ..))).1
        intro hNil
        simp only [List.flatten_cons, List.append_eq_nil_iff] at hNil
        have hC2Nil := hNil.1
        subst hC2Nil
        simp at h2
      rw [← hFlat] at hAct
      obtain ⟨k, hC, hRest⟩ := ActiveCovers.split_append hAct hcNe hRestNe
      simp only [List.map_cons]
      have hHeadCov := reduceChunk_covers dims hC
      have hTailCov := ih hRest rfl (fun x hx => hBnd x (List.mem_cons_of_mem c hx))
      exact .cons hHeadCov hTailCov

/-- Multi-level hierarchical reduction loop mirroring `plan_matrix_chain_windowed`:
    repeatedly applies `reduceOneLevelTree` with window `w >= 2` until 1 root remains.
    Terminates unconditionally by strict decrease `(n + w - 1) / w < n`. -/
def reduceAllLevelsTree (dims : List Nat) (w : Nat) (active : List PTree) : PTree :=
  if h : w ≥ 2 ∧ active.length ≥ 2 then
    have _ : (reduceOneLevelTree dims w active).length < active.length := by
      rw [reduceOneLevelTree_length dims w active (by omega)]
      exact (ceil_div_strict_decrease active.length w h.2 h.1).2
    reduceAllLevelsTree dims w (reduceOneLevelTree dims w active)
  else
    active.getD 0 (.leaf 0)
termination_by active.length

/-- Multi-level reduction preserves span coverage `[lo, hi]` all the way to the root. -/
theorem reduceAllLevelsTree_covers (dims : List Nat) (w : Nat) (hw : w ≥ 2)
    {active : List PTree} {lo hi : Nat} (hAct : ActiveCovers active lo hi) :
    (reduceAllLevelsTree dims w active).Covers lo hi := by
  suffices h : ∀ n (active : List PTree) (lo hi : Nat),
      active.length = n → ActiveCovers active lo hi →
      (reduceAllLevelsTree dims w active).Covers lo hi by
    exact h active.length active lo hi rfl hAct
  intro n
  refine Nat.strongRecOn n ?_
  intro n ih active lo hi hLen hAct
  by_cases hGe : active.length ≥ 2
  · rw [reduceAllLevelsTree]
    have hCond : w ≥ 2 ∧ active.length ≥ 2 := ⟨hw, hGe⟩
    simp only [hCond, and_self, ↓reduceDIte]
    have hNextLen : (reduceOneLevelTree dims w active).length < n := by
      rw [reduceOneLevelTree_length dims w active (by omega), hLen]
      exact (ceil_div_strict_decrease n w (by omega) hw).2
    have hNextCov := reduceOneLevelTree_preserves_covers dims w (by omega) hAct
    exact ih _ hNextLen _ lo hi rfl hNextCov
  · rw [reduceAllLevelsTree]
    have hNot : ¬ (w ≥ 2 ∧ active.length ≥ 2) := by omega
    simp only [hNot, ↓reduceDIte]
    cases hAct with
    | single ht =>
      simpa [List.getD] using ht
    | cons _ hrest =>
      cases hrest with
      | single _ =>
        simp only [List.length_cons] at hGe
        omega
      | cons _ _ =>
        simp only [List.length_cons] at hGe
        omega

/-- Initial leaf frontier `[leaf 0, leaf 1, ..., leaf (n - 1)]`. -/
def initLeaves (n : Nat) : List PTree :=
  (List.range n).map PTree.leaf

theorem initLeaves_covers_aux (start len : Nat) (hlen : len ≥ 1) :
    ActiveCovers ((List.range' start len).map PTree.leaf) start (start + len - 1) := by
  induction len generalizing start with
  | zero => omega
  | succ len ih =>
    cases len with
    | zero =>
      simp only [List.range'_succ, List.range'_zero, List.map_cons, List.map_nil]
      have hEnd : start + 1 - 1 = start := by omega
      rw [hEnd]
      exact .single (.leaf start)
    | succ len' =>
      simp only [List.range'_succ, List.map_cons]
      have hTail := ih (start + 1) (by omega)
      have hEnd : start + 1 + (len' + 1) - 1 = start + (len' + 1 + 1) - 1 := by omega
      rw [hEnd] at hTail
      exact .cons (.leaf start) hTail

theorem initLeaves_covers (n : Nat) (hn : n ≥ 1) :
    ActiveCovers (initLeaves n) 0 (n - 1) := by
  simp only [initLeaves, List.range_eq_range']
  simpa using initLeaves_covers_aux 0 n hn

/-- Top-level `<= w`-chunked matrix-chain DP planner (`w = 50` by default). -/
def planChunkedTree (dims : List Nat) (w : Nat) : PTree :=
  reduceAllLevelsTree dims w (initLeaves (dims.length - 1))

/-- End-to-End Coverage Theorem for `planChunkedTree`:
    for any valid `dims` and `w >= 2`, the produced tree covers `[0, n - 1]`. -/
theorem planChunkedTree_covers (dims : List Nat) (w : Nat)
    (hValid : dimsValid dims) (hw : w ≥ 2) :
    (planChunkedTree dims w).Covers 0 (dims.length - 2) := by
  unfold planChunkedTree
  have hn : dims.length - 1 ≥ 1 := by have := hValid.1; omega
  have hInit := initLeaves_covers (dims.length - 1) hn
  have hSub : dims.length - 1 - 1 = dims.length - 2 := by omega
  rw [hSub] at hInit
  exact reduceAllLevelsTree_covers dims w hw hInit

/-- End-to-End Exact Multiplication Count Theorem:
    `planChunkedTree` executes exactly `n - 1` matrix multiplications (for `n = dims.length - 1`). -/
theorem planChunkedTree_mulCount (dims : List Nat) (w : Nat)
    (hValid : dimsValid dims) (hw : w ≥ 2) :
    (planChunkedTree dims w).mulCount = dims.length - 2 := by
  have hCov := planChunkedTree_covers dims w hValid hw
  simpa using hCov.mulCount_eq

/-- END-TO-END ASSOCIATIVE PRODUCT PRESERVATION THEOREM:
    For ANY associative carrier `R : RingOps α`, ANY dimension-compatible matrix chain
    `mats`, and ANY window `w >= 2` (in particular `w = MAX_CHAIN_WINDOW = 50`),
    evaluating `planChunkedTree dims w` yields the EXACT same matrix (entry-for-entry)
    as canonical left-to-right multiplication `evalSlice R mats 0 (mats.length - 1)`! -/
theorem planChunkedTree_preserves_product {α : Type} (R : RingOps α)
    (mats : List (DMat α)) (dims : List Nat) (w : Nat)
    (hMatch : ChainMatchesDims R mats dims) (hw : w ≥ 2) :
    MatEq ((planChunkedTree dims w).eval R mats) (evalSlice R mats 0 (mats.length - 1)) := by
  have hCov := planChunkedTree_covers dims w hMatch.1 hw
  have hLen : dims.length - 2 = mats.length - 1 := by
    have := hMatch.2.1
    omega
  rw [hLen] at hCov
  have hHi : mats.length - 1 < mats.length := by
    have := hMatch.1.1
    have := hMatch.2.1
    omega
  exact PTree.eval_eq_evalSlice R mats dims hMatch hCov hHi

/-- Single-Window Global Optimality Theorem:
    When `n = dims.length - 1 <= w` (in particular `n <= 50`), `chunkDims dims (initLeaves n)`
    recovers `dims` identically, so `planChunkedTree dims w` finishes in 1 DP window and
    achieves the EXACT global optimum `optCost dims 0 (n - 1)`. -/
theorem composeChunkTrees_initLeaves (n : Nat) {t : PTree} {lo hi : Nat}
    (hCov : t.Covers lo hi) (hHi : hi < n) :
    composeChunkTrees (initLeaves n) t = t := by
  induction hCov with
  | leaf i =>
    simp only [composeChunkTrees, initLeaves, List.getD_eq_getElem?_getD,
               List.getElem?_map, List.getElem?_range hHi]
    rfl
  | node hl hr ihl ihr =>
    rename_i l r lo k hi
    have hkLt : k < n := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_succ _) hr.le) hHi
    simp only [composeChunkTrees, ihl hkLt, ihr hHi]

theorem chunkDims_initLeaves_succ (dims : List Nat) (k : Nat) (hLen : dims.length = k + 2) :
    chunkDims dims (initLeaves (k + 1)) = dims := by
  have hInitEq : initLeaves (k + 1) = PTree.leaf 0 :: (List.range' 1 k).map PTree.leaf := by
    simp [initLeaves, List.range_eq_range', List.range'_succ]
  have hLast : ((PTree.leaf 0 :: (List.range' 1 k).map PTree.leaf).getD
      ((PTree.leaf 0 :: (List.range' 1 k).map PTree.leaf).length - 1) (.leaf 0)).rightmost = k := by
    have hCov := initLeaves_covers (k + 1) (by omega)
    rw [hInitEq] at hCov
    simpa using ActiveCovers_last_rightmost hCov
  rw [hInitEq]
  simp only [chunkDims, hLast]
  apply List.ext_getElem
  · simp [hLen]
  · intro idx h1 h2
    by_cases hLt : idx < k + 1
    · rw [List.getElem_append_left (by simp; omega)]
      cases idx with
      | zero =>
        simp [PTree.leftmost, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (by omega : 0 < dims.length)]
      | succ idx' =>
        simp [List.getElem_map, List.getElem_range', PTree.leftmost,
              List.getD_eq_getElem?_getD,
              show 1 + idx' = idx' + 1 by omega,
              List.getElem?_eq_getElem h2]
    · have hEqIdx : idx = k + 1 := by omega
      subst hEqIdx
      rw [List.getElem_append_right (by simp)]
      simp [List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by omega : k + 1 < dims.length)]

theorem chunkDims_initLeaves_eq (dims : List Nat) (hValid : dimsValid dims) :
    chunkDims dims (initLeaves (dims.length - 1)) = dims := by
  have hLen := hValid.1
  have hEq : dims.length - 1 = (dims.length - 2) + 1 := by omega
  rw [hEq]
  exact chunkDims_initLeaves_succ dims (dims.length - 2) (by omega)

theorem planChunkedTree_single_window_optimal (dims : List Nat) (w : Nat)
    (hValid : dimsValid dims) (hw : w ≥ 2) (hSmall : dims.length - 1 ≤ w) :
    (planChunkedTree dims w).cost dims = optCost dims 0 (dims.length - 2) := by
  unfold planChunkedTree
  by_cases hOne : dims.length - 1 = 1
  · rw [reduceAllLevelsTree]
    have hNot : ¬ (w ≥ 2 ∧ (initLeaves (dims.length - 1)).length ≥ 2) := by
      simp [initLeaves, hOne]
    simp only [hNot, ↓reduceDIte]
    have hD2 : dims.length - 2 = 0 := by omega
    rw [hD2, optCost_diag]
    simp [initLeaves, hOne, List.getD, PTree.cost]
  · have hGe2 : (initLeaves (dims.length - 1)).length ≥ 2 := by
      have := hValid.1
      simp only [initLeaves, List.length_map, List.length_range]
      omega
    rw [reduceAllLevelsTree]
    have hCond : w ≥ 2 ∧ (initLeaves (dims.length - 1)).length ≥ 2 := ⟨hw, hGe2⟩
    simp only [hCond, and_self, ↓reduceDIte]
    have hChunk1 : chunkList (initLeaves (dims.length - 1)) w = [initLeaves (dims.length - 1)] := by
      rw [chunkList_nonempty_eq _ w (by omega) (by omega)]
      have hLen : (initLeaves (dims.length - 1)).length ≤ w := by
        simp [initLeaves, hSmall]
      rw [List.take_of_length_le hLen, List.drop_eq_nil_of_le hLen, chunkList_nil]
    have hStep : reduceOneLevelTree dims w (initLeaves (dims.length - 1)) =
        [reduceChunk dims (initLeaves (dims.length - 1))] := by
      simp [reduceOneLevelTree, hChunk1]
    rw [hStep, reduceAllLevelsTree]
    have hNot2 : ¬ (w ≥ 2 ∧ ([reduceChunk dims (initLeaves (dims.length - 1))]).length ≥ 2) := by
      simp
    simp only [hNot2, ↓reduceDIte, List.getD]
    have hRed : reduceChunk dims (initLeaves (dims.length - 1)) = dpOptTree dims 0 (dims.length - 2) := by
      cases hInit : initLeaves (dims.length - 1) with
      | nil =>
        have : (initLeaves (dims.length - 1)).length = 0 := by rw [hInit]; rfl
        omega
      | cons t rest =>
        cases rest with
        | nil =>
          have : (initLeaves (dims.length - 1)).length = 1 := by rw [hInit]; rfl
          omega
        | cons t2 rest2 =>
          simp only [reduceChunk, ← hInit]
          rw [chunkDims_initLeaves_eq dims hValid]
          have hLen : (initLeaves (dims.length - 1)).length - 1 = dims.length - 2 := by
            simp only [initLeaves, List.length_map, List.length_range]; omega
          rw [hLen]
          have hCov := dpOptTree_covers dims 0 (dims.length - 2) (Nat.zero_le _)
          exact composeChunkTrees_initLeaves (dims.length - 1) hCov (by have := hValid.1; omega)
    rw [hRed]
    exact dpOptTree_cost_eq dims 0 (dims.length - 2) (Nat.zero_le _)

/-! ### Exact Linear `O(N)` Scheduling Cost Theorem (Telescoping Potential Proof) -/

/-- Exact DP inner-loop work performed by one level of `n` active matrices partitioned
    into chunks of size `<= w`. -/
def levelDpWork (n w : Nat) : Nat :=
  if w ≥ 1 then
    let q := n / w
    let r := n % w
    q * windowDpWork w + windowDpWork r
  else
    0

/-- Exact total DP inner-loop work across ALL recursive levels of `<= w`-chunked
    matrix-chain scheduling starting from `n` matrices. -/
def totalChunkedDpWork (n w : Nat) : Nat :=
  if h : w ≥ 2 ∧ n ≥ 2 then
    have _ : (n + w - 1) / w < n := (ceil_div_strict_decrease n w h.2 h.1).2
    levelDpWork n w + totalChunkedDpWork ((n + w - 1) / w) w
  else
    0
termination_by n

/-- Total number of chunks processed across all recursive levels (for `n >= 2`). -/
def totalChunkCount (n w : Nat) : Nat :=
  if h : w ≥ 2 ∧ n ≥ 2 then
    have _ : (n + w - 1) / w < n := (ceil_div_strict_decrease n w h.2 h.1).2
    (n + w - 1) / w + totalChunkCount ((n + w - 1) / w) w
  else
    if n = 1 then 1 else 0
termination_by n

/-- Key Per-Level Potential Lemma:
    At any level of size `n >= 2` with window `w >= 2`, letting `n' = (n + w - 1) / w`,
    `6 * levelDpWork n w <= (n - n') * w * (w + 1)`.
    Because every full chunk of size `w` drops `w - 1` elements and any partial chunk
    of size `r` drops `max(r - 1, 0)` elements (and costs `0` when `r <= 1`), the
    per-level work is bounded by `(n - n')` times the per-drop constant `w * (w + 1) / 6`! -/
theorem levelDpWork_potential (n w : Nat) (hn : n ≥ 2) (hw : w ≥ 2) :
    6 * levelDpWork n w ≤ (n - (n + w - 1) / w) * w * (w + 1) := by
  simp only [levelDpWork, show w ≥ 1 by omega, ↓reduceIte]
  let q := n / w
  let r := n % w
  have hrLt : r < w := Nat.mod_lt n (by omega)
  have hDivMod : w * q + r = n := Nat.div_add_mod n w
  have hQBound : 6 * (q * windowDpWork w) ≤ q * ((w - 1) * w * (w + 1)) := by
    have h1 := windowDpWork_potential_bound w w (Nat.le_refl w)
    calc 6 * (q * windowDpWork w)
        = q * (6 * windowDpWork w) := by ac_rfl
      _ ≤ q * ((w - 1) * w * (w + 1)) := Nat.mul_le_mul_left q h1
  have hRBound : 6 * windowDpWork r ≤ (r - 1) * w * (w + 1) :=
    windowDpWork_potential_bound r w (Nat.le_of_lt hrLt)
  -- Express `n - (n + w - 1) / w` in terms of `q` and `r`:
  have hDrop : q * (w - 1) + (r - 1) = n - (n + w - 1) / w := by
    by_cases hr0 : r = 0
    · have hCeil : (n + w - 1) / w = q := by
        have hEq : n + w - 1 = (w - 1) + q * w := by
          have : q * w = w * q := Nat.mul_comm q w
          omega
        rw [hEq, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
      rw [hCeil, hr0]
      have hMul : q * (w - 1) + q = w * q := by
        calc q * (w - 1) + q = q * (w - 1) + q * 1 := by rw [Nat.mul_one]
          _ = q * ((w - 1) + 1) := by rw [← Nat.mul_add]
          _ = q * w := by rw [Nat.sub_add_cancel (by omega)]
          _ = w * q := Nat.mul_comm q w
      omega
    · have hCeil : (n + w - 1) / w = q + 1 := by
        have hEq : n + w - 1 = (r - 1) + (q + 1) * w := by
          have : (q + 1) * w = w * q + w := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
          omega
        rw [hEq, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
      rw [hCeil]
      have hMul : q * (w - 1) + q = w * q := by
        calc q * (w - 1) + q = q * (w - 1) + q * 1 := by rw [Nat.mul_one]
          _ = q * ((w - 1) + 1) := by rw [← Nat.mul_add]
          _ = q * w := by rw [Nat.sub_add_cancel (by omega)]
          _ = w * q := Nat.mul_comm q w
      omega
  have hCombine :
      q * ((w - 1) * w * (w + 1)) + (r - 1) * w * (w + 1) =
      (q * (w - 1) + (r - 1)) * w * (w + 1) := by
    calc q * ((w - 1) * w * (w + 1)) + (r - 1) * w * (w + 1)
        = (q * (w - 1)) * (w * (w + 1)) + (r - 1) * (w * (w + 1)) := by ac_rfl
      _ = (q * (w - 1) + (r - 1)) * (w * (w + 1)) := by rw [← Nat.add_mul]
      _ = (q * (w - 1) + (r - 1)) * w * (w + 1) := by rw [Nat.mul_assoc]
  rw [Nat.mul_add, ← hDrop, ← hCombine]
  exact Nat.add_le_add hQBound hRBound

/-- GENERAL LINEAR SCHEDULING COST THEOREM:
    For EVERY chain length `n >= 1` and EVERY window size `w >= 2`,
    the total DP planning work across ALL hierarchical levels satisfies:
      `6 * totalChunkedDpWork n w <= (n - 1) * w * (w + 1)`
    (strictly `O(N * w^2)` — linear in `N` for fixed `w`, and SHARP at `n = w`!). -/
theorem totalChunkedDpWork_linear (n w : Nat) (hw : w ≥ 2) :
    6 * totalChunkedDpWork n w ≤ (n - 1) * w * (w + 1) := by
  refine Nat.strongRecOn n ?_
  intro n ih
  by_cases hn : n ≥ 2
  · rw [totalChunkedDpWork]
    have hCond : w ≥ 2 ∧ n ≥ 2 := ⟨hw, hn⟩
    simp only [hCond, and_self, ↓reduceDIte]
    have ⟨hNextGe1, hNextLt⟩ := ceil_div_strict_decrease n w hn hw
    have hLevel := levelDpWork_potential n w hn hw
    have hRest := ih ((n + w - 1) / w) hNextLt
    rw [Nat.mul_add]
    have hTelescope :
        (n - (n + w - 1) / w) * w * (w + 1) + ((n + w - 1) / w - 1) * w * (w + 1) =
        (n - 1) * w * (w + 1) := by
      have hSum : (n - (n + w - 1) / w) + ((n + w - 1) / w - 1) = n - 1 := by omega
      calc (n - (n + w - 1) / w) * w * (w + 1) + ((n + w - 1) / w - 1) * w * (w + 1)
          = ((n - (n + w - 1) / w) + ((n + w - 1) / w - 1)) * (w * (w + 1)) := by
              rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc]
        _ = (n - 1) * (w * (w + 1)) := by rw [hSum]
        _ = (n - 1) * w * (w + 1) := by rw [← Nat.mul_assoc]
    omega
  · rw [totalChunkedDpWork]
    have hNot : ¬ (w ≥ 2 ∧ n ≥ 2) := by omega
    simp only [hNot, ↓reduceDIte]
    exact Nat.zero_le _

/-- CROWN JEWEL LINEAR SCHEDULING COST THEOREM FOR `<= 50`-CHUNKING:
    With `MAX_CHAIN_WINDOW = 50`, total hierarchical DP planning work is STRICTLY LINEAR
    with exact sharp constant `425`:
      `totalChunkedDpWork n 50 <= 425 * (n - 1)` for ALL `n : Nat`! -/
theorem totalChunkedDpWork_chunk50_linear (n : Nat) :
    totalChunkedDpWork n MAX_CHAIN_WINDOW ≤ 425 * (n - 1) := by
  have h := totalChunkedDpWork_linear n MAX_CHAIN_WINDOW (by decide)
  simp only [MAX_CHAIN_WINDOW] at h ⊢
  -- `50 * 51 = 2550 = 6 * 425`
  have hEq : (n - 1) * 50 * 51 = 6 * (425 * (n - 1)) := by omega
  rw [hEq] at h
  omega

/-- Total Chunk Count Linear Bound: for all `n : Nat` and `w >= 2`,
    `totalChunkCount n w <= 2 * n`. -/
theorem totalChunkCount_linear (n w : Nat) (hw : w ≥ 2) :
    totalChunkCount n w ≤ 2 * n := by
  refine Nat.strongRecOn n ?_
  intro n ih
  by_cases hn : n ≥ 2
  · rw [totalChunkCount]
    have hCond : w ≥ 2 ∧ n ≥ 2 := ⟨hw, hn⟩
    simp only [hCond, and_self, ↓reduceDIte]
    have ⟨_, hNextLt⟩ := ceil_div_strict_decrease n w hn hw
    have hIH := ih ((n + w - 1) / w) hNextLt
    -- Since `w >= 2`, `(n + w - 1) / w <= (n + 1) / 2`, so `3 * n' <= 2 * n` when `n >= 2`?
    -- Tighter: prove `totalChunkCount n w <= 2 * n - 1` directly!
    -- Wait: for `n = 2, w = 2`: `n' = 1`, `totalChunkCount 2 2 = 1 + 1 = 2 <= 4`.
    -- For `n >= 3, w >= 2`: `n' <= (n + 1) / 2`, so `n' + 2 * n' = 3 * n' <= 2 * n`!
    by_cases hn2 : n = 2
    · subst hn2
      have hCeil : (2 + w - 1) / w = 1 := by
        have hEq : 2 + w - 1 = 1 + w := by omega
        rw [hEq, Nat.add_div_right _ (by omega), Nat.div_eq_of_lt (by omega)]
      rw [hCeil]
      rw [totalChunkCount]
      simp
    · have hn3 : n ≥ 3 := by omega
      have hHalf : (n + w - 1) / w ≤ (n + 1) / 2 := by
        have h1 : (n + w - 1) / w ≤ (n + 1) / 2 := by
          -- Equivalently `2 * ((n + w - 1) / w) <= n + 1`
          have hMul : (n + w - 1) / w * 2 ≤ (n + w - 1) / w * w :=
            Nat.mul_le_mul_left _ hw
          have hDivLe : (n + w - 1) / w * w ≤ n + w - 1 := by
            rw [Nat.mul_comm]
            exact Nat.mul_div_le (n + w - 1) w
          -- Better: directly bound `3 * ((n + w - 1) / w) <= 2 * n`!
          -- Wait: if `n = 3, w = 2`: `(3 + 1) / 2 = 2`, `3 * 2 = 6 <= 6`!
          -- If `n = 4, w = 2`: `(4 + 1) / 2 = 2`, `3 * 2 = 6 <= 8`!
          -- If `n = 5, w = 2`: `(5 + 1) / 2 = 3`, `3 * 3 = 9 <= 10`!
          -- For any `w >= 2`: `n + w - 1 = (n - 1) + w`, so `(n + w - 1) / w = (n - 1) / w + 1 <= (n - 1) / 2 + 1 = (n + 1) / 2`!
          have hSplit : (n + w - 1) / w = (n - 1) / w + 1 := by
            have hEq : n + w - 1 = (n - 1) + w := by omega
            rw [hEq, Nat.add_div_right _ (by omega)]
          have hMono : (n - 1) / w ≤ (n - 1) / 2 := Nat.div_le_div_left hw (by omega)
          rw [hSplit]
          omega
        exact h1
      omega
  · rw [totalChunkCount]
    have hNot : ¬ (w ≥ 2 ∧ n ≥ 2) := by omega
    simp only [hNot, ↓reduceDIte]
    split <;> omega

/-! ============================================================================
    Part 5: Carrier-Aware Compiler Optimization Policy (`AlgebraicCarrier`,
            `MatrixChainOptDecision`, `planMatmulChainOpt`)
    ============================================================================ -/

/-- Algebraic carrier classification mirroring `AlgebraicCarrier` in
    `zed/selfhost/opt/matrix_chain_opt.zed`. -/
inductive AlgebraicCarrier : Type where
  | exactInt : AlgebraicCarrier
  | exactRat : AlgebraicCarrier
  | generalCommRing : AlgebraicCarrier
  | modRing (modulus : Nat) : AlgebraicCarrier
  | strictIeeeF64 : AlgebraicCarrier
  | strictIeeeF32 : AlgebraicCarrier
  | approxFloat (ulpBound : Nat) : AlgebraicCarrier
  deriving Repr, DecidableEq

/-- Predicate identifying carriers that are strictly associative rings (safe to reassociate
    without changing semantics). -/
def AlgebraicCarrier.isExactAssociative : AlgebraicCarrier → Bool
  | .exactInt => true
  | .exactRat => true
  | .generalCommRing => true
  | .modRing m => decide (m ≥ 2)
  | .strictIeeeF64 => false
  | .strictIeeeF32 => false
  | .approxFloat _ => false

/-- Decision returned by `planMatmulChainOpt` mirroring `MatrixChainOptDecision`
    in `zed/selfhost/opt/matrix_chain_opt.zed`. -/
inductive MatrixChainOptDecision : Type where
  | reassociated (tree : PTree) (totalOps ltrOps chunkCount : Nat) : MatrixChainOptDecision
  | alreadyOptimal (tree : PTree) (totalOps ltrOps chunkCount : Nat) : MatrixChainOptDecision
  | keptSourceOrderStrictIeee (ltrOps : Nat) : MatrixChainOptDecision
  | keptSourceOrderCryptoSafe (ltrOps : Nat) : MatrixChainOptDecision
  | rejectedInvalidCarrier : MatrixChainOptDecision
  | invalidDims : MatrixChainOptDecision
  deriving Repr, DecidableEq

/-- Compiler-side carrier-aware matrix-chain reassociation planner mirroring
    `plan_matmul_chain_opt` in `zed/selfhost/opt/matrix_chain_opt.zed`. -/
def planMatmulChainOpt (dims : List Nat) (carrier : AlgebraicCarrier)
    (isCryptoSafe : Bool) : MatrixChainOptDecision :=
  if !dimsValidBool dims then
    .invalidDims
  else
    let ltr := leftToRightOps dims
    let n := dims.length - 1
    let mkPlan := fun () =>
      let tree := planChunkedTree dims MAX_CHAIN_WINDOW
      let ops := tree.cost dims
      let chunks := totalChunkCount n MAX_CHAIN_WINDOW
      if ops < ltr then .reassociated tree ops ltr chunks
      else .alreadyOptimal tree ops ltr chunks
    match carrier with
    | .exactInt => mkPlan ()
    | .exactRat => mkPlan ()
    | .generalCommRing => mkPlan ()
    | .modRing m =>
      if m < 2 then .rejectedInvalidCarrier else mkPlan ()
    | .strictIeeeF64 => .keptSourceOrderStrictIeee ltr
    | .strictIeeeF32 => .keptSourceOrderStrictIeee ltr
    | .approxFloat _ =>
      if isCryptoSafe then .keptSourceOrderCryptoSafe ltr else mkPlan ()

/-- Strict IEEE-754 f64 carriers NEVER reassociate (preserving float rounding order). -/
theorem planMatmulChainOpt_strictIeeeF64_kept (dims : List Nat) (hValid : dimsValid dims)
    (isCryptoSafe : Bool) :
    planMatmulChainOpt dims .strictIeeeF64 isCryptoSafe =
      .keptSourceOrderStrictIeee (leftToRightOps dims) := by
  have hb := (dimsValidBool_iff dims).mpr hValid
  simp [planMatmulChainOpt, hb]

/-- Strict IEEE-754 f32 carriers NEVER reassociate. -/
theorem planMatmulChainOpt_strictIeeeF32_kept (dims : List Nat) (hValid : dimsValid dims)
    (isCryptoSafe : Bool) :
    planMatmulChainOpt dims .strictIeeeF32 isCryptoSafe =
      .keptSourceOrderStrictIeee (leftToRightOps dims) := by
  have hb := (dimsValidBool_iff dims).mpr hValid
  simp [planMatmulChainOpt, hb]

/-- `@approx` float carriers are refused fail-closed under `@cryptosafe`. -/
theorem planMatmulChainOpt_approxFloat_cryptosafe_kept (dims : List Nat)
    (hValid : dimsValid dims) (ulp : Nat) :
    planMatmulChainOpt dims (.approxFloat ulp) true =
      .keptSourceOrderCryptoSafe (leftToRightOps dims) := by
  have hb := (dimsValidBool_iff dims).mpr hValid
  simp [planMatmulChainOpt, hb]

/-- Invalid modular ring carriers (`modulus < 2`) are rejected fail-closed. -/
theorem planMatmulChainOpt_modRing_invalid_rejected (dims : List Nat)
    (hValid : dimsValid dims) (m : Nat) (hm : m < 2) (isCryptoSafe : Bool) :
    planMatmulChainOpt dims (.modRing m) isCryptoSafe = .rejectedInvalidCarrier := by
  have hb := (dimsValidBool_iff dims).mpr hValid
  simp [planMatmulChainOpt, hb, hm]

/-- Invalid dimension vectors are always rejected fail-closed. -/
theorem planMatmulChainOpt_invalidDims_rejected (dims : List Nat) (hInv : ¬ dimsValid dims)
    (carrier : AlgebraicCarrier) (isCryptoSafe : Bool) :
    planMatmulChainOpt dims carrier isCryptoSafe = .invalidDims := by
  have hb : dimsValidBool dims = false := by
    cases h : dimsValidBool dims with
    | false => rfl
    | true => exact absurd ((dimsValidBool_iff dims).mp h) hInv
  simp [planMatmulChainOpt, hb]

/-- Whenever `planMatmulChainOpt` produces a `reassociated` plan, the chosen tree
    strictly reduces scalar multiply-add operations (`ops < ltrOps`), covers `[0, n-1]`,
    and preserves the exact associative matrix product over any `RingOps α`! -/
theorem planMatmulChainOpt_reassociated_sound {α : Type} (R : RingOps α)
    (mats : List (DMat α)) (dims : List Nat)
    (carrier : AlgebraicCarrier) (isCryptoSafe : Bool)
    (tree : PTree) (ops ltrOps chunks : Nat)
    (hMatch : ChainMatchesDims R mats dims)
    (hDec : planMatmulChainOpt dims carrier isCryptoSafe =
      .reassociated tree ops ltrOps chunks) :
    ops < ltrOps ∧
    tree.Covers 0 (dims.length - 2) ∧
    MatEq (tree.eval R mats) (evalSlice R mats 0 (mats.length - 1)) ∧
    totalChunkedDpWork (dims.length - 1) MAX_CHAIN_WINDOW ≤ 425 * (dims.length - 2) := by
  have hb := (dimsValidBool_iff dims).mpr hMatch.1
  have hTreeEq : tree = planChunkedTree dims MAX_CHAIN_WINDOW ∧ ops < ltrOps := by
    simp only [planMatmulChainOpt, hb, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hDec
    cases carrier with
    | exactInt =>
      simp only at hDec
      split at hDec
      · injection hDec with h1 h2 h3 h4; exact ⟨h1.symm, by omega⟩
      · contradiction
    | exactRat =>
      simp only at hDec
      split at hDec
      · injection hDec with h1 h2 h3 h4; exact ⟨h1.symm, by omega⟩
      · contradiction
    | generalCommRing =>
      simp only at hDec
      split at hDec
      · injection hDec with h1 h2 h3 h4; exact ⟨h1.symm, by omega⟩
      · contradiction
    | modRing m =>
      simp only at hDec
      split at hDec
      · contradiction
      · split at hDec
        · injection hDec with h1 h2 h3 h4; exact ⟨h1.symm, by omega⟩
        · contradiction
    | strictIeeeF64 => contradiction
    | strictIeeeF32 => contradiction
    | approxFloat ulp =>
      simp only at hDec
      split at hDec
      · contradiction
      · split at hDec
        · injection hDec with h1 h2 h3 h4; exact ⟨h1.symm, by omega⟩
        · contradiction
  rcases hTreeEq with ⟨rfl, hLt⟩
  refine ⟨hLt,
    planChunkedTree_covers dims MAX_CHAIN_WINDOW hMatch.1 (by decide),
    planChunkedTree_preserves_product R mats dims MAX_CHAIN_WINDOW hMatch (by decide),
    ?_⟩
  have hWork := totalChunkedDpWork_chunk50_linear (dims.length - 1)
  have hSub : dims.length - 1 - 1 = dims.length - 2 := by omega
  rwa [hSub] at hWork


/-! ============================================================================
    Part 6: Row-Major `FlatIntMat` Machine Refinement (`IntMat` / `mat_mul_chain_i64`)
    ============================================================================ -/

/-- Row-major integer matrix representation mirroring `struct IntMat { rows, cols, data }`
    in `zed/lib/math/matrix_chain.zed`. -/
structure FlatIntMat where
  rows : Nat
  cols : Nat
  data : List Int
  deriving Repr, DecidableEq

/-- Well-formedness predicate: `data` has exact row-major length `rows * cols`. -/
def FlatIntMat.WF (M : FlatIntMat) : Prop :=
  M.data.length = M.rows * M.cols

/-- Row-major indexing `(r, c) ↦ data[r * cols + c]`. -/
def FlatIntMat.get (M : FlatIntMat) (r c : Nat) : Int :=
  M.data.getD (r * M.cols + c) 0

/-- Abstraction function from concrete row-major `FlatIntMat` to semantic `DMat Int`. -/
def FlatIntMat.toDMat (M : FlatIntMat) : DMat Int :=
  { rows := M.rows, cols := M.cols, entry := fun r c => M.get r c }

/-- Helper: concrete dot product `Σ_{k=0}^{n-1} A[r,k] * B[k,c]` using `sumFin`. -/
def flatDot (A B : FlatIntMat) (r c : Nat) : Int :=
  sumFin IntRingOps A.cols (fun k => A.get r k * B.get k c)

/-- Concrete row-major matrix multiplication mirroring `mul_i64_pair` in
    `zed/lib/tensor/matmul_chain.zed`: builds a flat `A.rows * B.cols` list in row-major order. -/
def mulFlatIntMat (A B : FlatIntMat) : FlatIntMat :=
  let data :=
    (List.range (A.rows * B.cols)).map (fun idx =>
      let r := idx / B.cols
      let c := idx % B.cols
      flatDot A B r c)
  { rows := A.rows, cols := B.cols, data := data }

theorem mulFlatIntMat_wf (A B : FlatIntMat) :
    (mulFlatIntMat A B).WF := by
  simp [mulFlatIntMat, FlatIntMat.WF]

/-- Row-major flat indexing refinement: for all `r < A.rows` and `c < B.cols`,
    `(mulFlatIntMat A B).get r c = flatDot A B r c`. -/
theorem mulFlatIntMat_get (A B : FlatIntMat) (r c : Nat)
    (hr : r < A.rows) (hc : c < B.cols) :
    (mulFlatIntMat A B).get r c = flatDot A B r c := by
  have hBound : r * B.cols + c < A.rows * B.cols := by
    have h1 : (r + 1) * B.cols ≤ A.rows * B.cols := Nat.mul_le_mul_right B.cols hr
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega
  have hDiv : (r * B.cols + c) / B.cols = r := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (by omega),
        Nat.div_eq_of_lt hc, Nat.zero_add]
  have hMod : (r * B.cols + c) % B.cols = c := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
  simp only [mulFlatIntMat, FlatIntMat.get, List.getD_eq_getElem?_getD,
             List.getElem?_map, List.getElem?_range hBound, Option.map_some,
             Option.getD_some, hDiv, hMod]

/-- Refinement Theorem: `mulFlatIntMat A B` refines `dmatMul IntRingOps A.toDMat B.toDMat`
    entry-for-entry! -/
theorem mulFlatIntMat_refines_dmatMul (A B : FlatIntMat) :
    MatEq (mulFlatIntMat A B).toDMat (dmatMul IntRingOps A.toDMat B.toDMat) := by
  refine ⟨rfl, rfl, ?_⟩
  intro r c hr hc
  simp only [FlatIntMat.toDMat, dmatMul, IntRingOps]
  exact mulFlatIntMat_get A B r c hr hc

/-- Two well-formed `FlatIntMat`s whose `toDMat` abstractions satisfy `MatEq` are
    BIT-IDENTICAL (`A = B`, including exact `data : List Int` equality)! -/
theorem FlatIntMat.eq_of_toDMat_matEq {A B : FlatIntMat}
    (hA : A.WF) (hB : B.WF) (hEq : MatEq A.toDMat B.toDMat) :
    A = B := by
  rcases hEq with ⟨hR, hC, hEnt⟩
  simp only [FlatIntMat.toDMat] at hR hC hEnt
  cases A with | mk r1 c1 d1 =>
  cases B with | mk r2 c2 d2 =>
  simp only at hR hC hEnt
  subst hR hC
  congr 1
  simp only [FlatIntMat.WF] at hA hB
  apply List.ext_getElem
  · omega
  · intro idx h1 h2
    have hColsPos : c1 > 0 := by
      cases c1 with
      | zero => simp at hA; omega
      | succ _ => omega
    have hr : idx / c1 < r1 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
    have hc : idx % c1 < c1 := Nat.mod_lt idx hColsPos
    have hIdxEq : (idx / c1) * c1 + (idx % c1) = idx := by
      rw [Nat.mul_comm]
      exact Nat.div_add_mod idx c1
    have hAt := hEnt (idx / c1) (idx % c1) hr hc
    simp only [FlatIntMat.get, hIdxEq, List.getD_eq_getElem?_getD,
               List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2,
               Option.getD_some] at hAt
    exact hAt

/-- Evaluates a `PTree` directly over concrete `FlatIntMat`s (mirroring `eval_i64_node`). -/
def evalFlatIntTree (mats : List FlatIntMat) : PTree → FlatIntMat
  | .leaf i => mats.getD i { rows := 0, cols := 0, data := [] }
  | .node l r => mulFlatIntMat (evalFlatIntTree mats l) (evalFlatIntTree mats r)

/-- Concrete canonical left-to-right multiplication of `FlatIntMat`s. -/
def evalFlatIntLeftToRight (mats : List FlatIntMat) : FlatIntMat :=
  match mats with
  | [] => { rows := 0, cols := 0, data := [] }
  | m :: rest => rest.foldl mulFlatIntMat m

theorem evalFlatIntTree_wf (mats : List FlatIntMat)
    (hAllWF : ∀ i, i < mats.length → (mats.getD i { rows := 0, cols := 0, data := [] }).WF)
    {t : PTree} {lo hi : Nat} (hCov : t.Covers lo hi) (hHi : hi < mats.length) :
    (evalFlatIntTree mats t).WF := by
  induction hCov with
  | leaf i =>
    exact hAllWF i hHi
  | node _ _ _ _ =>
    exact mulFlatIntMat_wf _ _

theorem evalFlatIntTree_dims (mats : List FlatIntMat) (dims : List Nat)
    (hMatch : ChainMatchesDims IntRingOps (mats.map FlatIntMat.toDMat) dims)
    {t : PTree} {lo hi : Nat} (hCov : t.Covers lo hi) (hHi : hi < mats.length) :
    (evalFlatIntTree mats t).rows = dims.getD lo 0 ∧
    (evalFlatIntTree mats t).cols = dims.getD (hi + 1) 0 := by
  induction hCov with
  | leaf i =>
    have hLen : i < (mats.map FlatIntMat.toDMat).length := by simp [hHi]
    have hD := hMatch.2.2 i hLen
    simp only [getMat, List.getD_eq_getElem?_getD, List.getElem?_map,
               List.getElem?_eq_getElem hHi, Option.map_some, Option.getD_some,
               FlatIntMat.toDMat] at hD
    simp only [evalFlatIntTree, List.getD_eq_getElem?_getD,
               List.getElem?_eq_getElem hHi, Option.getD_some]
    exact hD
  | node hl hr ihl ihr =>
    rename_i l r lo k hi
    have hkLt : k < mats.length := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_succ _) hr.le) hHi
    have hL := ihl hkLt
    have hR := ihr hHi
    exact ⟨hL.1, hR.2⟩

theorem evalFlatIntTree_refines (mats : List FlatIntMat) (dims : List Nat)
    (hMatch : ChainMatchesDims IntRingOps (mats.map FlatIntMat.toDMat) dims)
    {t : PTree} {lo hi : Nat} (hCov : t.Covers lo hi) (hHi : hi < mats.length) :
    MatEq (evalFlatIntTree mats t).toDMat (t.eval IntRingOps (mats.map FlatIntMat.toDMat)) := by
  induction hCov with
  | leaf i =>
    simp only [evalFlatIntTree, PTree.eval, getMat, List.getD_eq_getElem?_getD,
               List.getElem?_map, List.getElem?_eq_getElem hHi, Option.map_some,
               Option.getD_some]
    exact MatEq.refl _
  | node hl hr ihl ihr =>
    rename_i l r lo k hi
    have hkLt : k < mats.length := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_succ _) hr.le) hHi
    have hL := ihl hkLt
    have hR := ihr hHi
    have hDL := evalFlatIntTree_dims mats dims hMatch hl hkLt
    have hDR := evalFlatIntTree_dims mats dims hMatch hr hHi
    have hCompat : (evalFlatIntTree mats l).toDMat.cols = (evalFlatIntTree mats r).toDMat.rows := by
      simp only [FlatIntMat.toDMat, hDL.2, hDR.1]
    simp only [evalFlatIntTree, PTree.eval]
    exact MatEq.trans (mulFlatIntMat_refines_dmatMul _ _) (dmatMul_congr IntRingOps hL hR hCompat)

theorem evalFlatIntLeftToRight_eq_ltrTree_aux (mats : List FlatIntMat) (acc : FlatIntMat)
    (start : Nat) (hStart : start ≤ mats.length) :
    (mats.drop start).foldl mulFlatIntMat acc =
      (List.range' start (mats.length - start)).foldl
        (fun a idx => mulFlatIntMat a (mats.getD idx { rows := 0, cols := 0, data := [] })) acc := by
  suffices h : ∀ rem start acc, start + rem = mats.length →
      (mats.drop start).foldl mulFlatIntMat acc =
        (List.range' start rem).foldl
          (fun a idx => mulFlatIntMat a (mats.getD idx { rows := 0, cols := 0, data := [] })) acc by
    exact h (mats.length - start) start acc (by omega)
  intro rem
  induction rem with
  | zero =>
    intro start acc hEq
    have hDrop : mats.drop start = [] := List.drop_eq_nil_of_le (by omega)
    simp [hDrop]
  | succ rem ih =>
    intro start acc hEq
    have hLt : start < mats.length := by omega
    have hDrop : mats.drop start =
        mats.getD start { rows := 0, cols := 0, data := [] } :: mats.drop (start + 1) := by
      rw [List.drop_eq_getElem_cons hLt]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hLt]
    rw [hDrop, List.range'_succ, List.foldl_cons, List.foldl_cons]
    exact ih (start + 1) _ (by omega)

theorem evalFlatIntTree_ltrTree_eq_foldl (mats : List FlatIntMat) (lo len : Nat) :
    evalFlatIntTree mats (ltrTree lo (lo + len)) =
      (List.range' (lo + 1) len).foldl
        (fun a idx => mulFlatIntMat a (mats.getD idx { rows := 0, cols := 0, data := [] }))
        (mats.getD lo { rows := 0, cols := 0, data := [] }) := by
  induction len with
  | zero =>
    simp [ltrTree, evalFlatIntTree]
  | succ len ih =>
    have hStep : lo + (len + 1) = (lo + len) + 1 := by omega
    rw [hStep]
    have hLt : lo < lo + len + 1 := by omega
    rw [ltrTree]
    simp only [hLt, ↓reduceDIte, Nat.add_sub_cancel, evalFlatIntTree]
    rw [ih, List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hIdx : lo + 1 + 1 * len = lo + len + 1 := by omega
    rw [hIdx]

theorem evalFlatIntLeftToRight_eq_ltrTree (mats : List FlatIntMat) (hNe : mats.length ≥ 1) :
    evalFlatIntLeftToRight mats = evalFlatIntTree mats (ltrTree 0 (mats.length - 1)) := by
  cases mats with
  | nil => simp at hNe
  | cons m rest =>
    simp only [evalFlatIntLeftToRight, List.length_cons, Nat.add_sub_cancel]
    have h0 : (m :: rest).getD 0 { rows := 0, cols := 0, data := [] } = m := by
      simp [List.getD]
    have h1 := evalFlatIntLeftToRight_eq_ltrTree_aux (m :: rest) m 1 (by simp)
    simp only [List.drop_succ_cons, List.drop_zero, List.length_cons, Nat.add_sub_cancel] at h1
    rw [h1]
    have h2 := evalFlatIntTree_ltrTree_eq_foldl (m :: rest) 0 rest.length
    simp only [Nat.zero_add, h0] at h2
    exact h2.symm

/-- Top-level concrete `<= 50`-chunked integer matrix-chain evaluator mirroring
    `mat_mul_chain_i64` in `zed/lib/math/matrix_chain.zed`. -/
def matMulChainInt (mats : List FlatIntMat) (dims : List Nat) : FlatIntMat :=
  evalFlatIntTree mats (planChunkedTree dims MAX_CHAIN_WINDOW)

/-- END-TO-END BIT-EXACT MACHINE REFINEMENT THEOREM:
    For ANY list of well-formed row-major `FlatIntMat`s matching valid `dims`,
    `matMulChainInt mats dims` (using `O(n^3)` DP + `<= 50`-chunking) produces the
    EXACT SAME `FlatIntMat` (`rows`, `cols`, and every element of row-major `data : List Int`)
    as canonical left-to-right multiplication `evalFlatIntLeftToRight mats`! -/
theorem matMulChainInt_preserves_left_to_right (mats : List FlatIntMat) (dims : List Nat)
    (hAllWF : ∀ i, i < mats.length → (mats.getD i { rows := 0, cols := 0, data := [] }).WF)
    (hMatch : ChainMatchesDims IntRingOps (mats.map FlatIntMat.toDMat) dims) :
    matMulChainInt mats dims = evalFlatIntLeftToRight mats := by
  have hLenPos : mats.length ≥ 1 := by
    have h1 := hMatch.1.1
    have h2 := hMatch.2.1
    simp only [List.length_map] at h2
    omega
  have hLenEq : dims.length - 2 = mats.length - 1 := by
    have h2 := hMatch.2.1
    simp only [List.length_map] at h2
    omega
  have hCovPlan := planChunkedTree_covers dims MAX_CHAIN_WINDOW hMatch.1 (by decide)
  rw [hLenEq] at hCovPlan
  have hCovLtr := ltrTree_covers 0 (mats.length - 1) (Nat.zero_le _)
  have hWFPlan := evalFlatIntTree_wf mats hAllWF hCovPlan (by omega)
  have hWFLtr : (evalFlatIntLeftToRight mats).WF := by
    rw [evalFlatIntLeftToRight_eq_ltrTree mats hLenPos]
    exact evalFlatIntTree_wf mats hAllWF hCovLtr (by omega)
  apply FlatIntMat.eq_of_toDMat_matEq hWFPlan hWFLtr
  have hRefPlan := evalFlatIntTree_refines mats dims hMatch hCovPlan (by omega)
  have hPlanSem := planChunkedTree_preserves_product IntRingOps
    (mats.map FlatIntMat.toDMat) dims MAX_CHAIN_WINDOW hMatch (by decide)
  simp only [List.length_map] at hPlanSem
  have hRefLtr : MatEq (evalFlatIntLeftToRight mats).toDMat
      (evalSlice IntRingOps (mats.map FlatIntMat.toDMat) 0 (mats.length - 1)) := by
    rw [evalFlatIntLeftToRight_eq_ltrTree mats hLenPos]
    have hR := evalFlatIntTree_refines mats dims hMatch hCovLtr (by omega)
    have hS := PTree.eval_eq_evalSlice IntRingOps (mats.map FlatIntMat.toDMat) dims hMatch
      hCovLtr (by simp; omega)
    exact MatEq.trans hR hS
  exact MatEq.trans (MatEq.trans hRefPlan hPlanSem) (MatEq.symm hRefLtr)

/-! ============================================================================
    Part 7: Constructive Negative-Control Counterexamples
    ============================================================================ -/

/-- Minimal rounded decimal addition (truncating to multiples of 10 above 100) modeling
    floating-point catastrophic cancellation / rounding loss. -/
def roundAdd (a b : Int) : Int :=
  let s := a + b
  if s ≥ 100 ∨ s ≤ -100 then (s / 10) * 10 else s

/-- Negative Control 1: Rounded float-like addition is NOT associative!
    `roundAdd (roundAdd 100 6) 6 = 100 ≠ 110 = roundAdd 100 (roundAdd 6 6)`.
    This constructively justifies refusing reassociation on `strictIeeeF64` / `strictIeeeF32`. -/
theorem neg_rounded_float_not_associative :
    roundAdd (roundAdd 100 6) 6 ≠ roundAdd 100 (roundAdd 6 6) := by
  decide

/-- Negative Control 2: 2×2 integer matrix multiplication is NOT commutative!
    Parenthesization may reassociate `(A * B) * C = A * (B * C)` but MUST preserve factor order. -/
theorem neg_matrix_mul_not_commutative :
    let A : FlatIntMat := { rows := 2, cols := 2, data := [1, 1, 0, 1] }
    let B : FlatIntMat := { rows := 2, cols := 2, data := [1, 0, 1, 1] }
    mulFlatIntMat A B ≠ mulFlatIntMat B A := by
  decide

/-- Negative Control 3: Left-to-right evaluation is strictly suboptimal on the CLRS 6-matrix
    benchmark (`solveWindowDp` gives `15,125 < 40,500 = leftToRightOps`, saving 25,375 ops). -/
theorem neg_clrs_ltr_strictly_suboptimal :
    let dims := [30, 35, 15, 5, 10, 20, 25]
    let dp := solveWindowDp dims
    dp.cost.getD (0 * 6 + 5) 0 < leftToRightOps dims ∧
    dp.cost.getD (0 * 6 + 5) 0 = 15125 ∧
    leftToRightOps dims = 40500 := by
  decide

/-- Negative Control 4: Invalid dimension vectors (empty, singleton, or containing 0)
    are all rejected fail-closed by `planMatmulChainOpt`. -/
theorem neg_invalid_dims_rejected :
    planMatmulChainOpt [] .exactInt false = .invalidDims ∧
    planMatmulChainOpt [10] .exactInt false = .invalidDims ∧
    planMatmulChainOpt [10, 0, 5] .exactInt false = .invalidDims := by
  decide

/-- Negative Control 5: Modular rings with invalid modulus (`m = 0` or `m = 1`) are
    rejected fail-closed with `.rejectedInvalidCarrier`. -/
theorem neg_invalid_modring_rejected :
    let dims := [30, 35, 15, 5]
    planMatmulChainOpt dims (.modRing 0) false = .rejectedInvalidCarrier ∧
    planMatmulChainOpt dims (.modRing 1) false = .rejectedInvalidCarrier := by
  decide

/-- Negative Control 6: Strict IEEE-754 f64 and f32 refuse reassociation even when
    reassociation would cut scalar ops by > 2.6× on the CLRS benchmark. -/
theorem neg_strict_ieee_refuses_reassociation :
    let dims := [30, 35, 15, 5, 10, 20, 25]
    planMatmulChainOpt dims .strictIeeeF64 false = .keptSourceOrderStrictIeee 40500 ∧
    planMatmulChainOpt dims .strictIeeeF32 false = .keptSourceOrderStrictIeee 40500 := by
  decide

/-- Negative Control 7: `@approx` float carrier is refused fail-closed when `@cryptosafe`
    is enabled, preventing timing/rounding-order drift in cryptographic code. -/
theorem neg_approx_float_refused_under_cryptosafe :
    let dims := [30, 35, 15, 5, 10, 20, 25]
    planMatmulChainOpt dims (.approxFloat 4) true = .keptSourceOrderCryptoSafe 40500 := by
  decide

/-- Negative Control 8: Chunk-size vs global-optimality trade-off:
    On `[10, 100, 5, 50, 1]`, chunking with `w = 2` forces `((A0 * A1) * (A2 * A3))`
    at cost `10*100*5 + 5*50*1 + 10*5*1 = 5,300`, whereas global DP (`w = 4`) achieves
    `1,750` (proving why single-window optimality requires `n <= w`). -/
theorem neg_chunk_w2_strictly_exceeds_global_opt :
    let dims := [10, 100, 5, 50, 1]
    let tChunk2 := PTree.node (PTree.node (.leaf 0) (.leaf 1)) (PTree.node (.leaf 2) (.leaf 3))
    let dp := solveWindowDp dims
    tChunk2.cost dims = 5300 ∧
    dp.cost.getD (0 * 4 + 3) 0 = 1750 ∧
    dp.cost.getD (0 * 4 + 3) 0 < tChunk2.cost dims := by
  decide

/-- Helper: closed-form formula evaluation for `windowDpWork` (`6 * windowDpWork m = m*(m-1)*(m+1)`). -/
theorem windowDpWork_eq_div (m : Nat) :
    windowDpWork m = m * (m - 1) * (m + 1) / 6 := by
  have h := windowDpWork_closed_form m
  omega

theorem totalChunkedDpWork_step (n w : Nat) (hn : n ≥ 2) (hw : w ≥ 2) :
    totalChunkedDpWork n w = levelDpWork n w + totalChunkedDpWork ((n + w - 1) / w) w := by
  rw [totalChunkedDpWork]
  have hCond : w ≥ 2 ∧ n ≥ 2 := ⟨hw, hn⟩
  simp only [hCond, and_self, ↓reduceDIte]

theorem totalChunkedDpWork_base (n w : Nat) (h : ¬ (w ≥ 2 ∧ n ≥ 2)) :
    totalChunkedDpWork n w = 0 := by
  rw [totalChunkedDpWork]
  simp only [h, ↓reduceDIte]

theorem totalChunkCount_step (n w : Nat) (hn : n ≥ 2) (hw : w ≥ 2) :
    totalChunkCount n w = (n + w - 1) / w + totalChunkCount ((n + w - 1) / w) w := by
  rw [totalChunkCount]
  have hCond : w ≥ 2 ∧ n ≥ 2 := ⟨hw, hn⟩
  simp only [hCond, and_self, ↓reduceDIte]

theorem totalChunkCount_one (w : Nat) :
    totalChunkCount 1 w = 1 := by
  rw [totalChunkCount]
  have hNot : ¬ (w ≥ 2 ∧ 1 ≥ 2) := by omega
  simp only [hNot, ↓reduceDIte, ↓reduceIte]

/-- Negative Control 9: Cubic unchunked DP vs linear `<= 50`-chunked DP work separation:
    At `n = 150`, unchunked DP does `562,475` inner-loop iterations vs only `62,479` for
    `<= 50`-chunked DP (~9× reduction), while respecting `62479 <= 425 * 149 = 63325`. -/
theorem neg_cubic_vs_chunk50_work_separation :
    windowDpWork 150 = 562475 ∧
    totalChunkedDpWork 150 MAX_CHAIN_WINDOW = 62479 ∧
    totalChunkedDpWork 150 MAX_CHAIN_WINDOW < windowDpWork 150 ∧
    totalChunkedDpWork 150 MAX_CHAIN_WINDOW ≤ 425 * 149 := by
  have h150 : windowDpWork 150 = 562475 := by rw [windowDpWork_eq_div]
  have h50 : windowDpWork 50 = 20825 := by rw [windowDpWork_eq_div]
  have h3 : windowDpWork 3 = 4 := by rw [windowDpWork_eq_div]
  have h0 : windowDpWork 0 = 0 := by rw [windowDpWork_eq_div]
  have hChunk : totalChunkedDpWork 150 MAX_CHAIN_WINDOW = 62479 := by
    rw [MAX_CHAIN_WINDOW, totalChunkedDpWork_step 150 50 (by decide) (by decide)]
    have hD1 : (150 + 50 - 1) / 50 = 3 := by decide
    rw [hD1, totalChunkedDpWork_step 3 50 (by decide) (by decide)]
    have hD2 : (3 + 50 - 1) / 50 = 1 := by decide
    rw [hD2, totalChunkedDpWork_base 1 50 (by decide)]
    simp only [levelDpWork, show (50 ≥ 1) by decide, ↓reduceIte]
    have h1 : 150 / 50 = 3 := by decide
    have h2 : 150 % 50 = 0 := by decide
    have h3' : 3 / 50 = 0 := by decide
    have h4 : 3 % 50 = 3 := by decide
    rw [h1, h2, h3', h4, h50, h3, h0]
  refine ⟨h150, hChunk, by omega, by omega⟩

/-- Negative Control 10: Sharpness of the `425 * (n - 1)` linear bound:
    At `n = 50`, `totalChunkedDpWork 50 50 = 20,825 = 425 * 49` (EXACT equality!). -/
theorem neg_chunk50_linear_constant_sharp_at_50 :
    totalChunkedDpWork 50 MAX_CHAIN_WINDOW = 20825 ∧
    425 * (50 - 1) = 20825 := by
  have h50 : windowDpWork 50 = 20825 := by rw [windowDpWork_eq_div]
  have h0 : windowDpWork 0 = 0 := by rw [windowDpWork_eq_div]
  have hC : totalChunkedDpWork 50 MAX_CHAIN_WINDOW = 20825 := by
    rw [MAX_CHAIN_WINDOW, totalChunkedDpWork_step 50 50 (by decide) (by decide)]
    have hD1 : (50 + 50 - 1) / 50 = 1 := by decide
    rw [hD1, totalChunkedDpWork_base 1 50 (by decide)]
    simp only [levelDpWork, show (50 ≥ 1) by decide, ↓reduceIte]
    have h1 : 50 / 50 = 1 := by decide
    have h2 : 50 % 50 = 0 := by decide
    rw [h1, h2, h50, h0]
  exact ⟨hC, by decide⟩

/-! ============================================================================
    Part 8: Kernel-Checked Executable Positive Witnesses (`decide` ONLY)
            and Zero-Trust Axiom Audit (`#guard_msgs in #print axioms`)
    ============================================================================ -/

/-- Structural fuel-bounded tree reconstructor for kernel `decide` witnesses,
    matching `reconstructFromSplit` on valid DP split tables. -/
def execReconstructTree (fuel : Nat) (s : List Nat) (m i j : Nat) : PTree :=
  match fuel with
  | 0 => .leaf i
  | fuel' + 1 =>
    if i < j then
      let k := s.getD (i * m + j) i
      if i ≤ k ∧ k < j then
        .node (execReconstructTree fuel' s m i k) (execReconstructTree fuel' s m (k + 1) j)
      else
        .leaf i
    else
      .leaf i

/-- Structural fuel-bounded flat arena builder for kernel `decide` witnesses,
    mirroring `buildWindowArena`. -/
def execBuildArena (fuel : Nat) (active : List Nat) (d s : List Nat) (m i j : Nat)
    (nodes : List ChainNode) : List ChainNode × Nat × Nat :=
  match fuel with
  | 0 => (nodes, active.getD i 0, 0)
  | fuel' + 1 =>
    if i < j then
      let k := s.getD (i * m + j) i
      if i ≤ k ∧ k < j then
        let (nodes1, lIdx, lOps) := execBuildArena fuel' active d s m i k nodes
        let (nodes2, rIdx, rOps) := execBuildArena fuel' active d s m (k + 1) j nodes1
        let rows := d.getD i 0
        let mid := d.getD (k + 1) 0
        let cols := d.getD (j + 1) 0
        let totalOps := lOps + rOps + rows * mid * cols
        let node : ChainNode := {
          isLeaf := false, matIdx := 0, left := lIdx, right := rIdx,
          rows := rows, mid := mid, cols := cols, ops := totalOps
        }
        (nodes2 ++ [node], nodes2.length, totalOps)
      else
        (nodes, active.getD i 0, 0)
    else
      (nodes, active.getD i 0, 0)

/-- Witness 1: CLRS 6-matrix benchmark `[30, 35, 15, 5, 10, 20, 25]`:
    bottom-up `solveWindowDp` computes the exact global optimum `15,125` and reconstructs
    the exact optimal parenthesization `((A0 (A1 A2)) ((A3 A4) A5))` with 5 multiplications. -/
theorem witness_clrs_6_matrix_dp_exact :
    let dims := [30, 35, 15, 5, 10, 20, 25]
    let dp := solveWindowDp dims
    let tree := execReconstructTree 10 dp.split 6 0 5
    let expectedTree :=
      PTree.node
        (PTree.node (PTree.leaf 0) (PTree.node (PTree.leaf 1) (PTree.leaf 2)))
        (PTree.node (PTree.node (PTree.leaf 3) (PTree.leaf 4)) (PTree.leaf 5))
    dp.cost.getD (0 * 6 + 5) 0 = 15125 ∧
    tree = expectedTree ∧
    tree.cost dims = 15125 ∧
    tree.mulCount = 5 := by
  decide

/-- Witness 2: Concrete 4-matrix `FlatIntMat` bit-exact execution:
    evaluating the DP-optimal tree over `FlatIntMat`s produces the EXACT SAME 2×2
    row-major integer matrix `[104, 221, 160, 340]` as left-to-right `evalFlatIntLeftToRight`,
    while reducing scalar multiply-add ops from `32` to `20`. -/
theorem witness_flat_int_4_matrix_bit_exact :
    let A0 : FlatIntMat := { rows := 2, cols := 4, data := [1, -2, 3, 0,  2, 1, -1, 4] }
    let A1 : FlatIntMat := { rows := 4, cols := 1, data := [2, -1, 3, 5] }
    let A2 : FlatIntMat := { rows := 1, cols := 4, data := [4, -3, 2, 1] }
    let A3 : FlatIntMat := { rows := 4, cols := 2, data := [1, 2,  0, -1,  3, 1,  -2, 4] }
    let mats := [A0, A1, A2, A3]
    let dims := [2, 4, 1, 4, 2]
    let dp := solveWindowDp dims
    let tree := execReconstructTree 8 dp.split 4 0 3
    evalFlatIntTree mats tree = evalFlatIntLeftToRight mats ∧
    tree.cost dims = 20 ∧
    leftToRightOps dims = 32 ∧
    (evalFlatIntTree mats tree).data = [104, 221, 160, 340] := by
  decide

/-- Witness 3: Concrete 4-matrix chain over modular ring `ZMod 7` (`ModRingOps 7`):
    evaluating the balanced 2-chunk tree `((A0 * A1) * (A2 * A3))` equals canonical
    left-to-right `evalSlice` at every entry `(r, c)`. -/
theorem witness_zmod7_4_matrix_chunk2_exact :
    let R := ModRingOps 7 (by decide)
    let mk (r c : Nat) (f : Nat → Nat → Nat) : DMat (ZMod 7) :=
      { rows := r, cols := c, entry := fun i j => ZMod.ofNat 7 (by decide) (f i j) }
    let A0 := mk 2 3 (fun i j => i + 2 * j + 1)
    let A1 := mk 3 2 (fun i j => 3 * i + j + 2)
    let A2 := mk 2 2 (fun i j => i + j + 4)
    let A3 := mk 2 2 (fun i j => 2 * i + 3 * j + 1)
    let mats := [A0, A1, A2, A3]
    let tChunk2 := PTree.node (PTree.node (.leaf 0) (.leaf 1)) (PTree.node (.leaf 2) (.leaf 3))
    let tLtr := PTree.node (PTree.node (PTree.node (.leaf 0) (.leaf 1)) (.leaf 2)) (.leaf 3)
    let resOpt := tChunk2.eval R mats
    let resLtr := tLtr.eval R mats
    resOpt.rows = 2 ∧ resOpt.cols = 2 ∧
    resOpt.entry 0 0 = resLtr.entry 0 0 ∧
    resOpt.entry 0 1 = resLtr.entry 0 1 ∧
    resOpt.entry 1 0 = resLtr.entry 1 0 ∧
    resOpt.entry 1 1 = resLtr.entry 1 1 := by
  decide

/-- Witness 4: Multi-level chunking work & count verification for `n = 105, w = 50`
    (Level 1: chunks `[50, 50, 5]` → 3 active subtrees; Level 2: chunk `[3]` → 1 root;
    total DP work `= 2 * 20825 + 20 + 4 = 41,674 <= 425 * 104 = 44,200`). -/
theorem witness_multilevel_chunking_n105_w50 :
    totalChunkCount 105 MAX_CHAIN_WINDOW = 5 ∧
    totalChunkedDpWork 105 MAX_CHAIN_WINDOW = 41674 ∧
    totalChunkedDpWork 105 MAX_CHAIN_WINDOW ≤ 425 * 104 := by
  have hCnt : totalChunkCount 105 MAX_CHAIN_WINDOW = 5 := by
    rw [MAX_CHAIN_WINDOW, totalChunkCount_step 105 50 (by decide) (by decide)]
    have hD1 : (105 + 50 - 1) / 50 = 3 := by decide
    rw [hD1, totalChunkCount_step 3 50 (by decide) (by decide)]
    have hD2 : (3 + 50 - 1) / 50 = 1 := by decide
    rw [hD2, totalChunkCount_one 50]
  have h50 : windowDpWork 50 = 20825 := by rw [windowDpWork_eq_div]
  have h5 : windowDpWork 5 = 20 := by rw [windowDpWork_eq_div]
  have h3 : windowDpWork 3 = 4 := by rw [windowDpWork_eq_div]
  have hWork : totalChunkedDpWork 105 MAX_CHAIN_WINDOW = 41674 := by
    rw [MAX_CHAIN_WINDOW, totalChunkedDpWork_step 105 50 (by decide) (by decide)]
    have hD1 : (105 + 50 - 1) / 50 = 3 := by decide
    rw [hD1, totalChunkedDpWork_step 3 50 (by decide) (by decide)]
    have hD2 : (3 + 50 - 1) / 50 = 1 := by decide
    rw [hD2, totalChunkedDpWork_base 1 50 (by decide)]
    simp only [levelDpWork, show (50 ≥ 1) by decide, ↓reduceIte]
    have hM1 : 105 / 50 = 2 := by decide
    have hM2 : 105 % 50 = 5 := by decide
    have hM3 : 3 / 50 = 0 := by decide
    have hM4 : 3 % 50 = 3 := by decide
    rw [hM1, hM2, hM3, hM4, h50, h5, h3]
  exact ⟨hCnt, hWork, by omega⟩

/-- Witness 5: Flat arena IR (`execBuildArena`) end-to-end execution on CLRS 6-matrix dims:
    starting from 6 leaf nodes `[0..5]`, produces `11` total arena nodes (`6` leaves + `5`
    internal nodes), root index `10`, and exact total scalar ops `15,125`. -/
theorem witness_arena_ir_clrs_6 :
    let dims := [30, 35, 15, 5, 10, 20, 25]
    let dp := solveWindowDp dims
    let initLeavesArena : List ChainNode :=
      (List.range 6).map (fun i =>
        { isLeaf := true, matIdx := i, left := 0, right := 0,
          rows := dims.getD i 0, mid := 0, cols := dims.getD (i + 1) 0, ops := 0 })
    let active := List.range 6
    let (nodes, root, totalOps) := execBuildArena 10 active dims dp.split 6 0 5 initLeavesArena
    nodes.length = 11 ∧
    root = 10 ∧
    totalOps = 15125 ∧
    (nodes.getD root { isLeaf := false, matIdx := 0, left := 0, right := 0,
                       rows := 0, mid := 0, cols := 0, ops := 0 }).ops = 15125 := by
  decide

/-- Witness 6: All 7 `AlgebraicCarrier` classifications (`isExactAssociative`) verified
    by kernel `decide`. -/
theorem witness_carrier_exact_associative_table :
    AlgebraicCarrier.exactInt.isExactAssociative = true ∧
    AlgebraicCarrier.exactRat.isExactAssociative = true ∧
    AlgebraicCarrier.generalCommRing.isExactAssociative = true ∧
    (AlgebraicCarrier.modRing 97).isExactAssociative = true ∧
    (AlgebraicCarrier.modRing 1).isExactAssociative = false ∧
    AlgebraicCarrier.strictIeeeF64.isExactAssociative = false ∧
    AlgebraicCarrier.strictIeeeF32.isExactAssociative = false ∧
    (AlgebraicCarrier.approxFloat 4).isExactAssociative = false := by
  decide

/-! ### Zero-Trust Axiom Audit (`#guard_msgs in #print axioms`) -/

/-- info: 'ZedVerify.MatrixChainDpChunk50Sound.dmatMul_assoc' depends on axioms: [propext] -/
#guard_msgs in
#print axioms dmatMul_assoc

/--
info: 'ZedVerify.MatrixChainDpChunk50Sound.PTree.eval_eq_evalSlice' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PTree.eval_eq_evalSlice

/-- info: 'ZedVerify.MatrixChainDpChunk50Sound.optCost_le_ptree_cost' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms optCost_le_ptree_cost

/--
info: 'ZedVerify.MatrixChainDpChunk50Sound.planChunkedTree_preserves_product' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms planChunkedTree_preserves_product

/--
info: 'ZedVerify.MatrixChainDpChunk50Sound.planChunkedTree_single_window_optimal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms planChunkedTree_single_window_optimal

/-- info: 'ZedVerify.MatrixChainDpChunk50Sound.totalChunkedDpWork_chunk50_linear' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms totalChunkedDpWork_chunk50_linear

/--
info: 'ZedVerify.MatrixChainDpChunk50Sound.matMulChainInt_preserves_left_to_right' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms matMulChainInt_preserves_left_to_right

/--
info: 'ZedVerify.MatrixChainDpChunk50Sound.planMatmulChainOpt_reassociated_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms planMatmulChainOpt_reassociated_sound

end ZedVerify.MatrixChainDpChunk50Sound
