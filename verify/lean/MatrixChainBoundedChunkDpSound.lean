/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Associative Matrix-Chain Multiplication Parenthesization via Bounded-Chunk
  O(n^3) Interval Dynamic Programming in Linear O(N) Time
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/MatrixChainBoundedChunkDpSound.lean
  Mirrors:
    - zed/lib/math/matrix_chain.zed (`MAX_CHAIN_WINDOW = 50`, `CHAIN_CONST`,
      `ChainNode`, `ChainPlan`, `IntMat`, `dims_valid`, `left_to_right_chain_ops`,
      `solve_window_dp`, `build_window_tree`, `reduce_one_level`,
      `plan_matrix_chain_windowed`, `plan_matrix_chain`, `mul_i64_pair`,
      `eval_i64_node`, `mat_mul_chain_i64`)

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (pure total definitions and constructive/standard-kernel
  proofs only, zero proof holes, zero custom postulates, zero escape hatches) covering:

    Part 1 — Finite Sums, Dense Row-Major Integer Matrix Algebra & Exact Associativity
      - `sumRange` algebra (`sumRange_congr`, `sumRange_add`, `sumRange_mul_left`,
        `sumRange_mul_right`, `sumRange_swap` Fubini exchange)
      - Row-major dense matrix representation `IntMat`, well-formedness `IntMat.WF`,
        extensionality `IntMat.ext_wf`, and exact row-major product `mulIntMat`
      - Dimension/length preservation (`mulIntMat_wf`), entry formula (`mulIntMat_get`),
        and exact algebraic associativity (`mulIntMat_assoc`)

    Part 2 — Dimension Vectors, Parenthesization Trees (`PTree`), Evaluation & Cost Model
      - `dimsValid`, `ChainCompat`, `PTree`, inductive span validity `ValidTree i j t`
      - `treeCost`, `leftToRightTree`, `rightToLeftTree`, `leftToRightOps`
      - Exact leaf-sequence preservation (`ValidTree.leaves_eq`), shape/WF preservation
        (`evalTree_wf`), and fundamental algebraic equivalence (`evalTree_eq_evalLeftToRight`,
        `evalTree_unique_of_valid`)

    Part 3 — Exact Interval DP Recurrence, Split Selection & Global Within-Window Optimality
      - Strong-recursive DP specification `optCost`, `optSplit`, `optTree`
      - Split bounds (`optSplit_bounds`), Bellman recurrence (`optCost_le_split`,
        `optCost_eq_optSplit`), reconstructed tree validity (`optTree_valid`),
        and exact cost agreement (`optTree_cost_eq_optCost`)
      - Global within-window cost optimality (`optCost_le_any_validTree`,
        `optTree_optimal`) and dominance over left-to-right (`optCost_le_leftToRightOps`)
      - Exact bottom-up flat-table DP (`solveWindowDP`, `bigCost` sentinel) and
        loop-invariant equivalence (`solveWindowDP_correct`)

    Part 4 — Flat Arena `ChainNode` / `ChainPlan` Representation & Operational Semantics
      - `ChainNode`, `ChainPlan`, `ArenaWF`, `NodeCovers`
      - `buildWindowTree` mirroring `matrix_chain.zed`: append-only preservation,
        `ArenaWF` preservation, exact cost accounting, and exact `evalNode` soundness

    Part 5 — Bounded-Chunk Multi-Level Reduction (`MAX_CHAIN_WINDOW = 50`),
             Convergence, Within-Chunk Optimality & Linear `O(N)` Complexity
      - `reduceOneLevel` partitioning into contiguous chunks of size `≤ maxWindow ≤ 50`
      - Span-partition preservation, strict progress (`reduceOneLevel_length_lt`),
        within-chunk DP optimality, and within-chunk algebraic equivalence
      - Multi-level `planMatrixChainWindowed` & `planMatrixChain`: termination,
        exact end-to-end algebraic equivalence (`planMatrixChainWindowed_eval_sound`),
        single-window global optimality for `n ≤ 50` (`planMatrixChain_le50_global_optimal`),
        exact cost conservation (`planMatrixChainWindowed_totalOps_eq_treeCost`),
        and strict linear `O(N)` DP work bound (`totalDpWork_linear`, `totalDpWork_50_linear`)

    Part 6 — Fail-Closed Validation & End-to-End `matMulChain` Soundness
      - `MatrixChainErr` (`invalidDims`, `invalidWindow`, `emptyChain`, `dimMismatch`)
      - Fail-closed rejection theorems and end-to-end `matMulChain_sound`

    Part 7 — Explicit Negative-Control Counterexample Theorems (`¬ ...`)
      - `neg_ctrl_window_one_no_progress`
      - `neg_ctrl_unbounded_window_exceeds_linear_dp`
      - `neg_ctrl_dim_mismatch_breaks_shape_and_assoc`
      - `neg_ctrl_zero_dimension_rejected_fail_closed`
      - `neg_ctrl_small_bigCost_corrupts_dp_optimality`
      - `neg_ctrl_left_to_right_strictly_suboptimal`
      - `neg_ctrl_non_associative_op_unsound_reparenthesization`
      - `neg_ctrl_chunked_not_globally_optimal_across_boundary`

    Part 8 — Kernel-Checked Executable Witnesses (`rfl` / `decide`) & Zero-Trust Kernel Audits

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/MatrixChainBoundedChunkDpSound.lean
-/

namespace ZedVerify.MatrixChainBoundedChunkDpSound

/-! ============================================================================
    Part 1: Finite Sums, Dense Row-Major Integer Matrix Algebra & Associativity
    ============================================================================ -/

/-- Finite integer sum `∑_{k = 0}^{n - 1} f k`. -/
def sumRange : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumRange n f + f n

@[simp]
theorem sumRange_zero (f : Nat → Int) : sumRange 0 f = 0 := rfl

@[simp]
theorem sumRange_succ (n : Nat) (f : Nat → Int) :
    sumRange (n + 1) f = sumRange n f + f n := rfl

theorem sumRange_congr {n : Nat} {f g : Nat → Int}
    (h : ∀ k, k < n → f k = g k) : sumRange n f = sumRange n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumRange_succ]
    have h1 : sumRange m f = sumRange m g := ih (fun k hk => h k (Nat.lt_succ_of_lt hk))
    have h2 : f m = g m := h m (Nat.lt_succ_self m)
    rw [h1, h2]

theorem sumRange_const_zero (n : Nat) : sumRange n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ m ih => simp [sumRange_succ, ih]

theorem sumRange_add (n : Nat) (f g : Nat → Int) :
    sumRange n (fun k => f k + g k) = sumRange n f + sumRange n g := by
  induction n with
  | zero => simp
  | succ m ih =>
    simp only [sumRange_succ, ih]
    omega

theorem sumRange_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    sumRange n (fun k => c * f k) = c * sumRange n f := by
  induction n with
  | zero => simp
  | succ m ih =>
    simp only [sumRange_succ, ih, Int.mul_add]

theorem sumRange_mul_right (n : Nat) (f : Nat → Int) (c : Int) :
    sumRange n (fun k => f k * c) = sumRange n f * c := by
  induction n with
  | zero => simp
  | succ m ih =>
    simp only [sumRange_succ, ih, Int.add_mul]

/-- Fubini / finite double-sum exchange over `Nat` ranges. -/
theorem sumRange_swap (m n : Nat) (f : Nat → Nat → Int) :
    sumRange m (fun i => sumRange n (fun j => f i j)) =
    sumRange n (fun j => sumRange m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp [sumRange_const_zero]
  | succ m ih =>
    simp only [sumRange_succ, ih, ← sumRange_add]

/-- Helper for building a `List` of length `n` from an index function `f : Nat → α`. -/
def mkListAux {α : Type} (f : Nat → α) : Nat → Nat → List α
  | _, 0 => []
  | start, len + 1 => f start :: mkListAux f (start + 1) len

def mkList {α : Type} (n : Nat) (f : Nat → α) : List α :=
  mkListAux f 0 n

theorem mkListAux_length {α : Type} (f : Nat → α) (start len : Nat) :
    (mkListAux f start len).length = len := by
  induction len generalizing start with
  | zero => rfl
  | succ k ih => simp [mkListAux, ih]

theorem mkList_length {α : Type} (n : Nat) (f : Nat → α) :
    (mkList n f).length = n :=
  mkListAux_length f 0 n

theorem mkListAux_getD {α : Type} (f : Nat → α) (d : α) (start len i : Nat) (hi : i < len) :
    (mkListAux f start len).getD i d = f (start + i) := by
  induction len generalizing start i with
  | zero => omega
  | succ k ih =>
    cases i with
    | zero =>
      simp [mkListAux]
    | succ j =>
      have hj : j < k := Nat.lt_of_succ_lt_succ hi
      simp only [mkListAux, List.getD_cons_succ]
      rw [ih (start + 1) j hj]
      congr 1
      omega

theorem mkList_getD {α : Type} (n : Nat) (f : Nat → α) (d : α) (i : Nat) (hi : i < n) :
    (mkList n f).getD i d = f i := by
  simpa [mkList] using mkListAux_getD f d 0 n i hi

theorem list_eq_of_length_and_getD {α : Type} (d : α) {xs ys : List α}
    (hlen : xs.length = ys.length)
    (hget : ∀ i, i < xs.length → xs.getD i d = ys.getD i d) :
    xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      have hhead : x = y := by
        have h0 := hget 0 (Nat.zero_lt_succ _)
        simpa using h0
      have hlen' : xs.length = ys.length := by simpa using hlen
      have htail : xs = ys := ih hlen' (fun i hi => by
        have h := hget (i + 1) (Nat.succ_lt_succ hi)
        simpa using h)
      rw [hhead, htail]

/-- Row-major dense exact-integer matrix mirroring `struct IntMat` in `matrix_chain.zed`. -/
structure IntMat where
  rows : Nat
  cols : Nat
  data : List Int
  deriving DecidableEq, Repr

/-- Well-formedness predicate for `IntMat`: positive dimensions and exact row-major buffer length. -/
def IntMat.WF (M : IntMat) : Prop :=
  M.rows > 0 ∧ M.cols > 0 ∧ M.data.length = M.rows * M.cols

/-- Decidable well-formedness check matching `mat_mul_chain_i64` in `matrix_chain.zed`. -/
def IntMat.isWF (M : IntMat) : Bool :=
  M.rows > 0 && M.cols > 0 && M.data.length == M.rows * M.cols

theorem IntMat.isWF_iff (M : IntMat) : M.isWF = true ↔ M.WF := by
  simp [IntMat.isWF, IntMat.WF, Bool.and_eq_true, beq_iff_eq]
  omega

/-- Row-major entry lookup `M[r, c]`, returning `0` out of bounds (mirrors `get_i`). -/
def IntMat.get (M : IntMat) (r c : Nat) : Int :=
  M.data.getD (r * M.cols + c) 0

/-- Row-major index arithmetic lemma: `r * n + c < m * n` when `r < m` and `c < n`. -/
theorem rowMajor_lt {r c m n : Nat} (hr : r < m) (hc : c < n) :
    r * n + c < m * n := by
  have h1 : r + 1 ≤ m := hr
  have h2 : (r + 1) * n ≤ m * n := Nat.mul_le_mul_right n h1
  have h3 : r * n + c < r * n + n := Nat.add_lt_add_left hc (r * n)
  rw [Nat.add_mul, Nat.one_mul] at h2
  omega

/-- Row-major index division/modulo recovery. -/
theorem rowMajor_div {r c n : Nat} (hc : c < n) : (r * n + c) / n = r := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le c) hc
  rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hc, Nat.zero_add]

theorem rowMajor_mod {r c n : Nat} (hc : c < n) : (r * n + c) % n = c := by
  rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]

/-- Extensionality for well-formed `IntMat` values: equal shapes and entries imply equality. -/
theorem IntMat.ext_wf {A B : IntMat} (hA : A.WF) (hB : B.WF)
    (hrows : A.rows = B.rows) (hcols : A.cols = B.cols)
    (hget : ∀ r c, r < A.rows → c < A.cols → A.get r c = B.get r c) :
    A = B := by
  cases A with
  | mk ar ac ad =>
    cases B with
    | mk br bc bd =>
      simp only at hrows hcols
      subst hrows
      subst hcols
      congr 1
      apply list_eq_of_length_and_getD 0
      · rw [hA.2.2, hB.2.2]
      · intro idx hidx
        have hlenA : ad.length = ar * ac := hA.2.2
        have hidx' : idx < ar * ac := by omega
        have hac : 0 < ac := hA.2.1
        have hr : idx / ac < ar := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hidx')
        have hc : idx % ac < ac := Nat.mod_lt idx hac
        have hdecomp : (idx / ac) * ac + idx % ac = idx := by
          have := Nat.div_add_mod idx ac
          rw [Nat.mul_comm] at this
          exact this
        have h := hget (idx / ac) (idx % ac) hr hc
        simpa [IntMat.get, hdecomp] using h

/-- Exact row-major dense matrix multiplication mirroring `mul_i64_pair` in `matrix_chain.zed`. -/
def mulIntMat (A B : IntMat) : IntMat :=
  let m := A.rows
  let kLen := A.cols
  let n := B.cols
  let d := mkList (m * n) fun idx =>
    let r := if n > 0 then idx / n else 0
    let c := if n > 0 then idx % n else 0
    sumRange kLen fun k => A.get r k * B.get k c
  { rows := m, cols := n, data := d }

theorem mulIntMat_rows (A B : IntMat) : (mulIntMat A B).rows = A.rows := rfl

theorem mulIntMat_cols (A B : IntMat) : (mulIntMat A B).cols = B.cols := rfl

theorem mulIntMat_wf {A B : IntMat} (hA : A.WF) (hB : B.WF) :
    (mulIntMat A B).WF := by
  refine ⟨hA.1, hB.2.1, ?_⟩
  simp [mulIntMat, mkList_length]

theorem mulIntMat_get {A B : IntMat} {r c : Nat}
    (hr : r < A.rows) (hc : c < B.cols) :
    (mulIntMat A B).get r c = sumRange A.cols (fun k => A.get r k * B.get k c) := by
  have hlt : r * B.cols + c < A.rows * B.cols := rowMajor_lt hr hc
  have hn : B.cols > 0 := Nat.lt_of_le_of_lt (Nat.zero_le c) hc
  simp only [IntMat.get, mulIntMat]
  rw [mkList_getD _ _ 0 (r * B.cols + c) hlt]
  simp only [hn, ↓reduceIte, rowMajor_div hc, rowMajor_mod hc]

/-- Exact algebraic associativity of row-major dense matrix multiplication `mulIntMat`
    for well-formed dimension-compatible matrices. -/
theorem mulIntMat_assoc {A B C : IntMat}
    (hA : A.WF) (hB : B.WF) (hC : C.WF)
    (hAB : A.cols = B.rows) (_hBC : B.cols = C.rows) :
    mulIntMat (mulIntMat A B) C = mulIntMat A (mulIntMat B C) := by
  apply IntMat.ext_wf
  · exact mulIntMat_wf (mulIntMat_wf hA hB) hC
  · exact mulIntMat_wf hA (mulIntMat_wf hB hC)
  · rfl
  · rfl
  · intro r c hr hc
    have hrA : r < A.rows := hr
    have hcC : c < C.cols := hc
    rw [mulIntMat_get (A := mulIntMat A B) (B := C) hrA hcC]
    rw [mulIntMat_get (A := A) (B := mulIntMat B C) hrA hcC]
    simp only [mulIntMat_cols]
    -- LHS: ∑_{j < B.cols} (mulIntMat A B).get r j * C.get j c
    have hL :
        sumRange B.cols (fun j => (mulIntMat A B).get r j * C.get j c) =
        sumRange B.cols (fun j => sumRange A.cols (fun i => A.get r i * B.get i j * C.get j c)) := by
      apply sumRange_congr
      intro j hj
      rw [mulIntMat_get hrA hj, ← sumRange_mul_right]
    -- RHS: ∑_{i < A.cols} A.get r i * (mulIntMat B C).get i c
    have hR :
        sumRange A.cols (fun i => A.get r i * (mulIntMat B C).get i c) =
        sumRange A.cols (fun i => sumRange B.cols (fun j => A.get r i * B.get i j * C.get j c)) := by
      apply sumRange_congr
      intro i hi
      have hiB : i < B.rows := by omega
      rw [mulIntMat_get hiB hcC, ← sumRange_mul_left]
      apply sumRange_congr
      intro j _
      rw [Int.mul_assoc]
    rw [hL, hR, sumRange_swap]

/-! ============================================================================
    Part 2: Dimension Vectors, Parenthesization Trees, Evaluation & Cost Model
    ============================================================================ -/

/-- Default maximum DP window size (`50`) mirroring `CHAIN_CONST[#maxWindow]`. -/
def MAX_CHAIN_WINDOW : Nat := 50

/-- Default large-cost sentinel mirroring `CHAIN_CONST[#bigCost]` (`2^62 - 1`). -/
def BIG_COST : Nat := 4611686018427387903

/-- Safe `Nat` list indexing returning `0` out of bounds (mirrors `get_i`). -/
def getN (xs : List Nat) (i : Nat) : Nat :=
  xs.getD i 0

/-- Dimension-vector validity predicate mirroring `dims_valid` in `matrix_chain.zed`. -/
def dimsValid (dims : List Nat) : Bool :=
  dims.length ≥ 2 && dims.all (fun d => d > 0)

theorem dimsValid_iff (dims : List Nat) :
    dimsValid dims = true ↔ dims.length ≥ 2 ∧ ∀ i, i < dims.length → getN dims i > 0 := by
  simp only [dimsValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨hlen, hall⟩
    refine ⟨hlen, fun i hi => ?_⟩
    have hmem : dims[i] ∈ dims := List.getElem_mem hi
    have hpos : dims[i] > 0 := hall _ hmem
    simpa [getN, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using hpos
  · rintro ⟨hlen, hpos⟩
    refine ⟨hlen, fun x hx => ?_⟩
    rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
    have h := hpos i hi
    simpa [getN, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using h

/-- Compatibility predicate between a dimension vector `dims` (length `n + 1`)
    and a list of `n` well-formed `IntMat` matrices. -/
def ChainCompat (dims : List Nat) (mats : List IntMat) : Prop :=
  mats.length > 0 ∧
  dims.length = mats.length + 1 ∧
  ∀ i, (hi : i < mats.length) →
    (mats[i]).WF ∧ (mats[i]).rows = getN dims i ∧ (mats[i]).cols = getN dims (i + 1)

theorem ChainCompat.dims_valid {dims : List Nat} {mats : List IntMat}
    (hc : ChainCompat dims mats) : dimsValid dims = true := by
  rw [dimsValid_iff]
  rcases hc with ⟨hpos, hlen, hmat⟩
  refine ⟨by omega, fun i hi => ?_⟩
  by_cases hlt : i < mats.length
  · have hm := hmat i hlt
    rw [← hm.2.1]
    exact hm.1.1
  · have hi_eq : i = mats.length := by omega
    have hlast : mats.length - 1 < mats.length := by omega
    have hm := hmat (mats.length - 1) hlast
    have hidx : mats.length - 1 + 1 = i := by omega
    rw [← hidx, ← hm.2.2]
    exact hm.1.2.1

/-- Inductive binary parenthesization tree over matrix indices. -/
inductive PTree where
  | leaf (idx : Nat)
  | node (left right : PTree)
  deriving DecidableEq, Repr

/-- Leftmost matrix index covered by a `PTree`. -/
def PTree.lo : PTree → Nat
  | .leaf i => i
  | .node l _ => l.lo

/-- Rightmost matrix index covered by a `PTree`. -/
def PTree.hi : PTree → Nat
  | .leaf i => i
  | .node _ r => r.hi

/-- In-order sequence of leaf indices in a `PTree`. -/
def PTree.leaves : PTree → List Nat
  | .leaf i => [i]
  | .node l r => l.leaves ++ r.leaves

/-- Number of internal multiplication nodes in a `PTree`. -/
def PTree.internalCount : PTree → Nat
  | .leaf _ => 0
  | .node l r => l.internalCount + r.internalCount + 1

/-- Inductive validity judgment: `ValidTree i j t` holds iff `t` is a valid binary
    parenthesization of the contiguous matrix slice `[i, j]` (`i ≤ j`). -/
inductive ValidTree : Nat → Nat → PTree → Prop where
  | leaf (i : Nat) : ValidTree i i (.leaf i)
  | node {i k j : Nat} {l r : PTree}
      (hik : i ≤ k) (hkj : k < j)
      (hl : ValidTree i k l) (hr : ValidTree (k + 1) j r) :
      ValidTree i j (.node l r)

theorem ValidTree.le {i j : Nat} {t : PTree} (hv : ValidTree i j t) : i ≤ j := by
  induction hv with
  | leaf _ => exact Nat.le_refl _
  | node hik hkj _ _ _ _ => omega

theorem ValidTree.lo_eq {i j : Nat} {t : PTree} (hv : ValidTree i j t) : t.lo = i := by
  induction hv with
  | leaf _ => rfl
  | node _ _ _ _ ihl _ => exact ihl

theorem ValidTree.hi_eq {i j : Nat} {t : PTree} (hv : ValidTree i j t) : t.hi = j := by
  induction hv with
  | leaf _ => rfl
  | node _ _ _ _ _ ihr => exact ihr

theorem ValidTree.internalCount_eq {i j : Nat} {t : PTree} (hv : ValidTree i j t) :
    t.internalCount = j - i := by
  induction hv with
  | leaf _ => simp [PTree.internalCount]
  | node hik hkj _ _ ihl ihr =>
    simp only [PTree.internalCount, ihl, ihr]
    omega

theorem ValidTree.leaves_eq {i j : Nat} {t : PTree} (hv : ValidTree i j t) :
    t.leaves = List.range' i (j - i + 1) := by
  induction hv with
  | leaf a => simp [PTree.leaves, List.range']
  | @node a k b l r hik hkj _ _ ihl ihr =>
    simp only [PTree.leaves, ihl, ihr]
    have hsplit : b - a + 1 = (k - a + 1) + (b - (k + 1) + 1) := by omega
    have hstart : a + (k - a + 1) = k + 1 := by omega
    have h1 := List.range'_append (s := a) (m := k - a + 1) (n := b - (k + 1) + 1) (step := 1)
    simp only [Nat.one_mul, hstart, ← hsplit] at h1
    exact h1

/-- Scalar multiply-add cost of a parenthesization tree under dimension function `d`. -/
def treeCost (d : Nat → Nat) : PTree → Nat
  | .leaf _ => 0
  | .node l r => treeCost d l + treeCost d r + d l.lo * d (l.hi + 1) * d (r.hi + 1)

theorem treeCost_node_valid (d : Nat → Nat) {i k j : Nat} {l r : PTree}
    (hl : ValidTree i k l) (hr : ValidTree (k + 1) j r) :
    treeCost d (.node l r) = treeCost d l + treeCost d r + d i * d (k + 1) * d (j + 1) := by
  simp [treeCost, hl.lo_eq, hl.hi_eq, hr.hi_eq]

/-- Canonical left-to-right parenthesization tree `((M_i * M_{i+1}) * ...) * M_j`. -/
def leftToRightTreeAux (i : Nat) : Nat → PTree
  | 0 => .leaf i
  | span + 1 => .node (leftToRightTreeAux i span) (.leaf (i + span + 1))

def leftToRightTree (i j : Nat) : PTree :=
  leftToRightTreeAux i (j - i)

theorem leftToRightTreeAux_valid (i span : Nat) :
    ValidTree i (i + span) (leftToRightTreeAux i span) := by
  induction span with
  | zero =>
    simpa [leftToRightTreeAux] using ValidTree.leaf i
  | succ s ih =>
    have hik : i ≤ i + s := Nat.le_add_right i s
    have hkj : i + s < i + (s + 1) := by omega
    have hr : ValidTree (i + s + 1) (i + (s + 1)) (.leaf (i + s + 1)) := by
      simpa [Nat.add_assoc] using ValidTree.leaf (i + s + 1)
    exact ValidTree.node hik hkj ih hr

theorem leftToRightTree_valid {i j : Nat} (hij : i ≤ j) :
    ValidTree i j (leftToRightTree i j) := by
  have h := leftToRightTreeAux_valid i (j - i)
  have heq : i + (j - i) = j := by omega
  simpa [leftToRightTree, heq] using h

/-- Scalar multiply-add count of naive left-to-right parenthesization on `n` matrices
    (mirrors `left_to_right_chain_ops` in `matrix_chain.zed`). -/
def leftToRightOpsAux (d : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => leftToRightOpsAux d k + d 0 * d (k + 1) * d (k + 2)

def leftToRightOps (d : Nat → Nat) (n : Nat) : Nat :=
  if n ≤ 1 then 0 else leftToRightOpsAux d (n - 1)

theorem leftToRightTree_cost_eq_leftToRightOps (d : Nat → Nat) {n : Nat} (hn : n ≥ 1) :
    treeCost d (leftToRightTree 0 (n - 1)) = leftToRightOps d n := by
  have haux : ∀ k, treeCost d (leftToRightTreeAux 0 k) = leftToRightOpsAux d k := by
    intro k
    induction k with
    | zero => simp [leftToRightTreeAux, treeCost, leftToRightOpsAux]
    | succ m ih =>
      have hl : ValidTree 0 m (leftToRightTreeAux 0 m) := by simpa using leftToRightTreeAux_valid 0 m
      have hr : ValidTree (m + 1) (m + 1) (.leaf (m + 1)) := ValidTree.leaf (m + 1)
      have hc := treeCost_node_valid d hl hr
      simpa [leftToRightTreeAux, leftToRightOpsAux, ih, treeCost] using hc
  by_cases h1 : n = 1
  · subst h1
    simp [leftToRightTree, leftToRightTreeAux, treeCost, leftToRightOps]
  · have hgt : ¬ (n ≤ 1) := by omega
    simp only [leftToRightTree, Nat.sub_zero, leftToRightOps, hgt, ↓reduceIte]
    exact haux (n - 1)

/-- Default fallback matrix for out-of-bounds indexing (never reached on valid chains). -/
def emptyIntMat : IntMat := { rows := 0, cols := 0, data := [] }

/-- Lookup matrix `i` in a chain. -/
def getMat (mats : List IntMat) (i : Nat) : IntMat :=
  mats.getD i emptyIntMat

theorem getMat_eq {mats : List IntMat} {i : Nat} (hi : i < mats.length) :
    getMat mats i = mats[i] := by
  simp [getMat, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

/-- Evaluates a `PTree` over a matrix chain `mats`. -/
def evalTree (mats : List IntMat) : PTree → IntMat
  | .leaf i => getMat mats i
  | .node l r => mulIntMat (evalTree mats l) (evalTree mats r)

/-- Canonical left-to-right evaluation of matrix slice `[i, j]`. -/
def evalLeftToRight (mats : List IntMat) (i j : Nat) : IntMat :=
  evalTree mats (leftToRightTree i j)

/-- Shape and well-formedness preservation for any valid parenthesization tree. -/
theorem evalTree_wf {dims : List Nat} {mats : List IntMat}
    (hc : ChainCompat dims mats) {i j : Nat} {t : PTree}
    (hv : ValidTree i j t) (hj : j < mats.length) :
    (evalTree mats t).WF ∧
    (evalTree mats t).rows = getN dims i ∧
    (evalTree mats t).cols = getN dims (j + 1) := by
  induction hv with
  | leaf a =>
    have ha : a < mats.length := hj
    rw [evalTree, getMat_eq ha]
    exact hc.2.2 a ha
  | node hik hkj hl hr ihl ihr =>
    rename_i a k b l r
    have hk : k < mats.length := Nat.lt_trans hkj hj
    rcases ihl hk with ⟨hwfl, hrl, hcl⟩
    rcases ihr hj with ⟨hwfr, hrr, hcr⟩
    refine ⟨mulIntMat_wf hwfl hwfr, ?_, ?_⟩
    · simp [evalTree, mulIntMat_rows, hrl]
    · simp [evalTree, mulIntMat_cols, hcr]

/-- Splitting lemma for canonical left-to-right evaluation across any interior boundary `k`. -/
theorem evalLeftToRight_split {dims : List Nat} {mats : List IntMat}
    (hc : ChainCompat dims mats) {i k j : Nat}
    (hik : i ≤ k) (hkj : k < j) (hj : j < mats.length) :
    mulIntMat (evalLeftToRight mats i k) (evalLeftToRight mats (k + 1) j) =
    evalLeftToRight mats i j := by
  -- Induction on span = j - (k + 1)
  have hgen : ∀ span, k + 1 + span < mats.length →
      mulIntMat (evalLeftToRight mats i k) (evalLeftToRight mats (k + 1) (k + 1 + span)) =
      evalLeftToRight mats i (k + 1 + span) := by
    intro span
    induction span with
    | zero =>
      intro hlt
      have h1 : leftToRightTree (k + 1) (k + 1) = .leaf (k + 1) := by
        simp [leftToRightTree, leftToRightTreeAux]
      have h2 : leftToRightTree i (k + 1) = .node (leftToRightTree i k) (.leaf (k + 1)) := by
        have hsub : k + 1 - i = (k - i) + 1 := by omega
        have hadd : i + (k - i) + 1 = k + 1 := by omega
        simp [leftToRightTree, hsub, leftToRightTreeAux, hadd]
      simp [evalLeftToRight, h1, h2, evalTree]
    | succ s ih =>
      intro hlt
      have hlt' : k + 1 + s < mats.length := by omega
      have hstep : leftToRightTree (k + 1) (k + 1 + (s + 1)) =
          .node (leftToRightTree (k + 1) (k + 1 + s)) (.leaf (k + 1 + s + 1)) := by
        have hsub : k + 1 + (s + 1) - (k + 1) = s + 1 := by omega
        have hsub2 : k + 1 + s - (k + 1) = s := by omega
        simp [leftToRightTree, hsub, hsub2, leftToRightTreeAux]
      have hstep2 : leftToRightTree i (k + 1 + (s + 1)) =
          .node (leftToRightTree i (k + 1 + s)) (.leaf (k + 1 + s + 1)) := by
        have hsub : k + 1 + (s + 1) - i = (k + 1 + s - i) + 1 := by omega
        have hadd : i + (k + 1 + s - i) + 1 = k + 1 + s + 1 := by omega
        simp [leftToRightTree, hsub, leftToRightTreeAux, hadd]
      simp only [evalLeftToRight, hstep, hstep2]
      change mulIntMat (evalTree mats (leftToRightTree i k))
          (mulIntMat (evalTree mats (leftToRightTree (k + 1) (k + 1 + s))) (evalTree mats (.leaf (k + 1 + s + 1)))) =
        mulIntMat (evalTree mats (leftToRightTree i (k + 1 + s))) (evalTree mats (.leaf (k + 1 + s + 1)))
      have hwfA := evalTree_wf hc (leftToRightTree_valid hik) (by omega)
      have hwfB := evalTree_wf hc (leftToRightTree_valid (i := k + 1) (j := k + 1 + s) (by omega)) hlt'
      have hwfC := evalTree_wf hc (ValidTree.leaf (k + 1 + s + 1)) (by omega)
      have hAB : (evalTree mats (leftToRightTree i k)).cols =
          (evalTree mats (leftToRightTree (k + 1) (k + 1 + s))).rows := by
        rw [hwfA.2.2, hwfB.2.1]
      have hBC : (evalTree mats (leftToRightTree (k + 1) (k + 1 + s))).cols =
          (evalTree mats (.leaf (k + 1 + s + 1))).rows := by
        rw [hwfB.2.2, hwfC.2.1]
      rw [← mulIntMat_assoc hwfA.1 hwfB.1 hwfC.1 hAB hBC]
      have hih := ih hlt'
      simp only [evalLeftToRight] at hih
      rw [hih]
  have hEq : k + 1 + (j - (k + 1)) = j := by omega
  have h := hgen (j - (k + 1)) (by omega)
  simpa [hEq] using h

/-- Fundamental Algebraic Equivalence Theorem:
    ANY valid binary parenthesization `t` of slice `[i, j]` evaluates to the exact same
    `IntMat` as canonical left-to-right evaluation `evalLeftToRight mats i j`. -/
theorem evalTree_eq_evalLeftToRight {dims : List Nat} {mats : List IntMat}
    (hc : ChainCompat dims mats) {i j : Nat} {t : PTree}
    (hv : ValidTree i j t) (hj : j < mats.length) :
    evalTree mats t = evalLeftToRight mats i j := by
  induction hv with
  | leaf a =>
    simp [evalLeftToRight, leftToRightTree, leftToRightTreeAux, evalTree]
  | node hik hkj hl hr ihl ihr =>
    rename_i a k b l r
    have hk : k < mats.length := Nat.lt_trans hkj hj
    simp only [evalTree, ihl hk, ihr hj]
    exact evalLeftToRight_split hc hik hkj hj

/-- Any two valid parenthesizations of the same matrix slice `[i, j]` produce identical matrices. -/
theorem evalTree_unique_of_valid {dims : List Nat} {mats : List IntMat}
    (hc : ChainCompat dims mats) {i j : Nat} {t1 t2 : PTree}
    (hv1 : ValidTree i j t1) (hv2 : ValidTree i j t2) (hj : j < mats.length) :
    evalTree mats t1 = evalTree mats t2 := by
  rw [evalTree_eq_evalLeftToRight hc hv1 hj, evalTree_eq_evalLeftToRight hc hv2 hj]


/-! ============================================================================
    Part 3: Exact Interval DP Recurrence, Optimality & Flat-Table DP Soundness
    ============================================================================ -/

/-- Left-to-right strict-`<` argmin scan over `k ∈ [start, start + count]`.
    Returns `(bestCost, bestK)`. Mirrors the `k_off` loop in `solve_window_dp`. -/
def bestSplit (costFn : Nat → Nat) : Nat → Nat → Nat × Nat
  | start, 0 => (costFn start, start)
  | start, count + 1 =>
    let res := bestSplit costFn start count
    let k := start + count + 1
    let c := costFn k
    if c < res.1 then (c, k) else res

theorem bestSplit_cost_eq (costFn : Nat → Nat) (start count : Nat) :
    (bestSplit costFn start count).1 = costFn (bestSplit costFn start count).2 := by
  induction count with
  | zero => rfl
  | succ c ih =>
    simp only [bestSplit]
    split
    · rfl
    · exact ih

theorem bestSplit_idx_bounds (costFn : Nat → Nat) (start count : Nat) :
    start ≤ (bestSplit costFn start count).2 ∧
    (bestSplit costFn start count).2 ≤ start + count := by
  induction count with
  | zero =>
    simp [bestSplit]
  | succ c ih =>
    simp only [bestSplit]
    split
    · omega
    · omega

theorem bestSplit_le (costFn : Nat → Nat) (start count : Nat) :
    ∀ k, start ≤ k → k ≤ start + count → (bestSplit costFn start count).1 ≤ costFn k := by
  induction count with
  | zero =>
    intro k h1 h2
    have hk : k = start := by omega
    subst hk
    simp [bestSplit]
  | succ c ih =>
    intro k h1 h2
    simp only [bestSplit]
    by_cases hlast : k = start + c + 1
    · subst hlast
      split <;> omega
    · have hk' : k ≤ start + c := by omega
      have hprev := ih k h1 hk'
      split <;> omega

theorem bestSplit_congr {f g : Nat → Nat} {start count : Nat}
    (h : ∀ k, start ≤ k → k ≤ start + count → f k = g k) :
    bestSplit f start count = bestSplit g start count := by
  induction count with
  | zero =>
    simp [bestSplit, h start (Nat.le_refl _) (Nat.le_refl _)]
  | succ c ih =>
    have hprev : bestSplit f start c = bestSplit g start c :=
      ih (fun k h1 h2 => h k h1 (by omega))
    have hlast : f (start + c + 1) = g (start + c + 1) :=
      h (start + c + 1) (by omega) (by omega)
    simp [bestSplit, hprev, hlast]

/-- Exact mathematical interval DP recurrence `m[i, j]` for matrix-chain multiplication. -/
def optCost (d : Nat → Nat) (i j : Nat) : Nat :=
  if h : i < j then
    (bestSplit (fun k =>
      if _hk : i ≤ k ∧ k < j then
        optCost d i k + optCost d (k + 1) j + d i * d (k + 1) * d (j + 1)
      else 0) i (j - i - 1)).1
  else 0
termination_by j - i
decreasing_by all_goals omega

theorem optCost_eq_zero_of_ge (d : Nat → Nat) {i j : Nat} (h : j ≤ i) :
    optCost d i j = 0 := by
  rw [optCost]
  have hnot : ¬ (i < j) := by omega
  simp [hnot]

@[simp]
theorem optCost_diag (d : Nat → Nat) (i : Nat) : optCost d i i = 0 :=
  optCost_eq_zero_of_ge d (Nat.le_refl i)

/-- Unfolded Bellman form of `optCost` for `i < j`. -/
theorem optCost_eq_bestSplit (d : Nat → Nat) {i j : Nat} (h : i < j) :
    optCost d i j =
    (bestSplit (fun k =>
      optCost d i k + optCost d (k + 1) j + d i * d (k + 1) * d (j + 1)) i (j - i - 1)).1 := by
  have hunf : optCost d i j =
      if h' : i < j then
        (bestSplit (fun k =>
          if _hk : i ≤ k ∧ k < j then
            optCost d i k + optCost d (k + 1) j + d i * d (k + 1) * d (j + 1)
          else 0) i (j - i - 1)).1
      else 0 := by
    rw [optCost]
  rw [hunf]
  simp only [h, ↓reduceDIte]
  congr 1
  apply bestSplit_congr
  intro k h1 h2
  have hk : i ≤ k ∧ k < j := by omega
  simp [hk]

/-- Optimal split point `k ∈ [i, j - 1]` achieving `optCost d i j` (with leftmost tie-break). -/
def optSplit (d : Nat → Nat) (i j : Nat) : Nat :=
  if i < j then
    (bestSplit (fun k =>
      optCost d i k + optCost d (k + 1) j + d i * d (k + 1) * d (j + 1)) i (j - i - 1)).2
  else i

theorem optSplit_bounds (d : Nat → Nat) {i j : Nat} (h : i < j) :
    i ≤ optSplit d i j ∧ optSplit d i j < j := by
  simp only [optSplit, h, ↓reduceIte]
  have hb := bestSplit_idx_bounds
    (fun k => optCost d i k + optCost d (k + 1) j + d i * d (k + 1) * d (j + 1))
    i (j - i - 1)
  omega

/-- Bellman inequality: `optCost d i j` is at most the cost of any valid split `k ∈ [i, j - 1]`. -/
theorem optCost_le_split (d : Nat → Nat) {i k j : Nat} (hik : i ≤ k) (hkj : k < j) :
    optCost d i j ≤ optCost d i k + optCost d (k + 1) j + d i * d (k + 1) * d (j + 1) := by
  have hij : i < j := Nat.lt_of_le_of_lt hik hkj
  rw [optCost_eq_bestSplit d hij]
  exact bestSplit_le _ i (j - i - 1) k hik (by omega)

/-- Bellman realization: `optSplit d i j` achieves `optCost d i j` exactly. -/
theorem optCost_eq_optSplit (d : Nat → Nat) {i j : Nat} (h : i < j) :
    optCost d i j =
    optCost d i (optSplit d i j) + optCost d (optSplit d i j + 1) j +
    d i * d (optSplit d i j + 1) * d (j + 1) := by
  rw [optCost_eq_bestSplit d h]
  have hs : optSplit d i j =
      (bestSplit (fun k =>
        optCost d i k + optCost d (k + 1) j + d i * d (k + 1) * d (j + 1)) i (j - i - 1)).2 := by
    simp [optSplit, h]
  rw [hs]
  exact bestSplit_cost_eq _ i (j - i - 1)

/-- Reconstructs the optimal parenthesization tree for `[i, j]` from `optSplit`. -/
def optTree (d : Nat → Nat) (i j : Nat) : PTree :=
  if h : i < j then
    let k := optSplit d i j
    .node (optTree d i k) (optTree d (k + 1) j)
  else
    .leaf i
termination_by j - i
decreasing_by
  · have := (optSplit_bounds d h).2; omega
  · have := (optSplit_bounds d h).1; omega

theorem optTree_valid (d : Nat → Nat) : ∀ {i j : Nat}, i ≤ j → ValidTree i j (optTree d i j) := by
  intro i j hij
  induction hspan : j - i using Nat.strongRecOn generalizing i j with
  | ind span ih =>
    rw [optTree]
    by_cases hlt : i < j
    · simp only [hlt, ↓reduceDIte]
      have hb := optSplit_bounds d hlt
      have hl : ValidTree i (optSplit d i j) (optTree d i (optSplit d i j)) :=
        ih (optSplit d i j - i) (by omega) hb.1 rfl
      have hr : ValidTree (optSplit d i j + 1) j (optTree d (optSplit d i j + 1) j) :=
        ih (j - (optSplit d i j + 1)) (by omega) (by omega) rfl
      exact ValidTree.node hb.1 hb.2 hl hr
    · simp only [hlt, ↓reduceDIte]
      have heq : i = j := by omega
      subst heq
      exact ValidTree.leaf i

theorem optTree_cost_eq_optCost (d : Nat → Nat) :
    ∀ {i j : Nat}, i ≤ j → treeCost d (optTree d i j) = optCost d i j := by
  intro i j hij
  induction hspan : j - i using Nat.strongRecOn generalizing i j with
  | ind span ih =>
    rw [optTree]
    by_cases hlt : i < j
    · simp only [hlt, ↓reduceDIte]
      have hb := optSplit_bounds d hlt
      have hl := optTree_valid d hb.1
      have hr := optTree_valid d (i := optSplit d i j + 1) (j := j) (by omega)
      rw [treeCost_node_valid d hl hr]
      have ihl := ih (optSplit d i j - i) (by omega) hb.1 rfl
      have ihr := ih (j - (optSplit d i j + 1)) (by omega) (by omega) rfl
      rw [ihl, ihr, ← optCost_eq_optSplit d hlt]
    · simp only [hlt, ↓reduceDIte]
      have heq : i = j := by omega
      subst heq
      simp [treeCost]

/-- Global Within-Window Optimality Theorem:
    `optCost d i j` is a lower bound on the scalar multiply-add cost of EVERY valid
    binary parenthesization `t` of slice `[i, j]`. -/
theorem optCost_le_any_validTree (d : Nat → Nat) {i j : Nat} {t : PTree}
    (hv : ValidTree i j t) : optCost d i j ≤ treeCost d t := by
  induction hv with
  | leaf a =>
    simp [treeCost]
  | @node a k b l r hik hkj hl hr ihl ihr =>
    rw [treeCost_node_valid d hl hr]
    have hstep := optCost_le_split d hik hkj
    omega

/-- The reconstructed tree `optTree d i j` achieves the exact minimum cost over all
    valid parenthesizations of `[i, j]`. -/
theorem optTree_optimal (d : Nat → Nat) {i j : Nat} {t : PTree}
    (hv : ValidTree i j t) :
    treeCost d (optTree d i j) ≤ treeCost d t := by
  rw [optTree_cost_eq_optCost d hv.le]
  exact optCost_le_any_validTree d hv

/-- Dominance over left-to-right parenthesization: `optCost` never exceeds `leftToRightOps`. -/
theorem optCost_le_leftToRightOps (d : Nat → Nat) {n : Nat} (hn : n ≥ 1) :
    optCost d 0 (n - 1) ≤ leftToRightOps d n := by
  rw [← leftToRightTree_cost_eq_leftToRightOps d hn]
  exact optCost_le_any_validTree d (leftToRightTree_valid (Nat.zero_le _))

/-- Dimension-extensionality for `optCost`: depends only on `d` on `[i, j + 1]`. -/
theorem optCost_congr {d1 d2 : Nat → Nat} :
    ∀ {i j : Nat}, (∀ t, i ≤ t → t ≤ j + 1 → d1 t = d2 t) →
    optCost d1 i j = optCost d2 i j := by
  intro i j hcongr
  induction hspan : j - i using Nat.strongRecOn generalizing i j with
  | ind span ih =>
    by_cases hlt : i < j
    · rw [optCost_eq_bestSplit d1 hlt, optCost_eq_bestSplit d2 hlt]
      congr 1
      apply bestSplit_congr
      intro k h1 h2
      have hL := ih (k - i) (by omega) (fun t ht1 ht2 => hcongr t ht1 (by omega)) rfl
      have hR := ih (j - (k + 1)) (by omega) (fun t ht1 ht2 => hcongr t (by omega) ht2) rfl
      have hd1 := hcongr i (Nat.le_refl _) (by omega)
      have hd2 := hcongr (k + 1) (by omega) (by omega)
      have hd3 := hcongr (j + 1) (by omega) (Nat.le_refl _)
      rw [hL, hR, hd1, hd2, hd3]
    · rw [optCost_eq_zero_of_ge d1 (by omega), optCost_eq_zero_of_ge d2 (by omega)]

theorem optSplit_congr {d1 d2 : Nat → Nat} {i j : Nat}
    (hcongr : ∀ t, i ≤ t → t ≤ j + 1 → d1 t = d2 t) :
    optSplit d1 i j = optSplit d2 i j := by
  by_cases hlt : i < j
  · simp only [optSplit, hlt, ↓reduceIte]
    congr 1
    apply bestSplit_congr
    intro k h1 h2
    have hL := optCost_congr (d1 := d1) (d2 := d2) (i := i) (j := k)
      (fun t ht1 ht2 => hcongr t ht1 (by omega))
    have hR := optCost_congr (d1 := d1) (d2 := d2) (i := k + 1) (j := j)
      (fun t ht1 ht2 => hcongr t (by omega) ht2)
    have hd1 := hcongr i (Nat.le_refl _) (by omega)
    have hd2 := hcongr (k + 1) (by omega) (by omega)
    have hd3 := hcongr (j + 1) (by omega) (Nat.le_refl _)
    rw [hL, hR, hd1, hd2, hd3]
  · simp [optSplit, hlt]

/-! ### Exact Bottom-Up Flat-Array DP (`solve_window_dp`) & Loop-Invariant Soundness -/

/-- Flat-array DP result mirroring `{ cost: [int], split: [int], m: int }` in `matrix_chain.zed`. -/
structure DPTable where
  cost : List Nat
  split : List Nat
  m : Nat
  deriving DecidableEq, Repr

/-- Safe `Nat` list update mirroring `set_i` in `matrix_chain.zed`. -/
def setN (xs : List Nat) (idx val : Nat) : List Nat :=
  xs.set idx val

theorem setN_length (xs : List Nat) (idx val : Nat) :
    (setN xs idx val).length = xs.length := by
  simp [setN]

theorem getN_setN_eq {xs : List Nat} {idx val : Nat} (h : idx < xs.length) :
    getN (setN xs idx val) idx = val := by
  simp [getN, setN, List.getD_eq_getElem?_getD, List.getElem?_set_self h]

theorem getN_setN_ne {xs : List Nat} {idx idx' val : Nat} (hne : idx ≠ idx') :
    getN (setN xs idx val) idx' = getN xs idx' := by
  simp [getN, setN, List.getD_eq_getElem?_getD, List.getElem?_set_ne hne]

/-- Inner `k`-loop mirroring lines 103–113 of `matrix_chain.zed`. -/
def dpLoopK (cost d : List Nat) (m i j : Nat) : Nat → Nat → Nat → Nat → Nat × Nat
  | _, 0, bestCost, bestK => (bestCost, bestK)
  | k, remaining + 1, bestCost, bestK =>
    let q := getN cost (i * m + k) + getN cost ((k + 1) * m + j) +
             getN d i * getN d (k + 1) * getN d (j + 1)
    let (bc', bk') := if q < bestCost then (q, k) else (bestCost, bestK)
    dpLoopK cost d m i j (k + 1) remaining bc' bk'

/-- Middle `i`-loop mirroring lines 96–117 of `matrix_chain.zed`. -/
def dpLoopI (d : List Nat) (m span bigCost : Nat) :
    Nat → Nat → List Nat → List Nat → List Nat × List Nat
  | _, 0, cost, split => (cost, split)
  | i, remaining + 1, cost, split =>
    let j := i + span - 1
    let (bc, bk) := dpLoopK cost d m i j i (j - i) bigCost i
    let idx := i * m + j
    let cost' := setN cost idx bc
    let split' := setN split idx bk
    dpLoopI d m span bigCost (i + 1) remaining cost' split'

/-- Outer `span`-loop mirroring lines 91–120 of `matrix_chain.zed`. -/
def dpLoopSpan (d : List Nat) (m bigCost : Nat) :
    Nat → Nat → List Nat → List Nat → List Nat × List Nat
  | _, 0, cost, split => (cost, split)
  | span, remaining + 1, cost, split =>
    let (cost', split') := dpLoopI d m span bigCost 0 (m + 1 - span) cost split
    dpLoopSpan d m bigCost (span + 1) remaining cost' split'

/-- Bottom-up `O(m^3)` flat-array DP solver parameterized by sentinel `bigCost`. -/
def solveWindowDPWithBig (d : List Nat) (bigCost : Nat) : DPTable :=
  let m := d.length - 1
  let sz := m * m
  let initCost := List.replicate sz 0
  let initSplit := List.replicate sz 0
  let (cost, split) := dpLoopSpan d m bigCost 2 (m - 1) initCost initSplit
  { cost := cost, split := split, m := m }

/-- Production `solve_window_dp` using `BIG_COST = 4611686018427387903`. -/
def solveWindowDP (d : List Nat) : DPTable :=
  solveWindowDPWithBig d BIG_COST

/-- Auxiliary fold-equivalence relating `dpLoopK` to `bestSplit` when `bestCost` is
    initialized strictly above the optimum (the `bigCost` sentinel invariant). -/
theorem dpLoopK_eq_bestSplit_aux (cost d : List Nat) (m i j : Nat)
    (f : Nat → Nat)
    (hf : ∀ k, i ≤ k → k < j →
      getN cost (i * m + k) + getN cost ((k + 1) * m + j) +
      getN d i * getN d (k + 1) * getN d (j + 1) = f k) :
    ∀ remaining k bc bk,
      i ≤ k → k + remaining ≤ j →
      dpLoopK cost d m i j k remaining bc bk =
      (if remaining = 0 then (bc, bk)
       else
         let res := bestSplit f k (remaining - 1)
         if res.1 < bc then res else (bc, bk)) := by
  intro remaining
  induction remaining with
  | zero =>
    intro k bc bk _ _
    simp [dpLoopK]
  | succ rem ih =>
    intro k bc bk hk hbound
    simp only [dpLoopK]
    have hfk : getN cost (i * m + k) + getN cost ((k + 1) * m + j) +
        getN d i * getN d (k + 1) * getN d (j + 1) = f k :=
      hf k hk (by omega)
    rw [hfk]
    cases rem with
    | zero =>
      simp [dpLoopK, bestSplit]
    | succ r =>
      have hih := ih (k + 1)
        (if f k < bc then (f k, k) else (bc, bk)).1
        (if f k < bc then (f k, k) else (bc, bk)).2
        (by omega) (by omega)
      rw [hih]
      simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel]
      have hshift : ∀ t,
          (if (bestSplit f (k + 1) t).1 < f k then bestSplit f (k + 1) t else (f k, k)) =
          bestSplit f k (t + 1) := by
        intro t
        induction t with
        | zero =>
          simp only [bestSplit, Nat.add_zero]
          rfl
        | succ u ihu =>
          have hidx : k + 1 + u + 1 = k + (u + 1) + 1 := by omega
          have hstepL : bestSplit f (k + 1) (u + 1) =
              if f (k + (u + 1) + 1) < (bestSplit f (k + 1) u).1 then
                (f (k + (u + 1) + 1), k + (u + 1) + 1)
              else bestSplit f (k + 1) u := by
            simp only [bestSplit, hidx]
          have hstepR : bestSplit f k (u + 1 + 1) =
              if f (k + (u + 1) + 1) < (bestSplit f k (u + 1)).1 then
                (f (k + (u + 1) + 1), k + (u + 1) + 1)
              else bestSplit f k (u + 1) := rfl
          rw [hstepL, hstepR, ← ihu]
          by_cases h1 : f (k + (u + 1) + 1) < (bestSplit f (k + 1) u).1
          · by_cases h2 : (bestSplit f (k + 1) u).1 < f k
            · have h3 : f (k + (u + 1) + 1) < f k := by omega
              simp [h1, h2, h3]
            · by_cases h3 : f (k + (u + 1) + 1) < f k
              · simp [h1, h2, h3]
              · simp [h1, h2, h3]
          · by_cases h2 : (bestSplit f (k + 1) u).1 < f k
            · simp [h1, h2]
            · by_cases h3 : f (k + (u + 1) + 1) < f k
              · omega
              · simp [h1, h2, h3]
      have hs := hshift r
      rw [← hs]
      by_cases hfkbc : f k < bc
      · by_cases hres : (bestSplit f (k + 1) r).1 < f k
        · have hlt : (bestSplit f (k + 1) r).1 < bc := by omega
          simp [hfkbc, hres, hlt]
        · simp [hfkbc, hres]
      · by_cases hres : (bestSplit f (k + 1) r).1 < bc
        · have hlt : (bestSplit f (k + 1) r).1 < f k := by omega
          simp [hfkbc, hres, hlt]
        · by_cases hres2 : (bestSplit f (k + 1) r).1 < f k
          · simp [hfkbc, hres, hres2]
          · simp [hfkbc, hres, hres2]

/-- Exact equivalence of `dpLoopK` with `bestSplit` under the `bigCost` sentinel guard. -/
theorem dpLoopK_eq_bestSplit (cost d : List Nat) (m i j bigCost : Nat)
    (hij : i < j)
    (f : Nat → Nat)
    (hf : ∀ k, i ≤ k → k < j →
      getN cost (i * m + k) + getN cost ((k + 1) * m + j) +
      getN d i * getN d (k + 1) * getN d (j + 1) = f k)
    (hbig : (bestSplit f i (j - i - 1)).1 < bigCost) :
    dpLoopK cost d m i j i (j - i) bigCost i = bestSplit f i (j - i - 1) := by
  have h := dpLoopK_eq_bestSplit_aux cost d m i j f hf (j - i) i bigCost i
    (Nat.le_refl i) (by omega)
  have hne : j - i ≠ 0 := by omega
  simp [hne, hbig] at h
  exact h

/-- Loop invariant for the flat DP tables `(cost, split)` after completing all spans `< span`. -/
def DPTableInv (d : List Nat) (m maxSpan : Nat) (cost split : List Nat) : Prop :=
  cost.length = m * m ∧
  split.length = m * m ∧
  (∀ i j, i ≤ j → j < m → j - i + 1 ≤ maxSpan →
    getN cost (i * m + j) = optCost (getN d) i j) ∧
  (∀ i j, i < j → j < m → j - i + 1 ≤ maxSpan →
    getN split (i * m + j) = optSplit (getN d) i j)

theorem dpLoopI_preserves_inv (d : List Nat) (m span bigCost : Nat)
    (hspan : 2 ≤ span) (hspanLe : span ≤ m)
    (hbig : ∀ i j, i < j → j < m → optCost (getN d) i j < bigCost) :
    ∀ remaining start cost split,
      start + remaining = m + 1 - span →
      cost.length = m * m →
      split.length = m * m →
      (∀ i j, i ≤ j → j < m → j - i + 1 < span →
        getN cost (i * m + j) = optCost (getN d) i j) →
      (∀ i j, i < j → j < m → j - i + 1 < span →
        getN split (i * m + j) = optSplit (getN d) i j) →
      (∀ i, i < start →
        getN cost (i * m + (i + span - 1)) = optCost (getN d) i (i + span - 1) ∧
        getN split (i * m + (i + span - 1)) = optSplit (getN d) i (i + span - 1)) →
      let res := dpLoopI d m span bigCost start remaining cost split
      DPTableInv d m span res.1 res.2 := by
  intro remaining
  induction remaining with
  | zero =>
    intro start cost split hsum hcl hsl hcostLt hsplitLt hdone
    simp only [dpLoopI]
    refine ⟨hcl, hsl, ?_, ?_⟩
    · intro i j hij hj hle
      by_cases heq : j - i + 1 = span
      · have hjEq : j = i + span - 1 := by omega
        have hiLt : i < start := by omega
        subst hjEq
        exact (hdone i hiLt).1
      · exact hcostLt i j hij hj (by omega)
    · intro i j hij hj hle
      by_cases heq : j - i + 1 = span
      · have hjEq : j = i + span - 1 := by omega
        have hiLt : i < start := by omega
        subst hjEq
        exact (hdone i hiLt).2
      · exact hsplitLt i j hij hj (by omega)
  | succ rem ih =>
    intro start cost split hsum hcl hsl hcostLt hsplitLt hdone
    simp only [dpLoopI]
    let j := start + span - 1
    have hij : start < j := by omega
    have hjLt : j < m := by omega
    have hidxLt : start * m + j < m * m := rowMajor_lt (by omega) hjLt
    let f : Nat → Nat := fun k =>
      optCost (getN d) start k + optCost (getN d) (k + 1) j +
      getN d start * getN d (k + 1) * getN d (j + 1)
    have hf : ∀ k, start ≤ k → k < j →
        getN cost (start * m + k) + getN cost ((k + 1) * m + j) +
        getN d start * getN d (k + 1) * getN d (j + 1) = f k := by
      intro k hk1 hk2
      have h1 := hcostLt start k hk1 (by omega) (by omega)
      have h2 := hcostLt (k + 1) j (by omega) hjLt (by omega)
      simp only [f, h1, h2]
    have hbigBest : (bestSplit f start (j - start - 1)).1 < bigCost := by
      rw [← optCost_eq_bestSplit (getN d) hij]
      exact hbig start j hij hjLt
    have hloopK := dpLoopK_eq_bestSplit cost d m start j bigCost hij f hf hbigBest
    rw [hloopK]
    have hbc : (bestSplit f start (j - start - 1)).1 = optCost (getN d) start j :=
      (optCost_eq_bestSplit (getN d) hij).symm
    have hbk : (bestSplit f start (j - start - 1)).2 = optSplit (getN d) start j := by
      simp [optSplit, hij, f]
    apply ih (start + 1)
    · omega
    · rw [setN_length, hcl]
    · rw [setN_length, hsl]
    · intro i' j' hi'j' hj' hlt'
      have hne : start * m + j ≠ i' * m + j' := by
        intro heq
        have hd1 := rowMajor_div (r := start) (c := j) (n := m) hjLt
        have hd2 := rowMajor_div (r := i') (c := j') (n := m) hj'
        have hm1 := rowMajor_mod (r := start) (c := j) (n := m) hjLt
        have hm2 := rowMajor_mod (r := i') (c := j') (n := m) hj'
        rw [heq] at hd1 hm1
        omega
      rw [getN_setN_ne hne]
      exact hcostLt i' j' hi'j' hj' hlt'
    · intro i' j' hi'j' hj' hlt'
      have hne : start * m + j ≠ i' * m + j' := by
        intro heq
        have hd1 := rowMajor_div (r := start) (c := j) (n := m) hjLt
        have hd2 := rowMajor_div (r := i') (c := j') (n := m) hj'
        have hm1 := rowMajor_mod (r := start) (c := j) (n := m) hjLt
        have hm2 := rowMajor_mod (r := i') (c := j') (n := m) hj'
        rw [heq] at hd1 hm1
        omega
      rw [getN_setN_ne hne]
      exact hsplitLt i' j' hi'j' hj' hlt'
    · intro i' hi'
      by_cases heq : i' = start
      · subst heq
        constructor
        · rw [getN_setN_eq (by omega), hbc]
        · rw [getN_setN_eq (by omega), hbk]
      · have hne : start * m + j ≠ i' * m + (i' + span - 1) := by
          intro heq'
          have hj'Lt : i' + span - 1 < m := by omega
          have hd1 := rowMajor_div (r := start) (c := j) (n := m) hjLt
          have hd2 := rowMajor_div (r := i') (c := i' + span - 1) (n := m) hj'Lt
          rw [heq'] at hd1
          omega
        rw [getN_setN_ne hne, getN_setN_ne hne]
        exact hdone i' (by omega)

theorem dpLoopSpan_preserves_inv (d : List Nat) (m bigCost : Nat)
    (hbig : ∀ i j, i < j → j < m → optCost (getN d) i j < bigCost) :
    ∀ remaining span cost split,
      2 ≤ span → span + remaining = m + 1 →
      DPTableInv d m (span - 1) cost split →
      let res := dpLoopSpan d m bigCost span remaining cost split
      DPTableInv d m m res.1 res.2 := by
  intro remaining
  induction remaining with
  | zero =>
    intro span cost split hspan hsum hinv
    simp only [dpLoopSpan]
    have heq : span - 1 = m := by omega
    rwa [heq] at hinv
  | succ rem ih =>
    intro span cost split hspan hsum hinv
    simp only [dpLoopSpan]
    have hstep := dpLoopI_preserves_inv d m span bigCost hspan (by omega) hbig
      (m + 1 - span) 0 cost split (by omega) hinv.1 hinv.2.1
      (fun i j hij hj hlt => hinv.2.2.1 i j hij hj (by omega))
      (fun i j hij hj hlt => hinv.2.2.2 i j hij hj (by omega))
      (fun i hi => by omega)
    have hstep' : DPTableInv d m ((span + 1) - 1)
        (dpLoopI d m span bigCost 0 (m + 1 - span) cost split).1
        (dpLoopI d m span bigCost 0 (m + 1 - span) cost split).2 := by
      simpa using hstep
    exact ih (span + 1) _ _ (by omega) (by omega) hstep'

/-- Exact Bottom-Up Flat-Array DP Soundness Theorem:
    Whenever `d` has length `m + 1` (`m ≥ 1`) and `bigCost` strictly dominates every
    subproblem's `optCost`, `solveWindowDPWithBig d bigCost` computes the EXACT
    `optCost` and `optSplit` for every subrange `[i, j]` (`0 ≤ i ≤ j < m`). -/
theorem solveWindowDPWithBig_correct (d : List Nat) (bigCost : Nat)
    (hm : d.length ≥ 2)
    (hbig : ∀ i j, i < j → j < d.length - 1 → optCost (getN d) i j < bigCost) :
    let tbl := solveWindowDPWithBig d bigCost
    tbl.m = d.length - 1 ∧
    DPTableInv d (d.length - 1) (d.length - 1) tbl.cost tbl.split := by
  simp only [solveWindowDPWithBig]
  let m := d.length - 1
  have hm1 : m ≥ 1 := by omega
  have hinit : DPTableInv d m 1 (List.replicate (m * m) 0) (List.replicate (m * m) 0) := by
    refine ⟨by simp, by simp, ?_, ?_⟩
    · intro i j hij hj hle
      have heq : i = j := by omega
      subst heq
      have hlt : i * m + i < m * m := rowMajor_lt hj hj
      simp [getN, List.getD_eq_getElem?_getD, hlt]
    · intro i j hij _ hle
      omega
  have hres := dpLoopSpan_preserves_inv d m bigCost hbig (m - 1) 2
    (List.replicate (m * m) 0) (List.replicate (m * m) 0)
    (by omega) (by omega) (by simpa using hinit)
  exact ⟨trivial, hres⟩


/-! ============================================================================
    Part 4: Flat Arena `ChainNode` / `ChainPlan` Representation & `buildWindowTree`
    ============================================================================ -/

/-- A node in the flat binary parenthesization arena mirroring `struct ChainNode`
    in `zed/lib/math/matrix_chain.zed`. -/
structure ChainNode where
  isLeaf : Bool
  matIdx : Nat
  left : Nat
  right : Nat
  rows : Nat
  mid : Nat
  cols : Nat
  ops : Nat
  deriving DecidableEq, Repr

/-- Complete matrix-chain parenthesization plan mirroring `struct ChainPlan`
    in `zed/lib/math/matrix_chain.zed`. -/
structure ChainPlan where
  nodes : List ChainNode
  root : Nat
  totalOps : Nat
  leftToRightOps : Nat
  windowLimit : Nat
  chunkCount : Nat
  deriving DecidableEq, Repr

/-- Default fallback node mirroring `get_node` out-of-bounds sentinel. -/
def defaultChainNode : ChainNode :=
  { isLeaf := true, matIdx := 0, left := 0, right := 0, rows := 0, mid := 0, cols := 0, ops := 0 }

/-- Safe arena node lookup mirroring `get_node` in `matrix_chain.zed`. -/
def getNode (nodes : List ChainNode) (i : Nat) : ChainNode :=
  nodes.getD i defaultChainNode

theorem getN_mkList (n : Nat) (f : Nat → Nat) (i : Nat) (hi : i < n) :
    getN (mkList n f) i = f i :=
  mkList_getD n f 0 i hi

theorem getNode_mkList (n : Nat) (f : Nat → ChainNode) (i : Nat) (hi : i < n) :
    getNode (mkList n f) i = f i :=
  mkList_getD n f defaultChainNode i hi

/-- Append-only arena extension relation: `a2` preserves every existing node of `a1`. -/
def ArenaExtends (a1 a2 : List ChainNode) : Prop :=
  a1.length ≤ a2.length ∧ ∀ i, i < a1.length → getNode a2 i = getNode a1 i

theorem ArenaExtends.refl (a : List ChainNode) : ArenaExtends a a :=
  ⟨Nat.le_refl _, fun _ _ => rfl⟩

theorem ArenaExtends.trans {a1 a2 a3 : List ChainNode}
    (h12 : ArenaExtends a1 a2) (h23 : ArenaExtends a2 a3) : ArenaExtends a1 a3 :=
  ⟨Nat.le_trans h12.1 h23.1, fun i hi => by
    rw [h23.2 i (Nat.lt_of_lt_of_le hi h12.1), h12.2 i hi]⟩

theorem ArenaExtends.push (a : List ChainNode) (nd : ChainNode) :
    ArenaExtends a (a ++ [nd]) := by
  refine ⟨by simp, fun i hi => ?_⟩
  simp [getNode, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem getNode_push_last (a : List ChainNode) (nd : ChainNode) :
    getNode (a ++ [nd]) a.length = nd := by
  simp [getNode, List.getD_eq_getElem?_getD]

/-- Arena well-formedness: every node at index `idx < nodes.length` is either a valid
    leaf referencing `dims[matIdx] x dims[matIdx + 1]` with `ops = 0`, or an acyclic
    internal node with `left < idx`, `right < idx`, matching inner dimension `mid`,
    outer dimensions `(rows, cols)`, and `ops = rows * mid * cols`. -/
def ArenaWF (dims : List Nat) (nodes : List ChainNode) : Prop :=
  ∀ idx, idx < nodes.length →
    let nd := getNode nodes idx
    if nd.isLeaf then
      nd.matIdx + 1 < dims.length ∧
      nd.rows = getN dims nd.matIdx ∧
      nd.cols = getN dims (nd.matIdx + 1) ∧
      nd.ops = 0
    else
      nd.left < idx ∧
      nd.right < idx ∧
      (getNode nodes nd.left).cols = nd.mid ∧
      (getNode nodes nd.right).rows = nd.mid ∧
      nd.rows = (getNode nodes nd.left).rows ∧
      nd.cols = (getNode nodes nd.right).cols ∧
      nd.ops = nd.rows * nd.mid * nd.cols

/-- Total evaluation of an arena node on a matrix chain, terminating by strict index decrease
    (mirrors `eval_i64_node` in `matrix_chain.zed`). -/
def evalNode (nodes : List ChainNode) (idx : Nat) (mats : List IntMat) : IntMat :=
  let nd := getNode nodes idx
  if nd.isLeaf then
    getMat mats nd.matIdx
  else if _h : nd.left < idx ∧ nd.right < idx then
    mulIntMat (evalNode nodes nd.left mats) (evalNode nodes nd.right mats)
  else
    emptyIntMat
termination_by idx
decreasing_by
  · exact _h.1
  · exact _h.2

/-- Extracts the inductive binary parenthesization tree `PTree` rooted at arena index `idx`. -/
def nodeTree (nodes : List ChainNode) (idx : Nat) : PTree :=
  let nd := getNode nodes idx
  if nd.isLeaf then
    .leaf nd.matIdx
  else if _h : nd.left < idx ∧ nd.right < idx then
    .node (nodeTree nodes nd.left) (nodeTree nodes nd.right)
  else
    .leaf nd.matIdx
termination_by idx
decreasing_by
  · exact _h.1
  · exact _h.2

/-- Exact total scalar multiply-add count across all nodes reachable from arena index `idx`. -/
def nodeTotalOps (nodes : List ChainNode) (idx : Nat) : Nat :=
  let nd := getNode nodes idx
  if nd.isLeaf then
    0
  else if _h : nd.left < idx ∧ nd.right < idx then
    nodeTotalOps nodes nd.left + nodeTotalOps nodes nd.right + nd.ops
  else
    0
termination_by idx
decreasing_by
  · exact _h.1
  · exact _h.2

theorem evalNode_unfold (nodes : List ChainNode) (idx : Nat) (mats : List IntMat) :
    evalNode nodes idx mats =
      let nd := getNode nodes idx
      if nd.isLeaf then
        getMat mats nd.matIdx
      else if nd.left < idx ∧ nd.right < idx then
        mulIntMat (evalNode nodes nd.left mats) (evalNode nodes nd.right mats)
      else
        emptyIntMat := by
  rw [evalNode]; rfl

theorem nodeTree_unfold (nodes : List ChainNode) (idx : Nat) :
    nodeTree nodes idx =
      let nd := getNode nodes idx
      if nd.isLeaf then
        .leaf nd.matIdx
      else if nd.left < idx ∧ nd.right < idx then
        .node (nodeTree nodes nd.left) (nodeTree nodes nd.right)
      else
        .leaf nd.matIdx := by
  rw [nodeTree]; rfl

theorem nodeTotalOps_unfold (nodes : List ChainNode) (idx : Nat) :
    nodeTotalOps nodes idx =
      let nd := getNode nodes idx
      if nd.isLeaf then
        0
      else if nd.left < idx ∧ nd.right < idx then
        nodeTotalOps nodes nd.left + nodeTotalOps nodes nd.right + nd.ops
      else
        0 := by
  rw [nodeTotalOps]; rfl

theorem evalNode_extends {a1 a2 : List ChainNode} (hext : ArenaExtends a1 a2)
    (mats : List IntMat) :
    ∀ idx, idx < a1.length → evalNode a2 idx mats = evalNode a1 idx mats := by
  intro idx
  induction idx using Nat.strongRecOn with
  | ind idx ih =>
    intro hlt
    rw [evalNode_unfold a2 idx mats, evalNode_unfold a1 idx mats]
    have hnd : getNode a2 idx = getNode a1 idx := hext.2 idx hlt
    simp only [hnd]
    by_cases hleaf : (getNode a1 idx).isLeaf = true
    · simp [hleaf]
    · simp only [hleaf, Bool.false_eq_true, ↓reduceIte]
      by_cases hord : (getNode a1 idx).left < idx ∧ (getNode a1 idx).right < idx
      · simp only [hord, and_self, ↓reduceIte]
        rw [ih _ hord.1 (Nat.lt_trans hord.1 hlt), ih _ hord.2 (Nat.lt_trans hord.2 hlt)]
      · simp only [hord, ↓reduceIte]

theorem nodeTree_extends {a1 a2 : List ChainNode} (hext : ArenaExtends a1 a2) :
    ∀ idx, idx < a1.length → nodeTree a2 idx = nodeTree a1 idx := by
  intro idx
  induction idx using Nat.strongRecOn with
  | ind idx ih =>
    intro hlt
    rw [nodeTree_unfold a2 idx, nodeTree_unfold a1 idx]
    have hnd : getNode a2 idx = getNode a1 idx := hext.2 idx hlt
    simp only [hnd]
    by_cases hleaf : (getNode a1 idx).isLeaf = true
    · simp [hleaf]
    · simp only [hleaf, Bool.false_eq_true, ↓reduceIte]
      by_cases hord : (getNode a1 idx).left < idx ∧ (getNode a1 idx).right < idx
      · simp only [hord, and_self, ↓reduceIte]
        rw [ih _ hord.1 (Nat.lt_trans hord.1 hlt), ih _ hord.2 (Nat.lt_trans hord.2 hlt)]
      · simp only [hord, ↓reduceIte]

theorem nodeTotalOps_extends {a1 a2 : List ChainNode} (hext : ArenaExtends a1 a2) :
    ∀ idx, idx < a1.length → nodeTotalOps a2 idx = nodeTotalOps a1 idx := by
  intro idx
  induction idx using Nat.strongRecOn with
  | ind idx ih =>
    intro hlt
    rw [nodeTotalOps_unfold a2 idx, nodeTotalOps_unfold a1 idx]
    have hnd : getNode a2 idx = getNode a1 idx := hext.2 idx hlt
    simp only [hnd]
    by_cases hleaf : (getNode a1 idx).isLeaf = true
    · simp [hleaf]
    · simp only [hleaf, Bool.false_eq_true, ↓reduceIte]
      by_cases hord : (getNode a1 idx).left < idx ∧ (getNode a1 idx).right < idx
      · simp only [hord, and_self, ↓reduceIte]
        rw [ih _ hord.1 (Nat.lt_trans hord.1 hlt), ih _ hord.2 (Nat.lt_trans hord.2 hlt)]
      · simp only [hord, ↓reduceIte]

/-- Exact Operational Bisimulation: on any well-formed arena, `evalNode` agrees
    identically with `evalTree` on the extracted `nodeTree`. -/
theorem evalNode_eq_evalTree {dims : List Nat} {nodes : List ChainNode}
    (hwf : ArenaWF dims nodes) (mats : List IntMat) :
    ∀ idx, idx < nodes.length → evalNode nodes idx mats = evalTree mats (nodeTree nodes idx) := by
  intro idx
  induction idx using Nat.strongRecOn with
  | ind idx ih =>
    intro hlt
    have hnode := hwf idx hlt
    rw [evalNode_unfold nodes idx mats, nodeTree_unfold nodes idx]
    by_cases hleaf : (getNode nodes idx).isLeaf = true
    · simp [hleaf, evalTree]
    · simp only [hleaf, Bool.false_eq_true, ↓reduceIte] at hnode ⊢
      have hord : (getNode nodes idx).left < idx ∧ (getNode nodes idx).right < idx :=
        ⟨hnode.1, hnode.2.1⟩
      simp only [hord, and_self, ↓reduceIte, evalTree]
      rw [ih _ hord.1 (Nat.lt_trans hord.1 hlt), ih _ hord.2 (Nat.lt_trans hord.2 hlt)]

/-- Span coverage predicate: arena node `idx` covers contiguous matrix slice `[lo, hi]`,
    its extracted `nodeTree` is `ValidTree lo hi`, its outer dimensions match `dims`,
    and its `nodeTotalOps` equals `treeCost (getN dims) (nodeTree nodes idx)`. -/
def NodeSpan (dims : List Nat) (nodes : List ChainNode) (idx lo hi : Nat) : Prop :=
  idx < nodes.length ∧
  lo ≤ hi ∧
  hi + 1 < dims.length ∧
  ValidTree lo hi (nodeTree nodes idx) ∧
  (getNode nodes idx).rows = getN dims lo ∧
  (getNode nodes idx).cols = getN dims (hi + 1) ∧
  nodeTotalOps nodes idx = treeCost (getN dims) (nodeTree nodes idx)

theorem NodeSpan.extends {dims : List Nat} {a1 a2 : List ChainNode}
    (hext : ArenaExtends a1 a2) {idx lo hi : Nat}
    (h : NodeSpan dims a1 idx lo hi) :
    NodeSpan dims a2 idx lo hi := by
  rcases h with ⟨hlt, hle, hhi, hvt, hrows, hcols, hops⟩
  refine ⟨Nat.lt_of_lt_of_le hlt hext.1, hle, hhi, ?_, ?_, ?_, ?_⟩
  · rw [nodeTree_extends hext idx hlt]; exact hvt
  · rw [hext.2 idx hlt]; exact hrows
  · rw [hext.2 idx hlt]; exact hcols
  · rw [nodeTotalOps_extends hext idx hlt, nodeTree_extends hext idx hlt]; exact hops

/-- Pushing a new internal multiplication node combining two adjacent `NodeSpan`s
    preserves `ArenaWF` and establishes `NodeSpan` at the new root index. -/
theorem push_internal_preserves {dims : List Nat} {nodes : List ChainNode}
    (hwf : ArenaWF dims nodes)
    {lIdx rIdx a k b : Nat}
    (hl : NodeSpan dims nodes lIdx a k)
    (hr : NodeSpan dims nodes rIdx (k + 1) b) :
    let rDim := getN dims a
    let mDim := getN dims (k + 1)
    let cDim := getN dims (b + 1)
    let mulOps := rDim * mDim * cDim
    let nd : ChainNode := {
      isLeaf := false, matIdx := 0, left := lIdx, right := rIdx,
      rows := rDim, mid := mDim, cols := cDim, ops := mulOps
    }
    let nodes' := nodes ++ [nd]
    ArenaWF dims nodes' ∧
    NodeSpan dims nodes' nodes.length a b ∧
    nodeTotalOps nodes' nodes.length =
      nodeTotalOps nodes lIdx + nodeTotalOps nodes rIdx + mulOps := by
  rcases hl with ⟨hlLt, hleL, _, hvtL, hrowsL, hcolsL, hopsL⟩
  rcases hr with ⟨hrLt, hleR, hhiR, hvtR, hrowsR, hcolsR, hopsR⟩
  let rDim := getN dims a
  let mDim := getN dims (k + 1)
  let cDim := getN dims (b + 1)
  let mulOps := rDim * mDim * cDim
  let nd : ChainNode := {
    isLeaf := false, matIdx := 0, left := lIdx, right := rIdx,
    rows := rDim, mid := mDim, cols := cDim, ops := mulOps
  }
  let nodes' := nodes ++ [nd]
  have hext : ArenaExtends nodes nodes' := ArenaExtends.push nodes nd
  have hwf' : ArenaWF dims nodes' := by
    intro idx hidx
    have hlen' : nodes'.length = nodes.length + 1 := by simp [nodes']
    by_cases hlt : idx < nodes.length
    · have hndEq : getNode nodes' idx = getNode nodes idx := hext.2 idx hlt
      have hprev := hwf idx hlt
      rw [hndEq]
      by_cases hleaf : (getNode nodes idx).isLeaf = true
      · simpa [hleaf] using hprev
      · simp only [hleaf, Bool.false_eq_true, ↓reduceIte] at hprev ⊢
        rw [hext.2 _ (Nat.lt_trans hprev.1 hlt), hext.2 _ (Nat.lt_trans hprev.2.1 hlt)]
        exact hprev
    · have heq : idx = nodes.length := by omega
      subst heq
      rw [getNode_push_last]
      simp only [nd, Bool.false_eq_true, ↓reduceIte]
      rw [hext.2 lIdx hlLt, hext.2 rIdx hrLt]
      exact ⟨hlLt, hrLt, hcolsL, hrowsR, hrowsL.symm, hcolsR.symm, rfl⟩
  have htreeRoot : nodeTree nodes' nodes.length =
      .node (nodeTree nodes lIdx) (nodeTree nodes rIdx) := by
    rw [nodeTree_unfold]
    simp only [nodes', getNode_push_last, nd, Bool.false_eq_true, ↓reduceIte]
    have hord : lIdx < nodes.length ∧ rIdx < nodes.length := ⟨hlLt, hrLt⟩
    simp only [hord, and_self, ↓reduceIte]
    rw [nodeTree_extends hext lIdx hlLt, nodeTree_extends hext rIdx hrLt]
  have hopsRoot : nodeTotalOps nodes' nodes.length =
      nodeTotalOps nodes lIdx + nodeTotalOps nodes rIdx + mulOps := by
    rw [nodeTotalOps_unfold]
    simp only [nodes', getNode_push_last, nd, Bool.false_eq_true, ↓reduceIte]
    have hord : lIdx < nodes.length ∧ rIdx < nodes.length := ⟨hlLt, hrLt⟩
    simp only [hord, and_self, ↓reduceIte]
    rw [nodeTotalOps_extends hext lIdx hlLt, nodeTotalOps_extends hext rIdx hrLt]
  have hspanRoot : NodeSpan dims nodes' nodes.length a b := by
    refine ⟨by simp [nodes'], by omega, hhiR, ?_, ?_, ?_, ?_⟩
    · rw [htreeRoot]
      exact ValidTree.node hleL (by omega) hvtL hvtR
    · rw [getNode_push_last]
    · rw [getNode_push_last]
    · rw [hopsRoot, htreeRoot, treeCost_node_valid (getN dims) hvtL hvtR, hopsL, hopsR]
  exact ⟨hwf', hspanRoot, hopsRoot⟩

/-- Result of building a window subtree in the flat arena (mirrors `build_window_tree`). -/
structure BuildRes where
  nodes : List ChainNode
  root : Nat
  ops : Nat
  deriving DecidableEq, Repr

/-- Safe bounded split lookup guaranteeing `i ≤ k < j` whenever `i < j`. -/
def safeSplit (split : List Nat) (m i j : Nat) : Nat :=
  let k := getN split (i * m + j)
  if i ≤ k ∧ k < j then k else i

theorem safeSplit_bounds (split : List Nat) (m : Nat) {i j : Nat} (h : i < j) :
    i ≤ safeSplit split m i j ∧ safeSplit split m i j < j := by
  simp only [safeSplit]
  split
  · assumption
  · omega

/-- Emits binary multiplication nodes for window subrange `[i, j]` using split table `split`,
    mirroring `build_window_tree` (lines 125–155 of `matrix_chain.zed`). -/
def buildWindowTree (active d split : List Nat) (m i j : Nat) (nodes : List ChainNode) :
    BuildRes :=
  if _h : i < j then
    let k := safeSplit split m i j
    let lr := buildWindowTree active d split m i k nodes
    let rr := buildWindowTree active d split m (k + 1) j lr.nodes
    let rDim := getN d i
    let mDim := getN d (k + 1)
    let cDim := getN d (j + 1)
    let mulOps := rDim * mDim * cDim
    let nd : ChainNode := {
      isLeaf := false, matIdx := 0, left := lr.root, right := rr.root,
      rows := rDim, mid := mDim, cols := cDim, ops := mulOps
    }
    let newIdx := rr.nodes.length
    { nodes := rr.nodes ++ [nd], root := newIdx, ops := lr.ops + rr.ops + mulOps }
  else
    { nodes := nodes, root := getN active i, ops := 0 }
termination_by j - i
decreasing_by
  · have hb := (safeSplit_bounds split m _h).2; omega
  · have hb := (safeSplit_bounds split m _h).1; omega

/-- Sum of `nodeTotalOps` over active indices `[i, j]` in `active`. -/
def sumActiveSliceOps (nodes : List ChainNode) (active : List Nat) (i : Nat) : Nat → Nat
  | 0 => nodeTotalOps nodes (getN active i)
  | span + 1 => sumActiveSliceOps nodes active i span + nodeTotalOps nodes (getN active (i + span + 1))

theorem sumActiveSliceOps_split (nodes : List ChainNode) (active : List Nat)
    {i k j : Nat} (hik : i ≤ k) (hkj : k < j) :
    sumActiveSliceOps nodes active i (j - i) =
    sumActiveSliceOps nodes active i (k - i) +
    sumActiveSliceOps nodes active (k + 1) (j - (k + 1)) := by
  have hgen : ∀ s,
      sumActiveSliceOps nodes active i (k - i + 1 + s) =
      sumActiveSliceOps nodes active i (k - i) +
      sumActiveSliceOps nodes active (k + 1) s := by
    intro s
    induction s with
    | zero =>
      have hidx : i + (k - i) + 1 = k + 1 := by omega
      simp [sumActiveSliceOps, hidx]
    | succ u ih =>
      have hidx1 : k - i + 1 + (u + 1) = (k - i + 1 + u) + 1 := by omega
      have hidx2 : i + (k - i + 1 + u) + 1 = k + 1 + u + 1 := by omega
      rw [hidx1, sumActiveSliceOps, ih, sumActiveSliceOps, hidx2, Nat.add_assoc]
  have heq : j - i = k - i + 1 + (j - (k + 1)) := by omega
  rw [heq]
  exact hgen (j - (k + 1))

theorem sumActiveSliceOps_extends {a1 a2 : List ChainNode} (hext : ArenaExtends a1 a2)
    (active : List Nat) (i span : Nat)
    (hbound : ∀ t, i ≤ t → t ≤ i + span → getN active t < a1.length) :
    sumActiveSliceOps a2 active i span = sumActiveSliceOps a1 active i span := by
  induction span with
  | zero =>
    simp only [sumActiveSliceOps]
    exact nodeTotalOps_extends hext _ (hbound i (Nat.le_refl _) (Nat.le_refl _))
  | succ s ih =>
    simp only [sumActiveSliceOps]
    rw [ih (fun t h1 h2 => hbound t h1 (by omega))]
    rw [nodeTotalOps_extends hext _ (hbound (i + s + 1) (by omega) (by omega))]

/-- Comprehensive Soundness, Preservation & Exact Cost Optimality Theorem for `buildWindowTree`:
    Given a contiguous partition of active nodes with boundary indices `bounds`,
    and a valid DP split table `split` matching `optSplit (getN subDims)`,
    `buildWindowTree` preserves `ArenaWF`, extends the arena monotonically,
    produces a root covering `[bounds[i], bounds[j + 1] - 1]`,
    accounts for exact incremental ops `res.ops = optCost (getN subDims) i j`,
    and conserves total ops `nodeTotalOps res.nodes res.root = sumActiveSliceOps + res.ops`. -/
theorem buildWindowTree_sound
    (dims subActive subDims split : List Nat) (bounds : List Nat) (m : Nat)
    (_hm : subDims.length = m + 1)
    (hbounds_mono : ∀ t, t < m → getN bounds t < getN bounds (t + 1))
    (_hbounds_hi : getN bounds m < dims.length)
    (hsubDims : ∀ t, t ≤ m → getN subDims t = getN dims (getN bounds t))
    (hsplit : ∀ a b, a < b → b < m → getN split (a * m + b) = optSplit (getN subDims) a b) :
    ∀ {i j : Nat} {nodes : List ChainNode},
      i ≤ j → j < m →
      ArenaWF dims nodes →
      (∀ t, i ≤ t → t ≤ j →
        NodeSpan dims nodes (getN subActive t) (getN bounds t) (getN bounds (t + 1) - 1)) →
      let res := buildWindowTree subActive subDims split m i j nodes
      ArenaExtends nodes res.nodes ∧
      ArenaWF dims res.nodes ∧
      NodeSpan dims res.nodes res.root (getN bounds i) (getN bounds (j + 1) - 1) ∧
      res.ops = optCost (getN subDims) i j ∧
      nodeTotalOps res.nodes res.root =
        sumActiveSliceOps nodes subActive i (j - i) + res.ops := by
  intro i j nodes hij hjm hwf hspans
  induction hspan : j - i using Nat.strongRecOn generalizing i j nodes with
  | ind span ih =>
    rw [buildWindowTree]
    by_cases hlt : i < j
    · simp only [hlt, ↓reduceDIte]
      have hkSplit : getN split (i * m + j) = optSplit (getN subDims) i j :=
        hsplit i j hlt hjm
      have hkb : i ≤ optSplit (getN subDims) i j ∧ optSplit (getN subDims) i j < j :=
        optSplit_bounds (getN subDims) hlt
      have hsafe : safeSplit split m i j = optSplit (getN subDims) i j := by
        simp [safeSplit, hkSplit, hkb]
      let k := safeSplit split m i j
      have hkEq : k = optSplit (getN subDims) i j := hsafe
      have hik : i ≤ k := by omega
      have hkj : k < j := by omega
      let lr := buildWindowTree subActive subDims split m i k nodes
      have hL := ih (k - i) (by omega) hik (by omega) hwf
        (fun t ht1 ht2 => hspans t ht1 (by omega)) rfl
      rcases hL with ⟨hextL, hwfL, hspanL, hopsL, htotL⟩
      let rr := buildWindowTree subActive subDims split m (k + 1) j lr.nodes
      have hR := ih (j - (k + 1)) (by omega) (by omega) hjm hwfL
        (fun t ht1 ht2 => (hspans t (by omega) ht2).extends hextL) rfl
      rcases hR with ⟨hextR, hwfR, hspanR, hopsR, htotR⟩
      have hspanL' : NodeSpan dims rr.nodes lr.root (getN bounds i) (getN bounds (k + 1) - 1) :=
        hspanL.extends hextR
      have hmonoK : getN bounds (k + 1) > 0 := by
        have := hbounds_mono k (by omega)
        omega
      have hkPlus : getN bounds (k + 1) - 1 + 1 = getN bounds (k + 1) := by omega
      have hspanR' : NodeSpan dims rr.nodes rr.root
          (getN bounds (k + 1) - 1 + 1) (getN bounds (j + 1) - 1) := by
        simpa [hkPlus] using hspanR
      have hpush := push_internal_preserves hwfR hspanL' hspanR'
      have hd_i : getN subDims i = getN dims (getN bounds i) := hsubDims i (by omega)
      have hd_k1 : getN subDims (k + 1) = getN dims (getN bounds (k + 1)) := hsubDims (k + 1) (by omega)
      have hd_j1 : getN subDims (j + 1) = getN dims (getN bounds (j + 1)) := hsubDims (j + 1) (by omega)
      have hmonoJ : getN bounds (j + 1) > 0 := by
        have := hbounds_mono j hjm
        omega
      have hjPlus : getN bounds (j + 1) - 1 + 1 = getN bounds (j + 1) := by omega
      -- Show the pushed node matches `buildWindowTree`'s node identically
      have hpush' :
          let nd : ChainNode := {
            isLeaf := false, matIdx := 0, left := lr.root, right := rr.root,
            rows := getN subDims i, mid := getN subDims (k + 1), cols := getN subDims (j + 1),
            ops := getN subDims i * getN subDims (k + 1) * getN subDims (j + 1)
          }
          ArenaWF dims (rr.nodes ++ [nd]) ∧
          NodeSpan dims (rr.nodes ++ [nd]) rr.nodes.length (getN bounds i) (getN bounds (j + 1) - 1) ∧
          nodeTotalOps (rr.nodes ++ [nd]) rr.nodes.length =
            nodeTotalOps rr.nodes lr.root + nodeTotalOps rr.nodes rr.root +
            getN subDims i * getN subDims (k + 1) * getN subDims (j + 1) := by
        simpa [hd_i, hd_k1, hd_j1, hkPlus, hjPlus] using hpush
      rcases hpush' with ⟨hwfFin, hspanFin, htotFin⟩
      have hextFin : ArenaExtends nodes (rr.nodes ++ [{
          isLeaf := false, matIdx := 0, left := lr.root, right := rr.root,
          rows := getN subDims i, mid := getN subDims (k + 1), cols := getN subDims (j + 1),
          ops := getN subDims i * getN subDims (k + 1) * getN subDims (j + 1) }]) :=
        (hextL.trans hextR).trans (ArenaExtends.push rr.nodes _)
      have hopsFin : lr.ops + rr.ops +
          getN subDims i * getN subDims (k + 1) * getN subDims (j + 1) =
          optCost (getN subDims) i j := by
        rw [hopsL, hopsR, hkEq, ← optCost_eq_optSplit (getN subDims) hlt]
      have htotL' : nodeTotalOps rr.nodes lr.root = nodeTotalOps lr.nodes lr.root :=
        nodeTotalOps_extends hextR lr.root hspanL.1
      have hsumExt : sumActiveSliceOps lr.nodes subActive (k + 1) (j - (k + 1)) =
          sumActiveSliceOps nodes subActive (k + 1) (j - (k + 1)) := by
        apply sumActiveSliceOps_extends hextL
        intro t ht1 ht2
        exact (hspans t (by omega) (by omega)).1
      have htotEq : nodeTotalOps (rr.nodes ++ [{
          isLeaf := false, matIdx := 0, left := lr.root, right := rr.root,
          rows := getN subDims i, mid := getN subDims (k + 1), cols := getN subDims (j + 1),
          ops := getN subDims i * getN subDims (k + 1) * getN subDims (j + 1) }]) rr.nodes.length =
          sumActiveSliceOps nodes subActive i span +
          (lr.ops + rr.ops + getN subDims i * getN subDims (k + 1) * getN subDims (j + 1)) := by
        rw [← hspan, htotFin, htotL']
        dsimp only [lr, rr] at htotL htotR hsumExt ⊢
        rw [htotL, htotR, hsumExt, sumActiveSliceOps_split nodes subActive hik hkj]
        omega
      exact ⟨hextFin, hwfFin, hspanFin, hopsFin, htotEq⟩
    · simp only [hlt, ↓reduceDIte]
      have heq : i = j := by omega
      subst heq
      have hsp0 : span = 0 := by omega
      subst hsp0
      have hsp := hspans i (Nat.le_refl _) (Nat.le_refl _)
      refine ⟨ArenaExtends.refl nodes, hwf, hsp, ?_, ?_⟩
      · simp
      · simp [sumActiveSliceOps]


/-! ============================================================================
    Part 5: Bounded-Chunk Multi-Level Reduction (`MAX_CHAIN_WINDOW = 50`),
            Convergence, Within-Chunk Optimality & Linear `O(N)` Complexity
    ============================================================================ -/

/-- Ceiling division `⌈a / b⌉` for `Nat`. -/
def ceilDiv (a b : Nat) : Nat :=
  (a + b - 1) / b

theorem ceilDiv_zero_left (b : Nat) : ceilDiv 0 b = 0 := by
  cases b with
  | zero => rfl
  | succ k =>
    simp only [ceilDiv, Nat.zero_add, Nat.add_sub_cancel]
    exact Nat.div_eq_of_lt (Nat.lt_succ_self k)

theorem ceilDiv_pos {a b : Nat} (ha : a > 0) (hb : b > 0) : ceilDiv a b > 0 := by
  simp only [ceilDiv]
  have h1 : b ≤ a + b - 1 := by omega
  have h2 : 1 ≤ (a + b - 1) / b := (Nat.le_div_iff_mul_le hb).mpr (by omega)
  omega

theorem ceilDiv_eq_one_of_le {a b : Nat} (ha : a > 0) (hle : a ≤ b) : ceilDiv a b = 1 := by
  simp only [ceilDiv]
  have hb : b > 0 := by omega
  have hlo : 1 * b ≤ a + b - 1 := by omega
  have hhi : a + b - 1 < 2 * b := by omega
  have hge : 1 ≤ (a + b - 1) / b := (Nat.le_div_iff_mul_le hb).mpr hlo
  have hlt : (a + b - 1) / b < 2 := (Nat.div_lt_iff_lt_mul hb).mpr hhi
  omega

/-- Strict progress of chunked reduction: whenever `n > 1` and `W ≥ 2`, `⌈n / W⌉ < n`. -/
theorem ceilDiv_lt_self {n W : Nat} (hn : n > 1) (hW : W ≥ 2) : ceilDiv n W < n := by
  simp only [ceilDiv]
  have hWpos : W > 0 := by omega
  apply (Nat.div_lt_iff_lt_mul hWpos).mpr
  have h1 : (n - 1) * 2 ≤ (n - 1) * W := Nat.mul_le_mul_left (n - 1) hW
  have h2 : (n - 1) * W + W = n * W := by
    calc (n - 1) * W + W = (n - 1) * W + 1 * W := by rw [Nat.one_mul]
      _ = (n - 1 + 1) * W := by rw [← Nat.add_mul]
      _ = n * W := by rw [Nat.sub_add_cancel (by omega)]
  omega

theorem ceilDiv_step {rem W : Nat} (hrem : rem > 0) (hW : W > 0) :
    ceilDiv rem W = 1 + ceilDiv (rem - min rem W) W := by
  by_cases hle : rem ≤ W
  · have hmin : min rem W = rem := Nat.min_eq_left hle
    rw [hmin, Nat.sub_self, ceilDiv_zero_left, ceilDiv_eq_one_of_le hrem hle]
  · have hmin : min rem W = W := Nat.min_eq_right (by omega)
    rw [hmin]
    simp only [ceilDiv]
    have hsplit : rem + W - 1 = (rem - W + W - 1) + W := by omega
    rw [hsplit, Nat.add_div_right _ hW]
    omega

theorem ceilDiv_le_half {n W : Nat} (hW : W ≥ 2) : ceilDiv n W ≤ (n + 1) / 2 := by
  simp only [ceilDiv]
  have hWpos : W > 0 := by omega
  by_cases hn : n = 0
  · subst hn
    have h0 : (W - 1) / W = 0 := Nat.div_eq_of_lt (by omega)
    simp [h0]
  · have hlt : (n + W - 1) / W < (n + 1) / 2 + 1 := by
      apply (Nat.div_lt_iff_lt_mul hWpos).mpr
      have h2 : ((n + 1) / 2) * 2 ≥ n := by omega
      have h3 : ((n + 1) / 2) * 2 ≤ ((n + 1) / 2) * W := Nat.mul_le_mul_left _ hW
      have h4 : ((n + 1) / 2 + 1) * W = ((n + 1) / 2) * W + W := by
        rw [Nat.add_mul, Nat.one_mul]
      omega
    omega

/-- Exact per-level cubic DP work on `n` active nodes partitioned into chunks of size `≤ W`. -/
def levelDpWork (n W : Nat) : Nat :=
  if W = 0 then 0
  else (n / W) * (W * W * W) + (n % W) * (n % W) * (n % W)

theorem levelDpWork_le {n W : Nat} (hW : W ≥ 1) :
    levelDpWork n W ≤ W * W * n := by
  have hne : W ≠ 0 := by omega
  simp only [levelDpWork, hne, ↓reduceIte]
  have hmod : n % W < W := Nat.mod_lt n (by omega)
  have h1 : (n % W) * (n % W) ≤ W * W := Nat.mul_le_mul (by omega) (by omega)
  have h2 : (n % W) * (n % W) * (n % W) ≤ W * W * (n % W) := Nat.mul_le_mul_right (n % W) h1
  have hdiv : W * (n / W) + n % W = n := Nat.div_add_mod n W
  have h3 : (n / W) * (W * W * W) = W * W * (W * (n / W)) := by
    calc (n / W) * (W * W * W)
        = (W * W * W) * (n / W) := Nat.mul_comm _ _
      _ = W * W * (W * (n / W)) := Nat.mul_assoc (W * W) W (n / W)
  calc (n / W) * (W * W * W) + (n % W) * (n % W) * (n % W)
      ≤ W * W * (W * (n / W)) + W * W * (n % W) := by omega
    _ = W * W * (W * (n / W) + n % W) := by rw [← Nat.mul_add]
    _ = W * W * n := by rw [hdiv]

/-- Total DP work across all levels of bounded-window chunked reduction. -/
def totalDpWork (n W : Nat) : Nat :=
  if _h : n > 1 ∧ W ≥ 2 then
    levelDpWork n W + totalDpWork (ceilDiv n W) W
  else 0
termination_by n
decreasing_by exact ceilDiv_lt_self _h.1 _h.2

/-- Total number of DP chunks executed across all levels of bounded-window reduction. -/
def totalChunks (n W : Nat) : Nat :=
  if _h : n > 1 ∧ W ≥ 2 then
    ceilDiv n W + totalChunks (ceilDiv n W) W
  else 0
termination_by n
decreasing_by exact ceilDiv_lt_self _h.1 _h.2

/-- Linear `O(N)` Total Chunks Theorem: for any `W ≥ 2`, the total number of chunks
    across all reduction levels is strictly linear (`≤ 2 * n`). -/
theorem totalChunks_linear {W : Nat} (hW : W ≥ 2) :
    ∀ n, totalChunks n W ≤ 2 * n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [totalChunks]
    by_cases hcond : n > 1 ∧ W ≥ 2
    · simp only [hcond, and_self, ↓reduceDIte]
      have hlt := ceilDiv_lt_self hcond.1 hcond.2
      have hih := ih (ceilDiv n W) hlt
      have hhalf := ceilDiv_le_half (n := n) hW
      by_cases hn2 : n = 2
      · subst hn2
        have hc1 : ceilDiv 2 W = 1 := ceilDiv_eq_one_of_le (by omega) hW
        rw [hc1]
        have htc1 : totalChunks 1 W = 0 := by rw [totalChunks]; simp
        omega
      · omega
    · simp [hcond]

/-- General Linear `O(N)` Planning Complexity Theorem:
    For ANY valid window `W ≥ 2`, total DP operations across all levels are bounded by
    `3 * W^2 * n` (strictly linear in chain length `n`). -/
theorem totalDpWork_linear_general {W : Nat} (hW : W ≥ 2) :
    ∀ n, totalDpWork n W ≤ 3 * W * W * n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [totalDpWork]
    by_cases hcond : n > 1 ∧ W ≥ 2
    · simp only [hcond, and_self, ↓reduceDIte]
      have hlt := ceilDiv_lt_self hcond.1 hcond.2
      have hih := ih (ceilDiv n W) hlt
      have hlv := levelDpWork_le (n := n) (W := W) (by omega)
      by_cases hn2 : n = 2
      · subst hn2
        have hc1 : ceilDiv 2 W = 1 := ceilDiv_eq_one_of_le (by omega) hW
        rw [hc1]
        have htw1 : totalDpWork 1 W = 0 := by rw [totalDpWork]; simp
        rw [htw1, Nat.add_zero]
        have h3 : W * W * 2 ≤ 3 * W * W * 2 := by
          have : W * W ≤ 3 * (W * W) := by omega
          calc W * W * 2 ≤ 3 * (W * W) * 2 := Nat.mul_le_mul_right 2 this
            _ = 3 * W * W * 2 := by rw [Nat.mul_assoc 3 W W]
        exact Nat.le_trans hlv h3
      · have hhalf : ceilDiv n W ≤ (n + 1) / 2 := ceilDiv_le_half hW
        have h3c : 3 * ceilDiv n W ≤ 2 * n := by omega
        have hmul : 3 * W * W * ceilDiv n W ≤ 2 * (W * W * n) := by
          calc 3 * W * W * ceilDiv n W
              = W * W * (3 * ceilDiv n W) := by
                  rw [Nat.mul_assoc 3 W W, Nat.mul_comm 3 (W * W), Nat.mul_assoc]
            _ ≤ W * W * (2 * n) := Nat.mul_le_mul_left (W * W) h3c
            _ = 2 * (W * W * n) := by
                  rw [Nat.mul_comm 2 n, ← Nat.mul_assoc, Nat.mul_comm (W * W * n) 2]
        have h3eq : W * W * n + 2 * (W * W * n) = 3 * W * W * n := by
          calc W * W * n + 2 * (W * W * n)
              = 3 * (W * W * n) := by omega
            _ = 3 * (W * W) * n := (Nat.mul_assoc 3 (W * W) n).symm
            _ = 3 * W * W * n := by rw [Nat.mul_assoc 3 W W]
        omega
    · simp [hcond]

/-- Production `MAX_CHAIN_WINDOW = 50` Tight Linear `O(N)` Complexity Theorem:
    With `W = 50`, total DP work across all levels is at most `5000 * n`. -/
theorem totalDpWork_50_linear :
    ∀ n, totalDpWork n MAX_CHAIN_WINDOW ≤ 5000 * n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [totalDpWork]
    by_cases hcond : n > 1 ∧ MAX_CHAIN_WINDOW ≥ 2
    · simp only [hcond, and_self, ↓reduceDIte]
      have hlt := ceilDiv_lt_self hcond.1 hcond.2
      have hih := ih (ceilDiv n MAX_CHAIN_WINDOW) hlt
      have hlv : levelDpWork n MAX_CHAIN_WINDOW ≤ 2500 * n := by
        simpa [MAX_CHAIN_WINDOW] using levelDpWork_le (n := n) (W := MAX_CHAIN_WINDOW) (by decide)
      have hc : 2 * ceilDiv n MAX_CHAIN_WINDOW ≤ n := by
        simp only [ceilDiv, MAX_CHAIN_WINDOW]
        omega
      omega
    · simp [hcond]

/-! ### Bounded-Chunk Level Reduction (`reduce_one_level`) & Multi-Level Convergence -/

/-- Result of one chunked reduction pass mirroring `reduce_one_level` in `matrix_chain.zed`. -/
structure LevelRes where
  active : List Nat
  nodes : List ChainNode
  ops : Nat
  chunks : Nat
  deriving DecidableEq, Repr

/-- Total `nodeTotalOps` summed across all active node indices in `active`. -/
def sumActiveOps (nodes : List ChainNode) : List Nat → Nat
  | [] => 0
  | idx :: rest => nodeTotalOps nodes idx + sumActiveOps nodes rest

theorem sumActiveOps_append (nodes : List ChainNode) (xs ys : List Nat) :
    sumActiveOps nodes (xs ++ ys) = sumActiveOps nodes xs + sumActiveOps nodes ys := by
  induction xs with
  | nil => simp [sumActiveOps]
  | cons x xs ih => simp [sumActiveOps, ih, Nat.add_assoc]

theorem sumActiveOps_singleton (nodes : List ChainNode) (idx : Nat) :
    sumActiveOps nodes [idx] = nodeTotalOps nodes idx := by
  simp [sumActiveOps]

theorem sumActiveOps_extends {a1 a2 : List ChainNode} (hext : ArenaExtends a1 a2)
    (active : List Nat) (hbound : ∀ i, i < active.length → getN active i < a1.length) :
    sumActiveOps a2 active = sumActiveOps a1 active := by
  induction active with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumActiveOps]
    have hx : x < a1.length := by
      have h0 := hbound 0 (Nat.zero_lt_succ _)
      simpa [getN] using h0
    have hxs : ∀ i, i < xs.length → getN xs i < a1.length := by
      intro i hi
      have h := hbound (i + 1) (Nat.succ_lt_succ hi)
      simpa [getN] using h
    rw [nodeTotalOps_extends hext x hx, ih hxs]

/-- Sum of `nodeTotalOps` over the prefix `[0, k)` of `active`. -/
def sumActivePrefix (nodes : List ChainNode) (active : List Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => sumActivePrefix nodes active k + nodeTotalOps nodes (getN active k)

theorem sumActivePrefix_cons (nodes : List ChainNode) (x : Nat) (xs : List Nat) :
    ∀ k, sumActivePrefix nodes (x :: xs) (k + 1) =
      nodeTotalOps nodes x + sumActivePrefix nodes xs k := by
  intro k
  induction k with
  | zero =>
    simp [sumActivePrefix, getN]
  | succ u ih =>
    rw [sumActivePrefix, ih, sumActivePrefix, Nat.add_assoc]
    rfl

theorem sumActivePrefix_eq_sumActiveOps (nodes : List ChainNode) (active : List Nat) :
    sumActivePrefix nodes active active.length = sumActiveOps nodes active := by
  induction active with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons, sumActivePrefix_cons, sumActiveOps, ih]

theorem sumActivePrefix_slice (nodes : List ChainNode) (active : List Nat)
    (pos cnt : Nat) (hcnt : cnt ≥ 1) :
    sumActivePrefix nodes active (pos + cnt) =
    sumActivePrefix nodes active pos +
    sumActiveSliceOps nodes (mkList cnt (fun t => getN active (pos + t))) 0 (cnt - 1) := by
  have hgen : ∀ s,
      sumActivePrefix nodes active (pos + (s + 1)) =
      sumActivePrefix nodes active pos +
      sumActiveSliceOps nodes (mkList (s + 1) (fun t => getN active (pos + t))) 0 s := by
    intro s
    induction s with
    | zero =>
      simp only [sumActivePrefix, sumActiveSliceOps]
      rw [getN_mkList 1 (fun t => getN active (pos + t)) 0 (by omega)]
      simp
    | succ u ih =>
      have h1 : pos + (u + 1 + 1) = (pos + (u + 1)) + 1 := by omega
      rw [h1, sumActivePrefix]
      have hsliceEq : ∀ k, k ≤ u →
          sumActiveSliceOps nodes (mkList (u + 2) (fun t => getN active (pos + t))) 0 k =
          sumActiveSliceOps nodes (mkList (u + 1) (fun t => getN active (pos + t))) 0 k := by
        intro k
        induction k with
        | zero =>
          intro _
          simp only [sumActiveSliceOps]
          rw [getN_mkList (u + 2) _ 0 (by omega), getN_mkList (u + 1) _ 0 (by omega)]
        | succ r ihr =>
          intro hr
          simp only [sumActiveSliceOps]
          rw [ihr (by omega), getN_mkList (u + 2) _ (0 + r + 1) (by omega),
            getN_mkList (u + 1) _ (0 + r + 1) (by omega)]
      simp only [sumActiveSliceOps]
      rw [hsliceEq u (Nat.le_refl u), ih, Nat.add_assoc]
      rw [getN_mkList (u + 2) (fun t => getN active (pos + t)) (0 + u + 1) (by omega)]
      have h0u : pos + (0 + u + 1) = pos + (u + 1) := by omega
      rw [h0u]
  have heq : cnt - 1 + 1 = cnt := by omega
  have h := hgen (cnt - 1)
  simpa [heq] using h

theorem chunk_end_progress {pos maxWindow n : Nat} (hlt : pos < n) :
    n - (if pos + (if maxWindow ≥ 1 then maxWindow else 1) < n
         then pos + (if maxWindow ≥ 1 then maxWindow else 1) else n) < n - pos := by
  by_cases h1 : maxWindow ≥ 1
  · simp only [h1, ↓reduceIte]
    split <;> omega
  · simp only [h1, ↓reduceIte]
    split <;> omega

/-- Contiguous chunk reduction loop mirroring lines 165–196 of `matrix_chain.zed`. -/
def reduceChunksLoop (active : List Nat) (maxWindow bigCost pos : Nat)
    (curNodes : List ChainNode) (nextActive : List Nat) (accOps accChunks : Nat) : LevelRes :=
  let n := active.length
  if _h : pos < n then
    let step := if maxWindow ≥ 1 then maxWindow else 1
    let endPos := if pos + step < n then pos + step else n
    let cnt := endPos - pos
    let subActive := mkList cnt (fun t => getN active (pos + t))
    let subDims := mkList (cnt + 1) (fun t =>
      if t < cnt then
        (getNode curNodes (getN subActive t)).rows
      else
        (getNode curNodes (getN subActive (cnt - 1))).cols)
    if cnt == 1 then
      reduceChunksLoop active maxWindow bigCost endPos
        curNodes (nextActive ++ [getN subActive 0]) accOps (accChunks + 1)
    else
      let dp := solveWindowDPWithBig subDims bigCost
      let built := buildWindowTree subActive subDims dp.split dp.m 0 (cnt - 1) curNodes
      reduceChunksLoop active maxWindow bigCost endPos
        built.nodes (nextActive ++ [built.root]) (accOps + built.ops) (accChunks + 1)
  else
    { active := nextActive, nodes := curNodes, ops := accOps, chunks := accChunks }
termination_by active.length - pos
decreasing_by
  all_goals exact chunk_end_progress _h

/-- Reduces one level of `active` node indices in contiguous chunks of at most `maxWindow`. -/
def reduceOneLevelWithBig (active : List Nat) (nodes : List ChainNode)
    (maxWindow bigCost : Nat) : LevelRes :=
  reduceChunksLoop active maxWindow bigCost 0 nodes [] 0 0

def reduceOneLevel (active : List Nat) (nodes : List ChainNode) (maxWindow : Nat) : LevelRes :=
  reduceOneLevelWithBig active nodes maxWindow BIG_COST

/-- Exact active-length and chunk-count formula for `reduceChunksLoop`. -/
theorem reduceChunksLoop_length (active : List Nat) (maxWindow bigCost : Nat)
    (hW : maxWindow ≥ 1) :
    ∀ pos curNodes nextActive accOps accChunks,
      pos ≤ active.length →
      let res := reduceChunksLoop active maxWindow bigCost pos curNodes nextActive accOps accChunks
      res.active.length = nextActive.length + ceilDiv (active.length - pos) maxWindow ∧
      res.chunks = accChunks + ceilDiv (active.length - pos) maxWindow := by
  intro pos curNodes nextActive accOps accChunks hpos
  induction hrem : active.length - pos using Nat.strongRecOn
      generalizing pos curNodes nextActive accOps accChunks with
  | ind rem ih =>
    rw [reduceChunksLoop]
    by_cases hlt : pos < active.length
    · simp only [hlt, ↓reduceDIte, hW, ↓reduceIte]
      let endPos := if pos + maxWindow < active.length then pos + maxWindow else active.length
      let cnt := endPos - pos
      have hendLe : endPos ≤ active.length := by simp only [endPos]; split <;> omega
      have hcntEq : cnt = min (active.length - pos) maxWindow := by
        simp only [cnt, endPos]; split <;> omega
      have hremStep : active.length - endPos =
          (active.length - pos) - min (active.length - pos) maxWindow := by omega
      have hceil := ceilDiv_step (rem := active.length - pos) (W := maxWindow) (by omega) (by omega)
      dsimp only [endPos, cnt] at hcntEq hremStep hendLe ⊢
      by_cases h1 : ((if pos + maxWindow < active.length then pos + maxWindow else active.length) - pos == 1) = true
      · simp only [h1, ↓reduceIte]
        have hih := ih (active.length - endPos) (by omega) endPos curNodes
          (nextActive ++ [getN (mkList cnt (fun t => getN active (pos + t))) 0])
          accOps (accChunks + 1) hendLe rfl
        simp only [List.length_append, List.length_singleton] at hih
        dsimp only [endPos, cnt] at hih
        rw [← hrem, hceil, ← hremStep]
        omega
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
        let subActive := mkList cnt (fun t => getN active (pos + t))
        let subDims := mkList (cnt + 1) (fun t =>
          if t < cnt then
            (getNode curNodes (getN subActive t)).rows
          else
            (getNode curNodes (getN subActive (cnt - 1))).cols)
        let dp := solveWindowDPWithBig subDims bigCost
        let built := buildWindowTree subActive subDims dp.split dp.m 0 (cnt - 1) curNodes
        have hih := ih (active.length - endPos) (by omega) endPos
          built.nodes (nextActive ++ [built.root]) (accOps + built.ops) (accChunks + 1) hendLe rfl
        simp only [List.length_append, List.length_singleton] at hih
        dsimp only [endPos, cnt, subActive, subDims, dp, built] at hih
        rw [← hrem, hceil, ← hremStep]
        omega
    · simp only [hlt, ↓reduceDIte]
      have h0 : rem = 0 := by omega
      rw [h0, ceilDiv_zero_left]
      simp

theorem reduceOneLevelWithBig_length (active : List Nat) (nodes : List ChainNode)
    (maxWindow bigCost : Nat) (hW : maxWindow ≥ 1) :
    (reduceOneLevelWithBig active nodes maxWindow bigCost).active.length =
      ceilDiv active.length maxWindow ∧
    (reduceOneLevelWithBig active nodes maxWindow bigCost).chunks =
      ceilDiv active.length maxWindow := by
  have h := reduceChunksLoop_length active maxWindow bigCost hW 0 nodes [] 0 0 (Nat.zero_le _)
  simpa [reduceOneLevelWithBig] using h

/-- Strict Progress Theorem for `reduceOneLevelWithBig`:
    Whenever `active.length > 1` and `maxWindow ≥ 2`, one level strictly reduces `active.length`. -/
theorem reduceOneLevelWithBig_length_lt (active : List Nat) (nodes : List ChainNode)
    (maxWindow bigCost : Nat) (hgt : active.length > 1) (hW : maxWindow ≥ 2) :
    (reduceOneLevelWithBig active nodes maxWindow bigCost).active.length < active.length := by
  rw [(reduceOneLevelWithBig_length active nodes maxWindow bigCost (by omega)).1]
  exact ceilDiv_lt_self hgt hW

/-- Partition invariant for an active node frontier covering `[0, dims.length - 2]`. -/
def ActivePartition (dims : List Nat) (nodes : List ChainNode) (active bounds : List Nat) : Prop :=
  ArenaWF dims nodes ∧
  active.length > 0 ∧
  bounds.length = active.length + 1 ∧
  getN bounds 0 = 0 ∧
  getN bounds active.length = dims.length - 1 ∧
  (∀ t, t < active.length → getN bounds t < getN bounds (t + 1)) ∧
  (∀ t, t < active.length →
    NodeSpan dims nodes (getN active t) (getN bounds t) (getN bounds (t + 1) - 1))

/-- Sentinel safety condition: `bigCost` strictly exceeds every possible chunk subproblem cost
    over dimension sub-sequences drawn from `dims`. -/
def BigCostSafe (dims : List Nat) (bigCost : Nat) : Prop :=
  ∀ subDims : List Nat,
    subDims.length ≥ 2 →
    (∀ t, t < subDims.length → ∃ k, k < dims.length ∧ getN subDims t = getN dims k) →
    ∀ i j, i < j → j < subDims.length - 1 → optCost (getN subDims) i j < bigCost

/-- Chunk-loop preservation theorem: `reduceChunksLoop` preserves `ArenaWF`, extends the
    arena monotonically, builds a valid coarsened boundary partition `nextBounds`,
    and conserves exact total ops. -/
theorem reduceChunksLoop_preserves
    (dims active bounds : List Nat) (maxWindow bigCost : Nat)
    (hW : maxWindow ≥ 1)
    (hdims : dims.length ≥ 2)
    (hbig : BigCostSafe dims bigCost)
    (hactPos : active.length > 0)
    (hbounds_len : bounds.length = active.length + 1)
    (_hbounds0 : getN bounds 0 = 0)
    (hboundsN : getN bounds active.length = dims.length - 1)
    (hbounds_mono : ∀ t, t < active.length → getN bounds t < getN bounds (t + 1)) :
    ∀ pos curNodes nextActive nextBounds accOps accChunks,
      pos ≤ active.length →
      (pos > 0 → nextActive.length > 0) →
      ArenaWF dims curNodes →
      (∀ t, t < active.length →
        NodeSpan dims curNodes (getN active t) (getN bounds t) (getN bounds (t + 1) - 1)) →
      nextBounds.length = nextActive.length + 1 →
      getN nextBounds 0 = 0 →
      getN nextBounds nextActive.length = getN bounds pos →
      (∀ t, t < nextActive.length → getN nextBounds t < getN nextBounds (t + 1)) →
      (∀ t, t < nextActive.length →
        NodeSpan dims curNodes (getN nextActive t) (getN nextBounds t) (getN nextBounds (t + 1) - 1)) →
      sumActiveOps curNodes nextActive = sumActivePrefix curNodes active pos + accOps →
      let res := reduceChunksLoop active maxWindow bigCost pos curNodes nextActive accOps accChunks
      ArenaExtends curNodes res.nodes ∧
      (∃ finBounds : List Nat, ActivePartition dims res.nodes res.active finBounds) ∧
      sumActiveOps res.nodes res.active =
        sumActivePrefix curNodes active active.length + res.ops := by
  intro pos curNodes nextActive nextBounds accOps accChunks
    hpos hnaPos hwf hallSpans hnbLen hnb0 hnbEnd hnbMono hnbSpans hsumEq
  induction hrem : active.length - pos using Nat.strongRecOn
      generalizing pos curNodes nextActive nextBounds accOps accChunks with
  | ind rem ih =>
    rw [reduceChunksLoop]
    by_cases hlt : pos < active.length
    · simp only [hlt, ↓reduceDIte, hW, ↓reduceIte]
      let endPos := if pos + maxWindow < active.length then pos + maxWindow else active.length
      let cnt := endPos - pos
      have hendLe : endPos ≤ active.length := by simp only [endPos]; split <;> omega
      have hcntGe1 : cnt ≥ 1 := by simp only [cnt, endPos]; split <;> omega
      have hposLtEnd : pos < endPos := by omega
      let subActive := mkList cnt (fun t => getN active (pos + t))
      let subDims := mkList (cnt + 1) (fun t =>
        if t < cnt then
          (getNode curNodes (getN subActive t)).rows
        else
          (getNode curNodes (getN subActive (cnt - 1))).cols)
      have hsubActive_get : ∀ t, t < cnt → getN subActive t = getN active (pos + t) := by
        intro t ht
        exact getN_mkList cnt (fun t => getN active (pos + t)) t ht
      have hbounds_lt : ∀ a b, a < b → b ≤ active.length → getN bounds a < getN bounds b := by
        intro a b hab hb
        induction b with
        | zero => omega
        | succ b' ihb =>
          by_cases heq : a = b'
          · subst heq; exact hbounds_mono a (by omega)
          · exact Nat.lt_trans (ihb (by omega) (by omega)) (hbounds_mono b' (by omega))
      have hbounds_le_N : ∀ t, t ≤ active.length → getN bounds t ≤ dims.length - 1 := by
        intro t ht
        by_cases heq : t = active.length
        · subst heq; omega
        · have h := hbounds_lt t active.length (by omega) (Nat.le_refl _)
          omega
      have hnextBounds' :
          let nb' := nextBounds ++ [getN bounds endPos]
          nb'.length = (nextActive.length + 1) + 1 ∧
          getN nb' 0 = 0 ∧
          getN nb' (nextActive.length + 1) = getN bounds endPos ∧
          (∀ t, t < nextActive.length + 1 → getN nb' t < getN nb' (t + 1)) := by
        let nb' := nextBounds ++ [getN bounds endPos]
        refine ⟨by simp [hnbLen], ?_, ?_, ?_⟩
        · have h0lt : 0 < nextBounds.length := by omega
          have hg : getN nb' 0 = getN nextBounds 0 := by
            cases nextBounds with
            | nil => simp at h0lt
            | cons _ _ => rfl
          rw [hg, hnb0]
        · have heq : nextActive.length + 1 = nextBounds.length := by omega
          rw [heq]
          simp [getN, List.getD_eq_getElem?_getD]
        · intro t ht
          by_cases hlast : t = nextActive.length
          · subst hlast
            have ht1 : nextActive.length < nextBounds.length := by omega
            have hg1 : getN nb' nextActive.length = getN nextBounds nextActive.length := by
              simp [nb', getN, List.getD_eq_getElem?_getD, List.getElem?_append_left ht1]
            have hg2 : getN nb' (nextActive.length + 1) = getN bounds endPos := by
              have heq : nextActive.length + 1 = nextBounds.length := by omega
              rw [heq]
              simp [nb', getN, List.getD_eq_getElem?_getD]
            rw [hg1, hg2, hnbEnd]
            exact hbounds_lt pos endPos hposLtEnd hendLe
          · have ht1 : t < nextBounds.length := by omega
            have ht2 : t + 1 < nextBounds.length := by omega
            have hg1 : getN nb' t = getN nextBounds t := by
              simp [nb', getN, List.getD_eq_getElem?_getD, List.getElem?_append_left ht1]
            have hg2 : getN nb' (t + 1) = getN nextBounds (t + 1) := by
              simp [nb', getN, List.getD_eq_getElem?_getD, List.getElem?_append_left ht2]
            rw [hg1, hg2]
            exact hnbMono t (by omega)
      by_cases h1 : ((if pos + maxWindow < active.length then pos + maxWindow else active.length) - pos == 1) = true
      · simp only [h1, ↓reduceIte]
        have hcnt1 : cnt = 1 := by simpa [beq_iff_eq] using h1
        have hend1 : endPos = pos + 1 := by omega
        have hsub0 : getN subActive 0 = getN active pos := by
          simpa using hsubActive_get 0 (by omega)
        let nb' := nextBounds ++ [getN bounds endPos]
        have hsp' : ∀ t, t < (nextActive ++ [getN subActive 0]).length →
            NodeSpan dims curNodes (getN (nextActive ++ [getN subActive 0]) t)
              (getN nb' t) (getN nb' (t + 1) - 1) := by
          intro t ht
          simp only [List.length_append, List.length_singleton] at ht
          by_cases hlast : t = nextActive.length
          · subst hlast
            have hgAct : getN (nextActive ++ [getN subActive 0]) nextActive.length =
                getN active pos := by
              rw [← hsub0]
              simp [getN, List.getD_eq_getElem?_getD]
            have ht1 : nextActive.length < nextBounds.length := by omega
            have hg1 : getN nb' nextActive.length = getN bounds pos := by
              rw [← hnbEnd]
              simp [nb', getN, List.getD_eq_getElem?_getD, List.getElem?_append_left ht1]
            have hg2 : getN nb' (nextActive.length + 1) = getN bounds (pos + 1) := by
              have heq : nextActive.length + 1 = nextBounds.length := by omega
              rw [heq, ← hend1]
              simp [nb', getN, List.getD_eq_getElem?_getD]
            rw [hgAct, hg1, hg2]
            exact hallSpans pos hlt
          · have htA : t < nextActive.length := by omega
            have ht1 : t < nextBounds.length := by omega
            have ht2 : t + 1 < nextBounds.length := by omega
            have hgAct : getN (nextActive ++ [getN subActive 0]) t = getN nextActive t := by
              simp [getN, List.getD_eq_getElem?_getD, List.getElem?_append_left htA]
            have hg1 : getN nb' t = getN nextBounds t := by
              simp [nb', getN, List.getD_eq_getElem?_getD, List.getElem?_append_left ht1]
            have hg2 : getN nb' (t + 1) = getN nextBounds (t + 1) := by
              simp [nb', getN, List.getD_eq_getElem?_getD, List.getElem?_append_left ht2]
            rw [hgAct, hg1, hg2]
            exact hnbSpans t htA
        have hsum' : sumActiveOps curNodes (nextActive ++ [getN subActive 0]) =
            sumActivePrefix curNodes active endPos + accOps := by
          rw [sumActiveOps_append, sumActiveOps_singleton, hsub0, hend1, sumActivePrefix, hsumEq]
          omega
        exact ih (active.length - endPos) (by omega) endPos curNodes
          (nextActive ++ [getN subActive 0]) nb' accOps (accChunks + 1)
          hendLe (fun _ => by simp) hwf hallSpans
          (by simpa [nb'] using hnextBounds'.1) hnextBounds'.2.1
          (by simpa [nb'] using hnextBounds'.2.2.1)
          (by simpa [nb'] using hnextBounds'.2.2.2) hsp' hsum' rfl
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
        have hcntGe2 : cnt ≥ 2 := by
          have hne : cnt ≠ 1 := by
            intro heq
            dsimp only [cnt, endPos] at heq
            exact h1 (by simp [heq])
          omega
        let subBounds := mkList (cnt + 1) (fun t => getN bounds (pos + t))
        have hsubBounds_get : ∀ t, t ≤ cnt → getN subBounds t = getN bounds (pos + t) := by
          intro t ht
          exact getN_mkList (cnt + 1) (fun t => getN bounds (pos + t)) t (by omega)
        have hsubDims_len : subDims.length = cnt + 1 := mkList_length (cnt + 1) _
        have hsubDims_get : ∀ t, t ≤ cnt → getN subDims t = getN dims (getN bounds (pos + t)) := by
          intro t ht
          dsimp only [subDims]
          rw [getN_mkList (cnt + 1) _ t (by omega)]
          by_cases htc : t < cnt
          · simp only [htc, ↓reduceIte]
            rw [hsubActive_get t htc]
            exact (hallSpans (pos + t) (by omega)).2.2.2.2.1
          · simp only [htc, ↓reduceIte]
            have htEq : t = cnt := by omega
            subst htEq
            rw [hsubActive_get (cnt - 1) (by omega)]
            have hsp := hallSpans (pos + (cnt - 1)) (by omega)
            have hmono := hbounds_mono (pos + (cnt - 1)) (by omega)
            have hidx : pos + (cnt - 1) + 1 = pos + cnt := by omega
            have hsub1 : getN bounds (pos + (cnt - 1) + 1) - 1 + 1 = getN bounds (pos + cnt) := by
              rw [hidx] at hmono ⊢; omega
            simpa [hsub1] using hsp.2.2.2.2.2.1
        have hbigSub : ∀ i j, i < j → j < subDims.length - 1 →
            optCost (getN subDims) i j < bigCost := by
          apply hbig subDims (by omega)
          intro t ht
          refine ⟨getN bounds (pos + t), ?_, hsubDims_get t (by omega)⟩
          have hle := hbounds_le_N (pos + t) (by omega)
          omega
        have hdp := solveWindowDPWithBig_correct subDims bigCost (by omega) hbigSub
        let dp := solveWindowDPWithBig subDims bigCost
        have hdpM : dp.m = cnt := by
          have := hdp.1
          simp only [dp] at this ⊢
          omega
        have hsplitEq : ∀ a b, a < b → b < cnt →
            getN dp.split (a * cnt + b) = optSplit (getN subDims) a b := by
          intro a b hab hbc
          have hinv := hdp.2.2.2.2 a b hab (by omega) (by omega)
          have hlen1 : subDims.length - 1 = cnt := by omega
          simpa [dp, hlen1] using hinv
        have hbuilt := buildWindowTree_sound dims subActive subDims dp.split subBounds cnt
          hsubDims_len
          (fun t ht => by
            rw [hsubBounds_get t (by omega), hsubBounds_get (t + 1) (by omega)]
            have hidx : pos + (t + 1) = pos + t + 1 := by omega
            rw [hidx]
            exact hbounds_mono (pos + t) (by omega))
          (by
            rw [hsubBounds_get cnt (Nat.le_refl _)]
            have := hbounds_le_N (pos + cnt) (by omega)
            omega)
          (fun t ht => by rw [hsubDims_get t ht, hsubBounds_get t ht])
          hsplitEq
          (i := 0) (j := cnt - 1) (nodes := curNodes)
          (Nat.zero_le _) (by omega) hwf
          (fun t _ ht2 => by
            rw [hsubActive_get t (by omega), hsubBounds_get t (by omega),
              hsubBounds_get (t + 1) (by omega)]
            have hidx : pos + (t + 1) = pos + t + 1 := by omega
            rw [hidx]
            exact hallSpans (pos + t) (by omega))
        let built := buildWindowTree subActive subDims dp.split dp.m 0 (cnt - 1) curNodes
        have hbuilt' :
            ArenaExtends curNodes built.nodes ∧
            ArenaWF dims built.nodes ∧
            NodeSpan dims built.nodes built.root (getN bounds pos) (getN bounds endPos - 1) ∧
            built.ops = optCost (getN subDims) 0 (cnt - 1) ∧
            nodeTotalOps built.nodes built.root =
              sumActiveSliceOps curNodes subActive 0 (cnt - 1) + built.ops := by
          have hsb0 : getN subBounds 0 = getN bounds pos := by
            simpa using hsubBounds_get 0 (Nat.zero_le _)
          have hsbEnd : getN subBounds (cnt - 1 + 1) = getN bounds endPos := by
            have hc1 : cnt - 1 + 1 = cnt := by omega
            have hc2 : pos + cnt = endPos := by omega
            rw [hc1, hsubBounds_get cnt (Nat.le_refl _), hc2]
          simpa [built, hdpM, hsb0, hsbEnd] using hbuilt
        rcases hbuilt' with ⟨hextB, hwfB, hspanB, _hopsB, htotB⟩
        let nb' := nextBounds ++ [getN bounds endPos]
        have hsp' : ∀ t, t < (nextActive ++ [built.root]).length →
            NodeSpan dims built.nodes (getN (nextActive ++ [built.root]) t)
              (getN nb' t) (getN nb' (t + 1) - 1) := by
          intro t ht
          simp only [List.length_append, List.length_singleton] at ht
          by_cases hlast : t = nextActive.length
          · subst hlast
            have hgAct : getN (nextActive ++ [built.root]) nextActive.length = built.root := by
              simp [getN, List.getD_eq_getElem?_getD]
            have ht1 : nextActive.length < nextBounds.length := by omega
            have hg1 : getN nb' nextActive.length = getN bounds pos := by
              rw [← hnbEnd]
              simp [nb', getN, List.getD_eq_getElem?_getD, List.getElem?_append_left ht1]
            have hg2 : getN nb' (nextActive.length + 1) = getN bounds endPos := by
              have heq : nextActive.length + 1 = nextBounds.length := by omega
              rw [heq]
              simp [nb', getN, List.getD_eq_getElem?_getD]
            rw [hgAct, hg1, hg2]
            exact hspanB
          · have htA : t < nextActive.length := by omega
            have ht1 : t < nextBounds.length := by omega
            have ht2 : t + 1 < nextBounds.length := by omega
            have hgAct : getN (nextActive ++ [built.root]) t = getN nextActive t := by
              simp [getN, List.getD_eq_getElem?_getD, List.getElem?_append_left htA]
            have hg1 : getN nb' t = getN nextBounds t := by
              simp [nb', getN, List.getD_eq_getElem?_getD, List.getElem?_append_left ht1]
            have hg2 : getN nb' (t + 1) = getN nextBounds (t + 1) := by
              simp [nb', getN, List.getD_eq_getElem?_getD, List.getElem?_append_left ht2]
            rw [hgAct, hg1, hg2]
            exact (hnbSpans t htA).extends hextB
        have hprefExt : ∀ k, k ≤ active.length →
            sumActivePrefix built.nodes active k = sumActivePrefix curNodes active k := by
          intro k hk
          induction k with
          | zero => rfl
          | succ u ihu =>
            simp only [sumActivePrefix]
            rw [ihu (by omega),
              nodeTotalOps_extends hextB _ (hallSpans u (by omega)).1]
        have hsumNextExt : sumActiveOps built.nodes nextActive = sumActiveOps curNodes nextActive := by
          apply sumActiveOps_extends hextB
          intro i hi
          exact (hnbSpans i hi).1
        have hsumStep : sumActiveOps built.nodes (nextActive ++ [built.root]) =
            sumActivePrefix built.nodes active endPos + (accOps + built.ops) := by
          rw [sumActiveOps_append, sumActiveOps_singleton, hsumNextExt, hsumEq, htotB,
            hprefExt endPos hendLe]
          have hslice := sumActivePrefix_slice curNodes active pos cnt hcntGe1
          have hendEq : pos + cnt = endPos := by omega
          rw [hendEq] at hslice
          dsimp only [subActive] at htotB ⊢
          rw [hslice]
          omega
        have hih := ih (active.length - endPos) (by omega) endPos built.nodes
          (nextActive ++ [built.root]) nb' (accOps + built.ops) (accChunks + 1)
          hendLe (fun _ => by simp) hwfB
          (fun t ht => (hallSpans t ht).extends hextB)
          (by simpa [nb'] using hnextBounds'.1) hnextBounds'.2.1
          (by simpa [nb'] using hnextBounds'.2.2.1)
          (by simpa [nb'] using hnextBounds'.2.2.2) hsp' hsumStep rfl
        rcases hih with ⟨hextRest, hpartRest, hsumRest⟩
        refine ⟨hextB.trans hextRest, hpartRest, ?_⟩
        rw [hsumRest, hprefExt active.length (Nat.le_refl _)]
    · simp only [hlt, ↓reduceDIte]
      have hposEq : pos = active.length := by omega
      subst hposEq
      have hactPos' : nextActive.length > 0 := hnaPos hactPos
      exact ⟨ArenaExtends.refl curNodes,
        ⟨nextBounds, hwf, hactPos', hnbLen, hnb0, hnbEnd.trans hboundsN, hnbMono, hnbSpans⟩,
        hsumEq⟩

/-- One-level preservation theorem for `reduceOneLevelWithBig`. -/
theorem reduceOneLevelWithBig_preserves
    {dims : List Nat} {nodes : List ChainNode} {active bounds : List Nat}
    {maxWindow bigCost : Nat}
    (hW : maxWindow ≥ 1)
    (hdims : dims.length ≥ 2)
    (hbig : BigCostSafe dims bigCost)
    (hpart : ActivePartition dims nodes active bounds) :
    let res := reduceOneLevelWithBig active nodes maxWindow bigCost
    ArenaExtends nodes res.nodes ∧
    (∃ finBounds : List Nat, ActivePartition dims res.nodes res.active finBounds) ∧
    sumActiveOps res.nodes res.active = sumActiveOps nodes active + res.ops := by
  rcases hpart with ⟨hwf, hactPos, hblen, hb0, hbN, hbMono, hspans⟩
  have h := reduceChunksLoop_preserves dims active bounds maxWindow bigCost
    hW hdims hbig hactPos hblen hb0 hbN hbMono
    0 nodes [] [0] 0 0 (Nat.zero_le _) (fun h0 => by omega)
    hwf hspans rfl rfl (by rw [hb0]; rfl) (fun t ht => by simp at ht)
    (fun t ht => by simp at ht) (by simp [sumActiveOps, sumActivePrefix])
  rcases h with ⟨hext, hfin, hsum⟩
  rw [sumActivePrefix_eq_sumActiveOps] at hsum
  exact ⟨hext, hfin, hsum⟩

/-- Single-window exact global optimality: when `active.length ≤ maxWindow` (with `active.length ≥ 2`),
    `reduceOneLevelWithBig` executes a single chunk and its incremental ops equal the EXACT
    global `optCost` over the active frontier's dimension vector. -/
theorem reduceOneLevelWithBig_single_window_optimal
    {dims : List Nat} {nodes : List ChainNode} {active bounds : List Nat}
    {maxWindow bigCost : Nat}
    (hactGe2 : active.length ≥ 2)
    (hleW : active.length ≤ maxWindow)
    (hdims : dims.length ≥ 2)
    (hbig : BigCostSafe dims bigCost)
    (hpart : ActivePartition dims nodes active bounds) :
    let res := reduceOneLevelWithBig active nodes maxWindow bigCost
    let frontierDims := mkList (active.length + 1) (fun t => getN dims (getN bounds t))
    res.active.length = 1 ∧
    res.chunks = 1 ∧
    res.ops = optCost (getN frontierDims) 0 (active.length - 1) ∧
    ∀ t, ValidTree 0 (active.length - 1) t → res.ops ≤ treeCost (getN frontierDims) t := by
  rcases hpart with ⟨hwf, _hactPos, hblen, hb0, hbN, hbMono, hspans⟩
  have hW1 : maxWindow ≥ 1 := by omega
  have hlen := reduceOneLevelWithBig_length active nodes maxWindow bigCost hW1
  have hc1 : ceilDiv active.length maxWindow = 1 := ceilDiv_eq_one_of_le (by omega) hleW
  -- Unfold one step of `reduceChunksLoop` at `pos = 0`
  have hbounds_lt : ∀ a b, a < b → b ≤ active.length → getN bounds a < getN bounds b := by
    intro a b hab hb
    induction b with
    | zero => omega
    | succ b' ihb =>
      by_cases heq : a = b'
      · subst heq; exact hbMono a (by omega)
      · exact Nat.lt_trans (ihb (by omega) (by omega)) (hbMono b' (by omega))
  have hbounds_le_N : ∀ t, t ≤ active.length → getN bounds t ≤ dims.length - 1 := by
    intro t ht
    by_cases heq : t = active.length
    · subst heq; omega
    · have h := hbounds_lt t active.length (by omega) (Nat.le_refl _)
      omega
  have hpos0 : 0 < active.length := by omega
  have hnotLt : ¬ (0 + maxWindow < active.length) := by omega
  have hne1 : (active.length - 0 == 1) = false := by
    simp [beq_eq_false_iff_ne]; omega
  let subActive := mkList active.length (fun t => getN active (0 + t))
  let subDims := mkList (active.length + 1) (fun t =>
    if t < active.length then
      (getNode nodes (getN subActive t)).rows
    else
      (getNode nodes (getN subActive (active.length - 1))).cols)
  let frontierDims := mkList (active.length + 1) (fun t => getN dims (getN bounds t))
  have hsubActive_get : ∀ t, t < active.length → getN subActive t = getN active t := by
    intro t ht
    have h := getN_mkList active.length (fun t => getN active (0 + t)) t ht
    simpa [subActive] using h
  have hsubDims_eq : subDims = frontierDims := by
    apply list_eq_of_length_and_getD 0
    · simp [subDims, frontierDims, mkList_length]
    · intro t ht
      have ht' : t < active.length + 1 := by simpa [subDims, mkList_length] using ht
      simp only [subDims, frontierDims]
      rw [mkList_getD _ _ 0 t ht', mkList_getD _ _ 0 t ht']
      by_cases htc : t < active.length
      · simp only [htc, ↓reduceIte, hsubActive_get t htc]
        exact (hspans t htc).2.2.2.2.1
      · simp only [htc, ↓reduceIte]
        have htEq : t = active.length := by omega
        subst htEq
        rw [hsubActive_get (active.length - 1) (by omega)]
        have hsp := hspans (active.length - 1) (by omega)
        have hmono := hbMono (active.length - 1) (by omega)
        have hidx1 : active.length - 1 + 1 = active.length := by omega
        have hsub1 : getN bounds (active.length - 1 + 1) - 1 + 1 = getN bounds active.length := by
          rw [hidx1] at hmono ⊢; omega
        simpa [hsub1] using hsp.2.2.2.2.2.1
  have hbigSub : ∀ i j, i < j → j < subDims.length - 1 →
      optCost (getN subDims) i j < bigCost := by
    apply hbig subDims (by simp [subDims, mkList_length]; omega)
    intro t ht
    rw [hsubDims_eq]
    have ht' : t < active.length + 1 := by simpa [subDims, mkList_length] using ht
    refine ⟨getN bounds t, ?_, ?_⟩
    · have := hbounds_le_N t (by omega); omega
    · exact getN_mkList (active.length + 1) (fun t => getN dims (getN bounds t)) t ht'
  have hdp := solveWindowDPWithBig_correct subDims bigCost
    (by simp [subDims, mkList_length]; omega) hbigSub
  let dp := solveWindowDPWithBig subDims bigCost
  have hdpM : dp.m = active.length := by
    have := hdp.1
    simp only [dp, subDims, mkList_length] at this ⊢
    omega
  have hsplitEq : ∀ a b, a < b → b < active.length →
      getN dp.split (a * active.length + b) = optSplit (getN subDims) a b := by
    intro a b hab hbc
    have hinv := hdp.2.2.2.2 a b hab (by simp [subDims, mkList_length]; omega)
      (by simp [subDims, mkList_length]; omega)
    have hlen1 : subDims.length - 1 = active.length := by simp [subDims, mkList_length]
    simpa [dp, hlen1] using hinv
  have hbuilt := buildWindowTree_sound dims subActive subDims dp.split bounds active.length
    (mkList_length _ _) hbMono (by omega)
    (fun t ht => by
      rw [hsubDims_eq]
      exact getN_mkList (active.length + 1) (fun t => getN dims (getN bounds t)) t (by omega))
    hsplitEq
    (i := 0) (j := active.length - 1) (nodes := nodes)
    (Nat.zero_le _) (by omega) hwf
    (fun t _ ht2 => by
      rw [hsubActive_get t (by omega)]
      exact hspans t (by omega))
  have hopsEq : (reduceOneLevelWithBig active nodes maxWindow bigCost).ops =
      optCost (getN frontierDims) 0 (active.length - 1) := by
    simp only [reduceOneLevelWithBig]
    rw [reduceChunksLoop]
    simp only [hpos0, ↓reduceDIte, hW1, ↓reduceIte, hnotLt, hne1, Bool.false_eq_true]
    rw [reduceChunksLoop]
    simp only [Nat.lt_irrefl, ↓reduceDIte, Nat.zero_add, Nat.sub_zero]
    have hbo := hbuilt.2.2.2.1
    have hsubActEq : (mkList active.length fun t => getN active t) = subActive := by
      simp [subActive]
    rw [hsubActEq]
    change (buildWindowTree subActive subDims dp.split dp.m 0 (active.length - 1) nodes).ops =
        optCost (getN frontierDims) 0 (active.length - 1)
    rw [hdpM, hbo, hsubDims_eq]
  refine ⟨by rw [hlen.1, hc1], by rw [hlen.2, hc1], hopsEq, ?_⟩
  intro t hvt
  rw [hopsEq]
  exact optCost_le_any_validTree (getN frontierDims) hvt

/-! ### Multi-Level Planner (`plan_matrix_chain_windowed` & `plan_matrix_chain`) -/

/-- Result of the multi-level reduction loop in `plan_matrix_chain_windowed`. -/
structure PlanLoopRes where
  act : List Nat
  nds : List ChainNode
  ops : Nat
  chunks : Nat
  deriving DecidableEq, Repr

/-- Multi-level reduction loop mirroring lines 232–243 of `matrix_chain.zed`.
    Terminates unconditionally by strict decrease of `act.length` when `maxWindow ≥ 2`. -/
def planLoop (act : List Nat) (nds : List ChainNode) (ops chunks maxWindow bigCost : Nat) :
    PlanLoopRes :=
  if _h : act.length > 1 ∧ maxWindow ≥ 2 then
    let step := reduceOneLevelWithBig act nds maxWindow bigCost
    planLoop step.active step.nodes (ops + step.ops) (chunks + step.chunks) maxWindow bigCost
  else
    { act := act, nds := nds, ops := ops, chunks := chunks }
termination_by act.length
decreasing_by exact reduceOneLevelWithBig_length_lt act nds maxWindow bigCost _h.1 _h.2

/-- Multi-level loop invariant preservation and convergence theorem. -/
theorem planLoop_sound
    {dims : List Nat} {maxWindow bigCost : Nat}
    (hW : maxWindow ≥ 2)
    (hdims : dims.length ≥ 2)
    (hbig : BigCostSafe dims bigCost) :
    ∀ act nds bounds ops chunks,
      ActivePartition dims nds act bounds →
      sumActiveOps nds act = ops →
      let fin := planLoop act nds ops chunks maxWindow bigCost
      ArenaWF dims fin.nds ∧
      fin.act.length = 1 ∧
      NodeSpan dims fin.nds (getN fin.act 0) 0 (dims.length - 2) ∧
      fin.ops = nodeTotalOps fin.nds (getN fin.act 0) := by
  intro act nds bounds ops chunks hpart hsum
  induction hlen : act.length using Nat.strongRecOn
      generalizing act nds bounds ops chunks with
  | ind n ih =>
    rw [planLoop]
    by_cases hcond : act.length > 1 ∧ maxWindow ≥ 2
    · simp only [hcond, and_self, ↓reduceDIte]
      have hstep := reduceOneLevelWithBig_preserves (maxWindow := maxWindow) (by omega) hdims hbig hpart
      rcases hstep with ⟨_hext, ⟨finBounds, hpart'⟩, hsum'⟩
      have hlt := reduceOneLevelWithBig_length_lt act nds maxWindow bigCost hcond.1 hcond.2
      rw [hsum] at hsum'
      exact ih _ (by rw [← hlen]; exact hlt) _ _ finBounds _ _ hpart' hsum' rfl
    · simp only [hcond, ↓reduceDIte]
      have hlen1 : act.length = 1 := by
        have := hpart.2.1
        omega
      rcases hpart with ⟨hwf, _, _, hb0, hbN, _, hspans⟩
      have hsp0 := hspans 0 (by omega)
      rw [hb0, show (0 : Nat) + 1 = act.length by omega, hbN] at hsp0
      have hsub : dims.length - 1 - 1 = dims.length - 2 := by omega
      rw [hsub] at hsp0
      have hsum1 : nodeTotalOps nds (getN act 0) = ops := by
        cases act with
        | nil => simp at hlen1
        | cons x xs =>
          cases xs with
          | nil => simpa [sumActiveOps, getN] using hsum
          | cons _ _ => simp at hlen1
      exact ⟨hwf, hlen1, hsp0, hsum1.symm⟩

/-- Fail-closed error union mirroring `type MatrixChainErr` in `matrix_chain.zed`. -/
inductive MatrixChainErr where
  | invalidDims
  | invalidWindow
  | emptyChain
  | dimMismatch
  deriving DecidableEq, Repr

/-- Builds initial leaf arena for `n` matrices from `dims`. -/
def initLeaves (dims : List Nat) (n : Nat) : List ChainNode :=
  mkList n fun i =>
    { isLeaf := true, matIdx := i, left := 0, right := 0,
      rows := getN dims i, mid := 0, cols := getN dims (i + 1), ops := 0 }

theorem initLeaves_partition (dims : List Nat) (hdims : dims.length ≥ 2) :
    let n := dims.length - 1
    let leaves := initLeaves dims n
    let initActive := mkList n (fun i => i)
    let initBounds := mkList (n + 1) (fun i => i)
    ActivePartition dims leaves initActive initBounds ∧
    sumActiveOps leaves initActive = 0 := by
  let n := dims.length - 1
  let leaves := initLeaves dims n
  let initActive := mkList n (fun i => i)
  let initBounds := mkList (n + 1) (fun i => i)
  have hnPos : n > 0 := by omega
  have hleaves_len : leaves.length = n := mkList_length n _
  have hleaves_get : ∀ i, i < n →
      getNode leaves i =
        { isLeaf := true, matIdx := i, left := 0, right := 0,
          rows := getN dims i, mid := 0, cols := getN dims (i + 1), ops := 0 } := by
    intro i hi
    exact getNode_mkList n _ i hi
  have hwf : ArenaWF dims leaves := by
    intro idx hidx
    have hidx' : idx < n := by omega
    rw [hleaves_get idx hidx']
    simp only [↓reduceIte]
    exact ⟨by omega, trivial, trivial, trivial⟩
  have hspans : ∀ t, t < initActive.length →
      NodeSpan dims leaves (getN initActive t) (getN initBounds t) (getN initBounds (t + 1) - 1) := by
    intro t ht
    have ht' : t < n := by simpa [initActive, mkList_length] using ht
    have hga : getN initActive t = t := getN_mkList n (fun i => i) t ht'
    have hgb1 : getN initBounds t = t := getN_mkList (n + 1) (fun i => i) t (by omega)
    have hgb2 : getN initBounds (t + 1) = t + 1 := getN_mkList (n + 1) (fun i => i) (t + 1) (by omega)
    rw [hga, hgb1, hgb2, Nat.add_sub_cancel]
    have hnt : nodeTree leaves t = .leaf t := by
      rw [nodeTree_unfold, hleaves_get t ht']
      simp
    have hno : nodeTotalOps leaves t = 0 := by
      rw [nodeTotalOps_unfold, hleaves_get t ht']
      simp
    refine ⟨by omega, Nat.le_refl t, by omega, ?_, ?_, ?_, ?_⟩
    · rw [hnt]; exact ValidTree.leaf t
    · rw [hleaves_get t ht']
    · rw [hleaves_get t ht']
    · rw [hno, hnt]; rfl
  have hpart : ActivePartition dims leaves initActive initBounds := by
    refine ⟨hwf, by simpa [initActive, mkList_length] using hnPos,
      by simp [initActive, initBounds, mkList_length],
      getN_mkList (n + 1) (fun i => i) 0 (by omega),
      ?_, ?_, hspans⟩
    · rw [show initActive.length = n from mkList_length n _]
      exact getN_mkList (n + 1) (fun i => i) n (by omega)
    · intro t ht
      have ht' : t < n := by simpa [initActive, mkList_length] using ht
      rw [getN_mkList (n + 1) (fun i => i) t (by omega),
          getN_mkList (n + 1) (fun i => i) (t + 1) (by omega)]
      omega
  have hsum : sumActiveOps leaves initActive = 0 := by
    rw [← sumActivePrefix_eq_sumActiveOps]
    have hgen : ∀ k, k ≤ n → sumActivePrefix leaves initActive k = 0 := by
      intro k hk
      induction k with
      | zero => rfl
      | succ u ihu =>
        simp only [sumActivePrefix, ihu (by omega), Nat.zero_add]
        have hga : getN initActive u = u := getN_mkList n (fun i => i) u (by omega)
        rw [hga, nodeTotalOps_unfold, hleaves_get u (by omega)]
        simp
    simpa [initActive, mkList_length] using hgen n (Nat.le_refl n)
  exact ⟨hpart, hsum⟩

/-- Complete windowed planner mirroring `plan_matrix_chain_windowed` (lines 203–254 of `matrix_chain.zed`). -/
def planMatrixChainWindowedWithBig (dims : List Nat) (maxWindow bigCost : Nat) :
    Except MatrixChainErr ChainPlan :=
  if !dimsValid dims then
    .error .invalidDims
  else if maxWindow < 2 || maxWindow > MAX_CHAIN_WINDOW then
    .error .invalidWindow
  else
    let n := dims.length - 1
    let ltr := leftToRightOps (getN dims) n
    let leaves := initLeaves dims n
    let initActive := mkList n (fun i => i)
    if n == 1 then
      .ok {
        nodes := leaves, root := 0, totalOps := 0, leftToRightOps := 0,
        windowLimit := maxWindow, chunkCount := 1
      }
    else
      let fin := planLoop initActive leaves 0 0 maxWindow bigCost
      .ok {
        nodes := fin.nds, root := getN fin.act 0, totalOps := fin.ops,
        leftToRightOps := ltr, windowLimit := maxWindow, chunkCount := fin.chunks
      }

def planMatrixChainWindowed (dims : List Nat) (maxWindow : Nat) :
    Except MatrixChainErr ChainPlan :=
  planMatrixChainWindowedWithBig dims maxWindow BIG_COST

/-- Production default planner with `MAX_CHAIN_WINDOW = 50` (mirrors `plan_matrix_chain`). -/
def planMatrixChain (dims : List Nat) : Except MatrixChainErr ChainPlan :=
  planMatrixChainWindowed dims MAX_CHAIN_WINDOW

/-- End-to-End Algebraic Soundness & Exact Cost Conservation Theorem for `planMatrixChainWindowedWithBig`:
    For any valid dimension-compatible matrix chain `mats` (`dimsValid dims = true`),
    any valid window `2 ≤ maxWindow ≤ 50`, and safe `bigCost`:
    1. Planning succeeds with `.ok plan`,
    2. `plan.nodes` is `ArenaWF dims`,
    3. Evaluating `plan` on `mats` produces the EXACT same `IntMat` as left-to-right multiplication
       `evalLeftToRight mats 0 (mats.length - 1)`,
    4. `plan.totalOps = treeCost (getN dims) (nodeTree plan.nodes plan.root) = nodeTotalOps plan.nodes plan.root`. -/
theorem planMatrixChainWindowedWithBig_sound
    {dims : List Nat} {mats : List IntMat} {maxWindow bigCost : Nat}
    (hc : ChainCompat dims mats)
    (hWlo : maxWindow ≥ 2) (hWhi : maxWindow ≤ MAX_CHAIN_WINDOW)
    (hbig : BigCostSafe dims bigCost) :
    ∃ plan : ChainPlan,
      planMatrixChainWindowedWithBig dims maxWindow bigCost = .ok plan ∧
      ArenaWF dims plan.nodes ∧
      ValidTree 0 (mats.length - 1) (nodeTree plan.nodes plan.root) ∧
      evalNode plan.nodes plan.root mats = evalLeftToRight mats 0 (mats.length - 1) ∧
      plan.totalOps = treeCost (getN dims) (nodeTree plan.nodes plan.root) ∧
      plan.totalOps = nodeTotalOps plan.nodes plan.root := by
  have hdv : dimsValid dims = true := hc.dims_valid
  have hdimsLen : dims.length ≥ 2 := by
    have := hc.1; have := hc.2.1; omega
  have hWok : (maxWindow < 2 || maxWindow > MAX_CHAIN_WINDOW) = false := by
    simp [Bool.or_eq_false_iff]; omega
  have hinit := initLeaves_partition dims hdimsLen
  rcases hinit with ⟨hpart0, hsum0⟩
  simp only [planMatrixChainWindowedWithBig, hdv, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hWok]
  by_cases hn1 : (dims.length - 1 == 1) = true
  · simp only [hn1, ↓reduceIte]
    have hm1 : mats.length = 1 := by
      have : dims.length - 1 = 1 := by simpa [beq_iff_eq] using hn1
      have := hc.2.1; omega
    have hsp0 := hpart0.2.2.2.2.2.2 0 (by simp [mkList_length]; omega)
    have hga : getN (mkList (dims.length - 1) (fun i => i)) 0 = 0 :=
      getN_mkList (dims.length - 1) (fun i => i) 0 (by omega)
    have hgb0 : getN (mkList (dims.length - 1 + 1) (fun i => i)) 0 = 0 :=
      getN_mkList (dims.length - 1 + 1) (fun i => i) 0 (by omega)
    have hgb1 : getN (mkList (dims.length - 1 + 1) (fun i => i)) 1 = 1 :=
      getN_mkList (dims.length - 1 + 1) (fun i => i) 1 (by omega)
    rw [hga, hgb0, hgb1] at hsp0
    have hvt : ValidTree 0 (mats.length - 1) (nodeTree (initLeaves dims (dims.length - 1)) 0) := by
      simpa [hm1] using hsp0.2.2.2.1
    have heval : evalNode (initLeaves dims (dims.length - 1)) 0 mats =
        evalLeftToRight mats 0 (mats.length - 1) := by
      rw [evalNode_eq_evalTree hpart0.1 mats 0 hsp0.1]
      exact evalTree_eq_evalLeftToRight hc hvt (by omega)
    have hops0 : nodeTotalOps (initLeaves dims (dims.length - 1)) 0 = 0 := by
      have htc : treeCost (getN dims) (nodeTree (initLeaves dims (dims.length - 1)) 0) = 0 := by
        have hnt : nodeTree (initLeaves dims (dims.length - 1)) 0 = .leaf 0 := by
          rw [nodeTree_unfold]
          rw [show getNode (initLeaves dims (dims.length - 1)) 0 =
            { isLeaf := true, matIdx := 0, left := 0, right := 0,
              rows := getN dims 0, mid := 0, cols := getN dims 1, ops := 0 } from
            getNode_mkList (dims.length - 1) _ 0 (by omega)]
          simp
        rw [hnt]; rfl
      rw [hsp0.2.2.2.2.2.2, htc]
    exact ⟨_, rfl, hpart0.1, hvt, heval, by rw [← hsp0.2.2.2.2.2.2, hops0], hops0.symm⟩
  · simp only [hn1, Bool.false_eq_true, ↓reduceIte]
    have hfin := planLoop_sound hWlo hdimsLen hbig _ _ _ 0 0 hpart0 hsum0
    rcases hfin with ⟨hwfFin, _hact1, hspFin, hopsFin⟩
    have hmEq : dims.length - 2 = mats.length - 1 := by
      have := hc.2.1; omega
    have hvt : ValidTree 0 (mats.length - 1)
        (nodeTree (planLoop (mkList (dims.length - 1) (fun i => i))
          (initLeaves dims (dims.length - 1)) 0 0 maxWindow bigCost).nds
          (getN (planLoop (mkList (dims.length - 1) (fun i => i))
            (initLeaves dims (dims.length - 1)) 0 0 maxWindow bigCost).act 0)) := by
      simpa [hmEq] using hspFin.2.2.2.1
    have heval := evalNode_eq_evalTree hwfFin mats _ hspFin.1
    rw [evalTree_eq_evalLeftToRight hc hvt (by have := hc.1; omega)] at heval
    refine ⟨_, rfl, hwfFin, hvt, heval, ?_, hopsFin⟩
    rw [hopsFin, hspFin.2.2.2.2.2.2]

/-- Single-Window Global Optimality Theorem (for chains of length `n ≤ maxWindow`,
    in particular `n ≤ 50` under `planMatrixChain`):
    `plan.totalOps = optCost (getN dims) 0 (n - 1) ≤ treeCost (getN dims) t` for EVERY
    valid parenthesization `t` of the entire matrix chain, and `plan.totalOps ≤ plan.leftToRightOps`. -/
theorem planMatrixChainWindowedWithBig_le_window_global_optimal
    {dims : List Nat} {maxWindow bigCost : Nat}
    (hdv : dimsValid dims = true)
    (hWlo : maxWindow ≥ 2) (hWhi : maxWindow ≤ MAX_CHAIN_WINDOW)
    (hleW : dims.length - 1 ≤ maxWindow)
    (hbig : BigCostSafe dims bigCost) :
    ∃ plan : ChainPlan,
      planMatrixChainWindowedWithBig dims maxWindow bigCost = .ok plan ∧
      plan.chunkCount = 1 ∧
      plan.totalOps = optCost (getN dims) 0 (dims.length - 2) ∧
      (∀ t, ValidTree 0 (dims.length - 2) t → plan.totalOps ≤ treeCost (getN dims) t) ∧
      plan.totalOps ≤ plan.leftToRightOps := by
  have hdimsLen : dims.length ≥ 2 := ((dimsValid_iff dims).mp hdv).1
  have hWok : (maxWindow < 2 || maxWindow > MAX_CHAIN_WINDOW) = false := by
    simp [Bool.or_eq_false_iff]; omega
  simp only [planMatrixChainWindowedWithBig, hdv, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hWok]
  by_cases hn1 : (dims.length - 1 == 1) = true
  · simp only [hn1, ↓reduceIte]
    have heq0 : dims.length - 2 = 0 := by
      have : dims.length - 1 = 1 := by simpa [beq_iff_eq] using hn1
      omega
    refine ⟨_, rfl, rfl, ?_, ?_, Nat.le_refl 0⟩
    · rw [heq0]; simp
    · intro t _; exact Nat.zero_le _
  · simp only [hn1, Bool.false_eq_true, ↓reduceIte]
    have hnGe2 : dims.length - 1 ≥ 2 := by
      have hne : dims.length - 1 ≠ 1 := by intro h; apply hn1; simp [h]
      omega
    have hinit := initLeaves_partition dims hdimsLen
    rcases hinit with ⟨hpart0, _hsum0⟩
    let n := dims.length - 1
    let initActive := mkList n (fun i => i)
    let leaves := initLeaves dims n
    let initBounds := mkList (n + 1) (fun i => i)
    have hactLen : initActive.length = n := mkList_length n _
    have hsingle := reduceOneLevelWithBig_single_window_optimal
      (by omega : initActive.length ≥ 2) (by omega : initActive.length ≤ maxWindow)
      hdimsLen hbig hpart0
    rcases hsingle with ⟨hact1, hchk1, hopsOpt, _hoptAll⟩
    -- One step of `planLoop` terminates immediately because `step.active.length = 1`
    have hloopEq : planLoop initActive leaves 0 0 maxWindow bigCost =
        let step := reduceOneLevelWithBig initActive leaves maxWindow bigCost
        { act := step.active, nds := step.nodes, ops := step.ops, chunks := step.chunks } := by
      rw [planLoop]
      have hc1 : initActive.length > 1 ∧ maxWindow ≥ 2 := ⟨by omega, hWlo⟩
      simp only [hc1, and_self, ↓reduceDIte, Nat.zero_add]
      rw [planLoop]
      have hact1' : (reduceOneLevelWithBig initActive leaves maxWindow bigCost).active.length = 1 :=
        hact1
      have hc2 : ¬ ((reduceOneLevelWithBig initActive leaves maxWindow bigCost).active.length > 1 ∧
          maxWindow ≥ 2) := by omega
      simp [hc2]
    have hfrontCon : ∀ t, 0 ≤ t → t ≤ (dims.length - 2) + 1 →
        getN (mkList (initActive.length + 1) (fun t => getN dims (getN initBounds t))) t =
        getN dims t := by
      intro t _ ht
      have ht' : t < initActive.length + 1 := by omega
      have hgb : getN initBounds t = t := getN_mkList (n + 1) (fun i => i) t (by omega)
      rw [getN_mkList (initActive.length + 1) (fun t => getN dims (getN initBounds t)) t ht', hgb]
    have hopsEq : (reduceOneLevelWithBig initActive leaves maxWindow bigCost).ops =
        optCost (getN dims) 0 (dims.length - 2) := by
      have hsub : initActive.length - 1 = dims.length - 2 := by omega
      have hopsOpt' : (reduceOneLevelWithBig initActive leaves maxWindow bigCost).ops =
          optCost (getN (mkList (initActive.length + 1) (fun t => getN dims (getN initBounds t)))) 0
            (initActive.length - 1) := hopsOpt
      rw [hopsOpt', hsub]
      exact optCost_congr hfrontCon
    have hchkFin : (planLoop initActive leaves 0 0 maxWindow bigCost).chunks = 1 := by
      rw [hloopEq]; exact hchk1
    have hopsFin : (planLoop initActive leaves 0 0 maxWindow bigCost).ops =
        optCost (getN dims) 0 (dims.length - 2) := by
      rw [hloopEq]; exact hopsEq
    refine ⟨_, rfl, hchkFin, hopsFin, ?_, ?_⟩
    · intro t hvt
      change (planLoop initActive leaves 0 0 maxWindow bigCost).ops ≤ treeCost (getN dims) t
      rw [hopsFin]
      exact optCost_le_any_validTree (getN dims) hvt
    · change (planLoop initActive leaves 0 0 maxWindow bigCost).ops ≤
        leftToRightOps (getN dims) (dims.length - 1)
      rw [hopsFin]
      have hsub : dims.length - 1 - 1 = dims.length - 2 := by omega
      rw [← hsub]
      exact optCost_le_leftToRightOps (getN dims) (by omega)

/-! ============================================================================
    Part 6: Fail-Closed Validation & End-to-End `matMulChain` Soundness
    ============================================================================ -/

/-- Structural dimension extractor mirroring `mat_mul_chain_i64` validation loop. -/
def extractDimsFrom (prevCols : Nat) : List IntMat → Option (List Nat)
  | [] => some [prevCols]
  | m :: rest =>
    if m.isWF && m.rows == prevCols then
      match extractDimsFrom m.cols rest with
      | some ds => some (prevCols :: ds)
      | none => none
    else
      none

def extractChainDims : List IntMat → Except MatrixChainErr (List Nat)
  | [] => .error .emptyChain
  | m :: rest =>
    if m.isWF then
      match extractDimsFrom m.cols rest with
      | some ds => .ok (m.rows :: ds)
      | none => .error .dimMismatch
    else
      .error .dimMismatch

theorem extractDimsFrom_sound :
    ∀ (rest : List IntMat) (prevCols : Nat) (ds : List Nat),
      extractDimsFrom prevCols rest = some ds →
      ds.length = rest.length + 1 ∧
      getN ds 0 = prevCols ∧
      ∀ i, (hi : i < rest.length) →
        (rest[i]).WF ∧ (rest[i]).rows = getN ds i ∧ (rest[i]).cols = getN ds (i + 1) := by
  intro rest
  induction rest with
  | nil =>
    intro prevCols ds h
    simp only [extractDimsFrom, Option.some.injEq] at h
    subst h
    refine ⟨rfl, rfl, fun i hi => by simp at hi⟩
  | cons m tl ih =>
    intro prevCols ds h
    simp only [extractDimsFrom] at h
    split at h
    · rename_i hok
      simp only [Bool.and_eq_true, beq_iff_eq] at hok
      cases hrec : extractDimsFrom m.cols tl with
      | none => simp [hrec] at h
      | some ds' =>
        simp only [hrec, Option.some.injEq] at h
        subst h
        rcases ih m.cols ds' hrec with ⟨hlen', hd0', hmat'⟩
        refine ⟨by simp [hlen'], rfl, fun i hi => ?_⟩
        cases i with
        | zero =>
          refine ⟨(IntMat.isWF_iff m).mp hok.1, hok.2, ?_⟩
          simpa [getN] using hd0'.symm
        | succ j =>
          have hj : j < tl.length := Nat.lt_of_succ_lt_succ hi
          simpa [getN] using hmat' j hj
    · simp at h

theorem extractChainDims_sound {mats : List IntMat} {dims : List Nat}
    (h : extractChainDims mats = .ok dims) :
    ChainCompat dims mats := by
  cases mats with
  | nil => simp [extractChainDims] at h
  | cons m rest =>
    simp only [extractChainDims] at h
    split at h
    · rename_i hwf
      cases hrec : extractDimsFrom m.cols rest with
      | none => simp [hrec] at h
      | some ds =>
        simp only [hrec, Except.ok.injEq] at h
        subst h
        rcases extractDimsFrom_sound rest m.cols ds hrec with ⟨hlen', hd0', hmat'⟩
        refine ⟨Nat.zero_lt_succ _, by simp [hlen'], fun i hi => ?_⟩
        cases i with
        | zero =>
          refine ⟨(IntMat.isWF_iff m).mp hwf, rfl, ?_⟩
          simpa [getN] using hd0'.symm
        | succ j =>
          have hj : j < rest.length := Nat.lt_of_succ_lt_succ hi
          simpa [getN] using hmat' j hj
    · simp at h

/-- Complete end-to-end exact-integer matrix-chain multiplication mirroring
    `mat_mul_chain_i64` (lines 308–332 of `matrix_chain.zed`). -/
def matMulChainWithBig (mats : List IntMat) (maxWindow bigCost : Nat) :
    Except MatrixChainErr IntMat :=
  match extractChainDims mats with
  | .error e => .error e
  | .ok dims =>
    match planMatrixChainWindowedWithBig dims maxWindow bigCost with
    | .error .invalidDims => .error .dimMismatch
    | .error .invalidWindow => .error .invalidWindow
    | .error e => .error e
    | .ok plan => .ok (evalNode plan.nodes plan.root mats)

def matMulChain (mats : List IntMat) : Except MatrixChainErr IntMat :=
  matMulChainWithBig mats MAX_CHAIN_WINDOW BIG_COST

/-- Fail-Closed Rejection Theorems for `planMatrixChainWindowedWithBig` and `matMulChain`. -/
theorem planMatrixChain_rejects_short_dims {dims : List Nat} (h : dims.length < 2)
    (maxWindow bigCost : Nat) :
    planMatrixChainWindowedWithBig dims maxWindow bigCost = .error .invalidDims := by
  have hdv : dimsValid dims = false := by
    simp only [dimsValid, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    left; omega
  simp [planMatrixChainWindowedWithBig, hdv]

theorem planMatrixChain_rejects_zero_dim {dims : List Nat} {i : Nat}
    (hi : i < dims.length) (hz : getN dims i = 0) (maxWindow bigCost : Nat) :
    planMatrixChainWindowedWithBig dims maxWindow bigCost = .error .invalidDims := by
  have hdv : dimsValid dims = false := by
    by_cases h : dimsValid dims = true
    · have hpos := ((dimsValid_iff dims).mp h).2 i hi
      omega
    · cases hdv' : dimsValid dims
      · rfl
      · exact absurd hdv' h
  simp [planMatrixChainWindowedWithBig, hdv]

theorem planMatrixChain_rejects_invalid_window {dims : List Nat} {maxWindow bigCost : Nat}
    (hdv : dimsValid dims = true)
    (hbad : maxWindow < 2 ∨ maxWindow > MAX_CHAIN_WINDOW) :
    planMatrixChainWindowedWithBig dims maxWindow bigCost = .error .invalidWindow := by
  have hcond : (maxWindow < 2 || maxWindow > MAX_CHAIN_WINDOW) = true := by
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    exact hbad
  simp [planMatrixChainWindowedWithBig, hdv, hcond]

theorem matMulChain_rejects_empty :
    matMulChain [] = .error .emptyChain := rfl

theorem matMulChain_rejects_head_malformed {m : IntMat} {rest : List IntMat}
    (hbad : ¬ m.WF) :
    matMulChain (m :: rest) = .error .dimMismatch := by
  have hwf : m.isWF = false := by
    cases h : m.isWF
    · rfl
    · exact absurd ((IntMat.isWF_iff m).mp h) hbad
  simp [matMulChain, matMulChainWithBig, extractChainDims, hwf]

/-- End-to-End `matMulChainWithBig` Exact Algebraic Soundness Theorem:
    Whenever `extractChainDims mats = .ok dims`, `2 ≤ maxWindow ≤ 50`, and `BigCostSafe dims bigCost`,
    `matMulChainWithBig` returns `.ok (evalLeftToRight mats 0 (mats.length - 1))`. -/
theorem matMulChainWithBig_sound {mats : List IntMat} {dims : List Nat}
    {maxWindow bigCost : Nat}
    (hext : extractChainDims mats = .ok dims)
    (hWlo : maxWindow ≥ 2) (hWhi : maxWindow ≤ MAX_CHAIN_WINDOW)
    (hbig : BigCostSafe dims bigCost) :
    matMulChainWithBig mats maxWindow bigCost = .ok (evalLeftToRight mats 0 (mats.length - 1)) := by
  have hc : ChainCompat dims mats := extractChainDims_sound hext
  rcases planMatrixChainWindowedWithBig_sound hc hWlo hWhi hbig with
    ⟨plan, hplan, _, _, heval, _, _⟩
  simp [matMulChainWithBig, hext, hplan, heval]


/-! ============================================================================
    Part 7: Explicit Negative-Control Counterexample Theorems (`¬ ...`)
    ============================================================================ -/

/-- Closed-form evaluation helper for `optCost` on 2-matrix subranges `[i, i + 1]`. -/
theorem optCost_pair (d : Nat → Nat) (i : Nat) :
    optCost d i (i + 1) = d i * d (i + 1) * d (i + 2) := by
  rw [optCost_eq_bestSplit d (by omega)]
  simp [bestSplit]

/-- Closed-form evaluation helper for `optCost` on 3-matrix subranges `[0, 2]`. -/
theorem optCost_triple (d : Nat → Nat) :
    optCost d 0 2 =
      if d 0 * d 1 * d 2 + d 0 * d 2 * d 3 < d 1 * d 2 * d 3 + d 0 * d 1 * d 3 then
        d 0 * d 1 * d 2 + d 0 * d 2 * d 3
      else
        d 1 * d 2 * d 3 + d 0 * d 1 * d 3 := by
  rw [optCost_eq_bestSplit d (by decide)]
  simp only [bestSplit, optCost_diag, optCost_pair, Nat.zero_add, Nat.add_zero]
  split <;> rfl

/-- Closed-form evaluation helper for `optSplit` on 3-matrix subranges `[0, 2]`. -/
theorem optSplit_triple (d : Nat → Nat) :
    optSplit d 0 2 =
      if d 0 * d 1 * d 2 + d 0 * d 2 * d 3 < d 1 * d 2 * d 3 + d 0 * d 1 * d 3 then 1 else 0 := by
  simp only [optSplit, Nat.zero_lt_two, ↓reduceIte, bestSplit, optCost_diag, optCost_pair,
    Nat.zero_add, Nat.add_zero]
  split <;> rfl

/-- Negative Control 1 (Window-Lower-Bound Guard `maxWindow ≥ 2`):
    If `maxWindow = 1`, `reduceOneLevelWithBig` does NOT strictly decrease `active.length`
    on chains of length `≥ 2`, breaking multi-level termination. -/
theorem neg_ctrl_window_one_no_progress :
    ¬ (∀ (active : List Nat) (nodes : List ChainNode) (bigCost : Nat),
      active.length > 1 →
      (reduceOneLevelWithBig active nodes 1 bigCost).active.length < active.length) := by
  intro h
  have hbad := h [0, 1] [] BIG_COST (by decide)
  have hlen := (reduceOneLevelWithBig_length [0, 1] [] 1 BIG_COST (by decide)).1
  rw [hlen] at hbad
  simp [ceilDiv] at hbad

/-- Negative Control 2 (Window-Upper-Bound Guard `maxWindow ≤ 50`):
    Without a constant upper bound on window size, single-window `O(n^3)` DP work
    cannot be bounded by any linear function `C * n`. -/
theorem neg_ctrl_unbounded_window_exceeds_linear_dp :
    ¬ (∃ C : Nat, ∀ n : Nat, n * n * n ≤ C * n) := by
  rintro ⟨C, hC⟩
  have h := hC (C + 1)
  have hgt : C * (C + 1) < (C + 1) * (C + 1) * (C + 1) := by
    have h1 : C < (C + 1) * (C + 1) := by
      have : (C + 1) * (C + 1) = C * C + 2 * C + 1 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]
        omega
      omega
    exact Nat.mul_lt_mul_of_pos_right h1 (Nat.succ_pos C)
  omega

/-- Negative Control 3 (Matrix Well-Formedness & Dimension-Compatibility Guard):
    If a matrix violates `WF` (`data.length = rows * cols`) and dimension compatibility
    `A.cols = B.rows`, row-major `mulIntMat` is NOT associative: `(A * B) * C ≠ A * (B * C)`. -/
theorem neg_ctrl_malformed_dim_mismatch_breaks_assoc :
    ∃ A B C : IntMat,
      mulIntMat (mulIntMat A B) C ≠ mulIntMat A (mulIntMat B C) := by
  refine ⟨{ rows := 1, cols := 2, data := [1, 1] },
          { rows := 1, cols := 1, data := [2, 9] },
          { rows := 1, cols := 1, data := [3] }, ?_⟩
  decide

/-- Negative Control 4 (Positive-Dimension Guard `dimsValid`):
    A chain containing a zero dimension (e.g. `[10, 0, 10]`) has degenerate DP cost `0`,
    yet `planMatrixChain` must reject it fail-closed with `.error .invalidDims`. -/
theorem neg_ctrl_zero_dimension_rejected_fail_closed :
    optCost (getN [10, 0, 10]) 0 1 = 0 ∧
    planMatrixChain [10, 0, 10] = .error .invalidDims := by
  constructor
  · rw [optCost_pair]
    rfl
  · exact planMatrixChain_rejects_zero_dim (dims := [10, 0, 10]) (i := 1) (by decide) rfl
      MAX_CHAIN_WINDOW BIG_COST

/-- Negative Control 5 (`BigCostSafe` Sentinel Guard):
    If `bigCost` is too small (`bigCost ≤ optCost`), bottom-up `solveWindowDPWithBig`
    never updates `best_cost`/`best_k`, returning the corrupt sentinel cost (`1000 ≠ 2000`)
    and suboptimal split (`0 ≠ 1`). -/
theorem neg_ctrl_small_bigCost_corrupts_dp_optimality :
    let d : List Nat := [1, 100, 10, 100]
    let tbl := solveWindowDPWithBig d 1000
    getN tbl.cost (0 * 3 + 2) ≠ optCost (getN d) 0 2 ∧
    getN tbl.split (0 * 3 + 2) ≠ optSplit (getN d) 0 2 := by
  have hopt : optCost (getN [1, 100, 10, 100]) 0 2 = 2000 := by
    rw [optCost_triple]; rfl
  have hsp : optSplit (getN [1, 100, 10, 100]) 0 2 = 1 := by
    rw [optSplit_triple]; rfl
  have hc : getN (solveWindowDPWithBig [1, 100, 10, 100] 1000).cost (0 * 3 + 2) = 1000 := rfl
  have hs : getN (solveWindowDPWithBig [1, 100, 10, 100] 1000).split (0 * 3 + 2) = 0 := rfl
  dsimp only
  rw [hopt, hsp, hc, hs]
  decide

/-- Negative Control 6 (Necessity of DP over Naive Left-to-Right Parenthesization):
    On `dims = [100, 10, 100, 1]`, naive left-to-right takes `110,000` multiply-adds
    while optimal DP takes only `2,000` (55× fewer scalar operations). -/
theorem neg_ctrl_left_to_right_strictly_suboptimal :
    let d : List Nat := [100, 10, 100, 1]
    optCost (getN d) 0 2 < leftToRightOps (getN d) 3 := by
  have hopt : optCost (getN [100, 10, 100, 1]) 0 2 = 2000 := by
    rw [optCost_triple]; rfl
  have hltr : leftToRightOps (getN [100, 10, 100, 1]) 3 = 110000 := rfl
  dsimp only
  rw [hopt, hltr]
  decide

/-- Generic tree evaluator for an arbitrary binary operation `op : Int → Int → Int`. -/
def evalTreeOp (op : Int → Int → Int) (vals : List Int) : PTree → Int
  | .leaf i => vals.getD i 0
  | .node l r => op (evalTreeOp op vals l) (evalTreeOp op vals r)

/-- Negative Control 7 (Associativity Side-Condition):
    Reparenthesizing a valid binary tree is UNSOUND for a non-associative binary operation
    (such as integer subtraction `fun a b => a - b` on `[10, 3, 2]`: `(10 - 3) - 2 = 5 ≠ 9 = 10 - (3 - 2)`). -/
theorem neg_ctrl_non_associative_op_unsound_reparenthesization :
    let op : Int → Int → Int := fun a b => a - b
    let vals : List Int := [10, 3, 2]
    let tLeft : PTree := .node (.node (.leaf 0) (.leaf 1)) (.leaf 2)
    let tRight : PTree := .node (.leaf 0) (.node (.leaf 1) (.leaf 2))
    ValidTree 0 2 tLeft ∧
    ValidTree 0 2 tRight ∧
    evalTreeOp op vals tLeft ≠ evalTreeOp op vals tRight := by
  refine ⟨ValidTree.node (k := 1) (by decide) (by decide)
            (ValidTree.node (k := 0) (by decide) (by decide) (ValidTree.leaf 0) (ValidTree.leaf 1))
            (ValidTree.leaf 2),
          ValidTree.node (k := 0) (by decide) (by decide)
            (ValidTree.leaf 0)
            (ValidTree.node (k := 1) (by decide) (by decide) (ValidTree.leaf 1) (ValidTree.leaf 2)),
          ?_⟩
  decide

/-- Negative Control 8 (Exact Scope of Within-Chunk vs. Cross-Boundary Optimality):
    On `dims = [10, 100, 5, 50, 1]`:
    - Chunking with `maxWindow = 2` yields `[M0, M1]` (5000 ops) + `[M2, M3]` (250 ops)
      + top-level `(10×5) * (5×1)` (50 ops) = `5300` ops,
    - Single-window global DP (`maxWindow = 4`) yields `(M0 * (M1 * (M2 * M3)))` = `1750` ops.
    Thus `1750 < 5300`: optimality holds strictly within each chunk (and globally iff `n ≤ maxWindow`),
    not across arbitrary chunk boundaries. -/
theorem neg_ctrl_chunked_not_globally_optimal_across_boundary :
    let d : List Nat := [10, 100, 5, 50, 1]
    let tChunked : PTree := .node (.node (.leaf 0) (.leaf 1)) (.node (.leaf 2) (.leaf 3))
    let tGlobal : PTree := .node (.leaf 0) (.node (.leaf 1) (.node (.leaf 2) (.leaf 3)))
    ValidTree 0 3 tChunked ∧
    ValidTree 0 3 tGlobal ∧
    treeCost (getN d) tChunked = 5300 ∧
    treeCost (getN d) tGlobal = 1750 ∧
    getN (solveWindowDP d).cost (0 * 4 + 3) = 1750 ∧
    treeCost (getN d) tGlobal < treeCost (getN d) tChunked := by
  refine ⟨ValidTree.node (k := 1) (by decide) (by decide)
            (ValidTree.node (k := 0) (by decide) (by decide) (ValidTree.leaf 0) (ValidTree.leaf 1))
            (ValidTree.node (k := 2) (by decide) (by decide) (ValidTree.leaf 2) (ValidTree.leaf 3)),
          ValidTree.node (k := 0) (by decide) (by decide)
            (ValidTree.leaf 0)
            (ValidTree.node (k := 1) (by decide) (by decide)
              (ValidTree.leaf 1)
              (ValidTree.node (k := 2) (by decide) (by decide) (ValidTree.leaf 2) (ValidTree.leaf 3))),
          rfl, rfl, rfl, by decide⟩

/-! ============================================================================
    Part 8: Kernel-Checked Executable Witnesses & Zero-Trust Kernel Audits
    ============================================================================ -/

section ExecutableWitnesses

/-- Witness 1: Bottom-up `solveWindowDP` on `[100, 10, 100, 1]` computes exact optimal cost `2000`
    and split `k = 0` (`M0 * (M1 * M2)`), vs left-to-right `110,000`. -/
theorem witness_classic_3mat_dp :
    let d : List Nat := [100, 10, 100, 1]
    let tbl := solveWindowDP d
    (getN tbl.cost (0 * 3 + 2), getN tbl.split (0 * 3 + 2), leftToRightOps (getN d) 3) =
      (2000, 0, 110000) := rfl

/-- Witness 2: Bottom-up `solveWindowDP` on CLRS 4-matrix chain `[40, 20, 30, 10, 30]`
    computes exact optimal cost `26,000` vs left-to-right `48,000`. -/
theorem witness_4mat_clrs_dp :
    let d : List Nat := [40, 20, 30, 10, 30]
    let tbl := solveWindowDP d
    (getN tbl.cost (0 * 4 + 3), leftToRightOps (getN d) 4) = (26000, 48000) := rfl

/-- Witness 3: Concrete 4-matrix integer chain evaluation under optimal vs left-to-right
    parenthesization produces the exact same `IntMat`. -/
theorem witness_concrete_4mat_eval_eq_ltr :
    let m0 : IntMat := { rows := 2, cols := 3, data := [1, 2, 3, 4, 5, 6] }
    let m1 : IntMat := { rows := 3, cols := 1, data := [7, 8, 9] }
    let m2 : IntMat := { rows := 1, cols := 2, data := [2, -1] }
    let m3 : IntMat := { rows := 2, cols := 2, data := [3, 0, 1, 4] }
    let mats := [m0, m1, m2, m3]
    let tOpt : PTree := .node (.node (.leaf 0) (.leaf 1)) (.node (.leaf 2) (.leaf 3))
    evalTree mats tOpt = evalLeftToRight mats 0 3 := rfl

/-- Witness 4: Concrete 5-matrix integer chain under 2-chunked parenthesization
    `(((M0 * M1) * (M2 * M3)) * M4)` matches left-to-right evaluation identically. -/
theorem witness_concrete_5mat_chunked_eq_ltr :
    let m0 : IntMat := { rows := 2, cols := 2, data := [1, 2, 3, 4] }
    let m1 : IntMat := { rows := 2, cols := 3, data := [2, 0, 1, 1, 3, 2] }
    let m2 : IntMat := { rows := 3, cols := 1, data := [4, -1, 2] }
    let m3 : IntMat := { rows := 1, cols := 2, data := [5, 3] }
    let m4 : IntMat := { rows := 2, cols := 2, data := [1, -2, 0, 3] }
    let mats := [m0, m1, m2, m3, m4]
    let tChunked : PTree :=
      .node (.node (.node (.leaf 0) (.leaf 1)) (.node (.leaf 2) (.leaf 3))) (.leaf 4)
    evalTree mats tChunked = evalLeftToRight mats 0 4 := rfl

/-- Witness 5: Single-matrix chain returns the matrix unchanged. -/
theorem witness_single_matrix_chain :
    let m0 : IntMat := { rows := 2, cols := 2, data := [5, -3, 2, 7] }
    matMulChain [m0] = .ok m0 := by
  dsimp only
  unfold matMulChain matMulChainWithBig
  have hex : extractChainDims [{ rows := 2, cols := 2, data := [5, -3, 2, 7] }] = .ok [2, 2] := rfl
  have hplan : planMatrixChainWindowedWithBig [2, 2] MAX_CHAIN_WINDOW BIG_COST =
      .ok {
        nodes := initLeaves [2, 2] 1
        root := 0
        totalOps := 0
        leftToRightOps := 0
        windowLimit := MAX_CHAIN_WINDOW
        chunkCount := 1
      } := by
    unfold planMatrixChainWindowedWithBig
    have hd : dimsValid [2, 2] = true := rfl
    have hw : (decide (MAX_CHAIN_WINDOW < 2) || decide (MAX_CHAIN_WINDOW > MAX_CHAIN_WINDOW)) = false := by decide
    simp only [hd, hw, ↓reduceIte, Bool.not_true, Bool.false_eq_true, List.length_cons,
      List.length_nil, Nat.zero_add, Nat.reduceAdd, Nat.reduceSub, beq_self_eq_true]
  rw [hex]
  dsimp only
  rw [hplan]
  dsimp only
  rw [evalNode_unfold]
  have hnd : getNode (initLeaves [2, 2] 1) 0 =
      { isLeaf := true, matIdx := 0, left := 0, right := 0, rows := 2, mid := 0, cols := 2, ops := 0 } :=
    getNode_mkList 1 _ 0 (by decide)
  rw [hnd]
  rfl

/-- Witness 6: Fail-closed window validation rejects `maxWindow = 1` and `maxWindow = 51`. -/
theorem witness_window_guards :
    planMatrixChainWindowed [2, 3, 4] 1 = .error .invalidWindow ∧
    planMatrixChainWindowed [2, 3, 4] 51 = .error .invalidWindow :=
  ⟨planMatrixChain_rejects_invalid_window (by decide) (Or.inl (by decide)),
   planMatrixChain_rejects_invalid_window (by decide) (Or.inr (by decide))⟩

/-- Witness 7: Fail-closed dimension mismatch detection in `matMulChain`. -/
theorem witness_dim_mismatch_rejected :
    let m0 : IntMat := { rows := 2, cols := 3, data := [1, 2, 3, 4, 5, 6] }
    let m1 : IntMat := { rows := 2, cols := 2, data := [1, 0, 0, 1] }
    matMulChain [m0, m1] = .error .dimMismatch := rfl

/-- Witness 8: Explicit `n = 1000` linear DP work bound check (`levelDpWork 1000 50 = 2,500,000 ≤ 2,500,000`). -/
theorem witness_linear_dp_work_1000 :
    levelDpWork 1000 MAX_CHAIN_WINDOW = 2500000 ∧
    ceilDiv 1000 MAX_CHAIN_WINDOW = 20 := by
  decide

end ExecutableWitnesses

/-! ### Zero-Trust Kernel Audits (`#guard_msgs in #print axioms`) -/

/-- info: 'ZedVerify.MatrixChainBoundedChunkDpSound.mulIntMat_assoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mulIntMat_assoc

/-- info: 'ZedVerify.MatrixChainBoundedChunkDpSound.evalTree_eq_evalLeftToRight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms evalTree_eq_evalLeftToRight

/-- info: 'ZedVerify.MatrixChainBoundedChunkDpSound.optCost_le_any_validTree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms optCost_le_any_validTree

/-- info: 'ZedVerify.MatrixChainBoundedChunkDpSound.optTree_optimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms optTree_optimal

/-- info: 'ZedVerify.MatrixChainBoundedChunkDpSound.solveWindowDPWithBig_correct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms solveWindowDPWithBig_correct

/-- info: 'ZedVerify.MatrixChainBoundedChunkDpSound.buildWindowTree_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms buildWindowTree_sound

/-- info: 'ZedVerify.MatrixChainBoundedChunkDpSound.totalDpWork_linear_general' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms totalDpWork_linear_general

/-- info: 'ZedVerify.MatrixChainBoundedChunkDpSound.totalDpWork_50_linear' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms totalDpWork_50_linear

/-- info: 'ZedVerify.MatrixChainBoundedChunkDpSound.planMatrixChainWindowedWithBig_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms planMatrixChainWindowedWithBig_sound

/-- info: 'ZedVerify.MatrixChainBoundedChunkDpSound.planMatrixChainWindowedWithBig_le_window_global_optimal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms planMatrixChainWindowedWithBig_le_window_global_optimal

/-- info: 'ZedVerify.MatrixChainBoundedChunkDpSound.matMulChainWithBig_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms matMulChainWithBig_sound

/-- info: 'ZedVerify.MatrixChainBoundedChunkDpSound.neg_ctrl_window_one_no_progress' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms neg_ctrl_window_one_no_progress

/-- info: 'ZedVerify.MatrixChainBoundedChunkDpSound.neg_ctrl_unbounded_window_exceeds_linear_dp' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms neg_ctrl_unbounded_window_exceeds_linear_dp

/-- info: 'ZedVerify.MatrixChainBoundedChunkDpSound.neg_ctrl_malformed_dim_mismatch_breaks_assoc' depends on axioms: [propext] -/
#guard_msgs in
#print axioms neg_ctrl_malformed_dim_mismatch_breaks_assoc

/-- info: 'ZedVerify.MatrixChainBoundedChunkDpSound.neg_ctrl_non_associative_op_unsound_reparenthesization' depends on axioms: [propext] -/
#guard_msgs in
#print axioms neg_ctrl_non_associative_op_unsound_reparenthesization

end ZedVerify.MatrixChainBoundedChunkDpSound
